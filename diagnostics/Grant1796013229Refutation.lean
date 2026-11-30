import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69854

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
def urootHint (ws : List Nat) : Nat := (([([31,992,31744,1015808,1082401,2164802,4329604,8659208],218857),([31,992,31744,1015808,1082401,2164802,4329604,17318416],205558),([31,992,31744,1015808,1082401,2164802,8659208,17318416],204337),([31,992,31744,1015808,1082401,4329604,8659208,17318416],218857),([31,992,31744,1015808,2164802,4329604,8659208,17318416],202225),([31,992,31744,1082401,2164802,4329604,8659208,32505856],213478),([31,992,31744,1082401,2164802,4329604,17318416,32505856],205558),([31,992,31744,1082401,2164802,8659208,17318416,32505856],204337),([31,992,31744,1082401,4329604,8659208,17318416,32505856],213478),([31,992,31744,2164802,4329604,8659208,17318416,32505856],202225),([31,992,1015808,1082401,2164802,4329604,8659208,32505856],569713),([31,992,1015808,1082401,2164802,4329604,17318416,32505856],205558),([31,992,1015808,1082401,2164802,8659208,17318416,32505856],204337),([31,992,1015808,1082401,4329604,8659208,17318416,32505856],508102),([31,992,1015808,2164802,4329604,8659208,17318416,32505856],202225),([31,31744,1015808,1082401,2164802,4329604,8659208,32505856],496849),([31,31744,1015808,1082401,2164802,4329604,17318416,32505856],205558),([31,31744,1015808,1082401,2164802,8659208,17318416,32505856],204337),([31,31744,1015808,1082401,4329604,8659208,17318416,32505856],496849),([31,31744,1015808,2164802,4329604,8659208,17318416,32505856],202225),([992,31744,1015808,1082401,2164802,4329604,17318416,32505856],205558),([992,31744,1015808,1082401,2164802,8659208,17318416,32505856],204337),([992,31744,1015808,1082401,4329604,8659208,17318416,32505856],508102),([992,31744,1015808,2164802,4329604,8659208,17318416,32505856],202225)] : List (List Nat × Nat)).lookup (isort ws)).getD 0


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




def Y_ : Nat := 8555584
def XS_ : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (Nat × Nat) := [(1,12831328),(2,2240336),(3,1236424),(4,697476),(5,432162),(6,34417),(7,231768),(8,3788),(9,52486),(10,11491),(11,7185),(12,1128),(13,2132),(14,1610),(15,325),(16,194),(17,1),(18,96),(19,16),(20,8),(21,4),(22,2),(23,1)]
def PM_ : List (Nat × Nat) := [(0,8555584),(1,8555584),(2,8555584),(3,8555584),(4,8555584),(5,8555584),(7,8555584),(8,8555584),(9,8555584),(12,8555584),(13,8555584),(14,8555584),(16,8555584),(18,8555584),(19,8555584),(20,8555584),(21,8555584),(22,8555584),(24,8555584)]
def G_ : List (List Nat) := []
def z0 : List Nat := [3,992,1082401,11503682,12745860]
def z1 : List Nat := [3,992,3115074,9471009,12745860]
def z2 : List Nat := [3,992,4357252,9471009,11503682]
def z3 : List Nat := [3,31744,1082401,3115074,8519744]
def z4 : List Nat := [3,31744,1082401,11503682,12719076]
def z5 : List Nat := [3,31744,1083361,2164802,8552448]
def z6 : List Nat := [3,31744,1083361,3115074,8519680]
def z7 : List Nat := [3,31744,1083361,11503682,12718212]
def z8 : List Nat := [3,31744,1213537,3115074,8388608]
def z9 : List Nat := [3,31744,1214433,3115074,8388608]
def z10 : List Nat := [3,31744,4329604,9471969,11503682]
def z11 : List Nat := [3,31744,4330468,9471009,11503682]
def z12 : List Nat := [3,162816,1083361,3115074,8388608]
def z13 : List Nat := [3,162880,1082401,3115074,8388608]
def z14 : List Nat := [3,1015808,1082401,4357252,8390720]
def z15 : List Nat := [3,1082401,3115074,4357252,8388672]
def z16 : List Nat := [3,1082401,3115074,4357316,8388608]
def z17 : List Nat := [3,1082401,4330468,8420352,11503682]
def z18 : List Nat := [3,1082401,4357252,8389600,11503682]
def z19 : List Nat := [3,1082465,3115074,4357252,8388608]
def z20 : List Nat := [3,1083361,4329604,8420352,11503682]
def z21 : List Nat := [3,3115074,4329604,8420352,9471969]
def z22 : List Nat := [3,3115074,4330468,8420352,9471009]
def z23 : List Nat := [4,64,1082401,3115074,4357252,8388608]
def z24 : List Nat := [4,992,31744,1082401,2164802,8552448]
def z25 : List Nat := [4,992,31744,1082401,3115074,8519680]
def z26 : List Nat := [4,992,31744,1082401,11503682,12718212]
def z27 : List Nat := [4,992,31744,1213473,3115074,8388608]
def z28 : List Nat := [4,992,31744,2164802,8552448,32539681]
def z29 : List Nat := [4,992,31744,2164802,9412872,9602081]
def z30 : List Nat := [4,992,31744,2164802,9412872,32670753]
def z31 : List Nat := [4,992,31744,3115074,9471009,12718212]
def z32 : List Nat := [4,992,31744,4329604,9471009,11503682]
def z33 : List Nat := [4,992,162816,1082401,3115074,8388608]
def z34 : List Nat := [4,992,163840,1082401,8682760,32573506]
def z35 : List Nat := [4,992,163840,2164802,8682760,32539681]
def z36 : List Nat := [4,992,1015808,1082401,10553410,12745860]
def z37 : List Nat := [4,992,1015808,1213473,8682760,32573506]
def z38 : List Nat := [4,992,1015808,2164802,8682760,32670753]
def z39 : List Nat := [4,992,1015808,2164802,9471009,12745860]
def z40 : List Nat := [4,992,1015808,4357252,9471009,10553410]
def z41 : List Nat := [4,992,1082401,2164802,9404416,12745860]
def z42 : List Nat := [4,992,1082401,3115074,4357252,8388608]
def z43 : List Nat := [4,992,1082401,3115074,8388608,12745860]
def z44 : List Nat := [4,992,1082401,4329604,8420352,11503682]
def z45 : List Nat := [4,992,1082401,4357252,8388608,11503682]
def z46 : List Nat := [4,992,2164802,4357252,9404416,9471009]
def z47 : List Nat := [4,992,3115074,4329604,8420352,9471009]
def z48 : List Nat := [4,992,3115074,4357252,8388608,9471009]
def z49 : List Nat := [4,992,3115074,4357252,8659208,9471009]
def z50 : List Nat := [4,2112,31744,1082401,9412872,32641156]
def z51 : List Nat := [4,2112,31744,4329604,9412872,32539681]
def z52 : List Nat := [4,2112,1015808,1082401,4357252,8388608]
def z53 : List Nat := [4,2112,1015808,4329604,8682760,32539681]
def z54 : List Nat := [4,31744,131072,1083361,3115074,8388608]
def z55 : List Nat := [4,31744,131136,1082401,3115074,8388608]
def z56 : List Nat := [4,31744,132064,1082401,3115074,8388608]
def z57 : List Nat := [4,31744,163840,1082401,8659944,32573506]
def z58 : List Nat := [4,31744,163840,1083361,2164802,8388608]
def z59 : List Nat := [4,31744,1015808,1082401,4329604,8390720]
def z60 : List Nat := [4,31744,1015808,1082401,10553410,12719076]
def z61 : List Nat := [4,31744,1015808,1083361,2164802,8519680]
def z62 : List Nat := [4,31744,1015808,1083361,10553410,12718212]
def z63 : List Nat := [4,31744,1015808,1213473,8659944,32573506]
def z64 : List Nat := [4,31744,1015808,1214433,2164802,8388608]
def z65 : List Nat := [4,31744,1015808,4329604,9471969,10553410]
def z66 : List Nat := [4,31744,1015808,4330468,9471009,10553410]
def z67 : List Nat := [4,31744,1082401,2164802,9404416,12719076]
def z68 : List Nat := [4,31744,1082401,3115074,4329604,8388672]
def z69 : List Nat := [4,31744,1082401,3115074,4329668,8388608]
def z70 : List Nat := [4,31744,1082401,3115074,4330468,8388608]
def z71 : List Nat := [4,31744,1082401,3115074,4358116,8388608]
def z72 : List Nat := [4,31744,1082401,3115074,5412837,8388608]
def z73 : List Nat := [4,31744,1082401,3115074,8388608,12719076]
def z74 : List Nat := [4,31744,1082401,4329604,8389600,11503682]
def z75 : List Nat := [4,31744,1082401,4330468,8388608,11503682]
def z76 : List Nat := [4,31744,1082465,2164802,9412872,32641156]
def z77 : List Nat := [4,31744,1082465,3115074,4329604,8388608]
def z78 : List Nat := [4,31744,1083361,2164802,9404416,12718212]
def z79 : List Nat := [4,31744,1083361,2164802,9404416,32641156]
def z80 : List Nat := [4,31744,1083361,2164802,9412872,32674981]
def z81 : List Nat := [4,31744,1083361,3115074,4329604,8388608]
def z82 : List Nat := [4,31744,1083361,3115074,4330468,8388608]
def z83 : List Nat := [4,31744,1083361,3115074,4357252,8388608]
def z84 : List Nat := [4,31744,1083361,3115074,5412005,8388608]
def z85 : List Nat := [4,31744,1083361,3115074,5412837,8388608]
def z86 : List Nat := [4,31744,1083361,3115074,8388608,12718212]
def z87 : List Nat := [4,31744,1083361,3115074,8659208,12718212]
def z88 : List Nat := [4,31744,1083361,3115074,9412872,32641156]
def z89 : List Nat := [4,31744,1083361,4329604,8388608,11503682]
def z90 : List Nat := [4,31744,1213537,3115074,8659208,32505856]
def z91 : List Nat := [4,31744,1214433,3115074,8659208,32505856]
def z92 : List Nat := [4,31744,2164802,4329604,9404416,9471969]
def z93 : List Nat := [4,31744,2164802,4329668,9412872,32539681]
def z94 : List Nat := [4,31744,2164802,4330468,9404416,9471009]
def z95 : List Nat := [4,31744,2164802,4330468,9404416,32539681]
def z96 : List Nat := [4,31744,3115074,4329604,8388608,9471969]
def z97 : List Nat := [4,31744,3115074,4330468,8388608,9471009]
def z98 : List Nat := [4,31744,3115074,4330468,8659208,9471009]
def z99 : List Nat := [4,31744,3115074,4330468,9412872,32539681]
def z100 : List Nat := [4,31744,3115074,5412837,8659208,32539681]
def z101 : List Nat := [4,31808,1082401,2164802,9412872,32641156]
def z102 : List Nat := [4,31808,1082401,3115074,4329604,8388608]
def z103 : List Nat := [4,31808,2164802,4329604,9412872,32539681]
def z104 : List Nat := [4,32736,1082401,3115074,4357252,8388608]
def z105 : List Nat := [4,132064,1015808,1082401,8682760,32573506]
def z106 : List Nat := [4,132064,1015808,2164802,8682760,32539681]
def z107 : List Nat := [4,162816,1015808,1082401,8659944,32573506]
def z108 : List Nat := [4,162816,1015808,1083361,2164802,8388608]
def z109 : List Nat := [4,162816,1083361,3115074,8659208,32505856]
def z110 : List Nat := [4,162880,1082401,3115074,8659208,32505856]
def z111 : List Nat := [4,1015808,1082401,2164802,4357252,8388672]
def z112 : List Nat := [4,1015808,1082401,2164802,4357316,8388608]
def z113 : List Nat := [4,1015808,1082401,4329604,8390720,8682760]
def z114 : List Nat := [4,1015808,1082401,4329604,8420416,32573506]
def z115 : List Nat := [4,1015808,1082401,4329604,8682824,32573506]
def z116 : List Nat := [4,1015808,1082401,4330468,8420352,10553410]
def z117 : List Nat := [4,1015808,1082401,4330468,8682760,10553410]
def z118 : List Nat := [4,1015808,1082401,4357252,8389600,10553410]
def z119 : List Nat := [4,1015808,1082401,4357252,8659944,10553410]
def z120 : List Nat := [4,1015808,1082401,4357252,8683496,32573506]
def z121 : List Nat := [4,1015808,1082465,2164802,4357252,8388608]
def z122 : List Nat := [4,1015808,1083361,4329604,8420352,10553410]
def z123 : List Nat := [4,1015808,2164802,4329604,8420352,9471969]
def z124 : List Nat := [4,1015808,2164802,4329604,8682824,32539681]
def z125 : List Nat := [4,1015808,2164802,4329668,8682760,32539681]
def z126 : List Nat := [4,1015808,2164802,4330468,8420352,9471009]
def z127 : List Nat := [4,1015808,2164802,4330468,8420352,32539681]
def z128 : List Nat := [4,1015808,2164802,4330468,8682760,9471009]
def z129 : List Nat := [4,1015808,2164802,4330468,8682760,32539681]
def z130 : List Nat := [4,1015808,2164802,4358116,8682760,32539681]
def z131 : List Nat := [4,1015808,2164802,5412837,8682760,32539681]
def z132 : List Nat := [4,1082401,1083361,3115074,4357252,8388608]
def z133 : List Nat := [4,1082401,2164802,4330468,8420352,9404416]
def z134 : List Nat := [4,1082401,2164802,4357252,8389600,9404416]
def z135 : List Nat := [4,1082401,3115074,4329604,8389600,8420352]
def z136 : List Nat := [4,1082401,3115074,4330468,4357252,8388608]
def z137 : List Nat := [4,1082401,3115074,4330468,8388608,8420352]
def z138 : List Nat := [4,1082401,3115074,4330468,8420352,32505856]
def z139 : List Nat := [4,1082401,3115074,4330468,8682760,32573506]
def z140 : List Nat := [4,1082401,3115074,4357252,4358116,8388608]
def z141 : List Nat := [4,1082401,3115074,4357252,8388608,8389600]
def z142 : List Nat := [4,1082401,3115074,4357252,8389600,32505856]
def z143 : List Nat := [4,1082401,3115074,4357252,8659944,32573506]
def z144 : List Nat := [4,1082401,3115074,4357316,8659208,32505856]
def z145 : List Nat := [4,1082401,3115074,4358116,8682760,32505856]
def z146 : List Nat := [4,1082465,3115074,4357252,8659208,32505856]
def z147 : List Nat := [4,1083361,2164802,4329604,8420352,9404416]
def z148 : List Nat := [4,1083361,3115074,4329604,8388608,8420352]
def z149 : List Nat := [4,1083361,3115074,4329604,8420352,32505856]
def z150 : List Nat := [4,1083361,3115074,4357252,8659208,32539681]
def z151 : List Nat := [4,1083361,3115074,4357252,8682760,32505856]
def z152 : List Nat := [5,31,992,1082401,3115074,4357252,8388608]
def z153 : List Nat := [5,31,31744,1082401,3115074,4330468,8388608]
def z154 : List Nat := [5,31,31744,1083361,3115074,4329604,8388608]
def z155 : List Nat := [5,31,1015808,2164802,4330468,8682760,32539681]
def z156 : List Nat := [5,64,31744,1082401,2164802,9412872,32641156]
def z157 : List Nat := [5,64,31744,1082401,3115074,4329604,8388608]
def z158 : List Nat := [5,64,31744,2164802,4329604,9412872,32539681]
def z159 : List Nat := [5,64,1015808,1082401,2164802,4357252,8388608]
def z160 : List Nat := [5,64,1015808,1082401,4329604,8682760,32573506]
def z161 : List Nat := [5,64,1015808,2164802,4329604,8682760,32539681]
def z162 : List Nat := [5,64,1082401,3115074,4357252,8659208,32505856]
def z163 : List Nat := [5,992,31744,131072,1082401,3115074,8388608]
def z164 : List Nat := [5,992,31744,131072,2164802,9412872,32539681]
def z165 : List Nat := [5,992,31744,163840,1082401,2164802,8388608]
def z166 : List Nat := [5,992,31744,163840,1082401,8659208,32573506]
def z167 : List Nat := [5,992,31744,163840,2164802,8659208,32539681]
def z168 : List Nat := [5,992,31744,1015808,1082401,2164802,8519680]
def z169 : List Nat := [5,992,31744,1015808,1082401,10553410,12718212]
def z170 : List Nat := [5,992,31744,1015808,1213473,2164802,8388608]
def z171 : List Nat := [5,992,31744,1015808,1213473,8659208,32573506]
def z172 : List Nat := [5,992,31744,1015808,2164802,8659208,32670753]
def z173 : List Nat := [5,992,31744,1015808,2164802,9471009,12718212]
def z174 : List Nat := [5,992,31744,1015808,4329604,9471009,10553410]
def z175 : List Nat := [5,992,31744,1082401,2164802,8519680,9412872]
def z176 : List Nat := [5,992,31744,1082401,2164802,9404416,12718212]
def z177 : List Nat := [5,992,31744,1082401,2164802,9404416,32641156]
def z178 : List Nat := [5,992,31744,1082401,2164802,9412872,12718212]
def z179 : List Nat := [5,992,31744,1082401,2164802,9412872,32636928]
def z180 : List Nat := [5,992,31744,1082401,2164802,9412872,32641156]
def z181 : List Nat := [5,992,31744,1082401,2164802,9412872,32674981]
def z182 : List Nat := [5,992,31744,1082401,2164831,9412872,32641156]
def z183 : List Nat := [5,992,31744,1082401,3115074,4329604,8388608]
def z184 : List Nat := [5,992,31744,1082401,3115074,4330468,8388608]
def z185 : List Nat := [5,992,31744,1082401,3115074,4357252,8388608]
def z186 : List Nat := [5,992,31744,1082401,3115074,5412005,8388608]
def z187 : List Nat := [5,992,31744,1082401,3115074,8388608,12718212]
def z188 : List Nat := [5,992,31744,1082401,3115074,8659208,12718212]
def z189 : List Nat := [5,992,31744,1082401,3115074,9412872,32641156]
def z190 : List Nat := [5,992,31744,1082401,4329604,8388608,11503682]
def z191 : List Nat := [5,992,31744,1082401,9412872,32573506,32641156]
def z192 : List Nat := [5,992,31744,1083361,3115074,4329604,8388608]
def z193 : List Nat := [5,992,31744,1213473,2164802,9412872,32505856]
def z194 : List Nat := [5,992,31744,1213473,3115074,8659208,32505856]
def z195 : List Nat := [5,992,31744,2164802,4329604,9404416,9471009]
def z196 : List Nat := [5,992,31744,2164802,4329604,9404416,32539681]
def z197 : List Nat := [5,992,31744,2164802,4329604,9412872,9471009]
def z198 : List Nat := [5,992,31744,2164802,4329604,9412872,32539681]
def z199 : List Nat := [5,992,31744,2164802,5412005,9412872,32539681]
def z200 : List Nat := [5,992,31744,2164802,9412872,32539681,32641156]
def z201 : List Nat := [5,992,31744,2164802,9412872,32539681,32674981]
def z202 : List Nat := [5,992,31744,2164831,4329604,9412872,32539681]
def z203 : List Nat := [5,992,31744,3115074,4329604,8388608,9471009]
def z204 : List Nat := [5,992,31744,3115074,4329604,8659208,9471009]
def z205 : List Nat := [5,992,31744,3115074,4329604,9412872,32539681]
def z206 : List Nat := [5,992,31744,3115074,5412005,8659208,32539681]
def z207 : List Nat := [5,992,31744,4329604,9412872,32539681,32573506]
def z208 : List Nat := [5,992,131072,1015808,1082401,8682760,32573506]
def z209 : List Nat := [5,992,131072,1015808,2164802,8682760,32539681]
def z210 : List Nat := [5,992,162816,1015808,1082401,2164802,8388608]
def z211 : List Nat := [5,992,162816,1015808,1082401,8659208,32573506]
def z212 : List Nat := [5,992,162816,1015808,2164802,8659208,32539681]
def z213 : List Nat := [5,992,162816,1082401,3115074,8659208,32505856]
def z214 : List Nat := [5,992,163840,1082401,2164802,8682760,32505856]
def z215 : List Nat := [5,992,1015808,1082401,2164802,4357252,8388608]
def z216 : List Nat := [5,992,1015808,1082401,2164802,8388608,12745860]
def z217 : List Nat := [5,992,1015808,1082401,2164802,8682760,32636928]
def z218 : List Nat := [5,992,1015808,1082401,3115074,4357252,8388608]
def z219 : List Nat := [5,992,1015808,1082401,4329604,8420352,10553410]
def z220 : List Nat := [5,992,1015808,1082401,4329604,8420352,32573506]
def z221 : List Nat := [5,992,1015808,1082401,4329604,8682760,10553410]
def z222 : List Nat := [5,992,1015808,1082401,4329604,8682760,32573506]
def z223 : List Nat := [5,992,1015808,1082401,4329631,8682760,32573506]
def z224 : List Nat := [5,992,1015808,1082401,4330468,8682760,32573506]
def z225 : List Nat := [5,992,1015808,1082401,4357252,8388608,10553410]
def z226 : List Nat := [5,992,1015808,1082401,4357252,8659208,10553410]
def z227 : List Nat := [5,992,1015808,1082401,4357252,8682760,32573506]
def z228 : List Nat := [5,992,1015808,1082401,5412005,8682760,32573506]
def z229 : List Nat := [5,992,1015808,1082401,8682760,32573506,32641156]
def z230 : List Nat := [5,992,1015808,1213473,2164802,8682760,32505856]
def z231 : List Nat := [5,992,1015808,2164802,4329604,8420352,9471009]
def z232 : List Nat := [5,992,1015808,2164802,4329604,8420352,32539681]
def z233 : List Nat := [5,992,1015808,2164802,4329604,8682760,9471009]
def z234 : List Nat := [5,992,1015808,2164802,4329604,8682760,32539681]
def z235 : List Nat := [5,992,1015808,2164802,4329631,8682760,32539681]
def z236 : List Nat := [5,992,1015808,2164802,4330468,8682760,32539681]
def z237 : List Nat := [5,992,1015808,2164802,4357252,8388608,9471009]
def z238 : List Nat := [5,992,1015808,2164802,4357252,8659208,9471009]
def z239 : List Nat := [5,992,1015808,2164802,4357252,8682760,32539681]
def z240 : List Nat := [5,992,1015808,2164802,5412005,8682760,32539681]
def z241 : List Nat := [5,992,1015808,2164802,8682760,32539681,32641156]
def z242 : List Nat := [5,992,1015808,2164802,8682760,32539681,32674981]
def z243 : List Nat := [5,992,1015808,4329604,8682760,32539681,32573506]
def z244 : List Nat := [5,992,1082401,2164802,3115074,4357252,8388608]
def z245 : List Nat := [5,992,1082401,2164802,4329604,8420352,9404416]
def z246 : List Nat := [5,992,1082401,2164802,4357252,8388608,9404416]
def z247 : List Nat := [5,992,1082401,2164802,4357252,9404416,32505856]
def z248 : List Nat := [5,992,1082401,2164802,4357252,9412872,32641156]
def z249 : List Nat := [5,992,1082401,2164802,8682760,9412872,32641156]
def z250 : List Nat := [5,992,1082401,2164802,9412872,17333776,32641156]
def z251 : List Nat := [5,992,1082401,3115074,4329604,4357252,8388608]
def z252 : List Nat := [5,992,1082401,3115074,4329604,8388608,8420352]
def z253 : List Nat := [5,992,1082401,3115074,4329604,8420352,32505856]
def z254 : List Nat := [5,992,1082401,3115074,4329604,8682760,32573506]
def z255 : List Nat := [5,992,1082401,3115074,4357252,8388608]
def z256 : List Nat := [5,992,1082401,3115074,4357252,8388608,8659208]
def z257 : List Nat := [5,992,1082401,3115074,4357252,8388608,17318416]
def z258 : List Nat := [5,992,1082401,3115074,4357252,8388608,32505856]
def z259 : List Nat := [5,992,1082401,3115074,4357252,8659208,32505856]
def z260 : List Nat := [5,992,1082401,3115074,4357252,8659208,32539681]
def z261 : List Nat := [5,992,1082401,3115074,4357252,8659208,32573506]
def z262 : List Nat := [5,992,1082401,3115074,4357252,8659208,32641156]
def z263 : List Nat := [5,992,1082401,3115074,4357252,8659208,33047056]
def z264 : List Nat := [5,992,1082401,3115074,4357252,8659231,32505856]
def z265 : List Nat := [5,992,1082401,3115074,4357252,8659944,32505856]
def z266 : List Nat := [5,992,1082401,3115074,4357252,8682760,32505856]
def z267 : List Nat := [5,992,1082401,3115074,4357252,9412872,32505856]
def z268 : List Nat := [5,992,1082401,4329604,8682760,9412872,32573506]
def z269 : List Nat := [5,992,1082401,4329604,8682760,17809936,32573506]
def z270 : List Nat := [5,992,2164802,4329604,8682760,9412872,32539681]
def z271 : List Nat := [5,2112,31744,1015808,1082401,4329604,8388608]
def z272 : List Nat := [5,2112,31744,1015808,1082401,8659208,32641156]
def z273 : List Nat := [5,2112,31744,1015808,4329604,8659208,32539681]
def z274 : List Nat := [5,2112,31744,1082401,4329604,9412872,32505856]
def z275 : List Nat := [5,2112,1015808,1082401,4329604,8682760,32505856]
def z276 : List Nat := [5,2112,1015808,1082401,4357252,8659208,32505856]
def z277 : List Nat := [5,31744,32736,1082401,2164802,9412872,32641156]
def z278 : List Nat := [5,31744,32736,1082401,3115074,4329604,8388608]
def z279 : List Nat := [5,31744,32736,2164802,4329604,9412872,32539681]
def z280 : List Nat := [5,31744,131072,1015808,1082401,8659944,32573506]
def z281 : List Nat := [5,31744,131072,1015808,1083361,2164802,8388608]
def z282 : List Nat := [5,31744,131072,1083361,3115074,8659208,32505856]
def z283 : List Nat := [5,31744,131136,1082401,3115074,8659208,32505856]
def z284 : List Nat := [5,31744,132064,1015808,1082401,2164802,8388608]
def z285 : List Nat := [5,31744,132064,1015808,1082401,8659208,32573506]
def z286 : List Nat := [5,31744,132064,1015808,2164802,8659208,32539681]
def z287 : List Nat := [5,31744,132064,1082401,3115074,8659208,32505856]
def z288 : List Nat := [5,31744,163840,1082401,2164802,8659944,32505856]
def z289 : List Nat := [5,31744,163840,1083361,2164802,8659208,32505856]
def z290 : List Nat := [5,31744,1015808,1082401,2164802,4329604,8388672]
def z291 : List Nat := [5,31744,1015808,1082401,2164802,4329668,8388608]
def z292 : List Nat := [5,31744,1015808,1082401,2164802,4330468,8388608]
def z293 : List Nat := [5,31744,1015808,1082401,2164802,4358116,8388608]
def z294 : List Nat := [5,31744,1015808,1082401,2164802,5412837,8388608]
def z295 : List Nat := [5,31744,1015808,1082401,2164802,8388608,12719076]
def z296 : List Nat := [5,31744,1015808,1082401,2164802,8659272,32641156]
def z297 : List Nat := [5,31744,1015808,1082401,2164802,8659944,32636928]
def z298 : List Nat := [5,31744,1015808,1082401,3115074,4330468,8388608]
def z299 : List Nat := [5,31744,1015808,1082401,4329604,8388672,32573506]
def z300 : List Nat := [5,31744,1015808,1082401,4329604,8389600,10553410]
def z301 : List Nat := [5,31744,1015808,1082401,4329604,8389600,32573506]
def z302 : List Nat := [5,31744,1015808,1082401,4329604,8659272,32573506]
def z303 : List Nat := [5,31744,1015808,1082401,4329604,8659944,10553410]
def z304 : List Nat := [5,31744,1015808,1082401,4329604,8659944,32573506]
def z305 : List Nat := [5,31744,1015808,1082401,4329604,8683496,32573506]
def z306 : List Nat := [5,31744,1015808,1082401,4329631,8659944,32573506]
def z307 : List Nat := [5,31744,1015808,1082401,4330468,8388608,10553410]
def z308 : List Nat := [5,31744,1015808,1082401,4330468,8659208,10553410]
def z309 : List Nat := [5,31744,1015808,1082401,4330468,8659944,32573506]
def z310 : List Nat := [5,31744,1015808,1082401,4357252,8659944,32573506]
def z311 : List Nat := [5,31744,1015808,1082401,5412005,8659944,32573506]
def z312 : List Nat := [5,31744,1015808,1082401,8659944,32573506,32641156]
def z313 : List Nat := [5,31744,1015808,1082431,2164802,4330468,8388608]
def z314 : List Nat := [5,31744,1015808,1082431,4329604,8659944,32573506]
def z315 : List Nat := [5,31744,1015808,1082465,2164802,4329604,8388608]
def z316 : List Nat := [5,31744,1015808,1082465,2164802,8659208,32641156]
def z317 : List Nat := [5,31744,1015808,1083361,2164802,4329604,8388608]
def z318 : List Nat := [5,31744,1015808,1083361,2164802,4329631,8388608]
def z319 : List Nat := [5,31744,1015808,1083361,2164802,4330468,8388608]
def z320 : List Nat := [5,31744,1015808,1083361,2164802,4357252,8388608]
def z321 : List Nat := [5,31744,1015808,1083361,2164802,5412005,8388608]
def z322 : List Nat := [5,31744,1015808,1083361,2164802,5412837,8388608]
def z323 : List Nat := [5,31744,1015808,1083361,2164802,8388608,12718212]
def z324 : List Nat := [5,31744,1015808,1083361,2164802,8388608,32641156]
def z325 : List Nat := [5,31744,1015808,1083361,2164802,8659208,12718212]
def z326 : List Nat := [5,31744,1015808,1083361,2164802,8659208,32636928]
def z327 : List Nat := [5,31744,1015808,1083361,2164802,8659208,32641156]
def z328 : List Nat := [5,31744,1015808,1083361,2164802,8659208,32674981]
def z329 : List Nat := [5,31744,1015808,1083361,2164802,9412872,32641156]
def z330 : List Nat := [5,31744,1015808,1083361,3115074,4329604,8388608]
def z331 : List Nat := [5,31744,1015808,1083361,3115074,8659208,32641156]
def z332 : List Nat := [5,31744,1015808,1083361,4329604,8388608,10553410]
def z333 : List Nat := [5,31744,1015808,1083361,4329604,8659208,10553410]
def z334 : List Nat := [5,31744,1015808,1083361,4329604,8659944,32573506]
def z335 : List Nat := [5,31744,1015808,1083361,4330468,8659208,32573506]
def z336 : List Nat := [5,31744,1015808,1213473,2164802,8659944,32505856]
def z337 : List Nat := [5,31744,1015808,1214433,2164802,8659208,32505856]
def z338 : List Nat := [5,31744,1015808,2164802,4329604,8388608,9471969]
def z339 : List Nat := [5,31744,1015808,2164802,4329604,8659272,32539681]
def z340 : List Nat := [5,31744,1015808,2164802,4329668,8659208,32539681]
def z341 : List Nat := [5,31744,1015808,2164802,4330468,8388608,9471009]
def z342 : List Nat := [5,31744,1015808,2164802,4330468,8388608,32539681]
def z343 : List Nat := [5,31744,1015808,2164802,4330468,8659208,9471009]
def z344 : List Nat := [5,31744,1015808,2164802,4330468,8659208,32539681]
def z345 : List Nat := [5,31744,1015808,2164802,4330468,8682760,32539681]
def z346 : List Nat := [5,31744,1015808,2164802,4330468,9412872,32539681]
def z347 : List Nat := [5,31744,1015808,2164802,4358116,8659208,32539681]
def z348 : List Nat := [5,31744,1015808,2164802,5412837,8659208,32539681]
def z349 : List Nat := [5,31744,1015808,2164802,8659944,32539681,32641156]
def z350 : List Nat := [5,31744,1015808,3115074,4330468,8659208,32539681]
def z351 : List Nat := [5,31744,1015808,4329604,8659944,32539681,32573506]
def z352 : List Nat := [5,31744,1082401,1083361,2164802,9412872,32641156]
def z353 : List Nat := [5,31744,1082401,1083361,3115074,4329604,8388608]
def z354 : List Nat := [5,31744,1082401,2164802,3115074,4330468,8388608]
def z355 : List Nat := [5,31744,1082401,2164802,4329604,8389600,9404416]
def z356 : List Nat := [5,31744,1082401,2164802,4329668,9412872,32505856]
def z357 : List Nat := [5,31744,1082401,2164802,4330468,8388608,9404416]
def z358 : List Nat := [5,31744,1082401,2164802,4330468,9404416,32505856]
def z359 : List Nat := [5,31744,1082401,2164802,4330468,9412872,32641156]
def z360 : List Nat := [5,31744,1082401,2164802,8659944,9412872,32641156]
def z361 : List Nat := [5,31744,1082401,2164802,9412872,17318896,32641156]
def z362 : List Nat := [5,31744,1082401,3115074,4329604,4330468,8388608]
def z363 : List Nat := [5,31744,1082401,3115074,4329604,8388608,8389600]
def z364 : List Nat := [5,31744,1082401,3115074,4329604,8389600,32505856]
def z365 : List Nat := [5,31744,1082401,3115074,4329604,8659944,32573506]
def z366 : List Nat := [5,31744,1082401,3115074,4329668,8659208,32505856]
def z367 : List Nat := [5,31744,1082401,3115074,4330468,8388608]
def z368 : List Nat := [5,31744,1082401,3115074,4330468,8388608,8659208]
def z369 : List Nat := [5,31744,1082401,3115074,4330468,8388608,17318416]
def z370 : List Nat := [5,31744,1082401,3115074,4330468,8388608,32505856]
def z371 : List Nat := [5,31744,1082401,3115074,4330468,8659208,32505856]
def z372 : List Nat := [5,31744,1082401,3115074,4330468,8659208,32539681]
def z373 : List Nat := [5,31744,1082401,3115074,4330468,8659208,32573506]
def z374 : List Nat := [5,31744,1082401,3115074,4330468,8659208,32641156]
def z375 : List Nat := [5,31744,1082401,3115074,4330468,8659208,33047056]
def z376 : List Nat := [5,31744,1082401,3115074,4330468,8659231,32505856]
def z377 : List Nat := [5,31744,1082401,3115074,4330468,8659944,32505856]
def z378 : List Nat := [5,31744,1082401,3115074,4330468,8682760,32505856]
def z379 : List Nat := [5,31744,1082401,3115074,4330468,9412872,32505856]
def z380 : List Nat := [5,31744,1082401,3115074,4358116,8659208,32505856]
def z381 : List Nat := [5,31744,1082401,3115074,5412837,8659208,32505856]
def z382 : List Nat := [5,31744,1082401,4329604,8659944,9412872,32573506]
def z383 : List Nat := [5,31744,1082401,4329604,8659944,17809936,32573506]
def z384 : List Nat := [5,31744,1082465,2164802,4329604,9412872,32505856]
def z385 : List Nat := [5,31744,1082465,3115074,4329604,8659208,32505856]
def z386 : List Nat := [5,31744,1083361,2164802,3115074,4329604,8388608]
def z387 : List Nat := [5,31744,1083361,2164802,4329604,8388608,9404416]
def z388 : List Nat := [5,31744,1083361,2164802,4329604,9404416,32505856]
def z389 : List Nat := [5,31744,1083361,2164802,4329604,9412872,32539681]
def z390 : List Nat := [5,31744,1083361,2164802,5412005,9412872,32505856]
def z391 : List Nat := [5,31744,1083361,3115074,4329604,8388608]
def z392 : List Nat := [5,31744,1083361,3115074,4329604,8388608,8659208]
def z393 : List Nat := [5,31744,1083361,3115074,4329604,8388608,17318416]
def z394 : List Nat := [5,31744,1083361,3115074,4329604,8388608,32505856]
def z395 : List Nat := [5,31744,1083361,3115074,4329604,8659208,32505856]
def z396 : List Nat := [5,31744,1083361,3115074,4329604,8659208,32539681]
def z397 : List Nat := [5,31744,1083361,3115074,4329604,8659208,32573506]
def z398 : List Nat := [5,31744,1083361,3115074,4329604,8659208,32641156]
def z399 : List Nat := [5,31744,1083361,3115074,4329604,8659208,33047056]
def z400 : List Nat := [5,31744,1083361,3115074,4329604,8659231,32505856]
def z401 : List Nat := [5,31744,1083361,3115074,4329604,8659944,32505856]
def z402 : List Nat := [5,31744,1083361,3115074,4329604,8682760,32505856]
def z403 : List Nat := [5,31744,1083361,3115074,4329604,9412872,32505856]
def z404 : List Nat := [5,31744,1083361,3115074,4330468,8659208,32505856]
def z405 : List Nat := [5,31744,1083361,3115074,4357252,8659208,32505856]
def z406 : List Nat := [5,31744,1083361,3115074,5412005,8659208,32505856]
def z407 : List Nat := [5,31744,1083361,3115074,5412837,8659208,32505856]
def z408 : List Nat := [5,31744,2164802,4329604,4330468,9412872,32539681]
def z409 : List Nat := [5,31744,2164802,4329604,8659944,9412872,32539681]
def z410 : List Nat := [5,31744,2164802,4329604,9412872,17318896,32539681]
def z411 : List Nat := [5,31808,1015808,1082401,2164802,4329604,8388608]
def z412 : List Nat := [5,31808,1015808,1082401,2164802,8659208,32641156]
def z413 : List Nat := [5,31808,1015808,1082401,4329604,8659208,32573506]
def z414 : List Nat := [5,31808,1015808,2164802,4329604,8659208,32539681]
def z415 : List Nat := [5,31808,1082401,2164802,4329604,9412872,32505856]
def z416 : List Nat := [5,31808,1082401,3115074,4329604,8659208,32505856]
def z417 : List Nat := [5,32736,1015808,1082401,2164802,4357252,8388608]
def z418 : List Nat := [5,32736,1015808,1082401,4329604,8682760,32573506]
def z419 : List Nat := [5,32736,1015808,1082401,4357252,8659208,32573506]
def z420 : List Nat := [5,32736,1015808,2164802,4329604,8682760,32539681]
def z421 : List Nat := [5,32736,1015808,2164802,4357252,8659208,32539681]
def z422 : List Nat := [5,32736,1082401,3115074,4329604,8682760,32505856]
def z423 : List Nat := [5,32736,1082401,3115074,4357252,8659208,32505856]
def z424 : List Nat := [5,132064,1015808,1082401,2164802,8682760,32505856]
def z425 : List Nat := [5,162816,1015808,1082401,2164802,8659944,32505856]
def z426 : List Nat := [5,162816,1015808,1083361,2164802,8659208,32505856]
def z427 : List Nat := [5,1015808,1082401,1083361,2164802,4357252,8388608]
def z428 : List Nat := [5,1015808,1082401,2164802,4329604,8389600,8420352]
def z429 : List Nat := [5,1015808,1082401,2164802,4329604,8682824,32505856]
def z430 : List Nat := [5,1015808,1082401,2164802,4329668,8682760,32505856]
def z431 : List Nat := [5,1015808,1082401,2164802,4330468,4357252,8388608]
def z432 : List Nat := [5,1015808,1082401,2164802,4330468,8388608,8420352]
def z433 : List Nat := [5,1015808,1082401,2164802,4330468,8388608,8682760]
def z434 : List Nat := [5,1015808,1082401,2164802,4330468,8388608,17333776]
def z435 : List Nat := [5,1015808,1082401,2164802,4330468,8420352,32505856]
def z436 : List Nat := [5,1015808,1082401,2164802,4330468,8682760,32505856]
def z437 : List Nat := [5,1015808,1082401,2164802,4330468,8682760,32539681]
def z438 : List Nat := [5,1015808,1082401,2164802,4330468,8682760,32573506]
def z439 : List Nat := [5,1015808,1082401,2164802,4357252,4358116,8388608]
def z440 : List Nat := [5,1015808,1082401,2164802,4357252,8388608,8389600]
def z441 : List Nat := [5,1015808,1082401,2164802,4357252,8388608,8659944]
def z442 : List Nat := [5,1015808,1082401,2164802,4357252,8388608,17318896]
def z443 : List Nat := [5,1015808,1082401,2164802,4357252,8389600,32505856]
def z444 : List Nat := [5,1015808,1082401,2164802,4357252,8659272,32505856]
def z445 : List Nat := [5,1015808,1082401,2164802,4357252,8659944,32505856]
def z446 : List Nat := [5,1015808,1082401,2164802,4357252,8659944,32573506]
def z447 : List Nat := [5,1015808,1082401,2164802,4357252,8683496,32505856]
def z448 : List Nat := [5,1015808,1082401,2164802,4357316,8659208,32505856]
def z449 : List Nat := [5,1015808,1082401,2164802,4358116,8682760,32505856]
def z450 : List Nat := [5,1015808,1082401,2164802,5412837,8682760,32505856]
def z451 : List Nat := [5,1015808,1082401,2164802,8659944,8682760,32641156]
def z452 : List Nat := [5,1015808,1082401,4329604,8659944,8682760,32573506]
def z453 : List Nat := [5,1015808,1082401,4329604,8682760,8683496,32573506]
def z454 : List Nat := [5,1015808,1082465,2164802,4329604,8682760,32505856]
def z455 : List Nat := [5,1015808,1082465,2164802,4357252,8659208,32505856]
def z456 : List Nat := [5,1015808,1083361,2164802,4329604,8388608,8420352]
def z457 : List Nat := [5,1015808,1083361,2164802,4329604,8420352,32505856]
def z458 : List Nat := [5,1015808,1083361,2164802,4329604,8682760,32539681]
def z459 : List Nat := [5,1015808,1083361,2164802,4357252,8659208,32539681]
def z460 : List Nat := [5,1015808,1083361,2164802,4357252,8682760,32505856]
def z461 : List Nat := [5,1015808,1083361,2164802,5412005,8682760,32505856]
def z462 : List Nat := [5,1015808,2164802,4329604,4330468,8682760,32539681]
def z463 : List Nat := [5,1015808,2164802,4329604,8659944,8682760,32539681]
def z464 : List Nat := [5,1015808,2164802,4329604,8682760,8683496,32539681]
def z465 : List Nat := [5,1015808,2164802,4329604,8682760,17318896,32539681]
def z466 : List Nat := [5,1015808,2164802,4330468,8659208,8682760,32539681]
def z467 : List Nat := [5,1015808,2164802,4330468,8682760,17318416,32539681]
def z468 : List Nat := [5,1015808,2164802,4330468,8682760,32505856,32539681]
def z469 : List Nat := [5,1015808,2164802,4330468,8682760,32539681]
def z470 : List Nat := [5,1082401,1083361,3115074,4357252,8659208,32505856]
def z471 : List Nat := [5,1082401,2164802,3115074,4330468,8682760,32505856]
def z472 : List Nat := [5,1082401,2164802,3115074,4357252,8659944,32505856]
def z473 : List Nat := [5,1082401,2164802,4330468,4357252,9412872,32505856]
def z474 : List Nat := [5,1082401,3115074,4330468,4357252,8659208,32505856]
def z475 : List Nat := [5,1082401,3115074,4357252,4358116,8659208,32505856]
def z476 : List Nat := [6,31,992,31744,1082401,2164802,9412872,32641156]
def z477 : List Nat := [6,31,992,31744,1082401,3115074,4329604,8388608]
def z478 : List Nat := [6,31,992,31744,2164802,4329604,9412872,32539681]
def z479 : List Nat := [6,31,992,1015808,1082401,2164802,4357252,8388608]
def z480 : List Nat := [6,31,992,1015808,1082401,4329604,8682760,32573506]
def z481 : List Nat := [6,31,992,1015808,2164802,4329604,8682760,32539681]
def z482 : List Nat := [6,31,992,1082401,3115074,4357252,8659208,32505856]
def z483 : List Nat := [6,31,31744,1015808,1082401,2164802,4330468,8388608]
def z484 : List Nat := [6,31,31744,1015808,1082401,4329604,8659944,32573506]
def z485 : List Nat := [6,31,31744,1015808,1083361,2164802,4329604,8388608]
def z486 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32641156]
def z487 : List Nat := [6,31,31744,1015808,2164802,4330468,8659208,32539681]
def z488 : List Nat := [6,31,31744,1082401,3115074,4330468,8659208,32505856]
def z489 : List Nat := [6,31,31744,1083361,3115074,4329604,8659208,32505856]
def z490 : List Nat := [6,31,1015808,1082401,2164802,4330468,8682760,32505856]
def z491 : List Nat := [6,31,1015808,1082401,2164802,4357252,8659944,32505856]
def z492 : List Nat := [6,64,31744,1015808,1082401,2164802,4329604,8388608]
def z493 : List Nat := [6,64,31744,1015808,1082401,2164802,8659208,32641156]
def z494 : List Nat := [6,64,31744,1015808,1082401,4329604,8659208,32573506]
def z495 : List Nat := [6,64,31744,1015808,2164802,4329604,8659208,32539681]
def z496 : List Nat := [6,64,31744,1082401,2164802,4329604,9412872,32505856]
def z497 : List Nat := [6,64,31744,1082401,3115074,4329604,8659208,32505856]
def z498 : List Nat := [6,64,1015808,1082401,2164802,4329604,8682760,32505856]
def z499 : List Nat := [6,64,1015808,1082401,2164802,4357252,8659208,32505856]
def z500 : List Nat := [6,992,31744,131072,1015808,1082401,2164802,8388608]
def z501 : List Nat := [6,992,31744,131072,1015808,1082401,8659208,32573506]
def z502 : List Nat := [6,992,31744,131072,1015808,2164802,8659208,32539681]
def z503 : List Nat := [6,992,31744,131072,1082401,2164802,9412872,32505856]
def z504 : List Nat := [6,992,31744,131072,1082401,3115074,8659208,32505856]
def z505 : List Nat := [6,992,31744,163840,1082401,2164802,8659208,32505856]
def z506 : List Nat := [6,992,31744,1015808,1082401,2164802,4329604,8388608]
def z507 : List Nat := [6,992,31744,1015808,1082401,2164802,4329631,8388608]
def z508 : List Nat := [6,992,31744,1015808,1082401,2164802,4330468,8388608]
def z509 : List Nat := [6,992,31744,1015808,1082401,2164802,4357252,8388608]
def z510 : List Nat := [6,992,31744,1015808,1082401,2164802,5412005,8388608]
def z511 : List Nat := [6,992,31744,1015808,1082401,2164802,8388608,12718212]
def z512 : List Nat := [6,992,31744,1015808,1082401,2164802,8388608,32641156]
def z513 : List Nat := [6,992,31744,1015808,1082401,2164802,8659208,12718212]
def z514 : List Nat := [6,992,31744,1015808,1082401,2164802,8659208,32636928]
def z515 : List Nat := [6,992,31744,1015808,1082401,2164802,8659208,32641156]
def z516 : List Nat := [6,992,31744,1015808,1082401,2164802,8659208,32674981]
def z517 : List Nat := [6,992,31744,1015808,1082401,2164802,9412872,32641156]
def z518 : List Nat := [6,992,31744,1015808,1082401,2164831,4329604,8388608]
def z519 : List Nat := [6,992,31744,1015808,1082401,2164831,8659208,32641156]
def z520 : List Nat := [6,992,31744,1015808,1082401,3115074,4329604,8388608]
def z521 : List Nat := [6,992,31744,1015808,1082401,3115074,8659208,32641156]
def z522 : List Nat := [6,992,31744,1015808,1082401,4329604,8388608,10553410]
def z523 : List Nat := [6,992,31744,1015808,1082401,4329604,8388608,32573506]
def z524 : List Nat := [6,992,31744,1015808,1082401,4329604,8659208,10553410]
def z525 : List Nat := [6,992,31744,1015808,1082401,4329604,8659208,32573506]
def z526 : List Nat := [6,992,31744,1015808,1082401,4329604,8659944,32573506]
def z527 : List Nat := [6,992,31744,1015808,1082401,4329604,8682760,32573506]
def z528 : List Nat := [6,992,31744,1015808,1082401,4329631,8659208,32573506]
def z529 : List Nat := [6,992,31744,1015808,1082401,4330468,8659208,32573506]
def z530 : List Nat := [6,992,31744,1015808,1082401,4357252,8659208,32573506]
def z531 : List Nat := [6,992,31744,1015808,1082401,5412005,8659208,32573506]
def z532 : List Nat := [6,992,31744,1015808,1082401,8659208,32573506,32641156]
def z533 : List Nat := [6,992,31744,1015808,1082431,2164802,4329604,8388608]
def z534 : List Nat := [6,992,31744,1015808,1082431,2164802,8659208,32641156]
def z535 : List Nat := [6,992,31744,1015808,1082431,4329604,8659208,32573506]
def z536 : List Nat := [6,992,31744,1015808,1083361,2164802,4329604,8388608]
def z537 : List Nat := [6,992,31744,1015808,1083361,2164802,8659208,32641156]
def z538 : List Nat := [6,992,31744,1015808,1083361,4329604,8659208,32573506]
def z539 : List Nat := [6,992,31744,1015808,1213473,2164802,8659208,32505856]
def z540 : List Nat := [6,992,31744,1015808,2164802,4329604,8388608,9471009]
def z541 : List Nat := [6,992,31744,1015808,2164802,4329604,8388608,32539681]
def z542 : List Nat := [6,992,31744,1015808,2164802,4329604,8659208,9471009]
def z543 : List Nat := [6,992,31744,1015808,2164802,4329604,8659208,32539681]
def z544 : List Nat := [6,992,31744,1015808,2164802,4329604,8682760,32539681]
def z545 : List Nat := [6,992,31744,1015808,2164802,4329604,9412872,32539681]
def z546 : List Nat := [6,992,31744,1015808,2164802,4329631,8659208,32539681]
def z547 : List Nat := [6,992,31744,1015808,2164802,4330468,8659208,32539681]
def z548 : List Nat := [6,992,31744,1015808,2164802,4357252,8659208,32539681]
def z549 : List Nat := [6,992,31744,1015808,2164802,5412005,8659208,32539681]
def z550 : List Nat := [6,992,31744,1015808,2164802,8659208,32539681,32641156]
def z551 : List Nat := [6,992,31744,1015808,2164802,8659208,32539681,32674981]
def z552 : List Nat := [6,992,31744,1015808,2164831,4329604,8659208,32539681]
def z553 : List Nat := [6,992,31744,1015808,3115074,4329604,8659208,32539681]
def z554 : List Nat := [6,992,31744,1015808,4329604,8659208,32539681,32573506]
def z555 : List Nat := [6,992,31744,1082401,2164802,3115074,4329604,8388608]
def z556 : List Nat := [6,992,31744,1082401,2164802,4329604,8388608,9404416]
def z557 : List Nat := [6,992,31744,1082401,2164802,4329604,8388608,9412872]
def z558 : List Nat := [6,992,31744,1082401,2164802,4329604,8388608,17809936]
def z559 : List Nat := [6,992,31744,1082401,2164802,4329604,9404416,32505856]
def z560 : List Nat := [6,992,31744,1082401,2164802,4329604,9412872,32505856]
def z561 : List Nat := [6,992,31744,1082401,2164802,4329604,9412872,32539681]
def z562 : List Nat := [6,992,31744,1082401,2164802,4329604,9412872,32641156]
def z563 : List Nat := [6,992,31744,1082401,2164802,5412005,9412872,32505856]
def z564 : List Nat := [6,992,31744,1082401,2164802,8659208,9412872,32641156]
def z565 : List Nat := [6,992,31744,1082401,2164802,9412872,17318416,32641156]
def z566 : List Nat := [6,992,31744,1082401,2164802,9412872,32505856,32641156]
def z567 : List Nat := [6,992,31744,1082401,2164802,9412872,32641156]
def z568 : List Nat := [6,992,31744,1082401,2164831,4329604,9412872,32505856]
def z569 : List Nat := [6,992,31744,1082401,3115074,4329604,8388608]
def z570 : List Nat := [6,992,31744,1082401,3115074,4329604,8388608,8659208]
def z571 : List Nat := [6,992,31744,1082401,3115074,4329604,8388608,17318416]
def z572 : List Nat := [6,992,31744,1082401,3115074,4329604,8388608,32505856]
def z573 : List Nat := [6,992,31744,1082401,3115074,4329604,8659208,32505856]
def z574 : List Nat := [6,992,31744,1082401,3115074,4329604,8659208,32539681]
def z575 : List Nat := [6,992,31744,1082401,3115074,4329604,8659208,32573506]
def z576 : List Nat := [6,992,31744,1082401,3115074,4329604,8659208,32641156]
def z577 : List Nat := [6,992,31744,1082401,3115074,4329604,8659208,33047056]
def z578 : List Nat := [6,992,31744,1082401,3115074,4329604,8659231,32505856]
def z579 : List Nat := [6,992,31744,1082401,3115074,4329604,8659944,32505856]
def z580 : List Nat := [6,992,31744,1082401,3115074,4329604,8682760,32505856]
def z581 : List Nat := [6,992,31744,1082401,3115074,4329604,9412872,32505856]
def z582 : List Nat := [6,992,31744,1082401,3115074,4330468,8659208,32505856]
def z583 : List Nat := [6,992,31744,1082401,3115074,4357252,8659208,32505856]
def z584 : List Nat := [6,992,31744,1082401,3115074,5412005,8659208,32505856]
def z585 : List Nat := [6,992,31744,1082401,4329604,8659208,9412872,32573506]
def z586 : List Nat := [6,992,31744,1082401,4329604,8659208,17809936,32573506]
def z587 : List Nat := [6,992,31744,1082401,4329604,9412872,32505856,32573506]
def z588 : List Nat := [6,992,31744,1083361,3115074,4329604,8659208,32505856]
def z589 : List Nat := [6,992,31744,2164802,4329604,8659208,9412872,32539681]
def z590 : List Nat := [6,992,31744,2164802,4329604,9412872,17318416,32539681]
def z591 : List Nat := [6,992,31744,2164802,4329604,9412872,32505856,32539681]
def z592 : List Nat := [6,992,31744,2164802,4329604,9412872,32539681]
def z593 : List Nat := [6,992,131072,1015808,1082401,2164802,8682760,32505856]
def z594 : List Nat := [6,992,162816,1015808,1082401,2164802,8659208,32505856]
def z595 : List Nat := [6,992,1015808,1082401,2164802,4329604,4357252,8388608]
def z596 : List Nat := [6,992,1015808,1082401,2164802,4329604,8388608,8420352]
def z597 : List Nat := [6,992,1015808,1082401,2164802,4329604,8388608,8682760]
def z598 : List Nat := [6,992,1015808,1082401,2164802,4329604,8388608,17333776]
def z599 : List Nat := [6,992,1015808,1082401,2164802,4329604,8420352,32505856]
def z600 : List Nat := [6,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z601 : List Nat := [6,992,1015808,1082401,2164802,4329604,8682760,32539681]
def z602 : List Nat := [6,992,1015808,1082401,2164802,4329604,8682760,32573506]
def z603 : List Nat := [6,992,1015808,1082401,2164802,4329631,8682760,32505856]
def z604 : List Nat := [6,992,1015808,1082401,2164802,4330468,8682760,32505856]
def z605 : List Nat := [6,992,1015808,1082401,2164802,4357252,8388608]
def z606 : List Nat := [6,992,1015808,1082401,2164802,4357252,8388608,8659208]
def z607 : List Nat := [6,992,1015808,1082401,2164802,4357252,8388608,17318416]
def z608 : List Nat := [6,992,1015808,1082401,2164802,4357252,8388608,32505856]
def z609 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659208,32505856]
def z610 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659208,32539681]
def z611 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659208,32573506]
def z612 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659208,32641156]
def z613 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659208,33047056]
def z614 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659231,32505856]
def z615 : List Nat := [6,992,1015808,1082401,2164802,4357252,8659944,32505856]
def z616 : List Nat := [6,992,1015808,1082401,2164802,4357252,8682760,32505856]
def z617 : List Nat := [6,992,1015808,1082401,2164802,4357252,9412872,32505856]
def z618 : List Nat := [6,992,1015808,1082401,2164802,5412005,8682760,32505856]
def z619 : List Nat := [6,992,1015808,1082401,2164802,8659208,8682760,32641156]
def z620 : List Nat := [6,992,1015808,1082401,2164802,8659208,17333776,32641156]
def z621 : List Nat := [6,992,1015808,1082401,2164802,8682760,32505856,32641156]
def z622 : List Nat := [6,992,1015808,1082401,3115074,4357252,8659208,32505856]
def z623 : List Nat := [6,992,1015808,1082401,4329604,8659208,8682760,32573506]
def z624 : List Nat := [6,992,1015808,1082401,4329604,8682760,17318416,32573506]
def z625 : List Nat := [6,992,1015808,1082401,4329604,8682760,32505856,32573506]
def z626 : List Nat := [6,992,1015808,1082401,4329604,8682760,32573506]
def z627 : List Nat := [6,992,1015808,2164802,4329604,8659208,8682760,32539681]
def z628 : List Nat := [6,992,1015808,2164802,4329604,8682760,17318416,32539681]
def z629 : List Nat := [6,992,1015808,2164802,4329604,8682760,32505856,32539681]
def z630 : List Nat := [6,992,1015808,2164802,4329604,8682760,32539681]
def z631 : List Nat := [6,992,1082401,2164802,3115074,4329604,8682760,32505856]
def z632 : List Nat := [6,992,1082401,2164802,3115074,4357252,8659208,32505856]
def z633 : List Nat := [6,992,1082401,2164802,4329604,4357252,9412872,32505856]
def z634 : List Nat := [6,992,1082401,2164802,4329604,8682760,9412872,32505856]
def z635 : List Nat := [6,992,1082401,2164802,4329604,8682760,17809936,32505856]
def z636 : List Nat := [6,992,1082401,2164802,4329604,9412872,17333776,32505856]
def z637 : List Nat := [6,992,1082401,3115074,4329604,4357252,8659208,32505856]
def z638 : List Nat := [6,992,1082401,3115074,4357252,8659208,17318416,32505856]
def z639 : List Nat := [6,992,1082401,3115074,4357252,8659208,32505856]
def z640 : List Nat := [6,2112,31744,1015808,1082401,4329604,8659208,32505856]
def z641 : List Nat := [6,31744,32736,1015808,1082401,2164802,4329604,8388608]
def z642 : List Nat := [6,31744,32736,1015808,1082401,2164802,8659208,32641156]
def z643 : List Nat := [6,31744,32736,1015808,1082401,4329604,8659208,32573506]
def z644 : List Nat := [6,31744,32736,1015808,2164802,4329604,8659208,32539681]
def z645 : List Nat := [6,31744,32736,1082401,2164802,4329604,9412872,32505856]
def z646 : List Nat := [6,31744,32736,1082401,3115074,4329604,8659208,32505856]
def z647 : List Nat := [6,31744,131072,1015808,1082401,2164802,8659944,32505856]
def z648 : List Nat := [6,31744,131072,1015808,1083361,2164802,8659208,32505856]
def z649 : List Nat := [6,31744,132064,1015808,1082401,2164802,8659208,32505856]
def z650 : List Nat := [6,31744,1015808,1082401,1083361,2164802,4329604,8388608]
def z651 : List Nat := [6,31744,1015808,1082401,1083361,2164802,8659208,32641156]
def z652 : List Nat := [6,31744,1015808,1082401,2164802,4329604,4330468,8388608]
def z653 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8388608,8389600]
def z654 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8388608,8659944]
def z655 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8388608,17318896]
def z656 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8389600,32505856]
def z657 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8659272,32505856]
def z658 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z659 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8659944,32573506]
def z660 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8683496,32505856]
def z661 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659944,32505856]
def z662 : List Nat := [6,31744,1015808,1082401,2164802,4329668,8659208,32505856]
def z663 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8388608]
def z664 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8388608,8659208]
def z665 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8388608,17318416]
def z666 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8388608,32505856]
def z667 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z668 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659208,32539681]
def z669 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659208,32573506]
def z670 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659208,32641156]
def z671 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659208,33047056]
def z672 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659231,32505856]
def z673 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8659944,32505856]
def z674 : List Nat := [6,31744,1015808,1082401,2164802,4330468,8682760,32505856]
def z675 : List Nat := [6,31744,1015808,1082401,2164802,4330468,9412872,32505856]
def z676 : List Nat := [6,31744,1015808,1082401,2164802,4357252,8659944,32505856]
def z677 : List Nat := [6,31744,1015808,1082401,2164802,4358116,8659208,32505856]
def z678 : List Nat := [6,31744,1015808,1082401,2164802,5412005,8659944,32505856]
def z679 : List Nat := [6,31744,1015808,1082401,2164802,5412837,8659208,32505856]
def z680 : List Nat := [6,31744,1015808,1082401,2164802,8659208,8659944,32641156]
def z681 : List Nat := [6,31744,1015808,1082401,2164802,8659208,17318896,32641156]
def z682 : List Nat := [6,31744,1015808,1082401,2164802,8659944,32505856,32641156]
def z683 : List Nat := [6,31744,1015808,1082401,3115074,4330468,8659208,32505856]
def z684 : List Nat := [6,31744,1015808,1082401,4329604,8659208,8659944,32573506]
def z685 : List Nat := [6,31744,1015808,1082401,4329604,8659944,17318416,32573506]
def z686 : List Nat := [6,31744,1015808,1082401,4329604,8659944,32505856,32573506]
def z687 : List Nat := [6,31744,1015808,1082401,4329604,8659944,32573506]
def z688 : List Nat := [6,31744,1015808,1082431,2164802,4329604,8659944,32505856]
def z689 : List Nat := [6,31744,1015808,1082431,2164802,4330468,8659208,32505856]
def z690 : List Nat := [6,31744,1015808,1082465,2164802,4329604,8659208,32505856]
def z691 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8388608]
def z692 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8388608,8659208]
def z693 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8388608,17318416]
def z694 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8388608,32505856]
def z695 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z696 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,32539681]
def z697 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,32573506]
def z698 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,32641156]
def z699 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,33047056]
def z700 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659231,32505856]
def z701 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659944,32505856]
def z702 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8682760,32505856]
def z703 : List Nat := [6,31744,1015808,1083361,2164802,4329604,9412872,32505856]
def z704 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z705 : List Nat := [6,31744,1015808,1083361,2164802,4330468,8659208,32505856]
def z706 : List Nat := [6,31744,1015808,1083361,2164802,4357252,8659208,32505856]
def z707 : List Nat := [6,31744,1015808,1083361,2164802,5412005,8659208,32505856]
def z708 : List Nat := [6,31744,1015808,1083361,2164802,5412837,8659208,32505856]
def z709 : List Nat := [6,31744,1015808,1083361,2164802,8659208,17318416,32641156]
def z710 : List Nat := [6,31744,1015808,1083361,2164802,8659208,32505856,32641156]
def z711 : List Nat := [6,31744,1015808,1083361,2164802,8659208,32641156]
def z712 : List Nat := [6,31744,1015808,1083361,3115074,4329604,8659208,32505856]
def z713 : List Nat := [6,31744,1015808,2164802,4329604,4330468,8659208,32539681]
def z714 : List Nat := [6,31744,1015808,2164802,4329604,8659208,8659944,32539681]
def z715 : List Nat := [6,31744,1015808,2164802,4329604,8659208,17318896,32539681]
def z716 : List Nat := [6,31744,1015808,2164802,4329604,8659944,32505856,32539681]
def z717 : List Nat := [6,31744,1015808,2164802,4330468,8659208,17318416,32539681]
def z718 : List Nat := [6,31744,1015808,2164802,4330468,8659208,32505856,32539681]
def z719 : List Nat := [6,31744,1015808,2164802,4330468,8659208,32539681]
def z720 : List Nat := [6,31744,1082401,1083361,2164802,4329604,9412872,32505856]
def z721 : List Nat := [6,31744,1082401,1083361,3115074,4329604,8659208,32505856]
def z722 : List Nat := [6,31744,1082401,2164802,3115074,4329604,8659944,32505856]
def z723 : List Nat := [6,31744,1082401,2164802,3115074,4330468,8659208,32505856]
def z724 : List Nat := [6,31744,1082401,2164802,4329604,4330468,9412872,32505856]
def z725 : List Nat := [6,31744,1082401,2164802,4329604,8659944,9412872,32505856]
def z726 : List Nat := [6,31744,1082401,2164802,4329604,8659944,17809936,32505856]
def z727 : List Nat := [6,31744,1082401,2164802,4329604,9412872,17318896,32505856]
def z728 : List Nat := [6,31744,1082401,3115074,4329604,4330468,8659208,32505856]
def z729 : List Nat := [6,31744,1082401,3115074,4330468,8659208,17318416,32505856]
def z730 : List Nat := [6,31744,1082401,3115074,4330468,8659208,32505856]
def z731 : List Nat := [6,31744,1083361,2164802,3115074,4329604,8659208,32505856]
def z732 : List Nat := [6,31744,1083361,3115074,4329604,8659208,17318416,32505856]
def z733 : List Nat := [6,31744,1083361,3115074,4329604,8659208,32505856]
def z734 : List Nat := [6,31808,1015808,1082401,2164802,4329604,8659208,32505856]
def z735 : List Nat := [6,32736,1015808,1082401,2164802,4329604,8682760,32505856]
def z736 : List Nat := [6,32736,1015808,1082401,2164802,4357252,8659208,32505856]
def z737 : List Nat := [6,1015808,1082401,1083361,2164802,4329604,8682760,32505856]
def z738 : List Nat := [6,1015808,1082401,1083361,2164802,4357252,8659208,32505856]
def z739 : List Nat := [6,1015808,1082401,2164802,4329604,4330468,8682760,32505856]
def z740 : List Nat := [6,1015808,1082401,2164802,4329604,4357252,8659944,32505856]
def z741 : List Nat := [6,1015808,1082401,2164802,4329604,8659944,8682760,32505856]
def z742 : List Nat := [6,1015808,1082401,2164802,4329604,8659944,17333776,32505856]
def z743 : List Nat := [6,1015808,1082401,2164802,4329604,8682760,8683496,32505856]
def z744 : List Nat := [6,1015808,1082401,2164802,4329604,8682760,17318896,32505856]
def z745 : List Nat := [6,1015808,1082401,2164802,4330468,4357252,8659208,32505856]
def z746 : List Nat := [6,1015808,1082401,2164802,4330468,8659208,8682760,32505856]
def z747 : List Nat := [6,1015808,1082401,2164802,4330468,8659208,17333776,32505856]
def z748 : List Nat := [6,1015808,1082401,2164802,4330468,8682760,17318416,32505856]
def z749 : List Nat := [6,1015808,1082401,2164802,4330468,8682760,32505856]
def z750 : List Nat := [6,1015808,1082401,2164802,4357252,4358116,8659208,32505856]
def z751 : List Nat := [6,1015808,1082401,2164802,4357252,8659208,8659944,32505856]
def z752 : List Nat := [6,1015808,1082401,2164802,4357252,8659208,17318896,32505856]
def z753 : List Nat := [6,1015808,1082401,2164802,4357252,8659944,17318416,32505856]
def z754 : List Nat := [6,1015808,1082401,2164802,4357252,8659944,32505856]
def z755 : List Nat := [7,31,992,31744,1015808,1082401,2164802,4329604,8388608]
def z756 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32641156]
def z757 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8659208,32573506]
def z758 : List Nat := [7,31,992,31744,1015808,2164802,4329604,8659208,32539681]
def z759 : List Nat := [7,31,992,31744,1082401,2164802,4329604,9412872,32505856]
def z760 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,32505856]
def z761 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z762 : List Nat := [7,31,992,1015808,1082401,2164802,4357252,8659208,32505856]
def z763 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z764 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z765 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z766 : List Nat := [7,64,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z767 : List Nat := [7,992,31744,131072,1015808,1082401,2164802,8659208,32505856]
def z768 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8388608]
def z769 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8388608,8659208]
def z770 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8388608,17318416]
def z771 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8388608,32505856]
def z772 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z773 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,32539681]
def z774 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,32573506]
def z775 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,32641156]
def z776 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,33047056]
def z777 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z778 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z779 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8682760,32505856]
def z780 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,9412872,32505856]
def z781 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z782 : List Nat := [7,992,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z783 : List Nat := [7,992,31744,1015808,1082401,2164802,4357252,8659208,32505856]
def z784 : List Nat := [7,992,31744,1015808,1082401,2164802,5412005,8659208,32505856]
def z785 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,17318416,32641156]
def z786 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,32505856,32641156]
def z787 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,32641156]
def z788 : List Nat := [7,992,31744,1015808,1082401,2164831,4329604,8659208,32505856]
def z789 : List Nat := [7,992,31744,1015808,1082401,3115074,4329604,8659208,32505856]
def z790 : List Nat := [7,992,31744,1015808,1082401,4329604,8659208,17318416,32573506]
def z791 : List Nat := [7,992,31744,1015808,1082401,4329604,8659208,32505856,32573506]
def z792 : List Nat := [7,992,31744,1015808,1082401,4329604,8659208,32573506]
def z793 : List Nat := [7,992,31744,1015808,1082431,2164802,4329604,8659208,32505856]
def z794 : List Nat := [7,992,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z795 : List Nat := [7,992,31744,1015808,2164802,4329604,8659208,17318416,32539681]
def z796 : List Nat := [7,992,31744,1015808,2164802,4329604,8659208,32505856,32539681]
def z797 : List Nat := [7,992,31744,1015808,2164802,4329604,8659208,32539681]
def z798 : List Nat := [7,992,31744,1082401,2164802,3115074,4329604,8659208,32505856]
def z799 : List Nat := [7,992,31744,1082401,2164802,4329604,8659208,9412872,32505856]
def z800 : List Nat := [7,992,31744,1082401,2164802,4329604,8659208,17809936,32505856]
def z801 : List Nat := [7,992,31744,1082401,2164802,4329604,9412872,17318416,32505856]
def z802 : List Nat := [7,992,31744,1082401,2164802,4329604,9412872,32505856]
def z803 : List Nat := [7,992,31744,1082401,3115074,4329604,8659208,17318416,32505856]
def z804 : List Nat := [7,992,31744,1082401,3115074,4329604,8659208,32505856]
def z805 : List Nat := [7,992,1015808,1082401,2164802,4329604,4357252,8659208,32505856]
def z806 : List Nat := [7,992,1015808,1082401,2164802,4329604,8659208,8682760,32505856]
def z807 : List Nat := [7,992,1015808,1082401,2164802,4329604,8659208,17333776,32505856]
def z808 : List Nat := [7,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856]
def z809 : List Nat := [7,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z810 : List Nat := [7,992,1015808,1082401,2164802,4357252,8659208,17318416,32505856]
def z811 : List Nat := [7,992,1015808,1082401,2164802,4357252,8659208,32505856]
def z812 : List Nat := [7,31744,32736,1015808,1082401,2164802,4329604,8659208,32505856]
def z813 : List Nat := [7,31744,1015808,1082401,1083361,2164802,4329604,8659208,32505856]
def z814 : List Nat := [7,31744,1015808,1082401,2164802,4329604,4330468,8659208,32505856]
def z815 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659208,8659944,32505856]
def z816 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856]
def z817 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856]
def z818 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z819 : List Nat := [7,31744,1015808,1082401,2164802,4330468,8659208,17318416,32505856]
def z820 : List Nat := [7,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z821 : List Nat := [7,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856]
def z822 : List Nat := [7,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z823 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z824 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856]
def z825 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T_ : BT := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z0 .lf) z1 (.nd .lf z2 .lf)) z3 (.nd (.nd .lf z4 .lf) z5 .lf)) z6 (.nd (.nd (.nd .lf z7 .lf) z8 .lf) z9 (.nd (.nd .lf z10 .lf) z11 .lf))) z12 (.nd (.nd (.nd (.nd .lf z13 .lf) z14 (.nd .lf z15 .lf)) z16 (.nd (.nd .lf z17 .lf) z18 .lf)) z19 (.nd (.nd (.nd .lf z20 .lf) z21 .lf) z22 (.nd (.nd .lf z23 .lf) z24 .lf)))) z25 (.nd (.nd (.nd (.nd (.nd .lf z26 .lf) z27 (.nd .lf z28 .lf)) z29 (.nd (.nd .lf z30 .lf) z31 .lf)) z32 (.nd (.nd (.nd .lf z33 .lf) z34 .lf) z35 (.nd (.nd .lf z36 .lf) z37 .lf))) z38 (.nd (.nd (.nd (.nd .lf z39 .lf) z40 (.nd .lf z41 .lf)) z42 (.nd (.nd .lf z43 .lf) z44 .lf)) z45 (.nd (.nd (.nd .lf z46 .lf) z47 .lf) z48 (.nd (.nd .lf z49 .lf) z50 .lf))))) z51 (.nd (.nd (.nd (.nd (.nd (.nd .lf z52 .lf) z53 (.nd .lf z54 .lf)) z55 (.nd (.nd .lf z56 .lf) z57 .lf)) z58 (.nd (.nd (.nd .lf z59 .lf) z60 .lf) z61 (.nd (.nd .lf z62 .lf) z63 .lf))) z64 (.nd (.nd (.nd (.nd .lf z65 .lf) z66 (.nd .lf z67 .lf)) z68 (.nd (.nd .lf z69 .lf) z70 .lf)) z71 (.nd (.nd (.nd .lf z72 .lf) z73 .lf) z74 (.nd (.nd .lf z75 .lf) z76 .lf)))) z77 (.nd (.nd (.nd (.nd (.nd .lf z78 .lf) z79 (.nd .lf z80 .lf)) z81 (.nd (.nd .lf z82 .lf) z83 .lf)) z84 (.nd (.nd (.nd .lf z85 .lf) z86 .lf) z87 (.nd (.nd .lf z88 .lf) z89 .lf))) z90 (.nd (.nd (.nd (.nd .lf z91 .lf) z92 (.nd .lf z93 .lf)) z94 (.nd (.nd .lf z95 .lf) z96 .lf)) z97 (.nd (.nd (.nd .lf z98 .lf) z99 .lf) z100 (.nd (.nd .lf z101 .lf) z102 .lf)))))) z103 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z104 .lf) z105 (.nd .lf z106 .lf)) z107 (.nd (.nd .lf z108 .lf) z109 .lf)) z110 (.nd (.nd (.nd .lf z111 .lf) z112 .lf) z113 (.nd (.nd .lf z114 .lf) z115 .lf))) z116 (.nd (.nd (.nd (.nd .lf z117 .lf) z118 (.nd .lf z119 .lf)) z120 (.nd (.nd .lf z121 .lf) z122 .lf)) z123 (.nd (.nd (.nd .lf z124 .lf) z125 .lf) z126 (.nd (.nd .lf z127 .lf) z128 .lf)))) z129 (.nd (.nd (.nd (.nd (.nd .lf z130 .lf) z131 (.nd .lf z132 .lf)) z133 (.nd (.nd .lf z134 .lf) z135 .lf)) z136 (.nd (.nd (.nd .lf z137 .lf) z138 .lf) z139 (.nd (.nd .lf z140 .lf) z141 .lf))) z142 (.nd (.nd (.nd (.nd .lf z143 .lf) z144 (.nd .lf z145 .lf)) z146 (.nd (.nd .lf z147 .lf) z148 .lf)) z149 (.nd (.nd (.nd .lf z150 .lf) z151 .lf) z152 (.nd (.nd .lf z153 .lf) z154 .lf))))) z155 (.nd (.nd (.nd (.nd (.nd (.nd .lf z156 .lf) z157 (.nd .lf z158 .lf)) z159 (.nd (.nd .lf z160 .lf) z161 .lf)) z162 (.nd (.nd (.nd .lf z163 .lf) z164 .lf) z165 (.nd (.nd .lf z166 .lf) z167 .lf))) z168 (.nd (.nd (.nd (.nd .lf z169 .lf) z170 (.nd .lf z171 .lf)) z172 (.nd (.nd .lf z173 .lf) z174 .lf)) z175 (.nd (.nd (.nd .lf z176 .lf) z177 .lf) z178 (.nd (.nd .lf z179 .lf) z180 .lf)))) z181 (.nd (.nd (.nd (.nd (.nd .lf z182 .lf) z183 (.nd .lf z184 .lf)) z185 (.nd (.nd .lf z186 .lf) z187 .lf)) z188 (.nd (.nd (.nd .lf z189 .lf) z190 .lf) z191 (.nd (.nd .lf z192 .lf) z193 .lf))) z194 (.nd (.nd (.nd (.nd .lf z195 .lf) z196 .lf) z197 (.nd (.nd .lf z198 .lf) z199 .lf)) z200 (.nd (.nd (.nd .lf z201 .lf) z202 .lf) z203 (.nd (.nd .lf z204 .lf) z205 .lf))))))) z206 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z207 .lf) z208 (.nd .lf z209 .lf)) z210 (.nd (.nd .lf z211 .lf) z212 .lf)) z213 (.nd (.nd (.nd .lf z214 .lf) z215 .lf) z216 (.nd (.nd .lf z217 .lf) z218 .lf))) z219 (.nd (.nd (.nd (.nd .lf z220 .lf) z221 (.nd .lf z222 .lf)) z223 (.nd (.nd .lf z224 .lf) z225 .lf)) z226 (.nd (.nd (.nd .lf z227 .lf) z228 .lf) z229 (.nd (.nd .lf z230 .lf) z231 .lf)))) z232 (.nd (.nd (.nd (.nd (.nd .lf z233 .lf) z234 (.nd .lf z235 .lf)) z236 (.nd (.nd .lf z237 .lf) z238 .lf)) z239 (.nd (.nd (.nd .lf z240 .lf) z241 .lf) z242 (.nd (.nd .lf z243 .lf) z244 .lf))) z245 (.nd (.nd (.nd (.nd .lf z246 .lf) z247 (.nd .lf z248 .lf)) z249 (.nd (.nd .lf z250 .lf) z251 .lf)) z252 (.nd (.nd (.nd .lf z253 .lf) z254 .lf) z255 (.nd (.nd .lf z256 .lf) z257 .lf))))) z258 (.nd (.nd (.nd (.nd (.nd (.nd .lf z259 .lf) z260 (.nd .lf z261 .lf)) z262 (.nd (.nd .lf z263 .lf) z264 .lf)) z265 (.nd (.nd (.nd .lf z266 .lf) z267 .lf) z268 (.nd (.nd .lf z269 .lf) z270 .lf))) z271 (.nd (.nd (.nd (.nd .lf z272 .lf) z273 (.nd .lf z274 .lf)) z275 (.nd (.nd .lf z276 .lf) z277 .lf)) z278 (.nd (.nd (.nd .lf z279 .lf) z280 .lf) z281 (.nd (.nd .lf z282 .lf) z283 .lf)))) z284 (.nd (.nd (.nd (.nd (.nd .lf z285 .lf) z286 (.nd .lf z287 .lf)) z288 (.nd (.nd .lf z289 .lf) z290 .lf)) z291 (.nd (.nd (.nd .lf z292 .lf) z293 .lf) z294 (.nd (.nd .lf z295 .lf) z296 .lf))) z297 (.nd (.nd (.nd (.nd .lf z298 .lf) z299 (.nd .lf z300 .lf)) z301 (.nd (.nd .lf z302 .lf) z303 .lf)) z304 (.nd (.nd (.nd .lf z305 .lf) z306 .lf) z307 (.nd (.nd .lf z308 .lf) z309 .lf)))))) z310 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z311 .lf) z312 (.nd .lf z313 .lf)) z314 (.nd (.nd .lf z315 .lf) z316 .lf)) z317 (.nd (.nd (.nd .lf z318 .lf) z319 .lf) z320 (.nd (.nd .lf z321 .lf) z322 .lf))) z323 (.nd (.nd (.nd (.nd .lf z324 .lf) z325 (.nd .lf z326 .lf)) z327 (.nd (.nd .lf z328 .lf) z329 .lf)) z330 (.nd (.nd (.nd .lf z331 .lf) z332 .lf) z333 (.nd (.nd .lf z334 .lf) z335 .lf)))) z336 (.nd (.nd (.nd (.nd (.nd .lf z337 .lf) z338 (.nd .lf z339 .lf)) z340 (.nd (.nd .lf z341 .lf) z342 .lf)) z343 (.nd (.nd (.nd .lf z344 .lf) z345 .lf) z346 (.nd (.nd .lf z347 .lf) z348 .lf))) z349 (.nd (.nd (.nd (.nd .lf z350 .lf) z351 (.nd .lf z352 .lf)) z353 (.nd (.nd .lf z354 .lf) z355 .lf)) z356 (.nd (.nd (.nd .lf z357 .lf) z358 .lf) z359 (.nd (.nd .lf z360 .lf) z361 .lf))))) z362 (.nd (.nd (.nd (.nd (.nd (.nd .lf z363 .lf) z364 (.nd .lf z365 .lf)) z366 (.nd (.nd .lf z367 .lf) z368 .lf)) z369 (.nd (.nd (.nd .lf z370 .lf) z371 .lf) z372 (.nd (.nd .lf z373 .lf) z374 .lf))) z375 (.nd (.nd (.nd (.nd .lf z376 .lf) z377 (.nd .lf z378 .lf)) z379 (.nd (.nd .lf z380 .lf) z381 .lf)) z382 (.nd (.nd (.nd .lf z383 .lf) z384 .lf) z385 (.nd (.nd .lf z386 .lf) z387 .lf)))) z388 (.nd (.nd (.nd (.nd (.nd .lf z389 .lf) z390 (.nd .lf z391 .lf)) z392 (.nd (.nd .lf z393 .lf) z394 .lf)) z395 (.nd (.nd (.nd .lf z396 .lf) z397 .lf) z398 (.nd (.nd .lf z399 .lf) z400 .lf))) z401 (.nd (.nd (.nd (.nd .lf z402 .lf) z403 .lf) z404 (.nd (.nd .lf z405 .lf) z406 .lf)) z407 (.nd (.nd (.nd .lf z408 .lf) z409 .lf) z410 (.nd (.nd .lf z411 .lf) z412 .lf)))))))) z413 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z414 .lf) z415 (.nd .lf z416 .lf)) z417 (.nd (.nd .lf z418 .lf) z419 .lf)) z420 (.nd (.nd (.nd .lf z421 .lf) z422 .lf) z423 (.nd (.nd .lf z424 .lf) z425 .lf))) z426 (.nd (.nd (.nd (.nd .lf z427 .lf) z428 (.nd .lf z429 .lf)) z430 (.nd (.nd .lf z431 .lf) z432 .lf)) z433 (.nd (.nd (.nd .lf z434 .lf) z435 .lf) z436 (.nd (.nd .lf z437 .lf) z438 .lf)))) z439 (.nd (.nd (.nd (.nd (.nd .lf z440 .lf) z441 (.nd .lf z442 .lf)) z443 (.nd (.nd .lf z444 .lf) z445 .lf)) z446 (.nd (.nd (.nd .lf z447 .lf) z448 .lf) z449 (.nd (.nd .lf z450 .lf) z451 .lf))) z452 (.nd (.nd (.nd (.nd .lf z453 .lf) z454 (.nd .lf z455 .lf)) z456 (.nd (.nd .lf z457 .lf) z458 .lf)) z459 (.nd (.nd (.nd .lf z460 .lf) z461 .lf) z462 (.nd (.nd .lf z463 .lf) z464 .lf))))) z465 (.nd (.nd (.nd (.nd (.nd (.nd .lf z466 .lf) z467 (.nd .lf z468 .lf)) z469 (.nd (.nd .lf z470 .lf) z471 .lf)) z472 (.nd (.nd (.nd .lf z473 .lf) z474 .lf) z475 (.nd (.nd .lf z476 .lf) z477 .lf))) z478 (.nd (.nd (.nd (.nd .lf z479 .lf) z480 (.nd .lf z481 .lf)) z482 (.nd (.nd .lf z483 .lf) z484 .lf)) z485 (.nd (.nd (.nd .lf z486 .lf) z487 .lf) z488 (.nd (.nd .lf z489 .lf) z490 .lf)))) z491 (.nd (.nd (.nd (.nd (.nd .lf z492 .lf) z493 (.nd .lf z494 .lf)) z495 (.nd (.nd .lf z496 .lf) z497 .lf)) z498 (.nd (.nd (.nd .lf z499 .lf) z500 .lf) z501 (.nd (.nd .lf z502 .lf) z503 .lf))) z504 (.nd (.nd (.nd (.nd .lf z505 .lf) z506 (.nd .lf z507 .lf)) z508 (.nd (.nd .lf z509 .lf) z510 .lf)) z511 (.nd (.nd (.nd .lf z512 .lf) z513 .lf) z514 (.nd (.nd .lf z515 .lf) z516 .lf)))))) z517 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z518 .lf) z519 (.nd .lf z520 .lf)) z521 (.nd (.nd .lf z522 .lf) z523 .lf)) z524 (.nd (.nd (.nd .lf z525 .lf) z526 .lf) z527 (.nd (.nd .lf z528 .lf) z529 .lf))) z530 (.nd (.nd (.nd (.nd .lf z531 .lf) z532 (.nd .lf z533 .lf)) z534 (.nd (.nd .lf z535 .lf) z536 .lf)) z537 (.nd (.nd (.nd .lf z538 .lf) z539 .lf) z540 (.nd (.nd .lf z541 .lf) z542 .lf)))) z543 (.nd (.nd (.nd (.nd (.nd .lf z544 .lf) z545 (.nd .lf z546 .lf)) z547 (.nd (.nd .lf z548 .lf) z549 .lf)) z550 (.nd (.nd (.nd .lf z551 .lf) z552 .lf) z553 (.nd (.nd .lf z554 .lf) z555 .lf))) z556 (.nd (.nd (.nd (.nd .lf z557 .lf) z558 (.nd .lf z559 .lf)) z560 (.nd (.nd .lf z561 .lf) z562 .lf)) z563 (.nd (.nd (.nd .lf z564 .lf) z565 .lf) z566 (.nd (.nd .lf z567 .lf) z568 .lf))))) z569 (.nd (.nd (.nd (.nd (.nd (.nd .lf z570 .lf) z571 (.nd .lf z572 .lf)) z573 (.nd (.nd .lf z574 .lf) z575 .lf)) z576 (.nd (.nd (.nd .lf z577 .lf) z578 .lf) z579 (.nd (.nd .lf z580 .lf) z581 .lf))) z582 (.nd (.nd (.nd (.nd .lf z583 .lf) z584 (.nd .lf z585 .lf)) z586 (.nd (.nd .lf z587 .lf) z588 .lf)) z589 (.nd (.nd (.nd .lf z590 .lf) z591 .lf) z592 (.nd (.nd .lf z593 .lf) z594 .lf)))) z595 (.nd (.nd (.nd (.nd (.nd .lf z596 .lf) z597 (.nd .lf z598 .lf)) z599 (.nd (.nd .lf z600 .lf) z601 .lf)) z602 (.nd (.nd (.nd .lf z603 .lf) z604 .lf) z605 (.nd (.nd .lf z606 .lf) z607 .lf))) z608 (.nd (.nd (.nd (.nd .lf z609 .lf) z610 .lf) z611 (.nd (.nd .lf z612 .lf) z613 .lf)) z614 (.nd (.nd (.nd .lf z615 .lf) z616 .lf) z617 (.nd (.nd .lf z618 .lf) z619 .lf))))))) z620 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z621 .lf) z622 (.nd .lf z623 .lf)) z624 (.nd (.nd .lf z625 .lf) z626 .lf)) z627 (.nd (.nd (.nd .lf z628 .lf) z629 .lf) z630 (.nd (.nd .lf z631 .lf) z632 .lf))) z633 (.nd (.nd (.nd (.nd .lf z634 .lf) z635 (.nd .lf z636 .lf)) z637 (.nd (.nd .lf z638 .lf) z639 .lf)) z640 (.nd (.nd (.nd .lf z641 .lf) z642 .lf) z643 (.nd (.nd .lf z644 .lf) z645 .lf)))) z646 (.nd (.nd (.nd (.nd (.nd .lf z647 .lf) z648 (.nd .lf z649 .lf)) z650 (.nd (.nd .lf z651 .lf) z652 .lf)) z653 (.nd (.nd (.nd .lf z654 .lf) z655 .lf) z656 (.nd (.nd .lf z657 .lf) z658 .lf))) z659 (.nd (.nd (.nd (.nd .lf z660 .lf) z661 (.nd .lf z662 .lf)) z663 (.nd (.nd .lf z664 .lf) z665 .lf)) z666 (.nd (.nd (.nd .lf z667 .lf) z668 .lf) z669 (.nd (.nd .lf z670 .lf) z671 .lf))))) z672 (.nd (.nd (.nd (.nd (.nd (.nd .lf z673 .lf) z674 (.nd .lf z675 .lf)) z676 (.nd (.nd .lf z677 .lf) z678 .lf)) z679 (.nd (.nd (.nd .lf z680 .lf) z681 .lf) z682 (.nd (.nd .lf z683 .lf) z684 .lf))) z685 (.nd (.nd (.nd (.nd .lf z686 .lf) z687 (.nd .lf z688 .lf)) z689 (.nd (.nd .lf z690 .lf) z691 .lf)) z692 (.nd (.nd (.nd .lf z693 .lf) z694 .lf) z695 (.nd (.nd .lf z696 .lf) z697 .lf)))) z698 (.nd (.nd (.nd (.nd (.nd .lf z699 .lf) z700 (.nd .lf z701 .lf)) z702 (.nd (.nd .lf z703 .lf) z704 .lf)) z705 (.nd (.nd (.nd .lf z706 .lf) z707 .lf) z708 (.nd (.nd .lf z709 .lf) z710 .lf))) z711 (.nd (.nd (.nd (.nd .lf z712 .lf) z713 .lf) z714 (.nd (.nd .lf z715 .lf) z716 .lf)) z717 (.nd (.nd (.nd .lf z718 .lf) z719 .lf) z720 (.nd (.nd .lf z721 .lf) z722 .lf)))))) z723 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z724 .lf) z725 (.nd .lf z726 .lf)) z727 (.nd (.nd .lf z728 .lf) z729 .lf)) z730 (.nd (.nd (.nd .lf z731 .lf) z732 .lf) z733 (.nd (.nd .lf z734 .lf) z735 .lf))) z736 (.nd (.nd (.nd (.nd .lf z737 .lf) z738 (.nd .lf z739 .lf)) z740 (.nd (.nd .lf z741 .lf) z742 .lf)) z743 (.nd (.nd (.nd .lf z744 .lf) z745 .lf) z746 (.nd (.nd .lf z747 .lf) z748 .lf)))) z749 (.nd (.nd (.nd (.nd (.nd .lf z750 .lf) z751 (.nd .lf z752 .lf)) z753 (.nd (.nd .lf z754 .lf) z755 .lf)) z756 (.nd (.nd (.nd .lf z757 .lf) z758 .lf) z759 (.nd (.nd .lf z760 .lf) z761 .lf))) z762 (.nd (.nd (.nd (.nd .lf z763 .lf) z764 (.nd .lf z765 .lf)) z766 (.nd (.nd .lf z767 .lf) z768 .lf)) z769 (.nd (.nd (.nd .lf z770 .lf) z771 .lf) z772 (.nd (.nd .lf z773 .lf) z774 .lf))))) z775 (.nd (.nd (.nd (.nd (.nd (.nd .lf z776 .lf) z777 (.nd .lf z778 .lf)) z779 (.nd (.nd .lf z780 .lf) z781 .lf)) z782 (.nd (.nd (.nd .lf z783 .lf) z784 .lf) z785 (.nd (.nd .lf z786 .lf) z787 .lf))) z788 (.nd (.nd (.nd (.nd .lf z789 .lf) z790 (.nd .lf z791 .lf)) z792 (.nd (.nd .lf z793 .lf) z794 .lf)) z795 (.nd (.nd (.nd .lf z796 .lf) z797 .lf) z798 (.nd (.nd .lf z799 .lf) z800 .lf)))) z801 (.nd (.nd (.nd (.nd (.nd .lf z802 .lf) z803 (.nd .lf z804 .lf)) z805 (.nd (.nd .lf z806 .lf) z807 .lf)) z808 (.nd (.nd (.nd .lf z809 .lf) z810 .lf) z811 (.nd (.nd .lf z812 .lf) z813 .lf))) z814 (.nd (.nd (.nd (.nd .lf z815 .lf) z816 .lf) z817 (.nd (.nd .lf z818 .lf) z819 .lf)) z820 (.nd (.nd (.nd .lf z821 .lf) z822 .lf) z823 (.nd (.nd .lf z824 .lf) z825 .lf)))))))))
def P_ := stepOK 33554431 Y_ PD_ PM_ G_ T_
def b0 : List (List Nat × List (Nat × Nat)) := [(z0,[]),(z1,[]),(z2,[]),(z3,[]),(z4,[]),(z5,[]),(z6,[]),(z7,[]),(z8,[]),(z9,[]),(z10,[]),(z11,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0 : b0.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b1 : List (List Nat × List (Nat × Nat)) := [(z12,[]),(z13,[]),(z14,[]),(z15,[]),(z16,[]),(z17,[]),(z18,[]),(z19,[]),(z20,[]),(z21,[]),(z22,[]),(z23,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1 : b1.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b2 : List (List Nat × List (Nat × Nat)) := [(z24,[]),(z25,[]),(z26,[]),(z27,[]),(z28,[]),(z29,[]),(z30,[]),(z31,[]),(z32,[]),(z33,[]),(z34,[]),(z35,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2 : b2.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b3 : List (List Nat × List (Nat × Nat)) := [(z36,[]),(z37,[]),(z38,[]),(z39,[]),(z40,[]),(z41,[]),(z42,[]),(z43,[]),(z44,[]),(z45,[]),(z46,[]),(z47,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3 : b3.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b4 : List (List Nat × List (Nat × Nat)) := [(z48,[]),(z49,[]),(z50,[]),(z51,[]),(z52,[]),(z53,[]),(z54,[]),(z55,[]),(z56,[]),(z57,[]),(z58,[]),(z59,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4 : b4.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b5 : List (List Nat × List (Nat × Nat)) := [(z60,[]),(z61,[]),(z62,[]),(z63,[]),(z64,[]),(z65,[]),(z66,[]),(z67,[]),(z68,[]),(z69,[]),(z70,[]),(z71,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5 : b5.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b6 : List (List Nat × List (Nat × Nat)) := [(z72,[]),(z73,[]),(z74,[]),(z75,[]),(z76,[]),(z77,[]),(z78,[]),(z79,[]),(z80,[]),(z81,[]),(z82,[]),(z83,[])]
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
def b10 : List (List Nat × List (Nat × Nat)) := [(z120,[]),(z121,[]),(z122,[]),(z123,[]),(z124,[]),(z125,[]),(z126,[]),(z127,[]),(z128,[]),(z129,[]),(z130,[]),(z131,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10 : b10.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b11 : List (List Nat × List (Nat × Nat)) := [(z132,[]),(z133,[]),(z134,[]),(z135,[]),(z136,[]),(z137,[]),(z138,[]),(z139,[]),(z140,[]),(z141,[]),(z142,[]),(z143,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11 : b11.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b12 : List (List Nat × List (Nat × Nat)) := [(z144,[]),(z145,[]),(z146,[]),(z147,[]),(z148,[]),(z149,[]),(z150,[]),(z151,[]),(z152,[]),(z153,[]),(z154,[]),(z155,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12 : b12.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b13 : List (List Nat × List (Nat × Nat)) := [(z156,[]),(z157,[]),(z158,[]),(z159,[]),(z160,[]),(z161,[]),(z162,[]),(z163,[]),(z164,[]),(z165,[]),(z166,[]),(z167,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13 : b13.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b14 : List (List Nat × List (Nat × Nat)) := [(z168,[]),(z169,[]),(z170,[]),(z171,[]),(z172,[]),(z173,[]),(z174,[]),(z175,[]),(z176,[]),(z177,[]),(z178,[]),(z179,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14 : b14.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b15 : List (List Nat × List (Nat × Nat)) := [(z180,[]),(z181,[]),(z182,[]),(z183,[]),(z184,[]),(z185,[]),(z186,[]),(z187,[]),(z188,[]),(z189,[]),(z190,[]),(z191,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15 : b15.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b16 : List (List Nat × List (Nat × Nat)) := [(z192,[]),(z193,[]),(z194,[]),(z195,[]),(z196,[]),(z197,[]),(z198,[]),(z199,[]),(z200,[]),(z201,[]),(z202,[]),(z203,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16 : b16.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b17 : List (List Nat × List (Nat × Nat)) := [(z204,[]),(z205,[]),(z206,[]),(z207,[]),(z208,[]),(z209,[]),(z210,[]),(z211,[]),(z212,[]),(z213,[]),(z214,[]),(z215,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17 : b17.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b18 : List (List Nat × List (Nat × Nat)) := [(z216,[]),(z217,[]),(z218,[]),(z219,[]),(z220,[]),(z221,[]),(z222,[]),(z223,[]),(z224,[]),(z225,[]),(z226,[]),(z227,[])]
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
def b21 : List (List Nat × List (Nat × Nat)) := [(z252,[]),(z253,[]),(z254,[]),(z255,[]),(z256,[]),(z257,[]),(z258,[]),(z259,[]),(z260,[]),(z261,[]),(z262,[]),(z263,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21 : b21.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b22 : List (List Nat × List (Nat × Nat)) := [(z264,[]),(z265,[]),(z266,[]),(z267,[]),(z268,[]),(z269,[]),(z270,[]),(z271,[]),(z272,[]),(z273,[]),(z274,[]),(z275,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22 : b22.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b23 : List (List Nat × List (Nat × Nat)) := [(z276,[]),(z277,[]),(z278,[]),(z279,[]),(z280,[]),(z281,[]),(z282,[]),(z283,[]),(z284,[]),(z285,[]),(z286,[]),(z287,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23 : b23.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b24 : List (List Nat × List (Nat × Nat)) := [(z288,[]),(z289,[]),(z290,[]),(z291,[]),(z292,[]),(z293,[]),(z294,[]),(z295,[]),(z296,[]),(z297,[]),(z298,[]),(z299,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24 : b24.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b25 : List (List Nat × List (Nat × Nat)) := [(z300,[]),(z301,[]),(z302,[]),(z303,[]),(z304,[]),(z305,[]),(z306,[]),(z307,[]),(z308,[]),(z309,[]),(z310,[]),(z311,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25 : b25.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b26 : List (List Nat × List (Nat × Nat)) := [(z312,[]),(z313,[]),(z314,[]),(z315,[]),(z316,[]),(z317,[]),(z318,[]),(z319,[]),(z320,[]),(z321,[]),(z322,[]),(z323,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26 : b26.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b27 : List (List Nat × List (Nat × Nat)) := [(z324,[]),(z325,[]),(z326,[]),(z327,[]),(z328,[]),(z329,[]),(z330,[]),(z331,[]),(z332,[]),(z333,[]),(z334,[]),(z335,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27 : b27.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b28 : List (List Nat × List (Nat × Nat)) := [(z336,[]),(z337,[]),(z338,[]),(z339,[]),(z340,[]),(z341,[]),(z342,[]),(z343,[]),(z344,[]),(z345,[]),(z346,[]),(z347,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28 : b28.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b29 : List (List Nat × List (Nat × Nat)) := [(z348,[]),(z349,[]),(z350,[]),(z351,[]),(z352,[]),(z353,[]),(z354,[]),(z355,[]),(z356,[]),(z357,[]),(z358,[]),(z359,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29 : b29.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b30 : List (List Nat × List (Nat × Nat)) := [(z360,[]),(z361,[]),(z362,[]),(z363,[]),(z364,[]),(z365,[]),(z366,[]),(z367,[]),(z368,[]),(z369,[]),(z370,[]),(z371,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30 : b30.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b31 : List (List Nat × List (Nat × Nat)) := [(z372,[]),(z373,[]),(z374,[]),(z375,[]),(z376,[]),(z377,[]),(z378,[]),(z379,[]),(z380,[]),(z381,[]),(z382,[]),(z383,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31 : b31.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b32 : List (List Nat × List (Nat × Nat)) := [(z384,[]),(z385,[]),(z386,[]),(z387,[]),(z388,[]),(z389,[]),(z390,[]),(z391,[]),(z392,[]),(z393,[]),(z394,[]),(z395,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32 : b32.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b33 : List (List Nat × List (Nat × Nat)) := [(z396,[]),(z397,[]),(z398,[]),(z399,[]),(z400,[]),(z401,[]),(z402,[]),(z403,[]),(z404,[]),(z405,[]),(z406,[]),(z407,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33 : b33.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b34 : List (List Nat × List (Nat × Nat)) := [(z408,[]),(z409,[]),(z410,[]),(z411,[]),(z412,[]),(z413,[]),(z414,[]),(z415,[]),(z416,[]),(z417,[]),(z418,[]),(z419,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k34 : b34.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b35 : List (List Nat × List (Nat × Nat)) := [(z420,[]),(z421,[]),(z422,[]),(z423,[]),(z424,[]),(z425,[]),(z426,[]),(z427,[]),(z428,[]),(z429,[]),(z430,[]),(z431,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k35 : b35.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b36 : List (List Nat × List (Nat × Nat)) := [(z432,[]),(z433,[]),(z434,[]),(z435,[]),(z436,[]),(z437,[]),(z438,[]),(z439,[]),(z440,[]),(z441,[]),(z442,[]),(z443,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k36 : b36.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b37 : List (List Nat × List (Nat × Nat)) := [(z444,[]),(z445,[]),(z446,[]),(z447,[]),(z448,[]),(z449,[]),(z450,[]),(z451,[]),(z452,[]),(z453,[]),(z454,[]),(z455,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k37 : b37.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b38 : List (List Nat × List (Nat × Nat)) := [(z456,[]),(z457,[]),(z458,[]),(z459,[]),(z460,[]),(z461,[]),(z462,[]),(z463,[]),(z464,[]),(z465,[]),(z466,[]),(z467,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k38 : b38.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b39 : List (List Nat × List (Nat × Nat)) := [(z468,[]),(z469,[]),(z470,[]),(z471,[]),(z472,[]),(z473,[]),(z474,[]),(z475,[]),(z476,[]),(z477,[]),(z478,[]),(z479,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k39 : b39.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b40 : List (List Nat × List (Nat × Nat)) := [(z480,[]),(z481,[]),(z482,[]),(z483,[]),(z484,[]),(z485,[]),(z486,[]),(z487,[]),(z488,[]),(z489,[]),(z490,[]),(z491,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k40 : b40.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b41 : List (List Nat × List (Nat × Nat)) := [(z492,[]),(z493,[]),(z494,[]),(z495,[]),(z496,[]),(z497,[]),(z498,[]),(z499,[]),(z500,[]),(z501,[]),(z502,[]),(z503,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k41 : b41.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b42 : List (List Nat × List (Nat × Nat)) := [(z504,[]),(z505,[]),(z506,[]),(z507,[]),(z508,[]),(z509,[]),(z510,[]),(z511,[]),(z512,[]),(z513,[]),(z514,[]),(z515,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k42 : b42.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b43 : List (List Nat × List (Nat × Nat)) := [(z516,[]),(z517,[]),(z518,[]),(z519,[]),(z520,[]),(z521,[]),(z522,[]),(z523,[]),(z524,[]),(z525,[]),(z526,[]),(z527,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k43 : b43.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b44 : List (List Nat × List (Nat × Nat)) := [(z528,[]),(z529,[]),(z530,[]),(z531,[]),(z532,[]),(z533,[]),(z534,[]),(z535,[]),(z536,[]),(z537,[]),(z538,[]),(z539,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k44 : b44.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b45 : List (List Nat × List (Nat × Nat)) := [(z540,[]),(z541,[]),(z542,[]),(z543,[]),(z544,[]),(z545,[]),(z546,[]),(z547,[]),(z548,[]),(z549,[]),(z550,[]),(z551,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k45 : b45.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b46 : List (List Nat × List (Nat × Nat)) := [(z552,[]),(z553,[]),(z554,[]),(z555,[]),(z556,[]),(z557,[]),(z558,[]),(z559,[]),(z560,[]),(z561,[]),(z562,[]),(z563,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k46 : b46.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b47 : List (List Nat × List (Nat × Nat)) := [(z564,[]),(z565,[]),(z566,[]),(z567,[]),(z568,[]),(z569,[]),(z570,[]),(z571,[]),(z572,[]),(z573,[]),(z574,[]),(z575,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k47 : b47.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b48 : List (List Nat × List (Nat × Nat)) := [(z576,[]),(z577,[]),(z578,[]),(z579,[]),(z580,[]),(z581,[]),(z582,[]),(z583,[]),(z584,[]),(z585,[]),(z586,[]),(z587,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k48 : b48.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b49 : List (List Nat × List (Nat × Nat)) := [(z588,[]),(z589,[]),(z590,[]),(z591,[]),(z592,[]),(z593,[]),(z594,[]),(z595,[]),(z596,[]),(z597,[]),(z598,[]),(z599,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k49 : b49.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b50 : List (List Nat × List (Nat × Nat)) := [(z600,[]),(z601,[]),(z602,[]),(z603,[]),(z604,[]),(z605,[]),(z606,[]),(z607,[]),(z608,[]),(z609,[]),(z610,[]),(z611,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k50 : b50.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b51 : List (List Nat × List (Nat × Nat)) := [(z612,[]),(z613,[]),(z614,[]),(z615,[]),(z616,[]),(z617,[]),(z618,[]),(z619,[]),(z620,[]),(z621,[]),(z622,[]),(z623,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k51 : b51.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b52 : List (List Nat × List (Nat × Nat)) := [(z624,[]),(z625,[]),(z626,[]),(z627,[]),(z628,[]),(z629,[]),(z630,[]),(z631,[]),(z632,[]),(z633,[]),(z634,[]),(z635,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k52 : b52.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b53 : List (List Nat × List (Nat × Nat)) := [(z636,[]),(z637,[]),(z638,[]),(z639,[]),(z640,[]),(z641,[]),(z642,[]),(z643,[]),(z644,[]),(z645,[]),(z646,[]),(z647,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k53 : b53.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b54 : List (List Nat × List (Nat × Nat)) := [(z648,[]),(z649,[]),(z650,[]),(z651,[]),(z652,[]),(z653,[]),(z654,[]),(z655,[]),(z656,[]),(z657,[]),(z658,[]),(z659,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k54 : b54.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b55 : List (List Nat × List (Nat × Nat)) := [(z660,[]),(z661,[]),(z662,[]),(z663,[]),(z664,[]),(z665,[]),(z666,[]),(z667,[]),(z668,[]),(z669,[]),(z670,[]),(z671,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k55 : b55.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b56 : List (List Nat × List (Nat × Nat)) := [(z672,[]),(z673,[]),(z674,[]),(z675,[]),(z676,[]),(z677,[]),(z678,[]),(z679,[]),(z680,[]),(z681,[]),(z682,[]),(z683,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k56 : b56.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b57 : List (List Nat × List (Nat × Nat)) := [(z684,[]),(z685,[]),(z686,[]),(z687,[]),(z688,[]),(z689,[]),(z690,[]),(z691,[]),(z692,[]),(z693,[]),(z694,[]),(z695,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k57 : b57.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b58 : List (List Nat × List (Nat × Nat)) := [(z696,[]),(z697,[]),(z698,[]),(z699,[]),(z700,[]),(z701,[]),(z702,[]),(z703,[]),(z704,[]),(z705,[]),(z706,[]),(z707,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k58 : b58.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b59 : List (List Nat × List (Nat × Nat)) := [(z708,[]),(z709,[]),(z710,[]),(z711,[]),(z712,[]),(z713,[]),(z714,[]),(z715,[]),(z716,[]),(z717,[]),(z718,[]),(z719,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k59 : b59.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b60 : List (List Nat × List (Nat × Nat)) := [(z720,[]),(z721,[]),(z722,[]),(z723,[]),(z724,[]),(z725,[]),(z726,[]),(z727,[]),(z728,[]),(z729,[]),(z730,[]),(z731,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k60 : b60.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b61 : List (List Nat × List (Nat × Nat)) := [(z732,[]),(z733,[]),(z734,[]),(z735,[]),(z736,[]),(z737,[]),(z738,[]),(z739,[]),(z740,[]),(z741,[]),(z742,[]),(z743,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k61 : b61.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b62 : List (List Nat × List (Nat × Nat)) := [(z744,[]),(z745,[]),(z746,[]),(z747,[]),(z748,[]),(z749,[]),(z750,[]),(z751,[]),(z752,[]),(z753,[]),(z754,[]),(z755,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k62 : b62.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b63 : List (List Nat × List (Nat × Nat)) := [(z756,[]),(z757,[]),(z758,[]),(z759,[]),(z760,[]),(z761,[]),(z762,[]),(z763,[]),(z764,[]),(z765,[]),(z766,[]),(z767,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k63 : b63.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b64 : List (List Nat × List (Nat × Nat)) := [(z768,[]),(z769,[]),(z770,[]),(z771,[]),(z772,[]),(z773,[]),(z774,[]),(z775,[]),(z776,[]),(z777,[]),(z778,[]),(z779,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k64 : b64.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b65 : List (List Nat × List (Nat × Nat)) := [(z780,[]),(z781,[]),(z782,[]),(z783,[]),(z784,[]),(z785,[]),(z786,[]),(z787,[]),(z788,[]),(z789,[]),(z790,[]),(z791,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k65 : b65.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b66 : List (List Nat × List (Nat × Nat)) := [(z792,[]),(z793,[]),(z794,[]),(z795,[]),(z796,[]),(z797,[]),(z798,[]),(z799,[]),(z800,[]),(z801,[]),(z802,[]),(z803,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k66 : b66.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b67 : List (List Nat × List (Nat × Nat)) := [(z804,[]),(z805,[]),(z806,[]),(z807,[]),(z808,[]),(z809,[]),(z810,[]),(z811,[]),(z812,[]),(z813,[]),(z814,[]),(z815,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k67 : b67.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b68 : List (List Nat × List (Nat × Nat)) := [(z816,[]),(z817,[]),(z818,[]),(z819,[]),(z820,[]),(z821,[]),(z822,[]),(z823,[]),(z824,[]),(z825,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k68 : b68.all (fun a => P_ a.1 a.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows_in_order : T_.toList = (((((((b0 ++ b1) ++ (b2 ++ b3)) ++ ((b4 ++ b5) ++ (b6 ++ b7))) ++ (((b8 ++ b9) ++ (b10 ++ b11)) ++ ((b12 ++ b13) ++ (b14 ++ (b15 ++ b16))))) ++ ((((b17 ++ b18) ++ (b19 ++ b20)) ++ ((b21 ++ b22) ++ (b23 ++ b24))) ++ (((b25 ++ b26) ++ (b27 ++ b28)) ++ ((b29 ++ b30) ++ (b31 ++ (b32 ++ b33)))))) ++ (((((b34 ++ b35) ++ (b36 ++ b37)) ++ ((b38 ++ b39) ++ (b40 ++ b41))) ++ (((b42 ++ b43) ++ (b44 ++ b45)) ++ ((b46 ++ b47) ++ (b48 ++ (b49 ++ b50))))) ++ ((((b51 ++ b52) ++ (b53 ++ b54)) ++ ((b55 ++ b56) ++ (b57 ++ (b58 ++ b59)))) ++ (((b60 ++ b61) ++ (b62 ++ b63)) ++ ((b64 ++ b65) ++ (b66 ++ (b67 ++ b68)))))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_ok : ∀ x, T_.mem x = true → ∃ h, P_ x h = true := cover _ _ rows_in_order (all_app (all_app (all_app (all_app (all_app (all_app k0 k1) (all_app k2 k3)) (all_app (all_app k4 k5) (all_app k6 k7))) (all_app (all_app (all_app k8 k9) (all_app k10 k11)) (all_app (all_app k12 k13) (all_app k14 (all_app k15 k16))))) (all_app (all_app (all_app (all_app k17 k18) (all_app k19 k20)) (all_app (all_app k21 k22) (all_app k23 k24))) (all_app (all_app (all_app k25 k26) (all_app k27 k28)) (all_app (all_app k29 k30) (all_app k31 (all_app k32 k33)))))) (all_app (all_app (all_app (all_app (all_app k34 k35) (all_app k36 k37)) (all_app (all_app k38 k39) (all_app k40 k41))) (all_app (all_app (all_app k42 k43) (all_app k44 k45)) (all_app (all_app k46 k47) (all_app k48 (all_app k49 k50))))) (all_app (all_app (all_app (all_app k51 k52) (all_app k53 k54)) (all_app (all_app k55 k56) (all_app k57 (all_app k58 k59)))) (all_app (all_app (all_app k60 k61) (all_app k62 k63)) (all_app (all_app k64 k65) (all_app k66 (all_app k67 k68)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (8555584 : ℕ).testBit (5 * u.val + v.val)) C) :=
  signed_rep_lb 8555584 8 6 0 PD_ PM_ XS_ G_ T_ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) table_ok (by decide +kernel)
end PEqualNP.Outside.L_meta_69854

open PEqualNP.Outside.L_meta_69854 in
theorem PEqualNP.Outside.L_meta_69854 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8555584 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hf, _hb, hs, hr⟩
  exact result ⟨C, hf, hs, hr⟩
