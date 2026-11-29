import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70047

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
def urootHint (ws : List Nat) : Nat := (([([31,992,31744,1015808,1082401,2164802,4329604,17318416,32505856],3664),([31,992,31744,1015808,1082401,2164802,8659208,17318416,32505856],2278),([31,992,31744,1015808,1082401,4329604,8659208,17318416,32505856],1222),([31,992,31744,1015808,2164802,4329604,8659208,17318416,32505856],201730),([31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416],218758),([31,992,31744,1082401,2164802,4329604,8659208,17318416,32505856],15940),([31,992,1015808,1082401,2164802,4329604,8659208,17318416,32505856],603472),([31,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],5314),([992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],197638)] : List (List Nat × Nat)).lookup (isort ws)).getD 0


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




def Y_ : Nat := 9706689
def XS_ : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (Nat × Nat) := [(1,14553761),(2,3218417),(3,434009),(4,1924365),(5,48167),(6,412850),(7,79096),(8,35037),(9,22223),(10,14790),(11,3650),(12,5504),(13,2145),(14,1681),(15,489),(16,85),(17,139),(18,100),(19,19),(20,8),(21,5),(22,3),(24,1)]
def PM_ : List (Nat × Nat) := [(1,9706689),(2,9706689),(3,9706689),(4,9706689),(5,9706689),(8,9706689),(9,9706689),(13,9706689),(14,9706689),(15,9706689),(16,9706689),(17,9706689),(19,9706689),(21,9706689),(22,9706689),(24,9706689)]
def G_ : List (List Nat) := [[0,2,1,3,4,5,7,6,8,9,10,12,11,13,14,15,17,16,18,19,20,22,21,23,24]]
def z0 : List Nat := [3,6336,2065441,8682783,32505856]
def z1 : List Nat := [3,31744,1082401,8650944,32708831]
def z2 : List Nat := [3,31744,1083361,8650752,32708831]
def z3 : List Nat := [3,268480,1082401,8682783,32505856]
def z4 : List Nat := [4,31,992,1082401,8682760,32970950]
def z5 : List Nat := [4,31,992,1344545,8682760,32708806]
def z6 : List Nat := [4,31,6336,2065441,8682760,32505856]
def z7 : List Nat := [4,31,31744,1082401,8650944,32708806]
def z8 : List Nat := [4,31,31744,1082401,8659944,32970950]
def z9 : List Nat := [4,31,31744,1083361,8650752,32708806]
def z10 : List Nat := [4,31,31744,1083361,8659208,32970950]
def z11 : List Nat := [4,31,268480,1082401,8682760,32505856]
def z12 : List Nat := [4,31,1015808,1082401,8682952,32708806]
def z13 : List Nat := [4,31,1015808,1082593,8682760,32708806]
def z14 : List Nat := [4,31,1082401,7313606,8682952,32505856]
def z15 : List Nat := [4,31,1083361,2065441,8682760,32708806]
def z16 : List Nat := [4,31,2065441,6494406,8682952,32505856]
def z17 : List Nat := [4,992,31744,1082401,8650752,32708831]
def z18 : List Nat := [4,992,1015808,1082401,8682760,32708807]
def z19 : List Nat := [4,992,1015808,1082401,8682761,32708806]
def z20 : List Nat := [4,992,1082401,3115074,8682760,32641157]
def z21 : List Nat := [4,992,1082401,3115074,8682761,32641156]
def z22 : List Nat := [4,992,1082401,7313606,8682760,32505857]
def z23 : List Nat := [4,992,1082401,7313606,8682761,32505856]
def z24 : List Nat := [4,992,1082401,8682760,32505887,33528006]
def z25 : List Nat := [4,992,1082401,8682760,32573535,33528006]
def z26 : List Nat := [4,992,1082401,8682760,32708831,33528006]
def z27 : List Nat := [4,992,2065441,6494406,8682760,32505857]
def z28 : List Nat := [4,992,2065441,6494406,8682761,32505856]
def z29 : List Nat := [4,992,2065441,8682760,32505887,32708806]
def z30 : List Nat := [4,6336,31744,2065441,8659231,32505856]
def z31 : List Nat := [4,6336,31775,2065441,8659208,32505856]
def z32 : List Nat := [4,6336,1015808,1082401,8682783,32505856]
def z33 : List Nat := [4,31744,1015808,1082401,8659944,32708807]
def z34 : List Nat := [4,31744,1015808,1083361,8659208,32708807]
def z35 : List Nat := [4,31744,1082401,3115074,8659944,32641157]
def z36 : List Nat := [4,31744,1082401,7313606,8659944,32505857]
def z37 : List Nat := [4,31744,1082401,8659944,32505887,33528006]
def z38 : List Nat := [4,31744,1082401,8659944,32573535,33528006]
def z39 : List Nat := [4,31744,1082401,8659944,32708831,33528006]
def z40 : List Nat := [4,31744,1083361,2164802,8650752,32641183]
def z41 : List Nat := [4,31744,1083361,2164831,8650752,32641156]
def z42 : List Nat := [4,31744,1083361,2164831,8659208,32903300]
def z43 : List Nat := [4,31744,1083361,6494406,8650752,32505887]
def z44 : List Nat := [4,31744,1083361,6494431,8650752,32505856]
def z45 : List Nat := [4,31744,1083361,6494431,8659208,32768000]
def z46 : List Nat := [4,31744,1083361,8659208,32708831,33521664]
def z47 : List Nat := [4,31744,1083361,8659208,32708831,33523778]
def z48 : List Nat := [4,31744,1083361,8659208,32708831,33528006]
def z49 : List Nat := [4,31745,1015808,1082401,8659944,32708806]
def z50 : List Nat := [4,31745,1015808,1083361,8659208,32708806]
def z51 : List Nat := [4,31745,1082401,3115074,8659944,32641156]
def z52 : List Nat := [4,31745,1082401,7313606,8659944,32505856]
def z53 : List Nat := [4,31775,1015808,1082401,8683496,32708806]
def z54 : List Nat := [4,31775,1015808,1083361,8682760,32708806]
def z55 : List Nat := [4,31775,1082401,3115074,8683496,32641156]
def z56 : List Nat := [4,31775,1082401,7313606,8683496,32505856]
def z57 : List Nat := [4,31936,2065441,6494406,8659231,32505856]
def z58 : List Nat := [4,32736,2065441,6494406,8682783,32505856]
def z59 : List Nat := [4,1015808,1082401,8682783,8683496,32708806]
def z60 : List Nat := [4,1082401,3115074,8682783,8683496,32641156]
def z61 : List Nat := [4,1082401,7313606,8682783,8683496,32505856]
def z62 : List Nat := [4,2065441,6494406,8682783,8683496,32505856]
def z63 : List Nat := [5,1,992,1015808,1082401,8682760,32708806]
def z64 : List Nat := [5,1,992,1082401,3115074,8682760,32641156]
def z65 : List Nat := [5,1,992,1082401,7313606,8682760,32505856]
def z66 : List Nat := [5,1,992,2065441,6494406,8682760,32505856]
def z67 : List Nat := [5,1,31744,1015808,1082401,8659944,32708806]
def z68 : List Nat := [5,1,31744,1015808,1083361,8659208,32708806]
def z69 : List Nat := [5,1,31744,1082401,3115074,8659944,32641156]
def z70 : List Nat := [5,1,31744,1082401,7313606,8659944,32505856]
def z71 : List Nat := [5,31,192,1015808,1082401,8682760,32708806]
def z72 : List Nat := [5,31,192,1082401,7313606,8682760,32505856]
def z73 : List Nat := [5,31,192,2065441,6494406,8682760,32505856]
def z74 : List Nat := [5,31,992,31744,1082401,8650752,32708806]
def z75 : List Nat := [5,31,992,31744,1082401,8659208,32970950]
def z76 : List Nat := [5,31,992,31744,1344545,8659208,32708806]
def z77 : List Nat := [5,31,992,262144,1082401,8682760,32708806]
def z78 : List Nat := [5,31,992,1015808,1082401,8682760,32708806]
def z79 : List Nat := [5,31,992,1082401,2065441,8682760,32708806]
def z80 : List Nat := [5,31,992,1082401,2164802,8682760,32903300]
def z81 : List Nat := [5,31,992,1082401,2426946,8682760,32641156]
def z82 : List Nat := [5,31,992,1082401,3115074,8682760,32641156]
def z83 : List Nat := [5,31,992,1082401,3115074,8682760,32708806]
def z84 : List Nat := [5,31,992,1082401,6494406,8682760,32768000]
def z85 : List Nat := [5,31,992,1082401,6756550,8682760,32505856]
def z86 : List Nat := [5,31,992,1082401,7313606,8682760,32505856]
def z87 : List Nat := [5,31,992,1082401,7313606,8682760,32573506]
def z88 : List Nat := [5,31,992,1082401,7313606,8682760,32708806]
def z89 : List Nat := [5,31,992,1082401,8682760,32505856,33528006]
def z90 : List Nat := [5,31,992,1082401,8682760,32573506,33525892]
def z91 : List Nat := [5,31,992,1082401,8682760,32573506,33528006]
def z92 : List Nat := [5,31,992,1082401,8682760,32708806,33521664]
def z93 : List Nat := [5,31,992,1082401,8682760,32708806,33523778]
def z94 : List Nat := [5,31,992,1082401,8682760,32708806,33528006]
def z95 : List Nat := [5,31,992,1344545,2164802,8682760,32641156]
def z96 : List Nat := [5,31,992,1344545,6494406,8682760,32505856]
def z97 : List Nat := [5,31,992,2065441,6494406,8682760,32505856]
def z98 : List Nat := [5,31,992,2065441,7313606,8682760,32505856]
def z99 : List Nat := [5,31,992,2065441,8682760,32505856,32708806]
def z100 : List Nat := [5,31,992,2065441,8682760,32573506,32641156]
def z101 : List Nat := [5,31,6336,31744,2065441,8659208,32505856]
def z102 : List Nat := [5,31,6336,1015808,1082401,8682760,32505856]
def z103 : List Nat := [5,31,31744,262144,1082401,8659944,32708806]
def z104 : List Nat := [5,31,31744,262144,1083361,8659208,32708806]
def z105 : List Nat := [5,31,31744,1015808,1082401,8659400,32708806]
def z106 : List Nat := [5,31,31744,1015808,1082401,8659944,32708806]
def z107 : List Nat := [5,31,31744,1015808,1082401,8683496,32708806]
def z108 : List Nat := [5,31,31744,1015808,1082593,8659208,32708806]
def z109 : List Nat := [5,31,31744,1015808,1083361,8659208,32708806]
def z110 : List Nat := [5,31,31744,1015808,1083361,8659944,32708806]
def z111 : List Nat := [5,31,31744,1015808,1083361,8682760,32708806]
def z112 : List Nat := [5,31,31744,1082401,2164802,8659944,32903300]
def z113 : List Nat := [5,31,31744,1082401,2426946,8659944,32641156]
def z114 : List Nat := [5,31,31744,1082401,3115074,8659944,32641156]
def z115 : List Nat := [5,31,31744,1082401,3115074,8659944,32708806]
def z116 : List Nat := [5,31,31744,1082401,3115074,8683496,32641156]
def z117 : List Nat := [5,31,31744,1082401,6494406,8659944,32768000]
def z118 : List Nat := [5,31,31744,1082401,6756550,8659944,32505856]
def z119 : List Nat := [5,31,31744,1082401,7313606,8659400,32505856]
def z120 : List Nat := [5,31,31744,1082401,7313606,8659944,32505856]
def z121 : List Nat := [5,31,31744,1082401,7313606,8659944,32573506]
def z122 : List Nat := [5,31,31744,1082401,7313606,8659944,32708806]
def z123 : List Nat := [5,31,31744,1082401,7313606,8683496,32505856]
def z124 : List Nat := [5,31,31744,1082401,8659944,32505856,33528006]
def z125 : List Nat := [5,31,31744,1082401,8659944,32573506,33525892]
def z126 : List Nat := [5,31,31744,1082401,8659944,32573506,33528006]
def z127 : List Nat := [5,31,31744,1082401,8659944,32708806,33521664]
def z128 : List Nat := [5,31,31744,1082401,8659944,32708806,33523778]
def z129 : List Nat := [5,31,31744,1082401,8659944,32708806,33528006]
def z130 : List Nat := [5,31,31744,1083361,2065441,8659208,32708806]
def z131 : List Nat := [5,31,31744,1083361,2164802,8650752,32641156]
def z132 : List Nat := [5,31,31744,1083361,2164802,8659208,32903300]
def z133 : List Nat := [5,31,31744,1083361,2426946,8659208,32641156]
def z134 : List Nat := [5,31,31744,1083361,3115074,8659208,32708806]
def z135 : List Nat := [5,31,31744,1083361,3115074,8659944,32641156]
def z136 : List Nat := [5,31,31744,1083361,6494406,8650752,32505856]
def z137 : List Nat := [5,31,31744,1083361,6494406,8659208,32768000]
def z138 : List Nat := [5,31,31744,1083361,6756550,8659208,32505856]
def z139 : List Nat := [5,31,31744,1083361,7313606,8659208,32708806]
def z140 : List Nat := [5,31,31744,1083361,7313606,8659944,32505856]
def z141 : List Nat := [5,31,31744,1083361,8659208,17809936,32708806]
def z142 : List Nat := [5,31,31744,1083361,8659208,32708806,33521664]
def z143 : List Nat := [5,31,31744,1083361,8659208,32708806,33523778]
def z144 : List Nat := [5,31,31744,1083361,8659208,32708806,33528006]
def z145 : List Nat := [5,31,31744,2065441,6494406,8659400,32505856]
def z146 : List Nat := [5,31,31744,2065441,7313606,8659944,32505856]
def z147 : List Nat := [5,31,31936,1015808,1082401,8659208,32708806]
def z148 : List Nat := [5,31,31936,1082401,7313606,8659208,32505856]
def z149 : List Nat := [5,31,31936,2065441,6494406,8659208,32505856]
def z150 : List Nat := [5,31,32736,1015808,1082401,8682760,32708806]
def z151 : List Nat := [5,31,32736,1082401,3115074,8682760,32641156]
def z152 : List Nat := [5,31,32736,1082401,7313606,8682760,32505856]
def z153 : List Nat := [5,31,32736,2065441,6494406,8682760,32505856]
def z154 : List Nat := [5,31,1015808,1082401,1083361,8682760,32708806]
def z155 : List Nat := [5,31,1015808,1082401,6494406,8682952,32505856]
def z156 : List Nat := [5,31,1015808,1082401,8659944,8682760,32708806]
def z157 : List Nat := [5,31,1015808,1082401,8682760,8683496,32708806]
def z158 : List Nat := [5,31,1015808,1082593,6494406,8682760,32505856]
def z159 : List Nat := [5,31,1082401,3115074,8659944,8682760,32641156]
def z160 : List Nat := [5,31,1082401,3115074,8682760,8683496,32641156]
def z161 : List Nat := [5,31,1082401,7313606,8659944,8682760,32505856]
def z162 : List Nat := [5,31,1082401,7313606,8682760,8683496,32505856]
def z163 : List Nat := [5,31,1083361,2065441,2164802,8682760,32641156]
def z164 : List Nat := [5,31,1083361,2065441,6494406,8682760,32505856]
def z165 : List Nat := [5,31,2065441,6494406,8659944,8682760,32505856]
def z166 : List Nat := [5,31,2065441,6494406,8682760,8683496,32505856]
def z167 : List Nat := [5,31,2065441,6494406,8682760,17318896,32505856]
def z168 : List Nat := [5,31,8659208,17810416,18873905]
def z169 : List Nat := [5,192,31744,2065441,6494406,8659231,32505856]
def z170 : List Nat := [5,992,31744,1015808,1082401,8659208,32708807]
def z171 : List Nat := [5,992,31744,1015808,1082401,8659209,32708806]
def z172 : List Nat := [5,992,31744,1082401,2164802,8650752,32641183]
def z173 : List Nat := [5,992,31744,1082401,2164831,8650752,32641156]
def z174 : List Nat := [5,992,31744,1082401,2164831,8659208,32903300]
def z175 : List Nat := [5,992,31744,1082401,3115074,8659208,32641157]
def z176 : List Nat := [5,992,31744,1082401,3115074,8659209,32641156]
def z177 : List Nat := [5,992,31744,1082401,6494406,8650752,32505887]
def z178 : List Nat := [5,992,31744,1082401,6494406,8659231,32768000]
def z179 : List Nat := [5,992,31744,1082401,6494431,8650752,32505856]
def z180 : List Nat := [5,992,31744,1082401,6494431,8659208,32768000]
def z181 : List Nat := [5,992,31744,1082401,7313606,8659208,32505857]
def z182 : List Nat := [5,992,31744,1082401,7313606,8659209,32505856]
def z183 : List Nat := [5,992,31744,1082401,8659208,32505887,33528006]
def z184 : List Nat := [5,992,31744,1082401,8659208,32573535,33525892]
def z185 : List Nat := [5,992,31744,1082401,8659208,32573535,33528006]
def z186 : List Nat := [5,992,31744,1082401,8659208,32708831,33521664]
def z187 : List Nat := [5,992,31744,1082401,8659208,32708831,33523778]
def z188 : List Nat := [5,992,31744,1082401,8659208,32708831,33528006]
def z189 : List Nat := [5,992,31744,1082401,8659231,32708806,33521664]
def z190 : List Nat := [5,992,31744,1344545,2164831,8659208,32641156]
def z191 : List Nat := [5,992,31744,1344545,6494406,8659231,32505856]
def z192 : List Nat := [5,992,31744,1344545,6494431,8659208,32505856]
def z193 : List Nat := [5,992,31744,2065441,6494406,8659208,32505857]
def z194 : List Nat := [5,992,31744,2065441,6494406,8659209,32505856]
def z195 : List Nat := [5,992,31744,2065441,6494406,8659231,32505856]
def z196 : List Nat := [5,992,31744,2065441,6494406,8682783,32505856]
def z197 : List Nat := [5,992,31744,2065441,6494431,8659231,32505856]
def z198 : List Nat := [5,992,31744,2065441,7313606,8659231,32505856]
def z199 : List Nat := [5,992,31744,2065441,8659208,32505887,32708806]
def z200 : List Nat := [5,992,31744,2065441,8659231,32505856,32708806]
def z201 : List Nat := [5,992,31744,2065441,8659231,32573506,32641156]
def z202 : List Nat := [5,992,31745,1015808,1082401,8659208,32708806]
def z203 : List Nat := [5,992,31745,1082401,3115074,8659208,32641156]
def z204 : List Nat := [5,992,31745,1082401,7313606,8659208,32505856]
def z205 : List Nat := [5,992,31745,2065441,6494406,8659208,32505856]
def z206 : List Nat := [5,992,31775,1015808,1082401,8682760,32708806]
def z207 : List Nat := [5,992,31775,1082401,3115074,8682760,32641156]
def z208 : List Nat := [5,992,31775,1082401,7313606,8682760,32505856]
def z209 : List Nat := [5,992,31775,2065441,6494406,8682760,32505856]
def z210 : List Nat := [5,992,1015808,1082401,2164802,8682760,32641157]
def z211 : List Nat := [5,992,1015808,1082401,2164802,8682761,32641156]
def z212 : List Nat := [5,992,1015808,1082401,2164803,8682760,32641156]
def z213 : List Nat := [5,992,1015808,1082401,2164831,8682760,32708806]
def z214 : List Nat := [5,992,1015808,1082401,6494406,8682760,32505857]
def z215 : List Nat := [5,992,1015808,1082401,6494406,8682761,32505856]
def z216 : List Nat := [5,992,1015808,1082401,6494407,8682760,32505856]
def z217 : List Nat := [5,992,1015808,1082401,6494431,8682760,32708806]
def z218 : List Nat := [5,992,1015808,1082401,8659231,8682760,32708806]
def z219 : List Nat := [5,992,1015808,1082401,8682760,8682783,32708806]
def z220 : List Nat := [5,992,1015808,1082401,8682760,17318431,32708806]
def z221 : List Nat := [5,992,1015808,1082401,8682760,32505887,32708806]
def z222 : List Nat := [5,992,1015808,1082401,8682760,32573535,32708806]
def z223 : List Nat := [5,992,1015808,1082401,8682760,32708806,32708831]
def z224 : List Nat := [5,992,1082401,2164802,5214340,8682760,32505857]
def z225 : List Nat := [5,992,1082401,2164802,5214340,8682761,32505856]
def z226 : List Nat := [5,992,1082401,2164802,8682760,32505887,33525892]
def z227 : List Nat := [5,992,1082401,2164802,8682760,32641183,33525892]
def z228 : List Nat := [5,992,1082401,2164803,5214340,8682760,32505856]
def z229 : List Nat := [5,992,1082401,2164831,3115074,8682760,32641156]
def z230 : List Nat := [5,992,1082401,2164831,5214340,8682760,32573506]
def z231 : List Nat := [5,992,1082401,2164831,7313606,8682760,32505856]
def z232 : List Nat := [5,992,1082401,3115074,8659231,8682760,32641156]
def z233 : List Nat := [5,992,1082401,3115074,8682760,8682783,32641156]
def z234 : List Nat := [5,992,1082401,3115074,8682760,17318431,32641156]
def z235 : List Nat := [5,992,1082401,3115074,8682760,32505887,32641156]
def z236 : List Nat := [5,992,1082401,3115074,8682760,32641156,32641183]
def z237 : List Nat := [5,992,1082401,6494406,8682760,32505887,33521664]
def z238 : List Nat := [5,992,1082401,6494431,7313606,8682760,32505856]
def z239 : List Nat := [5,992,1082401,7313606,8659231,8682760,32505856]
def z240 : List Nat := [5,992,1082401,7313606,8682760,8682783,32505856]
def z241 : List Nat := [5,992,1082401,7313606,8682760,17318431,32505856]
def z242 : List Nat := [5,992,1082401,7313606,8682760,32505856,32505887]
def z243 : List Nat := [5,992,1113121,8659200,17809936]
def z244 : List Nat := [5,992,1113121,8659208,26198544]
def z245 : List Nat := [5,992,1113121,17809936,24895231]
def z246 : List Nat := [5,992,1113129,8659208,17809936]
def z247 : List Nat := [5,992,2065441,2164802,4329604,8682760,32505857]
def z248 : List Nat := [5,992,2065441,2164802,4329604,8682761,32505856]
def z249 : List Nat := [5,992,2065441,2164802,8682760,32505887,32641156]
def z250 : List Nat := [5,992,2065441,6494406,8659231,8682760,32505856]
def z251 : List Nat := [5,992,2065441,6494406,8682760,8682783,32505856]
def z252 : List Nat := [5,992,2065441,6494406,8682760,32505856,32505887]
def z253 : List Nat := [5,1000,1113121,8659208,17809936]
def z254 : List Nat := [5,1023,1113121,8659208,17809951]
def z255 : List Nat := [5,1023,1113121,8659231,17809936]
def z256 : List Nat := [5,6336,31744,1015808,1082401,8659231,32505856]
def z257 : List Nat := [5,6336,31775,1015808,1082401,8659208,32505856]
def z258 : List Nat := [5,31744,31775,1015808,1082401,8659944,32708806]
def z259 : List Nat := [5,31744,31775,1015808,1083361,8659208,32708806]
def z260 : List Nat := [5,31744,31775,1082401,3115074,8659944,32641156]
def z261 : List Nat := [5,31744,31775,1082401,7313606,8659944,32505856]
def z262 : List Nat := [5,31744,32736,2065441,6494406,8659231,32505856]
def z263 : List Nat := [5,31744,262144,1083361,2164831,8659208,32641156]
def z264 : List Nat := [5,31744,262144,1083361,6494431,8659208,32505856]
def z265 : List Nat := [5,31744,1015808,1082401,2164802,8659944,32641157]
def z266 : List Nat := [5,31744,1015808,1082401,2164803,8659944,32641156]
def z267 : List Nat := [5,31744,1015808,1082401,2164831,8659944,32708806]
def z268 : List Nat := [5,31744,1015808,1082401,6494406,8659944,32505857]
def z269 : List Nat := [5,31744,1015808,1082401,6494407,8659944,32505856]
def z270 : List Nat := [5,31744,1015808,1082401,6494431,8659944,32708806]
def z271 : List Nat := [5,31744,1015808,1082401,8659231,8659944,32708806]
def z272 : List Nat := [5,31744,1015808,1082401,8659944,17318431,32708806]
def z273 : List Nat := [5,31744,1015808,1082401,8659944,32505887,32708806]
def z274 : List Nat := [5,31744,1015808,1082401,8659944,32573535,32708806]
def z275 : List Nat := [5,31744,1015808,1082401,8659944,32708806,32708831]
def z276 : List Nat := [5,31744,1015808,1082593,6494406,8659231,32505856]
def z277 : List Nat := [5,31744,1015808,1082593,6494431,8659208,32505856]
def z278 : List Nat := [5,31744,1015808,1083361,2164802,8659208,32641157]
def z279 : List Nat := [5,31744,1015808,1083361,2164803,8659208,32641156]
def z280 : List Nat := [5,31744,1015808,1083361,2164831,8659208,32641156]
def z281 : List Nat := [5,31744,1015808,1083361,2164831,8659208,32708806]
def z282 : List Nat := [5,31744,1015808,1083361,2164831,8659944,32641156]
def z283 : List Nat := [5,31744,1015808,1083361,2164831,8682760,32641156]
def z284 : List Nat := [5,31744,1015808,1083361,6494406,8659208,32505857]
def z285 : List Nat := [5,31744,1015808,1083361,6494407,8659208,32505856]
def z286 : List Nat := [5,31744,1015808,1083361,6494431,8659208,32505856]
def z287 : List Nat := [5,31744,1015808,1083361,6494431,8659208,32573506]
def z288 : List Nat := [5,31744,1015808,1083361,6494431,8659208,32708806]
def z289 : List Nat := [5,31744,1015808,1083361,6494431,8659231,32505856]
def z290 : List Nat := [5,31744,1015808,1083361,6494431,8659944,32505856]
def z291 : List Nat := [5,31744,1015808,1083361,6494431,8682760,32505856]
def z292 : List Nat := [5,31744,1015808,1083361,8659208,32505856,32708831]
def z293 : List Nat := [5,31744,1015808,1083361,8659208,32505887,32708806]
def z294 : List Nat := [5,31744,1015808,1083361,8659208,32573506,32641183]
def z295 : List Nat := [5,31744,1015808,1083361,8659208,32573506,32708831]
def z296 : List Nat := [5,31744,1015808,1083361,8659208,32573535,32708806]
def z297 : List Nat := [5,31744,1015808,1083361,8659208,32708806,32708831]
def z298 : List Nat := [5,31744,1082401,2164802,5214340,8659944,32505857]
def z299 : List Nat := [5,31744,1082401,2164802,8659944,32505887,33525892]
def z300 : List Nat := [5,31744,1082401,2164802,8659944,32641183,33525892]
def z301 : List Nat := [5,31744,1082401,2164803,5214340,8659944,32505856]
def z302 : List Nat := [5,31744,1082401,2164831,3115074,8659944,32641156]
def z303 : List Nat := [5,31744,1082401,2164831,5214340,8659944,32573506]
def z304 : List Nat := [5,31744,1082401,2164831,7313606,8659944,32505856]
def z305 : List Nat := [5,31744,1082401,3115074,8659231,8659944,32641156]
def z306 : List Nat := [5,31744,1082401,3115074,8659944,17318431,32641156]
def z307 : List Nat := [5,31744,1082401,3115074,8659944,32505887,32641156]
def z308 : List Nat := [5,31744,1082401,3115074,8659944,32641156,32641183]
def z309 : List Nat := [5,31744,1082401,6494406,8659944,32505887,33521664]
def z310 : List Nat := [5,31744,1082401,6494431,7313606,8659944,32505856]
def z311 : List Nat := [5,31744,1082401,7313606,8659231,8659944,32505856]
def z312 : List Nat := [5,31744,1082401,7313606,8659944,17318431,32505856]
def z313 : List Nat := [5,31744,1082401,7313606,8659944,32505856,32505887]
def z314 : List Nat := [5,31744,1083361,2065441,2164831,8659208,32641156]
def z315 : List Nat := [5,31744,1083361,2065441,6494406,8659231,32505856]
def z316 : List Nat := [5,31744,1083361,2065441,6494431,8659208,32505856]
def z317 : List Nat := [5,31744,1083361,2164802,4329604,8650752,32505887]
def z318 : List Nat := [5,31744,1083361,2164802,4329631,8650752,32505856]
def z319 : List Nat := [5,31744,1083361,2164802,4329631,8659208,32768000]
def z320 : List Nat := [5,31744,1083361,2164802,8659208,32641183,33521664]
def z321 : List Nat := [5,31744,1083361,2164802,8659208,32641183,33525892]
def z322 : List Nat := [5,31744,1083361,2164831,3115074,8659208,32641156]
def z323 : List Nat := [5,31744,1083361,2164831,4591748,8659208,32505856]
def z324 : List Nat := [5,31744,1083361,2164831,5214340,8659208,32641156]
def z325 : List Nat := [5,31744,1083361,2164831,5214340,8659944,32505856]
def z326 : List Nat := [5,31744,1083361,2164831,8659208,17809936,32641156]
def z327 : List Nat := [5,31744,1083361,2164831,8659208,32641156,33521664]
def z328 : List Nat := [5,31744,1083361,2164831,8659208,32641156,33525892]
def z329 : List Nat := [5,31744,1083361,3115074,6494431,8659208,32505856]
def z330 : List Nat := [5,31744,1083361,6494406,8659208,32505887,33521664]
def z331 : List Nat := [5,31744,1083361,6494431,7313606,8659208,32505856]
def z332 : List Nat := [5,31744,1083361,6494431,8659208,17809936,32505856]
def z333 : List Nat := [5,31744,1083361,6494431,8659208,32505856,33521664]
def z334 : List Nat := [5,31744,2065441,6494406,8659231,8659944,32505856]
def z335 : List Nat := [5,31744,2065441,6494406,8659231,17318896,32505856]
def z336 : List Nat := [5,31745,1015808,1082401,2164802,8659944,32641156]
def z337 : List Nat := [5,31745,1015808,1082401,6494406,8659944,32505856]
def z338 : List Nat := [5,31745,1015808,1083361,2164802,8659208,32641156]
def z339 : List Nat := [5,31745,1015808,1083361,6494406,8659208,32505856]
def z340 : List Nat := [5,31745,1082401,2164802,5214340,8659944,32505856]
def z341 : List Nat := [5,31775,32736,1015808,1082401,8659208,32708806]
def z342 : List Nat := [5,31775,32736,1082401,3115074,8659208,32641156]
def z343 : List Nat := [5,31775,32736,1082401,7313606,8659208,32505856]
def z344 : List Nat := [5,31775,32736,2065441,6494406,8659208,32505856]
def z345 : List Nat := [5,31775,1015808,1082401,2164802,8683496,32641156]
def z346 : List Nat := [5,31775,1015808,1082401,6494406,8683496,32505856]
def z347 : List Nat := [5,31775,1015808,1083361,2164802,8682760,32641156]
def z348 : List Nat := [5,31775,1015808,1083361,6494406,8682760,32505856]
def z349 : List Nat := [5,31775,1082401,2164802,5214340,8683496,32505856]
def z350 : List Nat := [5,31936,1015808,1082401,6494406,8659231,32505856]
def z351 : List Nat := [5,31936,1015808,1082401,6494431,8659208,32505856]
def z352 : List Nat := [5,32736,1015808,1082401,2164831,8682760,32641156]
def z353 : List Nat := [5,32736,1015808,1082401,6494406,8682783,32505856]
def z354 : List Nat := [5,32736,1015808,1082401,6494431,8682760,32505856]
def z355 : List Nat := [5,32736,1082401,2164831,5214340,8682760,32505856]
def z356 : List Nat := [5,32736,2065441,2164802,4329604,8682783,32505856]
def z357 : List Nat := [5,1015808,1082401,2164802,8682783,8683496,32641156]
def z358 : List Nat := [5,1015808,1082401,6494406,8682783,8683496,32505856]
def z359 : List Nat := [5,1082401,2164802,5214340,8682783,8683496,32505856]
def z360 : List Nat := [5,1113121,8659208,17809951,17810416]
def z361 : List Nat := [5,1113121,8659208,17810416,33538576]
def z362 : List Nat := [5,1113121,8659208,32506848,33538576]
def z363 : List Nat := [5,2064417,8659231,17318416,32505856]
def z364 : List Nat := [5,2065441,2164802,4329604,8682783,8683496,32505856]
def z365 : List Nat := [5,2065441,8659231,17318416,32506880]
def z366 : List Nat := [5,2065441,8659231,17333776,33047056]
def z367 : List Nat := [5,2065441,8659231,32537600,33047056]
def z368 : List Nat := [5,2065441,8660255,17318416,32505856]
def z369 : List Nat := [5,2065441,8682783,25977631,32505856]
def z370 : List Nat := [5,2065441,17333776,25977631,32505856]
def z371 : List Nat := [5,2096161,8659231,17318416,32537600]
def z372 : List Nat := [5,8659208,17810416,18873905,32505856]
def z373 : List Nat := [5,8659231,17318416,31490014,32505856]
def z374 : List Nat := [5,8659944,9764137,17809936,32505856]
def z375 : List Nat := [6,1,992,31744,1015808,1082401,8659208,32708806]
def z376 : List Nat := [6,1,992,31744,1082401,3115074,8659208,32641156]
def z377 : List Nat := [6,1,992,31744,1082401,7313606,8659208,32505856]
def z378 : List Nat := [6,1,992,31744,2065441,6494406,8659208,32505856]
def z379 : List Nat := [6,1,992,1015808,1082401,2164802,8682760,32641156]
def z380 : List Nat := [6,1,992,1015808,1082401,6494406,8682760,32505856]
def z381 : List Nat := [6,1,992,1082401,2164802,5214340,8682760,32505856]
def z382 : List Nat := [6,1,992,2065441,2164802,4329604,8682760,32505856]
def z383 : List Nat := [6,1,31744,1015808,1082401,2164802,8659944,32641156]
def z384 : List Nat := [6,1,31744,1015808,1082401,6494406,8659944,32505856]
def z385 : List Nat := [6,1,31744,1015808,1083361,2164802,8659208,32641156]
def z386 : List Nat := [6,1,31744,1015808,1083361,6494406,8659208,32505856]
def z387 : List Nat := [6,1,31744,1082401,2164802,5214340,8659944,32505856]
def z388 : List Nat := [6,8,992,1113121,8659208,17809936]
def z389 : List Nat := [6,31,192,31744,1015808,1082401,8659208,32708806]
def z390 : List Nat := [6,31,192,31744,1082401,7313606,8659208,32505856]
def z391 : List Nat := [6,31,192,31744,2065441,6494406,8659208,32505856]
def z392 : List Nat := [6,31,192,1015808,1082401,6494406,8682760,32505856]
def z393 : List Nat := [6,31,992,31744,262144,1082401,8659208,32708806]
def z394 : List Nat := [6,31,992,31744,1015808,1082401,8659208,32708806]
def z395 : List Nat := [6,31,992,31744,1015808,1082401,8659944,32708806]
def z396 : List Nat := [6,31,992,31744,1015808,1082401,8682760,32708806]
def z397 : List Nat := [6,31,992,31744,1015808,1083361,8659208,32708806]
def z398 : List Nat := [6,31,992,31744,1082401,2065441,8659208,32708806]
def z399 : List Nat := [6,31,992,31744,1082401,2164802,8650752,32641156]
def z400 : List Nat := [6,31,992,31744,1082401,2164802,8659208,32903300]
def z401 : List Nat := [6,31,992,31744,1082401,2426946,8659208,32641156]
def z402 : List Nat := [6,31,992,31744,1082401,3115074,8659208,32641156]
def z403 : List Nat := [6,31,992,31744,1082401,3115074,8659208,32708806]
def z404 : List Nat := [6,31,992,31744,1082401,3115074,8659944,32641156]
def z405 : List Nat := [6,31,992,31744,1082401,3115074,8682760,32641156]
def z406 : List Nat := [6,31,992,31744,1082401,6494406,8650752,32505856]
def z407 : List Nat := [6,31,992,31744,1082401,6494406,8659208,32768000]
def z408 : List Nat := [6,31,992,31744,1082401,6756550,8659208,32505856]
def z409 : List Nat := [6,31,992,31744,1082401,7313606,8659208,32505856]
def z410 : List Nat := [6,31,992,31744,1082401,7313606,8659208,32573506]
def z411 : List Nat := [6,31,992,31744,1082401,7313606,8659208,32708806]
def z412 : List Nat := [6,31,992,31744,1082401,7313606,8659208,33047056]
def z413 : List Nat := [6,31,992,31744,1082401,7313606,8659944,32505856]
def z414 : List Nat := [6,31,992,31744,1082401,7313606,8682760,32505856]
def z415 : List Nat := [6,31,992,31744,1082401,8659208,17809936,32708806]
def z416 : List Nat := [6,31,992,31744,1082401,8659208,32505856,33528006]
def z417 : List Nat := [6,31,992,31744,1082401,8659208,32573506,33525892]
def z418 : List Nat := [6,31,992,31744,1082401,8659208,32573506,33528006]
def z419 : List Nat := [6,31,992,31744,1082401,8659208,32708806,33521664]
def z420 : List Nat := [6,31,992,31744,1082401,8659208,32708806,33523778]
def z421 : List Nat := [6,31,992,31744,1082401,8659208,32708806,33528006]
def z422 : List Nat := [6,31,992,31744,1083361,3115074,8659208,32641156]
def z423 : List Nat := [6,31,992,31744,1083361,7313606,8659208,32505856]
def z424 : List Nat := [6,31,992,31744,1344545,2164802,8659208,32641156]
def z425 : List Nat := [6,31,992,31744,1344545,6494406,8659208,32505856]
def z426 : List Nat := [6,31,992,31744,2065441,6494406,8659208,32505856]
def z427 : List Nat := [6,31,992,31744,2065441,6494406,8659231,32505856]
def z428 : List Nat := [6,31,992,31744,2065441,6494406,8682760,32505856]
def z429 : List Nat := [6,31,992,31744,2065441,6494431,8659208,32505856]
def z430 : List Nat := [6,31,992,31744,2065441,7313606,8659208,32505856]
def z431 : List Nat := [6,31,992,31744,2065441,8659208,32505856,32708806]
def z432 : List Nat := [6,31,992,31744,2065441,8659208,32573506,32641156]
def z433 : List Nat := [6,31,992,31744,9741609,33317656]
def z434 : List Nat := [6,31,992,262144,1082401,2164802,8682760,32641156]
def z435 : List Nat := [6,31,992,262144,1082401,6494406,8682760,32505856]
def z436 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,32641156]
def z437 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,32708806]
def z438 : List Nat := [6,31,992,1015808,1082401,3115074,8682760,32641156]
def z439 : List Nat := [6,31,992,1015808,1082401,6494406,8682760,32505856]
def z440 : List Nat := [6,31,992,1015808,1082401,6494406,8682760,32573506]
def z441 : List Nat := [6,31,992,1015808,1082401,6494406,8682760,32708806]
def z442 : List Nat := [6,31,992,1015808,1082401,7313606,8682760,32505856]
def z443 : List Nat := [6,31,992,1015808,1082401,8659208,8682760,32708806]
def z444 : List Nat := [6,31,992,1015808,1082401,8682760,17318416,32708806]
def z445 : List Nat := [6,31,992,1015808,1082401,8682760,32505856,32708806]
def z446 : List Nat := [6,31,992,1015808,1082401,8682760,32573506,32641156]
def z447 : List Nat := [6,31,992,1015808,1082401,8682760,32573506,32708806]
def z448 : List Nat := [6,31,992,1015808,1082401,8682760,32708806]
def z449 : List Nat := [6,31,992,1015808,2065441,6494406,8682760,32505856]
def z450 : List Nat := [6,31,992,1015808,9741609,33080881]
def z451 : List Nat := [6,31,992,1015808,18415153,25977624]
def z452 : List Nat := [6,31,992,1080353,8659208,17318416]
def z453 : List Nat := [6,31,992,1082401,2065441,2164802,8682760,32641156]
def z454 : List Nat := [6,31,992,1082401,2065441,6494406,8682760,32505856]
def z455 : List Nat := [6,31,992,1082401,2164802,3115074,8682760,32641156]
def z456 : List Nat := [6,31,992,1082401,2164802,4329604,8682760,32768000]
def z457 : List Nat := [6,31,992,1082401,2164802,4591748,8682760,32505856]
def z458 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,32505856]
def z459 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,32573506]
def z460 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,32641156]
def z461 : List Nat := [6,31,992,1082401,2164802,7313606,8682760,32505856]
def z462 : List Nat := [6,31,992,1082401,2164802,8682760,32505856,33525892]
def z463 : List Nat := [6,31,992,1082401,2164802,8682760,32641156,33521664]
def z464 : List Nat := [6,31,992,1082401,2164802,8682760,32641156,33525892]
def z465 : List Nat := [6,31,992,1082401,3115074,5214340,8682760,32505856]
def z466 : List Nat := [6,31,992,1082401,3115074,6494406,8682760,32505856]
def z467 : List Nat := [6,31,992,1082401,3115074,7313606,8682760,32505856]
def z468 : List Nat := [6,31,992,1082401,3115074,8659208,8682760,32641156]
def z469 : List Nat := [6,31,992,1082401,3115074,8682760,17318416,32641156]
def z470 : List Nat := [6,31,992,1082401,3115074,8682760,32505856,32641156]
def z471 : List Nat := [6,31,992,1082401,3115074,8682760,32641156]
def z472 : List Nat := [6,31,992,1082401,6494406,7313606,8682760,32505856]
def z473 : List Nat := [6,31,992,1082401,6494406,8682760,32505856,33521664]
def z474 : List Nat := [6,31,992,1082401,7313606,8659208,8682760,32505856]
def z475 : List Nat := [6,31,992,1082401,7313606,8682760,17318416,32505856]
def z476 : List Nat := [6,31,992,1082401,7313606,8682760,32505856]
def z477 : List Nat := [6,31,992,1113121,8659208,15744495]
def z478 : List Nat := [6,31,992,1113121,8659208,17351184]
def z479 : List Nat := [6,31,992,1113121,8659208,17809936]
def z480 : List Nat := [6,31,992,1113121,8659208,17809951]
def z481 : List Nat := [6,31,992,1113121,8659208,26207000]
def z482 : List Nat := [6,31,992,1113121,8659231,17809936]
def z483 : List Nat := [6,31,992,1113121,8691976,17318416]
def z484 : List Nat := [6,31,992,1113121,17809936,24895223]
def z485 : List Nat := [6,31,992,1344545,2164802,4329604,8682760,32505856]
def z486 : List Nat := [6,31,992,2065441,2164802,4329604,8682760,32505856]
def z487 : List Nat := [6,31,992,2065441,2164802,5214340,8682760,32505856]
def z488 : List Nat := [6,31,992,2065441,2164802,6494406,8682760,32505856]
def z489 : List Nat := [6,31,992,2065441,2164802,8682760,32505856,32641156]
def z490 : List Nat := [6,31,992,2065441,6494406,8659208,8682760,32505856]
def z491 : List Nat := [6,31,992,2065441,6494406,8682760,17318416,32505856]
def z492 : List Nat := [6,31,992,2065441,6494406,8682760,32505856]
def z493 : List Nat := [6,31,992,2096161,8659208,17809936]
def z494 : List Nat := [6,31,992,8659208,17318416,32474078]
def z495 : List Nat := [6,31,992,8659208,17809936,18415153]
def z496 : List Nat := [6,31,992,8659208,17809936,18873905]
def z497 : List Nat := [6,31,992,8659208,17809936,32441310]
def z498 : List Nat := [6,31,992,9741609,17809936,32539681]
def z499 : List Nat := [6,31,1023,1113121,8659208,17809936]
def z500 : List Nat := [6,31,6336,31744,1015808,1082401,8659208,32505856]
def z501 : List Nat := [6,31,31744,32736,1015808,1082401,8659208,32708806]
def z502 : List Nat := [6,31,31744,32736,1082401,3115074,8659208,32641156]
def z503 : List Nat := [6,31,31744,32736,1082401,7313606,8659208,32505856]
def z504 : List Nat := [6,31,31744,32736,2065441,6494406,8659208,32505856]
def z505 : List Nat := [6,31,31744,262144,1082401,2164802,8659944,32641156]
def z506 : List Nat := [6,31,31744,262144,1082401,6494406,8659944,32505856]
def z507 : List Nat := [6,31,31744,262144,1083361,2164802,8659208,32641156]
def z508 : List Nat := [6,31,31744,262144,1083361,6494406,8659208,32505856]
def z509 : List Nat := [6,31,31744,1015808,1082401,1083361,8659208,32708806]
def z510 : List Nat := [6,31,31744,1015808,1082401,2164802,8659944,32641156]
def z511 : List Nat := [6,31,31744,1015808,1082401,2164802,8659944,32708806]
def z512 : List Nat := [6,31,31744,1015808,1082401,2164802,8683496,32641156]
def z513 : List Nat := [6,31,31744,1015808,1082401,3115074,8659944,32641156]
def z514 : List Nat := [6,31,31744,1015808,1082401,6494406,8659400,32505856]
def z515 : List Nat := [6,31,31744,1015808,1082401,6494406,8659944,32505856]
def z516 : List Nat := [6,31,31744,1015808,1082401,6494406,8659944,32573506]
def z517 : List Nat := [6,31,31744,1015808,1082401,6494406,8659944,32708806]
def z518 : List Nat := [6,31,31744,1015808,1082401,6494406,8683496,32505856]
def z519 : List Nat := [6,31,31744,1015808,1082401,7313606,8659944,32505856]
def z520 : List Nat := [6,31,31744,1015808,1082401,8659208,8659944,32708806]
def z521 : List Nat := [6,31,31744,1015808,1082401,8659944,17318416,32708806]
def z522 : List Nat := [6,31,31744,1015808,1082401,8659944,32505856,32708806]
def z523 : List Nat := [6,31,31744,1015808,1082401,8659944,32573506,32641156]
def z524 : List Nat := [6,31,31744,1015808,1082401,8659944,32573506,32708806]
def z525 : List Nat := [6,31,31744,1015808,1082401,8659944,32708806]
def z526 : List Nat := [6,31,31744,1015808,1082593,6494406,8659208,32505856]
def z527 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32641156]
def z528 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32708806]
def z529 : List Nat := [6,31,31744,1015808,1083361,2164802,8659944,32641156]
def z530 : List Nat := [6,31,31744,1015808,1083361,2164802,8682760,32641156]
def z531 : List Nat := [6,31,31744,1015808,1083361,2164831,8659208,32641156]
def z532 : List Nat := [6,31,31744,1015808,1083361,6494406,8659208,32505856]
def z533 : List Nat := [6,31,31744,1015808,1083361,6494406,8659208,32573506]
def z534 : List Nat := [6,31,31744,1015808,1083361,6494406,8659208,32708806]
def z535 : List Nat := [6,31,31744,1015808,1083361,6494406,8659231,32505856]
def z536 : List Nat := [6,31,31744,1015808,1083361,6494406,8659944,32505856]
def z537 : List Nat := [6,31,31744,1015808,1083361,6494406,8682760,32505856]
def z538 : List Nat := [6,31,31744,1015808,1083361,6494431,8659208,32505856]
def z539 : List Nat := [6,31,31744,1015808,1083361,8659208,17318416,32708806]
def z540 : List Nat := [6,31,31744,1015808,1083361,8659208,32505856,32708806]
def z541 : List Nat := [6,31,31744,1015808,1083361,8659208,32573506,32641156]
def z542 : List Nat := [6,31,31744,1015808,1083361,8659208,32573506,32708806]
def z543 : List Nat := [6,31,31744,1015808,1083361,8659208,32708806]
def z544 : List Nat := [6,31,31744,1015808,2065441,6494406,8659944,32505856]
def z545 : List Nat := [6,31,31744,1082401,2164802,3115074,8659944,32641156]
def z546 : List Nat := [6,31,31744,1082401,2164802,4329604,8659944,32768000]
def z547 : List Nat := [6,31,31744,1082401,2164802,4591748,8659944,32505856]
def z548 : List Nat := [6,31,31744,1082401,2164802,5214340,8659944,32505856]
def z549 : List Nat := [6,31,31744,1082401,2164802,5214340,8659944,32573506]
def z550 : List Nat := [6,31,31744,1082401,2164802,5214340,8659944,32641156]
def z551 : List Nat := [6,31,31744,1082401,2164802,5214340,8683496,32505856]
def z552 : List Nat := [6,31,31744,1082401,2164802,7313606,8659944,32505856]
def z553 : List Nat := [6,31,31744,1082401,2164802,8659944,32505856,33525892]
def z554 : List Nat := [6,31,31744,1082401,2164802,8659944,32641156,33521664]
def z555 : List Nat := [6,31,31744,1082401,2164802,8659944,32641156,33525892]
def z556 : List Nat := [6,31,31744,1082401,3115074,5214340,8659944,32505856]
def z557 : List Nat := [6,31,31744,1082401,3115074,6494406,8659944,32505856]
def z558 : List Nat := [6,31,31744,1082401,3115074,7313606,8659944,32505856]
def z559 : List Nat := [6,31,31744,1082401,3115074,8659208,8659944,32641156]
def z560 : List Nat := [6,31,31744,1082401,3115074,8659944,17318416,32641156]
def z561 : List Nat := [6,31,31744,1082401,3115074,8659944,32505856,32641156]
def z562 : List Nat := [6,31,31744,1082401,3115074,8659944,32641156]
def z563 : List Nat := [6,31,31744,1082401,6494406,7313606,8659944,32505856]
def z564 : List Nat := [6,31,31744,1082401,6494406,8659944,32505856,33521664]
def z565 : List Nat := [6,31,31744,1082401,7313606,8659208,8659944,32505856]
def z566 : List Nat := [6,31,31744,1082401,7313606,8659944,17318416,32505856]
def z567 : List Nat := [6,31,31744,1082401,7313606,8659944,32505856]
def z568 : List Nat := [6,31,31744,1083361,2065441,2164802,8659208,32641156]
def z569 : List Nat := [6,31,31744,1083361,2065441,6494406,8659208,32505856]
def z570 : List Nat := [6,31,31744,1083361,2164802,3115074,8659208,32641156]
def z571 : List Nat := [6,31,31744,1083361,2164802,4329604,8650752,32505856]
def z572 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,32768000]
def z573 : List Nat := [6,31,31744,1083361,2164802,4591748,8659208,32505856]
def z574 : List Nat := [6,31,31744,1083361,2164802,5214340,8659208,32641156]
def z575 : List Nat := [6,31,31744,1083361,2164802,5214340,8659944,32505856]
def z576 : List Nat := [6,31,31744,1083361,2164802,8659208,17809936,32641156]
def z577 : List Nat := [6,31,31744,1083361,2164802,8659208,32641156,33521664]
def z578 : List Nat := [6,31,31744,1083361,2164802,8659208,32641156,33525892]
def z579 : List Nat := [6,31,31744,1083361,3115074,6494406,8659208,32505856]
def z580 : List Nat := [6,31,31744,1083361,6494406,7313606,8659208,32505856]
def z581 : List Nat := [6,31,31744,1083361,6494406,8659208,17809936,32505856]
def z582 : List Nat := [6,31,31744,1083361,6494406,8659208,32505856,33521664]
def z583 : List Nat := [6,31,31744,1083361,8659208,32708806]
def z584 : List Nat := [6,31,31744,1083361,9741609,33047056]
def z585 : List Nat := [6,31,31744,2065441,2164802,5214340,8659944,32505856]
def z586 : List Nat := [6,31,31744,2065441,6494406,8659208,8659944,32505856]
def z587 : List Nat := [6,31,31744,2065441,6494406,8659208,17318896,32505856]
def z588 : List Nat := [6,31,31744,6494406,17318896,32776456]
def z589 : List Nat := [6,31,31744,8659208,17810416,18859569]
def z590 : List Nat := [6,31,31936,1015808,1082401,6494406,8659208,32505856]
def z591 : List Nat := [6,31,32736,1015808,1082401,2164802,8682760,32641156]
def z592 : List Nat := [6,31,32736,1015808,1082401,6494406,8682760,32505856]
def z593 : List Nat := [6,31,32736,1082401,2164802,5214340,8682760,32505856]
def z594 : List Nat := [6,31,32736,2065441,2164802,4329604,8682760,32505856]
def z595 : List Nat := [6,31,33760,1113121,8659208,17318416]
def z596 : List Nat := [6,31,1015808,1081377,8659208,33047056]
def z597 : List Nat := [6,31,1015808,1082401,1083361,2164802,8682760,32641156]
def z598 : List Nat := [6,31,1015808,1082401,1083361,6494406,8682760,32505856]
def z599 : List Nat := [6,31,1015808,1082401,2164802,8659944,8682760,32641156]
def z600 : List Nat := [6,31,1015808,1082401,2164802,8682760,8683496,32641156]
def z601 : List Nat := [6,31,1015808,1082401,6494406,8659944,8682760,32505856]
def z602 : List Nat := [6,31,1015808,1082401,6494406,8659944,17333776,32505856]
def z603 : List Nat := [6,31,1015808,1082401,6494406,8682760,8683496,32505856]
def z604 : List Nat := [6,31,1015808,1082401,6494406,8682760,17318896,32505856]
def z605 : List Nat := [6,31,1015808,1082401,8659208,33048080]
def z606 : List Nat := [6,31,1015808,1082401,8659240,33047056]
def z607 : List Nat := [6,31,1015808,1082401,8660232,33047056]
def z608 : List Nat := [6,31,1015808,1113121,17318896,25977624]
def z609 : List Nat := [6,31,1015808,6494406,17318896,32539681]
def z610 : List Nat := [6,31,1015808,8659208,17318896,18415153]
def z611 : List Nat := [6,31,1015808,8659208,32473054,33047056]
def z612 : List Nat := [6,31,1015808,8659944,9741609,33047056]
def z613 : List Nat := [6,31,1015840,1082401,8659208,33047056]
def z614 : List Nat := [6,31,1016800,1082401,8659208,33538576]
def z615 : List Nat := [6,31,1016800,1113121,8659208,17809936]
def z616 : List Nat := [6,31,1016800,2065441,8659208,33047056]
def z617 : List Nat := [6,31,1016800,2096161,8659208,17318416]
def z618 : List Nat := [6,31,1047552,1082401,8659208,33538576]
def z619 : List Nat := [6,31,1081377,8659208,17809936,32505856]
def z620 : List Nat := [6,31,1082401,2164802,5214340,8659944,8682760,32505856]
def z621 : List Nat := [6,31,1082401,2164802,5214340,8682760,8683496,32505856]
def z622 : List Nat := [6,31,1082401,8659208,17809936,32506880]
def z623 : List Nat := [6,31,1082401,8659208,17809968,32505856]
def z624 : List Nat := [6,31,1082401,8659208,17810416,17825296]
def z625 : List Nat := [6,31,1082401,8659208,17810416,33538576]
def z626 : List Nat := [6,31,1082401,8659208,17825296,33538576]
def z627 : List Nat := [6,31,1082401,8659208,32506848,33538576]
def z628 : List Nat := [6,31,1082401,8659208,32537600,33538576]
def z629 : List Nat := [6,31,1082401,8659208,33047536,33062416]
def z630 : List Nat := [6,31,1082401,8659208,33047536,33538576]
def z631 : List Nat := [6,31,1082401,8659208,33062416,33538576]
def z632 : List Nat := [6,31,1082401,8659240,17809936,32505856]
def z633 : List Nat := [6,31,1082401,8660232,17809936,32505856]
def z634 : List Nat := [6,31,1083361,2065441,2164802,4329604,8682760,32505856]
def z635 : List Nat := [6,31,1113121,8659208,17318896,17809936]
def z636 : List Nat := [6,31,1113121,8659208,17809936,17810416]
def z637 : List Nat := [6,31,1113121,8659208,17809936,32537600]
def z638 : List Nat := [6,31,1113121,8659208,17809936,33553439]
def z639 : List Nat := [6,31,2064417,8659208,17318416,32505856]
def z640 : List Nat := [6,31,2065441,2164802,4329604,8659944,8682760,32505856]
def z641 : List Nat := [6,31,2065441,2164802,4329604,8682760,8683496,32505856]
def z642 : List Nat := [6,31,2065441,2164802,4329604,8682760,17318896,32505856]
def z643 : List Nat := [6,31,2065441,6494406,8682760,32505856]
def z644 : List Nat := [6,31,2065441,8659208,17318416,32506880]
def z645 : List Nat := [6,31,2065441,8659208,17333776,33047056]
def z646 : List Nat := [6,31,2065441,8659208,32537600,33047056]
def z647 : List Nat := [6,31,2065441,8660232,17318416,32505856]
def z648 : List Nat := [6,31,2065441,8682760,25977624,32505856]
def z649 : List Nat := [6,31,2065441,17333776,25977624,32505856]
def z650 : List Nat := [6,31,2096161,8659208,17318416,32537600]
def z651 : List Nat := [6,31,6520006,8659208,17809936,32505856]
def z652 : List Nat := [6,31,8659208,17318416,31490014,32505856]
def z653 : List Nat := [6,31,8659208,17809936,32473054,32505856]
def z654 : List Nat := [6,31,8659208,17810416,18859569,32505856]
def z655 : List Nat := [6,31,8659944,9741609,17809936,32505856]
def z656 : List Nat := [6,192,31744,1015808,1082401,6494406,8659231,32505856]
def z657 : List Nat := [6,192,31744,1015808,1082401,6494431,8659208,32505856]
def z658 : List Nat := [6,992,1023,1113121,8659208,17809936]
def z659 : List Nat := [6,992,31744,31775,1015808,1082401,8659208,32708806]
def z660 : List Nat := [6,992,31744,31775,1082401,3115074,8659208,32641156]
def z661 : List Nat := [6,992,31744,31775,1082401,7313606,8659208,32505856]
def z662 : List Nat := [6,992,31744,31775,2065441,6494406,8659208,32505856]
def z663 : List Nat := [6,992,31744,262144,1082401,2164831,8659208,32641156]
def z664 : List Nat := [6,992,31744,262144,1082401,6494406,8659231,32505856]
def z665 : List Nat := [6,992,31744,262144,1082401,6494431,8659208,32505856]
def z666 : List Nat := [6,992,31744,1015808,1082401,2164802,8659208,32641157]
def z667 : List Nat := [6,992,31744,1015808,1082401,2164802,8659209,32641156]
def z668 : List Nat := [6,992,31744,1015808,1082401,2164803,8659208,32641156]
def z669 : List Nat := [6,992,31744,1015808,1082401,2164831,8659208,32641156]
def z670 : List Nat := [6,992,31744,1015808,1082401,2164831,8659208,32708806]
def z671 : List Nat := [6,992,31744,1015808,1082401,2164831,8659944,32641156]
def z672 : List Nat := [6,992,31744,1015808,1082401,2164831,8682760,32641156]
def z673 : List Nat := [6,992,31744,1015808,1082401,6494406,8659208,32505857]
def z674 : List Nat := [6,992,31744,1015808,1082401,6494406,8659209,32505856]
def z675 : List Nat := [6,992,31744,1015808,1082401,6494406,8659231,32505856]
def z676 : List Nat := [6,992,31744,1015808,1082401,6494406,8682783,32505856]
def z677 : List Nat := [6,992,31744,1015808,1082401,6494407,8659208,32505856]
def z678 : List Nat := [6,992,31744,1015808,1082401,6494431,8659208,32505856]
def z679 : List Nat := [6,992,31744,1015808,1082401,6494431,8659208,32573506]
def z680 : List Nat := [6,992,31744,1015808,1082401,6494431,8659208,32708806]
def z681 : List Nat := [6,992,31744,1015808,1082401,6494431,8659208,33047056]
def z682 : List Nat := [6,992,31744,1015808,1082401,6494431,8659231,32505856]
def z683 : List Nat := [6,992,31744,1015808,1082401,6494431,8659944,32505856]
def z684 : List Nat := [6,992,31744,1015808,1082401,6494431,8682760,32505856]
def z685 : List Nat := [6,992,31744,1015808,1082401,7313606,8659231,32505856]
def z686 : List Nat := [6,992,31744,1015808,1082401,8659208,8659231,32708806]
def z687 : List Nat := [6,992,31744,1015808,1082401,8659208,17318431,32708806]
def z688 : List Nat := [6,992,31744,1015808,1082401,8659208,32505856,32708831]
def z689 : List Nat := [6,992,31744,1015808,1082401,8659208,32505887,32708806]
def z690 : List Nat := [6,992,31744,1015808,1082401,8659208,32573506,32641183]
def z691 : List Nat := [6,992,31744,1015808,1082401,8659208,32573506,32708831]
def z692 : List Nat := [6,992,31744,1015808,1082401,8659208,32573535,32708806]
def z693 : List Nat := [6,992,31744,1015808,1082401,8659208,32708806,32708831]
def z694 : List Nat := [6,992,31744,1015808,1082401,8659231,32505856,32708806]
def z695 : List Nat := [6,992,31744,1015808,1082401,8659231,32573506,32641156]
def z696 : List Nat := [6,992,31744,1015808,1083361,2164831,8659208,32641156]
def z697 : List Nat := [6,992,31744,1015808,1083361,6494431,8659208,32505856]
def z698 : List Nat := [6,992,31744,1015808,2065441,6494406,8659231,32505856]
def z699 : List Nat := [6,992,31744,1015808,9741609,33080881]
def z700 : List Nat := [6,992,31744,1049633,8659208,17318431]
def z701 : List Nat := [6,992,31744,1082401,2065441,2164831,8659208,32641156]
def z702 : List Nat := [6,992,31744,1082401,2065441,6494406,8659231,32505856]
def z703 : List Nat := [6,992,31744,1082401,2065441,6494431,8659208,32505856]
def z704 : List Nat := [6,992,31744,1082401,2164802,4329604,8650752,32505887]
def z705 : List Nat := [6,992,31744,1082401,2164802,4329604,8659231,32768000]
def z706 : List Nat := [6,992,31744,1082401,2164802,4329631,8650752,32505856]
def z707 : List Nat := [6,992,31744,1082401,2164802,4329631,8659208,32768000]
def z708 : List Nat := [6,992,31744,1082401,2164802,5214340,8659208,32505857]
def z709 : List Nat := [6,992,31744,1082401,2164802,5214340,8659209,32505856]
def z710 : List Nat := [6,992,31744,1082401,2164802,8659208,32505887,33525892]
def z711 : List Nat := [6,992,31744,1082401,2164802,8659208,32641183,33521664]
def z712 : List Nat := [6,992,31744,1082401,2164802,8659208,32641183,33525892]
def z713 : List Nat := [6,992,31744,1082401,2164802,8659231,32641156,33521664]
def z714 : List Nat := [6,992,31744,1082401,2164803,5214340,8659208,32505856]
def z715 : List Nat := [6,992,31744,1082401,2164831,3115074,8659208,32641156]
def z716 : List Nat := [6,992,31744,1082401,2164831,4591748,8659208,32505856]
def z717 : List Nat := [6,992,31744,1082401,2164831,5214340,8659208,32505856]
def z718 : List Nat := [6,992,31744,1082401,2164831,5214340,8659208,32573506]
def z719 : List Nat := [6,992,31744,1082401,2164831,5214340,8659208,32641156]
def z720 : List Nat := [6,992,31744,1082401,2164831,5214340,8659208,33047056]
def z721 : List Nat := [6,992,31744,1082401,2164831,5214340,8659944,32505856]
def z722 : List Nat := [6,992,31744,1082401,2164831,5214340,8682760,32505856]
def z723 : List Nat := [6,992,31744,1082401,2164831,7313606,8659208,32505856]
def z724 : List Nat := [6,992,31744,1082401,2164831,8659208,17809936,32641156]
def z725 : List Nat := [6,992,31744,1082401,2164831,8659208,32505856,33525892]
def z726 : List Nat := [6,992,31744,1082401,2164831,8659208,32641156,33521664]
def z727 : List Nat := [6,992,31744,1082401,2164831,8659208,32641156,33525892]
def z728 : List Nat := [6,992,31744,1082401,3115074,5214340,8659231,32505856]
def z729 : List Nat := [6,992,31744,1082401,3115074,6494431,8659208,32505856]
def z730 : List Nat := [6,992,31744,1082401,3115074,8659208,8659231,32641156]
def z731 : List Nat := [6,992,31744,1082401,3115074,8659208,17318431,32641156]
def z732 : List Nat := [6,992,31744,1082401,3115074,8659208,32505856,32641183]
def z733 : List Nat := [6,992,31744,1082401,3115074,8659208,32505887,32641156]
def z734 : List Nat := [6,992,31744,1082401,3115074,8659208,32641156,32641183]
def z735 : List Nat := [6,992,31744,1082401,6494406,8659208,32505887,33521664]
def z736 : List Nat := [6,992,31744,1082401,6494406,8659231,32505856,33521664]
def z737 : List Nat := [6,992,31744,1082401,6494431,7313606,8659208,32505856]
def z738 : List Nat := [6,992,31744,1082401,6494431,8659208,17809936,32505856]
def z739 : List Nat := [6,992,31744,1082401,6494431,8659208,32505856,33521664]
def z740 : List Nat := [6,992,31744,1082401,7313606,8659208,8659231,32505856]
def z741 : List Nat := [6,992,31744,1082401,7313606,8659208,17318431,32505856]
def z742 : List Nat := [6,992,31744,1082401,7313606,8659208,32505856,32505887]
def z743 : List Nat := [6,992,31744,1082401,8659200,17809936]
def z744 : List Nat := [6,992,31744,1082401,8659208,18367007]
def z745 : List Nat := [6,992,31744,1082401,8659208,26198544]
def z746 : List Nat := [6,992,31744,1082401,8691976,17318431]
def z747 : List Nat := [6,992,31744,1082401,9707784,17318431]
def z748 : List Nat := [6,992,31744,1082401,17809936,24895231]
def z749 : List Nat := [6,992,31744,1082409,8659208,17809936]
def z750 : List Nat := [6,992,31744,1083361,2164831,5214340,8659208,32505856]
def z751 : List Nat := [6,992,31744,1344545,2164802,4329604,8659231,32505856]
def z752 : List Nat := [6,992,31744,1344545,2164802,4329631,8659208,32505856]
def z753 : List Nat := [6,992,31744,2065441,2164802,4329604,8659208,32505857]
def z754 : List Nat := [6,992,31744,2065441,2164802,4329604,8659209,32505856]
def z755 : List Nat := [6,992,31744,2065441,2164802,4329604,8659231,32505856]
def z756 : List Nat := [6,992,31744,2065441,2164802,4329604,8682783,32505856]
def z757 : List Nat := [6,992,31744,2065441,2164802,4329631,8659231,32505856]
def z758 : List Nat := [6,992,31744,2065441,2164802,5214340,8659231,32505856]
def z759 : List Nat := [6,992,31744,2065441,2164802,6494406,8659231,32505856]
def z760 : List Nat := [6,992,31744,2065441,2164802,8659208,32505887,32641156]
def z761 : List Nat := [6,992,31744,2065441,2164802,8659231,32505856,32641156]
def z762 : List Nat := [6,992,31744,2065441,2164831,4329631,8659208,32505856]
def z763 : List Nat := [6,992,31744,2065441,6494406,8659208,8659231,32505856]
def z764 : List Nat := [6,992,31744,2065441,6494406,8659208,32505856,32505887]
def z765 : List Nat := [6,992,31744,2065441,6494406,8659231,17318416,32505856]
def z766 : List Nat := [6,992,31744,2065441,6494406,8659231,32505856]
def z767 : List Nat := [6,992,31744,8659208,9471009,17809936]
def z768 : List Nat := [6,992,31744,8659208,17318431,32504798]
def z769 : List Nat := [6,992,31744,9741609,17318431,32776456]
def z770 : List Nat := [6,992,31744,9741609,17809936,32539681]
def z771 : List Nat := [6,992,31745,1015808,1082401,2164802,8659208,32641156]
def z772 : List Nat := [6,992,31745,1015808,1082401,6494406,8659208,32505856]
def z773 : List Nat := [6,992,31745,1082401,2164802,5214340,8659208,32505856]
def z774 : List Nat := [6,992,31745,2065441,2164802,4329604,8659208,32505856]
def z775 : List Nat := [6,992,31752,1082401,8659208,17809936]
def z776 : List Nat := [6,992,31775,1015808,1082401,2164802,8682760,32641156]
def z777 : List Nat := [6,992,31775,1015808,1082401,6494406,8682760,32505856]
def z778 : List Nat := [6,992,31775,1082401,2164802,5214340,8682760,32505856]
def z779 : List Nat := [6,992,31775,1082401,8659208,17809951]
def z780 : List Nat := [6,992,31775,1082401,8659208,33047071]
def z781 : List Nat := [6,992,31775,1082401,8659231,17809936]
def z782 : List Nat := [6,992,31775,1082401,8659231,33047056]
def z783 : List Nat := [6,992,31775,1113121,8659208,17809936]
def z784 : List Nat := [6,992,31775,1113121,8659208,33047056]
def z785 : List Nat := [6,992,31775,2065441,2164802,4329604,8682760,32505856]
def z786 : List Nat := [6,992,1015808,1082401,2164802,2164831,8682760,32641156]
def z787 : List Nat := [6,992,1015808,1082401,2164802,4329604,8682760,32505857]
def z788 : List Nat := [6,992,1015808,1082401,2164802,4329604,8682761,32505856]
def z789 : List Nat := [6,992,1015808,1082401,2164802,4329605,8682760,32505856]
def z790 : List Nat := [6,992,1015808,1082401,2164802,4329631,8682760,32641156]
def z791 : List Nat := [6,992,1015808,1082401,2164802,8659231,8682760,32641156]
def z792 : List Nat := [6,992,1015808,1082401,2164802,8682760,8682783,32641156]
def z793 : List Nat := [6,992,1015808,1082401,2164802,8682760,17318431,32641156]
def z794 : List Nat := [6,992,1015808,1082401,2164802,8682760,32505887,32641156]
def z795 : List Nat := [6,992,1015808,1082401,2164802,8682760,32641156,32641183]
def z796 : List Nat := [6,992,1015808,1082401,2164831,6494406,8682760,32505856]
def z797 : List Nat := [6,992,1015808,1082401,6494406,6494431,8682760,32505856]
def z798 : List Nat := [6,992,1015808,1082401,6494406,8659231,8682760,32505856]
def z799 : List Nat := [6,992,1015808,1082401,6494406,8659231,17333776,32505856]
def z800 : List Nat := [6,992,1015808,1082401,6494406,8682760,8682783,32505856]
def z801 : List Nat := [6,992,1015808,1082401,6494406,8682760,17318431,32505856]
def z802 : List Nat := [6,992,1015808,1082401,6494406,8682760,32505856,32505887]
def z803 : List Nat := [6,992,1015808,1082401,8682760,32708806]
def z804 : List Nat := [6,992,1015808,1082401,17333791,25977631]
def z805 : List Nat := [6,992,1015808,1113121,8659200,17318416]
def z806 : List Nat := [6,992,1015808,1113121,8659208,17318424]
def z807 : List Nat := [6,992,1015808,1113121,8659208,25707024]
def z808 : List Nat := [6,992,1015808,1113121,8659231,17318431]
def z809 : List Nat := [6,992,1015808,1113121,17318416,24895231]
def z810 : List Nat := [6,992,1015808,1113121,17318431,25977624]
def z811 : List Nat := [6,992,1015808,1113129,8659208,17318416]
def z812 : List Nat := [6,992,1015808,9741609,17318431,32539681]
def z813 : List Nat := [6,992,1015808,9741631,17318416,32539681]
def z814 : List Nat := [6,992,1015808,9764137,25977624,32505856]
def z815 : List Nat := [6,992,1015808,18415153,25977624,32505856]
def z816 : List Nat := [6,992,1015839,1082401,8659208,33047071]
def z817 : List Nat := [6,992,1015839,1082401,8659208,33538576]
def z818 : List Nat := [6,992,1015839,1113121,8659208,17318431]
def z819 : List Nat := [6,992,1015839,1113121,8659208,17809936]
def z820 : List Nat := [6,992,1047552,1082401,8659208,17809951]
def z821 : List Nat := [6,992,1047552,1082401,8659208,33538576]
def z822 : List Nat := [6,992,1048575,1113121,8659208,17809936]
def z823 : List Nat := [6,992,1080320,1082401,8659208,17318431]
def z824 : List Nat := [6,992,1082401,2164802,2164831,5214340,8682760,32505856]
def z825 : List Nat := [6,992,1082401,2164802,4329604,8682760,32505887,33521664]
def z826 : List Nat := [6,992,1082401,2164802,4329631,5214340,8682760,32505856]
def z827 : List Nat := [6,992,1082401,2164802,5214340,8659231,8682760,32505856]
def z828 : List Nat := [6,992,1082401,2164802,5214340,8682760,8682783,32505856]
def z829 : List Nat := [6,992,1082401,2164802,5214340,8682760,17318431,32505856]
def z830 : List Nat := [6,992,1082401,2164802,5214340,8682760,32505856,32505887]
def z831 : List Nat := [6,992,1082401,3115074,8682760,32641156]
def z832 : List Nat := [6,992,1082401,7313606,8682760,32505856]
def z833 : List Nat := [6,992,1082401,8659208,17333791,17809951]
def z834 : List Nat := [6,992,1082401,8659208,17333791,33047071]
def z835 : List Nat := [6,992,1082401,8659208,17809951,17825296]
def z836 : List Nat := [6,992,1082401,8659208,17809951,32505887]
def z837 : List Nat := [6,992,1082401,8659208,17809951,33047071]
def z838 : List Nat := [6,992,1082401,8659208,17809951,33521664]
def z839 : List Nat := [6,992,1082401,8659208,17809951,33538576]
def z840 : List Nat := [6,992,1082401,8659208,17825296,33538576]
def z841 : List Nat := [6,992,1082401,8659208,32505887,33538576]
def z842 : List Nat := [6,992,1082401,8659208,32537600,33047071]
def z843 : List Nat := [6,992,1082401,8659208,32537600,33538576]
def z844 : List Nat := [6,992,1082401,8659208,33047071,33062416]
def z845 : List Nat := [6,992,1082401,8659208,33047071,33521664]
def z846 : List Nat := [6,992,1082401,8659208,33047071,33538576]
def z847 : List Nat := [6,992,1082401,8659208,33062416,33538576]
def z848 : List Nat := [6,992,1082401,8659231,17809936,33047056]
def z849 : List Nat := [6,992,1082401,8659231,17809936,33521664]
def z850 : List Nat := [6,992,1082401,8659231,33047056,33521664]
def z851 : List Nat := [6,992,1082401,17333791,25977631,32505856]
def z852 : List Nat := [6,992,1082431,1113121,8659208,17809936]
def z853 : List Nat := [6,992,1082431,8659208,17809936,32539681]
def z854 : List Nat := [6,992,1113121,1113151,8659208,17809936]
def z855 : List Nat := [6,992,1113121,2164831,8659208,17809936]
def z856 : List Nat := [6,992,1113121,8388608,8659208,17809936]
def z857 : List Nat := [6,992,1113121,8659208,9404416,17318416]
def z858 : List Nat := [6,992,1113121,8659208,15744495,32505856]
def z859 : List Nat := [6,992,1113121,8659208,17318431,17809936]
def z860 : List Nat := [6,992,1113121,8659208,17318431,32537600]
def z861 : List Nat := [6,992,1113121,8659208,17809936,17809951]
def z862 : List Nat := [6,992,1113121,8659208,17809936,32505856]
def z863 : List Nat := [6,992,1113121,8659208,17809936,32506848]
def z864 : List Nat := [6,992,1113121,8659208,17809936,32537600]
def z865 : List Nat := [6,992,1113121,8659208,17809936,32539681]
def z866 : List Nat := [6,992,1113121,8659208,17809936,32570401]
def z867 : List Nat := [6,992,1113121,8659208,17809936,32573506]
def z868 : List Nat := [6,992,1113121,8659208,17809936,33047056]
def z869 : List Nat := [6,992,1113121,8659208,17809936,33521664]
def z870 : List Nat := [6,992,1113121,8659208,17809936,33538576]
def z871 : List Nat := [6,992,1113121,8659208,17809936,33554400]
def z872 : List Nat := [6,992,1113121,8659208,32505856,33538576]
def z873 : List Nat := [6,992,1113121,8659208,33047056,33521664]
def z874 : List Nat := [6,992,1113121,17809936,24895223,32505856]
def z875 : List Nat := [6,992,2065441,2164802,4329604,8659231,8682760,32505856]
def z876 : List Nat := [6,992,2065441,2164802,4329604,8682760,8682783,32505856]
def z877 : List Nat := [6,992,2065441,2164802,4329604,8682760,32505856,32505887]
def z878 : List Nat := [6,992,2065441,8659231,17809936,32505856]
def z879 : List Nat := [6,992,2096161,8659208,17809936,32505856]
def z880 : List Nat := [6,992,8659208,9764137,17809936,32505856]
def z881 : List Nat := [6,992,8659208,17809936,18415153,32505856]
def z882 : List Nat := [6,992,8659208,17809936,18873905,32505856]
def z883 : List Nat := [6,992,8659208,17809936,32441310,32505856]
def z884 : List Nat := [6,992,8659231,17809936,18400817,32505856]
def z885 : List Nat := [6,1000,31744,1082401,8659208,17809936]
def z886 : List Nat := [6,1000,1015808,1113121,8659208,17318416]
def z887 : List Nat := [6,1023,31744,1082401,8659208,17809951]
def z888 : List Nat := [6,1023,31744,1082401,8659208,33047071]
def z889 : List Nat := [6,1023,31744,1082401,8659231,17809936]
def z890 : List Nat := [6,1023,31744,1082401,8659231,33047056]
def z891 : List Nat := [6,1023,31775,1082401,8659208,17809936]
def z892 : List Nat := [6,1023,31775,1082401,8659208,33047056]
def z893 : List Nat := [6,1023,32736,1082401,8659208,17809936]
def z894 : List Nat := [6,1023,32736,1082401,8659208,33047056]
def z895 : List Nat := [6,1023,1015808,1082401,8659208,33047071]
def z896 : List Nat := [6,1023,1015808,1082401,8659231,33047056]
def z897 : List Nat := [6,1023,1015808,1113121,8659208,17318431]
def z898 : List Nat := [6,1023,1015808,1113121,8659231,17318416]
def z899 : List Nat := [6,1023,1015839,1082401,8659208,33047056]
def z900 : List Nat := [6,1023,1015839,1113121,8659208,17318416]
def z901 : List Nat := [6,1023,1016800,1082401,8659208,33047056]
def z902 : List Nat := [6,1023,1016800,1113121,8659208,17318416]
def z903 : List Nat := [6,1023,1082401,8659208,17809936,32505887]
def z904 : List Nat := [6,1023,1082401,8659208,17809936,32506848]
def z905 : List Nat := [6,1023,1082401,8659208,17809951,32505856]
def z906 : List Nat := [6,1023,1082401,8659231,17809936,32505856]
def z907 : List Nat := [6,1024,2065441,8659231,17318416,32505856]
def z908 : List Nat := [6,1055,1015808,1082401,8659208,33047056]
def z909 : List Nat := [6,1055,1082401,8659208,17809936,32505856]
def z910 : List Nat := [6,1055,2065441,8659208,17318416,32505856]
def z911 : List Nat := [6,31744,31775,1015808,1082401,2164802,8659944,32641156]
def z912 : List Nat := [6,31744,31775,1015808,1082401,6494406,8659944,32505856]
def z913 : List Nat := [6,31744,31775,1015808,1083361,2164802,8659208,32641156]
def z914 : List Nat := [6,31744,31775,1015808,1083361,6494406,8659208,32505856]
def z915 : List Nat := [6,31744,31775,1082401,2164802,5214340,8659944,32505856]
def z916 : List Nat := [6,31744,32736,1015808,1082401,2164831,8659208,32641156]
def z917 : List Nat := [6,31744,32736,1015808,1082401,6494406,8659231,32505856]
def z918 : List Nat := [6,31744,32736,1015808,1082401,6494431,8659208,32505856]
def z919 : List Nat := [6,31744,32736,1082401,2164831,5214340,8659208,32505856]
def z920 : List Nat := [6,31744,32736,2065441,2164802,4329604,8659231,32505856]
def z921 : List Nat := [6,31744,33760,1082401,8659208,17318431]
def z922 : List Nat := [6,31744,262144,1083361,2164802,4329631,8659208,32505856]
def z923 : List Nat := [6,31744,1015808,1082401,1083361,2164831,8659208,32641156]
def z924 : List Nat := [6,31744,1015808,1082401,1083361,6494406,8659231,32505856]
def z925 : List Nat := [6,31744,1015808,1082401,1083361,6494431,8659208,32505856]
def z926 : List Nat := [6,31744,1015808,1082401,2164802,2164831,8659944,32641156]
def z927 : List Nat := [6,31744,1015808,1082401,2164802,4329604,8659944,32505857]
def z928 : List Nat := [6,31744,1015808,1082401,2164802,4329605,8659944,32505856]
def z929 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659944,32641156]
def z930 : List Nat := [6,31744,1015808,1082401,2164802,8659231,8659944,32641156]
def z931 : List Nat := [6,31744,1015808,1082401,2164802,8659944,17318431,32641156]
def z932 : List Nat := [6,31744,1015808,1082401,2164802,8659944,32505887,32641156]
def z933 : List Nat := [6,31744,1015808,1082401,2164802,8659944,32641156,32641183]
def z934 : List Nat := [6,31744,1015808,1082401,2164831,6494406,8659944,32505856]
def z935 : List Nat := [6,31744,1015808,1082401,6494406,6494431,8659944,32505856]
def z936 : List Nat := [6,31744,1015808,1082401,6494406,8659231,8659944,32505856]
def z937 : List Nat := [6,31744,1015808,1082401,6494406,8659231,17318896,32505856]
def z938 : List Nat := [6,31744,1015808,1082401,6494406,8659944,17318431,32505856]
def z939 : List Nat := [6,31744,1015808,1082401,6494406,8659944,32505856,32505887]
def z940 : List Nat := [6,31744,1015808,1082401,8659944,32708806]
def z941 : List Nat := [6,31744,1015808,1082401,17318911,25977631]
def z942 : List Nat := [6,31744,1015808,1083361,2164802,2164831,8659208,32641156]
def z943 : List Nat := [6,31744,1015808,1083361,2164802,4329604,8659208,32505857]
def z944 : List Nat := [6,31744,1015808,1083361,2164802,4329605,8659208,32505856]
def z945 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z946 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659208,32573506]
def z947 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659208,32641156]
def z948 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659231,32505856]
def z949 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8659944,32505856]
def z950 : List Nat := [6,31744,1015808,1083361,2164802,4329631,8682760,32505856]
def z951 : List Nat := [6,31744,1015808,1083361,2164802,6494431,8659208,32505856]
def z952 : List Nat := [6,31744,1015808,1083361,2164802,8659208,32505856,32641183]
def z953 : List Nat := [6,31744,1015808,1083361,2164802,8659208,32505887,32641156]
def z954 : List Nat := [6,31744,1015808,1083361,2164802,8659208,32641156,32641183]
def z955 : List Nat := [6,31744,1015808,1083361,2164831,4329631,8659208,32505856]
def z956 : List Nat := [6,31744,1015808,1083361,2164831,6494406,8659208,32505856]
def z957 : List Nat := [6,31744,1015808,1083361,2164831,6494431,8659208,32505856]
def z958 : List Nat := [6,31744,1015808,1083361,2164831,8659208,17318416,32641156]
def z959 : List Nat := [6,31744,1015808,1083361,2164831,8659208,32505856,32641156]
def z960 : List Nat := [6,31744,1015808,1083361,2164831,8659208,32641156]
def z961 : List Nat := [6,31744,1015808,1083361,6494406,6494431,8659208,32505856]
def z962 : List Nat := [6,31744,1015808,1083361,6494406,8659208,32505856,32505887]
def z963 : List Nat := [6,31744,1015808,1083361,6494431,8659208,17318416,32505856]
def z964 : List Nat := [6,31744,1015808,1083361,6494431,8659208,32505856]
def z965 : List Nat := [6,31744,1015808,6494406,17318896,32539681]
def z966 : List Nat := [6,31744,1015808,8659944,9741609,33047056]
def z967 : List Nat := [6,31744,1015839,1082401,8659208,33047071]
def z968 : List Nat := [6,31744,1015839,1082401,8659208,33538576]
def z969 : List Nat := [6,31744,1016800,1082401,8659208,17809951]
def z970 : List Nat := [6,31744,1016800,1082401,8659208,33538576]
def z971 : List Nat := [6,31744,1016800,2065441,8659208,17318431]
def z972 : List Nat := [6,31744,1016800,2065441,8659208,33047056]
def z973 : List Nat := [6,31744,1048575,2065441,8659231,17318416]
def z974 : List Nat := [6,31744,1082401,2164802,2164831,5214340,8659944,32505856]
def z975 : List Nat := [6,31744,1082401,2164802,4329604,8659944,32505887,33521664]
def z976 : List Nat := [6,31744,1082401,2164802,4329631,5214340,8659944,32505856]
def z977 : List Nat := [6,31744,1082401,2164802,5214340,8659231,8659944,32505856]
def z978 : List Nat := [6,31744,1082401,2164802,5214340,8659944,17318431,32505856]
def z979 : List Nat := [6,31744,1082401,2164802,5214340,8659944,32505856,32505887]
def z980 : List Nat := [6,31744,1082401,3115074,8659944,32641156]
def z981 : List Nat := [6,31744,1082401,7313606,8659944,32505856]
def z982 : List Nat := [6,31744,1082401,8659208,17318911,17809951]
def z983 : List Nat := [6,31744,1082401,8659208,17318911,33047071]
def z984 : List Nat := [6,31744,1082401,8659208,17809951,17810416]
def z985 : List Nat := [6,31744,1082401,8659208,17809951,32505887]
def z986 : List Nat := [6,31744,1082401,8659208,17809951,33047071]
def z987 : List Nat := [6,31744,1082401,8659208,17809951,33521664]
def z988 : List Nat := [6,31744,1082401,8659208,17809951,33538576]
def z989 : List Nat := [6,31744,1082401,8659208,17810416,33538576]
def z990 : List Nat := [6,31744,1082401,8659208,32505887,33538576]
def z991 : List Nat := [6,31744,1082401,8659208,32506848,33047071]
def z992 : List Nat := [6,31744,1082401,8659208,32506848,33538576]
def z993 : List Nat := [6,31744,1082401,8659208,33047071,33047536]
def z994 : List Nat := [6,31744,1082401,8659208,33047071,33521664]
def z995 : List Nat := [6,31744,1082401,8659208,33047071,33538576]
def z996 : List Nat := [6,31744,1082401,8659208,33047536,33538576]
def z997 : List Nat := [6,31744,1082401,8659231,17809936,33047056]
def z998 : List Nat := [6,31744,1082401,8659231,17809936,33521664]
def z999 : List Nat := [6,31744,1082401,8659231,33047056,33521664]
def z1000 : List Nat := [6,31744,1082401,17318911,25977631,32505856]
def z1001 : List Nat := [6,31744,1083361,2065441,2164802,4329604,8659231,32505856]
def z1002 : List Nat := [6,31744,1083361,2065441,2164802,4329631,8659208,32505856]
def z1003 : List Nat := [6,31744,1083361,2164802,3115074,4329631,8659208,32505856]
def z1004 : List Nat := [6,31744,1083361,2164802,4329604,8659208,32505887,33521664]
def z1005 : List Nat := [6,31744,1083361,2164802,4329631,5214340,8659208,32505856]
def z1006 : List Nat := [6,31744,1083361,2164802,4329631,8659208,17809936,32505856]
def z1007 : List Nat := [6,31744,1083361,2164802,4329631,8659208,32505856,33521664]
def z1008 : List Nat := [6,31744,1083361,2164831,8659208,32641156]
def z1009 : List Nat := [6,31744,1083361,6494431,8659208,32505856]
def z1010 : List Nat := [6,31744,1083361,6494431,17318416,32505856]
def z1011 : List Nat := [6,31744,1083361,9741609,17318431,32505856]
def z1012 : List Nat := [6,31744,2065441,2164802,4329604,8659231,8659944,32505856]
def z1013 : List Nat := [6,31744,2065441,2164802,4329604,8659231,17318896,32505856]
def z1014 : List Nat := [6,31744,2065441,6494406,8659231,32505856]
def z1015 : List Nat := [6,31744,2065441,8659208,17318431,32505887]
def z1016 : List Nat := [6,31744,2065441,8659208,17318431,33047056]
def z1017 : List Nat := [6,31744,2065441,8659208,32505887,33047056]
def z1018 : List Nat := [6,31744,2065441,8659231,16236015,32505856]
def z1019 : List Nat := [6,31744,2065441,8659231,17318416,32505856]
def z1020 : List Nat := [6,31744,2065441,8659231,17318416,32537600]
def z1021 : List Nat := [6,31744,2065441,8659231,17318416,33047056]
def z1022 : List Nat := [6,31744,2065441,8659231,17318431,32505856]
def z1023 : List Nat := [6,31744,2065441,8659231,17809936,32505856]
def z1024 : List Nat := [6,31744,2065441,8659231,18400817,32505856]
def z1025 : List Nat := [6,31744,2065441,8659231,18859569,32505856]
def z1026 : List Nat := [6,31744,2065441,8659231,25977624,32505856]
def z1027 : List Nat := [6,31744,2065441,8659231,25977631,32505856]
def z1028 : List Nat := [6,31744,2065441,8659231,32505856,33047056]
def z1029 : List Nat := [6,31744,2065441,17318416,24895200,32505856]
def z1030 : List Nat := [6,31744,2065441,17318416,25977631,32505856]
def z1031 : List Nat := [6,31744,2065441,17318431,25977624,32505856]
def z1032 : List Nat := [6,31744,2096161,8659231,17318416,32505856]
def z1033 : List Nat := [6,31744,7313606,8659944,17318416,32505856]
def z1034 : List Nat := [6,31744,8659208,17810416,18859569,32505856]
def z1035 : List Nat := [6,31744,8659231,17318416,18859569,32505856]
def z1036 : List Nat := [6,31744,8659231,17318416,31488990,32505856]
def z1037 : List Nat := [6,31744,8659231,17809936,18400817,32505856]
def z1038 : List Nat := [6,31744,8659944,9741609,17809936,32505856]
def z1039 : List Nat := [6,31745,1015808,1082401,2164802,4329604,8659944,32505856]
def z1040 : List Nat := [6,31745,1015808,1083361,2164802,4329604,8659208,32505856]
def z1041 : List Nat := [6,31775,32736,1015808,1082401,2164802,8659208,32641156]
def z1042 : List Nat := [6,31775,32736,1015808,1082401,6494406,8659208,32505856]
def z1043 : List Nat := [6,31775,32736,1082401,2164802,5214340,8659208,32505856]
def z1044 : List Nat := [6,31775,32736,1082401,8659208,17809936]
def z1045 : List Nat := [6,31775,32736,1082401,8659208,33047056]
def z1046 : List Nat := [6,31775,32736,2065441,2164802,4329604,8659208,32505856]
def z1047 : List Nat := [6,31775,1015808,1082401,2164802,4329604,8683496,32505856]
def z1048 : List Nat := [6,31775,1015808,1082401,8659208,33047071]
def z1049 : List Nat := [6,31775,1015808,1082401,8659231,33047056]
def z1050 : List Nat := [6,31775,1015808,1083361,2164802,4329604,8682760,32505856]
def z1051 : List Nat := [6,31775,1015808,1113121,8659208,33047056]
def z1052 : List Nat := [6,31775,1015839,1082401,8659208,33047056]
def z1053 : List Nat := [6,31775,1047552,1082401,8659208,33047056]
def z1054 : List Nat := [6,31775,1082401,8659208,17809936,32505887]
def z1055 : List Nat := [6,31775,1082401,8659208,17809936,32537600]
def z1056 : List Nat := [6,31775,1082401,8659208,17809951,32505856]
def z1057 : List Nat := [6,31775,1082401,8659231,17809936,32505856]
def z1058 : List Nat := [6,31775,1113121,8659208,17809936,32505856]
def z1059 : List Nat := [6,31775,2065441,8659208,17318416,32505887]
def z1060 : List Nat := [6,31775,2065441,8659208,17318416,32537600]
def z1061 : List Nat := [6,31775,2065441,8659208,17318431,32505856]
def z1062 : List Nat := [6,31775,2065441,8659231,17318416,32505856]
def z1063 : List Nat := [6,31775,2096161,8659208,17318416,32505856]
def z1064 : List Nat := [6,32736,1015808,1082401,2164802,4329604,8682783,32505856]
def z1065 : List Nat := [6,32736,1015808,1082401,2164802,4329631,8682760,32505856]
def z1066 : List Nat := [6,32736,1016800,1082401,8659208,17318431]
def z1067 : List Nat := [6,32736,1016800,1082401,8659208,33047056]
def z1068 : List Nat := [6,32736,1047552,1082401,8659208,17318431]
def z1069 : List Nat := [6,32736,1047552,1082401,8659208,33047056]
def z1070 : List Nat := [6,32736,1082401,8659208,17318431,32506848]
def z1071 : List Nat := [6,32736,1082401,8659208,17318431,32537600]
def z1072 : List Nat := [6,32736,1082401,8659208,17809936,32506848]
def z1073 : List Nat := [6,32736,1082401,8659208,17809936,32537600]
def z1074 : List Nat := [6,1015808,1081377,8659208,17318431,32505856]
def z1075 : List Nat := [6,1015808,1081377,8659231,17318416,32505856]
def z1076 : List Nat := [6,1015808,1082401,2164802,4329604,8682783,8683496,32505856]
def z1077 : List Nat := [6,1015808,1082401,8659208,17318431,32506880]
def z1078 : List Nat := [6,1015808,1082401,8659208,17318911,17333791]
def z1079 : List Nat := [6,1015808,1082401,8659208,17318911,33047071]
def z1080 : List Nat := [6,1015808,1082401,8659208,17319455,32505856]
def z1081 : List Nat := [6,1015808,1082401,8659208,17333791,33047071]
def z1082 : List Nat := [6,1015808,1082401,8659208,32506848,33047071]
def z1083 : List Nat := [6,1015808,1082401,8659208,32537600,33047071]
def z1084 : List Nat := [6,1015808,1082401,8659208,33047071,33047536]
def z1085 : List Nat := [6,1015808,1082401,8659208,33047071,33062416]
def z1086 : List Nat := [6,1015808,1082401,8659208,33047536,33062416]
def z1087 : List Nat := [6,1015808,1082401,8659231,8659944,33047056]
def z1088 : List Nat := [6,1015808,1082401,8659231,8682760,33047056]
def z1089 : List Nat := [6,1015808,1082401,8659231,17318416,32506880]
def z1090 : List Nat := [6,1015808,1082401,8659231,17318448,32505856]
def z1091 : List Nat := [6,1015808,1082401,8659231,17318896,33047056]
def z1092 : List Nat := [6,1015808,1082401,8659231,17319440,32505856]
def z1093 : List Nat := [6,1015808,1082401,8659231,17333776,33047056]
def z1094 : List Nat := [6,1015808,1082401,8659231,32506848,33047056]
def z1095 : List Nat := [6,1015808,1082401,8659231,32537600,33047056]
def z1096 : List Nat := [6,1015808,1082401,8659240,17318431,32505856]
def z1097 : List Nat := [6,1015808,1082401,8659944,8682760,33047056]
def z1098 : List Nat := [6,1015808,1082401,8659944,25977631,32505856]
def z1099 : List Nat := [6,1015808,1082401,8659967,25977631,32505856]
def z1100 : List Nat := [6,1015808,1082401,8660232,17318431,32505856]
def z1101 : List Nat := [6,1015808,1082401,8660255,17318416,32505856]
def z1102 : List Nat := [6,1015808,1082401,8682760,25977631,32505856]
def z1103 : List Nat := [6,1015808,1082401,8682783,25977631,32505856]
def z1104 : List Nat := [6,1015808,1082401,17318896,25977631,32505856]
def z1105 : List Nat := [6,1015808,1082401,17318911,25977631,32505856]
def z1106 : List Nat := [6,1015808,1082401,17333776,25977631,32505856]
def z1107 : List Nat := [6,1015808,1082401,17333791,25977631,32505856]
def z1108 : List Nat := [6,1015808,1113121,8659208,17318431,17318896]
def z1109 : List Nat := [6,1015808,1113121,8659208,17318431,32537600]
def z1110 : List Nat := [6,1015808,1113121,8659208,17318896,33047056]
def z1111 : List Nat := [6,1015808,1113121,8659208,32506848,33047056]
def z1112 : List Nat := [6,1015808,1113121,8659231,17318416,32537600]
def z1113 : List Nat := [6,1015808,1113121,8659944,25977624,32505856]
def z1114 : List Nat := [6,1015808,1113121,17318896,25977624,32505856]
def z1115 : List Nat := [6,1015808,8659208,17318431,32473054,32505856]
def z1116 : List Nat := [6,1015808,8659208,17318896,18415153,32505856]
def z1117 : List Nat := [6,1015808,8659231,17318416,32473054,32505856]
def z1118 : List Nat := [6,1015808,8659231,17318896,18400817,32505856]
def z1119 : List Nat := [6,1015808,8659944,9741609,17318431,32505856]
def z1120 : List Nat := [6,1015808,8659944,9764137,17318416,32505856]
def z1121 : List Nat := [6,1015839,1016800,1082401,8659208,33047056]
def z1122 : List Nat := [6,1015839,1016800,1113121,8659208,17318416]
def z1123 : List Nat := [6,1015839,1047552,1082401,8659208,33047056]
def z1124 : List Nat := [6,1015840,1082401,8659208,17318431,32505856]
def z1125 : List Nat := [6,1015840,1082401,8659231,17318416,32505856]
def z1126 : List Nat := [6,1016800,1047552,1082401,8659208,17318431]
def z1127 : List Nat := [6,1016800,1047552,1082401,8659208,33047056]
def z1128 : List Nat := [6,1016800,1082401,8659208,17318431,32506848]
def z1129 : List Nat := [6,1016800,1082401,8659208,17318431,33521664]
def z1130 : List Nat := [6,1016800,1082401,8659208,17809951,32505856]
def z1131 : List Nat := [6,1016800,1082401,8659231,17318416,32506848]
def z1132 : List Nat := [6,1016800,1082401,8659231,17318416,33521664]
def z1133 : List Nat := [6,1016800,1082401,8659231,17809936,32505856]
def z1134 : List Nat := [6,1016800,1113121,8659208,17318416,32506848]
def z1135 : List Nat := [6,1016800,1113121,8659208,17318416,33521664]
def z1136 : List Nat := [6,1016800,1113121,8659208,17809936,32505856]
def z1137 : List Nat := [6,1016800,2065441,8659208,17318431,32505856]
def z1138 : List Nat := [6,1016800,2065441,8659231,17318416,32505856]
def z1139 : List Nat := [6,1016800,2096161,8659208,17318416,32505856]
def z1140 : List Nat := [6,1047552,1082401,8659208,17318431,32537600]
def z1141 : List Nat := [6,1047552,1082401,8659208,17318431,33521664]
def z1142 : List Nat := [6,1047552,1082401,8659208,17809951,32505856]
def z1143 : List Nat := [6,1047552,1082401,8659231,17318416,32537600]
def z1144 : List Nat := [6,1047552,1082401,8659231,17318416,33521664]
def z1145 : List Nat := [6,1047552,1082401,8659231,17809936,32505856]
def z1146 : List Nat := [6,1082401,8659208,17318431,32506848,32537600]
def z1147 : List Nat := [6,1082401,8659208,17318431,32506848,33521664]
def z1148 : List Nat := [6,1082401,8659208,17318431,32537600,33521664]
def z1149 : List Nat := [6,1082401,8659208,17318911,17333791,32505856]
def z1150 : List Nat := [6,1082401,8659208,17318911,17809951,32505856]
def z1151 : List Nat := [6,1082401,8659208,17333791,17809951,32505856]
def z1152 : List Nat := [6,1082401,8659208,17809936,32505887,32506848]
def z1153 : List Nat := [6,1082401,8659208,17809936,32505887,32537600]
def z1154 : List Nat := [6,1082401,8659208,17809936,32506848,32537600]
def z1155 : List Nat := [6,1082401,8659208,17809951,17810416,32505856]
def z1156 : List Nat := [6,1082401,8659208,17809951,17825296,32505856]
def z1157 : List Nat := [6,1082401,8659208,17810416,17825296,32505856]
def z1158 : List Nat := [6,1082401,8659231,8659944,17809936,32505856]
def z1159 : List Nat := [6,1082401,8659231,8682760,17809936,32505856]
def z1160 : List Nat := [6,1082401,8659231,17318416,32506848,33521664]
def z1161 : List Nat := [6,1082401,8659231,17318416,32537600,33521664]
def z1162 : List Nat := [6,1082401,8659231,17318896,17809936,32505856]
def z1163 : List Nat := [6,1082401,8659231,17333776,17809936,32505856]
def z1164 : List Nat := [6,1082401,8659944,8682760,17809936,32505856]
def z1165 : List Nat := [6,1113121,8659208,8659944,17809936,32505856]
def z1166 : List Nat := [6,1113121,8659208,17318416,32506848,33521664]
def z1167 : List Nat := [6,1113121,8659208,17318896,17809936,32505856]
def z1168 : List Nat := [6,1113121,8659208,17809936,17810416,32505856]
def z1169 : List Nat := [6,1113121,8659208,17809936,32505856,32506848]
def z1170 : List Nat := [6,1113121,8659208,17809936,32505856,33553439]
def z1171 : List Nat := [6,2065441,8659208,17318416,32505887,32537600]
def z1172 : List Nat := [6,2065441,8659208,17318431,17333776,32505856]
def z1173 : List Nat := [6,2065441,8659231,8682760,17318416,32505856]
def z1174 : List Nat := [6,2065441,8659231,8682783,17318416,32505856]
def z1175 : List Nat := [6,2065441,8659231,17318416,17333776,32505856]
def z1176 : List Nat := [6,2065441,8659231,17318416,32505856,32537600]
def z1177 : List Nat := [6,2065441,8659231,17318416,32505856,33522687]
def z1178 : List Nat := [7,1,992,31744,1015808,1082401,2164802,8659208,32641156]
def z1179 : List Nat := [7,1,992,31744,1015808,1082401,6494406,8659208,32505856]
def z1180 : List Nat := [7,1,992,31744,1082401,2164802,5214340,8659208,32505856]
def z1181 : List Nat := [7,1,992,31744,2065441,2164802,4329604,8659208,32505856]
def z1182 : List Nat := [7,1,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z1183 : List Nat := [7,1,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z1184 : List Nat := [7,1,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z1185 : List Nat := [7,8,992,31744,1082401,8659208,17809936]
def z1186 : List Nat := [7,8,992,1015808,1113121,8659208,17318416]
def z1187 : List Nat := [7,31,32,1015808,1082401,8659208,33047056]
def z1188 : List Nat := [7,31,32,1082401,8659208,17809936,32505856]
def z1189 : List Nat := [7,31,192,31744,1015808,1082401,6494406,8659208,32505856]
def z1190 : List Nat := [7,31,992,31744,262144,1082401,2164802,8659208,32641156]
def z1191 : List Nat := [7,31,992,31744,262144,1082401,6494406,8659208,32505856]
def z1192 : List Nat := [7,31,992,31744,507375,1082401,8659208]
def z1193 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32641156]
def z1194 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32708806]
def z1195 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659944,32641156]
def z1196 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8682760,32641156]
def z1197 : List Nat := [7,31,992,31744,1015808,1082401,2164831,8659208,32641156]
def z1198 : List Nat := [7,31,992,31744,1015808,1082401,3115074,8659208,32641156]
def z1199 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659208,32505856]
def z1200 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659208,32573506]
def z1201 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659208,32708806]
def z1202 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659208,33047056]
def z1203 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659231,32505856]
def z1204 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659944,32505856]
def z1205 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8682760,32505856]
def z1206 : List Nat := [7,31,992,31744,1015808,1082401,6494431,8659208,32505856]
def z1207 : List Nat := [7,31,992,31744,1015808,1082401,7313606,8659208,32505856]
def z1208 : List Nat := [7,31,992,31744,1015808,1082401,8659208,17318416,32708806]
def z1209 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32505856,32708806]
def z1210 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32573506,32641156]
def z1211 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32573506,32708806]
def z1212 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32708806]
def z1213 : List Nat := [7,31,992,31744,1015808,1083361,2164802,8659208,32641156]
def z1214 : List Nat := [7,31,992,31744,1015808,1083361,6494406,8659208,32505856]
def z1215 : List Nat := [7,31,992,31744,1015808,2065441,6494406,8659208,32505856]
def z1216 : List Nat := [7,31,992,31744,1015808,9741609,18400817]
def z1217 : List Nat := [7,31,992,31744,1015808,9741609,25977624]
def z1218 : List Nat := [7,31,992,31744,1015808,18400817,25977624]
def z1219 : List Nat := [7,31,992,31744,1049633,8659208,17318416]
def z1220 : List Nat := [7,31,992,31744,1082401,2065441,2164802,8659208,32641156]
def z1221 : List Nat := [7,31,992,31744,1082401,2065441,6494406,8659208,32505856]
def z1222 : List Nat := [7,31,992,31744,1082401,2164802,3115074,8659208,32641156]
def z1223 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8650752,32505856]
def z1224 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,32768000]
def z1225 : List Nat := [7,31,992,31744,1082401,2164802,4591748,8659208,32505856]
def z1226 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,32505856]
def z1227 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,32573506]
def z1228 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,32641156]
def z1229 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,33047056]
def z1230 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659944,32505856]
def z1231 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8682760,32505856]
def z1232 : List Nat := [7,31,992,31744,1082401,2164802,7313606,8659208,32505856]
def z1233 : List Nat := [7,31,992,31744,1082401,2164802,8659208,17809936,32641156]
def z1234 : List Nat := [7,31,992,31744,1082401,2164802,8659208,32505856,33525892]
def z1235 : List Nat := [7,31,992,31744,1082401,2164802,8659208,32641156,33521664]
def z1236 : List Nat := [7,31,992,31744,1082401,2164802,8659208,32641156,33525892]
def z1237 : List Nat := [7,31,992,31744,1082401,2164831,5214340,8659208,32505856]
def z1238 : List Nat := [7,31,992,31744,1082401,3115074,5214340,8659208,32505856]
def z1239 : List Nat := [7,31,992,31744,1082401,3115074,6494406,8659208,32505856]
def z1240 : List Nat := [7,31,992,31744,1082401,3115074,7313606,8659208,32505856]
def z1241 : List Nat := [7,31,992,31744,1082401,3115074,8659208,17318416,32641156]
def z1242 : List Nat := [7,31,992,31744,1082401,3115074,8659208,32505856,32641156]
def z1243 : List Nat := [7,31,992,31744,1082401,3115074,8659208,32641156]
def z1244 : List Nat := [7,31,992,31744,1082401,6494406,7313606,8659208,32505856]
def z1245 : List Nat := [7,31,992,31744,1082401,6494406,8659208,17809936,32505856]
def z1246 : List Nat := [7,31,992,31744,1082401,6494406,8659208,32505856,33521664]
def z1247 : List Nat := [7,31,992,31744,1082401,7313606,8659208]
def z1248 : List Nat := [7,31,992,31744,1082401,7313606,8659208,17318416,32505856]
def z1249 : List Nat := [7,31,992,31744,1082401,7313606,8659208,32505856]
def z1250 : List Nat := [7,31,992,31744,1082401,8659208,15744495]
def z1251 : List Nat := [7,31,992,31744,1082401,8659208,17351184]
def z1252 : List Nat := [7,31,992,31744,1082401,8659208,17809936]
def z1253 : List Nat := [7,31,992,31744,1082401,8659208,17809951]
def z1254 : List Nat := [7,31,992,31744,1082401,8659208,18366992]
def z1255 : List Nat := [7,31,992,31744,1082401,8659208,26207000]
def z1256 : List Nat := [7,31,992,31744,1082401,8659208,32708806]
def z1257 : List Nat := [7,31,992,31744,1082401,8659208,33047056]
def z1258 : List Nat := [7,31,992,31744,1082401,8659208,33047071]
def z1259 : List Nat := [7,31,992,31744,1082401,8659208,33317656]
def z1260 : List Nat := [7,31,992,31744,1082401,8659231,17809936]
def z1261 : List Nat := [7,31,992,31744,1082401,8659231,33047056]
def z1262 : List Nat := [7,31,992,31744,1082401,8691976,17318416]
def z1263 : List Nat := [7,31,992,31744,1082401,9707784,17318416]
def z1264 : List Nat := [7,31,992,31744,1082401,9741609,17809936]
def z1265 : List Nat := [7,31,992,31744,1082401,9741609,33047056]
def z1266 : List Nat := [7,31,992,31744,1082401,17809936,24895223]
def z1267 : List Nat := [7,31,992,31744,1082401,24895223,33047056]
def z1268 : List Nat := [7,31,992,31744,1083361,2164802,5214340,8659208,32505856]
def z1269 : List Nat := [7,31,992,31744,1113121,8659208,17809936]
def z1270 : List Nat := [7,31,992,31744,1113121,8659208,33047056]
def z1271 : List Nat := [7,31,992,31744,1344545,2164802,4329604,8659208,32505856]
def z1272 : List Nat := [7,31,992,31744,2065441,2164802,4329604,8659208,32505856]
def z1273 : List Nat := [7,31,992,31744,2065441,2164802,4329604,8659231,32505856]
def z1274 : List Nat := [7,31,992,31744,2065441,2164802,4329604,8682760,32505856]
def z1275 : List Nat := [7,31,992,31744,2065441,2164802,4329631,8659208,32505856]
def z1276 : List Nat := [7,31,992,31744,2065441,2164802,5214340,8659208,32505856]
def z1277 : List Nat := [7,31,992,31744,2065441,2164802,6494406,8659208,32505856]
def z1278 : List Nat := [7,31,992,31744,2065441,2164802,8659208,32505856,32641156]
def z1279 : List Nat := [7,31,992,31744,2065441,6494406,8659208,17318416,32505856]
def z1280 : List Nat := [7,31,992,31744,2065441,6494406,8659208,32505856]
def z1281 : List Nat := [7,31,992,31744,2065441,8659208,17809936]
def z1282 : List Nat := [7,31,992,31744,6494406,8659208,17809936]
def z1283 : List Nat := [7,31,992,31744,6494406,17318416,32776456]
def z1284 : List Nat := [7,31,992,31744,7313606,8659208,17318416]
def z1285 : List Nat := [7,31,992,31744,8659208,9741609,17809936]
def z1286 : List Nat := [7,31,992,31744,8659208,9741609,33047056]
def z1287 : List Nat := [7,31,992,31744,8659208,17318416,32504798]
def z1288 : List Nat := [7,31,992,31744,8659208,17809936,18400817]
def z1289 : List Nat := [7,31,992,31744,8659208,17809936,18859569]
def z1290 : List Nat := [7,31,992,31744,8659208,17809936,32472030]
def z1291 : List Nat := [7,31,992,31744,8659208,32472030,33047056]
def z1292 : List Nat := [7,31,992,31744,9741609,17318416,32776456]
def z1293 : List Nat := [7,31,992,31744,9741609,18400817,32505856]
def z1294 : List Nat := [7,31,992,31744,9741609,25977624,32505856]
def z1295 : List Nat := [7,31,992,31744,18400817,25977624,32505856]
def z1296 : List Nat := [7,31,992,31775,1082401,8659208,17809936]
def z1297 : List Nat := [7,31,992,31775,1082401,8659208,33047056]
def z1298 : List Nat := [7,31,992,32736,1082401,8659208,17809936]
def z1299 : List Nat := [7,31,992,32736,1082401,8659208,33047056]
def z1300 : List Nat := [7,31,992,32768,1113121,8659208,17318416]
def z1301 : List Nat := [7,31,992,262144,1082401,2164802,4329604,8682760,32505856]
def z1302 : List Nat := [7,31,992,507375,1015808,1082401,8659208]
def z1303 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z1304 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32573506]
def z1305 : List Nat := [7,31,992,1015808,1082401,2164802,5214340,8682760,32505856]
def z1306 : List Nat := [7,31,992,1015808,1082401,2164802,6494406,8682760,32505856]
def z1307 : List Nat := [7,31,992,1015808,1082401,2164802,8659208,8682760,32641156]
def z1308 : List Nat := [7,31,992,1015808,1082401,2164802,8682760,17318416,32641156]
def z1309 : List Nat := [7,31,992,1015808,1082401,2164802,8682760,32505856,32641156]
def z1310 : List Nat := [7,31,992,1015808,1082401,2164802,8682760,32641156]
def z1311 : List Nat := [7,31,992,1015808,1082401,6494406,8659208,8682760,32505856]
def z1312 : List Nat := [7,31,992,1015808,1082401,6494406,8659208,17333776,32505856]
def z1313 : List Nat := [7,31,992,1015808,1082401,6494406,8682760,17318416,32505856]
def z1314 : List Nat := [7,31,992,1015808,1082401,6494406,8682760,32505856]
def z1315 : List Nat := [7,31,992,1015808,1082401,6494406,17333776]
def z1316 : List Nat := [7,31,992,1015808,1082401,8659208,33047056]
def z1317 : List Nat := [7,31,992,1015808,1082401,8659208,33047071]
def z1318 : List Nat := [7,31,992,1015808,1082401,8659208,33080881]
def z1319 : List Nat := [7,31,992,1015808,1082401,8659208,33538576]
def z1320 : List Nat := [7,31,992,1015808,1082401,8659231,33047056]
def z1321 : List Nat := [7,31,992,1015808,1082401,9741609,33047056]
def z1322 : List Nat := [7,31,992,1015808,1082401,17333776,25977624]
def z1323 : List Nat := [7,31,992,1015808,1082401,24895223,33047056]
def z1324 : List Nat := [7,31,992,1015808,1113121,8659208,16236015]
def z1325 : List Nat := [7,31,992,1015808,1113121,8659208,17318416]
def z1326 : List Nat := [7,31,992,1015808,1113121,8659208,17318431]
def z1327 : List Nat := [7,31,992,1015808,1113121,8659208,17809936]
def z1328 : List Nat := [7,31,992,1015808,1113121,8659208,25977624]
def z1329 : List Nat := [7,31,992,1015808,1113121,8659231,17318416]
def z1330 : List Nat := [7,31,992,1015808,1113121,17318416,24895223]
def z1331 : List Nat := [7,31,992,1015808,1113121,17318416,25977624]
def z1332 : List Nat := [7,31,992,1015808,2065441,2164802,4329604,8682760,32505856]
def z1333 : List Nat := [7,31,992,1015808,2065441,8659208,33047056]
def z1334 : List Nat := [7,31,992,1015808,2096161,8659208,17318416]
def z1335 : List Nat := [7,31,992,1015808,6494406,17318416,32539681]
def z1336 : List Nat := [7,31,992,1015808,8659208,9741609,33047056]
def z1337 : List Nat := [7,31,992,1015808,8659208,17318416,18415153]
def z1338 : List Nat := [7,31,992,1015808,8659208,17318416,32441310]
def z1339 : List Nat := [7,31,992,1015808,8659208,32472030,33047056]
def z1340 : List Nat := [7,31,992,1015808,9741609,17318416,32539681]
def z1341 : List Nat := [7,31,992,1015808,9741609,18400817,32505856]
def z1342 : List Nat := [7,31,992,1015808,9741609,25977624,32505856]
def z1343 : List Nat := [7,31,992,1015808,18400817,25977624,32505856]
def z1344 : List Nat := [7,31,992,1015839,1082401,8659208,33047056]
def z1345 : List Nat := [7,31,992,1015839,1113121,8659208,17318416]
def z1346 : List Nat := [7,31,992,1016800,1082401,8659208,33047056]
def z1347 : List Nat := [7,31,992,1016800,1113121,8659208,17318416]
def z1348 : List Nat := [7,31,992,1047552,1082401,8659208,17809936]
def z1349 : List Nat := [7,31,992,1048575,1082401,8659208,17809936]
def z1350 : List Nat := [7,31,992,1080320,1082401,8659208,17318416]
def z1351 : List Nat := [7,31,992,1082401,1113121,8659208,17809936]
def z1352 : List Nat := [7,31,992,1082401,2065441,2164802,4329604,8682760,32505856]
def z1353 : List Nat := [7,31,992,1082401,2164802,3115074,4329604,8682760,32505856]
def z1354 : List Nat := [7,31,992,1082401,2164802,4329604,8682760,32505856,33521664]
def z1355 : List Nat := [7,31,992,1082401,2164802,5214340,8659208,8682760,32505856]
def z1356 : List Nat := [7,31,992,1082401,2164802,5214340,8682760,17318416,32505856]
def z1357 : List Nat := [7,31,992,1082401,2164802,5214340,8682760,32505856]
def z1358 : List Nat := [7,31,992,1082401,6494406,17333776,32505856]
def z1359 : List Nat := [7,31,992,1082401,8659208,15744495,32505856]
def z1360 : List Nat := [7,31,992,1082401,8659208,17333776,17809936]
def z1361 : List Nat := [7,31,992,1082401,8659208,17333776,33047056]
def z1362 : List Nat := [7,31,992,1082401,8659208,17809936,17825296]
def z1363 : List Nat := [7,31,992,1082401,8659208,17809936,32505856]
def z1364 : List Nat := [7,31,992,1082401,8659208,17809936,32505887]
def z1365 : List Nat := [7,31,992,1082401,8659208,17809936,32506848]
def z1366 : List Nat := [7,31,992,1082401,8659208,17809936,32539681]
def z1367 : List Nat := [7,31,992,1082401,8659208,17809936,33047056]
def z1368 : List Nat := [7,31,992,1082401,8659208,17809936,33521664]
def z1369 : List Nat := [7,31,992,1082401,8659208,17809936,33522687]
def z1370 : List Nat := [7,31,992,1082401,8659208,17809936,33538576]
def z1371 : List Nat := [7,31,992,1082401,8659208,17809951,32505856]
def z1372 : List Nat := [7,31,992,1082401,8659208,32505856,33538576]
def z1373 : List Nat := [7,31,992,1082401,8659208,32537600,33047056]
def z1374 : List Nat := [7,31,992,1082401,8659208,32538623,33047056]
def z1375 : List Nat := [7,31,992,1082401,8659208,33047056,33062416]
def z1376 : List Nat := [7,31,992,1082401,8659208,33047056,33521664]
def z1377 : List Nat := [7,31,992,1082401,8659208,33047056,33522687]
def z1378 : List Nat := [7,31,992,1082401,8659208,33047056,33538576]
def z1379 : List Nat := [7,31,992,1082401,8659231,17809936,32505856]
def z1380 : List Nat := [7,31,992,1082401,9741609,17809936,32505856]
def z1381 : List Nat := [7,31,992,1082401,17333776,25977624,32505856]
def z1382 : List Nat := [7,31,992,1082401,17809936,24895223,32505856]
def z1383 : List Nat := [7,31,992,1113121,2164802,8659208,17809936]
def z1384 : List Nat := [7,31,992,1113121,8659208,9412872,17318416]
def z1385 : List Nat := [7,31,992,1113121,8659208,17318416,17809936]
def z1386 : List Nat := [7,31,992,1113121,8659208,17318416,32537600]
def z1387 : List Nat := [7,31,992,1113121,8659208,17318416,32538623]
def z1388 : List Nat := [7,31,992,1113121,8659208,17809936]
def z1389 : List Nat := [7,31,992,1113121,8659208,17809936,32505856]
def z1390 : List Nat := [7,31,992,2065441,2164802,4329604,8659208,8682760,32505856]
def z1391 : List Nat := [7,31,992,2065441,2164802,4329604,8682760,17318416,32505856]
def z1392 : List Nat := [7,31,992,2065441,2164802,4329604,8682760,32505856]
def z1393 : List Nat := [7,31,992,2065441,8659208,17809936,32505856]
def z1394 : List Nat := [7,31,992,6494406,8659208,17809936,32505856]
def z1395 : List Nat := [7,31,992,8659208,9741609,17809936,32505856]
def z1396 : List Nat := [7,31,992,8659208,17809936,18400817,32505856]
def z1397 : List Nat := [7,31,992,8659208,17809936,18859569,32505856]
def z1398 : List Nat := [7,31,992,8659208,17809936,32472030,32505856]
def z1399 : List Nat := [7,31,1023,31744,1082401,8659208,17809936]
def z1400 : List Nat := [7,31,1023,31744,1082401,8659208,33047056]
def z1401 : List Nat := [7,31,1023,1015808,1082401,8659208,33047056]
def z1402 : List Nat := [7,31,1023,1015808,1113121,8659208,17318416]
def z1403 : List Nat := [7,31,1023,1082401,8659208,17809936,32505856]
def z1404 : List Nat := [7,31,1024,1015808,1082401,8659208,33047056]
def z1405 : List Nat := [7,31,1024,1082401,8659208,17809936,32505856]
def z1406 : List Nat := [7,31,1024,2065441,8659208,17318416,32505856]
def z1407 : List Nat := [7,31,31744,32736,1015808,1082401,2164802,8659208,32641156]
def z1408 : List Nat := [7,31,31744,32736,1015808,1082401,6494406,8659208,32505856]
def z1409 : List Nat := [7,31,31744,32736,1082401,2164802,5214340,8659208,32505856]
def z1410 : List Nat := [7,31,31744,32736,1082401,8659208,17809936]
def z1411 : List Nat := [7,31,31744,32736,1082401,8659208,33047056]
def z1412 : List Nat := [7,31,31744,32736,2065441,2164802,4329604,8659208,32505856]
def z1413 : List Nat := [7,31,31744,33760,1082401,8659208,17318416]
def z1414 : List Nat := [7,31,31744,262144,1082401,2164802,4329604,8659944,32505856]
def z1415 : List Nat := [7,31,31744,262144,1083361,2164802,4329604,8659208,32505856]
def z1416 : List Nat := [7,31,31744,507375,1015808,1082401,8659208]
def z1417 : List Nat := [7,31,31744,1015808,1082401,1083361,2164802,8659208,32641156]
def z1418 : List Nat := [7,31,31744,1015808,1082401,1083361,6494406,8659208,32505856]
def z1419 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z1420 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,32573506]
def z1421 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8683496,32505856]
def z1422 : List Nat := [7,31,31744,1015808,1082401,2164802,5214340,8659944,32505856]
def z1423 : List Nat := [7,31,31744,1015808,1082401,2164802,6494406,8659944,32505856]
def z1424 : List Nat := [7,31,31744,1015808,1082401,2164802,8659208,8659944,32641156]
def z1425 : List Nat := [7,31,31744,1015808,1082401,2164802,8659944,17318416,32641156]
def z1426 : List Nat := [7,31,31744,1015808,1082401,2164802,8659944,32505856,32641156]
def z1427 : List Nat := [7,31,31744,1015808,1082401,2164802,8659944,32641156]
def z1428 : List Nat := [7,31,31744,1015808,1082401,6494406,8659208,8659944,32505856]
def z1429 : List Nat := [7,31,31744,1015808,1082401,6494406,8659208,17318896,32505856]
def z1430 : List Nat := [7,31,31744,1015808,1082401,6494406,8659944,17318416,32505856]
def z1431 : List Nat := [7,31,31744,1015808,1082401,6494406,8659944,32505856]
def z1432 : List Nat := [7,31,31744,1015808,1082401,6494406,17318896]
def z1433 : List Nat := [7,31,31744,1015808,1082401,8659208,33047056]
def z1434 : List Nat := [7,31,31744,1015808,1082401,8659208,33047071]
def z1435 : List Nat := [7,31,31744,1015808,1082401,8659208,33538576]
def z1436 : List Nat := [7,31,31744,1015808,1082401,8659231,33047056]
def z1437 : List Nat := [7,31,31744,1015808,1082401,9741609,33047056]
def z1438 : List Nat := [7,31,31744,1015808,1082401,17318896,25977624]
def z1439 : List Nat := [7,31,31744,1015808,1082401,24895223,33047056]
def z1440 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z1441 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32573506]
def z1442 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659231,32505856]
def z1443 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659944,32505856]
def z1444 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8682760,32505856]
def z1445 : List Nat := [7,31,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z1446 : List Nat := [7,31,31744,1015808,1083361,2164802,6494406,8659208,32505856]
def z1447 : List Nat := [7,31,31744,1015808,1083361,2164802,8659208,17318416,32641156]
def z1448 : List Nat := [7,31,31744,1015808,1083361,2164802,8659208,32505856,32641156]
def z1449 : List Nat := [7,31,31744,1015808,1083361,2164802,8659208,32641156]
def z1450 : List Nat := [7,31,31744,1015808,1083361,6494406,8659208,17318416,32505856]
def z1451 : List Nat := [7,31,31744,1015808,1083361,6494406,8659208,32505856]
def z1452 : List Nat := [7,31,31744,1015808,1113121,8659208,33047056]
def z1453 : List Nat := [7,31,31744,1015808,2065441,2164802,4329604,8659944,32505856]
def z1454 : List Nat := [7,31,31744,1015808,2065441,8659208,33047056]
def z1455 : List Nat := [7,31,31744,1015808,6494406,8659208,17318896]
def z1456 : List Nat := [7,31,31744,1015808,8659208,9741609,33047056]
def z1457 : List Nat := [7,31,31744,1015808,8659208,17318896,18400817]
def z1458 : List Nat := [7,31,31744,1015808,8659208,32472030,33047056]
def z1459 : List Nat := [7,31,31744,1015808,9741609,18400817,32505856]
def z1460 : List Nat := [7,31,31744,1015808,9741609,25977624,32505856]
def z1461 : List Nat := [7,31,31744,1015808,18400817,25977624,32505856]
def z1462 : List Nat := [7,31,31744,1015839,1082401,8659208,33047056]
def z1463 : List Nat := [7,31,31744,1016800,1082401,8659208,17809936]
def z1464 : List Nat := [7,31,31744,1016800,2065441,8659208,17318416]
def z1465 : List Nat := [7,31,31744,1047552,1082401,8659208,33047056]
def z1466 : List Nat := [7,31,31744,1048575,1082401,8659208,17809936]
def z1467 : List Nat := [7,31,31744,1048575,2065441,8659208,17318416]
def z1468 : List Nat := [7,31,31744,1082401,1083361,8659208,33047056]
def z1469 : List Nat := [7,31,31744,1082401,2065441,8659208,33047056]
def z1470 : List Nat := [7,31,31744,1082401,2164802,3115074,4329604,8659944,32505856]
def z1471 : List Nat := [7,31,31744,1082401,2164802,4329604,8659944,32505856,33521664]
def z1472 : List Nat := [7,31,31744,1082401,2164802,5214340,8659208,8659944,32505856]
def z1473 : List Nat := [7,31,31744,1082401,2164802,5214340,8659944,17318416,32505856]
def z1474 : List Nat := [7,31,31744,1082401,2164802,5214340,8659944,32505856]
def z1475 : List Nat := [7,31,31744,1082401,6494406,17318896,32505856]
def z1476 : List Nat := [7,31,31744,1082401,8659208,15744495,32505856]
def z1477 : List Nat := [7,31,31744,1082401,8659208,17318896,17809936]
def z1478 : List Nat := [7,31,31744,1082401,8659208,17318896,33047056]
def z1479 : List Nat := [7,31,31744,1082401,8659208,17809936,17810416]
def z1480 : List Nat := [7,31,31744,1082401,8659208,17809936,32505856]
def z1481 : List Nat := [7,31,31744,1082401,8659208,17809936,32505887]
def z1482 : List Nat := [7,31,31744,1082401,8659208,17809936,32537600]
def z1483 : List Nat := [7,31,31744,1082401,8659208,17809936,33047056]
def z1484 : List Nat := [7,31,31744,1082401,8659208,17809936,33521664]
def z1485 : List Nat := [7,31,31744,1082401,8659208,17809936,33538576]
def z1486 : List Nat := [7,31,31744,1082401,8659208,17809936,33553439]
def z1487 : List Nat := [7,31,31744,1082401,8659208,17809951,32505856]
def z1488 : List Nat := [7,31,31744,1082401,8659208,18859569,32505856]
def z1489 : List Nat := [7,31,31744,1082401,8659208,32505856,33538576]
def z1490 : List Nat := [7,31,31744,1082401,8659208,32506848,33047056]
def z1491 : List Nat := [7,31,31744,1082401,8659208,32538623,33047056]
def z1492 : List Nat := [7,31,31744,1082401,8659208,33047056,33047536]
def z1493 : List Nat := [7,31,31744,1082401,8659208,33047056,33521664]
def z1494 : List Nat := [7,31,31744,1082401,8659208,33047056,33538576]
def z1495 : List Nat := [7,31,31744,1082401,8659208,33047056,33553439]
def z1496 : List Nat := [7,31,31744,1082401,8659231,17809936,32505856]
def z1497 : List Nat := [7,31,31744,1082401,9741609,17809936,32505856]
def z1498 : List Nat := [7,31,31744,1082401,17318896,25977624,32505856]
def z1499 : List Nat := [7,31,31744,1082401,17809936,24895223,32505856]
def z1500 : List Nat := [7,31,31744,1083361,2065441,2164802,4329604,8659208,32505856]
def z1501 : List Nat := [7,31,31744,1083361,2164802,3115074,4329604,8659208,32505856]
def z1502 : List Nat := [7,31,31744,1083361,2164802,4329604,8659208,17809936,32505856]
def z1503 : List Nat := [7,31,31744,1083361,2164802,4329604,8659208,32505856,33521664]
def z1504 : List Nat := [7,31,31744,1083361,2164802,8659208,32641156]
def z1505 : List Nat := [7,31,31744,1083361,6494406,8659208,32505856]
def z1506 : List Nat := [7,31,31744,1083361,6494406,17318416,32505856]
def z1507 : List Nat := [7,31,31744,1083361,8659208,18400817,32505856]
def z1508 : List Nat := [7,31,31744,1083361,9741609,17318416,32505856]
def z1509 : List Nat := [7,31,31744,1113121,8659208,17809936,32505856]
def z1510 : List Nat := [7,31,31744,2065441,2164802,4329604,8659208,8659944,32505856]
def z1511 : List Nat := [7,31,31744,2065441,2164802,4329604,8659208,17318896,32505856]
def z1512 : List Nat := [7,31,31744,2065441,6494406,8659208,32505856]
def z1513 : List Nat := [7,31,31744,2065441,8659208,16236015,32505856]
def z1514 : List Nat := [7,31,31744,2065441,8659208,17318416,32505856]
def z1515 : List Nat := [7,31,31744,2065441,8659208,17318416,32505887]
def z1516 : List Nat := [7,31,31744,2065441,8659208,17318416,32537600]
def z1517 : List Nat := [7,31,31744,2065441,8659208,17318416,33047056]
def z1518 : List Nat := [7,31,31744,2065441,8659208,17318431,32505856]
def z1519 : List Nat := [7,31,31744,2065441,8659208,17809936,32505856]
def z1520 : List Nat := [7,31,31744,2065441,8659208,18400817,32505856]
def z1521 : List Nat := [7,31,31744,2065441,8659208,18859569,32505856]
def z1522 : List Nat := [7,31,31744,2065441,8659208,25977624,32505856]
def z1523 : List Nat := [7,31,31744,2065441,8659208,32505856,33047056]
def z1524 : List Nat := [7,31,31744,2065441,8659231,17318416,32505856]
def z1525 : List Nat := [7,31,31744,2065441,17318416,24895223,32505856]
def z1526 : List Nat := [7,31,31744,2065441,17318416,25977624,32505856]
def z1527 : List Nat := [7,31,31744,2096161,8659208,17318416,32505856]
def z1528 : List Nat := [7,31,31744,2164802,4329604,17318896,32776456]
def z1529 : List Nat := [7,31,31744,6494406,8659208,17318896,32505856]
def z1530 : List Nat := [7,31,31744,6494406,8659208,17809936,32505856]
def z1531 : List Nat := [7,31,31744,8659208,9741609,17809936,32505856]
def z1532 : List Nat := [7,31,31744,8659208,17318416,18859569,32505856]
def z1533 : List Nat := [7,31,31744,8659208,17318416,31488990,32505856]
def z1534 : List Nat := [7,31,31744,8659208,17318896,18400817,32505856]
def z1535 : List Nat := [7,31,31744,8659208,17809936,18400817,32505856]
def z1536 : List Nat := [7,31,31744,8659208,17809936,18859569,32505856]
def z1537 : List Nat := [7,31,31744,8659208,17809936,32472030,32505856]
def z1538 : List Nat := [7,31,31775,1015808,1082401,8659208,33047056]
def z1539 : List Nat := [7,31,31775,1082401,8659208,17809936,32505856]
def z1540 : List Nat := [7,31,31775,2065441,8659208,17318416,32505856]
def z1541 : List Nat := [7,31,32736,1015808,1082401,2164802,4329604,8682760,32505856]
def z1542 : List Nat := [7,31,32736,1016800,1082401,8659208,17318416]
def z1543 : List Nat := [7,31,32736,1047552,1082401,8659208,17318416]
def z1544 : List Nat := [7,31,32736,1082401,8659208,17318416,32506848]
def z1545 : List Nat := [7,31,32736,1082401,8659208,17318416,32537600]
def z1546 : List Nat := [7,31,1015808,1016800,1082401,8659208,33047056]
def z1547 : List Nat := [7,31,1015808,1016800,1113121,8659208,17318416]
def z1548 : List Nat := [7,31,1015808,1047552,1082401,8659208,33047056]
def z1549 : List Nat := [7,31,1015808,1081377,8659208,17318416,32505856]
def z1550 : List Nat := [7,31,1015808,1082401,1083361,2164802,4329604,8682760,32505856]
def z1551 : List Nat := [7,31,1015808,1082401,2164802,4329604,8659944,8682760,32505856]
def z1552 : List Nat := [7,31,1015808,1082401,2164802,4329604,8659944,17333776,32505856]
def z1553 : List Nat := [7,31,1015808,1082401,2164802,4329604,8682760,8683496,32505856]
def z1554 : List Nat := [7,31,1015808,1082401,2164802,4329604,8682760,17318896,32505856]
def z1555 : List Nat := [7,31,1015808,1082401,2165730,8659208,33047056]
def z1556 : List Nat := [7,31,1015808,1082401,2194498,8659208,33047056]
def z1557 : List Nat := [7,31,1015808,1082401,6494406,8659944,32505856]
def z1558 : List Nat := [7,31,1015808,1082401,6494406,8682760,32505856]
def z1559 : List Nat := [7,31,1015808,1082401,6494406,17318896,32505856]
def z1560 : List Nat := [7,31,1015808,1082401,6494406,17333776,32505856]
def z1561 : List Nat := [7,31,1015808,1082401,8659208,8659944,33047056]
def z1562 : List Nat := [7,31,1015808,1082401,8659208,8682760,33047056]
def z1563 : List Nat := [7,31,1015808,1082401,8659208,17318416,32506880]
def z1564 : List Nat := [7,31,1015808,1082401,8659208,17318448,32505856]
def z1565 : List Nat := [7,31,1015808,1082401,8659208,17318896,17333776]
def z1566 : List Nat := [7,31,1015808,1082401,8659208,17318896,33047056]
def z1567 : List Nat := [7,31,1015808,1082401,8659208,17319440,32505856]
def z1568 : List Nat := [7,31,1015808,1082401,8659208,17333776,33047056]
def z1569 : List Nat := [7,31,1015808,1082401,8659208,32506848,33047056]
def z1570 : List Nat := [7,31,1015808,1082401,8659208,32537600,33047056]
def z1571 : List Nat := [7,31,1015808,1082401,8659208,33047056,33047536]
def z1572 : List Nat := [7,31,1015808,1082401,8659208,33047056,33062416]
def z1573 : List Nat := [7,31,1015808,1082401,8659208,33047056,33522687]
def z1574 : List Nat := [7,31,1015808,1082401,8659208,33047056,33553439]
def z1575 : List Nat := [7,31,1015808,1082401,8659240,17318416,32505856]
def z1576 : List Nat := [7,31,1015808,1082401,8659944,25977624,32505856]
def z1577 : List Nat := [7,31,1015808,1082401,8660232,17318416,32505856]
def z1578 : List Nat := [7,31,1015808,1082401,8682760,25977624,32505856]
def z1579 : List Nat := [7,31,1015808,1082401,17318896,25977624,32505856]
def z1580 : List Nat := [7,31,1015808,1082401,17333776,25977624,32505856]
def z1581 : List Nat := [7,31,1015808,1113121,8659208,17318416,17318896]
def z1582 : List Nat := [7,31,1015808,1113121,8659208,17318416,32537600]
def z1583 : List Nat := [7,31,1015808,1113121,8659208,17318416,33553439]
def z1584 : List Nat := [7,31,1015808,2164802,4329604,17318896,32539681]
def z1585 : List Nat := [7,31,1015808,6494406,8659208,17318896,32505856]
def z1586 : List Nat := [7,31,1015808,6494406,8659944,17318416,32505856]
def z1587 : List Nat := [7,31,1015808,6520006,8659208,17318416,32505856]
def z1588 : List Nat := [7,31,1015808,8659208,17318416,32473054,32505856]
def z1589 : List Nat := [7,31,1015808,8659208,17318896,18400817,32505856]
def z1590 : List Nat := [7,31,1015808,8659944,9741609,17318416,32505856]
def z1591 : List Nat := [7,31,1015840,1082401,8659208,17318416,32505856]
def z1592 : List Nat := [7,31,1016800,1047552,1082401,8659208,17318416]
def z1593 : List Nat := [7,31,1016800,1082401,8659208,17318416,32506848]
def z1594 : List Nat := [7,31,1016800,1082401,8659208,17318416,33521664]
def z1595 : List Nat := [7,31,1016800,1082401,8659208,17809936,32505856]
def z1596 : List Nat := [7,31,1016800,2065441,8659208,17318416,32505856]
def z1597 : List Nat := [7,31,1047552,1082401,8659208,17318416,32537600]
def z1598 : List Nat := [7,31,1047552,1082401,8659208,17318416,33521664]
def z1599 : List Nat := [7,31,1047552,1082401,8659208,17809936,32505856]
def z1600 : List Nat := [7,31,1082401,2165730,8659208,17809936,32505856]
def z1601 : List Nat := [7,31,1082401,2194498,8659208,17809936,32505856]
def z1602 : List Nat := [7,31,1082401,8659208,8659944,17809936,32505856]
def z1603 : List Nat := [7,31,1082401,8659208,8682760,17809936,32505856]
def z1604 : List Nat := [7,31,1082401,8659208,17318416,32506848,32537600]
def z1605 : List Nat := [7,31,1082401,8659208,17318416,32506848,33521664]
def z1606 : List Nat := [7,31,1082401,8659208,17318416,32537600,33521664]
def z1607 : List Nat := [7,31,1082401,8659208,17318896,17333776,32505856]
def z1608 : List Nat := [7,31,1082401,8659208,17318896,17809936,32505856]
def z1609 : List Nat := [7,31,1082401,8659208,17333776,17809936,32505856]
def z1610 : List Nat := [7,31,1082401,8659208,17809936,17810416,32505856]
def z1611 : List Nat := [7,31,1082401,8659208,17809936,17825296,32505856]
def z1612 : List Nat := [7,31,1082401,8659208,17809936,32505856,32506848]
def z1613 : List Nat := [7,31,1082401,8659208,17809936,32505856,32537600]
def z1614 : List Nat := [7,31,1082401,8659208,17809936,32505856,33522687]
def z1615 : List Nat := [7,31,1082401,8659208,17809936,32505856,33553439]
def z1616 : List Nat := [7,31,2065441,2164802,4329604,8682760,32505856]
def z1617 : List Nat := [7,31,2065441,8659208,8682760,17318416,32505856]
def z1618 : List Nat := [7,31,2065441,8659208,17318416,17333776,32505856]
def z1619 : List Nat := [7,31,2065441,8659208,17318416,32505856,32537600]
def z1620 : List Nat := [7,31,2065441,8659208,17318416,32505856,33522687]
def z1621 : List Nat := [7,31,2164802,4357252,8659208,17809936,32505856]
def z1622 : List Nat := [7,32,1015808,1082401,8659208,17318431,32505856]
def z1623 : List Nat := [7,32,1015808,1082401,8659231,17318416,32505856]
def z1624 : List Nat := [7,992,1023,31744,1082401,8659208,17809936]
def z1625 : List Nat := [7,992,1023,31744,1082401,8659208,33047056]
def z1626 : List Nat := [7,992,1023,1015808,1082401,8659208,33047056]
def z1627 : List Nat := [7,992,1023,1015808,1113121,8659208,17318416]
def z1628 : List Nat := [7,992,1023,1082401,8659208,17809936,32505856]
def z1629 : List Nat := [7,992,31744,31775,1015808,1082401,2164802,8659208,32641156]
def z1630 : List Nat := [7,992,31744,31775,1015808,1082401,6494406,8659208,32505856]
def z1631 : List Nat := [7,992,31744,31775,1082401,2164802,5214340,8659208,32505856]
def z1632 : List Nat := [7,992,31744,31775,1082401,8659208,17809936]
def z1633 : List Nat := [7,992,31744,31775,1082401,8659208,33047056]
def z1634 : List Nat := [7,992,31744,31775,2065441,2164802,4329604,8659208,32505856]
def z1635 : List Nat := [7,992,31744,32768,1082401,8659208,17318431]
def z1636 : List Nat := [7,992,31744,262144,1082401,2164802,4329604,8659231,32505856]
def z1637 : List Nat := [7,992,31744,262144,1082401,2164802,4329631,8659208,32505856]
def z1638 : List Nat := [7,992,31744,507375,1015808,1082401,8659208]
def z1639 : List Nat := [7,992,31744,1015808,1082401,2164802,2164831,8659208,32641156]
def z1640 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659208,32505857]
def z1641 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659209,32505856]
def z1642 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z1643 : List Nat := [7,992,31744,1015808,1082401,2164802,4329604,8682783,32505856]
def z1644 : List Nat := [7,992,31744,1015808,1082401,2164802,4329605,8659208,32505856]
def z1645 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z1646 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659208,32573506]
def z1647 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659208,32641156]
def z1648 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659208,33047056]
def z1649 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659231,32505856]
def z1650 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8659944,32505856]
def z1651 : List Nat := [7,992,31744,1015808,1082401,2164802,4329631,8682760,32505856]
def z1652 : List Nat := [7,992,31744,1015808,1082401,2164802,5214340,8659231,32505856]
def z1653 : List Nat := [7,992,31744,1015808,1082401,2164802,6494406,8659231,32505856]
def z1654 : List Nat := [7,992,31744,1015808,1082401,2164802,6494431,8659208,32505856]
def z1655 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,8659231,32641156]
def z1656 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,17318431,32641156]
def z1657 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,32505856,32641183]
def z1658 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,32505887,32641156]
def z1659 : List Nat := [7,992,31744,1015808,1082401,2164802,8659208,32641156,32641183]
def z1660 : List Nat := [7,992,31744,1015808,1082401,2164802,8659231,32505856,32641156]
def z1661 : List Nat := [7,992,31744,1015808,1082401,2164831,4329631,8659208,32505856]
def z1662 : List Nat := [7,992,31744,1015808,1082401,2164831,5214340,8659208,32505856]
def z1663 : List Nat := [7,992,31744,1015808,1082401,2164831,6494406,8659208,32505856]
def z1664 : List Nat := [7,992,31744,1015808,1082401,2164831,6494431,8659208,32505856]
def z1665 : List Nat := [7,992,31744,1015808,1082401,2164831,8659208,17318416,32641156]
def z1666 : List Nat := [7,992,31744,1015808,1082401,2164831,8659208,32505856,32641156]
def z1667 : List Nat := [7,992,31744,1015808,1082401,2164831,8659208,32641156]
def z1668 : List Nat := [7,992,31744,1015808,1082401,6494406,6494431,8659208,32505856]
def z1669 : List Nat := [7,992,31744,1015808,1082401,6494406,8659208,8659231,32505856]
def z1670 : List Nat := [7,992,31744,1015808,1082401,6494406,8659208,17318431,32505856]
def z1671 : List Nat := [7,992,31744,1015808,1082401,6494406,8659208,32505856,32505887]
def z1672 : List Nat := [7,992,31744,1015808,1082401,6494406,8659231,17318416,32505856]
def z1673 : List Nat := [7,992,31744,1015808,1082401,6494406,8659231,32505856]
def z1674 : List Nat := [7,992,31744,1015808,1082401,6494406,17318431]
def z1675 : List Nat := [7,992,31744,1015808,1082401,6494431,8659208]
def z1676 : List Nat := [7,992,31744,1015808,1082401,6494431,8659208,17318416,32505856]
def z1677 : List Nat := [7,992,31744,1015808,1082401,6494431,8659208,32505856]
def z1678 : List Nat := [7,992,31744,1015808,1082401,6494431,17318416]
def z1679 : List Nat := [7,992,31744,1015808,1082401,8659200,17318416]
def z1680 : List Nat := [7,992,31744,1015808,1082401,8659208,16236000]
def z1681 : List Nat := [7,992,31744,1015808,1082401,8659208,17318424]
def z1682 : List Nat := [7,992,31744,1015808,1082401,8659208,17318431]
def z1683 : List Nat := [7,992,31744,1015808,1082401,8659208,17809951]
def z1684 : List Nat := [7,992,31744,1015808,1082401,8659208,18400831]
def z1685 : List Nat := [7,992,31744,1015808,1082401,8659208,25707024]
def z1686 : List Nat := [7,992,31744,1015808,1082401,8659208,32708806]
def z1687 : List Nat := [7,992,31744,1015808,1082401,8659208,33047056]
def z1688 : List Nat := [7,992,31744,1015808,1082401,8659208,33080881]
def z1689 : List Nat := [7,992,31744,1015808,1082401,8659208,33538576]
def z1690 : List Nat := [7,992,31744,1015808,1082401,8659231,17318431]
def z1691 : List Nat := [7,992,31744,1015808,1082401,9741609,17318431]
def z1692 : List Nat := [7,992,31744,1015808,1082401,9741609,33047056]
def z1693 : List Nat := [7,992,31744,1015808,1082401,17318416,24895231]
def z1694 : List Nat := [7,992,31744,1015808,1082401,17318431,24895223]
def z1695 : List Nat := [7,992,31744,1015808,1082401,17318431,25977624]
def z1696 : List Nat := [7,992,31744,1015808,1082401,17318431,25977631]
def z1697 : List Nat := [7,992,31744,1015808,1082401,24895223,33047056]
def z1698 : List Nat := [7,992,31744,1015808,1082409,8659208,17318416]
def z1699 : List Nat := [7,992,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z1700 : List Nat := [7,992,31744,1015808,1113121,8659208,17318431]
def z1701 : List Nat := [7,992,31744,1015808,1113121,8659208,33047056]
def z1702 : List Nat := [7,992,31744,1015808,2065441,2164802,4329604,8659231,32505856]
def z1703 : List Nat := [7,992,31744,1015808,2065441,8659208,17318431]
def z1704 : List Nat := [7,992,31744,1015808,2065441,8659208,33047056]
def z1705 : List Nat := [7,992,31744,1015808,6494406,17318416,32539681]
def z1706 : List Nat := [7,992,31744,1015808,8659208,9471009,17318416]
def z1707 : List Nat := [7,992,31744,1015808,8659208,9741609,17318431]
def z1708 : List Nat := [7,992,31744,1015808,8659208,9741609,33047056]
def z1709 : List Nat := [7,992,31744,1015808,8659208,17318431,32472030]
def z1710 : List Nat := [7,992,31744,1015808,8659208,32472030,33047056]
def z1711 : List Nat := [7,992,31744,1015808,9741609,17318416,32539681]
def z1712 : List Nat := [7,992,31744,1015808,9741609,18400817,32505856]
def z1713 : List Nat := [7,992,31744,1015808,9741609,25977624,32505856]
def z1714 : List Nat := [7,992,31744,1015808,18400817,25977624,32505856]
def z1715 : List Nat := [7,992,31744,1015839,1082401,8659208,17318431]
def z1716 : List Nat := [7,992,31744,1015839,1082401,8659208,17809936]
def z1717 : List Nat := [7,992,31744,1016800,1082401,8659208,17318431]
def z1718 : List Nat := [7,992,31744,1016800,1082401,8659208,33047056]
def z1719 : List Nat := [7,992,31744,1047552,1082401,8659208,17318431]
def z1720 : List Nat := [7,992,31744,1047552,1082401,8659208,33047056]
def z1721 : List Nat := [7,992,31744,1048575,1082401,8659208,17318431]
def z1722 : List Nat := [7,992,31744,1048575,1082401,8659208,17809936]
def z1723 : List Nat := [7,992,31744,1048576,1082401,8659208,17318431]
def z1724 : List Nat := [7,992,31744,1048607,1082401,8659208,17318416]
def z1725 : List Nat := [7,992,31744,1082401,1082431,8659208,17809936]
def z1726 : List Nat := [7,992,31744,1082401,2065441,2164802,4329604,8659231,32505856]
def z1727 : List Nat := [7,992,31744,1082401,2065441,2164802,4329631,8659208,32505856]
def z1728 : List Nat := [7,992,31744,1082401,2164802,2164831,5214340,8659208,32505856]
def z1729 : List Nat := [7,992,31744,1082401,2164802,3115074,4329631,8659208,32505856]
def z1730 : List Nat := [7,992,31744,1082401,2164802,4329604,8659208,32505887,33521664]
def z1731 : List Nat := [7,992,31744,1082401,2164802,4329604,8659231,32505856,33521664]
def z1732 : List Nat := [7,992,31744,1082401,2164802,4329631,5214340,8659208,32505856]
def z1733 : List Nat := [7,992,31744,1082401,2164802,4329631,8659208,17809936,32505856]
def z1734 : List Nat := [7,992,31744,1082401,2164802,4329631,8659208,32505856,33521664]
def z1735 : List Nat := [7,992,31744,1082401,2164802,5214340,8659208,8659231,32505856]
def z1736 : List Nat := [7,992,31744,1082401,2164802,5214340,8659208,17318431,32505856]
def z1737 : List Nat := [7,992,31744,1082401,2164802,5214340,8659208,32505856,32505887]
def z1738 : List Nat := [7,992,31744,1082401,2164831,5214340,8659208]
def z1739 : List Nat := [7,992,31744,1082401,2164831,5214340,8659208,17318416,32505856]
def z1740 : List Nat := [7,992,31744,1082401,2164831,5214340,8659208,32505856]
def z1741 : List Nat := [7,992,31744,1082401,2164831,8659208,17809936]
def z1742 : List Nat := [7,992,31744,1082401,2164831,8659208,32641156]
def z1743 : List Nat := [7,992,31744,1082401,2164831,8659208,33047056]
def z1744 : List Nat := [7,992,31744,1082401,3115074,8659208,17318431]
def z1745 : List Nat := [7,992,31744,1082401,3115074,8659208,32641156]
def z1746 : List Nat := [7,992,31744,1082401,3115074,8659208,33047056]
def z1747 : List Nat := [7,992,31744,1082401,6494406,17318431,32505856]
def z1748 : List Nat := [7,992,31744,1082401,6494431,8659208,32505856]
def z1749 : List Nat := [7,992,31744,1082401,6494431,17318416,32505856]
def z1750 : List Nat := [7,992,31744,1082401,7313606,8659208,32505856]
def z1751 : List Nat := [7,992,31744,1082401,8388608,8659208,17809936]
def z1752 : List Nat := [7,992,31744,1082401,8659208,9404416,17318416]
def z1753 : List Nat := [7,992,31744,1082401,8659208,9412872,17318431]
def z1754 : List Nat := [7,992,31744,1082401,8659208,15744495,32505856]
def z1755 : List Nat := [7,992,31744,1082401,8659208,16236000,32505856]
def z1756 : List Nat := [7,992,31744,1082401,8659208,17318431,17809936]
def z1757 : List Nat := [7,992,31744,1082401,8659208,17318431,17809951]
def z1758 : List Nat := [7,992,31744,1082401,8659208,17318431,32505856]
def z1759 : List Nat := [7,992,31744,1082401,8659208,17318431,32505887]
def z1760 : List Nat := [7,992,31744,1082401,8659208,17318431,32506848]
def z1761 : List Nat := [7,992,31744,1082401,8659208,17318431,32537600]
def z1762 : List Nat := [7,992,31744,1082401,8659208,17318431,32538623]
def z1763 : List Nat := [7,992,31744,1082401,8659208,17318431,32573506]
def z1764 : List Nat := [7,992,31744,1082401,8659208,17318431,32776456]
def z1765 : List Nat := [7,992,31744,1082401,8659208,17318431,33047056]
def z1766 : List Nat := [7,992,31744,1082401,8659208,17318431,33047071]
def z1767 : List Nat := [7,992,31744,1082401,8659208,17809936,17809951]
def z1768 : List Nat := [7,992,31744,1082401,8659208,17809936,32505856]
def z1769 : List Nat := [7,992,31744,1082401,8659208,17809936,32506848]
def z1770 : List Nat := [7,992,31744,1082401,8659208,17809936,32537600]
def z1771 : List Nat := [7,992,31744,1082401,8659208,17809936,32539681]
def z1772 : List Nat := [7,992,31744,1082401,8659208,17809936,32573506]
def z1773 : List Nat := [7,992,31744,1082401,8659208,17809936,33047056]
def z1774 : List Nat := [7,992,31744,1082401,8659208,17809936,33521664]
def z1775 : List Nat := [7,992,31744,1082401,8659208,17809936,33538576]
def z1776 : List Nat := [7,992,31744,1082401,8659208,17809936,33554400]
def z1777 : List Nat := [7,992,31744,1082401,8659208,32505856,33047071]
def z1778 : List Nat := [7,992,31744,1082401,8659208,32505856,33538576]
def z1779 : List Nat := [7,992,31744,1082401,8659208,32505887,33047056]
def z1780 : List Nat := [7,992,31744,1082401,8659208,32538623,33047056]
def z1781 : List Nat := [7,992,31744,1082401,8659208,33047056,33047071]
def z1782 : List Nat := [7,992,31744,1082401,8659208,33047056,33521664]
def z1783 : List Nat := [7,992,31744,1082401,8659208,33047056,33538576]
def z1784 : List Nat := [7,992,31744,1082401,8659208,33047056,33554400]
def z1785 : List Nat := [7,992,31744,1082401,8659231,17318431,32505856]
def z1786 : List Nat := [7,992,31744,1082401,9741609,17318431,32505856]
def z1787 : List Nat := [7,992,31744,1082401,9741609,17809936,32505856]
def z1788 : List Nat := [7,992,31744,1082401,17318431,24895223,32505856]
def z1789 : List Nat := [7,992,31744,1082401,17318431,25977624,32505856]
def z1790 : List Nat := [7,992,31744,1082401,17318431,25977631,32505856]
def z1791 : List Nat := [7,992,31744,1082401,17809936,24895223,32505856]
def z1792 : List Nat := [7,992,31744,1113121,8659208,17318431,32505856]
def z1793 : List Nat := [7,992,31744,1113121,8659208,17809936,32505856]
def z1794 : List Nat := [7,992,31744,2065441,2164802,4329604,8659208,8659231,32505856]
def z1795 : List Nat := [7,992,31744,2065441,2164802,4329604,8659208,32505856,32505887]
def z1796 : List Nat := [7,992,31744,2065441,2164802,4329604,8659231,17318416,32505856]
def z1797 : List Nat := [7,992,31744,2065441,2164802,4329604,8659231,32505856]
def z1798 : List Nat := [7,992,31744,2065441,8659208,17809936,32505856]
def z1799 : List Nat := [7,992,31744,2065441,8659231,17318416,32505856]
def z1800 : List Nat := [7,992,31744,6494406,8659208,17809936,32505856]
def z1801 : List Nat := [7,992,31744,7313606,8659208,17318416,32505856]
def z1802 : List Nat := [7,992,31744,8659208,9741609,17318431,32505856]
def z1803 : List Nat := [7,992,31744,8659208,9741609,17809936,32505856]
def z1804 : List Nat := [7,992,31744,8659208,17318431,32472030,32505856]
def z1805 : List Nat := [7,992,31744,8659208,17809936,18400817,32505856]
def z1806 : List Nat := [7,992,31744,8659208,17809936,18859569,32505856]
def z1807 : List Nat := [7,992,31744,8659208,17809936,32472030,32505856]
def z1808 : List Nat := [7,992,31745,1015808,1082401,2164802,4329604,8659208,32505856]
def z1809 : List Nat := [7,992,31752,1015808,1082401,8659208,17318416]
def z1810 : List Nat := [7,992,31775,1015808,1082401,2164802,4329604,8682760,32505856]
def z1811 : List Nat := [7,992,31775,1015808,1082401,8659208,17318431]
def z1812 : List Nat := [7,992,31775,1015808,1082401,8659231,17318416]
def z1813 : List Nat := [7,992,31775,1015808,1113121,8659208,17318416]
def z1814 : List Nat := [7,992,31775,1015839,1082401,8659208,17318416]
def z1815 : List Nat := [7,992,31775,1047552,1082401,8659208,17318416]
def z1816 : List Nat := [7,992,31775,1082401,8659208,17318416,32505887]
def z1817 : List Nat := [7,992,31775,1082401,8659208,17318416,32537600]
def z1818 : List Nat := [7,992,31775,1082401,8659208,17318431,32505856]
def z1819 : List Nat := [7,992,31775,1082401,8659231,17318416,32505856]
def z1820 : List Nat := [7,992,31775,1113121,8659208,17318416,32505856]
def z1821 : List Nat := [7,992,32736,1015808,1082401,8659208,17318431]
def z1822 : List Nat := [7,992,32736,1015808,1082401,8659208,33047056]
def z1823 : List Nat := [7,992,32736,1082401,8659208,17318431,32505856]
def z1824 : List Nat := [7,992,32736,1082401,8659208,17809936,32505856]
def z1825 : List Nat := [7,992,1015808,1015839,1082401,8659208,33047056]
def z1826 : List Nat := [7,992,1015808,1015839,1113121,8659208,17318416]
def z1827 : List Nat := [7,992,1015808,1047552,1082401,8659208,17318431]
def z1828 : List Nat := [7,992,1015808,1047552,1082401,8659208,33047056]
def z1829 : List Nat := [7,992,1015808,1048575,1082401,8659208,17318431]
def z1830 : List Nat := [7,992,1015808,1048575,1082401,8659231,17318416]
def z1831 : List Nat := [7,992,1015808,1048575,1113121,8659208,17318416]
def z1832 : List Nat := [7,992,1015808,1082401,1082431,8659208,33047056]
def z1833 : List Nat := [7,992,1015808,1082401,1113121,8659208,17318431]
def z1834 : List Nat := [7,992,1015808,1082401,1113121,8659208,33047056]
def z1835 : List Nat := [7,992,1015808,1082401,2164802,2164831,4329604,8682760,32505856]
def z1836 : List Nat := [7,992,1015808,1082401,2164802,4329604,8659231,8682760,32505856]
def z1837 : List Nat := [7,992,1015808,1082401,2164802,4329604,8659231,17333776,32505856]
def z1838 : List Nat := [7,992,1015808,1082401,2164802,4329604,8682760,8682783,32505856]
def z1839 : List Nat := [7,992,1015808,1082401,2164802,4329604,8682760,17318431,32505856]
def z1840 : List Nat := [7,992,1015808,1082401,2164802,4329604,8682760,32505856,32505887]
def z1841 : List Nat := [7,992,1015808,1082401,2164802,8682760,32641156]
def z1842 : List Nat := [7,992,1015808,1082401,6494406,8659231,32505856]
def z1843 : List Nat := [7,992,1015808,1082401,6494406,8682760,32505856]
def z1844 : List Nat := [7,992,1015808,1082401,6494406,17318431,32505856]
def z1845 : List Nat := [7,992,1015808,1082401,6494406,17333776,32505856]
def z1846 : List Nat := [7,992,1015808,1082401,8659208,8659231,33047056]
def z1847 : List Nat := [7,992,1015808,1082401,8659208,8682760,33047056]
def z1848 : List Nat := [7,992,1015808,1082401,8659208,16236000,32505856]
def z1849 : List Nat := [7,992,1015808,1082401,8659208,17318431,17333776]
def z1850 : List Nat := [7,992,1015808,1082401,8659208,17318431,17333791]
def z1851 : List Nat := [7,992,1015808,1082401,8659208,17318431,32505856]
def z1852 : List Nat := [7,992,1015808,1082401,8659208,17318431,32505887]
def z1853 : List Nat := [7,992,1015808,1082401,8659208,17318431,32506848]
def z1854 : List Nat := [7,992,1015808,1082401,8659208,17318431,32539681]
def z1855 : List Nat := [7,992,1015808,1082401,8659208,17318431,33047056]
def z1856 : List Nat := [7,992,1015808,1082401,8659208,17318431,33047071]
def z1857 : List Nat := [7,992,1015808,1082401,8659208,17318431,33521664]
def z1858 : List Nat := [7,992,1015808,1082401,8659208,17318431,33522687]
def z1859 : List Nat := [7,992,1015808,1082401,8659208,17333776,33047056]
def z1860 : List Nat := [7,992,1015808,1082401,8659208,17809951,32505856]
def z1861 : List Nat := [7,992,1015808,1082401,8659208,18400831,32505856]
def z1862 : List Nat := [7,992,1015808,1082401,8659208,25977631,32505856]
def z1863 : List Nat := [7,992,1015808,1082401,8659208,32505856,33047071]
def z1864 : List Nat := [7,992,1015808,1082401,8659208,32505887,33047056]
def z1865 : List Nat := [7,992,1015808,1082401,8659208,32537600,33047056]
def z1866 : List Nat := [7,992,1015808,1082401,8659208,33047056,33047071]
def z1867 : List Nat := [7,992,1015808,1082401,8659208,33047056,33062416]
def z1868 : List Nat := [7,992,1015808,1082401,8659208,33047056,33522687]
def z1869 : List Nat := [7,992,1015808,1082401,8659208,33047056,33554400]
def z1870 : List Nat := [7,992,1015808,1082401,8659231,16236015,32505856]
def z1871 : List Nat := [7,992,1015808,1082401,8659231,17318416,32505856]
def z1872 : List Nat := [7,992,1015808,1082401,8659231,17318416,32506848]
def z1873 : List Nat := [7,992,1015808,1082401,8659231,17318416,32539681]
def z1874 : List Nat := [7,992,1015808,1082401,8659231,17318416,33047056]
def z1875 : List Nat := [7,992,1015808,1082401,8659231,17318416,33521664]
def z1876 : List Nat := [7,992,1015808,1082401,8659231,17318431,32505856]
def z1877 : List Nat := [7,992,1015808,1082401,8659231,17809936,32505856]
def z1878 : List Nat := [7,992,1015808,1082401,8659231,18400817,32505856]
def z1879 : List Nat := [7,992,1015808,1082401,8659231,25977624,32505856]
def z1880 : List Nat := [7,992,1015808,1082401,8659231,25977631,32505856]
def z1881 : List Nat := [7,992,1015808,1082401,8659231,32505856,33047056]
def z1882 : List Nat := [7,992,1015808,1082401,8682760,25977624,32505856]
def z1883 : List Nat := [7,992,1015808,1082401,9741609,17318431,32505856]
def z1884 : List Nat := [7,992,1015808,1082401,9741631,17318416,32505856]
def z1885 : List Nat := [7,992,1015808,1082401,17318416,24895200,32505856]
def z1886 : List Nat := [7,992,1015808,1082401,17318416,25977631,32505856]
def z1887 : List Nat := [7,992,1015808,1082401,17318431,24895223,32505856]
def z1888 : List Nat := [7,992,1015808,1082401,17318431,25977624,32505856]
def z1889 : List Nat := [7,992,1015808,1082401,17318431,25977631,32505856]
def z1890 : List Nat := [7,992,1015808,1082401,17333776,25977624,32505856]
def z1891 : List Nat := [7,992,1015808,1082431,1113121,8659208,17318416]
def z1892 : List Nat := [7,992,1015808,1082431,8659208,17318416,32539681]
def z1893 : List Nat := [7,992,1015808,1113121,1113151,8659208,17318416]
def z1894 : List Nat := [7,992,1015808,1113121,2164831,8659208,17318416]
def z1895 : List Nat := [7,992,1015808,1113121,8388608,8659208,17318416]
def z1896 : List Nat := [7,992,1015808,1113121,8659208,16236015,32505856]
def z1897 : List Nat := [7,992,1015808,1113121,8659208,17318416,17318431]
def z1898 : List Nat := [7,992,1015808,1113121,8659208,17318416,32505856]
def z1899 : List Nat := [7,992,1015808,1113121,8659208,17318416,32506848]
def z1900 : List Nat := [7,992,1015808,1113121,8659208,17318416,32537600]
def z1901 : List Nat := [7,992,1015808,1113121,8659208,17318416,32539681]
def z1902 : List Nat := [7,992,1015808,1113121,8659208,17318416,32570401]
def z1903 : List Nat := [7,992,1015808,1113121,8659208,17318416,32573506]
def z1904 : List Nat := [7,992,1015808,1113121,8659208,17318416,33047056]
def z1905 : List Nat := [7,992,1015808,1113121,8659208,17318416,33521664]
def z1906 : List Nat := [7,992,1015808,1113121,8659208,17318416,33554400]
def z1907 : List Nat := [7,992,1015808,1113121,8659208,17809936,32505856]
def z1908 : List Nat := [7,992,1015808,1113121,8659208,25977624,32505856]
def z1909 : List Nat := [7,992,1015808,1113121,8659208,32505856,33047056]
def z1910 : List Nat := [7,992,1015808,1113121,17318416,24895223,32505856]
def z1911 : List Nat := [7,992,1015808,1113121,17318416,25977624,32505856]
def z1912 : List Nat := [7,992,1015808,2065441,8659208,17318431,32505856]
def z1913 : List Nat := [7,992,1015808,2065441,8659231,17318416,32505856]
def z1914 : List Nat := [7,992,1015808,2096161,8659208,17318416,32505856]
def z1915 : List Nat := [7,992,1015808,8659208,9741609,17318431,32505856]
def z1916 : List Nat := [7,992,1015808,8659208,9764137,17318416,32505856]
def z1917 : List Nat := [7,992,1015808,8659208,17318416,18415153,32505856]
def z1918 : List Nat := [7,992,1015808,8659208,17318416,32441310,32505856]
def z1919 : List Nat := [7,992,1015808,8659208,17318431,32472030,32505856]
def z1920 : List Nat := [7,992,1015808,8659231,17318416,18400817,32505856]
def z1921 : List Nat := [7,992,1015808,8659231,17318416,32472030,32505856]
def z1922 : List Nat := [7,992,1015839,1047552,1082401,8659208,17318416]
def z1923 : List Nat := [7,992,1015839,1082401,8659208,17318416,32505887]
def z1924 : List Nat := [7,992,1015839,1082401,8659208,17318416,33521664]
def z1925 : List Nat := [7,992,1015839,1082401,8659208,17318431,32505856]
def z1926 : List Nat := [7,992,1015839,1082401,8659208,17809936,32505856]
def z1927 : List Nat := [7,992,1016800,1082401,8659208,17318431,32505856]
def z1928 : List Nat := [7,992,1016800,1082401,8659231,17318416,32505856]
def z1929 : List Nat := [7,992,1016800,1113121,8659208,17318416,32505856]
def z1930 : List Nat := [7,992,1047552,1082401,8659208,17318416,32537600]
def z1931 : List Nat := [7,992,1047552,1082401,8659208,17318416,33521664]
def z1932 : List Nat := [7,992,1047552,1082401,8659208,17809936,32505856]
def z1933 : List Nat := [7,992,1082401,1082431,8659208,17809936,32505856]
def z1934 : List Nat := [7,992,1082401,1113121,8659208,17809936,32505856]
def z1935 : List Nat := [7,992,1082401,2164802,5214340,8682760,32505856]
def z1936 : List Nat := [7,992,1082401,8659208,8659231,17809936,32505856]
def z1937 : List Nat := [7,992,1082401,8659208,8682760,17809936,32505856]
def z1938 : List Nat := [7,992,1082401,8659208,17318416,32505887,32537600]
def z1939 : List Nat := [7,992,1082401,8659208,17318416,32505887,33521664]
def z1940 : List Nat := [7,992,1082401,8659208,17318416,32537600,33521664]
def z1941 : List Nat := [7,992,1082401,8659208,17318431,17333776,32505856]
def z1942 : List Nat := [7,992,1082401,8659208,17318431,17333791,32505856]
def z1943 : List Nat := [7,992,1082401,8659208,17318431,17809936,32505856]
def z1944 : List Nat := [7,992,1082401,8659208,17318431,17809951,32505856]
def z1945 : List Nat := [7,992,1082401,8659208,17318431,32505856,32537600]
def z1946 : List Nat := [7,992,1082401,8659208,17318431,32505856,32538623]
def z1947 : List Nat := [7,992,1082401,8659208,17318431,32505856,33521664]
def z1948 : List Nat := [7,992,1082401,8659208,17318431,32505856,33522687]
def z1949 : List Nat := [7,992,1082401,8659208,17333776,17809936,32505856]
def z1950 : List Nat := [7,992,1082401,8659208,17809936,17809951,32505856]
def z1951 : List Nat := [7,992,1082401,8659208,17809936,17825296,32505856]
def z1952 : List Nat := [7,992,1082401,8659208,17809936,32505856,32505887]
def z1953 : List Nat := [7,992,1082401,8659208,17809936,32505856,32537600]
def z1954 : List Nat := [7,992,1082401,8659208,17809936,32505856,33522687]
def z1955 : List Nat := [7,992,1082401,8659208,17809936,32505856,33554400]
def z1956 : List Nat := [7,992,1082401,8659231,17318416,17809936,32505856]
def z1957 : List Nat := [7,992,1082401,8659231,17318416,32505856,32538623]
def z1958 : List Nat := [7,992,1082401,8659231,17318416,32505856,33521664]
def z1959 : List Nat := [7,992,1113121,2164802,8659208,17809936,32505856]
def z1960 : List Nat := [7,992,1113121,8659208,17318416,17809936,32505856]
def z1961 : List Nat := [7,992,1113121,8659208,17318416,32505856,32538623]
def z1962 : List Nat := [7,992,1113121,8659208,17318416,32505856,33521664]
def z1963 : List Nat := [7,992,1113121,8659208,17809936,32505856]
def z1964 : List Nat := [7,1000,31744,1015808,1082401,8659208,17318416]
def z1965 : List Nat := [7,1023,31744,1015808,1082401,8659208,17318431]
def z1966 : List Nat := [7,1023,31744,1015808,1082401,8659231,17318416]
def z1967 : List Nat := [7,1023,31744,1015839,1082401,8659208,17318416]
def z1968 : List Nat := [7,1023,31744,1016800,1082401,8659208,17318416]
def z1969 : List Nat := [7,1023,31744,1082401,8659208,17318416,32505887]
def z1970 : List Nat := [7,1023,31744,1082401,8659208,17318416,32506848]
def z1971 : List Nat := [7,1023,31744,1082401,8659208,17318431,32505856]
def z1972 : List Nat := [7,1023,31744,1082401,8659231,17318416,32505856]
def z1973 : List Nat := [7,1023,31775,1015808,1082401,8659208,17318416]
def z1974 : List Nat := [7,1023,31775,1082401,8659208,17318416,32505856]
def z1975 : List Nat := [7,1023,32736,1015808,1082401,8659208,17318416]
def z1976 : List Nat := [7,1023,32736,1082401,8659208,17318416,32505856]
def z1977 : List Nat := [7,1023,1015808,1082401,8659208,17318416,32505887]
def z1978 : List Nat := [7,1023,1015808,1082401,8659208,17318416,32506848]
def z1979 : List Nat := [7,1023,1015808,1082401,8659208,17318431,32505856]
def z1980 : List Nat := [7,1023,1015808,1082401,8659231,17318416,32505856]
def z1981 : List Nat := [7,1023,1015839,1082401,8659208,17318416,32505856]
def z1982 : List Nat := [7,1023,1016800,1082401,8659208,17318416,32505856]
def z1983 : List Nat := [7,1024,1015808,1082401,8659208,17318431,32505856]
def z1984 : List Nat := [7,1024,1015808,1082401,8659231,17318416,32505856]
def z1985 : List Nat := [7,1055,1015808,1082401,8659208,17318416,32505856]
def z1986 : List Nat := [7,31744,31775,1015808,1082401,2164802,4329604,8659944,32505856]
def z1987 : List Nat := [7,31744,31775,1015808,1082401,8659208,33047056]
def z1988 : List Nat := [7,31744,31775,1015808,1083361,2164802,4329604,8659208,32505856]
def z1989 : List Nat := [7,31744,31775,1082401,8659208,17809936,32505856]
def z1990 : List Nat := [7,31744,31775,2065441,8659208,17318416,32505856]
def z1991 : List Nat := [7,31744,32736,1015808,1082401,2164802,4329604,8659231,32505856]
def z1992 : List Nat := [7,31744,32736,1015808,1082401,2164802,4329631,8659208,32505856]
def z1993 : List Nat := [7,31744,32736,1015808,1082401,8659208,17318431]
def z1994 : List Nat := [7,31744,32736,1015808,1082401,8659208,33047056]
def z1995 : List Nat := [7,31744,32736,1082401,8659208,17318431,32505856]
def z1996 : List Nat := [7,31744,32736,1082401,8659208,17809936,32505856]
def z1997 : List Nat := [7,31744,1015808,1015839,1082401,8659208,33047056]
def z1998 : List Nat := [7,31744,1015808,1016800,1082401,8659208,17318431]
def z1999 : List Nat := [7,31744,1015808,1016800,1082401,8659208,33047056]
def z2000 : List Nat := [7,31744,1015808,1048575,1082401,8659208,17318431]
def z2001 : List Nat := [7,31744,1015808,1048575,1082401,8659231,17318416]
def z2002 : List Nat := [7,31744,1015808,1082401,1083361,2164802,4329604,8659231,32505856]
def z2003 : List Nat := [7,31744,1015808,1082401,1083361,2164802,4329631,8659208,32505856]
def z2004 : List Nat := [7,31744,1015808,1082401,2164802,2164831,4329604,8659944,32505856]
def z2005 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659231,8659944,32505856]
def z2006 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659231,17318896,32505856]
def z2007 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659944,17318431,32505856]
def z2008 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659944,32505856,32505887]
def z2009 : List Nat := [7,31744,1015808,1082401,2164802,8659944,32641156]
def z2010 : List Nat := [7,31744,1015808,1082401,6494406,8659231,32505856]
def z2011 : List Nat := [7,31744,1015808,1082401,6494406,8659944,32505856]
def z2012 : List Nat := [7,31744,1015808,1082401,6494406,17318431,32505856]
def z2013 : List Nat := [7,31744,1015808,1082401,6494406,17318896,32505856]
def z2014 : List Nat := [7,31744,1015808,1082401,8659208,8659231,33047056]
def z2015 : List Nat := [7,31744,1015808,1082401,8659208,8659944,33047056]
def z2016 : List Nat := [7,31744,1015808,1082401,8659208,16236000,32505856]
def z2017 : List Nat := [7,31744,1015808,1082401,8659208,17318431,17318896]
def z2018 : List Nat := [7,31744,1015808,1082401,8659208,17318431,17318911]
def z2019 : List Nat := [7,31744,1015808,1082401,8659208,17318431,32505856]
def z2020 : List Nat := [7,31744,1015808,1082401,8659208,17318431,32505887]
def z2021 : List Nat := [7,31744,1015808,1082401,8659208,17318431,32537600]
def z2022 : List Nat := [7,31744,1015808,1082401,8659208,17318431,33047056]
def z2023 : List Nat := [7,31744,1015808,1082401,8659208,17318431,33047071]
def z2024 : List Nat := [7,31744,1015808,1082401,8659208,17318431,33521664]
def z2025 : List Nat := [7,31744,1015808,1082401,8659208,17318431,33553439]
def z2026 : List Nat := [7,31744,1015808,1082401,8659208,17318896,33047056]
def z2027 : List Nat := [7,31744,1015808,1082401,8659208,17809951,32505856]
def z2028 : List Nat := [7,31744,1015808,1082401,8659208,25977631,32505856]
def z2029 : List Nat := [7,31744,1015808,1082401,8659208,32505856,33047071]
def z2030 : List Nat := [7,31744,1015808,1082401,8659208,32505887,33047056]
def z2031 : List Nat := [7,31744,1015808,1082401,8659208,32506848,33047056]
def z2032 : List Nat := [7,31744,1015808,1082401,8659208,33047056,33047071]
def z2033 : List Nat := [7,31744,1015808,1082401,8659208,33047056,33047536]
def z2034 : List Nat := [7,31744,1015808,1082401,8659208,33047056,33553439]
def z2035 : List Nat := [7,31744,1015808,1082401,8659208,33047056,33554400]
def z2036 : List Nat := [7,31744,1015808,1082401,8659231,16236015,32505856]
def z2037 : List Nat := [7,31744,1015808,1082401,8659231,17318416,32505856]
def z2038 : List Nat := [7,31744,1015808,1082401,8659231,17318416,32537600]
def z2039 : List Nat := [7,31744,1015808,1082401,8659231,17318416,33047056]
def z2040 : List Nat := [7,31744,1015808,1082401,8659231,17318416,33521664]
def z2041 : List Nat := [7,31744,1015808,1082401,8659231,17318431,32505856]
def z2042 : List Nat := [7,31744,1015808,1082401,8659231,17809936,32505856]
def z2043 : List Nat := [7,31744,1015808,1082401,8659231,18400817,32505856]
def z2044 : List Nat := [7,31744,1015808,1082401,8659231,25977624,32505856]
def z2045 : List Nat := [7,31744,1015808,1082401,8659231,25977631,32505856]
def z2046 : List Nat := [7,31744,1015808,1082401,8659231,32505856,33047056]
def z2047 : List Nat := [7,31744,1015808,1082401,8659944,25977624,32505856]
def z2048 : List Nat := [7,31744,1015808,1082401,9741609,17318431,32505856]
def z2049 : List Nat := [7,31744,1015808,1082401,17318416,24895200,32505856]
def z2050 : List Nat := [7,31744,1015808,1082401,17318416,25977631,32505856]
def z2051 : List Nat := [7,31744,1015808,1082401,17318431,24895223,32505856]
def z2052 : List Nat := [7,31744,1015808,1082401,17318431,25977624,32505856]
def z2053 : List Nat := [7,31744,1015808,1082401,17318431,25977631,32505856]
def z2054 : List Nat := [7,31744,1015808,1082401,17318896,25977624,32505856]
def z2055 : List Nat := [7,31744,1015808,1083361,2164802,2164831,4329604,8659208,32505856]
def z2056 : List Nat := [7,31744,1015808,1083361,2164802,4329604,8659208,32505856,32505887]
def z2057 : List Nat := [7,31744,1015808,1083361,2164802,4329631,8659208,17318416,32505856]
def z2058 : List Nat := [7,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z2059 : List Nat := [7,31744,1015808,1113121,8659208,17318431,32505856]
def z2060 : List Nat := [7,31744,1015808,1113121,8659231,17318416,32505856]
def z2061 : List Nat := [7,31744,1015808,2065441,8659208,17318431,32505856]
def z2062 : List Nat := [7,31744,1015808,2065441,8659231,17318416,32505856]
def z2063 : List Nat := [7,31744,1015808,2164802,4329604,17318896,32539681]
def z2064 : List Nat := [7,31744,1015808,6494406,8659208,17318896,32505856]
def z2065 : List Nat := [7,31744,1015808,6494406,8659944,17318416,32505856]
def z2066 : List Nat := [7,31744,1015808,8659208,9741609,17318431,32505856]
def z2067 : List Nat := [7,31744,1015808,8659208,17318431,32472030,32505856]
def z2068 : List Nat := [7,31744,1015808,8659208,17318896,18400817,32505856]
def z2069 : List Nat := [7,31744,1015808,8659231,17318416,18400817,32505856]
def z2070 : List Nat := [7,31744,1015808,8659231,17318416,32472030,32505856]
def z2071 : List Nat := [7,31744,1015808,8659944,9741609,17318416,32505856]
def z2072 : List Nat := [7,31744,1015839,1016800,1082401,8659208,17318416]
def z2073 : List Nat := [7,31744,1015839,1082401,8659208,17318416,32505887]
def z2074 : List Nat := [7,31744,1015839,1082401,8659208,17318416,33521664]
def z2075 : List Nat := [7,31744,1015839,1082401,8659208,17318431,32505856]
def z2076 : List Nat := [7,31744,1015839,1082401,8659208,17809936,32505856]
def z2077 : List Nat := [7,31744,1016800,1082401,8659208,17318416,32506848]
def z2078 : List Nat := [7,31744,1016800,1082401,8659208,17318416,33521664]
def z2079 : List Nat := [7,31744,1016800,1082401,8659208,17809936,32505856]
def z2080 : List Nat := [7,31744,1016800,2065441,8659208,17318416,32505856]
def z2081 : List Nat := [7,31744,1047552,1082401,8659208,17318431,32505856]
def z2082 : List Nat := [7,31744,1047552,1082401,8659231,17318416,32505856]
def z2083 : List Nat := [7,31744,1082401,1083361,8659208,17318431,32505856]
def z2084 : List Nat := [7,31744,1082401,2065441,8659208,17318431,32505856]
def z2085 : List Nat := [7,31744,1082401,2065441,8659231,17318416,32505856]
def z2086 : List Nat := [7,31744,1082401,2164802,5214340,8659944,32505856]
def z2087 : List Nat := [7,31744,1082401,8659208,8659231,17809936,32505856]
def z2088 : List Nat := [7,31744,1082401,8659208,8659944,17809936,32505856]
def z2089 : List Nat := [7,31744,1082401,8659208,17318416,32505887,32506848]
def z2090 : List Nat := [7,31744,1082401,8659208,17318416,32505887,33521664]
def z2091 : List Nat := [7,31744,1082401,8659208,17318416,32506848,33521664]
def z2092 : List Nat := [7,31744,1082401,8659208,17318431,17318896,32505856]
def z2093 : List Nat := [7,31744,1082401,8659208,17318431,17318911,32505856]
def z2094 : List Nat := [7,31744,1082401,8659208,17318431,17809936,32505856]
def z2095 : List Nat := [7,31744,1082401,8659208,17318431,17809951,32505856]
def z2096 : List Nat := [7,31744,1082401,8659208,17318431,32505856,32506848]
def z2097 : List Nat := [7,31744,1082401,8659208,17318431,32505856,32538623]
def z2098 : List Nat := [7,31744,1082401,8659208,17318431,32505856,33521664]
def z2099 : List Nat := [7,31744,1082401,8659208,17318431,32505856,33553439]
def z2100 : List Nat := [7,31744,1082401,8659208,17318896,17809936,32505856]
def z2101 : List Nat := [7,31744,1082401,8659208,17809936,17809951,32505856]
def z2102 : List Nat := [7,31744,1082401,8659208,17809936,17810416,32505856]
def z2103 : List Nat := [7,31744,1082401,8659208,17809936,32505856,32505887]
def z2104 : List Nat := [7,31744,1082401,8659208,17809936,32505856,32506848]
def z2105 : List Nat := [7,31744,1082401,8659208,17809936,32505856,33553439]
def z2106 : List Nat := [7,31744,1082401,8659208,17809936,32505856,33554400]
def z2107 : List Nat := [7,31744,1082401,8659231,17318416,17809936,32505856]
def z2108 : List Nat := [7,31744,1082401,8659231,17318416,32505856,32538623]
def z2109 : List Nat := [7,31744,1082401,8659231,17318416,32505856,33521664]
def z2110 : List Nat := [7,31744,1083361,2164802,4329631,8659208,32505856]
def z2111 : List Nat := [7,31744,1083361,2164802,4329631,17318416,32505856]
def z2112 : List Nat := [7,31744,2065441,2164802,4329604,8659231,32505856]
def z2113 : List Nat := [7,31744,2065441,2164802,8659231,17318416,32505856]
def z2114 : List Nat := [7,31744,2065441,8659208,8659231,17318416,32505856]
def z2115 : List Nat := [7,31744,2065441,8659208,17318416,17318431,32505856]
def z2116 : List Nat := [7,31744,2065441,8659208,17318416,32505856,32505887]
def z2117 : List Nat := [7,31744,2065441,8659208,17318416,32505856,33554400]
def z2118 : List Nat := [7,31744,2065441,8659231,17318416,32505856]
def z2119 : List Nat := [7,31744,2164802,5214340,8659944,17318416,32505856]
def z2120 : List Nat := [7,31775,32736,1015808,1082401,2164802,4329604,8659208,32505856]
def z2121 : List Nat := [7,31775,32736,1015808,1082401,8659208,17318416]
def z2122 : List Nat := [7,31775,32736,1082401,8659208,17318416,32505856]
def z2123 : List Nat := [7,31775,1015808,1082401,8659208,17318416,32505887]
def z2124 : List Nat := [7,31775,1015808,1082401,8659208,17318416,32537600]
def z2125 : List Nat := [7,31775,1015808,1082401,8659208,17318431,32505856]
def z2126 : List Nat := [7,31775,1015808,1082401,8659231,17318416,32505856]
def z2127 : List Nat := [7,31775,1015808,1113121,8659208,17318416,32505856]
def z2128 : List Nat := [7,31775,1015839,1082401,8659208,17318416,32505856]
def z2129 : List Nat := [7,31775,1047552,1082401,8659208,17318416,32505856]
def z2130 : List Nat := [7,32736,1015808,1082401,8659208,17318416,32506848]
def z2131 : List Nat := [7,32736,1015808,1082401,8659208,17318416,32537600]
def z2132 : List Nat := [7,32736,1016800,1082401,8659208,17318416,32505856]
def z2133 : List Nat := [7,32736,1047552,1082401,8659208,17318416,32505856]
def z2134 : List Nat := [7,1015808,1016800,1082401,8659208,17318431,32505856]
def z2135 : List Nat := [7,1015808,1016800,1082401,8659231,17318416,32505856]
def z2136 : List Nat := [7,1015808,1016800,1113121,8659208,17318416,32505856]
def z2137 : List Nat := [7,1015808,1047552,1082401,8659208,17318431,32505856]
def z2138 : List Nat := [7,1015808,1047552,1082401,8659231,17318416,32505856]
def z2139 : List Nat := [7,1015808,1082401,2165730,8659208,17318431,32505856]
def z2140 : List Nat := [7,1015808,1082401,2165730,8659231,17318416,32505856]
def z2141 : List Nat := [7,1015808,1082401,2194498,8659208,17318431,32505856]
def z2142 : List Nat := [7,1015808,1082401,2194498,8659231,17318416,32505856]
def z2143 : List Nat := [7,1015808,1082401,8659208,8659944,17318431,32505856]
def z2144 : List Nat := [7,1015808,1082401,8659208,8682760,17318431,32505856]
def z2145 : List Nat := [7,1015808,1082401,8659208,17318416,32505887,32506848]
def z2146 : List Nat := [7,1015808,1082401,8659208,17318416,32505887,32537600]
def z2147 : List Nat := [7,1015808,1082401,8659208,17318416,32506848,32537600]
def z2148 : List Nat := [7,1015808,1082401,8659208,17318431,17318896,32505856]
def z2149 : List Nat := [7,1015808,1082401,8659208,17318431,17318911,32505856]
def z2150 : List Nat := [7,1015808,1082401,8659208,17318431,17333776,32505856]
def z2151 : List Nat := [7,1015808,1082401,8659208,17318431,17333791,32505856]
def z2152 : List Nat := [7,1015808,1082401,8659208,17318431,32505856,32506848]
def z2153 : List Nat := [7,1015808,1082401,8659208,17318431,32505856,32537600]
def z2154 : List Nat := [7,1015808,1082401,8659208,17318431,32505856,33522687]
def z2155 : List Nat := [7,1015808,1082401,8659208,17318431,32505856,33553439]
def z2156 : List Nat := [7,1015808,1082401,8659208,17318896,17333776,32505856]
def z2157 : List Nat := [7,1015808,1082401,8659231,8659944,17318416,32505856]
def z2158 : List Nat := [7,1015808,1082401,8659231,8659967,17318416,32505856]
def z2159 : List Nat := [7,1015808,1082401,8659231,8682760,17318416,32505856]
def z2160 : List Nat := [7,1015808,1082401,8659231,8682783,17318416,32505856]
def z2161 : List Nat := [7,1015808,1082401,8659231,17318416,17318896,32505856]
def z2162 : List Nat := [7,1015808,1082401,8659231,17318416,17333776,32505856]
def z2163 : List Nat := [7,1015808,1082401,8659231,17318416,32505856,32506848]
def z2164 : List Nat := [7,1015808,1082401,8659231,17318416,32505856,32537600]
def z2165 : List Nat := [7,1015808,1082401,8659231,17318416,32505856,33522687]
def z2166 : List Nat := [7,1015808,1082401,8659231,17318416,32505856,33553439]
def z2167 : List Nat := [7,1015808,1082401,8659944,8682760,17318416,32505856]
def z2168 : List Nat := [7,1015808,1113121,8659208,8659944,17318416,32505856]
def z2169 : List Nat := [7,1015808,1113121,8659208,17318416,17318896,32505856]
def z2170 : List Nat := [7,1015808,1113121,8659208,17318416,32505856,32506848]
def z2171 : List Nat := [7,1015808,1113121,8659208,17318416,32505856,33553439]
def z2172 : List Nat := [7,1015839,1016800,1082401,8659208,17318416,32505856]
def z2173 : List Nat := [7,1015839,1047552,1082401,8659208,17318416,32505856]
def z2174 : List Nat := [7,1016800,1047552,1082401,8659208,17318416,32505856]
def z2175 : List Nat := [8,1,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z2176 : List Nat := [8,8,992,31744,1015808,1082401,8659208,17318416]
def z2177 : List Nat := [8,31,32,1015808,1082401,8659208,17318416,32505856]
def z2178 : List Nat := [8,31,992,31744,32768,1082401,8659208,17318416]
def z2179 : List Nat := [8,31,992,31744,262144,1082401,2164802,4329604,8659208,32505856]
def z2180 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z2181 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32573506]
def z2182 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,33047056]
def z2183 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z2184 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z2185 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8682760,32505856]
def z2186 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z2187 : List Nat := [8,31,992,31744,1015808,1082401,2164802,5214340,8659208,32505856]
def z2188 : List Nat := [8,31,992,31744,1015808,1082401,2164802,6494406,8659208,32505856]
def z2189 : List Nat := [8,31,992,31744,1015808,1082401,2164802,8659208,17318416,32641156]
def z2190 : List Nat := [8,31,992,31744,1015808,1082401,2164802,8659208,32505856,32641156]
def z2191 : List Nat := [8,31,992,31744,1015808,1082401,2164802,8659208,32641156]
def z2192 : List Nat := [8,31,992,31744,1015808,1082401,6494406,8659208]
def z2193 : List Nat := [8,31,992,31744,1015808,1082401,6494406,8659208,17318416,32505856]
def z2194 : List Nat := [8,31,992,31744,1015808,1082401,6494406,8659208,32505856]
def z2195 : List Nat := [8,31,992,31744,1015808,1082401,6494406,17318416]
def z2196 : List Nat := [8,31,992,31744,1015808,1082401,8659208,16236015]
def z2197 : List Nat := [8,31,992,31744,1015808,1082401,8659208,17318416]
def z2198 : List Nat := [8,31,992,31744,1015808,1082401,8659208,17318431]
def z2199 : List Nat := [8,31,992,31744,1015808,1082401,8659208,17809936]
def z2200 : List Nat := [8,31,992,31744,1015808,1082401,8659208,18400817]
def z2201 : List Nat := [8,31,992,31744,1015808,1082401,8659208,25977624]
def z2202 : List Nat := [8,31,992,31744,1015808,1082401,8659208,33047056]
def z2203 : List Nat := [8,31,992,31744,1015808,1082401,8659231,17318416]
def z2204 : List Nat := [8,31,992,31744,1015808,1082401,9741609,17318416]
def z2205 : List Nat := [8,31,992,31744,1015808,1082401,17318416,24895223]
def z2206 : List Nat := [8,31,992,31744,1015808,1082401,17318416,25977624]
def z2207 : List Nat := [8,31,992,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z2208 : List Nat := [8,31,992,31744,1015808,1113121,8659208,17318416]
def z2209 : List Nat := [8,31,992,31744,1015808,2065441,2164802,4329604,8659208,32505856]
def z2210 : List Nat := [8,31,992,31744,1015808,2065441,8659208,17318416]
def z2211 : List Nat := [8,31,992,31744,1015808,6494406,8659208,17318416]
def z2212 : List Nat := [8,31,992,31744,1015808,8659208,9741609,17318416]
def z2213 : List Nat := [8,31,992,31744,1015808,8659208,17318416,18400817]
def z2214 : List Nat := [8,31,992,31744,1015808,8659208,17318416,32472030]
def z2215 : List Nat := [8,31,992,31744,1015839,1082401,8659208,17318416]
def z2216 : List Nat := [8,31,992,31744,1016800,1082401,8659208,17318416]
def z2217 : List Nat := [8,31,992,31744,1047552,1082401,8659208,17318416]
def z2218 : List Nat := [8,31,992,31744,1048575,1082401,8659208,17318416]
def z2219 : List Nat := [8,31,992,31744,1048576,1082401,8659208,17318416]
def z2220 : List Nat := [8,31,992,31744,1082401,2065441,2164802,4329604,8659208,32505856]
def z2221 : List Nat := [8,31,992,31744,1082401,2164802,3115074,4329604,8659208,32505856]
def z2222 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659208,17809936,32505856]
def z2223 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659208,32505856,33521664]
def z2224 : List Nat := [8,31,992,31744,1082401,2164802,5214340,8659208]
def z2225 : List Nat := [8,31,992,31744,1082401,2164802,5214340,8659208,17318416,32505856]
def z2226 : List Nat := [8,31,992,31744,1082401,2164802,5214340,8659208,32505856]
def z2227 : List Nat := [8,31,992,31744,1082401,2164802,8659208,17809936]
def z2228 : List Nat := [8,31,992,31744,1082401,2164802,8659208,32641156]
def z2229 : List Nat := [8,31,992,31744,1082401,2164802,8659208,33047056]
def z2230 : List Nat := [8,31,992,31744,1082401,3115074,8659208,17318416]
def z2231 : List Nat := [8,31,992,31744,1082401,6494406,8659208,32505856]
def z2232 : List Nat := [8,31,992,31744,1082401,6494406,17318416,32505856]
def z2233 : List Nat := [8,31,992,31744,1082401,8659208,9412872,17318416]
def z2234 : List Nat := [8,31,992,31744,1082401,8659208,16236015,32505856]
def z2235 : List Nat := [8,31,992,31744,1082401,8659208,17318416,17809936]
def z2236 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32505856]
def z2237 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32505887]
def z2238 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32506848]
def z2239 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32537600]
def z2240 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32538623]
def z2241 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32573506]
def z2242 : List Nat := [8,31,992,31744,1082401,8659208,17318416,32776456]
def z2243 : List Nat := [8,31,992,31744,1082401,8659208,17318416,33047056]
def z2244 : List Nat := [8,31,992,31744,1082401,8659208,17318431,32505856]
def z2245 : List Nat := [8,31,992,31744,1082401,8659208,17809936]
def z2246 : List Nat := [8,31,992,31744,1082401,8659208,17809936,32505856]
def z2247 : List Nat := [8,31,992,31744,1082401,8659208,18400817,32505856]
def z2248 : List Nat := [8,31,992,31744,1082401,8659208,25977624,32505856]
def z2249 : List Nat := [8,31,992,31744,1082401,8659208,32505856,33047056]
def z2250 : List Nat := [8,31,992,31744,1082401,8659208,33047056]
def z2251 : List Nat := [8,31,992,31744,1082401,8659231,17318416,32505856]
def z2252 : List Nat := [8,31,992,31744,1082401,9741609,17318416,32505856]
def z2253 : List Nat := [8,31,992,31744,1082401,17318416,24895223,32505856]
def z2254 : List Nat := [8,31,992,31744,1082401,17318416,25977624,32505856]
def z2255 : List Nat := [8,31,992,31744,1113121,8659208,17318416,32505856]
def z2256 : List Nat := [8,31,992,31744,2065441,2164802,4329604,8659208,17318416,32505856]
def z2257 : List Nat := [8,31,992,31744,2065441,2164802,4329604,8659208,32505856]
def z2258 : List Nat := [8,31,992,31744,2065441,8659208,17318416,32505856]
def z2259 : List Nat := [8,31,992,31744,2164802,4329604,8659208,17809936]
def z2260 : List Nat := [8,31,992,31744,2164802,4329604,17318416,32776456]
def z2261 : List Nat := [8,31,992,31744,2164802,5214340,8659208,17318416]
def z2262 : List Nat := [8,31,992,31744,6494406,8659208,17318416,32505856]
def z2263 : List Nat := [8,31,992,31744,8659208,9741609,17318416,32505856]
def z2264 : List Nat := [8,31,992,31744,8659208,17318416,18400817,32505856]
def z2265 : List Nat := [8,31,992,31744,8659208,17318416,32472030,32505856]
def z2266 : List Nat := [8,31,992,31775,1015808,1082401,8659208,17318416]
def z2267 : List Nat := [8,31,992,31775,1082401,8659208,17318416,32505856]
def z2268 : List Nat := [8,31,992,32736,1015808,1082401,8659208,17318416]
def z2269 : List Nat := [8,31,992,32736,1082401,8659208,17318416,32505856]
def z2270 : List Nat := [8,31,992,1015808,1047552,1082401,8659208,17318416]
def z2271 : List Nat := [8,31,992,1015808,1048575,1082401,8659208,17318416]
def z2272 : List Nat := [8,31,992,1015808,1082401,1113121,8659208,17318416]
def z2273 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8659208,8682760,32505856]
def z2274 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32505856]
def z2275 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856]
def z2276 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z2277 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,17333776]
def z2278 : List Nat := [8,31,992,1015808,1082401,2164802,8659208,33047056]
def z2279 : List Nat := [8,31,992,1015808,1082401,6494406,8659208,32505856]
def z2280 : List Nat := [8,31,992,1015808,1082401,6494406,17318416,32505856]
def z2281 : List Nat := [8,31,992,1015808,1082401,8659208,16236015,32505856]
def z2282 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,17333776]
def z2283 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,32505856]
def z2284 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,32505887]
def z2285 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,32506848]
def z2286 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,32539681]
def z2287 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,33047056]
def z2288 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,33521664]
def z2289 : List Nat := [8,31,992,1015808,1082401,8659208,17318416,33522687]
def z2290 : List Nat := [8,31,992,1015808,1082401,8659208,17318431,32505856]
def z2291 : List Nat := [8,31,992,1015808,1082401,8659208,17809936,32505856]
def z2292 : List Nat := [8,31,992,1015808,1082401,8659208,18400817,32505856]
def z2293 : List Nat := [8,31,992,1015808,1082401,8659208,25977624,32505856]
def z2294 : List Nat := [8,31,992,1015808,1082401,8659208,32505856,33047056]
def z2295 : List Nat := [8,31,992,1015808,1082401,8659208,33047056]
def z2296 : List Nat := [8,31,992,1015808,1082401,8659231,17318416,32505856]
def z2297 : List Nat := [8,31,992,1015808,1082401,9741609,17318416,32505856]
def z2298 : List Nat := [8,31,992,1015808,1082401,17318416,24895223,32505856]
def z2299 : List Nat := [8,31,992,1015808,1082401,17318416,25977624,32505856]
def z2300 : List Nat := [8,31,992,1015808,1113121,2164802,8659208,17318416]
def z2301 : List Nat := [8,31,992,1015808,1113121,8659208,17318416]
def z2302 : List Nat := [8,31,992,1015808,1113121,8659208,17318416,32505856]
def z2303 : List Nat := [8,31,992,1015808,2065441,8659208,17318416,32505856]
def z2304 : List Nat := [8,31,992,1015808,2164802,4329604,17318416,32539681]
def z2305 : List Nat := [8,31,992,1015808,6494406,8659208,17318416,32505856]
def z2306 : List Nat := [8,31,992,1015808,8659208,9741609,17318416,32505856]
def z2307 : List Nat := [8,31,992,1015808,8659208,17318416,18400817,32505856]
def z2308 : List Nat := [8,31,992,1015808,8659208,17318416,32472030,32505856]
def z2309 : List Nat := [8,31,992,1015839,1082401,8659208,17318416,32505856]
def z2310 : List Nat := [8,31,992,1016800,1082401,8659208,17318416,32505856]
def z2311 : List Nat := [8,31,992,1082401,2164802,4329604,17333776,32505856]
def z2312 : List Nat := [8,31,992,1082401,2164802,8659208,17809936,32505856]
def z2313 : List Nat := [8,31,992,1082401,8659208,17318416,17333776,32505856]
def z2314 : List Nat := [8,31,992,1082401,8659208,17318416,17809936,32505856]
def z2315 : List Nat := [8,31,992,1082401,8659208,17318416,32505856,32537600]
def z2316 : List Nat := [8,31,992,1082401,8659208,17318416,32505856,32538623]
def z2317 : List Nat := [8,31,992,1082401,8659208,17318416,32505856,33521664]
def z2318 : List Nat := [8,31,992,1082401,8659208,17318416,32505856,33522687]
def z2319 : List Nat := [8,31,992,1082401,8659208,17809936,32505856]
def z2320 : List Nat := [8,31,992,2164802,4329604,8659208,17809936,32505856]
def z2321 : List Nat := [8,31,1023,31744,1015808,1082401,8659208,17318416]
def z2322 : List Nat := [8,31,1023,31744,1082401,8659208,17318416,32505856]
def z2323 : List Nat := [8,31,1023,1015808,1082401,8659208,17318416,32505856]
def z2324 : List Nat := [8,31,1024,1015808,1082401,8659208,17318416,32505856]
def z2325 : List Nat := [8,31,31744,32736,1015808,1082401,2164802,4329604,8659208,32505856]
def z2326 : List Nat := [8,31,31744,32736,1015808,1082401,8659208,17318416]
def z2327 : List Nat := [8,31,31744,32736,1082401,8659208,17318416,32505856]
def z2328 : List Nat := [8,31,31744,1015808,1016800,1082401,8659208,17318416]
def z2329 : List Nat := [8,31,31744,1015808,1048575,1082401,8659208,17318416]
def z2330 : List Nat := [8,31,31744,1015808,1082401,1083361,2164802,4329604,8659208,32505856]
def z2331 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659208,8659944,32505856]
def z2332 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856]
def z2333 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856]
def z2334 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z2335 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,17318896]
def z2336 : List Nat := [8,31,31744,1015808,1082401,2164802,8659208,33047056]
def z2337 : List Nat := [8,31,31744,1015808,1082401,6494406,8659208,32505856]
def z2338 : List Nat := [8,31,31744,1015808,1082401,6494406,17318416,32505856]
def z2339 : List Nat := [8,31,31744,1015808,1082401,8659208,16236015,32505856]
def z2340 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,17318896]
def z2341 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,32505856]
def z2342 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,32505887]
def z2343 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,32537600]
def z2344 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,33047056]
def z2345 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,33521664]
def z2346 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,33553439]
def z2347 : List Nat := [8,31,31744,1015808,1082401,8659208,17318431,32505856]
def z2348 : List Nat := [8,31,31744,1015808,1082401,8659208,17809936,32505856]
def z2349 : List Nat := [8,31,31744,1015808,1082401,8659208,18400817,32505856]
def z2350 : List Nat := [8,31,31744,1015808,1082401,8659208,25977624,32505856]
def z2351 : List Nat := [8,31,31744,1015808,1082401,8659208,32505856,33047056]
def z2352 : List Nat := [8,31,31744,1015808,1082401,8659208,33047056]
def z2353 : List Nat := [8,31,31744,1015808,1082401,8659231,17318416,32505856]
def z2354 : List Nat := [8,31,31744,1015808,1082401,9741609,17318416,32505856]
def z2355 : List Nat := [8,31,31744,1015808,1082401,17318416,24895223,32505856]
def z2356 : List Nat := [8,31,31744,1015808,1082401,17318416,25977624,32505856]
def z2357 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856]
def z2358 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z2359 : List Nat := [8,31,31744,1015808,1113121,8659208,17318416,32505856]
def z2360 : List Nat := [8,31,31744,1015808,2065441,8659208,17318416,32505856]
def z2361 : List Nat := [8,31,31744,1015808,2164802,4329604,8659208,17318896]
def z2362 : List Nat := [8,31,31744,1015808,6494406,8659208,17318416,32505856]
def z2363 : List Nat := [8,31,31744,1015808,8659208,9741609,17318416,32505856]
def z2364 : List Nat := [8,31,31744,1015808,8659208,17318416,18400817,32505856]
def z2365 : List Nat := [8,31,31744,1015808,8659208,17318416,32472030,32505856]
def z2366 : List Nat := [8,31,31744,1015839,1082401,8659208,17318416,32505856]
def z2367 : List Nat := [8,31,31744,1047552,1082401,8659208,17318416,32505856]
def z2368 : List Nat := [8,31,31744,1082401,1083361,8659208,17318416,32505856]
def z2369 : List Nat := [8,31,31744,1082401,2065441,8659208,17318416,32505856]
def z2370 : List Nat := [8,31,31744,1082401,2164802,4329604,17318896,32505856]
def z2371 : List Nat := [8,31,31744,1082401,2164802,8659208,17809936,32505856]
def z2372 : List Nat := [8,31,31744,1082401,8659208,17318416,17318896,32505856]
def z2373 : List Nat := [8,31,31744,1082401,8659208,17318416,17809936,32505856]
def z2374 : List Nat := [8,31,31744,1082401,8659208,17318416,32505856,32506848]
def z2375 : List Nat := [8,31,31744,1082401,8659208,17318416,32505856,32538623]
def z2376 : List Nat := [8,31,31744,1082401,8659208,17318416,32505856,33521664]
def z2377 : List Nat := [8,31,31744,1082401,8659208,17318416,32505856,33553439]
def z2378 : List Nat := [8,31,31744,1082401,8659208,17809936,32505856]
def z2379 : List Nat := [8,31,31744,1083361,2164802,4329604,8659208,32505856]
def z2380 : List Nat := [8,31,31744,1083361,2164802,4329604,17318416,32505856]
def z2381 : List Nat := [8,31,31744,2065441,2164802,4329604,8659208,32505856]
def z2382 : List Nat := [8,31,31744,2065441,2164802,8659208,17318416,32505856]
def z2383 : List Nat := [8,31,31744,2065441,8659208,17318416,32505856]
def z2384 : List Nat := [8,31,31744,2164802,4329604,8659208,17318896,32505856]
def z2385 : List Nat := [8,31,31744,2164802,4329604,8659208,17809936,32505856]
def z2386 : List Nat := [8,31,31775,1015808,1082401,8659208,17318416,32505856]
def z2387 : List Nat := [8,31,1015808,1016800,1082401,8659208,17318416,32505856]
def z2388 : List Nat := [8,31,1015808,1047552,1082401,8659208,17318416,32505856]
def z2389 : List Nat := [8,31,1015808,1082401,2164802,4329604,8659944,32505856]
def z2390 : List Nat := [8,31,1015808,1082401,2164802,4329604,8682760,32505856]
def z2391 : List Nat := [8,31,1015808,1082401,2164802,4329604,17318896,32505856]
def z2392 : List Nat := [8,31,1015808,1082401,2164802,4329604,17333776,32505856]
def z2393 : List Nat := [8,31,1015808,1082401,2165730,8659208,17318416,32505856]
def z2394 : List Nat := [8,31,1015808,1082401,2194498,8659208,17318416,32505856]
def z2395 : List Nat := [8,31,1015808,1082401,8659208,8659944,17318416,32505856]
def z2396 : List Nat := [8,31,1015808,1082401,8659208,8682760,17318416,32505856]
def z2397 : List Nat := [8,31,1015808,1082401,8659208,17318416,17318896,32505856]
def z2398 : List Nat := [8,31,1015808,1082401,8659208,17318416,17333776,32505856]
def z2399 : List Nat := [8,31,1015808,1082401,8659208,17318416,32505856,32506848]
def z2400 : List Nat := [8,31,1015808,1082401,8659208,17318416,32505856,32537600]
def z2401 : List Nat := [8,31,1015808,1082401,8659208,17318416,32505856,33522687]
def z2402 : List Nat := [8,31,1015808,1082401,8659208,17318416,32505856,33553439]
def z2403 : List Nat := [8,31,1015808,2164802,4329604,8659208,17318896,32505856]
def z2404 : List Nat := [8,31,1015808,2164802,4329604,8659944,17318416,32505856]
def z2405 : List Nat := [8,31,1015808,2164802,4357252,8659208,17318416,32505856]
def z2406 : List Nat := [8,992,1023,31744,1015808,1082401,8659208,17318416]
def z2407 : List Nat := [8,992,1023,31744,1082401,8659208,17318416,32505856]
def z2408 : List Nat := [8,992,1023,1015808,1082401,8659208,17318416,32505856]
def z2409 : List Nat := [8,992,31744,31775,1015808,1082401,2164802,4329604,8659208,32505856]
def z2410 : List Nat := [8,992,31744,31775,1015808,1082401,8659208,17318416]
def z2411 : List Nat := [8,992,31744,31775,1082401,8659208,17318416,32505856]
def z2412 : List Nat := [8,992,31744,1015808,1015839,1082401,8659208,17318416]
def z2413 : List Nat := [8,992,31744,1015808,1048575,1082401,8659208,17318416]
def z2414 : List Nat := [8,992,31744,1015808,1082401,1082431,8659208,17318416]
def z2415 : List Nat := [8,992,31744,1015808,1082401,2164802,2164831,4329604,8659208,32505856]
def z2416 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659208,8659231,32505856]
def z2417 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659208,17318431,32505856]
def z2418 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659208,32505856,32505887]
def z2419 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856]
def z2420 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z2421 : List Nat := [8,992,31744,1015808,1082401,2164802,4329604,17318431]
def z2422 : List Nat := [8,992,31744,1015808,1082401,2164802,4329631,8659208]
def z2423 : List Nat := [8,992,31744,1015808,1082401,2164802,4329631,8659208,17318416,32505856]
def z2424 : List Nat := [8,992,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z2425 : List Nat := [8,992,31744,1015808,1082401,2164802,4329631,17318416]
def z2426 : List Nat := [8,992,31744,1015808,1082401,2164802,8659208,17318431]
def z2427 : List Nat := [8,992,31744,1015808,1082401,2164802,8659208,32641156]
def z2428 : List Nat := [8,992,31744,1015808,1082401,2164802,8659208,33047056]
def z2429 : List Nat := [8,992,31744,1015808,1082401,2164831,8659208,17318416]
def z2430 : List Nat := [8,992,31744,1015808,1082401,6494406,8659208,32505856]
def z2431 : List Nat := [8,992,31744,1015808,1082401,6494406,17318416,32505856]
def z2432 : List Nat := [8,992,31744,1015808,1082401,8388608,8659208,17318416]
def z2433 : List Nat := [8,992,31744,1015808,1082401,8659208,16236015,32505856]
def z2434 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,17318431]
def z2435 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,32505856]
def z2436 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,32506848]
def z2437 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,32537600]
def z2438 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,32539681]
def z2439 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,32573506]
def z2440 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,33047056]
def z2441 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,33521664]
def z2442 : List Nat := [8,992,31744,1015808,1082401,8659208,17318416,33554400]
def z2443 : List Nat := [8,992,31744,1015808,1082401,8659208,17318431]
def z2444 : List Nat := [8,992,31744,1015808,1082401,8659208,17318431,32505856]
def z2445 : List Nat := [8,992,31744,1015808,1082401,8659208,17809936,32505856]
def z2446 : List Nat := [8,992,31744,1015808,1082401,8659208,18400817,32505856]
def z2447 : List Nat := [8,992,31744,1015808,1082401,8659208,25977624,32505856]
def z2448 : List Nat := [8,992,31744,1015808,1082401,8659208,32505856,33047056]
def z2449 : List Nat := [8,992,31744,1015808,1082401,8659208,33047056]
def z2450 : List Nat := [8,992,31744,1015808,1082401,8659231,17318416,32505856]
def z2451 : List Nat := [8,992,31744,1015808,1082401,9741609,17318416,32505856]
def z2452 : List Nat := [8,992,31744,1015808,1082401,17318416,24895223,32505856]
def z2453 : List Nat := [8,992,31744,1015808,1082401,17318416,25977624,32505856]
def z2454 : List Nat := [8,992,31744,1015808,1113121,8659208,17318416,32505856]
def z2455 : List Nat := [8,992,31744,1015808,2065441,8659208,17318416,32505856]
def z2456 : List Nat := [8,992,31744,1015808,2164802,4329604,17318416,32539681]
def z2457 : List Nat := [8,992,31744,1015808,6494406,8659208,17318416,32505856]
def z2458 : List Nat := [8,992,31744,1015808,8659208,9741609,17318416,32505856]
def z2459 : List Nat := [8,992,31744,1015808,8659208,17318416,18400817,32505856]
def z2460 : List Nat := [8,992,31744,1015808,8659208,17318416,32472030,32505856]
def z2461 : List Nat := [8,992,31744,1016800,1082401,8659208,17318416,32505856]
def z2462 : List Nat := [8,992,31744,1047552,1082401,8659208,17318416,32505856]
def z2463 : List Nat := [8,992,31744,1082401,2164802,4329604,17318431,32505856]
def z2464 : List Nat := [8,992,31744,1082401,2164802,4329631,8659208,32505856]
def z2465 : List Nat := [8,992,31744,1082401,2164802,4329631,17318416,32505856]
def z2466 : List Nat := [8,992,31744,1082401,2164802,5214340,8659208,32505856]
def z2467 : List Nat := [8,992,31744,1082401,2164802,8659208,17318431,32505856]
def z2468 : List Nat := [8,992,31744,1082401,2164802,8659208,17809936,32505856]
def z2469 : List Nat := [8,992,31744,1082401,2164831,8659208,17318416,32505856]
def z2470 : List Nat := [8,992,31744,1082401,3115074,8659208,17318416,32505856]
def z2471 : List Nat := [8,992,31744,1082401,8659208,17318416,17318431,32505856]
def z2472 : List Nat := [8,992,31744,1082401,8659208,17318416,17809936,32505856]
def z2473 : List Nat := [8,992,31744,1082401,8659208,17318416,32505856,32505887]
def z2474 : List Nat := [8,992,31744,1082401,8659208,17318416,32505856,32538623]
def z2475 : List Nat := [8,992,31744,1082401,8659208,17318416,32505856,33521664]
def z2476 : List Nat := [8,992,31744,1082401,8659208,17318416,32505856,33554400]
def z2477 : List Nat := [8,992,31744,1082401,8659208,17318431,32505856]
def z2478 : List Nat := [8,992,31744,1082401,8659208,17809936,32505856]
def z2479 : List Nat := [8,992,31744,2164802,4329604,8659208,17809936,32505856]
def z2480 : List Nat := [8,992,31744,2164802,5214340,8659208,17318416,32505856]
def z2481 : List Nat := [8,992,32736,1015808,1082401,8659208,17318416,32505856]
def z2482 : List Nat := [8,992,1015808,1015839,1082401,8659208,17318416,32505856]
def z2483 : List Nat := [8,992,1015808,1047552,1082401,8659208,17318416,32505856]
def z2484 : List Nat := [8,992,1015808,1082401,1082431,8659208,17318416,32505856]
def z2485 : List Nat := [8,992,1015808,1082401,1113121,8659208,17318416,32505856]
def z2486 : List Nat := [8,992,1015808,1082401,2164802,4329604,8659231,32505856]
def z2487 : List Nat := [8,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z2488 : List Nat := [8,992,1015808,1082401,2164802,4329604,17318431,32505856]
def z2489 : List Nat := [8,992,1015808,1082401,2164802,4329604,17333776,32505856]
def z2490 : List Nat := [8,992,1015808,1082401,2164802,8659208,17318431,32505856]
def z2491 : List Nat := [8,992,1015808,1082401,2164802,8659231,17318416,32505856]
def z2492 : List Nat := [8,992,1015808,1082401,8659208,8659231,17318416,32505856]
def z2493 : List Nat := [8,992,1015808,1082401,8659208,8682760,17318416,32505856]
def z2494 : List Nat := [8,992,1015808,1082401,8659208,17318416,17318431,32505856]
def z2495 : List Nat := [8,992,1015808,1082401,8659208,17318416,17333776,32505856]
def z2496 : List Nat := [8,992,1015808,1082401,8659208,17318416,32505856,32505887]
def z2497 : List Nat := [8,992,1015808,1082401,8659208,17318416,32505856,32537600]
def z2498 : List Nat := [8,992,1015808,1082401,8659208,17318416,32505856,33522687]
def z2499 : List Nat := [8,992,1015808,1082401,8659208,17318416,32505856,33554400]
def z2500 : List Nat := [8,992,1015808,1082401,8659208,17318431,32505856]
def z2501 : List Nat := [8,992,1015808,1082401,8659231,17318416,32505856]
def z2502 : List Nat := [8,992,1015808,1113121,2164802,8659208,17318416,32505856]
def z2503 : List Nat := [8,992,1015808,1113121,8659208,17318416,32505856]
def z2504 : List Nat := [8,31744,31775,1015808,1082401,8659208,17318416,32505856]
def z2505 : List Nat := [8,31744,32736,1015808,1082401,8659208,17318416,32505856]
def z2506 : List Nat := [8,31744,1015808,1015839,1082401,8659208,17318416,32505856]
def z2507 : List Nat := [8,31744,1015808,1016800,1082401,8659208,17318416,32505856]
def z2508 : List Nat := [8,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z2509 : List Nat := [8,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z2510 : List Nat := [8,31744,1015808,1082401,2164802,4329604,17318431,32505856]
def z2511 : List Nat := [8,31744,1015808,1082401,2164802,4329604,17318896,32505856]
def z2512 : List Nat := [8,31744,1015808,1082401,2164802,8659208,17318431,32505856]
def z2513 : List Nat := [8,31744,1015808,1082401,2164802,8659231,17318416,32505856]
def z2514 : List Nat := [8,31744,1015808,1082401,8659208,8659231,17318416,32505856]
def z2515 : List Nat := [8,31744,1015808,1082401,8659208,8659944,17318416,32505856]
def z2516 : List Nat := [8,31744,1015808,1082401,8659208,17318416,17318431,32505856]
def z2517 : List Nat := [8,31744,1015808,1082401,8659208,17318416,17318896,32505856]
def z2518 : List Nat := [8,31744,1015808,1082401,8659208,17318416,32505856,32505887]
def z2519 : List Nat := [8,31744,1015808,1082401,8659208,17318416,32505856,32506848]
def z2520 : List Nat := [8,31744,1015808,1082401,8659208,17318416,32505856,33553439]
def z2521 : List Nat := [8,31744,1015808,1082401,8659208,17318416,32505856,33554400]
def z2522 : List Nat := [8,31744,1015808,1082401,8659208,17318431,32505856]
def z2523 : List Nat := [8,31744,1015808,1082401,8659231,17318416,32505856]
def z2524 : List Nat := [8,31744,1015808,2164802,4329604,8659208,17318896,32505856]
def z2525 : List Nat := [8,31744,1015808,2164802,4329604,8659944,17318416,32505856]
def z2526 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208]
def z2527 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856]
def z2528 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z2529 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,17318416]
def z2530 : List Nat := [9,31,992,31744,1015808,1082401,2164802,8659208,17318416]
def z2531 : List Nat := [9,31,992,31744,1015808,1082401,8659208,17318416]
def z2532 : List Nat := [9,31,992,31744,1015808,1082401,8659208,17318416,32505856]
def z2533 : List Nat := [9,31,992,31744,1015808,2164802,4329604,8659208,17318416]
def z2534 : List Nat := [9,31,992,31744,1082401,2164802,4329604,8659208,32505856]
def z2535 : List Nat := [9,31,992,31744,1082401,2164802,4329604,17318416,32505856]
def z2536 : List Nat := [9,31,992,31744,1082401,2164802,8659208,17318416,32505856]
def z2537 : List Nat := [9,31,992,31744,1082401,8659208,17318416,32505856]
def z2538 : List Nat := [9,31,992,31744,2164802,4329604,8659208,17318416,32505856]
def z2539 : List Nat := [9,31,992,1015808,1082401,2164802,4329604,8659208,32505856]
def z2540 : List Nat := [9,31,992,1015808,1082401,2164802,4329604,17318416,32505856]
def z2541 : List Nat := [9,31,992,1015808,1082401,2164802,8659208,17318416,32505856]
def z2542 : List Nat := [9,31,992,1015808,1082401,8659208,17318416,32505856]
def z2543 : List Nat := [9,31,992,1015808,2164802,4329604,8659208,17318416,32505856]
def z2544 : List Nat := [9,31,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z2545 : List Nat := [9,31,31744,1015808,1082401,2164802,4329604,17318416,32505856]
def z2546 : List Nat := [9,31,31744,1015808,1082401,2164802,8659208,17318416,32505856]
def z2547 : List Nat := [9,31,31744,1015808,1082401,8659208,17318416,32505856]
def z2548 : List Nat := [9,31,31744,1015808,2164802,4329604,8659208,17318416,32505856]
def z2549 : List Nat := [9,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z2550 : List Nat := [9,992,31744,1015808,1082401,2164802,4329604,17318416,32505856]
def z2551 : List Nat := [9,992,31744,1015808,1082401,2164802,8659208,17318416,32505856]
def z2552 : List Nat := [9,992,31744,1015808,1082401,8659208,17318416,32505856]
def z2553 : List Nat := [9,992,31744,1015808,2164802,4329604,8659208,17318416,32505856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T_ : BT := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z0 .lf) z1 .lf) z2 (.nd .lf z3 .lf)) z4 (.nd (.nd (.nd .lf z5 .lf) z6 .lf) z7 (.nd .lf z8 .lf))) z9 (.nd (.nd (.nd (.nd .lf z10 .lf) z11 .lf) z12 (.nd .lf z13 .lf)) z14 (.nd (.nd (.nd .lf z15 .lf) z16 .lf) z17 (.nd .lf z18 .lf)))) z19 (.nd (.nd (.nd (.nd (.nd .lf z20 .lf) z21 .lf) z22 (.nd .lf z23 .lf)) z24 (.nd (.nd (.nd .lf z25 .lf) z26 .lf) z27 (.nd .lf z28 .lf))) z29 (.nd (.nd (.nd (.nd .lf z30 .lf) z31 .lf) z32 (.nd .lf z33 .lf)) z34 (.nd (.nd (.nd .lf z35 .lf) z36 .lf) z37 (.nd .lf z38 .lf))))) z39 (.nd (.nd (.nd (.nd (.nd (.nd .lf z40 .lf) z41 .lf) z42 (.nd .lf z43 .lf)) z44 (.nd (.nd (.nd .lf z45 .lf) z46 .lf) z47 (.nd .lf z48 .lf))) z49 (.nd (.nd (.nd (.nd .lf z50 .lf) z51 .lf) z52 (.nd .lf z53 .lf)) z54 (.nd (.nd (.nd .lf z55 .lf) z56 .lf) z57 (.nd .lf z58 .lf)))) z59 (.nd (.nd (.nd (.nd (.nd .lf z60 .lf) z61 .lf) z62 (.nd .lf z63 .lf)) z64 (.nd (.nd (.nd .lf z65 .lf) z66 .lf) z67 (.nd .lf z68 .lf))) z69 (.nd (.nd (.nd (.nd .lf z70 .lf) z71 .lf) z72 (.nd .lf z73 .lf)) z74 (.nd (.nd (.nd .lf z75 .lf) z76 .lf) z77 (.nd .lf z78 .lf)))))) z79 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z80 .lf) z81 .lf) z82 (.nd .lf z83 .lf)) z84 (.nd (.nd (.nd .lf z85 .lf) z86 .lf) z87 (.nd .lf z88 .lf))) z89 (.nd (.nd (.nd (.nd .lf z90 .lf) z91 .lf) z92 (.nd .lf z93 .lf)) z94 (.nd (.nd (.nd .lf z95 .lf) z96 .lf) z97 (.nd .lf z98 .lf)))) z99 (.nd (.nd (.nd (.nd (.nd .lf z100 .lf) z101 .lf) z102 (.nd .lf z103 .lf)) z104 (.nd (.nd (.nd .lf z105 .lf) z106 .lf) z107 (.nd .lf z108 .lf))) z109 (.nd (.nd (.nd (.nd .lf z110 .lf) z111 .lf) z112 (.nd .lf z113 .lf)) z114 (.nd (.nd (.nd .lf z115 .lf) z116 .lf) z117 (.nd .lf z118 .lf))))) z119 (.nd (.nd (.nd (.nd (.nd (.nd .lf z120 .lf) z121 .lf) z122 (.nd .lf z123 .lf)) z124 (.nd (.nd (.nd .lf z125 .lf) z126 .lf) z127 (.nd .lf z128 .lf))) z129 (.nd (.nd (.nd (.nd .lf z130 .lf) z131 .lf) z132 (.nd .lf z133 .lf)) z134 (.nd (.nd (.nd .lf z135 .lf) z136 .lf) z137 (.nd .lf z138 .lf)))) z139 (.nd (.nd (.nd (.nd (.nd .lf z140 .lf) z141 .lf) z142 (.nd .lf z143 .lf)) z144 (.nd (.nd (.nd .lf z145 .lf) z146 .lf) z147 (.nd .lf z148 .lf))) z149 (.nd (.nd (.nd (.nd .lf z150 .lf) z151 .lf) z152 (.nd .lf z153 .lf)) z154 (.nd (.nd (.nd .lf z155 .lf) z156 .lf) z157 (.nd .lf z158 .lf))))))) z159 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z160 .lf) z161 .lf) z162 (.nd .lf z163 .lf)) z164 (.nd (.nd (.nd .lf z165 .lf) z166 .lf) z167 (.nd .lf z168 .lf))) z169 (.nd (.nd (.nd (.nd .lf z170 .lf) z171 .lf) z172 (.nd .lf z173 .lf)) z174 (.nd (.nd (.nd .lf z175 .lf) z176 .lf) z177 (.nd .lf z178 .lf)))) z179 (.nd (.nd (.nd (.nd (.nd .lf z180 .lf) z181 .lf) z182 (.nd .lf z183 .lf)) z184 (.nd (.nd (.nd .lf z185 .lf) z186 .lf) z187 (.nd .lf z188 .lf))) z189 (.nd (.nd (.nd (.nd .lf z190 .lf) z191 .lf) z192 (.nd .lf z193 .lf)) z194 (.nd (.nd (.nd .lf z195 .lf) z196 .lf) z197 (.nd .lf z198 .lf))))) z199 (.nd (.nd (.nd (.nd (.nd (.nd .lf z200 .lf) z201 .lf) z202 (.nd .lf z203 .lf)) z204 (.nd (.nd (.nd .lf z205 .lf) z206 .lf) z207 (.nd .lf z208 .lf))) z209 (.nd (.nd (.nd (.nd .lf z210 .lf) z211 .lf) z212 (.nd .lf z213 .lf)) z214 (.nd (.nd (.nd .lf z215 .lf) z216 .lf) z217 (.nd .lf z218 .lf)))) z219 (.nd (.nd (.nd (.nd (.nd .lf z220 .lf) z221 .lf) z222 (.nd .lf z223 .lf)) z224 (.nd (.nd (.nd .lf z225 .lf) z226 .lf) z227 (.nd .lf z228 .lf))) z229 (.nd (.nd (.nd (.nd .lf z230 .lf) z231 .lf) z232 (.nd .lf z233 .lf)) z234 (.nd (.nd (.nd .lf z235 .lf) z236 .lf) z237 (.nd .lf z238 .lf)))))) z239 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z240 .lf) z241 .lf) z242 (.nd .lf z243 .lf)) z244 (.nd (.nd (.nd .lf z245 .lf) z246 .lf) z247 (.nd .lf z248 .lf))) z249 (.nd (.nd (.nd (.nd .lf z250 .lf) z251 .lf) z252 (.nd .lf z253 .lf)) z254 (.nd (.nd (.nd .lf z255 .lf) z256 .lf) z257 (.nd .lf z258 .lf)))) z259 (.nd (.nd (.nd (.nd (.nd .lf z260 .lf) z261 .lf) z262 (.nd .lf z263 .lf)) z264 (.nd (.nd (.nd .lf z265 .lf) z266 .lf) z267 (.nd .lf z268 .lf))) z269 (.nd (.nd (.nd (.nd .lf z270 .lf) z271 .lf) z272 (.nd .lf z273 .lf)) z274 (.nd (.nd (.nd .lf z275 .lf) z276 .lf) z277 (.nd .lf z278 .lf))))) z279 (.nd (.nd (.nd (.nd (.nd (.nd .lf z280 .lf) z281 .lf) z282 (.nd .lf z283 .lf)) z284 (.nd (.nd (.nd .lf z285 .lf) z286 .lf) z287 (.nd .lf z288 .lf))) z289 (.nd (.nd (.nd (.nd .lf z290 .lf) z291 .lf) z292 (.nd .lf z293 .lf)) z294 (.nd (.nd (.nd .lf z295 .lf) z296 .lf) z297 (.nd .lf z298 .lf)))) z299 (.nd (.nd (.nd (.nd (.nd .lf z300 .lf) z301 .lf) z302 (.nd .lf z303 .lf)) z304 (.nd (.nd (.nd .lf z305 .lf) z306 .lf) z307 (.nd .lf z308 .lf))) z309 (.nd (.nd (.nd (.nd .lf z310 .lf) z311 .lf) z312 (.nd .lf z313 .lf)) z314 (.nd (.nd (.nd .lf z315 .lf) z316 .lf) z317 (.nd .lf z318 .lf)))))))) z319 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z320 .lf) z321 .lf) z322 (.nd .lf z323 .lf)) z324 (.nd (.nd (.nd .lf z325 .lf) z326 .lf) z327 (.nd .lf z328 .lf))) z329 (.nd (.nd (.nd (.nd .lf z330 .lf) z331 .lf) z332 (.nd .lf z333 .lf)) z334 (.nd (.nd (.nd .lf z335 .lf) z336 .lf) z337 (.nd .lf z338 .lf)))) z339 (.nd (.nd (.nd (.nd (.nd .lf z340 .lf) z341 .lf) z342 (.nd .lf z343 .lf)) z344 (.nd (.nd (.nd .lf z345 .lf) z346 .lf) z347 (.nd .lf z348 .lf))) z349 (.nd (.nd (.nd (.nd .lf z350 .lf) z351 .lf) z352 (.nd .lf z353 .lf)) z354 (.nd (.nd (.nd .lf z355 .lf) z356 .lf) z357 (.nd .lf z358 .lf))))) z359 (.nd (.nd (.nd (.nd (.nd (.nd .lf z360 .lf) z361 .lf) z362 (.nd .lf z363 .lf)) z364 (.nd (.nd (.nd .lf z365 .lf) z366 .lf) z367 (.nd .lf z368 .lf))) z369 (.nd (.nd (.nd (.nd .lf z370 .lf) z371 .lf) z372 (.nd .lf z373 .lf)) z374 (.nd (.nd (.nd .lf z375 .lf) z376 .lf) z377 (.nd .lf z378 .lf)))) z379 (.nd (.nd (.nd (.nd (.nd .lf z380 .lf) z381 .lf) z382 (.nd .lf z383 .lf)) z384 (.nd (.nd (.nd .lf z385 .lf) z386 .lf) z387 (.nd .lf z388 .lf))) z389 (.nd (.nd (.nd (.nd .lf z390 .lf) z391 .lf) z392 (.nd .lf z393 .lf)) z394 (.nd (.nd (.nd .lf z395 .lf) z396 .lf) z397 (.nd .lf z398 .lf)))))) z399 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z400 .lf) z401 .lf) z402 (.nd .lf z403 .lf)) z404 (.nd (.nd (.nd .lf z405 .lf) z406 .lf) z407 (.nd .lf z408 .lf))) z409 (.nd (.nd (.nd (.nd .lf z410 .lf) z411 .lf) z412 (.nd .lf z413 .lf)) z414 (.nd (.nd (.nd .lf z415 .lf) z416 .lf) z417 (.nd .lf z418 .lf)))) z419 (.nd (.nd (.nd (.nd (.nd .lf z420 .lf) z421 .lf) z422 (.nd .lf z423 .lf)) z424 (.nd (.nd (.nd .lf z425 .lf) z426 .lf) z427 (.nd .lf z428 .lf))) z429 (.nd (.nd (.nd (.nd .lf z430 .lf) z431 .lf) z432 (.nd .lf z433 .lf)) z434 (.nd (.nd (.nd .lf z435 .lf) z436 .lf) z437 (.nd .lf z438 .lf))))) z439 (.nd (.nd (.nd (.nd (.nd (.nd .lf z440 .lf) z441 .lf) z442 (.nd .lf z443 .lf)) z444 (.nd (.nd (.nd .lf z445 .lf) z446 .lf) z447 (.nd .lf z448 .lf))) z449 (.nd (.nd (.nd (.nd .lf z450 .lf) z451 .lf) z452 (.nd .lf z453 .lf)) z454 (.nd (.nd (.nd .lf z455 .lf) z456 .lf) z457 (.nd .lf z458 .lf)))) z459 (.nd (.nd (.nd (.nd (.nd .lf z460 .lf) z461 .lf) z462 (.nd .lf z463 .lf)) z464 (.nd (.nd (.nd .lf z465 .lf) z466 .lf) z467 (.nd .lf z468 .lf))) z469 (.nd (.nd (.nd (.nd .lf z470 .lf) z471 .lf) z472 (.nd .lf z473 .lf)) z474 (.nd (.nd (.nd .lf z475 .lf) z476 .lf) z477 (.nd .lf z478 .lf))))))) z479 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z480 .lf) z481 .lf) z482 (.nd .lf z483 .lf)) z484 (.nd (.nd (.nd .lf z485 .lf) z486 .lf) z487 (.nd .lf z488 .lf))) z489 (.nd (.nd (.nd (.nd .lf z490 .lf) z491 .lf) z492 (.nd .lf z493 .lf)) z494 (.nd (.nd (.nd .lf z495 .lf) z496 .lf) z497 (.nd .lf z498 .lf)))) z499 (.nd (.nd (.nd (.nd (.nd .lf z500 .lf) z501 .lf) z502 (.nd .lf z503 .lf)) z504 (.nd (.nd (.nd .lf z505 .lf) z506 .lf) z507 (.nd .lf z508 .lf))) z509 (.nd (.nd (.nd (.nd .lf z510 .lf) z511 .lf) z512 (.nd .lf z513 .lf)) z514 (.nd (.nd (.nd .lf z515 .lf) z516 .lf) z517 (.nd .lf z518 .lf))))) z519 (.nd (.nd (.nd (.nd (.nd (.nd .lf z520 .lf) z521 .lf) z522 (.nd .lf z523 .lf)) z524 (.nd (.nd (.nd .lf z525 .lf) z526 .lf) z527 (.nd .lf z528 .lf))) z529 (.nd (.nd (.nd (.nd .lf z530 .lf) z531 .lf) z532 (.nd .lf z533 .lf)) z534 (.nd (.nd (.nd .lf z535 .lf) z536 .lf) z537 (.nd .lf z538 .lf)))) z539 (.nd (.nd (.nd (.nd (.nd .lf z540 .lf) z541 .lf) z542 (.nd .lf z543 .lf)) z544 (.nd (.nd (.nd .lf z545 .lf) z546 .lf) z547 (.nd .lf z548 .lf))) z549 (.nd (.nd (.nd (.nd .lf z550 .lf) z551 .lf) z552 (.nd .lf z553 .lf)) z554 (.nd (.nd (.nd .lf z555 .lf) z556 .lf) z557 (.nd .lf z558 .lf)))))) z559 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z560 .lf) z561 .lf) z562 (.nd .lf z563 .lf)) z564 (.nd (.nd (.nd .lf z565 .lf) z566 .lf) z567 (.nd .lf z568 .lf))) z569 (.nd (.nd (.nd (.nd .lf z570 .lf) z571 .lf) z572 (.nd .lf z573 .lf)) z574 (.nd (.nd (.nd .lf z575 .lf) z576 .lf) z577 (.nd .lf z578 .lf)))) z579 (.nd (.nd (.nd (.nd (.nd .lf z580 .lf) z581 .lf) z582 (.nd .lf z583 .lf)) z584 (.nd (.nd (.nd .lf z585 .lf) z586 .lf) z587 (.nd .lf z588 .lf))) z589 (.nd (.nd (.nd (.nd .lf z590 .lf) z591 .lf) z592 (.nd .lf z593 .lf)) z594 (.nd (.nd (.nd .lf z595 .lf) z596 .lf) z597 (.nd .lf z598 .lf))))) z599 (.nd (.nd (.nd (.nd (.nd (.nd .lf z600 .lf) z601 .lf) z602 (.nd .lf z603 .lf)) z604 (.nd (.nd (.nd .lf z605 .lf) z606 .lf) z607 (.nd .lf z608 .lf))) z609 (.nd (.nd (.nd (.nd .lf z610 .lf) z611 .lf) z612 (.nd .lf z613 .lf)) z614 (.nd (.nd (.nd .lf z615 .lf) z616 .lf) z617 (.nd .lf z618 .lf)))) z619 (.nd (.nd (.nd (.nd (.nd .lf z620 .lf) z621 .lf) z622 (.nd .lf z623 .lf)) z624 (.nd (.nd (.nd .lf z625 .lf) z626 .lf) z627 (.nd .lf z628 .lf))) z629 (.nd (.nd (.nd (.nd .lf z630 .lf) z631 .lf) z632 (.nd .lf z633 .lf)) z634 (.nd (.nd .lf z635 .lf) z636 (.nd .lf z637 .lf))))))))) z638 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z639 .lf) z640 .lf) z641 (.nd .lf z642 .lf)) z643 (.nd (.nd (.nd .lf z644 .lf) z645 .lf) z646 (.nd .lf z647 .lf))) z648 (.nd (.nd (.nd (.nd .lf z649 .lf) z650 .lf) z651 (.nd .lf z652 .lf)) z653 (.nd (.nd (.nd .lf z654 .lf) z655 .lf) z656 (.nd .lf z657 .lf)))) z658 (.nd (.nd (.nd (.nd (.nd .lf z659 .lf) z660 .lf) z661 (.nd .lf z662 .lf)) z663 (.nd (.nd (.nd .lf z664 .lf) z665 .lf) z666 (.nd .lf z667 .lf))) z668 (.nd (.nd (.nd (.nd .lf z669 .lf) z670 .lf) z671 (.nd .lf z672 .lf)) z673 (.nd (.nd (.nd .lf z674 .lf) z675 .lf) z676 (.nd .lf z677 .lf))))) z678 (.nd (.nd (.nd (.nd (.nd (.nd .lf z679 .lf) z680 .lf) z681 (.nd .lf z682 .lf)) z683 (.nd (.nd (.nd .lf z684 .lf) z685 .lf) z686 (.nd .lf z687 .lf))) z688 (.nd (.nd (.nd (.nd .lf z689 .lf) z690 .lf) z691 (.nd .lf z692 .lf)) z693 (.nd (.nd (.nd .lf z694 .lf) z695 .lf) z696 (.nd .lf z697 .lf)))) z698 (.nd (.nd (.nd (.nd (.nd .lf z699 .lf) z700 .lf) z701 (.nd .lf z702 .lf)) z703 (.nd (.nd (.nd .lf z704 .lf) z705 .lf) z706 (.nd .lf z707 .lf))) z708 (.nd (.nd (.nd (.nd .lf z709 .lf) z710 .lf) z711 (.nd .lf z712 .lf)) z713 (.nd (.nd (.nd .lf z714 .lf) z715 .lf) z716 (.nd .lf z717 .lf)))))) z718 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z719 .lf) z720 .lf) z721 (.nd .lf z722 .lf)) z723 (.nd (.nd (.nd .lf z724 .lf) z725 .lf) z726 (.nd .lf z727 .lf))) z728 (.nd (.nd (.nd (.nd .lf z729 .lf) z730 .lf) z731 (.nd .lf z732 .lf)) z733 (.nd (.nd (.nd .lf z734 .lf) z735 .lf) z736 (.nd .lf z737 .lf)))) z738 (.nd (.nd (.nd (.nd (.nd .lf z739 .lf) z740 .lf) z741 (.nd .lf z742 .lf)) z743 (.nd (.nd (.nd .lf z744 .lf) z745 .lf) z746 (.nd .lf z747 .lf))) z748 (.nd (.nd (.nd (.nd .lf z749 .lf) z750 .lf) z751 (.nd .lf z752 .lf)) z753 (.nd (.nd (.nd .lf z754 .lf) z755 .lf) z756 (.nd .lf z757 .lf))))) z758 (.nd (.nd (.nd (.nd (.nd (.nd .lf z759 .lf) z760 .lf) z761 (.nd .lf z762 .lf)) z763 (.nd (.nd (.nd .lf z764 .lf) z765 .lf) z766 (.nd .lf z767 .lf))) z768 (.nd (.nd (.nd (.nd .lf z769 .lf) z770 .lf) z771 (.nd .lf z772 .lf)) z773 (.nd (.nd (.nd .lf z774 .lf) z775 .lf) z776 (.nd .lf z777 .lf)))) z778 (.nd (.nd (.nd (.nd (.nd .lf z779 .lf) z780 .lf) z781 (.nd .lf z782 .lf)) z783 (.nd (.nd (.nd .lf z784 .lf) z785 .lf) z786 (.nd .lf z787 .lf))) z788 (.nd (.nd (.nd (.nd .lf z789 .lf) z790 .lf) z791 (.nd .lf z792 .lf)) z793 (.nd (.nd (.nd .lf z794 .lf) z795 .lf) z796 (.nd .lf z797 .lf))))))) z798 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z799 .lf) z800 .lf) z801 (.nd .lf z802 .lf)) z803 (.nd (.nd (.nd .lf z804 .lf) z805 .lf) z806 (.nd .lf z807 .lf))) z808 (.nd (.nd (.nd (.nd .lf z809 .lf) z810 .lf) z811 (.nd .lf z812 .lf)) z813 (.nd (.nd (.nd .lf z814 .lf) z815 .lf) z816 (.nd .lf z817 .lf)))) z818 (.nd (.nd (.nd (.nd (.nd .lf z819 .lf) z820 .lf) z821 (.nd .lf z822 .lf)) z823 (.nd (.nd (.nd .lf z824 .lf) z825 .lf) z826 (.nd .lf z827 .lf))) z828 (.nd (.nd (.nd (.nd .lf z829 .lf) z830 .lf) z831 (.nd .lf z832 .lf)) z833 (.nd (.nd (.nd .lf z834 .lf) z835 .lf) z836 (.nd .lf z837 .lf))))) z838 (.nd (.nd (.nd (.nd (.nd (.nd .lf z839 .lf) z840 .lf) z841 (.nd .lf z842 .lf)) z843 (.nd (.nd (.nd .lf z844 .lf) z845 .lf) z846 (.nd .lf z847 .lf))) z848 (.nd (.nd (.nd (.nd .lf z849 .lf) z850 .lf) z851 (.nd .lf z852 .lf)) z853 (.nd (.nd (.nd .lf z854 .lf) z855 .lf) z856 (.nd .lf z857 .lf)))) z858 (.nd (.nd (.nd (.nd (.nd .lf z859 .lf) z860 .lf) z861 (.nd .lf z862 .lf)) z863 (.nd (.nd (.nd .lf z864 .lf) z865 .lf) z866 (.nd .lf z867 .lf))) z868 (.nd (.nd (.nd (.nd .lf z869 .lf) z870 .lf) z871 (.nd .lf z872 .lf)) z873 (.nd (.nd (.nd .lf z874 .lf) z875 .lf) z876 (.nd .lf z877 .lf)))))) z878 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z879 .lf) z880 .lf) z881 (.nd .lf z882 .lf)) z883 (.nd (.nd (.nd .lf z884 .lf) z885 .lf) z886 (.nd .lf z887 .lf))) z888 (.nd (.nd (.nd (.nd .lf z889 .lf) z890 .lf) z891 (.nd .lf z892 .lf)) z893 (.nd (.nd (.nd .lf z894 .lf) z895 .lf) z896 (.nd .lf z897 .lf)))) z898 (.nd (.nd (.nd (.nd (.nd .lf z899 .lf) z900 .lf) z901 (.nd .lf z902 .lf)) z903 (.nd (.nd (.nd .lf z904 .lf) z905 .lf) z906 (.nd .lf z907 .lf))) z908 (.nd (.nd (.nd (.nd .lf z909 .lf) z910 .lf) z911 (.nd .lf z912 .lf)) z913 (.nd (.nd (.nd .lf z914 .lf) z915 .lf) z916 (.nd .lf z917 .lf))))) z918 (.nd (.nd (.nd (.nd (.nd (.nd .lf z919 .lf) z920 .lf) z921 (.nd .lf z922 .lf)) z923 (.nd (.nd (.nd .lf z924 .lf) z925 .lf) z926 (.nd .lf z927 .lf))) z928 (.nd (.nd (.nd (.nd .lf z929 .lf) z930 .lf) z931 (.nd .lf z932 .lf)) z933 (.nd (.nd (.nd .lf z934 .lf) z935 .lf) z936 (.nd .lf z937 .lf)))) z938 (.nd (.nd (.nd (.nd (.nd .lf z939 .lf) z940 .lf) z941 (.nd .lf z942 .lf)) z943 (.nd (.nd (.nd .lf z944 .lf) z945 .lf) z946 (.nd .lf z947 .lf))) z948 (.nd (.nd (.nd (.nd .lf z949 .lf) z950 .lf) z951 (.nd .lf z952 .lf)) z953 (.nd (.nd (.nd .lf z954 .lf) z955 .lf) z956 (.nd .lf z957 .lf)))))))) z958 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z959 .lf) z960 .lf) z961 (.nd .lf z962 .lf)) z963 (.nd (.nd (.nd .lf z964 .lf) z965 .lf) z966 (.nd .lf z967 .lf))) z968 (.nd (.nd (.nd (.nd .lf z969 .lf) z970 .lf) z971 (.nd .lf z972 .lf)) z973 (.nd (.nd (.nd .lf z974 .lf) z975 .lf) z976 (.nd .lf z977 .lf)))) z978 (.nd (.nd (.nd (.nd (.nd .lf z979 .lf) z980 .lf) z981 (.nd .lf z982 .lf)) z983 (.nd (.nd (.nd .lf z984 .lf) z985 .lf) z986 (.nd .lf z987 .lf))) z988 (.nd (.nd (.nd (.nd .lf z989 .lf) z990 .lf) z991 (.nd .lf z992 .lf)) z993 (.nd (.nd (.nd .lf z994 .lf) z995 .lf) z996 (.nd .lf z997 .lf))))) z998 (.nd (.nd (.nd (.nd (.nd (.nd .lf z999 .lf) z1000 .lf) z1001 (.nd .lf z1002 .lf)) z1003 (.nd (.nd (.nd .lf z1004 .lf) z1005 .lf) z1006 (.nd .lf z1007 .lf))) z1008 (.nd (.nd (.nd (.nd .lf z1009 .lf) z1010 .lf) z1011 (.nd .lf z1012 .lf)) z1013 (.nd (.nd (.nd .lf z1014 .lf) z1015 .lf) z1016 (.nd .lf z1017 .lf)))) z1018 (.nd (.nd (.nd (.nd (.nd .lf z1019 .lf) z1020 .lf) z1021 (.nd .lf z1022 .lf)) z1023 (.nd (.nd (.nd .lf z1024 .lf) z1025 .lf) z1026 (.nd .lf z1027 .lf))) z1028 (.nd (.nd (.nd (.nd .lf z1029 .lf) z1030 .lf) z1031 (.nd .lf z1032 .lf)) z1033 (.nd (.nd (.nd .lf z1034 .lf) z1035 .lf) z1036 (.nd .lf z1037 .lf)))))) z1038 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1039 .lf) z1040 .lf) z1041 (.nd .lf z1042 .lf)) z1043 (.nd (.nd (.nd .lf z1044 .lf) z1045 .lf) z1046 (.nd .lf z1047 .lf))) z1048 (.nd (.nd (.nd (.nd .lf z1049 .lf) z1050 .lf) z1051 (.nd .lf z1052 .lf)) z1053 (.nd (.nd (.nd .lf z1054 .lf) z1055 .lf) z1056 (.nd .lf z1057 .lf)))) z1058 (.nd (.nd (.nd (.nd (.nd .lf z1059 .lf) z1060 .lf) z1061 (.nd .lf z1062 .lf)) z1063 (.nd (.nd (.nd .lf z1064 .lf) z1065 .lf) z1066 (.nd .lf z1067 .lf))) z1068 (.nd (.nd (.nd (.nd .lf z1069 .lf) z1070 .lf) z1071 (.nd .lf z1072 .lf)) z1073 (.nd (.nd (.nd .lf z1074 .lf) z1075 .lf) z1076 (.nd .lf z1077 .lf))))) z1078 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1079 .lf) z1080 .lf) z1081 (.nd .lf z1082 .lf)) z1083 (.nd (.nd (.nd .lf z1084 .lf) z1085 .lf) z1086 (.nd .lf z1087 .lf))) z1088 (.nd (.nd (.nd (.nd .lf z1089 .lf) z1090 .lf) z1091 (.nd .lf z1092 .lf)) z1093 (.nd (.nd (.nd .lf z1094 .lf) z1095 .lf) z1096 (.nd .lf z1097 .lf)))) z1098 (.nd (.nd (.nd (.nd (.nd .lf z1099 .lf) z1100 .lf) z1101 (.nd .lf z1102 .lf)) z1103 (.nd (.nd (.nd .lf z1104 .lf) z1105 .lf) z1106 (.nd .lf z1107 .lf))) z1108 (.nd (.nd (.nd (.nd .lf z1109 .lf) z1110 .lf) z1111 (.nd .lf z1112 .lf)) z1113 (.nd (.nd (.nd .lf z1114 .lf) z1115 .lf) z1116 (.nd .lf z1117 .lf))))))) z1118 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1119 .lf) z1120 .lf) z1121 (.nd .lf z1122 .lf)) z1123 (.nd (.nd (.nd .lf z1124 .lf) z1125 .lf) z1126 (.nd .lf z1127 .lf))) z1128 (.nd (.nd (.nd (.nd .lf z1129 .lf) z1130 .lf) z1131 (.nd .lf z1132 .lf)) z1133 (.nd (.nd (.nd .lf z1134 .lf) z1135 .lf) z1136 (.nd .lf z1137 .lf)))) z1138 (.nd (.nd (.nd (.nd (.nd .lf z1139 .lf) z1140 .lf) z1141 (.nd .lf z1142 .lf)) z1143 (.nd (.nd (.nd .lf z1144 .lf) z1145 .lf) z1146 (.nd .lf z1147 .lf))) z1148 (.nd (.nd (.nd (.nd .lf z1149 .lf) z1150 .lf) z1151 (.nd .lf z1152 .lf)) z1153 (.nd (.nd (.nd .lf z1154 .lf) z1155 .lf) z1156 (.nd .lf z1157 .lf))))) z1158 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1159 .lf) z1160 .lf) z1161 (.nd .lf z1162 .lf)) z1163 (.nd (.nd (.nd .lf z1164 .lf) z1165 .lf) z1166 (.nd .lf z1167 .lf))) z1168 (.nd (.nd (.nd (.nd .lf z1169 .lf) z1170 .lf) z1171 (.nd .lf z1172 .lf)) z1173 (.nd (.nd (.nd .lf z1174 .lf) z1175 .lf) z1176 (.nd .lf z1177 .lf)))) z1178 (.nd (.nd (.nd (.nd (.nd .lf z1179 .lf) z1180 .lf) z1181 (.nd .lf z1182 .lf)) z1183 (.nd (.nd (.nd .lf z1184 .lf) z1185 .lf) z1186 (.nd .lf z1187 .lf))) z1188 (.nd (.nd (.nd (.nd .lf z1189 .lf) z1190 .lf) z1191 (.nd .lf z1192 .lf)) z1193 (.nd (.nd (.nd .lf z1194 .lf) z1195 .lf) z1196 (.nd .lf z1197 .lf)))))) z1198 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1199 .lf) z1200 .lf) z1201 (.nd .lf z1202 .lf)) z1203 (.nd (.nd (.nd .lf z1204 .lf) z1205 .lf) z1206 (.nd .lf z1207 .lf))) z1208 (.nd (.nd (.nd (.nd .lf z1209 .lf) z1210 .lf) z1211 (.nd .lf z1212 .lf)) z1213 (.nd (.nd (.nd .lf z1214 .lf) z1215 .lf) z1216 (.nd .lf z1217 .lf)))) z1218 (.nd (.nd (.nd (.nd (.nd .lf z1219 .lf) z1220 .lf) z1221 (.nd .lf z1222 .lf)) z1223 (.nd (.nd (.nd .lf z1224 .lf) z1225 .lf) z1226 (.nd .lf z1227 .lf))) z1228 (.nd (.nd (.nd (.nd .lf z1229 .lf) z1230 .lf) z1231 (.nd .lf z1232 .lf)) z1233 (.nd (.nd (.nd .lf z1234 .lf) z1235 .lf) z1236 (.nd .lf z1237 .lf))))) z1238 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1239 .lf) z1240 .lf) z1241 (.nd .lf z1242 .lf)) z1243 (.nd (.nd (.nd .lf z1244 .lf) z1245 .lf) z1246 (.nd .lf z1247 .lf))) z1248 (.nd (.nd (.nd (.nd .lf z1249 .lf) z1250 .lf) z1251 (.nd .lf z1252 .lf)) z1253 (.nd (.nd (.nd .lf z1254 .lf) z1255 .lf) z1256 (.nd .lf z1257 .lf)))) z1258 (.nd (.nd (.nd (.nd (.nd .lf z1259 .lf) z1260 .lf) z1261 (.nd .lf z1262 .lf)) z1263 (.nd (.nd (.nd .lf z1264 .lf) z1265 .lf) z1266 (.nd .lf z1267 .lf))) z1268 (.nd (.nd (.nd (.nd .lf z1269 .lf) z1270 .lf) z1271 (.nd .lf z1272 .lf)) z1273 (.nd (.nd .lf z1274 .lf) z1275 (.nd .lf z1276 .lf)))))))))) z1277 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1278 .lf) z1279 .lf) z1280 (.nd .lf z1281 .lf)) z1282 (.nd (.nd (.nd .lf z1283 .lf) z1284 .lf) z1285 (.nd .lf z1286 .lf))) z1287 (.nd (.nd (.nd (.nd .lf z1288 .lf) z1289 .lf) z1290 (.nd .lf z1291 .lf)) z1292 (.nd (.nd (.nd .lf z1293 .lf) z1294 .lf) z1295 (.nd .lf z1296 .lf)))) z1297 (.nd (.nd (.nd (.nd (.nd .lf z1298 .lf) z1299 .lf) z1300 (.nd .lf z1301 .lf)) z1302 (.nd (.nd (.nd .lf z1303 .lf) z1304 .lf) z1305 (.nd .lf z1306 .lf))) z1307 (.nd (.nd (.nd (.nd .lf z1308 .lf) z1309 .lf) z1310 (.nd .lf z1311 .lf)) z1312 (.nd (.nd (.nd .lf z1313 .lf) z1314 .lf) z1315 (.nd .lf z1316 .lf))))) z1317 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1318 .lf) z1319 .lf) z1320 (.nd .lf z1321 .lf)) z1322 (.nd (.nd (.nd .lf z1323 .lf) z1324 .lf) z1325 (.nd .lf z1326 .lf))) z1327 (.nd (.nd (.nd (.nd .lf z1328 .lf) z1329 .lf) z1330 (.nd .lf z1331 .lf)) z1332 (.nd (.nd (.nd .lf z1333 .lf) z1334 .lf) z1335 (.nd .lf z1336 .lf)))) z1337 (.nd (.nd (.nd (.nd (.nd .lf z1338 .lf) z1339 .lf) z1340 (.nd .lf z1341 .lf)) z1342 (.nd (.nd (.nd .lf z1343 .lf) z1344 .lf) z1345 (.nd .lf z1346 .lf))) z1347 (.nd (.nd (.nd (.nd .lf z1348 .lf) z1349 .lf) z1350 (.nd .lf z1351 .lf)) z1352 (.nd (.nd (.nd .lf z1353 .lf) z1354 .lf) z1355 (.nd .lf z1356 .lf)))))) z1357 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1358 .lf) z1359 .lf) z1360 (.nd .lf z1361 .lf)) z1362 (.nd (.nd (.nd .lf z1363 .lf) z1364 .lf) z1365 (.nd .lf z1366 .lf))) z1367 (.nd (.nd (.nd (.nd .lf z1368 .lf) z1369 .lf) z1370 (.nd .lf z1371 .lf)) z1372 (.nd (.nd (.nd .lf z1373 .lf) z1374 .lf) z1375 (.nd .lf z1376 .lf)))) z1377 (.nd (.nd (.nd (.nd (.nd .lf z1378 .lf) z1379 .lf) z1380 (.nd .lf z1381 .lf)) z1382 (.nd (.nd (.nd .lf z1383 .lf) z1384 .lf) z1385 (.nd .lf z1386 .lf))) z1387 (.nd (.nd (.nd (.nd .lf z1388 .lf) z1389 .lf) z1390 (.nd .lf z1391 .lf)) z1392 (.nd (.nd (.nd .lf z1393 .lf) z1394 .lf) z1395 (.nd .lf z1396 .lf))))) z1397 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1398 .lf) z1399 .lf) z1400 (.nd .lf z1401 .lf)) z1402 (.nd (.nd (.nd .lf z1403 .lf) z1404 .lf) z1405 (.nd .lf z1406 .lf))) z1407 (.nd (.nd (.nd (.nd .lf z1408 .lf) z1409 .lf) z1410 (.nd .lf z1411 .lf)) z1412 (.nd (.nd (.nd .lf z1413 .lf) z1414 .lf) z1415 (.nd .lf z1416 .lf)))) z1417 (.nd (.nd (.nd (.nd (.nd .lf z1418 .lf) z1419 .lf) z1420 (.nd .lf z1421 .lf)) z1422 (.nd (.nd (.nd .lf z1423 .lf) z1424 .lf) z1425 (.nd .lf z1426 .lf))) z1427 (.nd (.nd (.nd (.nd .lf z1428 .lf) z1429 .lf) z1430 (.nd .lf z1431 .lf)) z1432 (.nd (.nd (.nd .lf z1433 .lf) z1434 .lf) z1435 (.nd .lf z1436 .lf))))))) z1437 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1438 .lf) z1439 .lf) z1440 (.nd .lf z1441 .lf)) z1442 (.nd (.nd (.nd .lf z1443 .lf) z1444 .lf) z1445 (.nd .lf z1446 .lf))) z1447 (.nd (.nd (.nd (.nd .lf z1448 .lf) z1449 .lf) z1450 (.nd .lf z1451 .lf)) z1452 (.nd (.nd (.nd .lf z1453 .lf) z1454 .lf) z1455 (.nd .lf z1456 .lf)))) z1457 (.nd (.nd (.nd (.nd (.nd .lf z1458 .lf) z1459 .lf) z1460 (.nd .lf z1461 .lf)) z1462 (.nd (.nd (.nd .lf z1463 .lf) z1464 .lf) z1465 (.nd .lf z1466 .lf))) z1467 (.nd (.nd (.nd (.nd .lf z1468 .lf) z1469 .lf) z1470 (.nd .lf z1471 .lf)) z1472 (.nd (.nd (.nd .lf z1473 .lf) z1474 .lf) z1475 (.nd .lf z1476 .lf))))) z1477 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1478 .lf) z1479 .lf) z1480 (.nd .lf z1481 .lf)) z1482 (.nd (.nd (.nd .lf z1483 .lf) z1484 .lf) z1485 (.nd .lf z1486 .lf))) z1487 (.nd (.nd (.nd (.nd .lf z1488 .lf) z1489 .lf) z1490 (.nd .lf z1491 .lf)) z1492 (.nd (.nd (.nd .lf z1493 .lf) z1494 .lf) z1495 (.nd .lf z1496 .lf)))) z1497 (.nd (.nd (.nd (.nd (.nd .lf z1498 .lf) z1499 .lf) z1500 (.nd .lf z1501 .lf)) z1502 (.nd (.nd (.nd .lf z1503 .lf) z1504 .lf) z1505 (.nd .lf z1506 .lf))) z1507 (.nd (.nd (.nd (.nd .lf z1508 .lf) z1509 .lf) z1510 (.nd .lf z1511 .lf)) z1512 (.nd (.nd (.nd .lf z1513 .lf) z1514 .lf) z1515 (.nd .lf z1516 .lf)))))) z1517 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1518 .lf) z1519 .lf) z1520 (.nd .lf z1521 .lf)) z1522 (.nd (.nd (.nd .lf z1523 .lf) z1524 .lf) z1525 (.nd .lf z1526 .lf))) z1527 (.nd (.nd (.nd (.nd .lf z1528 .lf) z1529 .lf) z1530 (.nd .lf z1531 .lf)) z1532 (.nd (.nd (.nd .lf z1533 .lf) z1534 .lf) z1535 (.nd .lf z1536 .lf)))) z1537 (.nd (.nd (.nd (.nd (.nd .lf z1538 .lf) z1539 .lf) z1540 (.nd .lf z1541 .lf)) z1542 (.nd (.nd (.nd .lf z1543 .lf) z1544 .lf) z1545 (.nd .lf z1546 .lf))) z1547 (.nd (.nd (.nd (.nd .lf z1548 .lf) z1549 .lf) z1550 (.nd .lf z1551 .lf)) z1552 (.nd (.nd (.nd .lf z1553 .lf) z1554 .lf) z1555 (.nd .lf z1556 .lf))))) z1557 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1558 .lf) z1559 .lf) z1560 (.nd .lf z1561 .lf)) z1562 (.nd (.nd (.nd .lf z1563 .lf) z1564 .lf) z1565 (.nd .lf z1566 .lf))) z1567 (.nd (.nd (.nd (.nd .lf z1568 .lf) z1569 .lf) z1570 (.nd .lf z1571 .lf)) z1572 (.nd (.nd (.nd .lf z1573 .lf) z1574 .lf) z1575 (.nd .lf z1576 .lf)))) z1577 (.nd (.nd (.nd (.nd (.nd .lf z1578 .lf) z1579 .lf) z1580 (.nd .lf z1581 .lf)) z1582 (.nd (.nd (.nd .lf z1583 .lf) z1584 .lf) z1585 (.nd .lf z1586 .lf))) z1587 (.nd (.nd (.nd (.nd .lf z1588 .lf) z1589 .lf) z1590 (.nd .lf z1591 .lf)) z1592 (.nd (.nd (.nd .lf z1593 .lf) z1594 .lf) z1595 (.nd .lf z1596 .lf)))))))) z1597 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1598 .lf) z1599 .lf) z1600 (.nd .lf z1601 .lf)) z1602 (.nd (.nd (.nd .lf z1603 .lf) z1604 .lf) z1605 (.nd .lf z1606 .lf))) z1607 (.nd (.nd (.nd (.nd .lf z1608 .lf) z1609 .lf) z1610 (.nd .lf z1611 .lf)) z1612 (.nd (.nd (.nd .lf z1613 .lf) z1614 .lf) z1615 (.nd .lf z1616 .lf)))) z1617 (.nd (.nd (.nd (.nd (.nd .lf z1618 .lf) z1619 .lf) z1620 (.nd .lf z1621 .lf)) z1622 (.nd (.nd (.nd .lf z1623 .lf) z1624 .lf) z1625 (.nd .lf z1626 .lf))) z1627 (.nd (.nd (.nd (.nd .lf z1628 .lf) z1629 .lf) z1630 (.nd .lf z1631 .lf)) z1632 (.nd (.nd (.nd .lf z1633 .lf) z1634 .lf) z1635 (.nd .lf z1636 .lf))))) z1637 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1638 .lf) z1639 .lf) z1640 (.nd .lf z1641 .lf)) z1642 (.nd (.nd (.nd .lf z1643 .lf) z1644 .lf) z1645 (.nd .lf z1646 .lf))) z1647 (.nd (.nd (.nd (.nd .lf z1648 .lf) z1649 .lf) z1650 (.nd .lf z1651 .lf)) z1652 (.nd (.nd (.nd .lf z1653 .lf) z1654 .lf) z1655 (.nd .lf z1656 .lf)))) z1657 (.nd (.nd (.nd (.nd (.nd .lf z1658 .lf) z1659 .lf) z1660 (.nd .lf z1661 .lf)) z1662 (.nd (.nd (.nd .lf z1663 .lf) z1664 .lf) z1665 (.nd .lf z1666 .lf))) z1667 (.nd (.nd (.nd (.nd .lf z1668 .lf) z1669 .lf) z1670 (.nd .lf z1671 .lf)) z1672 (.nd (.nd (.nd .lf z1673 .lf) z1674 .lf) z1675 (.nd .lf z1676 .lf)))))) z1677 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1678 .lf) z1679 .lf) z1680 (.nd .lf z1681 .lf)) z1682 (.nd (.nd (.nd .lf z1683 .lf) z1684 .lf) z1685 (.nd .lf z1686 .lf))) z1687 (.nd (.nd (.nd (.nd .lf z1688 .lf) z1689 .lf) z1690 (.nd .lf z1691 .lf)) z1692 (.nd (.nd (.nd .lf z1693 .lf) z1694 .lf) z1695 (.nd .lf z1696 .lf)))) z1697 (.nd (.nd (.nd (.nd (.nd .lf z1698 .lf) z1699 .lf) z1700 (.nd .lf z1701 .lf)) z1702 (.nd (.nd (.nd .lf z1703 .lf) z1704 .lf) z1705 (.nd .lf z1706 .lf))) z1707 (.nd (.nd (.nd (.nd .lf z1708 .lf) z1709 .lf) z1710 (.nd .lf z1711 .lf)) z1712 (.nd (.nd (.nd .lf z1713 .lf) z1714 .lf) z1715 (.nd .lf z1716 .lf))))) z1717 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1718 .lf) z1719 .lf) z1720 (.nd .lf z1721 .lf)) z1722 (.nd (.nd (.nd .lf z1723 .lf) z1724 .lf) z1725 (.nd .lf z1726 .lf))) z1727 (.nd (.nd (.nd (.nd .lf z1728 .lf) z1729 .lf) z1730 (.nd .lf z1731 .lf)) z1732 (.nd (.nd (.nd .lf z1733 .lf) z1734 .lf) z1735 (.nd .lf z1736 .lf)))) z1737 (.nd (.nd (.nd (.nd (.nd .lf z1738 .lf) z1739 .lf) z1740 (.nd .lf z1741 .lf)) z1742 (.nd (.nd (.nd .lf z1743 .lf) z1744 .lf) z1745 (.nd .lf z1746 .lf))) z1747 (.nd (.nd (.nd (.nd .lf z1748 .lf) z1749 .lf) z1750 (.nd .lf z1751 .lf)) z1752 (.nd (.nd (.nd .lf z1753 .lf) z1754 .lf) z1755 (.nd .lf z1756 .lf))))))) z1757 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1758 .lf) z1759 .lf) z1760 (.nd .lf z1761 .lf)) z1762 (.nd (.nd (.nd .lf z1763 .lf) z1764 .lf) z1765 (.nd .lf z1766 .lf))) z1767 (.nd (.nd (.nd (.nd .lf z1768 .lf) z1769 .lf) z1770 (.nd .lf z1771 .lf)) z1772 (.nd (.nd (.nd .lf z1773 .lf) z1774 .lf) z1775 (.nd .lf z1776 .lf)))) z1777 (.nd (.nd (.nd (.nd (.nd .lf z1778 .lf) z1779 .lf) z1780 (.nd .lf z1781 .lf)) z1782 (.nd (.nd (.nd .lf z1783 .lf) z1784 .lf) z1785 (.nd .lf z1786 .lf))) z1787 (.nd (.nd (.nd (.nd .lf z1788 .lf) z1789 .lf) z1790 (.nd .lf z1791 .lf)) z1792 (.nd (.nd (.nd .lf z1793 .lf) z1794 .lf) z1795 (.nd .lf z1796 .lf))))) z1797 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1798 .lf) z1799 .lf) z1800 (.nd .lf z1801 .lf)) z1802 (.nd (.nd (.nd .lf z1803 .lf) z1804 .lf) z1805 (.nd .lf z1806 .lf))) z1807 (.nd (.nd (.nd (.nd .lf z1808 .lf) z1809 .lf) z1810 (.nd .lf z1811 .lf)) z1812 (.nd (.nd (.nd .lf z1813 .lf) z1814 .lf) z1815 (.nd .lf z1816 .lf)))) z1817 (.nd (.nd (.nd (.nd (.nd .lf z1818 .lf) z1819 .lf) z1820 (.nd .lf z1821 .lf)) z1822 (.nd (.nd (.nd .lf z1823 .lf) z1824 .lf) z1825 (.nd .lf z1826 .lf))) z1827 (.nd (.nd (.nd (.nd .lf z1828 .lf) z1829 .lf) z1830 (.nd .lf z1831 .lf)) z1832 (.nd (.nd (.nd .lf z1833 .lf) z1834 .lf) z1835 (.nd .lf z1836 .lf)))))) z1837 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1838 .lf) z1839 .lf) z1840 (.nd .lf z1841 .lf)) z1842 (.nd (.nd (.nd .lf z1843 .lf) z1844 .lf) z1845 (.nd .lf z1846 .lf))) z1847 (.nd (.nd (.nd (.nd .lf z1848 .lf) z1849 .lf) z1850 (.nd .lf z1851 .lf)) z1852 (.nd (.nd (.nd .lf z1853 .lf) z1854 .lf) z1855 (.nd .lf z1856 .lf)))) z1857 (.nd (.nd (.nd (.nd (.nd .lf z1858 .lf) z1859 .lf) z1860 (.nd .lf z1861 .lf)) z1862 (.nd (.nd (.nd .lf z1863 .lf) z1864 .lf) z1865 (.nd .lf z1866 .lf))) z1867 (.nd (.nd (.nd (.nd .lf z1868 .lf) z1869 .lf) z1870 (.nd .lf z1871 .lf)) z1872 (.nd (.nd (.nd .lf z1873 .lf) z1874 .lf) z1875 (.nd .lf z1876 .lf))))) z1877 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1878 .lf) z1879 .lf) z1880 (.nd .lf z1881 .lf)) z1882 (.nd (.nd (.nd .lf z1883 .lf) z1884 .lf) z1885 (.nd .lf z1886 .lf))) z1887 (.nd (.nd (.nd (.nd .lf z1888 .lf) z1889 .lf) z1890 (.nd .lf z1891 .lf)) z1892 (.nd (.nd (.nd .lf z1893 .lf) z1894 .lf) z1895 (.nd .lf z1896 .lf)))) z1897 (.nd (.nd (.nd (.nd (.nd .lf z1898 .lf) z1899 .lf) z1900 (.nd .lf z1901 .lf)) z1902 (.nd (.nd (.nd .lf z1903 .lf) z1904 .lf) z1905 (.nd .lf z1906 .lf))) z1907 (.nd (.nd (.nd (.nd .lf z1908 .lf) z1909 .lf) z1910 (.nd .lf z1911 .lf)) z1912 (.nd (.nd .lf z1913 .lf) z1914 (.nd .lf z1915 .lf))))))))) z1916 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1917 .lf) z1918 .lf) z1919 (.nd .lf z1920 .lf)) z1921 (.nd (.nd (.nd .lf z1922 .lf) z1923 .lf) z1924 (.nd .lf z1925 .lf))) z1926 (.nd (.nd (.nd (.nd .lf z1927 .lf) z1928 .lf) z1929 (.nd .lf z1930 .lf)) z1931 (.nd (.nd (.nd .lf z1932 .lf) z1933 .lf) z1934 (.nd .lf z1935 .lf)))) z1936 (.nd (.nd (.nd (.nd (.nd .lf z1937 .lf) z1938 .lf) z1939 (.nd .lf z1940 .lf)) z1941 (.nd (.nd (.nd .lf z1942 .lf) z1943 .lf) z1944 (.nd .lf z1945 .lf))) z1946 (.nd (.nd (.nd (.nd .lf z1947 .lf) z1948 .lf) z1949 (.nd .lf z1950 .lf)) z1951 (.nd (.nd (.nd .lf z1952 .lf) z1953 .lf) z1954 (.nd .lf z1955 .lf))))) z1956 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1957 .lf) z1958 .lf) z1959 (.nd .lf z1960 .lf)) z1961 (.nd (.nd (.nd .lf z1962 .lf) z1963 .lf) z1964 (.nd .lf z1965 .lf))) z1966 (.nd (.nd (.nd (.nd .lf z1967 .lf) z1968 .lf) z1969 (.nd .lf z1970 .lf)) z1971 (.nd (.nd (.nd .lf z1972 .lf) z1973 .lf) z1974 (.nd .lf z1975 .lf)))) z1976 (.nd (.nd (.nd (.nd (.nd .lf z1977 .lf) z1978 .lf) z1979 (.nd .lf z1980 .lf)) z1981 (.nd (.nd (.nd .lf z1982 .lf) z1983 .lf) z1984 (.nd .lf z1985 .lf))) z1986 (.nd (.nd (.nd (.nd .lf z1987 .lf) z1988 .lf) z1989 (.nd .lf z1990 .lf)) z1991 (.nd (.nd (.nd .lf z1992 .lf) z1993 .lf) z1994 (.nd .lf z1995 .lf)))))) z1996 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1997 .lf) z1998 .lf) z1999 (.nd .lf z2000 .lf)) z2001 (.nd (.nd (.nd .lf z2002 .lf) z2003 .lf) z2004 (.nd .lf z2005 .lf))) z2006 (.nd (.nd (.nd (.nd .lf z2007 .lf) z2008 .lf) z2009 (.nd .lf z2010 .lf)) z2011 (.nd (.nd (.nd .lf z2012 .lf) z2013 .lf) z2014 (.nd .lf z2015 .lf)))) z2016 (.nd (.nd (.nd (.nd (.nd .lf z2017 .lf) z2018 .lf) z2019 (.nd .lf z2020 .lf)) z2021 (.nd (.nd (.nd .lf z2022 .lf) z2023 .lf) z2024 (.nd .lf z2025 .lf))) z2026 (.nd (.nd (.nd (.nd .lf z2027 .lf) z2028 .lf) z2029 (.nd .lf z2030 .lf)) z2031 (.nd (.nd (.nd .lf z2032 .lf) z2033 .lf) z2034 (.nd .lf z2035 .lf))))) z2036 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2037 .lf) z2038 .lf) z2039 (.nd .lf z2040 .lf)) z2041 (.nd (.nd (.nd .lf z2042 .lf) z2043 .lf) z2044 (.nd .lf z2045 .lf))) z2046 (.nd (.nd (.nd (.nd .lf z2047 .lf) z2048 .lf) z2049 (.nd .lf z2050 .lf)) z2051 (.nd (.nd (.nd .lf z2052 .lf) z2053 .lf) z2054 (.nd .lf z2055 .lf)))) z2056 (.nd (.nd (.nd (.nd (.nd .lf z2057 .lf) z2058 .lf) z2059 (.nd .lf z2060 .lf)) z2061 (.nd (.nd (.nd .lf z2062 .lf) z2063 .lf) z2064 (.nd .lf z2065 .lf))) z2066 (.nd (.nd (.nd (.nd .lf z2067 .lf) z2068 .lf) z2069 (.nd .lf z2070 .lf)) z2071 (.nd (.nd (.nd .lf z2072 .lf) z2073 .lf) z2074 (.nd .lf z2075 .lf))))))) z2076 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2077 .lf) z2078 .lf) z2079 (.nd .lf z2080 .lf)) z2081 (.nd (.nd (.nd .lf z2082 .lf) z2083 .lf) z2084 (.nd .lf z2085 .lf))) z2086 (.nd (.nd (.nd (.nd .lf z2087 .lf) z2088 .lf) z2089 (.nd .lf z2090 .lf)) z2091 (.nd (.nd (.nd .lf z2092 .lf) z2093 .lf) z2094 (.nd .lf z2095 .lf)))) z2096 (.nd (.nd (.nd (.nd (.nd .lf z2097 .lf) z2098 .lf) z2099 (.nd .lf z2100 .lf)) z2101 (.nd (.nd (.nd .lf z2102 .lf) z2103 .lf) z2104 (.nd .lf z2105 .lf))) z2106 (.nd (.nd (.nd (.nd .lf z2107 .lf) z2108 .lf) z2109 (.nd .lf z2110 .lf)) z2111 (.nd (.nd (.nd .lf z2112 .lf) z2113 .lf) z2114 (.nd .lf z2115 .lf))))) z2116 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2117 .lf) z2118 .lf) z2119 (.nd .lf z2120 .lf)) z2121 (.nd (.nd (.nd .lf z2122 .lf) z2123 .lf) z2124 (.nd .lf z2125 .lf))) z2126 (.nd (.nd (.nd (.nd .lf z2127 .lf) z2128 .lf) z2129 (.nd .lf z2130 .lf)) z2131 (.nd (.nd (.nd .lf z2132 .lf) z2133 .lf) z2134 (.nd .lf z2135 .lf)))) z2136 (.nd (.nd (.nd (.nd (.nd .lf z2137 .lf) z2138 .lf) z2139 (.nd .lf z2140 .lf)) z2141 (.nd (.nd (.nd .lf z2142 .lf) z2143 .lf) z2144 (.nd .lf z2145 .lf))) z2146 (.nd (.nd (.nd (.nd .lf z2147 .lf) z2148 .lf) z2149 (.nd .lf z2150 .lf)) z2151 (.nd (.nd (.nd .lf z2152 .lf) z2153 .lf) z2154 (.nd .lf z2155 .lf)))))) z2156 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2157 .lf) z2158 .lf) z2159 (.nd .lf z2160 .lf)) z2161 (.nd (.nd (.nd .lf z2162 .lf) z2163 .lf) z2164 (.nd .lf z2165 .lf))) z2166 (.nd (.nd (.nd (.nd .lf z2167 .lf) z2168 .lf) z2169 (.nd .lf z2170 .lf)) z2171 (.nd (.nd (.nd .lf z2172 .lf) z2173 .lf) z2174 (.nd .lf z2175 .lf)))) z2176 (.nd (.nd (.nd (.nd (.nd .lf z2177 .lf) z2178 .lf) z2179 (.nd .lf z2180 .lf)) z2181 (.nd (.nd (.nd .lf z2182 .lf) z2183 .lf) z2184 (.nd .lf z2185 .lf))) z2186 (.nd (.nd (.nd (.nd .lf z2187 .lf) z2188 .lf) z2189 (.nd .lf z2190 .lf)) z2191 (.nd (.nd (.nd .lf z2192 .lf) z2193 .lf) z2194 (.nd .lf z2195 .lf))))) z2196 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2197 .lf) z2198 .lf) z2199 (.nd .lf z2200 .lf)) z2201 (.nd (.nd (.nd .lf z2202 .lf) z2203 .lf) z2204 (.nd .lf z2205 .lf))) z2206 (.nd (.nd (.nd (.nd .lf z2207 .lf) z2208 .lf) z2209 (.nd .lf z2210 .lf)) z2211 (.nd (.nd (.nd .lf z2212 .lf) z2213 .lf) z2214 (.nd .lf z2215 .lf)))) z2216 (.nd (.nd (.nd (.nd (.nd .lf z2217 .lf) z2218 .lf) z2219 (.nd .lf z2220 .lf)) z2221 (.nd (.nd (.nd .lf z2222 .lf) z2223 .lf) z2224 (.nd .lf z2225 .lf))) z2226 (.nd (.nd (.nd (.nd .lf z2227 .lf) z2228 .lf) z2229 (.nd .lf z2230 .lf)) z2231 (.nd (.nd .lf z2232 .lf) z2233 (.nd .lf z2234 .lf)))))))) z2235 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2236 .lf) z2237 .lf) z2238 (.nd .lf z2239 .lf)) z2240 (.nd (.nd (.nd .lf z2241 .lf) z2242 .lf) z2243 (.nd .lf z2244 .lf))) z2245 (.nd (.nd (.nd (.nd .lf z2246 .lf) z2247 .lf) z2248 (.nd .lf z2249 .lf)) z2250 (.nd (.nd (.nd .lf z2251 .lf) z2252 .lf) z2253 (.nd .lf z2254 .lf)))) z2255 (.nd (.nd (.nd (.nd (.nd .lf z2256 .lf) z2257 .lf) z2258 (.nd .lf z2259 .lf)) z2260 (.nd (.nd (.nd .lf z2261 .lf) z2262 .lf) z2263 (.nd .lf z2264 .lf))) z2265 (.nd (.nd (.nd (.nd .lf z2266 .lf) z2267 .lf) z2268 (.nd .lf z2269 .lf)) z2270 (.nd (.nd (.nd .lf z2271 .lf) z2272 .lf) z2273 (.nd .lf z2274 .lf))))) z2275 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2276 .lf) z2277 .lf) z2278 (.nd .lf z2279 .lf)) z2280 (.nd (.nd (.nd .lf z2281 .lf) z2282 .lf) z2283 (.nd .lf z2284 .lf))) z2285 (.nd (.nd (.nd (.nd .lf z2286 .lf) z2287 .lf) z2288 (.nd .lf z2289 .lf)) z2290 (.nd (.nd (.nd .lf z2291 .lf) z2292 .lf) z2293 (.nd .lf z2294 .lf)))) z2295 (.nd (.nd (.nd (.nd (.nd .lf z2296 .lf) z2297 .lf) z2298 (.nd .lf z2299 .lf)) z2300 (.nd (.nd (.nd .lf z2301 .lf) z2302 .lf) z2303 (.nd .lf z2304 .lf))) z2305 (.nd (.nd (.nd (.nd .lf z2306 .lf) z2307 .lf) z2308 (.nd .lf z2309 .lf)) z2310 (.nd (.nd (.nd .lf z2311 .lf) z2312 .lf) z2313 (.nd .lf z2314 .lf)))))) z2315 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2316 .lf) z2317 .lf) z2318 (.nd .lf z2319 .lf)) z2320 (.nd (.nd (.nd .lf z2321 .lf) z2322 .lf) z2323 (.nd .lf z2324 .lf))) z2325 (.nd (.nd (.nd (.nd .lf z2326 .lf) z2327 .lf) z2328 (.nd .lf z2329 .lf)) z2330 (.nd (.nd (.nd .lf z2331 .lf) z2332 .lf) z2333 (.nd .lf z2334 .lf)))) z2335 (.nd (.nd (.nd (.nd (.nd .lf z2336 .lf) z2337 .lf) z2338 (.nd .lf z2339 .lf)) z2340 (.nd (.nd (.nd .lf z2341 .lf) z2342 .lf) z2343 (.nd .lf z2344 .lf))) z2345 (.nd (.nd (.nd (.nd .lf z2346 .lf) z2347 .lf) z2348 (.nd .lf z2349 .lf)) z2350 (.nd (.nd (.nd .lf z2351 .lf) z2352 .lf) z2353 (.nd .lf z2354 .lf))))) z2355 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2356 .lf) z2357 .lf) z2358 (.nd .lf z2359 .lf)) z2360 (.nd (.nd (.nd .lf z2361 .lf) z2362 .lf) z2363 (.nd .lf z2364 .lf))) z2365 (.nd (.nd (.nd (.nd .lf z2366 .lf) z2367 .lf) z2368 (.nd .lf z2369 .lf)) z2370 (.nd (.nd (.nd .lf z2371 .lf) z2372 .lf) z2373 (.nd .lf z2374 .lf)))) z2375 (.nd (.nd (.nd (.nd (.nd .lf z2376 .lf) z2377 .lf) z2378 (.nd .lf z2379 .lf)) z2380 (.nd (.nd (.nd .lf z2381 .lf) z2382 .lf) z2383 (.nd .lf z2384 .lf))) z2385 (.nd (.nd (.nd (.nd .lf z2386 .lf) z2387 .lf) z2388 (.nd .lf z2389 .lf)) z2390 (.nd (.nd (.nd .lf z2391 .lf) z2392 .lf) z2393 (.nd .lf z2394 .lf))))))) z2395 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2396 .lf) z2397 .lf) z2398 (.nd .lf z2399 .lf)) z2400 (.nd (.nd (.nd .lf z2401 .lf) z2402 .lf) z2403 (.nd .lf z2404 .lf))) z2405 (.nd (.nd (.nd (.nd .lf z2406 .lf) z2407 .lf) z2408 (.nd .lf z2409 .lf)) z2410 (.nd (.nd (.nd .lf z2411 .lf) z2412 .lf) z2413 (.nd .lf z2414 .lf)))) z2415 (.nd (.nd (.nd (.nd (.nd .lf z2416 .lf) z2417 .lf) z2418 (.nd .lf z2419 .lf)) z2420 (.nd (.nd (.nd .lf z2421 .lf) z2422 .lf) z2423 (.nd .lf z2424 .lf))) z2425 (.nd (.nd (.nd (.nd .lf z2426 .lf) z2427 .lf) z2428 (.nd .lf z2429 .lf)) z2430 (.nd (.nd (.nd .lf z2431 .lf) z2432 .lf) z2433 (.nd .lf z2434 .lf))))) z2435 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2436 .lf) z2437 .lf) z2438 (.nd .lf z2439 .lf)) z2440 (.nd (.nd (.nd .lf z2441 .lf) z2442 .lf) z2443 (.nd .lf z2444 .lf))) z2445 (.nd (.nd (.nd (.nd .lf z2446 .lf) z2447 .lf) z2448 (.nd .lf z2449 .lf)) z2450 (.nd (.nd (.nd .lf z2451 .lf) z2452 .lf) z2453 (.nd .lf z2454 .lf)))) z2455 (.nd (.nd (.nd (.nd (.nd .lf z2456 .lf) z2457 .lf) z2458 (.nd .lf z2459 .lf)) z2460 (.nd (.nd (.nd .lf z2461 .lf) z2462 .lf) z2463 (.nd .lf z2464 .lf))) z2465 (.nd (.nd (.nd (.nd .lf z2466 .lf) z2467 .lf) z2468 (.nd .lf z2469 .lf)) z2470 (.nd (.nd (.nd .lf z2471 .lf) z2472 .lf) z2473 (.nd .lf z2474 .lf)))))) z2475 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z2476 .lf) z2477 .lf) z2478 (.nd .lf z2479 .lf)) z2480 (.nd (.nd (.nd .lf z2481 .lf) z2482 .lf) z2483 (.nd .lf z2484 .lf))) z2485 (.nd (.nd (.nd (.nd .lf z2486 .lf) z2487 .lf) z2488 (.nd .lf z2489 .lf)) z2490 (.nd (.nd (.nd .lf z2491 .lf) z2492 .lf) z2493 (.nd .lf z2494 .lf)))) z2495 (.nd (.nd (.nd (.nd (.nd .lf z2496 .lf) z2497 .lf) z2498 (.nd .lf z2499 .lf)) z2500 (.nd (.nd (.nd .lf z2501 .lf) z2502 .lf) z2503 (.nd .lf z2504 .lf))) z2505 (.nd (.nd (.nd (.nd .lf z2506 .lf) z2507 .lf) z2508 (.nd .lf z2509 .lf)) z2510 (.nd (.nd (.nd .lf z2511 .lf) z2512 .lf) z2513 (.nd .lf z2514 .lf))))) z2515 (.nd (.nd (.nd (.nd (.nd (.nd .lf z2516 .lf) z2517 .lf) z2518 (.nd .lf z2519 .lf)) z2520 (.nd (.nd (.nd .lf z2521 .lf) z2522 .lf) z2523 (.nd .lf z2524 .lf))) z2525 (.nd (.nd (.nd (.nd .lf z2526 .lf) z2527 .lf) z2528 (.nd .lf z2529 .lf)) z2530 (.nd (.nd (.nd .lf z2531 .lf) z2532 .lf) z2533 (.nd .lf z2534 .lf)))) z2535 (.nd (.nd (.nd (.nd (.nd .lf z2536 .lf) z2537 .lf) z2538 (.nd .lf z2539 .lf)) z2540 (.nd (.nd (.nd .lf z2541 .lf) z2542 .lf) z2543 (.nd .lf z2544 .lf))) z2545 (.nd (.nd (.nd (.nd .lf z2546 .lf) z2547 .lf) z2548 (.nd .lf z2549 .lf)) z2550 (.nd (.nd .lf z2551 .lf) z2552 (.nd .lf z2553 .lf)))))))))))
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
def b14 : List (List Nat × List (Nat × Nat)) := [(z168,[(1024,595145),(1024,1222)]),(z169,[]),(z170,[]),(z171,[]),(z172,[]),(z173,[]),(z174,[]),(z175,[]),(z176,[]),(z177,[]),(z178,[]),(z179,[])]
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
def b18 : List (List Nat × List (Nat × Nat)) := [(z216,[]),(z217,[]),(z218,[]),(z219,[]),(z220,[]),(z221,[]),(z222,[]),(z223,[]),(z224,[(184,0)]),(z225,[(184,0)]),(z226,[]),(z227,[(184,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18 : b18.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b19 : List (List Nat × List (Nat × Nat)) := [(z228,[(184,0)]),(z229,[]),(z230,[]),(z231,[]),(z232,[]),(z233,[]),(z234,[]),(z235,[]),(z236,[(144,0)]),(z237,[]),(z238,[]),(z239,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19 : b19.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b20 : List (List Nat × List (Nat × Nat)) := [(z240,[]),(z241,[]),(z242,[]),(z243,[(1024,1222),(1024,197638)]),(z244,[(1024,1222),(1024,197638)]),(z245,[(1024,1222),(1024,13893)]),(z246,[(1024,1222),(1024,197638)]),(z247,[]),(z248,[]),(z249,[]),(z250,[]),(z251,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20 : b20.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b21 : List (List Nat × List (Nat × Nat)) := [(z252,[]),(z253,[(1024,1222),(1024,197638)]),(z254,[(1024,1222),(1024,5314)]),(z255,[(1024,1222),(1024,5314)]),(z256,[]),(z257,[]),(z258,[]),(z259,[]),(z260,[]),(z261,[]),(z262,[]),(z263,[])]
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
def b24 : List (List Nat × List (Nat × Nat)) := [(z288,[]),(z289,[]),(z290,[]),(z291,[]),(z292,[]),(z293,[]),(z294,[]),(z295,[]),(z296,[]),(z297,[]),(z298,[(184,0)]),(z299,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24 : b24.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b25 : List (List Nat × List (Nat × Nat)) := [(z300,[(184,0)]),(z301,[(184,0)]),(z302,[]),(z303,[]),(z304,[]),(z305,[]),(z306,[]),(z307,[]),(z308,[(144,0)]),(z309,[]),(z310,[]),(z311,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25 : b25.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b26 : List (List Nat × List (Nat × Nat)) := [(z312,[]),(z313,[]),(z314,[]),(z315,[]),(z316,[]),(z317,[(184,0)]),(z318,[(184,0)]),(z319,[(184,0)]),(z320,[]),(z321,[(144,0)]),(z322,[]),(z323,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26 : b26.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b27 : List (List Nat × List (Nat × Nat)) := [(z324,[]),(z325,[]),(z326,[]),(z327,[]),(z328,[(144,0)]),(z329,[]),(z330,[]),(z331,[]),(z332,[]),(z333,[]),(z334,[]),(z335,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27 : b27.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b28 : List (List Nat × List (Nat × Nat)) := [(z336,[]),(z337,[]),(z338,[]),(z339,[]),(z340,[(184,0)]),(z341,[]),(z342,[]),(z343,[]),(z344,[]),(z345,[]),(z346,[]),(z347,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28 : b28.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b29 : List (List Nat × List (Nat × Nat)) := [(z348,[]),(z349,[(184,0)]),(z350,[]),(z351,[]),(z352,[]),(z353,[]),(z354,[]),(z355,[]),(z356,[]),(z357,[]),(z358,[]),(z359,[(176,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29 : b29.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b30 : List (List Nat × List (Nat × Nat)) := [(z360,[(1024,218127),(1024,1222)]),(z361,[(1024,197638),(1024,1222)]),(z362,[(1024,1222),(1024,197638)]),(z363,[(1024,1222),(1024,5314)]),(z364,[]),(z365,[(1024,1222),(1024,5314)]),(z366,[(1024,1222),(1024,5314)]),(z367,[(1024,5314),(1024,1222)]),(z368,[(1024,1222),(1024,5314)]),(z369,[(1024,1222),(1024,660694)]),(z370,[(1024,1222),(1024,5314)]),(z371,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30 : b30.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b31 : List (List Nat × List (Nat × Nat)) := [(z372,[(1024,593934),(1024,1221)]),(z373,[(1024,201730),(1024,1222)]),(z374,[(1024,1220),(1024,197636)]),(z375,[]),(z376,[]),(z377,[]),(z378,[]),(z379,[]),(z380,[]),(z381,[(240,0)]),(z382,[]),(z383,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31 : b31.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b32 : List (List Nat × List (Nat × Nat)) := [(z384,[]),(z385,[]),(z386,[]),(z387,[(240,0)]),(z388,[(1024,1222),(1024,197638)]),(z389,[]),(z390,[]),(z391,[]),(z392,[]),(z393,[]),(z394,[]),(z395,[])]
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
def b36 : List (List Nat × List (Nat × Nat)) := [(z432,[]),(z433,[(1024,605188),(1024,1222)]),(z434,[]),(z435,[]),(z436,[]),(z437,[]),(z438,[]),(z439,[]),(z440,[]),(z441,[]),(z442,[]),(z443,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k36 : b36.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b37 : List (List Nat × List (Nat × Nat)) := [(z444,[]),(z445,[]),(z446,[(184,0)]),(z447,[]),(z448,[]),(z449,[]),(z450,[(1024,3439),(1024,4297)]),(z451,[(1024,1222),(1024,218438)]),(z452,[(1024,1222),(1024,212294)]),(z453,[]),(z454,[]),(z455,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k37 : b37.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b38 : List (List Nat × List (Nat × Nat)) := [(z456,[(240,0)]),(z457,[(240,0)]),(z458,[(240,0)]),(z459,[(240,0)]),(z460,[(152,0),(240,0)]),(z461,[]),(z462,[]),(z463,[(240,0)]),(z464,[(192,0),(240,0)]),(z465,[]),(z466,[]),(z467,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k38 : b38.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b39 : List (List Nat × List (Nat × Nat)) := [(z468,[]),(z469,[]),(z470,[(192,0)]),(z471,[(193,0)]),(z472,[]),(z473,[]),(z474,[]),(z475,[]),(z476,[]),(z477,[(1024,775369),(1024,1222)]),(z478,[(1024,1222),(1024,213318)]),(z479,[(1024,1222),(1024,218438)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k39 : b39.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b40 : List (List Nat × List (Nat × Nat)) := [(z480,[(1024,1222),(1024,14916)]),(z481,[(1024,1222),(1024,218438)]),(z482,[(1024,1222),(1024,13893)]),(z483,[(1024,1222),(1024,213318)]),(z484,[(1024,1222),(1024,205393)]),(z485,[(240,0)]),(z486,[]),(z487,[]),(z488,[]),(z489,[]),(z490,[]),(z491,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k40 : b40.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b41 : List (List Nat × List (Nat × Nat)) := [(z492,[]),(z493,[(1024,604361),(1024,1222)]),(z494,[(1024,202064),(1024,1222)]),(z495,[(1024,1222),(1024,218438)]),(z496,[(1024,604361),(1024,1222)]),(z497,[(1024,202070),(1024,1222)]),(z498,[(1024,3446),(1024,349385)]),(z499,[(1024,1222),(1024,5314)]),(z500,[]),(z501,[]),(z502,[]),(z503,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k41 : b41.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b42 : List (List Nat × List (Nat × Nat)) := [(z504,[]),(z505,[]),(z506,[]),(z507,[]),(z508,[]),(z509,[]),(z510,[]),(z511,[]),(z512,[]),(z513,[]),(z514,[]),(z515,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k42 : b42.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b43 : List (List Nat × List (Nat × Nat)) := [(z516,[]),(z517,[]),(z518,[]),(z519,[]),(z520,[]),(z521,[]),(z522,[]),(z523,[(184,0)]),(z524,[]),(z525,[]),(z526,[]),(z527,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k43 : b43.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b44 : List (List Nat × List (Nat × Nat)) := [(z528,[]),(z529,[]),(z530,[]),(z531,[]),(z532,[]),(z533,[]),(z534,[]),(z535,[]),(z536,[]),(z537,[]),(z538,[]),(z539,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k44 : b44.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b45 : List (List Nat × List (Nat × Nat)) := [(z540,[]),(z541,[(168,0)]),(z542,[]),(z543,[]),(z544,[]),(z545,[]),(z546,[(240,0)]),(z547,[(240,0)]),(z548,[(240,0)]),(z549,[(240,0)]),(z550,[(152,0),(240,0)]),(z551,[(240,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k45 : b45.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b46 : List (List Nat × List (Nat × Nat)) := [(z552,[]),(z553,[]),(z554,[(240,0)]),(z555,[(192,0),(240,0)]),(z556,[]),(z557,[]),(z558,[]),(z559,[]),(z560,[]),(z561,[(192,0)]),(z562,[(193,0)]),(z563,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k46 : b46.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b47 : List (List Nat × List (Nat × Nat)) := [(z564,[]),(z565,[]),(z566,[]),(z567,[]),(z568,[]),(z569,[]),(z570,[]),(z571,[(96,0),(240,0)]),(z572,[(96,0),(240,0)]),(z573,[(240,0)]),(z574,[(240,0)]),(z575,[(240,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k47 : b47.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b48 : List (List Nat × List (Nat × Nat)) := [(z576,[]),(z577,[]),(z578,[(192,0)]),(z579,[]),(z580,[]),(z581,[]),(z582,[]),(z583,[(1024,4681),(1024,5700)]),(z584,[(1024,3654),(1024,5700)]),(z585,[]),(z586,[]),(z587,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k48 : b48.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b49 : List (List Nat × List (Nat × Nat)) := [(z588,[(1024,605188),(1024,3664)]),(z589,[(1024,595145),(1024,1222)]),(z590,[]),(z591,[]),(z592,[]),(z593,[(240,0)]),(z594,[]),(z595,[(1024,1222),(1024,213318)]),(z596,[(1024,1222),(1024,5314)]),(z597,[]),(z598,[]),(z599,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k49 : b49.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b50 : List (List Nat × List (Nat × Nat)) := [(z600,[]),(z601,[]),(z602,[]),(z603,[]),(z604,[]),(z605,[(1024,1222),(1024,5314)]),(z606,[(1024,606409),(1024,598225)]),(z607,[(1024,1222),(1024,5314)]),(z608,[(1024,1222),(1024,218438)]),(z609,[(1024,3446),(1024,205142)]),(z610,[(1024,1222),(1024,218117)]),(z611,[(1024,201730),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k50 : b50.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b51 : List (List Nat × List (Nat × Nat)) := [(z612,[(1024,605188),(1024,1222)]),(z613,[(1024,606409),(1024,598225)]),(z614,[(1024,598218),(1024,1222)]),(z615,[(1024,599241),(1024,1222)]),(z616,[(1024,595145),(1024,1222)]),(z617,[(1024,1222),(1024,218438)]),(z618,[(1024,1222),(1024,5314)]),(z619,[(1024,1222),(1024,5314)]),(z620,[(232,0)]),(z621,[(232,0)]),(z622,[(1024,1222),(1024,5314)]),(z623,[(1024,599241),(1024,598218)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k51 : b51.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b52 : List (List Nat × List (Nat × Nat)) := [(z624,[(1024,218448),(1024,1222)]),(z625,[(1024,598218),(1024,1222)]),(z626,[(1024,1222),(1024,5314)]),(z627,[(1024,603338),(1024,1222)]),(z628,[(1024,598218),(1024,1222)]),(z629,[(1024,213354),(1024,1222)]),(z630,[(1024,603338),(1024,1222)]),(z631,[(1024,598225),(1024,1222)]),(z632,[(1024,599241),(1024,598218)]),(z633,[(1024,1222),(1024,5314)]),(z634,[(240,0)]),(z635,[(1024,1222),(1024,218438)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k52 : b52.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b53 : List (List Nat × List (Nat × Nat)) := [(z636,[(1024,599241),(1024,1222)]),(z637,[(1024,1222),(1024,5314)]),(z638,[(1024,333014),(1024,1222)]),(z639,[(1024,1222),(1024,5314)]),(z640,[]),(z641,[]),(z642,[]),(z643,[(1024,4305),(1024,5314)]),(z644,[(1024,1222),(1024,5314)]),(z645,[(1024,1222),(1024,5314)]),(z646,[(1024,1222),(1024,5314)]),(z647,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k53 : b53.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b54 : List (List Nat × List (Nat × Nat)) := [(z648,[(1024,1222),(1024,5314)]),(z649,[(1024,1222),(1024,5314)]),(z650,[(1024,1222),(1024,5314)]),(z651,[(1024,201730),(1024,1222)]),(z652,[(1024,201730),(1024,1222)]),(z653,[(1024,201730),(1024,1222)]),(z654,[(1024,595145),(1024,1222)]),(z655,[(1024,605188),(1024,1222)]),(z656,[]),(z657,[]),(z658,[(1024,1222),(1024,197638)]),(z659,[])]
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
def b57 : List (List Nat × List (Nat × Nat)) := [(z684,[]),(z685,[]),(z686,[]),(z687,[]),(z688,[]),(z689,[]),(z690,[(184,0)]),(z691,[]),(z692,[]),(z693,[]),(z694,[]),(z695,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k57 : b57.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b58 : List (List Nat × List (Nat × Nat)) := [(z696,[]),(z697,[]),(z698,[]),(z699,[(1024,341359),(1024,4297)]),(z700,[(1024,212553),(1024,1222)]),(z701,[]),(z702,[]),(z703,[]),(z704,[(240,0)]),(z705,[]),(z706,[(240,0)]),(z707,[(240,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k58 : b58.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b59 : List (List Nat × List (Nat × Nat)) := [(z708,[(240,0)]),(z709,[(240,0)]),(z710,[]),(z711,[(240,0)]),(z712,[(192,0),(240,0)]),(z713,[]),(z714,[(240,0)]),(z715,[]),(z716,[]),(z717,[]),(z718,[]),(z719,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k59 : b59.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b60 : List (List Nat × List (Nat × Nat)) := [(z720,[]),(z721,[]),(z722,[]),(z723,[]),(z724,[]),(z725,[]),(z726,[]),(z727,[(192,0)]),(z728,[]),(z729,[]),(z730,[]),(z731,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k60 : b60.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b61 : List (List Nat × List (Nat × Nat)) := [(z732,[(192,0)]),(z733,[]),(z734,[(192,0)]),(z735,[]),(z736,[]),(z737,[]),(z738,[]),(z739,[]),(z740,[]),(z741,[]),(z742,[]),(z743,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k61 : b61.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b62 : List (List Nat × List (Nat × Nat)) := [(z744,[(1024,213577),(1024,1222)]),(z745,[(1024,197638),(1024,1222)]),(z746,[(1024,606409),(1024,1222)]),(z747,[(1024,1222),(1024,15562)]),(z748,[(1024,205538),(1024,1222)]),(z749,[(1024,1222),(1024,197638)]),(z750,[]),(z751,[]),(z752,[(240,0)]),(z753,[]),(z754,[]),(z755,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k62 : b62.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b63 : List (List Nat × List (Nat × Nat)) := [(z756,[]),(z757,[]),(z758,[]),(z759,[]),(z760,[]),(z761,[]),(z762,[]),(z763,[]),(z764,[]),(z765,[]),(z766,[]),(z767,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k63 : b63.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b64 : List (List Nat × List (Nat × Nat)) := [(z768,[(1024,202384),(1024,1222)]),(z769,[(1024,1222),(1024,15562)]),(z770,[(1024,3664),(1024,21705)]),(z771,[]),(z772,[]),(z773,[(240,0)]),(z774,[]),(z775,[(1024,197638),(1024,1222)]),(z776,[]),(z777,[]),(z778,[(240,0)]),(z779,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k64 : b64.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b65 : List (List Nat × List (Nat × Nat)) := [(z780,[(1024,213577),(1024,1222)]),(z781,[(1024,218758),(1024,1222)]),(z782,[(1024,213577),(1024,1222)]),(z783,[(1024,1222),(1024,218758)]),(z784,[(1024,1222),(1024,15940)]),(z785,[]),(z786,[]),(z787,[(104,0),(240,0)]),(z788,[(104,0),(240,0)]),(z789,[(104,0),(240,0)]),(z790,[(104,0),(240,0)]),(z791,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k65 : b65.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b66 : List (List Nat × List (Nat × Nat)) := [(z792,[]),(z793,[]),(z794,[]),(z795,[(192,0)]),(z796,[]),(z797,[]),(z798,[]),(z799,[]),(z800,[]),(z801,[]),(z802,[]),(z803,[(1024,197638),(1024,592912)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k66 : b66.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b67 : List (List Nat × List (Nat × Nat)) := [(z804,[(1024,606409),(1024,1222)]),(z805,[(1024,1222),(1024,197638)]),(z806,[(1024,1222),(1024,197638)]),(z807,[(1024,1222),(1024,197638)]),(z808,[(1024,1222),(1024,13514)]),(z809,[(1024,1222),(1024,13905)]),(z810,[(1024,1222),(1024,218438)]),(z811,[(1024,1222),(1024,197638)]),(z812,[(1024,3446),(1024,24777)]),(z813,[(1024,1398),(1024,21705)]),(z814,[(1024,1222),(1024,197638)]),(z815,[(1024,677625),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k67 : b67.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b68 : List (List Nat × List (Nat × Nat)) := [(z816,[(1024,15562),(1024,1222)]),(z817,[(1024,592912),(1024,1222)]),(z818,[(1024,349382),(1024,14672)]),(z819,[(1024,775369),(1024,1222)]),(z820,[(1024,1222),(1024,218758)]),(z821,[(1024,1222),(1024,197638)]),(z822,[(1024,1222),(1024,197638)]),(z823,[(1024,213577),(1024,1222)]),(z824,[]),(z825,[(232,0)]),(z826,[(144,0),(232,0)]),(z827,[(232,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k68 : b68.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b69 : List (List Nat × List (Nat × Nat)) := [(z828,[(232,0)]),(z829,[(232,0)]),(z830,[(184,0)]),(z831,[(1024,197638),(1024,205840)]),(z832,[(1024,205840),(1024,197638)]),(z833,[(1024,1222),(1024,15940)]),(z834,[(1024,343630),(1024,1222)]),(z835,[(1024,1222),(1024,218758)]),(z836,[(1024,15734),(1024,1222)]),(z837,[(1024,15734),(1024,1222)]),(z838,[(1024,592912),(1024,1222)]),(z839,[(1024,592912),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k69 : b69.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b70 : List (List Nat × List (Nat × Nat)) := [(z840,[(1024,1222),(1024,197638)]),(z841,[(1024,603338),(1024,1222)]),(z842,[(1024,15562),(1024,1222)]),(z843,[(1024,1222),(1024,197638)]),(z844,[(1024,15717),(1024,1222)]),(z845,[(1024,603472),(1024,1222)]),(z846,[(1024,603472),(1024,1222)]),(z847,[(1024,1222),(1024,197638)]),(z848,[(1024,606409),(1024,1222)]),(z849,[(1024,594294),(1024,1222)]),(z850,[(1024,591184),(1024,1222)]),(z851,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k70 : b70.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b71 : List (List Nat × List (Nat × Nat)) := [(z852,[(1024,1774),(1024,218118)]),(z853,[(1024,1398),(1024,21858)]),(z854,[(1024,218118),(1024,606222)]),(z855,[(1024,1254),(1024,197958)]),(z856,[(1024,1222),(1024,197638)]),(z857,[(1024,1222),(1024,197638)]),(z858,[(1024,1222),(1024,14916)]),(z859,[(1024,1222),(1024,218438)]),(z860,[(1024,775502),(1024,1222)]),(z861,[(1024,775369),(1024,1222)]),(z862,[(1024,1222),(1024,197638)]),(z863,[(1024,218758),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k71 : b71.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b72 : List (List Nat × List (Nat × Nat)) := [(z864,[(1024,349934),(1024,197638)]),(z865,[(1024,197638),(1024,592912)]),(z866,[(1024,22254),(1024,197638)]),(z867,[(1024,2278),(1024,197638)]),(z868,[(1024,1222),(1024,197638)]),(z869,[(1024,1222),(1024,197638)]),(z870,[(1024,1222),(1024,197638)]),(z871,[(1024,218438),(1024,1222)]),(z872,[(1024,1222),(1024,197638)]),(z873,[(1024,1222),(1024,197638)]),(z874,[(1024,1222),(1024,13893)]),(z875,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k72 : b72.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b73 : List (List Nat × List (Nat × Nat)) := [(z876,[]),(z877,[(184,0)]),(z878,[(1024,1222),(1024,605385)]),(z879,[(1024,1222),(1024,197638)]),(z880,[(1024,1222),(1024,197638)]),(z881,[(1024,1222),(1024,197638)]),(z882,[(1024,1222),(1024,197638)]),(z883,[(1024,201730),(1024,1222)]),(z884,[(1024,1605),(1024,590853)]),(z885,[(1024,197638),(1024,1222)]),(z886,[(1024,1222),(1024,197638)]),(z887,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k73 : b73.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b74 : List (List Nat × List (Nat × Nat)) := [(z888,[(1024,1222),(1024,5314)]),(z889,[(1024,1222),(1024,5314)]),(z890,[(1024,1222),(1024,5314)]),(z891,[(1024,5314),(1024,1222)]),(z892,[(1024,5314),(1024,1222)]),(z893,[(1024,197638),(1024,1222)]),(z894,[(1024,15686),(1024,1222)]),(z895,[(1024,1222),(1024,5314)]),(z896,[(1024,5314),(1024,1222)]),(z897,[(1024,1222),(1024,5314)]),(z898,[(1024,1222),(1024,5314)]),(z899,[(1024,15686),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k74 : b74.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b75 : List (List Nat × List (Nat × Nat)) := [(z900,[(1024,1222),(1024,5314)]),(z901,[(1024,197638),(1024,1222)]),(z902,[(1024,1222),(1024,197638)]),(z903,[(1024,1222),(1024,5314)]),(z904,[(1024,197638),(1024,1222)]),(z905,[(1024,5314),(1024,1222)]),(z906,[(1024,5314),(1024,1222)]),(z907,[(1024,1222),(1024,5314)]),(z908,[(1024,1222),(1024,5314)]),(z909,[(1024,1222),(1024,5314)]),(z910,[(1024,1222),(1024,5314)]),(z911,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k75 : b75.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b76 : List (List Nat × List (Nat × Nat)) := [(z912,[]),(z913,[]),(z914,[]),(z915,[(240,0)]),(z916,[]),(z917,[]),(z918,[]),(z919,[]),(z920,[]),(z921,[(1024,213577),(1024,1222)]),(z922,[(104,0),(240,0)]),(z923,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k76 : b76.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b77 : List (List Nat × List (Nat × Nat)) := [(z924,[]),(z925,[]),(z926,[]),(z927,[(104,0),(240,0)]),(z928,[(104,0),(240,0)]),(z929,[(104,0),(240,0)]),(z930,[]),(z931,[]),(z932,[]),(z933,[(192,0)]),(z934,[]),(z935,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k77 : b77.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b78 : List (List Nat × List (Nat × Nat)) := [(z936,[]),(z937,[]),(z938,[]),(z939,[]),(z940,[(1024,197638),(1024,592912)]),(z941,[(1024,1222),(1024,5314)]),(z942,[]),(z943,[(240,0)]),(z944,[(240,0)]),(z945,[(240,0)]),(z946,[(104,0),(240,0)]),(z947,[(152,0),(240,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k78 : b78.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b79 : List (List Nat × List (Nat × Nat)) := [(z948,[]),(z949,[(104,0),(240,0)]),(z950,[(240,0)]),(z951,[]),(z952,[]),(z953,[(192,0)]),(z954,[(192,0),(240,0)]),(z955,[]),(z956,[]),(z957,[]),(z958,[]),(z959,[(192,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k79 : b79.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b80 : List (List Nat × List (Nat × Nat)) := [(z960,[(193,0)]),(z961,[]),(z962,[]),(z963,[]),(z964,[]),(z965,[(1024,3664),(1024,197638)]),(z966,[(1024,1220),(1024,197636)]),(z967,[(1024,15562),(1024,1222)]),(z968,[(1024,1222),(1024,5314)]),(z969,[(1024,218128),(1024,1222)]),(z970,[(1024,197638),(1024,1222)]),(z971,[(1024,595145),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k80 : b80.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b81 : List (List Nat × List (Nat × Nat)) := [(z972,[(1024,197638),(1024,1222)]),(z973,[(1024,218758),(1024,1222)]),(z974,[]),(z975,[(232,0)]),(z976,[(144,0),(232,0)]),(z977,[(232,0)]),(z978,[(232,0)]),(z979,[(184,0)]),(z980,[(1024,197638),(1024,199696)]),(z981,[(1024,197638),(1024,199696)]),(z982,[(1024,5314),(1024,1222)]),(z983,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k81 : b81.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b82 : List (List Nat × List (Nat × Nat)) := [(z984,[(1024,218128),(1024,1222)]),(z985,[(1024,15574),(1024,1222)]),(z986,[(1024,15574),(1024,1222)]),(z987,[(1024,1222),(1024,5314)]),(z988,[(1024,1222),(1024,5314)]),(z989,[(1024,197638),(1024,1222)]),(z990,[(1024,5314),(1024,1222)]),(z991,[(1024,15562),(1024,1222)]),(z992,[(1024,197638),(1024,1222)]),(z993,[(1024,15557),(1024,1222)]),(z994,[(1024,5314),(1024,1222)]),(z995,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k82 : b82.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b83 : List (List Nat × List (Nat × Nat)) := [(z996,[(1024,197638),(1024,1222)]),(z997,[(1024,1222),(1024,5314)]),(z998,[(1024,1222),(1024,5314)]),(z999,[(1024,1222),(1024,5314)]),(z1000,[(1024,1222),(1024,5314)]),(z1001,[]),(z1002,[(240,0)]),(z1003,[(232,0)]),(z1004,[(184,0)]),(z1005,[(112,0),(232,0)]),(z1006,[(232,0)]),(z1007,[(184,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k83 : b83.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b84 : List (List Nat × List (Nat × Nat)) := [(z1008,[(1024,1609),(1024,5700)]),(z1009,[(1024,1609),(1024,5700)]),(z1010,[(1024,1606),(1024,5698)]),(z1011,[(1024,3654),(1024,5322)]),(z1012,[]),(z1013,[]),(z1014,[(1024,3281),(1024,5314)]),(z1015,[(1024,1222),(1024,19670)]),(z1016,[(1024,1222),(1024,5314)]),(z1017,[(1024,1222),(1024,5314)]),(z1018,[(1024,1222),(1024,5314)]),(z1019,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k84 : b84.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b85 : List (List Nat × List (Nat × Nat)) := [(z1020,[(1024,660694),(1024,1222)]),(z1021,[(1024,1222),(1024,5314)]),(z1022,[(1024,1222),(1024,19657)]),(z1023,[(1024,1222),(1024,5314)]),(z1024,[(1024,4305),(1024,5314)]),(z1025,[(1024,5314),(1024,660694)]),(z1026,[(1024,1222),(1024,5314)]),(z1027,[(1024,1222),(1024,660694)]),(z1028,[(1024,1222),(1024,5314)]),(z1029,[(1024,197638),(1024,1222)]),(z1030,[(1024,1222),(1024,5314)]),(z1031,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k85 : b85.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b86 : List (List Nat × List (Nat × Nat)) := [(z1032,[(1024,1222),(1024,5314)]),(z1033,[(1024,197636),(1024,199682)]),(z1034,[(1024,594121),(1024,1221)]),(z1035,[(1024,1222),(1024,5314)]),(z1036,[(1024,201730),(1024,5314)]),(z1037,[(1024,1222),(1024,5314)]),(z1038,[(1024,1220),(1024,197636)]),(z1039,[(104,0),(240,0)]),(z1040,[(240,0)]),(z1041,[]),(z1042,[]),(z1043,[(240,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k86 : b86.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b87 : List (List Nat × List (Nat × Nat)) := [(z1044,[(1024,218758),(1024,1222)]),(z1045,[(1024,15940),(1024,1222)]),(z1046,[]),(z1047,[(104,0),(240,0)]),(z1048,[(1024,333540),(1024,1222)]),(z1049,[(1024,606409),(1024,1222)]),(z1050,[(240,0)]),(z1051,[(1024,1222),(1024,5314)]),(z1052,[(1024,15940),(1024,1222)]),(z1053,[(1024,5314),(1024,1222)]),(z1054,[(1024,333540),(1024,1222)]),(z1055,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k87 : b87.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b88 : List (List Nat × List (Nat × Nat)) := [(z1056,[(1024,15940),(1024,1222)]),(z1057,[(1024,599241),(1024,1222)]),(z1058,[(1024,1222),(1024,5314)]),(z1059,[(1024,333540),(1024,1222)]),(z1060,[(1024,5314),(1024,1222)]),(z1061,[(1024,598214),(1024,595145)]),(z1062,[(1024,598214),(1024,595145)]),(z1063,[(1024,1222),(1024,5314)]),(z1064,[]),(z1065,[(104,0),(240,0)]),(z1066,[(1024,213577),(1024,1222)]),(z1067,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k88 : b88.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b89 : List (List Nat × List (Nat × Nat)) := [(z1068,[(1024,218702),(1024,1222)]),(z1069,[(1024,197638),(1024,1222)]),(z1070,[(1024,218702),(1024,1222)]),(z1071,[(1024,213577),(1024,1222)]),(z1072,[(1024,218758),(1024,1222)]),(z1073,[(1024,197638),(1024,1222)]),(z1074,[(1024,1222),(1024,5314)]),(z1075,[(1024,5314),(1024,1222)]),(z1076,[(72,0),(232,0)]),(z1077,[(1024,1222),(1024,5314)]),(z1078,[(1024,1222),(1024,5314)]),(z1079,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k89 : b89.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b90 : List (List Nat × List (Nat × Nat)) := [(z1080,[(1024,1222),(1024,5314)]),(z1081,[(1024,333540),(1024,1222)]),(z1082,[(1024,1222),(1024,603472)]),(z1083,[(1024,5314),(1024,1222)]),(z1084,[(1024,1222),(1024,603472)]),(z1085,[(1024,5314),(1024,1222)]),(z1086,[(1024,1222),(1024,197638)]),(z1087,[(1024,758086),(1024,1222)]),(z1088,[(1024,5314),(1024,1222)]),(z1089,[(1024,5314),(1024,1222)]),(z1090,[(1024,606402),(1024,591057)]),(z1091,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k90 : b90.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b91 : List (List Nat × List (Nat × Nat)) := [(z1092,[(1024,1222),(1024,5314)]),(z1093,[(1024,5314),(1024,1222)]),(z1094,[(1024,606409),(1024,1222)]),(z1095,[(1024,5314),(1024,1222)]),(z1096,[(1024,606409),(1024,598225)]),(z1097,[(1024,197638),(1024,1222)]),(z1098,[(1024,609606),(1024,1222)]),(z1099,[(1024,5314),(1024,1222)]),(z1100,[(1024,1222),(1024,5314)]),(z1101,[(1024,5314),(1024,1222)]),(z1102,[(1024,5314),(1024,1222)]),(z1103,[(1024,591057),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k91 : b91.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b92 : List (List Nat × List (Nat × Nat)) := [(z1104,[(1024,606405),(1024,1222)]),(z1105,[(1024,5314),(1024,1222)]),(z1106,[(1024,5314),(1024,1222)]),(z1107,[(1024,606409),(1024,1222)]),(z1108,[(1024,1222),(1024,218127)]),(z1109,[(1024,1222),(1024,5314)]),(z1110,[(1024,1222),(1024,197638)]),(z1111,[(1024,1222),(1024,197638)]),(z1112,[(1024,1222),(1024,5314)]),(z1113,[(1024,197638),(1024,1222)]),(z1114,[(1024,1222),(1024,197638)]),(z1115,[(1024,201730),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k92 : b92.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b93 : List (List Nat × List (Nat × Nat)) := [(z1116,[(1024,1221),(1024,197637)]),(z1117,[(1024,201730),(1024,1222)]),(z1118,[(1024,606409),(1024,1222)]),(z1119,[(1024,605188),(1024,1222)]),(z1120,[(1024,1220),(1024,197636)]),(z1121,[(1024,592912),(1024,1222)]),(z1122,[(1024,218128),(1024,1222)]),(z1123,[(1024,332816),(1024,1222)]),(z1124,[(1024,606409),(1024,598225)]),(z1125,[(1024,606402),(1024,591057)]),(z1126,[(1024,218448),(1024,1222)]),(z1127,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k93 : b93.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b94 : List (List Nat × List (Nat × Nat)) := [(z1128,[(1024,213366),(1024,1222)]),(z1129,[(1024,598225),(1024,1222)]),(z1130,[(1024,592912),(1024,1222)]),(z1131,[(1024,213366),(1024,1222)]),(z1132,[(1024,598225),(1024,1222)]),(z1133,[(1024,599241),(1024,1222)]),(z1134,[(1024,213577),(1024,1222)]),(z1135,[(1024,197638),(1024,1222)]),(z1136,[(1024,1222),(1024,197638)]),(z1137,[(1024,595145),(1024,1222)]),(z1138,[(1024,595145),(1024,1222)]),(z1139,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k94 : b94.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b95 : List (List Nat × List (Nat × Nat)) := [(z1140,[(1024,343254),(1024,1222)]),(z1141,[(1024,333456),(1024,1222)]),(z1142,[(1024,1222),(1024,5314)]),(z1143,[(1024,343254),(1024,1222)]),(z1144,[(1024,333456),(1024,1222)]),(z1145,[(1024,1222),(1024,5314)]),(z1146,[(1024,213366),(1024,1222)]),(z1147,[(1024,671046),(1024,1222)]),(z1148,[(1024,598225),(1024,1222)]),(z1149,[(1024,1222),(1024,5314)]),(z1150,[(1024,5314),(1024,1222)]),(z1151,[(1024,15940),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k95 : b95.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b96 : List (List Nat × List (Nat × Nat)) := [(z1152,[(1024,757062),(1024,1222)]),(z1153,[(1024,5314),(1024,1222)]),(z1154,[(1024,197638),(1024,1222)]),(z1155,[(1024,592912),(1024,1222)]),(z1156,[(1024,1222),(1024,5314)]),(z1157,[(1024,197638),(1024,1222)]),(z1158,[(1024,594246),(1024,1222)]),(z1159,[(1024,5314),(1024,1222)]),(z1160,[(1024,671046),(1024,1222)]),(z1161,[(1024,591057),(1024,1222)]),(z1162,[(1024,606409),(1024,1222)]),(z1163,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k96 : b96.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b97 : List (List Nat × List (Nat × Nat)) := [(z1164,[(1024,197638),(1024,1222)]),(z1165,[(1024,197638),(1024,1222)]),(z1166,[(1024,1222),(1024,197638)]),(z1167,[(1024,1222),(1024,197638)]),(z1168,[(1024,197638),(1024,1222)]),(z1169,[(1024,1222),(1024,197638)]),(z1170,[(1024,5314),(1024,1222)]),(z1171,[(1024,1222),(1024,5314)]),(z1172,[(1024,1222),(1024,5314)]),(z1173,[(1024,1222),(1024,5314)]),(z1174,[(1024,677062),(1024,660694)]),(z1175,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k97 : b97.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b98 : List (List Nat × List (Nat × Nat)) := [(z1176,[(1024,767350),(1024,1222)]),(z1177,[(1024,5314),(1024,1222)]),(z1178,[]),(z1179,[]),(z1180,[(304,0)]),(z1181,[]),(z1182,[(128,0),(144,0),(304,0)]),(z1183,[(128,0),(144,0),(304,0)]),(z1184,[(128,0),(304,0)]),(z1185,[(1024,197638),(1024,1222)]),(z1186,[(1024,1222),(1024,197638)]),(z1187,[(1024,606409),(1024,598225)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k98 : b98.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b99 : List (List Nat × List (Nat × Nat)) := [(z1188,[(1024,762070),(1024,598218)]),(z1189,[]),(z1190,[]),(z1191,[]),(z1192,[(1024,206480),(1024,1222)]),(z1193,[]),(z1194,[]),(z1195,[]),(z1196,[]),(z1197,[]),(z1198,[]),(z1199,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k99 : b99.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b100 : List (List Nat × List (Nat × Nat)) := [(z1200,[]),(z1201,[]),(z1202,[]),(z1203,[]),(z1204,[]),(z1205,[]),(z1206,[]),(z1207,[]),(z1208,[]),(z1209,[]),(z1210,[(216,0),(240,0)]),(z1211,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k100 : b100.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b101 : List (List Nat × List (Nat × Nat)) := [(z1212,[]),(z1213,[]),(z1214,[]),(z1215,[]),(z1216,[(1024,342217),(1024,3274)]),(z1217,[(1024,677062),(1024,201730)]),(z1218,[(1024,606409),(1024,1222)]),(z1219,[(1024,605385),(1024,1222)]),(z1220,[]),(z1221,[]),(z1222,[]),(z1223,[(128,0),(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k101 : b101.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b102 : List (List Nat × List (Nat × Nat)) := [(z1224,[(128,0),(304,0)]),(z1225,[(304,0)]),(z1226,[(304,0)]),(z1227,[(304,0)]),(z1228,[(200,0),(304,0)]),(z1229,[]),(z1230,[(304,0)]),(z1231,[(304,0)]),(z1232,[]),(z1233,[]),(z1234,[]),(z1235,[(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k102 : b102.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b103 : List (List Nat × List (Nat × Nat)) := [(z1236,[(248,0),(304,0)]),(z1237,[]),(z1238,[]),(z1239,[]),(z1240,[]),(z1241,[]),(z1242,[(248,0)]),(z1243,[(249,0)]),(z1244,[]),(z1245,[]),(z1246,[]),(z1247,[(1024,206480),(1024,213638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k103 : b103.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b104 : List (List Nat × List (Nat × Nat)) := [(z1248,[]),(z1249,[]),(z1250,[(1024,775369),(1024,1222)]),(z1251,[(1024,606409),(1024,1222)]),(z1252,[(1024,218758),(1024,1222)]),(z1253,[(1024,218758),(1024,1222)]),(z1254,[(1024,1222),(1024,15940)]),(z1255,[(1024,382542),(1024,1222)]),(z1256,[(1024,343630),(1024,15940)]),(z1257,[(1024,1222),(1024,15940)]),(z1258,[(1024,213577),(1024,1222)]),(z1259,[(1024,670922),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k104 : b104.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b105 : List (List Nat × List (Nat × Nat)) := [(z1260,[(1024,218758),(1024,1222)]),(z1261,[(1024,213577),(1024,1222)]),(z1262,[(1024,606409),(1024,1222)]),(z1263,[(1024,1222),(1024,15940)]),(z1264,[(1024,606409),(1024,3664)]),(z1265,[(1024,606409),(1024,3664)]),(z1266,[(1024,205558),(1024,1222)]),(z1267,[(1024,205393),(1024,1222)]),(z1268,[(304,0)]),(z1269,[(1024,1222),(1024,218758)]),(z1270,[(1024,1222),(1024,15940)]),(z1271,[(128,0),(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k105 : b105.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b106 : List (List Nat × List (Nat × Nat)) := [(z1272,[]),(z1273,[(128,0)]),(z1274,[]),(z1275,[]),(z1276,[]),(z1277,[]),(z1278,[]),(z1279,[]),(z1280,[]),(z1281,[(1024,1222),(1024,218758)]),(z1282,[(1024,382702),(1024,201730)]),(z1283,[(1024,605188),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k106 : b106.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b107 : List (List Nat × List (Nat × Nat)) := [(z1284,[(1024,201730),(1024,212614)]),(z1285,[(1024,677062),(1024,201730)]),(z1286,[(1024,675014),(1024,15940)]),(z1287,[(1024,202384),(1024,1222)]),(z1288,[(1024,382702),(1024,1222)]),(z1289,[(1024,1222),(1024,218758)]),(z1290,[(1024,202390),(1024,1222)]),(z1291,[(1024,201730),(1024,15940)]),(z1292,[(1024,343630),(1024,1222)]),(z1293,[(1024,342217),(1024,3274)]),(z1294,[(1024,609478),(1024,15940)]),(z1295,[(1024,775833),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k107 : b107.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b108 : List (List Nat × List (Nat × Nat)) := [(z1296,[(1024,218758),(1024,1222)]),(z1297,[(1024,213577),(1024,1222)]),(z1298,[(1024,382702),(1024,1222)]),(z1299,[(1024,343630),(1024,1222)]),(z1300,[(1024,1222),(1024,213318)]),(z1301,[(144,0),(304,0)]),(z1302,[(1024,375534),(1024,1222)]),(z1303,[(144,0),(304,0)]),(z1304,[(128,0),(144,0),(304,0)]),(z1305,[(304,0)]),(z1306,[]),(z1307,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k108 : b108.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b109 : List (List Nat × List (Nat × Nat)) := [(z1308,[]),(z1309,[]),(z1310,[(249,0)]),(z1311,[]),(z1312,[]),(z1313,[]),(z1314,[]),(z1315,[(1024,205393),(1024,3664)]),(z1316,[(1024,606409),(1024,1222)]),(z1317,[(1024,606409),(1024,1222)]),(z1318,[(1024,767343),(1024,603472)]),(z1319,[(1024,767178),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k109 : b109.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b110 : List (List Nat × List (Nat × Nat)) := [(z1320,[(1024,606409),(1024,1222)]),(z1321,[(1024,606574),(1024,3664)]),(z1322,[(1024,606409),(1024,1222)]),(z1323,[(1024,374353),(1024,1222)]),(z1324,[(1024,1222),(1024,218438)]),(z1325,[(1024,1222),(1024,218438)]),(z1326,[(1024,349382),(1024,201730)]),(z1327,[(1024,775369),(1024,1222)]),(z1328,[(1024,1222),(1024,218438)]),(z1329,[(1024,1222),(1024,14050)]),(z1330,[(1024,1222),(1024,205393)]),(z1331,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k110 : b110.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b111 : List (List Nat × List (Nat × Nat)) := [(z1332,[(144,0)]),(z1333,[(1024,767178),(1024,1222)]),(z1334,[(1024,1222),(1024,218438)]),(z1335,[(1024,3446),(1024,205142)]),(z1336,[(1024,1222),(1024,603472)]),(z1337,[(1024,1222),(1024,218438)]),(z1338,[(1024,202070),(1024,218438)]),(z1339,[(1024,201730),(1024,603472)]),(z1340,[(1024,3446),(1024,349385)]),(z1341,[(1024,4462),(1024,3274)]),(z1342,[(1024,1222),(1024,603472)]),(z1343,[(1024,677625),(1024,603472)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k111 : b111.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b112 : List (List Nat × List (Nat × Nat)) := [(z1344,[(1024,603472),(1024,1222)]),(z1345,[(1024,349382),(1024,15940)]),(z1346,[(1024,213577),(1024,1222)]),(z1347,[(1024,213577),(1024,1222)]),(z1348,[(1024,604361),(1024,1222)]),(z1349,[(1024,382702),(1024,1222)]),(z1350,[(1024,213577),(1024,1222)]),(z1351,[(1024,382702),(1024,218438)]),(z1352,[(304,0)]),(z1353,[(96,0),(152,0),(296,0)]),(z1354,[(240,0),(296,0)]),(z1355,[(296,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k112 : b112.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b113 : List (List Nat × List (Nat × Nat)) := [(z1356,[(296,0)]),(z1357,[(153,0),(240,0),(241,0)]),(z1358,[(1024,3664),(1024,15940)]),(z1359,[(1024,375374),(1024,1222)]),(z1360,[(1024,382702),(1024,1222)]),(z1361,[(1024,1222),(1024,15940)]),(z1362,[(1024,604361),(1024,1222)]),(z1363,[(1024,604361),(1024,1222)]),(z1364,[(1024,604361),(1024,1222)]),(z1365,[(1024,218758),(1024,1222)]),(z1366,[(1024,767350),(1024,603338)]),(z1367,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k113 : b113.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b114 : List (List Nat × List (Nat × Nat)) := [(z1368,[(1024,767350),(1024,1222)]),(z1369,[(1024,767350),(1024,1222)]),(z1370,[(1024,767350),(1024,1222)]),(z1371,[(1024,15940),(1024,1222)]),(z1372,[(1024,603338),(1024,1222)]),(z1373,[(1024,343630),(1024,1222)]),(z1374,[(1024,377422),(1024,1222)]),(z1375,[(1024,606409),(1024,1222)]),(z1376,[(1024,603472),(1024,1222)]),(z1377,[(1024,603505),(1024,1222)]),(z1378,[(1024,603472),(1024,1222)]),(z1379,[(1024,604361),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k114 : b114.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b115 : List (List Nat × List (Nat × Nat)) := [(z1380,[(1024,604526),(1024,3664)]),(z1381,[(1024,1222),(1024,15940)]),(z1382,[(1024,374351),(1024,1222)]),(z1383,[(1024,2278),(1024,218438)]),(z1384,[(1024,1222),(1024,218438)]),(z1385,[(1024,1222),(1024,218438)]),(z1386,[(1024,1222),(1024,15940)]),(z1387,[(1024,218438),(1024,1222)]),(z1388,[(1024,218438),(1024,1774),(1024,606409)]),(z1389,[(1024,1222),(1024,606409)]),(z1390,[]),(z1391,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k115 : b115.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b116 : List (List Nat × List (Nat × Nat)) := [(z1392,[(153,0),(241,0)]),(z1393,[(1024,1222),(1024,605385)]),(z1394,[(1024,202390),(1024,603141)]),(z1395,[(1024,1222),(1024,603338)]),(z1396,[(1024,767350),(1024,1222)]),(z1397,[(1024,767350),(1024,1222)]),(z1398,[(1024,201730),(1024,603338)]),(z1399,[(1024,218758),(1024,1222)]),(z1400,[(1024,1222),(1024,5314)]),(z1401,[(1024,1222),(1024,5314)]),(z1402,[(1024,1222),(1024,5314)]),(z1403,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k116 : b116.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b117 : List (List Nat × List (Nat × Nat)) := [(z1404,[(1024,1222),(1024,5314)]),(z1405,[(1024,1222),(1024,5314)]),(z1406,[(1024,1222),(1024,5314)]),(z1407,[]),(z1408,[]),(z1409,[(304,0)]),(z1410,[(1024,218758),(1024,1222)]),(z1411,[(1024,213577),(1024,1222)]),(z1412,[]),(z1413,[(1024,606409),(1024,1222)]),(z1414,[(144,0),(304,0)]),(z1415,[(128,0),(144,0),(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k117 : b117.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b118 : List (List Nat × List (Nat × Nat)) := [(z1416,[(1024,206470),(1024,1222)]),(z1417,[]),(z1418,[]),(z1419,[(144,0),(304,0)]),(z1420,[(128,0),(144,0),(304,0)]),(z1421,[(144,0),(304,0)]),(z1422,[(304,0)]),(z1423,[]),(z1424,[]),(z1425,[]),(z1426,[]),(z1427,[(249,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k118 : b118.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b119 : List (List Nat × List (Nat × Nat)) := [(z1428,[]),(z1429,[]),(z1430,[]),(z1431,[]),(z1432,[(1024,205393),(1024,3664)]),(z1433,[(1024,1222),(1024,5314)]),(z1434,[(1024,606409),(1024,1222)]),(z1435,[(1024,1222),(1024,5314)]),(z1436,[(1024,606409),(1024,1222)]),(z1437,[(1024,606409),(1024,3664)]),(z1438,[(1024,606409),(1024,1222)]),(z1439,[(1024,205393),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k119 : b119.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b120 : List (List Nat × List (Nat × Nat)) := [(z1440,[(128,0),(304,0)]),(z1441,[(128,0),(144,0),(304,0)]),(z1442,[(128,0)]),(z1443,[(128,0),(144,0),(304,0)]),(z1444,[(128,0),(304,0)]),(z1445,[(304,0)]),(z1446,[]),(z1447,[]),(z1448,[]),(z1449,[(249,0)]),(z1450,[]),(z1451,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k120 : b120.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b121 : List (List Nat × List (Nat × Nat)) := [(z1452,[(1024,1222),(1024,5314)]),(z1453,[(144,0)]),(z1454,[(1024,1222),(1024,5314)]),(z1455,[(1024,605518),(1024,201730)]),(z1456,[(1024,1222),(1024,5314)]),(z1457,[(1024,606409),(1024,1222)]),(z1458,[(1024,201730),(1024,5314)]),(z1459,[(1024,4297),(1024,3274)]),(z1460,[(1024,1222),(1024,5314)]),(z1461,[(1024,1222),(1024,5314)]),(z1462,[(1024,1222),(1024,15940)]),(z1463,[(1024,599241),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k121 : b121.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b122 : List (List Nat × List (Nat × Nat)) := [(z1464,[(1024,595145),(1024,1222)]),(z1465,[(1024,1222),(1024,5314)]),(z1466,[(1024,218758),(1024,1222)]),(z1467,[(1024,218758),(1024,1222)]),(z1468,[(1024,213577),(1024,5700)]),(z1469,[(1024,598225),(1024,5314)]),(z1470,[(96,0),(152,0),(296,0)]),(z1471,[(240,0),(296,0)]),(z1472,[(296,0)]),(z1473,[(296,0)]),(z1474,[(153,0),(240,0),(241,0)]),(z1475,[(1024,3664),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k122 : b122.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b123 : List (List Nat × List (Nat × Nat)) := [(z1476,[(1024,206409),(1024,1222)]),(z1477,[(1024,218758),(1024,1222)]),(z1478,[(1024,1222),(1024,15940)]),(z1479,[(1024,599241),(1024,1222)]),(z1480,[(1024,1222),(1024,5314)]),(z1481,[(1024,599241),(1024,1222)]),(z1482,[(1024,660694),(1024,1222)]),(z1483,[(1024,1222),(1024,5314)]),(z1484,[(1024,1222),(1024,5314)]),(z1485,[(1024,1222),(1024,5314)]),(z1486,[(1024,660694),(1024,1222)]),(z1487,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k123 : b123.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b124 : List (List Nat × List (Nat × Nat)) := [(z1488,[(1024,598218),(1024,5314)]),(z1489,[(1024,1222),(1024,5314)]),(z1490,[(1024,606409),(1024,1222)]),(z1491,[(1024,213577),(1024,1222)]),(z1492,[(1024,606409),(1024,1222)]),(z1493,[(1024,1222),(1024,5314)]),(z1494,[(1024,1222),(1024,5314)]),(z1495,[(1024,598225),(1024,1222)]),(z1496,[(1024,599241),(1024,1222)]),(z1497,[(1024,599241),(1024,3664)]),(z1498,[(1024,1222),(1024,15940)]),(z1499,[(1024,205386),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k124 : b124.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b125 : List (List Nat × List (Nat × Nat)) := [(z1500,[(128,0),(304,0)]),(z1501,[(96,0),(296,0)]),(z1502,[(96,0),(296,0)]),(z1503,[(96,0),(240,0)]),(z1504,[(1024,4681),(1024,5700)]),(z1505,[(1024,4681),(1024,5700)]),(z1506,[(1024,3654),(1024,5700)]),(z1507,[(1024,4681),(1024,5700)]),(z1508,[(1024,3654),(1024,5700)]),(z1509,[(1024,1222),(1024,5314)]),(z1510,[]),(z1511,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k125 : b125.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b126 : List (List Nat × List (Nat × Nat)) := [(z1512,[(1024,4305),(1024,5314)]),(z1513,[(1024,1222),(1024,5314)]),(z1514,[(1024,1222),(1024,5314)]),(z1515,[(1024,1222),(1024,595145)]),(z1516,[(1024,660694),(1024,1222)]),(z1517,[(1024,1222),(1024,5314)]),(z1518,[(1024,598214),(1024,595145)]),(z1519,[(1024,1222),(1024,5314)]),(z1520,[(1024,4305),(1024,5314)]),(z1521,[(1024,5314),(1024,595145)]),(z1522,[(1024,1222),(1024,5314)]),(z1523,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k126 : b126.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b127 : List (List Nat × List (Nat × Nat)) := [(z1524,[(1024,598214),(1024,595145)]),(z1525,[(1024,205382),(1024,1222)]),(z1526,[(1024,1222),(1024,5314)]),(z1527,[(1024,1222),(1024,5314)]),(z1528,[(1024,605188),(1024,3664)]),(z1529,[(1024,15940),(1024,201730)]),(z1530,[(1024,5314),(1024,201730)]),(z1531,[(1024,1222),(1024,5314)]),(z1532,[(1024,1222),(1024,5314)]),(z1533,[(1024,201730),(1024,5314)]),(z1534,[(1024,1222),(1024,15940)]),(z1535,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k127 : b127.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b128 : List (List Nat × List (Nat × Nat)) := [(z1536,[(1024,1222),(1024,5314)]),(z1537,[(1024,201730),(1024,5314)]),(z1538,[(1024,606409),(1024,1222)]),(z1539,[(1024,599241),(1024,1222)]),(z1540,[(1024,595145),(1024,1222)]),(z1541,[(128,0),(144,0),(304,0)]),(z1542,[(1024,213577),(1024,1222)]),(z1543,[(1024,218702),(1024,1222)]),(z1544,[(1024,218702),(1024,1222)]),(z1545,[(1024,213577),(1024,1222)]),(z1546,[(1024,606409),(1024,1222)]),(z1547,[(1024,218438),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k128 : b128.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b129 : List (List Nat × List (Nat × Nat)) := [(z1548,[(1024,1222),(1024,5314)]),(z1549,[(1024,660694),(1024,1222)]),(z1550,[(304,0)]),(z1551,[(104,0),(296,0)]),(z1552,[]),(z1553,[(104,0),(296,0)]),(z1554,[]),(z1555,[(1024,607433),(1024,2246)]),(z1556,[(1024,2278),(1024,5314)]),(z1557,[(1024,609606),(1024,598352)]),(z1558,[(1024,660694),(1024,5314)]),(z1559,[(1024,205393),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k129 : b129.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b130 : List (List Nat × List (Nat × Nat)) := [(z1560,[(1024,3664),(1024,5314)]),(z1561,[(1024,762058),(1024,1222)]),(z1562,[(1024,1222),(1024,5314)]),(z1563,[(1024,333014),(1024,1222)]),(z1564,[(1024,762070),(1024,598225)]),(z1565,[(1024,218474),(1024,1222)]),(z1566,[(1024,767178),(1024,1222)]),(z1567,[(1024,1222),(1024,5314)]),(z1568,[(1024,1222),(1024,5314)]),(z1569,[(1024,660682),(1024,1222)]),(z1570,[(1024,767343),(1024,1222)]),(z1571,[(1024,660682),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k130 : b130.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b131 : List (List Nat × List (Nat × Nat)) := [(z1572,[(1024,763246),(1024,1222)]),(z1573,[(1024,606409),(1024,1222)]),(z1574,[(1024,606574),(1024,1222)]),(z1575,[(1024,762070),(1024,598225)]),(z1576,[(1024,609606),(1024,1222)]),(z1577,[(1024,1222),(1024,5314)]),(z1578,[(1024,1222),(1024,5314)]),(z1579,[(1024,767350),(1024,1222)]),(z1580,[(1024,660694),(1024,1222)]),(z1581,[(1024,1222),(1024,218438)]),(z1582,[(1024,1222),(1024,5314)]),(z1583,[(1024,333014),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k131 : b131.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b132 : List (List Nat × List (Nat × Nat)) := [(z1584,[(1024,3446),(1024,205142)]),(z1585,[(1024,202390),(1024,603472)]),(z1586,[(1024,202390),(1024,595280)]),(z1587,[(1024,201730),(1024,1222)]),(z1588,[(1024,201730),(1024,1222)]),(z1589,[(1024,767350),(1024,1222)]),(z1590,[(1024,605188),(1024,1222)]),(z1591,[(1024,762070),(1024,598225)]),(z1592,[(1024,218448),(1024,1222)]),(z1593,[(1024,213366),(1024,1222)]),(z1594,[(1024,598225),(1024,1222)]),(z1595,[(1024,598218),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k132 : b132.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b133 : List (List Nat × List (Nat × Nat)) := [(z1596,[(1024,595145),(1024,1222)]),(z1597,[(1024,343254),(1024,1222)]),(z1598,[(1024,333456),(1024,1222)]),(z1599,[(1024,1222),(1024,5314)]),(z1600,[(1024,604361),(1024,2246)]),(z1601,[(1024,2278),(1024,5314)]),(z1602,[(1024,598218),(1024,1222)]),(z1603,[(1024,1222),(1024,5314)]),(z1604,[(1024,213366),(1024,1222)]),(z1605,[(1024,671046),(1024,1222)]),(z1606,[(1024,598225),(1024,1222)]),(z1607,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k133 : b133.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b134 : List (List Nat × List (Nat × Nat)) := [(z1608,[(1024,767350),(1024,1222)]),(z1609,[(1024,1222),(1024,5314)]),(z1610,[(1024,599241),(1024,1222)]),(z1611,[(1024,1222),(1024,5314)]),(z1612,[(1024,660694),(1024,1222)]),(z1613,[(1024,767350),(1024,1222)]),(z1614,[(1024,599241),(1024,1222)]),(z1615,[(1024,604526),(1024,1222)]),(z1616,[(1024,4305),(1024,5314)]),(z1617,[(1024,1222),(1024,5314)]),(z1618,[(1024,1222),(1024,5314)]),(z1619,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k134 : b134.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b135 : List (List Nat × List (Nat × Nat)) := [(z1620,[(1024,1222),(1024,5314)]),(z1621,[(1024,5314),(1024,201730)]),(z1622,[(1024,762070),(1024,598225)]),(z1623,[(1024,606402),(1024,591057)]),(z1624,[(1024,197638),(1024,1222)]),(z1625,[(1024,1222),(1024,15940)]),(z1626,[(1024,197638),(1024,1222)]),(z1627,[(1024,1222),(1024,197638)]),(z1628,[(1024,197638),(1024,1222)]),(z1629,[]),(z1630,[]),(z1631,[(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k135 : b135.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b136 : List (List Nat × List (Nat × Nat)) := [(z1632,[(1024,218758),(1024,1222)]),(z1633,[(1024,15940),(1024,1222)]),(z1634,[]),(z1635,[(1024,213577),(1024,1222)]),(z1636,[]),(z1637,[(144,0),(304,0)]),(z1638,[(1024,206564),(1024,1222)]),(z1639,[]),(z1640,[(144,0),(304,0)]),(z1641,[(144,0),(304,0)]),(z1642,[]),(z1643,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k136 : b136.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b137 : List (List Nat × List (Nat × Nat)) := [(z1644,[(144,0),(304,0)]),(z1645,[(144,0),(304,0)]),(z1646,[(144,0),(304,0)]),(z1647,[(144,0),(200,0),(304,0)]),(z1648,[(144,0)]),(z1649,[]),(z1650,[(144,0),(304,0)]),(z1651,[(144,0),(304,0)]),(z1652,[]),(z1653,[]),(z1654,[]),(z1655,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k137 : b137.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b138 : List (List Nat × List (Nat × Nat)) := [(z1656,[]),(z1657,[]),(z1658,[(248,0)]),(z1659,[(248,0),(304,0)]),(z1660,[]),(z1661,[]),(z1662,[]),(z1663,[]),(z1664,[]),(z1665,[]),(z1666,[(248,0)]),(z1667,[(249,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k138 : b138.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b139 : List (List Nat × List (Nat × Nat)) := [(z1668,[]),(z1669,[]),(z1670,[]),(z1671,[]),(z1672,[]),(z1673,[]),(z1674,[(1024,205393),(1024,3664)]),(z1675,[(1024,206564),(1024,198278)]),(z1676,[]),(z1677,[]),(z1678,[(1024,205393),(1024,1616)]),(z1679,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k139 : b139.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b140 : List (List Nat × List (Nat × Nat)) := [(z1680,[(1024,218758),(1024,1222)]),(z1681,[(1024,197638),(1024,1222)]),(z1682,[(1024,218758),(1024,1222)]),(z1683,[(1024,218758),(1024,1222)]),(z1684,[(1024,218118),(1024,382702)]),(z1685,[(1024,197638),(1024,1222)]),(z1686,[(1024,197638),(1024,592912)]),(z1687,[(1024,197638),(1024,1222)]),(z1688,[(1024,756938),(1024,197638)]),(z1689,[(1024,197638),(1024,1222)]),(z1690,[(1024,606409),(1024,1222)]),(z1691,[(1024,775369),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k140 : b140.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b141 : List (List Nat × List (Nat × Nat)) := [(z1692,[(1024,757961),(1024,3664)]),(z1693,[(1024,205538),(1024,1222)]),(z1694,[(1024,205558),(1024,1222)]),(z1695,[(1024,606409),(1024,1222)]),(z1696,[(1024,606409),(1024,1222)]),(z1697,[(1024,205393),(1024,1222)]),(z1698,[(1024,1222),(1024,197638)]),(z1699,[(144,0),(304,0)]),(z1700,[(1024,1222),(1024,201730)]),(z1701,[(1024,1222),(1024,197638)]),(z1702,[(144,0)]),(z1703,[(1024,218758),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k141 : b141.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b142 : List (List Nat × List (Nat × Nat)) := [(z1704,[(1024,197638),(1024,1222)]),(z1705,[(1024,3664),(1024,197638)]),(z1706,[(1024,197638),(1024,1222)]),(z1707,[(1024,1222),(1024,201730)]),(z1708,[(1024,1222),(1024,197638)]),(z1709,[(1024,202390),(1024,218758)]),(z1710,[(1024,201730),(1024,1222)]),(z1711,[(1024,3664),(1024,21705)]),(z1712,[(1024,342382),(1024,3274)]),(z1713,[(1024,1222),(1024,197638)]),(z1714,[(1024,677625),(1024,197638)]),(z1715,[(1024,15940),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k142 : b142.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b143 : List (List Nat × List (Nat × Nat)) := [(z1716,[(1024,775369),(1024,1222)]),(z1717,[(1024,213577),(1024,1222)]),(z1718,[(1024,213577),(1024,1222)]),(z1719,[(1024,606574),(1024,1222)]),(z1720,[(1024,1222),(1024,197638)]),(z1721,[(1024,213577),(1024,1222)]),(z1722,[(1024,197638),(1024,1222)]),(z1723,[(1024,213577),(1024,1222)]),(z1724,[(1024,213577),(1024,1222)]),(z1725,[(1024,382702),(1024,218118)]),(z1726,[]),(z1727,[(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k143 : b143.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b144 : List (List Nat × List (Nat × Nat)) := [(z1728,[]),(z1729,[(152,0),(296,0)]),(z1730,[(240,0),(296,0)]),(z1731,[(240,0)]),(z1732,[(152,0),(192,0),(296,0)]),(z1733,[(296,0)]),(z1734,[(240,0),(296,0)]),(z1735,[(296,0)]),(z1736,[(296,0)]),(z1737,[(240,0),(296,0)]),(z1738,[(1024,206564),(1024,198278)]),(z1739,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k144 : b144.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b145 : List (List Nat × List (Nat × Nat)) := [(z1740,[(241,0)]),(z1741,[(1024,198278),(1024,1254)]),(z1742,[(1024,15940),(1024,198217)]),(z1743,[(1024,1254),(1024,15940)]),(z1744,[(1024,213638),(1024,2278)]),(z1745,[(1024,205840),(1024,197638)]),(z1746,[(1024,197638),(1024,2278)]),(z1747,[(1024,3664),(1024,15940)]),(z1748,[(1024,15940),(1024,198217)]),(z1749,[(1024,1616),(1024,15938)]),(z1750,[(1024,205840),(1024,197638)]),(z1751,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k145 : b145.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b146 : List (List Nat × List (Nat × Nat)) := [(z1752,[(1024,197638),(1024,1222)]),(z1753,[(1024,218697),(1024,1222)]),(z1754,[(1024,15940),(1024,1222)]),(z1755,[(1024,205840),(1024,1222)]),(z1756,[(1024,606409),(1024,1222)]),(z1757,[(1024,218758),(1024,1222)]),(z1758,[(1024,1222),(1024,15562)]),(z1759,[(1024,213577),(1024,1222)]),(z1760,[(1024,218758),(1024,1222)]),(z1761,[(1024,775534),(1024,1222)]),(z1762,[(1024,218758),(1024,1222)]),(z1763,[(1024,2278),(1024,15594)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k146 : b146.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b147 : List (List Nat × List (Nat × Nat)) := [(z1764,[(1024,1222),(1024,15562)]),(z1765,[(1024,1222),(1024,15940)]),(z1766,[(1024,606409),(1024,1222)]),(z1767,[(1024,775369),(1024,1222)]),(z1768,[(1024,197638),(1024,1222)]),(z1769,[(1024,218758),(1024,1222)]),(z1770,[(1024,197638),(1024,1222)]),(z1771,[(1024,197638),(1024,592912)]),(z1772,[(1024,197638),(1024,2278)]),(z1773,[(1024,1222),(1024,197638)]),(z1774,[(1024,197638),(1024,1222)]),(z1775,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k147 : b147.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b148 : List (List Nat × List (Nat × Nat)) := [(z1776,[(1024,218758),(1024,1222)]),(z1777,[(1024,213577),(1024,1222)]),(z1778,[(1024,197638),(1024,1222)]),(z1779,[(1024,606409),(1024,1222)]),(z1780,[(1024,15940),(1024,1222)]),(z1781,[(1024,606409),(1024,1222)]),(z1782,[(1024,1222),(1024,197638)]),(z1783,[(1024,1222),(1024,197638)]),(z1784,[(1024,213577),(1024,1222)]),(z1785,[(1024,606409),(1024,1222)]),(z1786,[(1024,606409),(1024,3664)]),(z1787,[(1024,594121),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k148 : b148.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b149 : List (List Nat × List (Nat × Nat)) := [(z1788,[(1024,205393),(1024,1222)]),(z1789,[(1024,1222),(1024,15940)]),(z1790,[(1024,606409),(1024,1222)]),(z1791,[(1024,1222),(1024,197638)]),(z1792,[(1024,1222),(1024,15562)]),(z1793,[(1024,1222),(1024,197638)]),(z1794,[]),(z1795,[(240,0)]),(z1796,[]),(z1797,[(153,0),(241,0)]),(z1798,[(1024,1222),(1024,197638)]),(z1799,[(1024,1222),(1024,15561)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k149 : b149.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b150 : List (List Nat × List (Nat × Nat)) := [(z1800,[(1024,201730),(1024,197638)]),(z1801,[(1024,201730),(1024,197638)]),(z1802,[(1024,1222),(1024,15562)]),(z1803,[(1024,1222),(1024,197638)]),(z1804,[(1024,606409),(1024,15562)]),(z1805,[(1024,1222),(1024,197638)]),(z1806,[(1024,1222),(1024,197638)]),(z1807,[(1024,201730),(1024,1222)]),(z1808,[(144,0),(304,0)]),(z1809,[(1024,197638),(1024,1222)]),(z1810,[(144,0),(304,0)]),(z1811,[(1024,218758),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k150 : b150.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b151 : List (List Nat × List (Nat × Nat)) := [(z1812,[(1024,218758),(1024,1222)]),(z1813,[(1024,1222),(1024,218758)]),(z1814,[(1024,15940),(1024,1222)]),(z1815,[(1024,343630),(1024,1222)]),(z1816,[(1024,343630),(1024,1222)]),(z1817,[(1024,15940),(1024,1222)]),(z1818,[(1024,213577),(1024,1222)]),(z1819,[(1024,213577),(1024,1222)]),(z1820,[(1024,1222),(1024,15940)]),(z1821,[(1024,382702),(1024,1222)]),(z1822,[(1024,606409),(1024,1222)]),(z1823,[(1024,343630),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k151 : b151.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b152 : List (List Nat × List (Nat × Nat)) := [(z1824,[(1024,594121),(1024,1222)]),(z1825,[(1024,592912),(1024,1222)]),(z1826,[(1024,1222),(1024,218438)]),(z1827,[(1024,218758),(1024,1222)]),(z1828,[(1024,197638),(1024,1222)]),(z1829,[(1024,382702),(1024,1222)]),(z1830,[(1024,382690),(1024,1222)]),(z1831,[(1024,1222),(1024,197638)]),(z1832,[(1024,606409),(1024,603152)]),(z1833,[(1024,382702),(1024,218438)]),(z1834,[(1024,197638),(1024,592912)]),(z1835,[(104,0),(296,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k152 : b152.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b153 : List (List Nat × List (Nat × Nat)) := [(z1836,[(104,0),(296,0)]),(z1837,[]),(z1838,[(104,0),(296,0)]),(z1839,[(104,0),(296,0)]),(z1840,[(104,0),(240,0)]),(z1841,[(1024,197638),(1024,592912)]),(z1842,[(1024,609634),(1024,593232)]),(z1843,[(1024,592912),(1024,197638)]),(z1844,[(1024,205393),(1024,3664)]),(z1845,[(1024,592912),(1024,3664)]),(z1846,[(1024,1222),(1024,593232)]),(z1847,[(1024,757103),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k153 : b153.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b154 : List (List Nat × List (Nat × Nat)) := [(z1848,[(1024,606409),(1024,1222)]),(z1849,[(1024,606409),(1024,1222)]),(z1850,[(1024,382702),(1024,1222)]),(z1851,[(1024,606409),(1024,1222)]),(z1852,[(1024,606409),(1024,1222)]),(z1853,[(1024,218758),(1024,1222)]),(z1854,[(1024,767350),(1024,603472)]),(z1855,[(1024,606409),(1024,1222)]),(z1856,[(1024,606409),(1024,1222)]),(z1857,[(1024,767350),(1024,1222)]),(z1858,[(1024,767350),(1024,1222)]),(z1859,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k154 : b154.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b155 : List (List Nat × List (Nat × Nat)) := [(z1860,[(1024,592912),(1024,1222)]),(z1861,[(1024,603152),(1024,606409)]),(z1862,[(1024,593232),(1024,1222)]),(z1863,[(1024,606409),(1024,1222)]),(z1864,[(1024,756938),(1024,1222)]),(z1865,[(1024,767343),(1024,1222)]),(z1866,[(1024,606409),(1024,1222)]),(z1867,[(1024,758126),(1024,1222)]),(z1868,[(1024,197638),(1024,1222)]),(z1869,[(1024,606409),(1024,1222)]),(z1870,[(1024,606409),(1024,1222)]),(z1871,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k155 : b155.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b156 : List (List Nat × List (Nat × Nat)) := [(z1872,[(1024,218758),(1024,1222)]),(z1873,[(1024,755062),(1024,591184)]),(z1874,[(1024,606409),(1024,1222)]),(z1875,[(1024,755062),(1024,1222)]),(z1876,[(1024,606409),(1024,1222)]),(z1877,[(1024,775369),(1024,1222)]),(z1878,[(1024,606409),(1024,591184)]),(z1879,[(1024,609634),(1024,1222)]),(z1880,[(1024,591184),(1024,1222)]),(z1881,[(1024,606409),(1024,1222)]),(z1882,[(1024,592912),(1024,1222)]),(z1883,[(1024,606574),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k156 : b156.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b157 : List (List Nat × List (Nat × Nat)) := [(z1884,[(1024,606562),(1024,1616)]),(z1885,[(1024,362065),(1024,1222)]),(z1886,[(1024,606409),(1024,1222)]),(z1887,[(1024,374353),(1024,1222)]),(z1888,[(1024,606409),(1024,1222)]),(z1889,[(1024,606409),(1024,1222)]),(z1890,[(1024,606409),(1024,1222)]),(z1891,[(1024,1774),(1024,218118)]),(z1892,[(1024,1398),(1024,21858)]),(z1893,[(1024,606409),(1024,218118)]),(z1894,[(1024,1254),(1024,197958)]),(z1895,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k157 : b157.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b158 : List (List Nat × List (Nat × Nat)) := [(z1896,[(1024,1222),(1024,197638)]),(z1897,[(1024,1222),(1024,218438)]),(z1898,[(1024,1222),(1024,197638)]),(z1899,[(1024,677062),(1024,201730)]),(z1900,[(1024,349934),(1024,197638)]),(z1901,[(1024,197638),(1024,592912)]),(z1902,[(1024,22254),(1024,197638)]),(z1903,[(1024,2278),(1024,197638)]),(z1904,[(1024,1222),(1024,197638)]),(z1905,[(1024,1222),(1024,197638)]),(z1906,[(1024,349382),(1024,201730)]),(z1907,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k158 : b158.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b159 : List (List Nat × List (Nat × Nat)) := [(z1908,[(1024,1222),(1024,197638)]),(z1909,[(1024,1222),(1024,197638)]),(z1910,[(1024,1222),(1024,13905)]),(z1911,[(1024,1222),(1024,197638)]),(z1912,[(1024,1222),(1024,605385)]),(z1913,[(1024,1222),(1024,605385)]),(z1914,[(1024,1222),(1024,197638)]),(z1915,[(1024,1222),(1024,603472)]),(z1916,[(1024,1222),(1024,197638)]),(z1917,[(1024,1222),(1024,197638)]),(z1918,[(1024,201730),(1024,1222)]),(z1919,[(1024,201730),(1024,603472)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k159 : b159.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b160 : List (List Nat × List (Nat × Nat)) := [(z1920,[(1024,606409),(1024,1222)]),(z1921,[(1024,201730),(1024,591184)]),(z1922,[(1024,1222),(1024,218758)]),(z1923,[(1024,15734),(1024,1222)]),(z1924,[(1024,592912),(1024,1222)]),(z1925,[(1024,15940),(1024,1222)]),(z1926,[(1024,592912),(1024,1222)]),(z1927,[(1024,213577),(1024,1222)]),(z1928,[(1024,213577),(1024,1222)]),(z1929,[(1024,213577),(1024,1222)]),(z1930,[(1024,343630),(1024,1222)]),(z1931,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k160 : b160.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b161 : List (List Nat × List (Nat × Nat)) := [(z1932,[(1024,197638),(1024,1222)]),(z1933,[(1024,604361),(1024,603152)]),(z1934,[(1024,594121),(1024,197638)]),(z1935,[(184,0),(1024,197638),(1024,238608)]),(z1936,[(1024,1222),(1024,593098)]),(z1937,[(1024,593263),(1024,1222)]),(z1938,[(1024,343630),(1024,1222)]),(z1939,[(1024,603472),(1024,1222)]),(z1940,[(1024,1222),(1024,197638)]),(z1941,[(1024,1222),(1024,15717)]),(z1942,[(1024,343630),(1024,1222)]),(z1943,[(1024,767350),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k161 : b161.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b162 : List (List Nat × List (Nat × Nat)) := [(z1944,[(1024,603472),(1024,1222)]),(z1945,[(1024,213577),(1024,1222)]),(z1946,[(1024,377422),(1024,1222)]),(z1947,[(1024,603472),(1024,1222)]),(z1948,[(1024,603505),(1024,1222)]),(z1949,[(1024,1222),(1024,197638)]),(z1950,[(1024,767350),(1024,1222)]),(z1951,[(1024,594286),(1024,1222)]),(z1952,[(1024,604361),(1024,1222)]),(z1953,[(1024,197638),(1024,1222)]),(z1954,[(1024,197638),(1024,1222)]),(z1955,[(1024,604361),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k162 : b162.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b163 : List (List Nat × List (Nat × Nat)) := [(z1956,[(1024,606409),(1024,1222)]),(z1957,[(1024,377410),(1024,1222)]),(z1958,[(1024,591184),(1024,1222)]),(z1959,[(1024,2278),(1024,197638)]),(z1960,[(1024,1222),(1024,197638)]),(z1961,[(1024,1222),(1024,15940)]),(z1962,[(1024,1222),(1024,197638)]),(z1963,[(1024,1222),(1024,197638),(1024,592911)]),(z1964,[(1024,197638),(1024,1222)]),(z1965,[(1024,1222),(1024,5314)]),(z1966,[(1024,1222),(1024,5314)]),(z1967,[(1024,15940),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k163 : b163.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b164 : List (List Nat × List (Nat × Nat)) := [(z1968,[(1024,197638),(1024,1222)]),(z1969,[(1024,213577),(1024,1222)]),(z1970,[(1024,15940),(1024,1222)]),(z1971,[(1024,1222),(1024,5314)]),(z1972,[(1024,1222),(1024,5314)]),(z1973,[(1024,5314),(1024,1222)]),(z1974,[(1024,5314),(1024,1222)]),(z1975,[(1024,197638),(1024,1222)]),(z1976,[(1024,15686),(1024,1222)]),(z1977,[(1024,1222),(1024,5314)]),(z1978,[(1024,197638),(1024,1222)]),(z1979,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k164 : b164.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b165 : List (List Nat × List (Nat × Nat)) := [(z1980,[(1024,5314),(1024,1222)]),(z1981,[(1024,15686),(1024,1222)]),(z1982,[(1024,197638),(1024,1222)]),(z1983,[(1024,1222),(1024,5314)]),(z1984,[(1024,1222),(1024,5314)]),(z1985,[(1024,660694),(1024,1222)]),(z1986,[(144,0),(304,0)]),(z1987,[(1024,5314),(1024,1222)]),(z1988,[(304,0)]),(z1989,[(1024,5314),(1024,1222)]),(z1990,[(1024,5314),(1024,1222)]),(z1991,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k165 : b165.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b166 : List (List Nat × List (Nat × Nat)) := [(z1992,[(144,0),(304,0)]),(z1993,[(1024,218758),(1024,1222)]),(z1994,[(1024,197638),(1024,1222)]),(z1995,[(1024,213577),(1024,1222)]),(z1996,[(1024,197638),(1024,1222)]),(z1997,[(1024,1222),(1024,5314)]),(z1998,[(1024,218758),(1024,1222)]),(z1999,[(1024,197638),(1024,1222)]),(z2000,[(1024,218758),(1024,1222)]),(z2001,[(1024,218758),(1024,1222)]),(z2002,[]),(z2003,[(304,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k166 : b166.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b167 : List (List Nat × List (Nat × Nat)) := [(z2004,[(104,0),(296,0)]),(z2005,[(104,0),(296,0)]),(z2006,[]),(z2007,[(104,0),(296,0)]),(z2008,[(104,0),(240,0)]),(z2009,[(1024,197638),(1024,592912)]),(z2010,[(1024,5314),(1024,593105)]),(z2011,[(1024,197638),(1024,592912)]),(z2012,[(1024,3664),(1024,5314)]),(z2013,[(1024,592912),(1024,3664)]),(z2014,[(1024,5314),(1024,1222)]),(z2015,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k167 : b167.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b168 : List (List Nat × List (Nat × Nat)) := [(z2016,[(1024,197638),(1024,1222)]),(z2017,[(1024,218758),(1024,1222)]),(z2018,[(1024,1222),(1024,5314)]),(z2019,[(1024,1222),(1024,5314)]),(z2020,[(1024,606409),(1024,1222)]),(z2021,[(1024,660694),(1024,1222)]),(z2022,[(1024,1222),(1024,5314)]),(z2023,[(1024,606409),(1024,1222)]),(z2024,[(1024,1222),(1024,5314)]),(z2025,[(1024,660694),(1024,1222)]),(z2026,[(1024,197638),(1024,1222)]),(z2027,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k168 : b168.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b169 : List (List Nat × List (Nat × Nat)) := [(z2028,[(1024,5314),(1024,1222)]),(z2029,[(1024,5314),(1024,1222)]),(z2030,[(1024,5314),(1024,1222)]),(z2031,[(1024,660682),(1024,1222)]),(z2032,[(1024,5314),(1024,1222)]),(z2033,[(1024,1222),(1024,197638)]),(z2034,[(1024,5314),(1024,1222)]),(z2035,[(1024,197638),(1024,1222)]),(z2036,[(1024,1222),(1024,5314)]),(z2037,[(1024,1222),(1024,5314)]),(z2038,[(1024,5314),(1024,1222)]),(z2039,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k169 : b169.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b170 : List (List Nat × List (Nat × Nat)) := [(z2040,[(1024,1222),(1024,5314)]),(z2041,[(1024,606409),(1024,1222)]),(z2042,[(1024,1222),(1024,5314)]),(z2043,[(1024,5314),(1024,591057)]),(z2044,[(1024,1222),(1024,5314)]),(z2045,[(1024,591057),(1024,1222)]),(z2046,[(1024,5314),(1024,1222)]),(z2047,[(1024,197638),(1024,1222)]),(z2048,[(1024,606409),(1024,3664)]),(z2049,[(1024,197638),(1024,1222)]),(z2050,[(1024,5314),(1024,1222)]),(z2051,[(1024,205393),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k170 : b170.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b171 : List (List Nat × List (Nat × Nat)) := [(z2052,[(1024,1222),(1024,5314)]),(z2053,[(1024,606409),(1024,1222)]),(z2054,[(1024,606405),(1024,1222)]),(z2055,[(104,0),(152,0),(296,0)]),(z2056,[(240,0),(296,0)]),(z2057,[(296,0)]),(z2058,[(153,0),(240,0),(241,0)]),(z2059,[(1024,1222),(1024,5314)]),(z2060,[(1024,1222),(1024,5314)]),(z2061,[(1024,1222),(1024,5314)]),(z2062,[(1024,1222),(1024,5314)]),(z2063,[(1024,3664),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k171 : b171.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b172 : List (List Nat × List (Nat × Nat)) := [(z2064,[(1024,200706),(1024,197637)]),(z2065,[(1024,197636),(1024,199682)]),(z2066,[(1024,1222),(1024,5314)]),(z2067,[(1024,201730),(1024,5314)]),(z2068,[(1024,1221),(1024,197637)]),(z2069,[(1024,1222),(1024,5314)]),(z2070,[(1024,201730),(1024,5314)]),(z2071,[(1024,197636),(1024,1220)]),(z2072,[(1024,218128),(1024,1222)]),(z2073,[(1024,15574),(1024,1222)]),(z2074,[(1024,1222),(1024,5314)]),(z2075,[(1024,1222),(1024,15562)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k172 : b172.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b173 : List (List Nat × List (Nat × Nat)) := [(z2076,[(1024,1222),(1024,5314)]),(z2077,[(1024,213577),(1024,1222)]),(z2078,[(1024,197638),(1024,1222)]),(z2079,[(1024,197638),(1024,1222)]),(z2080,[(1024,595145),(1024,1222)]),(z2081,[(1024,1222),(1024,5314)]),(z2082,[(1024,5314),(1024,1222)]),(z2083,[(1024,213577),(1024,5322)]),(z2084,[(1024,598225),(1024,5314)]),(z2085,[(1024,591057),(1024,5314)]),(z2086,[(184,0),(1024,197638),(1024,232464)]),(z2087,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k173 : b173.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b174 : List (List Nat × List (Nat × Nat)) := [(z2088,[(1024,197638),(1024,1222)]),(z2089,[(1024,213577),(1024,1222)]),(z2090,[(1024,5314),(1024,1222)]),(z2091,[(1024,197638),(1024,1222)]),(z2092,[(1024,1222),(1024,15557)]),(z2093,[(1024,1222),(1024,5314)]),(z2094,[(1024,1222),(1024,5314)]),(z2095,[(1024,1222),(1024,15940)]),(z2096,[(1024,213577),(1024,1222)]),(z2097,[(1024,213577),(1024,1222)]),(z2098,[(1024,1222),(1024,5314)]),(z2099,[(1024,598225),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k174 : b174.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b175 : List (List Nat × List (Nat × Nat)) := [(z2100,[(1024,197638),(1024,1222)]),(z2101,[(1024,1222),(1024,5314)]),(z2102,[(1024,197638),(1024,1222)]),(z2103,[(1024,5314),(1024,1222)]),(z2104,[(1024,197638),(1024,1222)]),(z2105,[(1024,5314),(1024,1222)]),(z2106,[(1024,197638),(1024,1222)]),(z2107,[(1024,5314),(1024,1222)]),(z2108,[(1024,213570),(1024,1222)]),(z2109,[(1024,1222),(1024,5314)]),(z2110,[(184,0),(1024,2633),(1024,5700)]),(z2111,[(1024,2630),(1024,5699)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k175 : b175.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b176 : List (List Nat × List (Nat × Nat)) := [(z2112,[(1024,3281),(1024,5314)]),(z2113,[(1024,2278),(1024,5314)]),(z2114,[(1024,1222),(1024,5314)]),(z2115,[(1024,1222),(1024,5314)]),(z2116,[(1024,1222),(1024,5314)]),(z2117,[(1024,197638),(1024,1222)]),(z2118,[(1024,1222),(1024,660694),(1024,5314)]),(z2119,[(1024,197636),(1024,199682)]),(z2120,[(144,0),(304,0)]),(z2121,[(1024,218758),(1024,1222)]),(z2122,[(1024,15940),(1024,1222)]),(z2123,[(1024,333540),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k176 : b176.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b177 : List (List Nat × List (Nat × Nat)) := [(z2124,[(1024,5314),(1024,1222)]),(z2125,[(1024,606409),(1024,1222)]),(z2126,[(1024,606409),(1024,1222)]),(z2127,[(1024,1222),(1024,5314)]),(z2128,[(1024,15940),(1024,1222)]),(z2129,[(1024,5314),(1024,1222)]),(z2130,[(1024,218758),(1024,1222)]),(z2131,[(1024,197638),(1024,1222)]),(z2132,[(1024,213577),(1024,1222)]),(z2133,[(1024,197638),(1024,1222)]),(z2134,[(1024,606409),(1024,1222)]),(z2135,[(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k177 : b177.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b178 : List (List Nat × List (Nat × Nat)) := [(z2136,[(1024,197638),(1024,1222)]),(z2137,[(1024,1222),(1024,5314)]),(z2138,[(1024,1222),(1024,5314)]),(z2139,[(1024,607433),(1024,2246)]),(z2140,[(1024,607426),(1024,2246)]),(z2141,[(1024,2278),(1024,5314)]),(z2142,[(1024,2278),(1024,5314)]),(z2143,[(1024,1222),(1024,598352)]),(z2144,[(1024,1222),(1024,5314)]),(z2145,[(1024,757062),(1024,1222)]),(z2146,[(1024,5314),(1024,1222)]),(z2147,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k178 : b178.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b179 : List (List Nat × List (Nat × Nat)) := [(z2148,[(1024,767350),(1024,1222)]),(z2149,[(1024,767350),(1024,1222)]),(z2150,[(1024,1222),(1024,5314)]),(z2151,[(1024,660694),(1024,1222)]),(z2152,[(1024,660694),(1024,1222)]),(z2153,[(1024,767350),(1024,1222)]),(z2154,[(1024,606409),(1024,1222)]),(z2155,[(1024,606574),(1024,1222)]),(z2156,[(1024,197638),(1024,1222)]),(z2157,[(1024,593232),(1024,1222)]),(z2158,[(1024,5314),(1024,1222)]),(z2159,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k179 : b179.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b180 : List (List Nat × List (Nat × Nat)) := [(z2160,[(1024,591057),(1024,1222)]),(z2161,[(1024,606409),(1024,1222)]),(z2162,[(1024,1222),(1024,5314)]),(z2163,[(1024,775369),(1024,1222)]),(z2164,[(1024,775534),(1024,1222)]),(z2165,[(1024,5314),(1024,1222)]),(z2166,[(1024,606562),(1024,1222)]),(z2167,[(1024,197638),(1024,1222)]),(z2168,[(1024,197638),(1024,1222)]),(z2169,[(1024,1222),(1024,197638)]),(z2170,[(1024,1222),(1024,197638)]),(z2171,[(1024,5314),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k180 : b180.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b181 : List (List Nat × List (Nat × Nat)) := [(z2172,[(1024,592912),(1024,1222)]),(z2173,[(1024,332816),(1024,1222)]),(z2174,[(1024,197638),(1024,1222)]),(z2175,[(168,0),(192,0),(376,0)]),(z2176,[(1024,197638),(1024,1222)]),(z2177,[(1024,762070),(1024,598225)]),(z2178,[(1024,606409),(1024,1222)]),(z2179,[(168,0),(192,0),(376,0)]),(z2180,[(168,0),(192,0),(376,0)]),(z2181,[(168,0),(192,0),(376,0)]),(z2182,[(168,0),(192,0)]),(z2183,[(168,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k181 : b181.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b182 : List (List Nat × List (Nat × Nat)) := [(z2184,[(168,0),(192,0),(376,0)]),(z2185,[(168,0),(192,0),(376,0)]),(z2186,[(192,0),(376,0)]),(z2187,[(376,0)]),(z2188,[]),(z2189,[]),(z2190,[]),(z2191,[(313,0)]),(z2192,[(1024,382702),(1024,218758)]),(z2193,[]),(z2194,[]),(z2195,[(1024,382702),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k182 : b182.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b183 : List (List Nat × List (Nat × Nat)) := [(z2196,[(1024,606409),(1024,1222)]),(z2197,[(1024,218758),(1024,1222)]),(z2198,[(1024,218758),(1024,1222)]),(z2199,[(1024,218758),(1024,1222)]),(z2200,[(1024,382702),(1024,218758)]),(z2201,[(1024,382702),(1024,1222)]),(z2202,[(1024,677062),(1024,606409)]),(z2203,[(1024,218758),(1024,1222)]),(z2204,[(1024,775369),(1024,3664)]),(z2205,[(1024,205558),(1024,1222)]),(z2206,[(1024,606409),(1024,1222)]),(z2207,[(168,0),(192,0),(376,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k183 : b183.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b184 : List (List Nat × List (Nat × Nat)) := [(z2208,[(1024,1222),(1024,218758)]),(z2209,[(192,0)]),(z2210,[(1024,218758),(1024,1222)]),(z2211,[(1024,382702),(1024,201730)]),(z2212,[(1024,677062),(1024,218758)]),(z2213,[(1024,1222),(1024,218758)]),(z2214,[(1024,202390),(1024,218758)]),(z2215,[(1024,218758),(1024,1222)]),(z2216,[(1024,213577),(1024,1222)]),(z2217,[(1024,343630),(1024,1222)]),(z2218,[(1024,213577),(1024,1222)]),(z2219,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k184 : b184.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b185 : List (List Nat × List (Nat × Nat)) := [(z2220,[(168,0),(376,0)]),(z2221,[(128,0),(200,0),(368,0)]),(z2222,[(128,0),(368,0)]),(z2223,[(128,0),(304,0),(368,0)]),(z2224,[(1024,382702),(1024,218758)]),(z2225,[(368,0)]),(z2226,[(201,0),(304,0),(305,0)]),(z2227,[(1024,252550),(1024,2278)]),(z2228,[(1024,343630),(1024,15940)]),(z2229,[(1024,2278),(1024,15940)]),(z2230,[(1024,213638),(1024,2278)]),(z2231,[(1024,15940),(1024,213577)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k185 : b185.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b186 : List (List Nat × List (Nat × Nat)) := [(z2232,[(1024,3664),(1024,15940)]),(z2233,[(1024,382542),(1024,1222)]),(z2234,[(1024,1222),(1024,15940)]),(z2235,[(1024,218758),(1024,1222)]),(z2236,[(1024,1222),(1024,15940)]),(z2237,[(1024,213577),(1024,1222)]),(z2238,[(1024,218758),(1024,1222)]),(z2239,[(1024,382702),(1024,1222)]),(z2240,[(1024,218758),(1024,1222)]),(z2241,[(1024,2278),(1024,15940)]),(z2242,[(1024,1222),(1024,15940)]),(z2243,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k186 : b186.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b187 : List (List Nat × List (Nat × Nat)) := [(z2244,[(1024,213577),(1024,1222)]),(z2245,[(1024,218758),(1024,382702),(1024,1222)]),(z2246,[(1024,1222),(1024,606409)]),(z2247,[(1024,15940),(1024,213577)]),(z2248,[(1024,1222),(1024,15940)]),(z2249,[(1024,213577),(1024,1222)]),(z2250,[(1024,1222),(1024,213577),(1024,15940)]),(z2251,[(1024,213577),(1024,1222)]),(z2252,[(1024,606409),(1024,3664)]),(z2253,[(1024,205393),(1024,1222)]),(z2254,[(1024,606409),(1024,1222)]),(z2255,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k187 : b187.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b188 : List (List Nat × List (Nat × Nat)) := [(z2256,[]),(z2257,[(130,0),(201,0),(305,0)]),(z2258,[(1024,1222),(1024,605385)]),(z2259,[(1024,382702),(1024,201730)]),(z2260,[(1024,605188),(1024,3664)]),(z2261,[(1024,234499),(1024,201730)]),(z2262,[(1024,15940),(1024,201730)]),(z2263,[(1024,1222),(1024,15940)]),(z2264,[(1024,1222),(1024,15940)]),(z2265,[(1024,201730),(1024,15940)]),(z2266,[(1024,218758),(1024,1222)]),(z2267,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k188 : b188.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b189 : List (List Nat × List (Nat × Nat)) := [(z2268,[(1024,382702),(1024,1222)]),(z2269,[(1024,343630),(1024,1222)]),(z2270,[(1024,218758),(1024,1222)]),(z2271,[(1024,382702),(1024,1222)]),(z2272,[(1024,382702),(1024,218438)]),(z2273,[(144,0),(368,0)]),(z2274,[]),(z2275,[(144,0),(368,0)]),(z2276,[(144,0),(146,0),(169,0),(185,0),(201,0),(304,0),(305,0),(314,0)]),(z2277,[(1024,382548),(1024,3664)]),(z2278,[(1024,607465),(1024,2278)]),(z2279,[(1024,767350),(1024,603472)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k189 : b189.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b190 : List (List Nat × List (Nat × Nat)) := [(z2280,[(1024,205393),(1024,3664)]),(z2281,[(1024,767350),(1024,1222)]),(z2282,[(1024,382702),(1024,1222)]),(z2283,[(1024,767350),(1024,1222)]),(z2284,[(1024,606409),(1024,1222)]),(z2285,[(1024,218758),(1024,1222)]),(z2286,[(1024,767350),(1024,603472)]),(z2287,[(1024,767350),(1024,1222)]),(z2288,[(1024,1222),(1024,606409)]),(z2289,[(1024,767350),(1024,1222)]),(z2290,[(1024,606409),(1024,1222)]),(z2291,[(1024,1222),(1024,606409)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k190 : b190.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b191 : List (List Nat × List (Nat × Nat)) := [(z2292,[(1024,606409),(1024,603472)]),(z2293,[(1024,603472),(1024,1222)]),(z2294,[(1024,1222),(1024,603472)]),(z2295,[(1024,1222),(1024,603472),(1024,606409)]),(z2296,[(1024,606409),(1024,1222)]),(z2297,[(1024,606574),(1024,3664)]),(z2298,[(1024,374353),(1024,1222)]),(z2299,[(1024,767350),(1024,1222)]),(z2300,[(1024,2278),(1024,218438)]),(z2301,[(1024,218438),(1024,1774),(1024,606409)]),(z2302,[(1024,1222),(1024,606409)]),(z2303,[(1024,1222),(1024,605385)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k191 : b191.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b192 : List (List Nat × List (Nat × Nat)) := [(z2304,[(1024,3446),(1024,205142)]),(z2305,[(1024,202390),(1024,603472)]),(z2306,[(1024,1222),(1024,603472)]),(z2307,[(1024,767350),(1024,1222)]),(z2308,[(1024,201730),(1024,603472)]),(z2309,[(1024,15940),(1024,1222)]),(z2310,[(1024,213577),(1024,1222)]),(z2311,[(1024,3664),(1024,15940)]),(z2312,[(1024,604393),(1024,2278)]),(z2313,[(1024,1222),(1024,15940)]),(z2314,[(1024,767350),(1024,1222)]),(z2315,[(1024,343630),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k192 : b192.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b193 : List (List Nat × List (Nat × Nat)) := [(z2316,[(1024,377422),(1024,1222)]),(z2317,[(1024,603472),(1024,1222)]),(z2318,[(1024,603505),(1024,1222)]),(z2319,[(1024,1222),(1024,603338),(1024,604361)]),(z2320,[(1024,201730),(1024,234499)]),(z2321,[(1024,218758),(1024,1222)]),(z2322,[(1024,1222),(1024,5314)]),(z2323,[(1024,5314),(1024,1222)]),(z2324,[(1024,660694),(1024,1222)]),(z2325,[(168,0),(192,0),(376,0)]),(z2326,[(1024,218758),(1024,1222)]),(z2327,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k193 : b193.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b194 : List (List Nat × List (Nat × Nat)) := [(z2328,[(1024,218758),(1024,1222)]),(z2329,[(1024,218758),(1024,1222)]),(z2330,[(168,0),(376,0)]),(z2331,[(144,0),(368,0)]),(z2332,[]),(z2333,[(144,0),(368,0)]),(z2334,[(144,0),(146,0),(169,0),(185,0),(201,0),(304,0),(305,0),(314,0)]),(z2335,[(1024,382702),(1024,3664)]),(z2336,[(1024,2278),(1024,5314)]),(z2337,[(1024,5314),(1024,598225)]),(z2338,[(1024,3664),(1024,5314)]),(z2339,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k194 : b194.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b195 : List (List Nat × List (Nat × Nat)) := [(z2340,[(1024,218758),(1024,1222)]),(z2341,[(1024,1222),(1024,5314)]),(z2342,[(1024,606409),(1024,1222)]),(z2343,[(1024,660694),(1024,1222)]),(z2344,[(1024,1222),(1024,5314)]),(z2345,[(1024,1222),(1024,5314)]),(z2346,[(1024,660694),(1024,1222)]),(z2347,[(1024,606409),(1024,1222)]),(z2348,[(1024,1222),(1024,5314)]),(z2349,[(1024,5314),(1024,598225)]),(z2350,[(1024,1222),(1024,5314)]),(z2351,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k195 : b195.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b196 : List (List Nat × List (Nat × Nat)) := [(z2352,[(1024,1222),(1024,598225),(1024,5314)]),(z2353,[(1024,606409),(1024,1222)]),(z2354,[(1024,606409),(1024,3664)]),(z2355,[(1024,205393),(1024,1222)]),(z2356,[(1024,660694),(1024,1222)]),(z2357,[(128,0),(368,0)]),(z2358,[(128,0),(130,0),(169,0),(185,0),(201,0),(304,0),(305,0),(314,0)]),(z2359,[(1024,1222),(1024,5314)]),(z2360,[(1024,1222),(1024,5314)]),(z2361,[(1024,605518),(1024,201730)]),(z2362,[(1024,5314),(1024,201730)]),(z2363,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k196 : b196.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b197 : List (List Nat × List (Nat × Nat)) := [(z2364,[(1024,1222),(1024,5314)]),(z2365,[(1024,201730),(1024,5314)]),(z2366,[(1024,1222),(1024,15940)]),(z2367,[(1024,343630),(1024,1222)]),(z2368,[(1024,213577),(1024,5700)]),(z2369,[(1024,598225),(1024,5314)]),(z2370,[(1024,3664),(1024,15940)]),(z2371,[(1024,2278),(1024,5314)]),(z2372,[(1024,1222),(1024,15940)]),(z2373,[(1024,660694),(1024,1222)]),(z2374,[(1024,213577),(1024,1222)]),(z2375,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k197 : b197.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b198 : List (List Nat × List (Nat × Nat)) := [(z2376,[(1024,1222),(1024,5314)]),(z2377,[(1024,598225),(1024,1222)]),(z2378,[(1024,1222),(1024,598218),(1024,5314)]),(z2379,[(96,0),(240,0),(1024,4681),(1024,5700)]),(z2380,[(96,0),(1024,3654),(1024,5700)]),(z2381,[(1024,4305),(1024,5314)]),(z2382,[(1024,2278),(1024,5314)]),(z2383,[(1024,1222),(1024,595145),(1024,5314)]),(z2384,[(1024,15940),(1024,201730)]),(z2385,[(80,0),(1024,5314),(1024,201730)]),(z2386,[(1024,606409),(1024,1222)]),(z2387,[(1024,1222),(1024,598225)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k198 : b198.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b199 : List (List Nat × List (Nat × Nat)) := [(z2388,[(1024,1222),(1024,5314)]),(z2389,[(1024,609606),(1024,598352)]),(z2390,[(1024,660694),(1024,5314)]),(z2391,[(1024,603472),(1024,3664)]),(z2392,[(1024,598225),(1024,3664)]),(z2393,[(1024,767190),(1024,2246)]),(z2394,[(1024,2278),(1024,5314)]),(z2395,[(1024,1222),(1024,598352)]),(z2396,[(1024,1222),(1024,5314)]),(z2397,[(1024,767350),(1024,1222)]),(z2398,[(1024,660694),(1024,1222)]),(z2399,[(1024,660694),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k199 : b199.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b200 : List (List Nat × List (Nat × Nat)) := [(z2400,[(1024,767350),(1024,1222)]),(z2401,[(1024,660694),(1024,1222)]),(z2402,[(1024,767350),(1024,1222)]),(z2403,[(1024,767350),(1024,201730)]),(z2404,[(1024,201730),(1024,234499)]),(z2405,[(1024,234499),(1024,5314)]),(z2406,[(1024,197638),(1024,1222)]),(z2407,[(1024,15940),(1024,1222)]),(z2408,[(1024,197638),(1024,1222)]),(z2409,[(192,0),(376,0)]),(z2410,[(1024,1222),(1024,218758)]),(z2411,[(1024,15940),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k200 : b200.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b201 : List (List Nat × List (Nat × Nat)) := [(z2412,[(1024,218758),(1024,1222)]),(z2413,[(1024,197638),(1024,1222)]),(z2414,[(1024,382702),(1024,218118)]),(z2415,[(144,0),(200,0),(368,0)]),(z2416,[(144,0),(368,0)]),(z2417,[(144,0),(368,0)]),(z2418,[(144,0),(304,0),(368,0)]),(z2419,[]),(z2420,[(146,0),(201,0),(305,0)]),(z2421,[(1024,382702),(1024,3664)]),(z2422,[(144,0),(1024,239332),(1024,218758)]),(z2423,[(144,0),(368,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k201 : b201.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b202 : List (List Nat × List (Nat × Nat)) := [(z2424,[(144,0),(146,0),(201,0),(304,0),(305,0)]),(z2425,[(1024,238162),(1024,2640)]),(z2426,[(1024,252550),(1024,2278)]),(z2427,[(1024,197638),(1024,592912)]),(z2428,[(1024,231430),(1024,2278)]),(z2429,[(1024,198278),(1024,1254)]),(z2430,[(1024,197638),(1024,592912)]),(z2431,[(1024,592912),(1024,3664)]),(z2432,[(1024,197638),(1024,1222)]),(z2433,[(1024,1222),(1024,197638)]),(z2434,[(1024,218758),(1024,1222)]),(z2435,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k202 : b202.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b203 : List (List Nat × List (Nat × Nat)) := [(z2436,[(1024,218758),(1024,1222)]),(z2437,[(1024,382702),(1024,1222)]),(z2438,[(1024,606409),(1024,197638)]),(z2439,[(1024,197638),(1024,2278)]),(z2440,[(1024,1222),(1024,197638)]),(z2441,[(1024,197638),(1024,1222)]),(z2442,[(1024,218758),(1024,1222)]),(z2443,[(1024,218758),(1024,382702),(1024,1222)]),(z2444,[(1024,606409),(1024,1222)]),(z2445,[(1024,197638),(1024,1222)]),(z2446,[(1024,197638),(1024,592912)]),(z2447,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k203 : b203.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b204 : List (List Nat × List (Nat × Nat)) := [(z2448,[(1024,197638),(1024,1222)]),(z2449,[(1024,1222),(1024,197638),(1024,592912)]),(z2450,[(1024,606409),(1024,1222)]),(z2451,[(1024,3664),(1024,197638)]),(z2452,[(1024,205393),(1024,1222)]),(z2453,[(1024,606409),(1024,1222)]),(z2454,[(1024,1222),(1024,197638)]),(z2455,[(1024,197638),(1024,1222)]),(z2456,[(1024,3664),(1024,197638)]),(z2457,[(1024,201730),(1024,197638)]),(z2458,[(1024,1222),(1024,197638)]),(z2459,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k204 : b204.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b205 : List (List Nat × List (Nat × Nat)) := [(z2460,[(1024,201730),(1024,1222)]),(z2461,[(1024,213577),(1024,1222)]),(z2462,[(1024,343630),(1024,1222)]),(z2463,[(1024,3664),(1024,15940)]),(z2464,[(240,0),(1024,15940),(1024,213577)]),(z2465,[(1024,2640),(1024,15939)]),(z2466,[(240,0),(1024,238608),(1024,197638)]),(z2467,[(1024,2278),(1024,15594)]),(z2468,[(1024,231430),(1024,2278)]),(z2469,[(1024,1254),(1024,15940)]),(z2470,[(1024,197638),(1024,2278)]),(z2471,[(1024,1222),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k205 : b205.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b206 : List (List Nat × List (Nat × Nat)) := [(z2472,[(1024,1222),(1024,197638)]),(z2473,[(1024,213577),(1024,1222)]),(z2474,[(1024,15940),(1024,1222)]),(z2475,[(1024,197638),(1024,1222)]),(z2476,[(1024,592912),(1024,1222)]),(z2477,[(1024,1222),(1024,213577),(1024,15562)]),(z2478,[(1024,1222),(1024,197638),(1024,592912)]),(z2479,[(1024,197638),(1024,201730)]),(z2480,[(1024,234499),(1024,197638)]),(z2481,[(1024,606409),(1024,1222)]),(z2482,[(1024,592912),(1024,1222)]),(z2483,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k206 : b206.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b207 : List (List Nat × List (Nat × Nat)) := [(z2484,[(1024,606409),(1024,603152)]),(z2485,[(1024,606409),(1024,197638)]),(z2486,[(1024,609634),(1024,593232)]),(z2487,[(104,0),(240,0),(1024,592912),(1024,197638)]),(z2488,[(1024,603472),(1024,3664)]),(z2489,[(1024,592912),(1024,3664)]),(z2490,[(1024,607465),(1024,2278)]),(z2491,[(1024,607465),(1024,2278)]),(z2492,[(1024,1222),(1024,593232)]),(z2493,[(1024,1222),(1024,197638)]),(z2494,[(1024,767350),(1024,1222)]),(z2495,[(1024,1222),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k207 : b207.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b208 : List (List Nat × List (Nat × Nat)) := [(z2496,[(1024,1222),(1024,603472)]),(z2497,[(1024,197638),(1024,1222)]),(z2498,[(1024,197638),(1024,1222)]),(z2499,[(1024,606409),(1024,1222)]),(z2500,[(1024,1222),(1024,603472),(1024,606409)]),(z2501,[(1024,1222),(1024,591184),(1024,606409)]),(z2502,[(1024,2278),(1024,197638)]),(z2503,[(1024,1222),(1024,197638),(1024,592912)]),(z2504,[(1024,5314),(1024,1222)]),(z2505,[(1024,197638),(1024,1222)]),(z2506,[(1024,1222),(1024,5314)]),(z2507,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k208 : b208.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b209 : List (List Nat × List (Nat × Nat)) := [(z2508,[(1024,5314),(1024,593105)]),(z2509,[(104,0),(240,0),(1024,197638),(1024,592912)]),(z2510,[(1024,598225),(1024,3664)]),(z2511,[(1024,592912),(1024,3664)]),(z2512,[(1024,2278),(1024,5314)]),(z2513,[(1024,2278),(1024,5314)]),(z2514,[(1024,1222),(1024,5314)]),(z2515,[(1024,197638),(1024,1222)]),(z2516,[(1024,660694),(1024,1222)]),(z2517,[(1024,197638),(1024,1222)]),(z2518,[(1024,5314),(1024,1222)]),(z2519,[(1024,197638),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k209 : b209.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b210 : List (List Nat × List (Nat × Nat)) := [(z2520,[(1024,5314),(1024,1222)]),(z2521,[(1024,197638),(1024,1222)]),(z2522,[(1024,1222),(1024,598225),(1024,5314)]),(z2523,[(1024,1222),(1024,591057),(1024,5314)]),(z2524,[(1024,197637),(1024,200706)]),(z2525,[(80,0),(1024,197636),(1024,199682)]),(z2526,[(168,0),(192,0),(1024,382702),(1024,218758)]),(z2527,[(168,0),(192,0),(448,0)]),(z2528,[(168,0),(170,0),(192,0),(194,0),(217,0),(241,0),(257,0),(376,0),(377,0),(386,0)]),(z2529,[(168,0),(1024,382702),(1024,3664)]),(z2530,[(1024,252550),(1024,2278)]),(z2531,[(1024,218758),(1024,382702),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k210 : b210.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b211 : List (List Nat × List (Nat × Nat)) := [(z2532,[(1024,1222),(1024,606409)]),(z2533,[(152,0),(1024,201730),(1024,218758)]),(z2534,[(128,0),(304,0),(1024,15940),(1024,213577)]),(z2535,[(128,0),(1024,343630),(1024,3664)]),(z2536,[(1024,2278),(1024,15940)]),(z2537,[(1024,1222),(1024,213577),(1024,15940)]),(z2538,[(1024,15940),(1024,201730)]),(z2539,[(1024,767350),(1024,603472)]),(z2540,[(1024,205393),(1024,3664)]),(z2541,[(1024,767383),(1024,2278)]),(z2542,[(1024,1222),(1024,603472),(1024,606409)]),(z2543,[(1024,201730),(1024,234499)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k211 : b211.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b212 : List (List Nat × List (Nat × Nat)) := [(z2544,[(1024,5314),(1024,598225)]),(z2545,[(1024,205393),(1024,3664)]),(z2546,[(1024,2278),(1024,5314)]),(z2547,[(1024,1222),(1024,598225),(1024,5314)]),(z2548,[(104,0),(1024,5314),(1024,201730)]),(z2549,[(144,0),(304,0),(1024,197638),(1024,592912)]),(z2550,[(1024,592912),(1024,3664)]),(z2551,[(1024,231430),(1024,2278)]),(z2552,[(1024,1222),(1024,197638),(1024,592912)]),(z2553,[(112,0),(1024,201730),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k212 : b212.all (fun a => P_ a.1 a.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows_in_order : T_.toList = ((((((((b0 ++ (b1 ++ b2)) ++ (b3 ++ (b4 ++ b5))) ++ ((b6 ++ (b7 ++ b8)) ++ ((b9 ++ b10) ++ (b11 ++ b12)))) ++ (((b13 ++ (b14 ++ b15)) ++ (b16 ++ (b17 ++ b18))) ++ ((b19 ++ (b20 ++ b21)) ++ ((b22 ++ b23) ++ (b24 ++ b25))))) ++ ((((b26 ++ (b27 ++ b28)) ++ (b29 ++ (b30 ++ b31))) ++ ((b32 ++ (b33 ++ b34)) ++ ((b35 ++ b36) ++ (b37 ++ b38)))) ++ (((b39 ++ (b40 ++ b41)) ++ ((b42 ++ b43) ++ (b44 ++ b45))) ++ ((b46 ++ (b47 ++ b48)) ++ ((b49 ++ b50) ++ (b51 ++ b52)))))) ++ (((((b53 ++ (b54 ++ b55)) ++ (b56 ++ (b57 ++ b58))) ++ ((b59 ++ (b60 ++ b61)) ++ ((b62 ++ b63) ++ (b64 ++ b65)))) ++ (((b66 ++ (b67 ++ b68)) ++ (b69 ++ (b70 ++ b71))) ++ ((b72 ++ (b73 ++ b74)) ++ ((b75 ++ b76) ++ (b77 ++ b78))))) ++ ((((b79 ++ (b80 ++ b81)) ++ (b82 ++ (b83 ++ b84))) ++ ((b85 ++ (b86 ++ b87)) ++ ((b88 ++ b89) ++ (b90 ++ b91)))) ++ (((b92 ++ (b93 ++ b94)) ++ ((b95 ++ b96) ++ (b97 ++ b98))) ++ ((b99 ++ (b100 ++ b101)) ++ ((b102 ++ b103) ++ (b104 ++ b105))))))) ++ ((((((b106 ++ (b107 ++ b108)) ++ (b109 ++ (b110 ++ b111))) ++ ((b112 ++ (b113 ++ b114)) ++ ((b115 ++ b116) ++ (b117 ++ b118)))) ++ (((b119 ++ (b120 ++ b121)) ++ (b122 ++ (b123 ++ b124))) ++ ((b125 ++ (b126 ++ b127)) ++ ((b128 ++ b129) ++ (b130 ++ b131))))) ++ ((((b132 ++ (b133 ++ b134)) ++ (b135 ++ (b136 ++ b137))) ++ ((b138 ++ (b139 ++ b140)) ++ ((b141 ++ b142) ++ (b143 ++ b144)))) ++ (((b145 ++ (b146 ++ b147)) ++ ((b148 ++ b149) ++ (b150 ++ b151))) ++ ((b152 ++ (b153 ++ b154)) ++ ((b155 ++ b156) ++ (b157 ++ b158)))))) ++ (((((b159 ++ (b160 ++ b161)) ++ (b162 ++ (b163 ++ b164))) ++ ((b165 ++ (b166 ++ b167)) ++ ((b168 ++ b169) ++ (b170 ++ b171)))) ++ (((b172 ++ (b173 ++ b174)) ++ ((b175 ++ b176) ++ (b177 ++ b178))) ++ ((b179 ++ (b180 ++ b181)) ++ ((b182 ++ b183) ++ (b184 ++ b185))))) ++ ((((b186 ++ (b187 ++ b188)) ++ (b189 ++ (b190 ++ b191))) ++ ((b192 ++ (b193 ++ b194)) ++ ((b195 ++ b196) ++ (b197 ++ b198)))) ++ (((b199 ++ (b200 ++ b201)) ++ ((b202 ++ b203) ++ (b204 ++ b205))) ++ ((b206 ++ (b207 ++ b208)) ++ ((b209 ++ b210) ++ (b211 ++ b212))))))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_ok : ∀ x, T_.mem x = true → ∃ h, P_ x h = true := cover _ _ rows_in_order (all_app (all_app (all_app (all_app (all_app (all_app (all_app k0 (all_app k1 k2)) (all_app k3 (all_app k4 k5))) (all_app (all_app k6 (all_app k7 k8)) (all_app (all_app k9 k10) (all_app k11 k12)))) (all_app (all_app (all_app k13 (all_app k14 k15)) (all_app k16 (all_app k17 k18))) (all_app (all_app k19 (all_app k20 k21)) (all_app (all_app k22 k23) (all_app k24 k25))))) (all_app (all_app (all_app (all_app k26 (all_app k27 k28)) (all_app k29 (all_app k30 k31))) (all_app (all_app k32 (all_app k33 k34)) (all_app (all_app k35 k36) (all_app k37 k38)))) (all_app (all_app (all_app k39 (all_app k40 k41)) (all_app (all_app k42 k43) (all_app k44 k45))) (all_app (all_app k46 (all_app k47 k48)) (all_app (all_app k49 k50) (all_app k51 k52)))))) (all_app (all_app (all_app (all_app (all_app k53 (all_app k54 k55)) (all_app k56 (all_app k57 k58))) (all_app (all_app k59 (all_app k60 k61)) (all_app (all_app k62 k63) (all_app k64 k65)))) (all_app (all_app (all_app k66 (all_app k67 k68)) (all_app k69 (all_app k70 k71))) (all_app (all_app k72 (all_app k73 k74)) (all_app (all_app k75 k76) (all_app k77 k78))))) (all_app (all_app (all_app (all_app k79 (all_app k80 k81)) (all_app k82 (all_app k83 k84))) (all_app (all_app k85 (all_app k86 k87)) (all_app (all_app k88 k89) (all_app k90 k91)))) (all_app (all_app (all_app k92 (all_app k93 k94)) (all_app (all_app k95 k96) (all_app k97 k98))) (all_app (all_app k99 (all_app k100 k101)) (all_app (all_app k102 k103) (all_app k104 k105))))))) (all_app (all_app (all_app (all_app (all_app (all_app k106 (all_app k107 k108)) (all_app k109 (all_app k110 k111))) (all_app (all_app k112 (all_app k113 k114)) (all_app (all_app k115 k116) (all_app k117 k118)))) (all_app (all_app (all_app k119 (all_app k120 k121)) (all_app k122 (all_app k123 k124))) (all_app (all_app k125 (all_app k126 k127)) (all_app (all_app k128 k129) (all_app k130 k131))))) (all_app (all_app (all_app (all_app k132 (all_app k133 k134)) (all_app k135 (all_app k136 k137))) (all_app (all_app k138 (all_app k139 k140)) (all_app (all_app k141 k142) (all_app k143 k144)))) (all_app (all_app (all_app k145 (all_app k146 k147)) (all_app (all_app k148 k149) (all_app k150 k151))) (all_app (all_app k152 (all_app k153 k154)) (all_app (all_app k155 k156) (all_app k157 k158)))))) (all_app (all_app (all_app (all_app (all_app k159 (all_app k160 k161)) (all_app k162 (all_app k163 k164))) (all_app (all_app k165 (all_app k166 k167)) (all_app (all_app k168 k169) (all_app k170 k171)))) (all_app (all_app (all_app k172 (all_app k173 k174)) (all_app (all_app k175 k176) (all_app k177 k178))) (all_app (all_app k179 (all_app k180 k181)) (all_app (all_app k182 k183) (all_app k184 k185))))) (all_app (all_app (all_app (all_app k186 (all_app k187 k188)) (all_app k189 (all_app k190 k191))) (all_app (all_app k192 (all_app k193 k194)) (all_app (all_app k195 k196) (all_app k197 k198)))) (all_app (all_app (all_app k199 (all_app k200 k201)) (all_app (all_app k202 k203) (all_app k204 k205))) (all_app (all_app k206 (all_app k207 k208)) (all_app (all_app k209 k210) (all_app k211 k212))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (9706689 : ℕ).testBit (5 * u.val + v.val)) C) :=
  signed_rep_lb 9706689 9 0 1 PD_ PM_ XS_ G_ T_ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) table_ok (by decide +kernel)
end PEqualNP.Outside.L_meta_70047

open PEqualNP.Outside.L_meta_70047 in
theorem PEqualNP.Outside.L_meta_70047 : ¬ (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706689 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hfan, _hback, hsize, hrep⟩
  exact result ⟨C, hfan, hsize, hrep⟩
