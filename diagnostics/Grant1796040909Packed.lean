import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70044_aux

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



def Y_ : Nat := 9706626
def XS_ : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (Nat × Nat) := [(1,14553795),(2,3218338),(3,433938),(4,1924426),(5,48230),(6,412912),(7,79035),(8,34974),(9,22156),(10,14725),(11,3585),(12,5571),(13,2082),(14,1746),(15,426),(16,22),(17,200),(18,39),(19,16),(20,11),(21,6),(23,3)]
def PM_ : List (Nat × Nat) := [(0,9706626),(2,9706626),(3,9706626),(4,9706626),(5,9706626),(6,9706626),(8,9706626),(9,9706626),(13,9706626),(14,9706626),(15,9706626),(16,9706626),(17,9706626),(19,9706626),(21,9706626),(22,9706626),(24,9706626)]
def G_ : List (List Nat) := [[5,7,6,8,9,0,2,1,3,4,10,12,11,13,14,15,17,16,18,19,20,22,21,23,24]]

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



def kw : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,15,16,18,23,27,30,31,40,63,128,130,159,287,543,992,993,994,1000,1008,1023,1024,1055,2016,2048,2050,2079,2178,3040,3042,4096,4224,5088,6274,8192,8223,9184,15360,16384,16415,17376,23552,31744,31746,31752,31754,31760,31762,31775,31872,31874,31903,32000,32128,32256,32384,32736,32738,32768,32772,32799,32832,33760,65536,65568,66528,67650,68578,131072,135300,262144,262146,262175,262272,262303,263136,263168,264160,264192,264194,264322,265184,265186,266368,267232,268418,293888,293890,294016,294912,327680,393216,491520,524288,524319,525280,556032,786432,884736,886850,913275,913403,950272,980925,983040,1015808,1015809,1015810,1015812,1015824,1015839,1015840,1015872,1015936,1015938,1016320,1016800,1016832,1017856,1017858,1017922,1019904,1020032,1020036,1032192,1047552,1048575,1048576,1048578,1048607,1048704,1048735,1049568,1049600,1049631,1049633,1049659,1049663,1049728,1050529,1050592,1050593,1080320,1080322,1080448,1082369,1082391,1082399,1082400,1082401,1082403,1082405,1082407,1082409,1082411,1082415,1082417,1082419,1082423,1082427,1082431,1082465,1082529,1082531,1082559,1082593,1082657,1082687,1082785,1082849,1082913,1082943,1083041,1083105,1083297,1083360,1083361,1083363,1083369,1083377,1083391,1084449,1084451,1084479,1085409,1085411,1086497,1086625,1087457,1113121,1113151,1114081,1147937,1148897,1213473,1311744,1344545,1344575,1344673,1344703,1345505,1346593,1348769,1410081,1475617,1541153,1606689,1606719,1607649,1868833,1934368,1934369,1999873,1999905,2064384,2064512,2065408,2065409,2065440,2065441,2065443,2065445,2065457,2065471,2065505,2065569,2065571,2065953,2066401,2067489,2069537,2069665,2096161,2097152,2098144,2099266,2100162,2100194,2164738,2164802,2164831,2164834,2164930,2164962,2165058,2165186,2165218,2165314,2165442,2165474,2165698,2165730,2165759,2165826,2166754,2168898,2169026,2169826,2194498,2195426,2197570,2198498,2228224,2295874,2426946,2427074,2427874,2427970,2431042,2431170,2459714,2558018,2590786,2689090,2690018,2951234,2984002,3082242,3082306,3112960,3115010,3115074,3115103,3115106,3115202,3115586,3116002,3116098,3119170,3119298,3144770,3213378,3213506,3214306,3247203,3247231,3248099,4163650,4163778,4164707,4165603,4194304,4198532,4329600,4329604,4329605,4329606,4329607,4329612,4329620,4329622,4329623,4329631,4330468,4330628,4330655,4331652,4331654,4331679,4357252,4357279,4362372,4362399,4395140,4591748,4591750,4591775,4592772,4593796,4593798,4624516,4657284,4690052,4853892,4853919,5116036,5148804,5181568,5181572,5210112,5214336,5214340,5214341,5214342,5214356,5214367,5215204,5215364,5216388,5216390,5241988,5378180,5378207,5412005,5412031,5412837,6262916,6263973,6263999,6359106,6426756,6494406,6494431,6495206,6495231,7309378,7311492,7313606,8388608,8388639,8388736,8388767,8389600,8391648,8392704,8392832,8393696,8420352,8420480,8650752,8650783,8650880,8650882,8650911,8651016,8651744,8651752,8652930,8654848,8654976,8658952,8659200,8659208,8659209,8659210,8659212,8659224,8659231,8659240,8659272,8659336,8659338,8659359,8659368,8659400,8659432,8659720,8659848,8659880,8659904,8659912,8659936,8659944,8659945,8659946,8659960,8659967,8660232,8660968,8661256,8661258,8661992,8661994,8663304,8663432,8663455,8664040,8666376,8675592,8676328,8682496,8682504,8682624,8682752,8682760,8682762,8682776,8682783,8682888,8682890,8682911,8683272,8683400,8683496,8683498,9404416,9404544,9408512,9412872,9413608,9436424,9437184,9441408,9471009,9471039,9471137,9471969,9475105,9475233,9699328,9700352,9707784,9707912,9708520,9731336,9731464,9733153,9733281,9734113,9737249,9737377,9741609,9741631,9742313,9742335,9764137,9764841,10454049,10462505,10485033,10553410,10553538,10554338,10557506,10815554,10815682,10816482,10819650,10824010,10824682,10845514,10846186,11503682,11507778,11512138,11533642,12718212,12718239,12980356,12980383,12988812,12988831,12989420,13008268,13008287,13602948,13611404,13612012,13630860,13766788,15728640,15863940,16236015,16777216,16777247,16778208,16808960,17318416,17318418,17318431,17318544,17318896,17333776,17333791,17333904,17334256,17580560,17793024,17809936,17809951,17810416,18400817,18400831,18401265,18859569,18942018,18942946,19483218,19483634,19892290,19909202,19909618,21106820,21106847,21648020,21648031,21659284,21991556,22008468,24871671,24894487,24895223,24903415,25133815,25156631,25157367,25977624,25977631,25977848,25977855,25984792,25984799,25985016,28311552,28340091,28340219,29224800,29224827,29224928,29224955,30408704,30412932,30439357,30544004,31388701,31389629,31389631,31488990,32471070,32472000,32472030,32504798,32505856,32505858,32505860,32505872,32505887,32505920,32505984,32505986,32506368,32506848,32506880,32507904,32507906,32509952,32510080,32510084,32522240,32537600,32538623,32539681,32539711,32540641,32571392,32573442,32573506,32573634,32574434,32577730,32636928,32641152,32641156,32641158,32641172,32641183,32642020,32642180,32643204,32643206,32668804,32674981,32675813,32706692,32708806,32768000,32768128,32769024,32770048,32770050,32772096,32772224,32776456,32777192,32800008,32833536,32835650,32839874,32899072,32903300,32904324,32905348,32905350,32911756,32912364,32931212,32968836,33030144,33047056,33114706,33165444,33182356,33292288,33309200,33317656,33427588,33488896,33490946,33493120,33493124,33521664,33522687,33522721,33523778,33525892,33526949,33528006,33538576,33542804,33553439,33554400]
def kh : Array (Nat × Nat) := #[(2,0),(3,0),(5,0),(10,0),(11,0),(13,0),(14,0),(15,0),(17,0),(18,0),(19,0),(21,0),(22,0),(23,0),(25,0),(26,0),(30,0),(48,0),(52,0),(56,0),(57,0),(58,0),(60,0),(61,0),(72,0),(73,0),(74,0),(76,0),(77,0),(80,0),(82,0),(83,0),(84,0),(86,0),(87,0),(96,0),(97,0),(98,0),(99,0),(100,0),(101,0),(102,0),(103,0),(104,0),(105,0),(106,0),(107,0),(108,0),(109,0),(110,0),(111,0),(112,0),(114,0),(116,0),(118,0),(119,0),(128,0),(129,0),(130,0),(131,0),(132,0),(135,0),(136,0),(137,0),(138,0),(139,0),(140,0),(141,0),(142,0),(143,0),(144,0),(145,0),(146,0),(147,0),(148,0),(149,0),(150,0),(151,0),(152,0),(153,0),(154,0),(155,0),(156,0),(157,0),(158,0),(159,0),(168,0),(169,0),(170,0),(171,0),(172,0),(176,0),(177,0),(178,0),(179,0),(180,0),(181,0),(182,0),(183,0),(184,0),(185,0),(186,0),(187,0),(188,0),(189,0),(190,0),(191,0),(192,0),(193,0),(194,0),(195,0),(196,0),(197,0),(198,0),(199,0),(200,0),(201,0),(202,0),(203,0),(204,0),(205,0),(206,0),(207,0),(216,0),(217,0),(219,0),(220,0),(221,0),(224,0),(225,0),(226,0),(227,0),(228,0),(229,0),(230,0),(231,0),(232,0),(233,0),(235,0),(236,0),(237,0),(238,0),(239,0),(240,0),(241,0),(242,0),(243,0),(244,0),(245,0),(246,0),(247,0),(248,0),(249,0),(250,0),(251,0),(252,0),(253,0),(254,0),(255,0),(256,0),(257,0),(258,0),(259,0),(260,0),(261,0),(262,0),(263,0),(272,0),(273,0),(276,0),(277,0),(280,0),(282,0),(283,0),(284,0),(285,0),(286,0),(287,0),(288,0),(292,0),(293,0),(295,0),(296,0),(297,0),(300,0),(301,0),(302,0),(303,0),(304,0),(305,0),(306,0),(308,0),(309,0),(310,0),(312,0),(313,0),(314,0),(315,0),(316,0),(317,0),(318,0),(319,0),(323,0),(326,0),(336,0),(337,0),(341,0),(344,0),(346,0),(347,0),(348,0),(349,0),(350,0),(352,0),(360,0),(364,0),(368,0),(369,0),(372,0),(376,0),(377,0),(378,0),(380,0),(386,0),(387,0),(391,0),(440,0),(448,0),(449,0),(456,0),(458,0),(460,0),(1024,32999),(1024,33002),(1024,33009),(1024,33010),(1024,33012),(1024,33014),(1024,33015),(1024,33168),(1024,33351),(1024,33353),(1024,33361),(1024,33366),(1024,33411),(1024,33414),(1024,33417),(1024,33422),(1024,33424),(1024,33426),(1024,33430),(1024,33513),(1024,33526),(1024,35047),(1024,35142),(1024,35399),(1024,35401),(1024,35409),(1024,35462),(1024,35472),(1024,35478),(1024,35561),(1024,35574),(1024,36071),(1024,36081),(1024,36082),(1024,36086),(1024,36087),(1024,36177),(1024,36182),(1024,36241),(1024,36246),(1024,36422),(1024,36423),(1024,36433),(1024,36496),(1024,36598),(1024,37094),(1024,37095),(1024,37104),(1024,37105),(1024,37106),(1024,37110),(1024,37111),(1024,37190),(1024,37193),(1024,37200),(1024,37265),(1024,37266),(1024,37270),(1024,37271),(1024,37446),(1024,37447),(1024,37449),(1024,37456),(1024,37457),(1024,37510),(1024,37520),(1024,37522),(1024,37526),(1024,37527),(1024,37607),(1024,37609),(1024,37622),(1024,38129),(1024,38135),(1024,38468),(1024,38529),(1024,38551),(1024,39137),(1024,39139),(1024,39273),(1024,39299),(1024,39491),(1024,39492),(1024,39502),(1024,39504),(1024,39506),(1024,39553),(1024,39568),(1024,39652),(1024,39662),(1024,41537),(1024,41554),(1024,42640),(1024,48452),(1024,48711),(1024,48769),(1024,48771),(1024,48868),(1024,49379),(1024,49380),(1024,49386),(1024,49476),(1024,49478),(1024,49481),(1024,49486),(1024,49487),(1024,49540),(1024,49729),(1024,49732),(1024,49735),(1024,49793),(1024,49892),(1024,49902),(1024,50401),(1024,50564),(1024,50761),(1024,50817),(1024,50822),(1024,54497),(1024,54499),(1024,54500),(1024,54506),(1024,54512),(1024,54593),(1024,54660),(1024,54852),(1024,54857),(1024,54913),(1024,55012),(1024,55684),(1024,55881),(1024,55942),(1024,55953),(1024,229426),(1024,229430),(1024,231463),(1024,231750),(1024,231758),(1024,231783),(1024,231790),(1024,231791),(1024,231812),(1024,232009),(1024,232070),(1024,232169),(1024,232497),(1024,232502),(1024,233111),(1024,234135),(1024,234531),(1024,234533),(1024,234545),(1024,234550),(1024,234864),(1024,234870),(1024,235086),(1024,235090),(1024,235095),(1024,235150),(1024,235151),(1024,235152),(1024,235159),(1024,235555),(1024,236114),(1024,236176),(1024,237616),(1024,237617),(1024,237622),(1024,237904),(1024,237906),(1024,237911),(1024,237937),(1024,237942),(1024,238162),(1024,238224),(1024,238625),(1024,238627),(1024,238640),(1024,238641),(1024,238646),(1024,238916),(1024,238928),(1024,238935),(1024,238961),(1024,238966),(1024,239169),(1024,239186),(1024,239191),(1024,239248),(1024,239249),(1024,239255),(1024,239351),(1024,243011),(1024,244035),(1024,244050),(1024,245065),(1024,245070),(1024,245315),(1024,245383),(1024,245796),(1024,245798),(1024,246121),(1024,246126),(1024,246817),(1024,246820),(1024,246821),(1024,246823),(1024,247108),(1024,247113),(1024,247118),(1024,247119),(1024,247145),(1024,247361),(1024,247364),(1024,247369),(1024,247430),(1024,247529),(1024,247534),(1024,250913),(1024,250916),(1024,251241),(1024,251538),(1024,251937),(1024,251940),(1024,251941),(1024,251943),(1024,251952),(1024,252230),(1024,252489),(1024,252494),(1024,252496),(1024,252545),(1024,252550),(1024,252562),(1024,252649),(1024,328265),(1024,328270),(1024,328336),(1024,328430),(1024,330800),(1024,330801),(1024,330994),(1024,333380),(1024,333390),(1024,333396),(1024,333456),(1024,333539),(1024,333550),(1024,335921),(1024,336112),(1024,336114),(1024,341041),(1024,341232),(1024,341234),(1024,341366),(1024,341575),(1024,341584),(1024,342055),(1024,342057),(1024,342065),(1024,342066),(1024,342241),(1024,342243),(1024,342244),(1024,342256),(1024,342257),(1024,342258),(1024,342375),(1024,342385),(1024,342418),(1024,342595),(1024,342598),(1024,342599),(1024,342608),(1024,342755),(1024,342759),(1024,343617),(1024,343625),(1024,343630),(1024,343790),(1024,352993),(1024,352998),(1024,366158),(1024,366318),(1024,367182),(1024,367248),(1024,367342),(1024,368881),(1024,368882),(1024,368886),(1024,368887),(1024,374422),(1024,374518),(1024,375031),(1024,375542),(1024,377415),(1024,377422),(1024,377571),(1024,377582),(1024,382182),(1024,382531),(1024,382537),(1024,382542),(1024,382697),(1024,382702),(1024,396337),(1024,396338),(1024,396342),(1024,407601),(1024,407606),(1024,411203),(1024,414753),(1024,416324),(1024,416483),(1024,416494),(1024,589865),(1024,590066),(1024,590160),(1024,590190),(1024,592112),(1024,592114),(1024,592198),(1024,592238),(1024,592274),(1024,592934),(1024,592935),(1024,592945),(1024,593138),(1024,593231),(1024,593232),(1024,593263),(1024,593265),(1024,593298),(1024,593543),(1024,593552),(1024,593635),(1024,594162),(1024,594246),(1024,594980),(1024,595172),(1024,595177),(1024,595280),(1024,595342),(1024,595602),(1024,596016),(1024,596201),(1024,596289),(1024,596302),(1024,596304),(1024,596337),(1024,598049),(1024,598053),(1024,598065),(1024,598066),(1024,598070),(1024,598243),(1024,598250),(1024,598258),(1024,598352),(1024,598385),(1024,598390),(1024,598418),(1024,598659),(1024,598672),(1024,598759),(1024,599278),(1024,599414),(1024,603173),(1024,603185),(1024,603190),(1024,603370),(1024,603378),(1024,603383),(1024,603462),(1024,603471),(1024,603472),(1024,603505),(1024,603538),(1024,603792),(1024,604196),(1024,604393),(1024,605220),(1024,605230),(1024,605417),(1024,605422),(1024,605518),(1024,606244),(1024,606441),(1024,606529),(1024,606574),(1024,607273),(1024,607465),(1024,607553),(1024,607558),(1024,607630),(1024,609316),(1024,609318),(1024,609319),(1024,609505),(1024,609507),(1024,609513),(1024,609601),(1024,609606),(1024,609614),(1024,609639),(1024,609646),(1024,609678),(1024,655399),(1024,655410),(1024,655414),(1024,655607),(1024,655734),(1024,657456),(1024,660517),(1024,660534),(1024,660535),(1024,660707),(1024,660722),(1024,660727),(1024,660887),(1024,661744),(1024,669729),(1024,669926),(1024,670774),(1024,670954),(1024,670967),(1024,671041),(1024,671046),(1024,671094),(1024,672321),(1024,672801),(1024,673014),(1024,673350),(1024,676897),(1024,677926),(1024,678116),(1024,678118),(1024,679969),(1024,680166),(1024,754038),(1024,756790),(1024,757110),(1024,759158),(1024,762095),(1024,762103),(1024,762230),(1024,767009),(1024,767030),(1024,767206),(1024,767220),(1024,767223),(1024,767335),(1024,767344),(1024,767350),(1024,767383),(1024,775534),(1024,778606),(1024,778638),(1025,33010),(1025,33353),(1025,33430),(1025,35047),(1025,35054),(1025,35058),(1025,35060),(1025,35063),(1025,35065),(1025,35207),(1025,36433),(1025,36598),(1025,36599),(1025,36601),(1025,37106),(1025,37111),(1025,37449),(1025,37454),(1025,37510),(1025,37520),(1025,37609),(1025,37614),(1025,38119),(1025,38129),(1025,38544),(1025,39145),(1025,39146),(1025,39281),(1025,39286),(1025,39310),(1025,39311),(1025,39508),(1025,39510),(1025,39511),(1025,39574),(1025,39673),(1025,41550),(1025,41553),(1025,41710),(1025,41718),(1025,42577),(1025,47505),(1025,48721),(1025,48724),(1025,48886),(1025,49398),(1025,49526),(1025,49529),(1025,49814),(1025,49817),(1025,50423),(1025,52598),(1025,230026),(1025,230032),(1025,230038),(1025,231815),(1025,231826),(1025,231831),(1025,231833),(1025,232020),(1025,232023),(1025,232089),(1025,232185),(1025,233034),(1025,233038),(1025,233041),(1025,233194),(1025,233198),(1025,233206),(1025,235082),(1025,235159),(1025,235161),(1025,236176),(1025,238162),(1025,238164),(1025,238327),(1025,238329),(1025,239182),(1025,239248),(1025,239342),(1025,244114),(1025,245330),(1025,246354),(1025,247191),(1025,247380),(1025,247447),(1025,247449),(1025,249239),(1025,249495),(1025,251543),(1025,251545),(1025,251639),(1025,252569),(1025,252665),(1025,328276),(1025,328326),(1025,328336),(1025,328340),(1025,330126),(1025,330127),(1025,331151),(1025,331343),(1025,332175),(1025,333396),(1025,333456),(1025,336463),(1025,341359),(1025,341584),(1025,341588),(1025,341744),(1025,342388),(1025,342418),(1025,342420),(1025,343636),(1025,361110),(1025,366223),(1025,367185),(1025,367186),(1025,367188),(1025,367190),(1025,367353),(1025,369231),(1025,369391),(1025,374353),(1025,374518),(1025,375185),(1025,375186),(1025,375188),(1025,375190),(1025,375191),(1025,375193),(1025,375440),(1025,393871),(1025,395858),(1025,395860),(1025,395863),(1025,396025),(1025,396879),(1025,397039),(1025,398999),(1025,407122),(1025,407124),(1025,407287),(1025,407289),(1025,408146),(1025,408208),(1025,593641),(1025,593647),(1025,598774),(1025,598775),(1025,598777),(1025,603888),(1025,656121),(1025,658169),(1025,659191),(1025,659193),(1025,660217),(1025,661241),(1025,662265),(1025,664310),(1025,664313),(1025,669431),(1025,671481),(1025,677625)]

def limbs (xs : List Nat) : Nat := xs.foldr (fun a b => a + (b <<< 60)) 0
def unpack {α : Type} [Inhabited α] (dict : Array α) : Nat → Nat → List α
  | 0, _ => []
  | k+1, w => dict[w % 1024]?.getD default :: unpack dict k (w >>> 10)
def readPages : Nat → List Nat → Nat → List Row
  | 0, _, _ => []
  | k+1, prior, w =>
    let p := w % 16
    let s := (w >>> 4) % 16
    let h := (w >>> 8) % 128
    let v := w >>> 15
    let key := prior.take p ++ unpack kw s v
    let v := v >>> (10*s)
    (key,unpack kh h v) :: readPages k key (v >>> (10*h))

def b0 : List Row := readPages 116 [] (limbs [0x3b804f822018050,0x8e876f0d400654,0x76cf90065343800,0xceeeda4600caa3,0x106506f0e50ac02,0x473d3104f8680,0xd30e5000329b98d,0xca6863caa00653,0xd4020baca120a0,0xf8b201067a61c9f,0x6f0ac0065373804,0x73784f8b401066e,0xa31bc27c5c00833,0xca0de13e2f8041,0xca7a7049f1cc02,0x2b40194f4e01400,0xa464f80419e9bc,0x941c15e40194dce,0xcd0e02be500041,0xca686e95f2a802,0x6e80194d0e02de0,0xae6728041a8a68,0x64020100304a0e,0xe1a600ce8b6f09f,0x61c9f0d00214dcd,0x43784f8ba0d0a7a,0x1cc0210460c0273,0xe15804ce7a7009f,0x48c9f008411cf4d,0x4380af81339b9c0,0x941c05e40198473,0x1cdcde246560142,0x9b9bc4d4ba02841,0x8380b99ca010823,0x794f90641100a32,0x14dcf2a2a00ce8a,0xce866f09f0a402,0xd00214d0de19c0,0xc1f200ce6863c9f,0x9289774012546e,0x4e905006744bbc0,0x9ceeec24600cdd6,0xe80429b9ef77401,0xa1c08acd0de13e2,0x6734380009013,0xf8e6010a686f0d4,0x6f0c5006735b804,0x673438000926b,0xf908010a7776cf9,0x3e48c0085343804,0xbb78918033a8dbc,0xa89bc3e49400853,0x8537378918033,0x18033a8d923e49a,0x3e49f00853bb249,0xad02e00024a25ba,0x9d44ed8024a2400,0xb80339b9c044801,0x6e9230067283808,0x48e737800926e,0x2b370015979c0,0x493738800927a,0x73809300339b9db,0xce507012b00673,0x538019d0ce02740,0x4374af80339a1c0,0x480159a1c000493,0x780339a1c400493,0x70179006734380b,0x9cd0de31e00ce68,0x400249b9ef6e801,0xa8a68700019d453,0xa866e0049520015,0x2b00215433d0024,0xe22400ce896f0f9,0x9b9bc48c019cdcd,0x9b9c000493d0015,0x6737378930033,0xe29c00ce866f13a,0x9a5bc57c019cd0d,0x6f0019cd0e00024,0x15433d0024a866e,0x10a6e6f1232bc02,0x85373789196c0,0xd00429b9bc48cb7,0x6f0012512dc1f25,0x9cdcde22a00ce8a,0xc80249b9b848c01,0x2736f00124dcd])
def b1 : List Row := readPages 116 [] (limbs [0x73705d022020060,0x10aa19b80124dcf,0x2b2f3789198a0,0x852838000926e,0xd00339b9c03e4ce,0x3e4d00085343809,0x43789d00339b9bc,0x9b9bc3e4d400853,0x941c00049408015,0x67283788b8033,0xc9ca010a686f13a,0x979c00048e73787,0x428019cdced8024,0x4380b58033941c0,0x10a6e9a1c000673,0x492f3787c9e20,0xf3707c8042941c0,0x9b9dd6e8019cdce,0x49373bade0033,0x8b789180429b9e0,0x1466e7500124dce,0x14f4de13e3982a0,0xce6e6f12327c02,0x3940214a0de2f20,0xf82c0146506f173,0x498019cdce02464,0x4b78af80339b9bc,0x600429a1c000493,0x57c019cdcde2465,0x19741000519a1bc,0xa42300a3373789,0xf868010a506f0e5,0xa25a600493730e4,0x20473730a5d0133,0xf8ba010a8964801,0x27c730085283784,0x73785600339b9c0,0x941c057c9f00853,0x14dcde1ca5d0042,0x146507013a39402,0x14dcde13e3984a0,0x10a506f15f27c02,0xa3283789d1ca0,0x10a756f09f1cc27,0x85373784f9020,0x38033971bc57c9f,0x4e8e5008528378b,0x8378a38033971bc,0x648e50d02b00a32,0x83784f8e6010a50,0x6989f1643400a32,0x673738a00926e,0x737800926e648ba,0x9e99b27c7300853,0x280019cead80024,0x5b645500339e99a,0xce7a648ad00673,0x30c019cead31800,0x813e4080429d592,0x9b9ae2e8019cdcd,0x130aa120a478042,0x10aa2698f924802,0x67373107c93e0,0xda4600cdd550905,0xce5e6cc0124dcc,0x5e4019ca0d9a560,0x73dec480339419b,0x10a507f5f000673,0x493730e7c9400,0x4334af8033a25a6,0x92a29a1a600673,0x3e4aa0085514f40,0xad02d300249418f,0x2502e28024a7000,0x13b20092a276001,0x68033a25e300495,0x61d3a00675134c9,0x6743334009268,0x3abe00ce686694e,0x56686680124d0c,0x92686740124d20,0x9a1a20049343420,0x99c00acb8d30024,0x7000124d0d90024,0x9cd0cd2de00ce68,0x380339a19a5e401,0xcea2002b374d0c,0x9a00124d0fe3160,0x2a2])
def t0 : BT := .nd (blockTree b0) [4,31,1083361,3116098,8682760,32641156] (blockTree b1)
def b2 : List Row := readPages 116 [] (limbs [0x433455068020060,0xcea19e80125493,0x80c0124d0fe34c0,0x2b44cd0009268,0x6744d0c0092a2,0xf95c010aa29a1c5,0x9a19a004934b24a,0x14b8d32be600042,0x10a5066d7339402,0x49503aea120a0,0x494100159eddc,0x8b2e918042a09e7,0x1466e7480124dce,0x24f4cd13e3986a0,0x915804ce7569801,0x648ba006611cf4c,0x9cdcd318000ce75,0x80429b99230c01,0x2e8019cdcd313e4,0x39f24f80429b992,0xce896980124dcc,0x57c099cdccd2460,0xe34c0090239a19a,0xce506996700672,0x698019ca0cd2f20,0x15453d0024a8a68,0x8e6e649232b00a,0x24dcc29f25d0042,0x922400ce8964801,0x9b99248c019cdcc,0x9b9940049378015,0x6f40124dcde0024,0x1cdcc926a04ce6e,0xce6e6497900661,0xa9000ad43373240,0x2ec0215453d0024,0xf980010a6e64923,0x5cce500852834ca,0x19741b80519419a,0x2e83900a3373249,0xe87401466e64923,0x2040214d0de13e2,0xe17400ce6e7149f,0x714f927c0214dcd,0x48c019d12005681,0x4380af80339b9c0,0x28033971c500493,0x48cac0085514d0e,0xe1f25d00429b9bc,0x9b9bc448019d12d,0x6737378918033,0x98780146a19b9bc,0x27c0214f4c913e3,0x92f200ce6e64923,0x649733940214a0c,0x9ca0c92e800ce50,0xe8051941925d801,0x67373809193e1,0xe0b20146687015f,0x27c0214dcde13e2,0x27400ce6e6f0ba,0x9b9bc698019ca0e,0x673738ade0033,0xd158010a6e715bf,0x27c5a00a3283789,0xf8b80146506f13a,0x54c019cfede2744,0x193e308051941bc,0x48cba00853734c9,0xc93e3980519b992,0x705730067373827,0x73807c940010a50,0xce687013a00673,0x2a80214a0e02e60,0xc95a010a687016b,0x6f1730067373787,0x2b7e4f902014650,0x4149f260028cdce,0x31f255004261542,0x64942414021544d,0x92745d1320146a0,0x57caa27c028d42c,0xabe7c81429a1c0,0x6e98900661f4a0e,0xad02e2b7e00ce6e,0xc284828042a2400,0x941bc54c019cf6d,0x85283fadc0033,0x180429b9c56fd12,0x65c019cdccbb089,0x7380ce00339b9c0,0xce6e6f5a600673,0x6f4019cdcdeb500,0x9b9c5])
def b3 : List Row := readPages 115 [] (limbs [0x37e9193e020060,0x565e7140124dce,0x9b9c2700019cdc0,0x8d453438adf8042,0x941c057cf928002,0x9cd0de34caf8042,0x1442f9a1c56f009,0x9d12de1f25d1540,0x280429b9bc44801,0x4e8019cdce01f27,0xd2be7c80429a1c0,0x941c05bc019ca0d,0x67514a0dd0033,0x5a74010aa2985c5,0x60d5f008534370c,0x44c2e280339a1a6,0x6f0f93acae00a33,0x8cd0de27400ce6e,0x9b9c56fcf933802,0x73787c9a4678051,0x7053a3e4e500a33,0x9ca0e027800ce50,0xe0042979c56fc01,0x4140214a0de2787,0xe28e00ce506e142,0x9a1c56fc0214a0d,0xe370a120a01466e,0x50020141384a0e,0xe0239e9bc27c73,0xc4dcde2464f8143,0xe2506f17902681,0xc4a0de2e6728143,0x6f09f1601902a41,0xe13e3980430626e,0x9b9bc2fc01a4e8d,0x1cdcde13e400043,0x62896f0f927c12,0xc4dcde22408d038,0x9b9bc48c09a0700,0xc03009cde0c5838,0x60139b9bd0a4a1,0xe26a04d0560e023,0x6f13a00681c4dcd,0xa0700c50c085a7e,0xe0189a1bc53811,0x6928378a90034,0xc4d0085a5b6f15f,0xe0189e810b0700,0x183009cd0de8525,0x6f16106682b0701,0x300340e01804e68,0x6f179026928378b,0x14d0de02340e26e,0xa866e024a118315,0x44a11d48045823,0x34308c18a8a7a,0xb07009cdcde2465,0x4e686f15f0a682,0xf80431583808c18,0x338121ca0de2be5,0x8d0380626e6f0f9,0x18700c4d0de2740,0x50e506f13a34c02,0xa07137378981ca0,0x3003496dbc4e801,0x9a1bc026928378a,0xe27477804308e6e,0x48c9f06c1a94a0d,0xcd0560e0189b9bc,0xc0460c4d0de2be0,0x6f09f1cc2906a41,0xf82430e02304e68,0x187009ca0de2464,0x4e506f0f939412,0xd13e39868014838,0x4d274698012cf4c,0x681c4f4c91580,0x317e00d274648ba,0x9b99230801a4dcd,0xa4dcd313e400043,0xf80439b9922e801,0x698012cdcc39f24,0xa4dccd24600d289,0x94389a19a57c09,0x6996600692db4c0,0xa4a0cd2f200d250,0xd0025a8a6869801,0x649232b00a1d453,0x29f25d01430e26e,0xa2592024a1c4dcc,0xc4dcc922404d038,0xe26e6492302681,0x84a1c031378216,0x1583808c189b994,0x2681c4dcde0125,0xc81340e26e64935,0x64809a07137324b,0x1d48045823a866e,0x90c23a8a7a024a1,0xb07137324919760,0x941a657cbf00862,0x94a0cd2e6728043,0x9b99248cba0d402,0xd3244f8e61d8252,0x48c9f02861c0473,0x92be0cd0389b992,0x2681c03009cd0c,0x281430e25064979,0x1c4a0c92e67])
def t1 : BT := .nd (blockTree b2) [4,1082401,3115074,8682762,8683498,32641156] (blockTree b3)
def t2 : BT := .nd t0 [4,31744,1082431,8659336,32573506,33525892] t1
def b4 : List Row := readPages 116 [] (limbs [0xf93e21004028270,0x6a41c03134378a,0x4e506f0f927c5d,0xc93e3980520e018,0x7013a0269373807,0x8380b980340e268,0x9b9bc3e4ac02872,0xc4d0de27408d038,0x941bc5cc09a0700,0x737898174050c38,0x48cba27c0a90713,0xf9f2010c389b9bc,0x4e923028728380a,0xe34c00d038941c0,0x9b9c56f001a4dcd,0xc4d0de34caf8143,0x8e68715bc02681,0x83789d246560152,0x3e4e52e80a90712,0xe27404d0389b9bc,0x4e93502861c4d0d,0xc9ca014838941bc,0x3f00a1ca0e02747,0x180610e2506f13a,0xa4dcde2464f8320,0x548189a1bc57c09,0xc4dcc92465d0680,0x48c9f0640600c21,0x4378af81349b9bc,0x48cba0d00290313,0xf8320501619b992,0x2681c4dcde2464,0xa01520e2686f15f,0x87137324919741,0x6f12327c1902c03,0x94d0de2be00d26e,0x9b99248cba0d002,0xe2464f832068161,0x6f15f04681c4dcd,0xd06805483806268,0xc21c4dcc92465,0x9b9bc48c9f0640e,0x903134378af8134,0x9b99248cba0d002,0xe2464f832078061,0x9a1bc57c01a4dcd,0x7324919741a0152,0x27c190400308713,0xe2be00d26e6f123,0x48cba0d00294d0d,0xa0320881619b992,0x4a1c3ac9d1f21,0x73dcee0034a25dc,0x9b9e53e45600873,0x1cdcde13e2c8043,0x10e6e6f09f1b402,0x87373784f9020,0x780439b9bc27c82,0x48c01a544de1f24,0xe1f24880439b9bc,0x9b9bc48c01a544d,0xa4dcde2464d8043,0xf80439a1bc57c01,0x6f0012d12dc1f24,0xa2800b512005a81,0x5a90002d458016,0xd0025a7400b5320,0x9b9bc44801a544e,0x6f1150069448016,0xa4dcde22c00d26e,0xc80349b9bc46001,0x6f11a0069373788,0xa4dcde23a00d26e,0x349b9bc47801,0x6f1220069373789,0x2cdcdaa4600d26e,0x737200966e6e001,0xe00259b9bb004b3,0x2801682400b40ed,0xb4bc005a47002d2,0x2d36801697c00,0x9c000b4de005a6e,0x5a74002d398016,0x58016a2400b4f20,0x737a009694002d4,0x259b9be004b3,0x966e70c012cdce,0x6f1250069373b40,0xa4dcde24c00d26e,0x480349b9bc49c01,0x6f12a0069373789,0xa544de25a00d26e,0xb80349b9bc4cc01,0x7b9b8006937378b,0xa031514d004966e,0x9b9ee6f001])
def b5 : List Row := readPages 116 [] (limbs [0xe13e0c822028070,0x9b9f7004b373ecd,0x9a0012cdd128025,0xa18012d44005a89,0x737891940010e89,0x10e686f15f00693,0x8734378af9420,0xf80349b9bc48ca6,0x48cbf008734378a,0x4378af80349b9bc,0x9b9bc48cca00873,0x1cdcde1f2668043,0x5a6e6f0f933802,0x9b9bc44801a5120,0x6937378918034,0xc9a6010e6e9a1bc,0x6f1230069373787,0x1cd0de27400d26e,0x10e6e6f0f935402,0x8737378919b00,0xe80439b9bc3e4db,0x394021cdcde1f26,0x2cbe005a5e6f0f9,0xe25a00d26e76801,0x9ba686f001a4dcd,0x2d40ed2747c8043,0x8813418e7d79409,0x57c01a0c7283caa,0x73b8dc003498dda,0x966e771bc00693,0x6f1230087373be0,0x94dce980259b9cf,0x9b9bc48c9f06802,0xa534378af8034,0xd26e6f12327c1b,0x700294d0de2be0,0xf80349b9bc48c9f,0x27c1d00a534378a,0xe2be00d26e6f123,0x48cba07c0294d0d,0x193e1080529b9bc,0x6f15f0269373789,0x193e13005206268,0x6f15f0069373789,0x293e1a052054a68,0xa1992044a11cd0c,0x43246700340e023,0x9a1bc27c5000873,0xb4d0de13e398043,0x43800094139ac08,0x50e686f0c500693,0x1827343784f9080,0x62686f0e527c0a,0x693db787c8034,0xe24600d2506f112,0x581397808b4a0d,0x259b800b4d00,0x941bc4ac09a4a0e,0xa4d0de2be00d013,0x40025a86506f001,0x28043a8400b53d3,0x338021ca0de2466,0xc9ca010e506f0f9,0x4e5e022d283787,0x42809a4a0e00025,0xe24600d013941bc,0x9a2506f001a4a0d,0x94a0de1f2788043,0x9b9bc48c9f0a802,0xa534378af8034,0xd26e6f12327c2e,0xbc0294d0de2be0,0x900529b99248cba,0x69373789193e1,0xd066014a686f15f,0xd00294dcc92465,0x900259b9d13e450,0x6489f174121cdce,0x437808943808e68,0x2e86d00861c0473,0x913e3981439b992,0x648c504681c4d6d,0x436400943808e6b,0x10e77760f900693,0x693734c4f9020,0xd104010e6e648ba,0x27c840487373245,0x600430e0239a1b2,0x48c01a546c91f24,0x31f24780439dd92,0x6153a41401a544d,0x1d44d31f2488043,0xd2a2648f925002,0x254021cdcc92460,0x927404d26e64923,0x3e49600861c542c,0xa8992])
def t3 : BT := .nd (blockTree b4) [5,31,992,1082401,8682760,10819650,32641156] (blockTree b5)
def b6 : List Row := readPages 116 [] (limbs [0xc92e1a022028070,0x649230069513247,0x730e7c93e010e6e,0x2d12005a7a002d3,0x831e00968962c01,0x4b3400966e002d2,0x48016a05a6004b4,0xb532005a90002d4,0xb502e28025a7400,0x2d44ec0025a2400,0x4bc60096a276401,0x95d54e90500694,0x9b987004ac2ad20,0x44801a512d30025,0xa512d300259b99a,0x180349b9a648801,0x9b99a004b3730e9,0x9b99d004b3d0016,0x688012cdcd08025,0x4b44b4c00966e,0x4b370016979b2,0xa4dcec00259b9c0,0x580349b99a49801,0x6992d0069283649,0x2cd0c3a7400d2a2,0xd29c00d28666801,0x9a18757c01a4d0c,0x9a400b4d0cd0025,0x684012cd0ce8025,0x4b34344009668,0x4b338016971a6,0xa4d0e000259a1b2,0xc80349a19a5bc01,0x7bd87006934334b,0x2d374d000966e,0x2cd0fe31600d2a2,0x433400d2a29a001,0x70025a9000b5453,0xd2a19e8012d433,0x80c012cd0fe34c0,0x2d44cd0009668,0x4b514d40096a2,0x14d0e28034a2686,0x10e507f1f000695,0x6934334af9540,0xc958010ea29a1a6,0xa2592004b3730a7,0x6937324890034,0x2cf4005a6e64923,0x737800966e66801,0xd26e6492600693,0x648092cd0c2a740,0x4324a700340e286,0x96696495f00693,0x9b9920269343340,0x1d433d012508ea1,0x9b99248caf00861,0x1cdcc9246590043,0x10e6e649232cc02,0x87373249196c0,0xc00439b99248cb7,0x2e4021cdcc92465,0xc974010e6e64923,0x61569004aeaa747,0xa2400b4dcc28025,0x638012cdcc38025,0x2d44b2400966e,0xa7400b532005a90,0x6f0012d12d30025,0x4b513b0009689,0xa512f18025a25e1,0x900259b98541401,0x9b99244801a512c,0x9b9bc004b448016])
def b7 : List Row := readPages 115 [] (limbs [0xc1741a022028070,0x649190069373248,0xa4dcc923400d26e,0xf00349b99247401,0x6491f0069373248,0xa4dcc924000d26e,0x180349b99248801,0x9b98a004b3730a9,0x644012cdcc80025,0x2d03b2400966e,0x91c00b48a005a09,0x97c00b0712f0116,0x9b800b071368116,0x5a70002d378016,0xc80169d000b4e60,0x2d28005a89002d3,0x732800966e64c01,0xc00259b996004b3,0x966e668012cdcc,0x9b9ab004b373400,0x6c4012cdcd68025,0x4b3736c00966e,0x2cdceb80259b9bc,0x924a00d26e76001,0x9b99249801a4dcc,0x6937324938034,0x925400d26e64929,0xa89924b801a4dcc,0x6937324998034,0x927404d26e64934,0xa85d7024a1c536c,0xa071433c2049438,0x481349a1e153801,0x5dc01a07150b24b,0x73dcc281349b992,0x4966e9a00128473,0x64809a04750cdc0,0x73ec0494239b9ee,0x966e8940128473,0xa8a6a004b44cd00,0x22c11d0d370125,0x1d1343012508ea1,0x8ea19b99702681,0x269514d0d30034,0x7003408ea19b9bc,0x48cbb0087283f8f,0x92465e00439b992,0x649232f4021cdcc,0x732491984010e6e,0x9799248cc502873,0x6c8012cdc005838,0x73249198c010e50,0x9b99248ccb00873,0x2cdccd1f2670043,0x322400d28969801,0x9b9a648c01a4dcd,0x87343349d0034,0xd00349b9923e4d0,0x3e4d20087343249,0x7324890034a2592,0x10e6e6492300693,0x8737324919b40,0xc0025979b23e4e5,0x941b242801a4dce,0x6934334b58034,0xc9e2010e6e9a19a,0x941b2004b2f3247,0xa4f6ef2747c8043,0x380349b9de61401,0x775920069373bac,0x1ca0fe3bc00d26e,0x96a075d3a41402,0x9682002d3dbb80,0x7f1dc0069413ce0,0x73a2c9246010e50,0xf81439b9d2004b3,0xa41c4d0e7b4ca,0x14a6e649232e835,0x94dcc92465d06c0,0x9b99248cba0e002,0x7378919741d0052,0x6489f1cc3b04a53,0x918a08d03808e6b,0x7011cd0c])
def t4 : BT := .nd (blockTree b6) [5,31,31744,1083361,2426946,9741609,32641156] (blockTree b7)
def t5 : BT := .nd t3 [5,31,31744,1050592,3115074,8659208,32641156] t4
def t6 : BT := .nd t2 [5,2,32736,1082401,3115074,8682760,32641156] t5
def b8 : List Row := readPages 116 [] (limbs [0xc93e1d822028070,0xa2592004b3730a7,0x26937324890034,0x700160e25e64923,0x733400967a002d3,0x259b9bc004b3,0x9b99249801a4dce,0xa07128324958134,0x894189a1854e809,0x2681c031433240,0xf8134062686494e,0x9a408b03134324a,0x283134334049418,0x125062686f009,0x6496f02680c4d0e,0x4324bc813406268,0xa8a6864809a0313,0x24a0c548045818,0xcf4089423a866e,0x57caa0286118315,0x1958010c189a192,0x6495f0269373249,0x92465d004306268,0x649233140a1cdcc,0x91f26700430e250,0x9a1924e801a4dcc,0xa4bcc91f2728043,0x580349419242801,0x9a192006934324b,0x83247c9e2010e6e,0x6492327c3f00a52,0xc4d0c92be04d26e,0x6492327c4100a40,0xc4d0c92be04d26e,0x6f09f2104204a40,0xc93e010c3808e68,0x6f112006944b787,0xc4bcde24604d26e,0xe27408d26e002c1,0x53809a0700c50cd,0xe2be04d0189a1bc,0x9a1bc02680c4d0d,0x1d43370125062a2,0x9a1bc57caa02861,0x73787c99c010c18,0x10e686f13a00693,0x692f3787c9ca0,0xf890014a6e9a1bc,0x12c0294dcde2464,0x800529b9bc48c9f,0x4b373087c93e2,0x43809d00349b9c0,0x9b9bc3e4ac00873,0x87343789d0034,0x980529b9833e4ba,0x69373787c93e2,0xe2be00d2686f13a,0x3e49f1540294d0d,0x7378890034a25bc,0xd26e6f12300693,0x53801a50cde2740,0x4378af80349a1bc,0x9b9bc3e4ce00873,0xa5343789d0034,0x14a6e6f0f92e856,0x94dcde2464f8b60,0x9a1bc27c7317402,0xb4a0de1f24f8043,0x22d3700169a000,0xa4a0e0002504e81,0xd013941bc45c09,0x4e801a4a0de2460,0x4378af80349a1bc,0x8e686f19202693,0x28473438ade0134,0x44a000966883c01,0x901905268062b3,0x1ca0de1f26a0043,0x14a506f0f939402,0x94d0de2be4f8bc0,0xa25a63e49f18002,0x693734c890034,0xc974010e6e69923,0x64912006944b247,0x1cdcc924600d26e,0x10e6e698f933802,0x4a5373247c9a40,0x62686495f27c62,0xe2464f8d2014838,0x48c9f1bc0294dcd,0xc9183980529b9bc,0x3e49400873bb787,0x91f24d00439b9bc,0x6e8f927c021ceec,0x4ae737800966e,0x2d370016979c0,0x4b3738800967a,0x9b9db])
def b9 : List Row := readPages 116 [] (limbs [0x513e39822028070,0x701230069283808,0xb4d0e027400d26e,0xa4d0e200259a400,0x580349a1c057c01,0x70173006934380b,0xa4d0de30200d268,0xd00169ba6870001,0x9b9bc3e4ac00873,0x9b9c0004b3d0016,0x69373787e0034,0xe27400d26e6f123,0x259a400b4d0d,0x9a1bc5cc01a4d0e,0x2d374d0de0034,0x73787c95e010e7a,0x9b9bc3e4b600873,0x87343789d0034,0xd00439b9bc3e4b7,0x6e4012cdcdc1f25,0x6939b7800966e,0xc98a010e6e6f107,0x966e002d2f3787,0x6f10a0069283800,0x1cd0de27400d250,0xd273698f931c02,0x3e4021cdcd320e0,0x73a800966e745bc,0x700f927c7b00a53,0xa4dcde1f800d26e,0x259a5bc4e801,0x6f0f92b0021cd0e,0x94d0de27400d26e,0x9b9bc3e4ba1fc02,0xf3787c93e420052,0xe0134941c0004b2,0x21c0290473438ad,0xd00439b9c548c9f,0x2300294dcde2465,0x18034a89bc3e49f,0x3e4e50087373789,0xc93e4700529b9bc,0x6f1230069513787,0xa542de27400d26e,0x280439a1bc57c01,0x4e801a4dcde1f27,0xc93e4c00529a1bc,0x4e90500695134c7,0x2a747c974010d85,0x4d26e649230068c,0x861c542c92740,0xd0152a81924e905,0xa031513247c93e4,0xd00439b99248c01,0x48c01a544c91f25,0x91f27280439b992,0x48cac27c0294dcc,0xe1f25d00439b9bc,0x9b9bc44801a512d,0x26937378918034,0x7013404e866f13a,0x6f001a02734378a,0xe246648043a866e,0x700f9394021cdcd,0x1cd0e027400d26e,0x10e686f15f3d002,0x6937380919f20,0x29c00d27b7013a,0x941ba57c01a4a0e,0x95800b4a0e00025,0x966e002d340016,0x7016f0069283880,0xa4a0e02f200d250,0xe00259b9ba61c01,0x9b9b862c01a4dcd,0x2d28378c78034,0xa512de34c00d26e,0x70025a8a506e801,0xa05c56f001a5453,0x941c00069448016,0x2d4f4dc0096a2,0x2d4530b8a00d2a2,0x15080096a29d801,0xe0043a8a8f004b5,0x53801a4f6de2747,0xb378af8034941bc,0x838000966e002d2,0x9edb84e90500872])
def t7 : BT := .nd (blockTree b8) [5,31,1015808,1082401,2164930,8682888,32641156] (blockTree b9)
def b10 : List Row := readPages 116 [] (limbs [0xd20a4f822028070,0x6f14e0069433789,0xa4a0de2a400d268,0x90043941fc6e001,0x69801a4a0e02748,0x738ade00349b9bc,0x941bc4e91300873,0x1d0cde2748a0043,0x8e506f13a45c0a,0xb4a0e0274918043,0x2d34001695800,0x692838800966e,0x2d600d2507015f,0x941c05cc01a4a0e,0x6928380bc8034,0xe2fc00d26e6f17c,0x941bc60401a4dcd,0x6f1820069370016,0xa4dcc930800d26e,0xd00349b9c064801,0x9b9c0004b37378c,0x6937378d30034,0xf38a00966e701bc,0x73c600966e002d2,0xf80349b9e6004b3,0x83dc000693738ad,0x2b374a000966e,0x2cdce638a00d26e,0x747400966e80401,0x78016a126e004b3,0xd24c010ea7002d4,0x9669002d2b3789,0x57d3a0087283800,0x4370c580349a1c0,0x4d2866f1a600693,0x2680c4a0f83700,0x9802508e86715bc,0xa865070001a50d0,0xa8400b53d340025,0x8750d08e28034,0xe01349a1bc6994e,0x84c0128473438ad,0x4378bf2be010e68,0xd2686f17f00693,0x64809a4d0d33060,0xe33400d0239a1c0,0x8e68700092cd0d,0x26934378d30034,0x2812508e68701bc,0x9a20d004a11cd0e,0x6fc09a4d11f8025,0x7b8000d0239a1c5,0x45668940012cd10,0x731c50068124d00,0x4b34402009668,0x2cd11d00259a206,0x24d000966898401,0xe34c010ea7002d4,0xa866e004b514d0d,0x2d453438ade0043,0x50052062a19b809,0xa537378919745,0xd26e6f0f9394ac,0x3ac021cd0de2740,0xe27400d26e6f0f9,0x6f1233e4021cd0d,0xa4f6de27400d26e,0xf8034941bc53801,0x966e002d2b378a,0x9b9bc0069283800,0x3f0021d44005a9e,0xd224010e506f15f,0x4e9230087283789,0x2d2b0016941bc,0x700012cdc005a68,0xa4a0de2e600d250,0xd0239b9bc64809,0x940012cdd07b780,0x86124dc04566e,0xd0043941bc4e926,0x6f001a4d0de2be9,0xb53d340025a8650,0xa8400])
def b11 : List Row := readPages 115 [] (limbs [0xd2465b022028070,0x48cb700a5283789,0x3974014a506f13a,0x338021cdcde2466,0xe27400d26e6f0f9,0x6f0f9394021cd0d,0xa4dcde24600d26e,0xe00349a1bc4e801,0x4d4f90087374d0d,0xdb709d00349b9bc,0x880349f5bc004b3,0x6f16f006928378a,0x1cdcdc30a04d26e,0x96507f1b800681,0xd2a2002d4f4dc0,0xa8c00b541373780,0x430021d453b0025,0xd22a010e6e6f123,0x4b1230087283789,0x73789800349b9bc,0xd26e6f13500693,0x6e4012ca0dc2740,0x692d378009650,0xe29200d2506f144,0x9b9bc5ac01a4dcd,0xa07137324c18134,0xe80259ba146f001,0x4966e8c4012cdd0,0x98c012847374c20,0x2d3b4dc00966e,0x4a4021d4e005a77,0x7a74010e506f13a,0x7b9b8006934378b,0x4b50ca0009650,0xcc2de0134a7a68,0x14aa09a00128475,0x94a0de2749198a0,0x9b9bc3e4e532402,0xa5343789d0034,0x4d26e6f0f9348ce,0x8609cd0de2740,0x30034941c04e8f9,0x715bc006937378d,0x83789d1f8010e6e,0x9a1bc4e90500872,0xa4d0de34c9d0043,0x94239a1c56f009,0x3e4d000a5344260,0x29a6014a506f13a,0x3500294a0de2748,0x28052941bc4e8f9,0x2d283809d1f27,0x6928388009656,0x2d600d2507015f,0x941c05bc01a4a0e,0x6928380b98034,0x2b7800d2506f181,0x966e78c012cbce,0x941c00069373cc0,0x1d093738a00d26e,0x5a506f13a3f002,0xd250700012cac0,0x3f4021ca0de2d60,0xd204010e506f13a,0x4e9030087283789,0xc274828043941bc,0x96506e4012ca0d,0x6f14600692db780,0x83789d214050e50,0x7013a48c0218472,0x43c6de274010e50,0xf80259a1e6004b3,0x9a25070001a4d10,0x87424d0e28034,0xe00439ba686f1a6,0x3ac0294dd3438ad,0x25959bc4e8f9,0x6f13a3f0021ca0e,0xe274829de014a50,0x6e13a3e40294a0d,0xc274828052941de,0xd01300c3283b8d,0xa80619b99248cba,0x1cf4c913e398680,0xd26e6492327c02,0x394021ca0c92f20,0x92e800d25064973,0x941925d801a4a0c,0x73787c93e398052,0x54a506f17300693,0x1ca0de2be7c93e0,0x6f13a3e4e500a43,0x193e1a02c018650,0x1373349])
def t8 : BT := .nd (blockTree b10) [5,31,1082593,3115074,4329604,8682760,32505856] (blockTree b11)
def t9 : BT := .nd t7 [5,31,1082401,2165730,4329604,8682760,32770048] t8
def b12 : List Row := readPages 116 [] (limbs [0xf93e1a02c028070,0x9a19a004b34b24a,0xa4dcc9246560043,0xd00439a19257c01,0xec0294dcc92465,0xf81349b99248c9f,0x1cc02903134324a,0xe00349b9c03e49f,0x6f13a0069373787,0x8734380009669,0xd00349b9bc3e4ac,0x27c7b00a5343789,0xe27400d26e6f0f9,0x57cf927c0294d0d,0x1ca0e00025959bc,0x10e506f15f3f002,0x4b2b3789d2460,0xe274930043941c0,0x57cf92b00294a0d,0xe274918043941bc,0x4e8f93940294a0d,0x1ca0e00025959bc,0x14a506f13a3f002,0xca0de2747c9d60,0x649232e83405c03,0x19741a03001866e,0xd02000c3373249,0x980529b99248cba,0xa5373787c9743,0x186506f13a48cba,0x73784f8e6138460,0x941bc57c9f00873,0x94a0de274728043,0x94192394340a402,0x94a0de13e398043,0x9b9a627c500d002,0x87373245d0034,0x300259b99a27c73,0x800259d400b4dcd,0xd26e714012cdcd,0x2e801a4dcc91580,0x28713a81169b992,0x735c04966e69801,0xd26e6f00128ad3,0x30c01a4dcd31800,0x313e4080439b992,0x9b9922e801a4dcd,0xa4f6d32744f8043,0xf8034941a653801,0x941a6004b28334a,0x9b800b0712e0116,0x28ac11ca0d80225,0x32ce04d25071401,0x941a600681c4a0d,0x2d4f4dc0096a2,0x834caf954010ea2,0x9b992394ba00872,0xa07137324918134,0x9438941854e809,0x6494e00693db240,0x2cdcc92be00d250,0xd32400d25069801,0x5a9e9b8012cdd0,0x6995f300021d440,0x83349d1ca010e50,0x14a506995f00692,0xa4dcd313e3986a0,0xf80439b9922e801,0xe80294a0d32be4,0xd00349b9c527c73,0x57c9f0087373785,0xf8e61d8052941c5,0x57c9f0087373244,0x927472804394192,0x27c731080294a0c,0xe2be4f80439b9bc,0x6f13a394021ca0d,0xe1744f8e6014a50,0x941c04e801a4dcd,0x6937378d30034,0x2b7e00d26e715bc,0x6f13a2b0021cdce,0xe34caf93e014a50,0x941c56f001a4a0d,0x90ad2838adf8134,0x941bc4e8e52e802,0x83789d20a728052,0x941bc6993a00872,0x4b2838ade0034,0x838adf813494213,0x2e8340900308ad2,0x29ca014a6e64923,0x94030ca0de2748,0x10e6e6489f1cc34,0x8728324af93e0,0x10034941924e8e5,0x27c7300a528324a,0xa04c0186506f13a,0xc334324af9541,0x9d59227c730d027])
def b13 : List Row := readPages 116 [] (limbs [0xf93e1a04e028170,0x59c09a0712e324a,0xd1ca010c3894192,0x6494200692e3249,0x94a0c928e00d250,0x9b99227c730d402,0x1ca0c92be4f8043,0x14a506493a39402,0x1cdcde13e398740,0x10e506f15f27c02,0xa5283789d1ca0,0xd25c6f13a27c73,0x2040294a0de28e0,0x58061941bc4e89f,0xca0c913e398681,0x649232e8340b403,0xf9f25505e01866e,0x414e500a52834ca,0xa06201865064942,0xc337324919741,0x941a657cf92a833,0x8324a120a728052,0x48cba0d43402c32,0x87401483e9b992,0x2e801a4dcd313e4,0x39f24f80439b992,0xd289698012cdcc,0x57c01a4dccd2460,0xa4b8d300259a19a,0x60043a8a6869801,0x2e8021cdcc92465,0x4b2400966e614f9,0xd26e6491200694,0x6f0012cdcc92460,0x5d433732404d26e,0x6995f2a84c00a41,0x92847289a014a50,0x4149f1400294a0c,0x31f250004373542,0x78cf92a8021cdcd,0xa4d0cd27400d26e,0x280439ba6869801,0x1440294a0e7a848,0x180349b9a63e49f,0x3e4ba00873734c9,0x73249181349b992,0x3e49f14802907d3,0x734c890034a25a6,0x10e6e6992300693,0x6944b247c9740,0x924600d26e64912,0x698f9338021cdcc,0x73247c9a4010e6e,0x6993a27c5900a53,0x872838a009650,0xb8125941924e8ba,0x941bc004a2dca0c,0xa42dca0df8125,0x966e66cf927c73,0x979b3024b37b500,0x5ca0d9a1404d06b,0x10e5066d7300683,0x4b373347c9400,0x4b3780169b9a6,0xa4dce280259b9a8,0x980349a19a4e801,0x9b9a6004b28334b,0x4b374d0d30034,0x31f25200439ea6e,0x698f929c021cdcd,0x734c7c952010e6e,0x979a63e4aa00873,0x979b2004b368016,0x760012cbce28025,0x69373b200966e,0x325a00d2506c90a,0x9a19a4e801a4dcd,0x9a19d004b348016,0x688012cd0d08025,0x2d2e34c009668,0x4b34364009667,0x4334af80349a1c0,0xd2686696b00693,0x66801a4d0cd2e60,0x693d00169ba68,0x74d00096687e9a6,0x438a00d2a2002d3,0x648f92b4021cdd3,0x1ca0c92e600d26e,0x96696493a2b802,0x3e4c00087343340,0xe34c9d00349b9a6,0x10e506994700692,0x692e3249d1860,0x25064947])
def t10 : BT := .nd (blockTree b12) [5,3042,31744,1017858,1082401,8659208,32641156] (blockTree b13)
def b14 : List Row := readPages 116 [] (limbs [0xb9f239868028070,0x509050087373a4c,0x94c6eb8025a09cf,0x9bda63e49f1d402,0x280021cdcd40025,0xc974010e6e698f9,0x9b994024b37b247,0x73247c976010c2b,0x6993a27c8100a53,0x18572836004965c,0x965c6493a2e802,0x941ae004b2832e0,0x2080294a0df8025,0x48052941974e8ba,0x86c2a848293e4,0x28043a89a63e4aa,0x2280a9540c92848,0x1483ea85924e8ba,0x1d44d31f24f9160,0x4d26e649232e802,0xa41f542c92740,0xd2a2648f92e88d,0x23c0294dcc92460,0x80052a799250905,0x694f34c9d1f24,0xd20a010e506995f,0x4149100a54f3249,0xc924014a9e64942,0x24c0294a0d32be7,0xf8034a79a64e8f9,0x3e49c00a52834ca,0xc93a014a506995f,0x27c0294a0d32be7,0x300259b9873e4aa,0x9a19a57c01a512d,0x87514d0d30034,0x100349eda64f0f9,0x966e002d2830ea,0x9f1a6004b3db160,0x6994f0069448016,0xa512d32a000d250,0x94639419b57c09,0x69961006928b500,0x6a0012cde005a51,0xa4dcc5b0c00d250,0xb80259b98961c01,0xd26e844012cdcc,0x65c01a4a0feb160,0x4c22d30034a25a6,0x94185508fc00874,0x414021cf6c90025,0xb4c2005a5061542,0x2d3d80169a000,0x648012d24005a82,0xa1800b50a005a7b,0x5a97002d4b0016,0x967b65c012d340,0xa09c7004b3db780,0x75c012cf6e50025,0x693dbc200969e,0x92a000d2506494f,0x8034a2400b4f6c,0x6496a006937b24b,0x1ca0feb0a00d29e,0x10e6e6999744802,0x8728324a82280,0xf00349b9975f123,0x6999400693732eb,0x693735000966e,0x734c00966e66997,0x180259b9c5004b3,0x9b99c66801a4dcf,0x693737ed30034,0x332e010e6e715bf,0x3e4a000a5514d0d,0x329c00d27b6993a,0x9419a57c01a4a0d,0x94400b4a0d30025,0x941a8004b370016,0x58401a4a0e28025,0x14a0d30034941a6,0x10016a7a6e004b5,0xa7a686993a00875,0xa4a0d32e6af8043,0x300349a1a664801,0x3e4a200a5344a0d,0x2506995f])
def b15 : List Row := readPages 115 [] (limbs [0xf9f252868028070,0x3e4a700a52834ca,0xc950014a506995f,0x2a40294a0d32be7,0x50052941a657cf9,0x4b3730a7c9745,0x7324890034a2592,0x9b9a63e4e000873,0xa4dccd1f2728043,0xa00439a19a4e801,0x3d4021cd0c92be7,0xf9f0010e506995f,0x4e8f900872834ca,0x2cf6c5802594187,0xdb4c00967b66801,0xb50a005a7c002d3,0x2d4b0016a2000,0x4b3db8a00969a,0xa4f6f18025a79d9,0x300259419a53801,0x280259ec00b4a0d,0xd25078c012ca0e,0x55401a4a0d32a80,0x834cab0034941a6,0xd2506995900692,0x56c01a4a0d32b40,0x834cae0034941a6,0xd2506995e00692,0x62c012ca0c3abe0,0x4b28318009650,0x2d2b00169419a,0x4b2833a009668,0x2ca0cf80259419e,0x834400965068401,0x20025941a3004b2,0x9650694012ca0d,0x5a08002ce6b4c0,0x8001691000b47a0,0xb4ac005a51002d2,0x2d2d801696800,0x99800b4c0005a5d,0x5a7b002d360016,0x38025a4400b4f80,0x96506a0012ca0d,0x941ac004b283520,0x6c8012ca0d78025,0x4b28368009650,0x2ca0e00025941b7,0x83b200965071401,0xd2506996000692,0x58801a4a0d32c20,0x834cb28034941a6,0xd2506996600692,0x5b801a53cd32d20,0x8334b78034941a6,0xd2506997800692,0x61c01a4a0cd2f20,0x695100169ba50,0x14a00096507f18b,0xd0034a7a6e004b5,0xa7a6e004b514a0c,0x4b283f8d30034,0x2ca116802594203,0x4ca00096a28f801,0x14b20096a2002d4,0x40025a8a61004b5,0x5a7b9b8012d453,0x96899ec012d3c0,0xa8a83004b515040,0x71401a545490025,0x1d3d370025a8a50,0x96506153a3f002,0x13db240])
def t11 : BT := .nd (blockTree b14) [5,31744,1082411,2164802,5214340,8659944,32505856] (blockTree b15)
def t12 : BT := .nd t10 [5,31744,1015808,2164802,8659231,9471137,32641156] t11
def t13 : BT := .nd t9 [5,159,31744,1082401,3115202,8659208,32641156] t12
def t14 : BT := .nd t6 [5,31,31872,1020032,1082401,8659208,32573506] t13
def b16 : List Row := readPages 116 [] (limbs [0xf9f855068028070,0x9419a004b2b324a,0x3f8021ca0d30025,0xfa02010e506995f,0x4e90500872834ca,0x2d0cc900259a185,0x2a8400d27b65c01,0xd27b648012ca0c,0x41c021cd0c929c0,0xfa12010e506995f,0x57d1100872834ca,0xd274890043941a6,0xd27b698012ca0c,0x57c01a4a0d329c0,0x9274898043941a6,0x941a657c01a4a0c,0x1d0cc92748a0043,0x10e506995f46c02,0x69343349d2460,0xd24c010e5066973,0x4e92d008734b249,0x834caf8034a79a6,0x9a19a57d3a00872,0x4b34316c28034,0xa4d10980259a1a6,0x90034a7a6862c01,0xa1a13004b4334cc,0x4b34434cd0034,0x69508016a7a68,0xdcd000966871da6,0x2d44005a9e002d3,0x438a00d2869ec01,0x69992538021d3d3,0x6934426009668,0x8abe010e68941a6,0x6997a02692834cb,0x4324bf00340ae68,0x96686699200693,0x9a1c5024b3434c0,0x4b3441a00944a,0x434ccb80349a23f,0x966883d9a00693,0xd268002b344a00,0x728012cd0de34c0,0x4b343c2009668,0x2ca0f500259a1e2,0x44080096687f801,0xb002594221004b3,0x9668924012cd11,0x9a254004b344a00,0x98c012cd1308025,0x4b344c8009668,0x2d4100169ba68,0xa8800b53c005a92,0x715bc0269538016,0x44a0e2803412a68,0xa8a686999200873,0xa5453441ed30043,0x40034a8a6894001,0x96a2002d4f4dd3,0x14aa2002b5153c0,0xa4dcc91f27595c0,0xc80439a1924e801,0x668012cacc92be7,0x872834c009650,0x880529419257cfc,0xa52834caf9f25,0x14a506995f3e4b5,0x94a0d32be7c9800,0x941a657cf930402,0x832e9d246610052,0x65d3a48ccb00a52,0x332e7c99c014a50,0x649423f0021cdcd,0x8324a120a010e50,0xb4f6005a68002d2,0xa4a0de0025a4800,0x780529419254001,0x87373247c9a46,0x700349eda64e8f9,0x6995f00692834ca,0x834c9d224010e50,0x6995f3e4d100a52,0x9284829aa014a50,0x5090535c0294a0c,0x94192])
def b17 : List Row := readPages 116 [] (limbs [0x120a6d868028070,0x414dc00a528324a,0x29ba014a5064942,0x3880294a0c92848,0x180529419250905,0xa528324a120a7,0x10e50649423d8e5,0x8728324a11ee0,0xe00349419b4e8f9,0x669420069283349,0x83249e1f8010e56,0x5a506494200692,0x9650668012cac0,0x6496c0069283780,0x8324a11fa010e50,0x94192508ff00872,0x1ca0c9284800043,0x10e506494240802,0x8728324a12060,0x280439419250904,0x614012d04bd2848,0x4b28314009650,0xb39ac9002594190,0x2d1e801682000,0x94800b4a2005a50,0x5a57002d298016,0x1696c00b4b40,0x832800967b002d3,0xb002594195004b2,0x965066c012ca0c,0x941ad004b283560,0x6f0012ca0db0025,0x69283ae009650,0x928e00d25064945,0x9419252001a4a0c,0x6928324a60034,0x92b000d25064950,0x941925a801a4a0c,0x4b283f6c90034,0x434ccb804394229,0x4e9053980294dd3,0xa4a0ca002594592,0x10034941924f001,0x414e700a528324a,0x29d0014a5064942,0x3b00294a0c92848,0x780529419250905,0x2a528324a120a7,0x16e50741a657cf9,0x83b8c2a84828052,0x96507719200692,0x1083502c3283ce0,0x4d0389b99248c9f,0x2a41c4d0c92be0,0xe26e6492327c43,0x907134324af8134,0x9b9a63e49f14002,0x94dcc91f25d0043,0x9b99a3e49f1cc02,0x9bc00b4dcd30025,0x714012cdcd40025,0x693738c00966e,0x320a00d26e698fa,0x9b9a648c01a4dcd,0x2693734c980034,0x300250e2686693a,0x941a651c01a4b8d,0x4b28334b98034,0x74d0d300349b9a6,0x439ea6e004b3,0x2b00a1cdcd31f25,0xd01340e26e648f9,0x5cc09a071343249,0xc974010c3894192,0x966f002d373247,0x9b9a6004b373280,0x6f4012cdcde0025,0xa4dcc91f400d26e,0x180349b99241401,0x649300269373249,0x73249900340e26e,0xd25c6493a00693,0x5cc01a4a0c928e0,0x74d0c900349b992,0xd80439ea6e004b3,0x300021cdcc91f25,0xd186010e506993a,0x27c7500a5283249,0x26e698f9])
def t15 : BT := .nd (blockTree b16) [5,31744,1606719,2164802,5214340,8659944,32505856] (blockTree b17)
def b18 : List Row := readPages 116 [] (limbs [0xd13e4086a028070,0x4e8ba00872834c9,0x19744f815294192,0x3e4021871373249,0x329c00d27b6993a,0x9419a57c01a4a0d,0x94400b4a0d30025,0x941a8004b370016,0x718012ca0e28025,0xa4a0d32c200d250,0x70025a8a5069801,0xd0043a8800b53d3,0x414021ca0d32be7,0xdb240096506153a,0xd2506494e00693,0x698012cdcc92be0,0x83349d246050e50,0x941a657c01a0712,0x873734cc90034,0xd0043941a657d30,0x57c021d3d3434c9,0x32f200d25069973,0x9a1a664809a4a0d,0x94d12834c00d023,0x941a657cf928002,0x834caf9f2550052,0x6493a48cac02a52,0xc9ca5d01520e250,0x4e809a071373247,0x19f2010c389a192,0x6153a0069373249,0x693db24009650,0x92be00d2506494e,0xd250698012cdcc,0x9b8012cdd0d3240,0x414021d44005a9e,0xd224010e506495f,0x4e9230087283249,0x2d28801694192,0x4b2832800966e,0x2ca0de002594197,0x927800d2506f401,0x9ba0f64801a4a0c,0x9b800acdd280025,0xc4a0c92749a8143,0x941925e53a00861,0x4b50ca0c90034,0x92e6af8043a7a68,0x4e9232ec0294a0c,0xd20a67005294192,0x3e4e500a5283249,0x32be00d2506693a,0x6493a3f00a1ca0d,0x92748280430e250,0xa002594400b4a0c,0x96506f0012ca0c,0x6493c00692837a0,0x1ca0c928400d250,0x10e506993a48c02,0xa5283249d2640,0x186506493a414e6,0x832e9d2465d06c0,0x3e49f1cc3700c32,0x91f25d00439b9a6,0x57cf927c0294dcc,0xd2465d0052941a6,0x414e500a5283249,0xd0700186506493a,0xc32832e9d2465,0x9b9a63e49f1cc39,0x94dcc91f25d0043,0x941a657cf927c02,0x83249d2465d0052,0x6493a414e500a52,0xf90221074018650,0x3e49f0087373244,0xa512c900259b985,0x181349b99244801,0x9b800b0712f3249,0x64801a4dcde0025,0x92be550043a8a68,0x648f9338021cd0c,0xf3247c9ca010e6e,0x14a6e9a19200692,0x1cdce29f24f8a00,0x14a6e6f0f92e802,0x2ca0de1f24f8ba0,0xf8e6014a5071401,0x714012cdce01f24,0x41401a4dc005a5e,0x738a9180349b9c5,0x96687013a00693,0x9a1c500692e38a0,0x73787c958010e6e,0x2686f13a00693])
def b19 : List Row := readPages 115 [] (limbs [0xc97439874028070,0x6f10500693738a7,0xa4dcde24600d26e,0xe0034971bc4e801,0x27c8100a5374d0d,0xd174010e507153a,0x27c8400a5283789,0xf90e014a50714f9,0x2e8021cdcd32464,0xd13e014a6e64923,0x3e4021cdcde2465,0x2a9c00d27b7153a,0x941c057c01a4a0e,0x9b800b4a0e28025,0x69514c2d30034,0xf4dc0096a2941c5,0xd20a010ea2002d4,0x9edbc004b30b0a9,0x6928378a70034,0x838a00966e6f15f,0x941c04e92300872,0x692838aaf8034,0xe34c00d26e71592,0x9b9c56f001a4dcd,0x1d3d3438a9d0043,0x8e687159257c0a,0x4b34378d30034,0x438ade01349a261,0x9a25071401a0473,0x83789d246560052,0x6f0f9394ba00a52,0x1cd0de27400d26e,0xd26e6f1233e402,0x6f0012cc2c2a740,0xa4a0de29c00d27b,0x280259b9bc57c01,0xa7a6e6f001a4a0e,0x57d050087510016,0x9246860043941bc,0x6f13a448021cdcc,0x732496246010e50,0x5a506f13a00693,0x9b9bc64801a4dc0,0x984092cdd0a0025,0xa55137002508e6e,0x800259ba0f6f001,0xd01439b800acdd2,0x6811d4330b249,0xf4d00096a1941bc,0x6f13a414ce00a54,0x2747c9ca014a50,0x941c557c01a4a0e,0x1ca0de2747e0043,0x10e506f13a41402,0xc32838a9d2460,0x9b9923e49f1cc3c,0x6937324828034,0x92e800d25064973,0x941925d801a4a0c,0x8324af9f24f8152,0x6495f4140218c72,0x92747c9ca014a50,0x9419250801a4a0c,0xca0c9284828043,0x700f927c730f403,0x94d0e027400d26e,0x941c057cf927c02,0x94a0e0274918043,0x941c04e8f939402,0x2b7e7c93e280061,0x60d42414021cdce,0xe1f25d154014a50,0x27c55148030cdcd,0xf8c0014a6e6f0f9,0x2e8021cdcd31f24,0xe0b201866e648f9,0xa5283789d13e2,0x10e506f13a2e89f,0x87283789d20a0,0xe0134941bc6993a,0x84c0128952838ad,0xb4a0e2b7e04d250,0x5090527c6000c22,0x8324a800349ed92,0x6993a3e4aa00a52,0xa4a0d329c00d27b,0x90043941a657c01,0x3380294a0d32748,0x780529419250905,0xa52834c9d1f26,0x1865064942414e5,0x834c9d2464f8c20,0x6493a48cba00a52,0xc32832e009650,0x9b9a63e4aa26073,0x94c6c9284828043,0x9a1924e8ba26402,0x73807c9544f8052,0x90e687013a00693,0x1831283829d1f20,0x3])
def t16 : BT := .nd (blockTree b18) [5,31775,1015808,1083361,2164802,8682760,32641156] (blockTree b19)
def t17 : BT := .nd t15 [5,31746,1015810,1083361,2164802,8659208,32641156] t16
def b20 : List Row := readPages 116 [] (limbs [0x11f24f8e6028070,0x7154a006937380a,0xa4dccbb0800d26e,0xe00349b9c065c01,0x6f5a6006937380c,0xa4dcdeb5000d26e,0x300259b9c56f401,0x9b9c06fc01a4dce,0x9b800b4bce28025,0x4b37384e00034,0x7404e280349ba11,0xd80259ba15004b3,0x6f13c3f0021cdd1,0x1cdcde28400d250,0x96506e14241402,0x6f14700693d3780,0x1cdcde29400d250,0x10e5065d4942802,0x2873738adfa460,0x148389ba68715bf,0xa4dcde1f25d1400,0xd81439a1bc4e801,0x26809cdcde1f25,0xc804304e686f13a,0x69801a4a0e02747,0x738ade00349b9bc,0x941bc4e8fc00873,0x1cd0de274828043,0x4d2686f1a64e802,0x4a254d0e2b780,0xc9745500529a213,0x9a1bc0069373787,0x73787c992010e6e,0x10e686f13a00693,0x6928380b59f20,0x59f8010e6e985c5,0x5190c008728378b,0xe274868043941a6,0x6f13a4c8021cd0d,0x434cc1a74010e68,0x966885dbc00693,0x985c500693443e0,0xe2747c95a054a68,0x430c000a431ca0d,0x6182014a506993a,0x204030ca0d32748,0x18650715bf4e89f,0x838aaf9f25510e0,0x6f142414e500a52,0x120a4f930018650,0x3e4aa00a54f324a,0x32be00d29e6993a,0x509053940294a0d,0xc9544f806194192,0x57c021ca0e02be7,0x2b7804d2686f1a6,0x3e4e500a4254d0e,0x19f2014a6e715bf,0x4e80a1cdce2b7e9,0x1004316e7b715bf,0x62c09a4a0e02bea,0xfa94010c2b941b8,0x6fd4e02872838aa,0xbabe050c5b941c5,0x67009a0b728380c,0xeb4c04d05b941c0,0x6f5a802682dca0d,0x838ade823416e50,0x941c6044a2d8952,0x8380df813416c4a,0x16e507140928b72,0x9b800b0b7340116,0x28b728384e00134,0x138a00d25084401,0x9650854012ca10,0x715bf0087284760,0xdd3d370125a8a50,0x11f8014aa2002c2,0x4140294a0de2bea,0x100439b9bc50923,0x61409a4a0de2f2a,0x837000d02b941b8,0xa7a616f001a53d2,0x94a0de2bea50043,0x941c56fd5f48c02,0x1cdce2b7ec90043,0xd26e6f1a665c02,0x698021cdce2b780,0xfb78010e6e6fdbc,0x715bf00873738ad,0xf4dd2801259ba0f,0xc94001866e002a1,0x26928378d32be7,0x2805212a50715bc,0xc3283789d2468,0x9b9bc3e4e52e8aa,0xa4dcde2467c8043,0x4d0639edbc4e809,0x6831ca0de29c0,0x737800d26e6f15f,0xa8800b53d3])
def b21 : List Row := readPages 116 [] (limbs [0x31f272954028070,0x715bc006937378d,0x83789d1f8010e6e,0x9a1bc4e90500872,0xa4d0de34c9d0043,0x944a9a1c56f009,0x4e8f900a5344260,0xb8a00d2506e18b,0x7155f524021d3d3,0x838ab42be010e50,0xd2506998300692,0x71401a4a10734c0,0x2ca118002594214,0x1a1a014a6194001,0x2b8030ca0de2749,0x186506f13a3e4eb,0x8378a120a7298e0,0x6fd3a3e4ce02c32,0x919e05845b941c5,0x8c7283789d1f26,0x6f142414f239403,0xea74829f2014a50,0x941bc4f001a4a0d,0xaca0de284868143,0x941c065d3a00861,0x26928380ce0034,0x3012512a50715bd,0x94213004a254a0e,0x4b2838adf8034,0x1ca11e0025941f5,0xd2506f1a64f002,0x84c012ca0e2b780,0x838adfabe010e50,0x9ba50715bf00872,0x8378a1218828052,0x941bc5cd4200872,0x6928324c18034,0xa37800d25083992,0x96508c4012ca10,0x5290d048330ca00,0x300804c8f1a0a0f,0xe2464f832088000,0x48cba0d0029cdcd,0xc9541a00629b992,0x394029ca0d32be7,0x80719419250905,0x73789193e0c8220,0x4e686f15f066b3,0x19741a00530e023,0xd01908c5373249,0x8c139a19257caa,0xc9541a006215838,0x2e8129ca0d32be7,0x15818941974e923,0x8324a120a728053,0x27c190440200e32,0xe2be10d66e6f123,0x98f62b07009cd0d,0x9b99248cba0d002,0x913e398680a0362,0x4882b0700c4f4c,0x158189b99248c9f,0xb03128324bc8235,0x941925cce504882,0xc93e39825315818,0x46a2b047373787,0xd4c5608e506f173,0xc4a0de2be7c93e0,0x3e4e504a6478ac0,0x588560e2506f13a,0x73784f8e6110320,0x6f15f27c0a20313,0xe27472814406250,0x1cc3400a60c4a0d,0x917e00d6746489f,0x6489f2000224dcc,0x730a7c93e0d126e,0x6481930ac118313,0x903351582306289,0xa8ac11831373248,0x158189b99248c11,0xb0460c027378417,0x60139b9940c4c2,0xe02261ec560e023,0x4d411a8ac0c4dcd,0xd0335158189b992,0x30ac118313430a9,0x158230628664819,0x183134324a70335,0x96d9257c01a8ac1,0xb8ac11831340317,0x8985608c189e818,0xc0460c027343281,0x9a1bc064c3d8ac1,0x92c210d45608c18,0xa8ac1183009cd0c,0xc82359419259801,0x66a2b03137324b,0xe023062a29a192,0xb8700c543370226,0xd03260e018a9010,0x8881c0460c5453,0x60139b99248ca0,0x4324af86351ec56,0xd8ac1c0460c0273,0x9a19257caa0c883,0x1ec560e02306013,0xc4dcc92465d0244,0x6495f2fc0220ac0,0x73247c99c0d1250,0x4e819a8ac118313,0x9105608c189a192,0xb03137324981ca0,0xd65b6493a006a2,0x64811aca0c928c0,0x780440e0189ba68,0xd4329ca0c92747,0x60139b99248c9f,0xf86351ec560e023,0xc0460c02734324a,0x27c5006a63d8ac1,0x158230626e6f0f9,0x1831343789d0335,0x4e89f1600a98ac1,0xf8e6094c18941bc,0xb8ac11cdcde1f24,0x15823060139bc20])
def t18 : BT := .nd (blockTree b20) [5,1082431,2065441,2164802,4329604,8682888,32505856] (blockTree b21)
def b22 : List Row := readPages 116 [] (limbs [0xf8e60c804030180,0x26a2b4dcde2464,0xd003515a6e6f130,0x8e68042f2db789,0x30ac11cf4085c56,0x8c1804e686f431,0xe27810d47b15838,0xa8ac1183009cd0d,0xf8235941bc51801,0x46a2b04734378a,0x8d45608e6e6f173,0x307011cdd343780,0x9103808e7a9b811,0xc027373787c9401,0xc6a3d8ac1c0460,0x8c1804e686f13a,0xd17e01107b15838,0x27c7508a7283789,0x1582304e6e6f0f9,0x9cd0de27410d47b,0x2000298ac1c0460,0xf8253941bc4e89f,0xb031373787c9ca4,0x62686f13a046a2,0x7378919f2091056,0x6f13a066a2b0313,0x70335158380627b,0xa8ac1c03128378a,0x15818941bc57c11,0xb0700c027288417,0x85c5606268042e2,0x6f43130ac0c4dc0,0x1583808c1804e50,0x9ca0de2c210d47b,0x6f011a8f62b0300,0x702260e018a8a50,0xa8810b8700c53d3,0xe2748903440e018,0x2882b0700c4a0d,0x5c56941bc4e923,0xb8ac1c03009ca21,0x45c560e0189a018,0x941bd0c4c2b4dc0,0x1ec560e02306013,0xc027283789e0435,0x6f15f026a3d8ac0,0x7378c9023515a50,0x83dbc026a2b0713,0xc4dd2801260e26e,0x510390e26e042c1,0x20ad28378afa600,0x15a506f13a4d40a,0xc4d0de2be9d0344,0x6f179026a2b05e0,0xca0de013515a50,0x629e9a01130715,0x20700c542085c38,0x62506f17357c12,0xb4a0de2f204d456,0x62686f192066a2,0x441ede023515838,0x9a250044c1c0313,0xc8313405160e018,0x2803298721c0600,0x6013941bc57cf9,0x184441ec560e023,0xb07009ca0de2749,0x4e8f93381a98f62,0x94c560e018941bc,0xc4a0de2747c9ca0,0x601394420b8ac1,0x9ca0de862615838,0xa8f62b070118300,0x6013941bc4f031,0xf81351ec560e023,0x6f009a8ad28378a,0xd2460510389ba50,0x4c01220ad283789,0x510560e2506f13a,0x20ad283789d26a0,0x15a506f1734e80a,0x9871344a0de0135,0x941bc4e8f939822,0xd84621ec560e013,0xc4dcc92464f8680,0x57c21a8f62b0460,0x1583808c189a192,0x73787c93e398453,0x86a3d8ac118313,0xe023062686f13a,0xe2be7c93e114c56,0x20f62b0700c4a0d,0x62506f13a48c22,0xc9ca114c7b15838,0xb0700c4a0de2747,0x1cc340880310f62,0x917400d66e6989f,0x6995f27c0224dcc,0xf8e61a04c018a50,0x57c9f0089373244,0x927472804494192,0x1cc340a42314a0c,0xe01804e686489f,0x83249193e0d1056,0x3941a20ac0c0272,0x1581804e50648f9,0x83787c93e398353,0xd00b10ac118272,0x15a6e6492327c42,0xb04734324af8235,0x698f927c5000a62,0x73247c97405126e,0x3e49f1cc0298ad3,0xbcdcd300269b99a,0x34dcd400269bc00,0x31f400d66e71401,0x9b9a641401acdcd,0x6b3734c918035,0xd27404d66e69930,0x96da6004c2b4d0c,0x6b2834ca30035,0x734c009a5066973,0x9a6e9a1a6006b3,0x3e4a000893d4dc0,0x91f25601449b9a6,0x6493a046a2b4dcc,0x92e604d45608e68,0x3e4ba02882b4a0c,0x1cde085c569b992,0x8e6e6502130ac1,0x7b15838])
def b23 : List Row := readPages 115 [] (limbs [0xd0e61a004030180,0x6a2b4dcde1f25,0x920a00d66e648fa,0x9b99248c09acdcc,0xb4dcc926004d456,0xd66e64932006a2,0x51801acb6c92740,0x7324b9813594192,0x9ba6864809a8ad3,0x20713d4dc049838,0x15a6e648f92ec12,0x834c9d17e01107b,0x941924e8c200892,0x734c7c93e3a8053,0x9b9923e4ba00893,0x834c9d13e400053,0x941924e8ba00892,0x7324919744f8153,0x6993a3e40220ad3,0xaca0d329c00d67b,0x300269419a57c01,0x7001794400bca0d,0x28026941a8004d3,0x941a658401aca0e,0x4d514a0d30035,0x89510017a7a6e,0x28244941a657cfa,0x30ac1c4a0c2a748,0x700350e27b64809,0x6495f006b28324a,0x2892834c009a6e,0xd4569419a4e923,0x64801aca0d32be0,0x32be9800449b9a6,0x9a1a64e80224a0d,0x834cb9abe01129e,0x4d65069979006b2,0x6a1c4d0d33240,0xc940014e68941a6,0x2a8029ca0d32be7,0x60153941a657cf9,0x98ad283249d2465,0x9b9923e4e52e80a,0xb4d0c927404d456,0x9b99248cf902882,0xc4a0c2a7408d456,0xe27b6481130ac1,0xc4a0c929c08d456,0x9b99257c09a8ac1,0x26b2834c009856,0x701260e26e86992,0xe2a2022e1c53d3,0x24a0c92be828044,0xe2506493a44812,0x83249d246051056,0xe01894418b8ad2,0xa4c2b4dc045c56,0x1583808c1894194,0x18312832e14987b,0x6f00930f62b0701,0x83249e033515a50,0x64809a8f62b0312,0x74a00498389ba0f,0xe4389b810b0713,0xb4a0c92749a8144,0x941925e53a02882,0xc5432832404d456,0x51038a7a68024c1,0x98ad28324b9abe0,0x941924e9232ec1a,0x299c054c7b15838,0xa61c4a0c92748,0xd6506693a3e4e5,0x3f00a24a0d32be0,0x2814415a506493a,0x42e1c4a0c92748,0x83280898560e251,0x941bc024c3d8712,0x1ca0c927810d438,0x50801a8f62b0701,0x327491804494192,0x6493a4c80a24a0d,0xd20a7300530e250,0x1cc3500c5283249,0xd00449b9a63e49f,0x27c029cdcc91f25,0xd0053941a657cf9,0xa7283249d2465,0x98a506493a414e5,0x73247c93e398760,0x6493a066a2b0473,0x982351582304e68,0x4a62b04728324b,0x62506495f3e49f,0x83249d246091056,0x3e4e504a62b0272,0x988560e2506493a,0x73787c93e398840,0x6f13a046a2b0473,0xc93e094c5608e68,0x20ac0c4a0de2be7,0x15a506f13a48c0a,0x83789d1f2728253,0x27c7302c42b0712,0x4d4569b9bc3e4ba,0x882b4d0de2740,0x30035941c04e8f9,0x715bc006b37378d,0x83789d1f805126e,0x6f13a4141220ad2,0x32740510560e268,0xad34378d])
def t19 : BT := .nd (blockTree b22) [6,2,31744,1015808,1083361,2164802,8659944,32641156] (blockTree b23)
def t20 : BT := .nd t18 [6,2,992,1015808,1082401,2164802,8682762,32641156] t19
def t21 : BT := .nd t17 [5,1015808,1082401,2164802,4329606,8682888,32505856] t20
def b24 : List Row := readPages 116 [] (limbs [0xd13e39804030180,0x4a61c4d109b789,0xe2506f13a3e4ac,0xe27498174094c56,0x27c0b10ac1c4a0d,0x15a506f13a48cba,0x8378d32be7c8053,0x94e50715bc006b2,0xc4a0de27491a0a0,0x6993a48c0a98ac1,0x2b7804d456941bc,0x94213024c1c4a0e,0xd1f272974098838,0xc42b071283789,0x941bc4e9053e4e5,0xb4a0de34c9d0144,0x9a50715bc006a2,0x640302e3284260,0x15a6e6492327c34,0xb04734324af8235,0x6f0f927c7302a62,0x43789d013508e6e,0x57cf927c0a98473,0xd246011018941bc,0x3e4e502a7283789,0xa00620e2506f13a,0x24dcd31f24f8e61,0x15a6e648f92e80a,0x834caf9f24f8053,0x6493a48cba02a72,0xd20a72815315a50,0x10038871283249,0x9b9bc48c9f06411,0xc02734378af8235,0x649232e83400a61,0xf9541a032098a6e,0xc41c04734324a,0x941a657cf92a834,0x832e9d2465d0253,0x414e500a62b0712,0xc80c01c65064942,0xacdcc92464f8680,0x14c239a19257c09,0xacdcde1f24f8e60,0x54c239a1bc4e809,0xc4a0de2be7c93e0,0x941bc4e92300880,0x83789d1f2728153,0x27c730d00310712,0xc97401126e698f9,0x3e49f00a7373247,0x1974054e506995f,0x2a62b4a0c92749,0xe2506493a414e5,0x193e0c822040071,0x6f15f046b373789,0xd068014c5604e68,0x641b14dcc92465,0x4e686495f2a834,0xc9541a006215823,0x2e81a9ca0d32be7,0xe018941974e923,0x9284829ca014c56,0xd019028138ca0c,0x158189b99248c9f,0x183134324af8335,0x3e49f1cc0a98ac1,0xe27404d4569b9bc,0x3e49f02a62b4d0d,0x1814415a506f15f,0x2a62b4a0de2749,0x15a506f13a3e4e5,0x31f24f8e61a0062,0x648f92e80a24dcd,0xf9f24f805315a6e,0x48cba02a72834ca,0x2815315a506493a,0x8871283249d20a7,0x48c9f0d01902c03,0x4324af81359b992,0x3e49f1cc0298473,0x43789d00359b9bc,0x6f15f3e49f00a73,0x83789d246011250,0x6f13a3e4e500a72,0xc93e39868018a50,0x3e4ba00893734c7,0xf9f24f80539b992,0x48cba02a72834ca,0x2815315a506493a,0x8871283249d20a7,0x48c9f0641103003,0x4378af83359b9bc,0xd00298ac1c0273,0xc84629b99248cba,0x9cd0c92be550680,0xd00310ac1c0460,0xd4e506995f3e4aa,0xc4a0cba74919740,0x414e500a62b0700,0xc81a09c65064942,0xc4dcc92464f8680,0x9a19257c19a8ac0,0xf8e6094c5608c18,0xa8ac11cdcde1f24,0x158239a1bc4e811,0x8378af9f24f8253,0x4e92302882b0312,0xc9ca094c56941bc,0x10ac1c4a0de2747,0x698f927c730d003,0x73247c97405126e,0x57cf927c0298ad3,0xd2465d0153941a6,0x3940a98ad283249,0x1c438941924e905,0x92464f8680c81c0,0x9a19257c09acdcc,0xe1f24f8e6014c23,0x9a1bc4e809acdcd,0xe2be7c93e054c23,0x4e92300880c4a0d,0xd1f2728153941bc,0xd0031071283789,0x1126e698f927c73,0xa7373247c9740,0x54e506995f3e49f,0xb4a0c9274919740,0x6493a414e502a62,0xa0320781710e250,0xa8ad373249193e1,0x158239a19257c11,0x73787c93e398053,0x14e686f13a006b3,0x24a0de2be7c93e0,0x14e506f13a48c02,0x14a0de2747c9ca0,0x698f927c730d003,0x26e])
def b25 : List Row := readPages 116 [] (limbs [0xc93e1a01e030080,0x2e80a9ca0d32be7,0x14c56941924e923,0x8ca0c9274829ca0,0x48c9f0d01904003,0x4324af81359b992,0x3e49f1cc0298473,0x43789d00359b9bc,0x6f15f3e49f00a73,0x83789d246011250,0x6f13a3e4e500a72,0xc93e39868018a50,0x3e4ba00893734c7,0xf9f24f80539b992,0x48cba02a72834ca,0x2815315a506493a,0x8871283249d20a7,0x48c9f0641104403,0x4378af82359b9bc,0x2e83400a6090233,0xf032018a6e64923,0x2a7373789193e0,0x626e6f12327c1f,0x73789193e110153,0x9a1bc57c21a8313,0x180532206311818,0x289373784f8e61,0x51088941bc57c9f,0x9911283789d1ca0,0x9b9bc48c9f0b00a,0x92464f85e014c18,0x48c9f0c00a9cdcc,0xf866014c189b9bc,0xd0029cdcc92464,0x680449b9cf3e450,0x2040224dcc913e3,0xf90401126e6489f,0x3e48f0289373244,0x13240098566153a,0x1126e64923006b5,0x6b513247c9220,0x193601126e64923,0x6495f026b373249,0xd1f24f824408e68,0x5a40130ac11baa9,0x2f3730a009985,0x4d3730e009a89,0xbd12c900269b98e,0x2f4c8017a4000,0x24d44b4c009a9d,0x13ae049818a25bc,0x8e897840930475,0x4d3730a828035,0x7324890035a2592,0x7378049a89002f3,0x8e6e7840930313,0x6b373248c0035,0x923400d66e64919,0x9b99247401acdcc,0x6b373248f0035,0x924400d66e64920,0x9b98548c01acdcc,0x6400134dcc50026,0x4d37322009a6e,0x2f04801781d92,0x97808bc8e005e45,0x9b408bcbe005c56,0x9bc00bcdc005c56,0x5e73002f380017,0x480179e400bce80,0x7326009a94002f4,0xb00269b994004d3,0x9a6e6600134dcc,0x9b9a0004d373340,0x6b40134dcd58026,0x4d37362009a6e,0xc4dcde01269b9b6,0x280359b9d7004c0,0x64926006b373249,0xacdcc924e00d66e,0x500359b9924a401,0x6492d026b373249,0x732499803508ea2,0x4d66e64977006b3,0x24c1c4dcf730a0,0x1d44045c239ba68,0xe26e7b992026a1,0x4c1c4dcfb0126,0x1d133401269ba25,0x5002608ea2022e1,0x8e89a181135453,0x38])
def t22 : BT := .nd (blockTree b24) [6,27,31744,1015808,1083361,2164802,8659208,32641156] (blockTree b25)
def b26 : List Row := readPages 116 [] (limbs [0xf8680c822030280,0xa8460c545343784,0x15823941fc7b811,0xacdcc9246500044,0x510239a19257c09,0x204734324af9420,0x4d66e6492328c02,0x8811cd0c92be0,0xf81359b99248ca6,0x2a812204734324a,0xc983808e686153a,0xa8ac1c047433240,0x4d4239a19253809,0x24c11cd0c92be0,0x432404d4239a1bc,0xa866e044c11d453,0x92465f804415838,0x9a19257c09acdcc,0x732491994011023,0x9b9923e4ce00893,0x9b9bc024d448017,0xacdcc920a00d418,0x180359b99244801,0x9a192006b373249,0x73247c9aa01126e,0x9b99248cd800893,0x24dcc91f26d8044,0x1126e648f937402,0x2f2f3247c9ca0,0x6b373ae009a5f,0x432400d66e6492d,0xe01359c400bcdd3,0x3e40a2031374d0d,0xe03260e2a075d3a,0x22e478ac1c4f6e,0xc504f381260e282,0xd66375d5f006a1,0x64801acdcee30a0,0x83f8ee01359b9dc,0x73d9248c0a211f2,0x193e1a80530e26e,0x6495f046b373249,0xf86c014c6308e68,0x57c09acdcc92464,0xf870014c639a192,0x57c09acdcc92464,0xf874054c639a192,0x46a0c4dcde2464,0x14c1b062686f15f,0x9cdcde2464f8880,0x9b9bc48c9f12402,0x408d34378af8235,0x6f09f1cc4c00a64,0x8378af93e05126e,0x6f13a3940221112,0x19f24f8a0014e50,0x45e6e6f00134dcc,0x6f112026a0c5120,0x73789181350626e,0x9ba686f009a8313,0x73787c99c051063,0x3e49f1580298313,0x2a747c82449b9bc,0x16002991e19ca0f,0x181359b9bc3e49f,0x4e811a831373789,0xc8153220469a1bc,0x9911283789d13e2,0xa25923e49f18002,0x6b37324890035,0xc99c01126e64923,0x27c6300a7373247,0xf8c8014e6e6f0f9,0x4e811acdcde1f24,0x30053220469a1bc,0xa7373787c93e3,0x14e6e6f12327c67,0x9cdcde1f24f8d60,0x9b9bc3e49f1b002,0x188d343789d0135,0x5dbc48c9f1b802,0x3e49f1c8029cdc0,0xc91e3980539b9bc,0x3e4910089373787,0xe1f24d80449b9bc,0x9a1bc4e801acdcd,0xacdcde1ea4f8044,0xc80359b9bc3e001,0x9b9b8004d3736a7,0x6ec0134dcdc8026,0x2f03b78009a6e,0x97800bc8e005e09,0x5e6d002f2f8017,0x800179bc00bcdc0,0xbce8005e73002f3,0x2f4480179e400,0x4d3737a009a94,0x34dce000269b9be,0x26e70c01])
def b27 : List Row := readPages 115 [] (limbs [0xf8e60c822030080,0x3f001acdcde1f64,0x73788080359b9bc,0xd66e6f107006b3,0x43801acdcde2120,0x73788880359b9bc,0xd66e6f112006b3,0x48c01acdcde2360,0x73789680359b9bc,0xd66e6f171006b3,0x7b40134dcf53780,0x24d37442009a6e,0x2544005c639ba68,0xd66e6f0f928002,0x2840224d0de2740,0xc94c0112686f13a,0x6f13a006b373787,0x73787c97e011268,0x112686f13a006b3,0x6b39b247c98e0,0xc99401126e64907,0x3e4ce0089373787,0xe1f26c00449b9bc,0x9a1bc3940224dcd,0x1bb49d1f205126e,0x9b9cf6f001a8673,0x1d0029cdce98026,0xd01359b9bc3e49f,0x1d402988d343789,0xd01359b9bc3e49f,0x1d802988d343789,0xd01359b9bc3e49f,0x1dc02988d343789,0xd01359b9bc3e49f,0x1e002988d343789,0xf81359b9bc48c9f,0x1fc02983734378a,0x539b9bc3e49f,0x26b373787c93e4,0x805311a686f13a,0xa7283789d13e4,0x14e506f13a27c82,0x9cdcde2464f90e0,0x9b9bc48c9f22002,0x13787c93e448153,0x9b9bc48c09a8315,0x73787c9ca051018,0x6f13a3e40220313,0x9cc6de2be00d6a0,0xa79bc4e8f923c0a,0x7ca0de2be04d48f,0x6f13a3e49102a64,0x8378af813523e9e,0x3e49f26012991f2,0x90126158236153a,0x64923006a11d44c,0x73247c9ca01126e,0xa81924e8f902893,0x9cc6c92be00d438,0x941bc57cf926c02,0x9ca0de274918044,0x9b9bc48c9f27c02,0xacdcde246550044,0x9c239a1bc57c19,0x73789198e011035,0x9b9bc3e4ce02893,0x73787c9c0011018,0x9b9bc3e4e502893,0xacdcde24600d418,0x110189ba686f009,0x46b37378919e60,0x5108f13a686f15f,0x211f28378af9ea0,0x23e506f15f3e00a,0xacdcde2247c8044,0x180359b9bc48401,0x6f135026b373789,0xdb709d03350626e,0x6f009311e1c0313,0x78313e821723e7b,0x2811723e7e022e4,0x45c8fa1808b91f4,0x23e9a022e47d2c0,0x26a47d3ced0126,0x4011723e506f14e,0xd81179b800b91f3,0x10838a2410b91f3,0x783128378a88235,0x23e506f152026a4,0xa91f28378aa0135,0x4d48f941bc55409,0x26a47ca0de2ac0,0xd013523e506f159,0x57009a91f28378a,0xe2ba00d48f941bc,0x941bc57809acdcd,0x7ca0daabe04d48f,0x23c18941b8044c4,0x44c47ca0dc8126,0xe012623c18941bb,0x23e08022e47b9ad,0x11f1e8117])
def t23 : BT := .nd (blockTree b26) [6,31,992,1015808,1082401,2164802,9731336,32641156] (blockTree b27)
def t24 : BT := .nd t22 [6,31,992,31744,1082401,8659231,32641156,33523778] t23
def b28 : List Row := readPages 116 [] (limbs [0xc93e0c822030180,0x22e47ca0de2be7,0x2f29001723e51,0x22e47caa045e53,0xb91f2c011723e56,0xd811723c1896810,0x45c8f97408b91f2,0x23e68022e47ccc0,0x9b800b91f360117,0x23e7b022f3d0017,0x22e47885400217,0x7ca0de812623e91,0x4988f941be024c4,0x70c09311f283800,0x7ca0ed012623e50,0x23e506f160026a4,0xa91f28378b08135,0x8d48f941bc58809,0xa91e0c4a0de2ca0,0x4d48f941bc59809,0x26a47d3cde2d20,0x7803523e506f16e,0x6f178026b37378b,0x7378bc803523e50,0xe26e6e185026b3,0x63801acdcde0026,0x4b78c901359b9bc,0x941fc6e019a8714,0x14a004988f15818,0x629e9b81130315,0x6f001ad44005c8f,0x34dce480269b9c7,0x1812623e507f009,0xa260f024c47ca10,0x24d37432009856,0x746600988f9422d,0x80026a8a3e004d3,0xa0026a8800bd132,0x49aa29640135452,0x988013031514c20,0x24d514d0009aa2,0xfd12045c8f9ee6e,0x11723e9e022e2,0x5c8fa8408b8315,0x20017a8c00bd440,0x90026a8a71004d5,0x9aa29d80135453,0xa267b004d514f40,0xa10093545410026,0xc8334483160e2a2,0x9aa2a340130c01,0xa8a92004d5151e0,0x3e80225454a8026,0xe2be04d66e6f123,0x57cfb008813cd0d,0xe2be7e0144941bc,0x57d01028847ca0d,0x1a0a01108f941bc,0x6f15f026b373789,0xe2be8382440be68,0x4240a211e0c4a0d,0x6004423e506f15f,0x57c09acdcde2468,0xfa1c0110189a1bc,0x48d10008928378a,0xe2be8881449b9bc,0x53912028847ca0d,0xe2be04d48f941bc,0x6f192026a47ca0d,0x741ede01350e26e,0x1ae6e9400930ad3,0x20c01c833370316,0x10a506f15f45812,0x8378afa3605108f,0x6f12348c02211f2,0xacdcde24800d66e,0x600359b9bc4a001,0x6f130006b373789,0xacdcde26a00d66e,0x40017941bc57c01,0x23e506f169026b3,0xa88537378b58135,0x98135941bc5c801,0x5e409a88537378b,0xe2f404d4429b9bc,0x6f180026a1c4dcd,0x7324c181350e26e,0x9b9bc64809a8ad3,0x38])
def b29 : List Row := readPages 116 [] (limbs [0x193e0c822030080,0x6f009acdcde34c9,0x737e0498389b9bc,0xe26e7140930ad3,0x7300934dce50026,0x34dcf080260e26e,0x73e4009a6e79401,0x98389b9f4024d3,0x9b9f9024d373f00,0x24d283f4009838,0x740204985f9b9fe,0x17e6e8280930bf3,0x4c2b4dd058126,0x34dd0880269ba0f,0x7428009a6e84c01,0xe80269ba1a004d3,0x9a6e88c0134dd0,0x94228004d3744c0,0x24c2fcdd150126,0x746204985f9ba2f,0x49a6e8d80130bf3,0x904013071374740,0xf8ad3748c089a6e,0x4985f9ba49024c2,0x9400930bf3749c0,0x4d5100171ae6e,0x34dd2c80269ba54,0x100260e26e98409,0x49a6e98c0134dd3,0x9b810b0d7374d00,0xb8bf37011718039,0xbce4005c849c408,0x24ee045c849d808,0x5c8417e7a042e4,0x45c38a1008bd040,0x2128f022e4251a0,0x21295022f490017,0xa7c00b91f4f0117,0xa8808b91f508117,0x2e42548045c84,0x29161c550085ea7,0x495360026e6fc11,0x8bc012a9d3738a0,0x14d0de32405126e,0x9a20f6f00220475,0xa8133447c0496a2,0x8026a8a6894001,0xa7a6e9a009ad455,0x4c4bd42045c97,0x2033510316a8a9e,0x57cf92800298c01,0xe274918044941bc,0x57cf9284029ca0d,0xe274918044941bc,0x57cf9298029ca0d,0xe274918044941bc,0x3e4e52a80a9ca0d,0xe27404d4189b9bc,0x6f15f06680c4d0d,0xf80535493600268,0x8928378af9f25,0x38153941bc4e923,0x9831373787c9ca6,0x941bc57cf932802,0x9ca0de274918044,0x941bc4e8f93340a,0xe2747c99c054c8f,0x23e68022e47ca0d,0x53809a91f3d8117,0xe2be04d48f941bc,0x6f192026a47ca0d,0x741ede01350e26e,0xc5a6e9400130ad3,0xa6300720ccdc0,0x112506f13a3e4d3,0xa7283789d2460,0x14e506f13a3e4d5,0x9ca0de2747c9ae0,0x941bc57cf93600a,0xe2747c9b6054c8f,0x3e4dd00a647ca0d,0xc9c4014e506f13a,0x38c029ca0de2747,0x28153941bc4e8f9,0x211f283789d1ea7,0x112506f13a3e002,0x6b37378981f20,0x8370049a506d53a,0x9a506e40130712,0x208002ee6b780])
def t25 : BT := .nd (blockTree b28) [6,31,992,1082401,3115074,8659231,8682760,32641156] (blockTree b29)
def b30 : List Row := readPages 116 [] (limbs [0xc9ca0c822030080,0x94400bca0de2747,0x5e53002f290017,0xd801796c00bcb40,0x837a009a7d002f3,0xd0126941be004d2,0x6f13b006a47ca0e,0xaca0de27800d650,0x20035941bc4fc01,0x6f146006b28378a,0xaca0de29600d650,0x70035941bc53401,0x6f151006b28378a,0xaca0de2ae00d650,0x48135941bc57c01,0x5c801a91f28378b,0x73c2de0135941bc,0x15a6e7940930ad3,0x8740934a0fd0026,0x34a114002615a6e,0x74a0009a6e90401,0x74a8009aa2002f3,0x80269ba59004d3,0x9a6e9880134dd3,0x9ba68004d374c60,0xa1008bd05370026,0x48c022524005c38,0x837800d6506f15f,0x9a1bc6480a24dd2,0x441ede004408e6e,0x9ba6894001acdd3,0x98c0124dd340225,0x941bc4e8f939802,0x83789d1f2738053,0x6f13a3e4e800a72,0xe2747c9de014e50,0x6e13a3e41a9ca0d,0x4d48815823941dc,0x4c444a0ee3780,0x7b78af8144941e7,0x6f1230086444a0e,0xf8680d00629ba4e,0x57c09acdcc92464,0xf8e6014c239a192,0x4e801acdcde1f24,0xf9f24f80539a1bc,0x4e923008928378a,0xd1f2728053941bc,0xd01b00c5283789,0xf81359b99248c9f,0x1cc02984734324a,0xd00359b9bc3e49f,0x3e49f00a7343789,0xd2460112506f15f,0x3e4e500a7283789,0xa038018a506f13a,0x26b373249193e1,0x9805308e686495f,0x6b373787c93e3,0xc93e014e686f13a,0x48c0224a0de2be7,0xc9ca014e506f13a,0x740314a0de2747,0x4d66e6492327c34,0xa611cd0c92be0,0xd66e6f0f927c73,0x27c029cd0de2740,0x18044941bc57cf9,0x394029ca0de2749,0xf0062941bc4e8f9,0x14dcc92465d0680,0x649232e83407c03,0xe1f25d0e6014e6e,0x698f931c0224dcd,0xe27491974014e6e,0x27c340840314a0d,0x92be04d66e64923,0x27c7300a611cd0c,0xe27404d66e6f0f9,0x3e49f02a611cd0d,0x18044062506f15f,0x394029ca0de2749,0x10062941bc4e8f9,0x9cdcc92465d0681,0x941bc4e90539402,0x313e39868118062,0x9b9922e801acdcd,0x14a0d32be4f8044,0x6492327c3409803,0x9cd0c92be00d66e,0x9b9bc3e49f1cc02,0xa7343789d0035,0x112506f15f3e49f,0xa7283789d2460,0x18a506f13a3e4e5,0x73244f8e61a04e0,0x9419257c9f00893,0x14a0c9274728044,0x649232e8340a00b,0x806814826204e6e,0x20ac1c4d0c913e2,0xe2686489f1cc12,0xb07009cd60c5c56,0x158389a197044c2])
def b31 : List Row := readPages 115 [] (limbs [0x986814822030380,0xb0700c4d0de13e3,0xe268648aa046a2,0xc4d0c918a08d456,0x6489f2101a20ac1,0xf81441583804e68,0x26a11cd0c91ca4,0x9022608e50614f9,0x44811a8ac11cf6c,0x181351582394192,0x97810b8ad283249,0xb04734021715813,0x3524005e6e002e2,0x4985608e5065c11,0x6f01130ad283640,0x925608d45606250,0x57c09a8ac09ca0c,0xd32404d4239a192,0xa8650024c11cd10,0xc0474f4d0089838,0x5103808ea1042e1,0x20ad28324919540,0x15a50649232e80a,0xb4a0c9246628144,0x941923e4ce00882,0xbca0c91f2728044,0x836400981397808,0x4d418941bc024d2,0x26a09ca0c920a0,0x1813504e506490a,0x64801a8ad283249,0x91f27880449a250,0x27c730ec1a9ca0c,0x910560e0139a192,0xb027283249193e0,0x941923e4e502882,0xe13e398840d4c13,0x4882b07009cd0d,0x15813941bc48c9f,0x9ca0de1f2728144,0x6f0f927c5000a60,0xe1f24f8e6014e50,0x5c1397808bca0d,0x269b800bcd00,0x941bc42809aca0e,0xaca0de24600d413,0x901359a1bc4e801,0x6f009a87134378c,0x441e0098389a1c5,0x403169a250004d3,0x314022072120293,0xc9ca0112506f0f9,0x27c8402a7283787,0xf815304e506f0f9,0x2031283787c9ca4,0xd6506f1233e402,0x6f001aca0de2be0,0xe274918044a7a50,0x941bc64809aca0d,0xc4a0e2b7804d438,0x802169420f004c1,0x3e4e502a61c8292,0x901350e2506f13a,0x6f009a87128378c,0x841e049838941c5,0xe41494010b0ad2,0x92464f868150062,0x9a19257c09acdcc,0xe1f24f8e6014c23,0x9a1bc4e801acdcd,0x8378af9f24f8053,0x941bc4e92300892,0x83789d1f2728153,0x2e8340b00310712,0xa05c018a6e64923,0x26b373249193e1,0x9805308e686495f,0x6b373787c93e3,0xc93e014e686f13a,0x48c0224a0de2be7,0xc9ca014e506f13a,0xbc0314a0de2747,0x1126e698f927c73,0xa7373247c9740,0x54e506995f3e49f,0xb4a0c9274919740,0x6493a414e500a62,0x19741a060018a50,0xd03200c5373249,0xf81359b99248c9f,0x1cc02984734324a,0xd00359b9bc3e49f,0x3e49f00a7343789,0xd2460112506f15f,0x3e4e500a7283789,0x9866018a506f13a,0x893734c7c93e3,0xf80539b9923e4ba,0x2a72834caf9f24,0x15a506493a48cba,0x83249d20a728053,0x48cba0d03400c52,0x19741d00539b992,0x27c3b02a7373249,0xf823504e6e64923,0x6a61182734324a,0x4e686489f21042,0x29f24f804415838,0xd6896480134dcc,0x48c09acdcc92240,0x4dc005c5697992])
def t26 : BT := .nd (blockTree b30) [6,31,4224,31744,1015808,1082401,8663432,32573506] (blockTree b31)
def t27 : BT := .nd t25 [6,31,992,2065441,2164802,4329604,8682760,28311552] t26
def t28 : BT := .nd t24 [6,31,992,1082401,2164802,5214340,8682760,30408704] t27
def t29 : BT := .nd t21 [6,2,1015808,1082401,4329604,8682760,8683496,32573506] t28
def t30 : BT := .nd t14 [5,31744,1082431,2164930,4591748,8659208,32505856] t29
def b32 : List Row := readPages 116 [] (limbs [0xf8841a022030280,0x304609cd0c2a744,0x1582304e8664819,0x182734324a70235,0x4e686495f046a1,0x182734378089823,0x8ea29a192026a1,0x207009d43370226,0x8e686495f2a80a,0x9cdcc92465d0144,0x9b9923e4ce00880,0x2027343249d0135,0xd65e648f939402,0x110029cdd343240,0x380539b99248cba,0xa737324919742,0x14e6e6492327c48,0x9cdcc92465d0920,0x9b99248c9f12c02,0x734c4f8e6260053,0x1126e648ba006b3,0xa72834caf93e0,0x1126e6489f1cc4d,0xa7283249d1ca0,0x54e6e649232e84e,0xb4a0c92465d09e0,0x94192414e502882,0xe1f24f8a0014c18,0x9a6e5f80134dcb,0x9b9a6004d373340,0x9b9c5004d448017,0x41401acdcf18026,0xacdcd300267353a,0x180359b9a644801,0x6693a006b3734c9,0x24dd3434c00d668,0x4d66e648f92b002,0x882b4d0c92740,0xd00267353a3e4ba,0x5e6e6480134dcb,0x9a6e6980135120,0x9b9e1004d373780,0x41401acdcf18026,0x73248900359b992,0x4d66e64923006b3,0x26a2b4d0f0a740,0x700440e26e9a192,0x3480224dcd31f26,0xd1f201126e648f9,0x4e9050089283a49,0xc93e298053941cf,0x9b9a6004d373247,0xb047343249d0235,0x8e686495f046a2,0x91f24f8aa014c56,0x9b99244801ad12c,0x46b37324918035,0x8d45608e866493a,0xa8ac11cd0c929c0,0x158239a19257c11,0xacdcc91f2670044,0x158239a1924e811,0x83247c93e2e8253,0x941a6024c2b0472,0xb04728378089823,0x14c23941c5024c2,0x24dcd31f24f8c60,0x14e6e648f92e802,0x24dcd31f24f8c80,0x14e6e648f92e802,0x24dcd31f24f8ca0,0x14e6e648f92e802,0x24dcd31f24f8cc0,0x14e6e648f92e802,0x9cdcc92465d0ce0,0x9b99248c9f1a402,0x734c7c93e358053,0x9b9923e4ba00893,0x734c7c93e360053,0x9b9923e4ba00893,0xbb2491974370043,0x193e3780539b800,0x27c7000a7373249,0xc97401126e698f9,0x27c7200a7373247,0xc97401126e698f9,0x2307300a7373247,0xc91e011277648f9,0x3e49100893734c7,0x91f24a00449b9a6,0x648f92580224dcc,0x73247c92e01126e,0x9b9a63e49b00893,0x24dcd31f24f0044,0xd66e698f527c02,0x3e401acdcd31f00,0x34dcc580269b987,0x7334009a6e63001,0x733a009a7a002f3,0xf80269b99e004d3,0x9a6e6840134dcc,0x9b9a4004d373440])
def b33 : List Row := readPages 116 [] (limbs [0xf8e61a022030080,0x82400bc0ed31f24,0x5e5e002f238017,0x700179b400bcbe0,0xbce0005e6f002f3,0x2f3a00179cc00,0xa5000bd12005e79,0x6a00134dcd38026,0x4d37352009a6e,0x34dcd780269b9ac,0x34dc005e5e6c801,0x736e009a6e6d001,0x280269b9c0004d3,0xc00269b800bcbce,0xd66e7640134dce,0x3f001acdcd31f60,0xacdcd300269b99a,0x80359b9a63f801,0x64905006b3734c8,0x66801348e005e07,0x4d3734c009a6e,0x734c8380359b9c5,0xd66e69909006b3,0x43801aca0d92140,0x734c8880359b9a6,0xd66e69912006b3,0x48c01acdcd32360,0x34dcd300269b99a,0x325000d66e71401,0x9b9a64b401acdcd,0x22f343349d0035,0x34d0ce802615a69,0x4344009a6868401,0x38017971a6004d3,0x269a1b2004d3,0x9a19a57c01acd0e,0x6b34334b58035,0xd2e600d66e69971,0x9ba6866801acd0c,0x7a9a6006b3d0017,0x4d373d6009a6e,0x34dd1080269a1fa,0x3544005e6e9a001,0xcdc009a6e9a801,0x1126e9a1c5006b5,0x893734c7c9400,0x300449b9a63e4a3,0x2a80224dcd31f25,0x434c00d6686693a,0x698f92ac0224dd3,0x73247c95801126e,0x7334009a7a002f3,0xe00269b9a6004d3,0x9b9923f001acdcd,0x6b37324828035,0x927404d66e64923,0x15a69022e2b4d0c,0x24c2b4d0cb8126,0x43780498569a19a,0x9a1925cc09a8ad3,0xc4dd3432404d456,0x780440e27a022e1,0x2c00224dcc91f25,0xc96401126e698f9,0x6493a026b373247,0x91f259804415a68,0x698f92d00224dcc,0x73247c96c01126e,0x15a686493a026b3,0x24dcc91f25b8044,0x4d66e648f92e002,0x882b4d0c92740,0xd00449b9923e4b9,0x3e001acdcc91ea5,0x730a7c80359b992,0x800269b98a004d3,0x9a6e6440134dcc,0x209002f03b240])
def t31 : BT := .nd (blockTree b32) [6,31,31744,1015808,1082401,2164802,8659936,32641156] (blockTree b33)
def b34 : List Row := readPages 116 [] (limbs [0xd0e61a022030180,0x2e2b4bcc91f25,0x2e2b4da045e5f,0x9c000bcde005e6e,0x5e74002f398017,0xa0017a2400bcf20,0xa00269b993004d4,0x9a6e6580134dcc,0x9b999004d373300,0x6800134dccd0026,0x4d3734c009a6e,0x34dcd680269b9ab,0x736c009a6e6c401,0x280269b9bc004d3,0x9a6e75c0134dce,0x648fb006b373b00,0xacdcc91f800d66e,0x80359b9923f801,0x64905006b373248,0x4d3734c009a6e,0x73248380359b9bc,0xd66e64909006b3,0x44401acdcc921c0,0x73248900359b992,0xd66e6491b006b3,0x6980134dcc92460,0x6b37378009a6e,0x925a00d66e64928,0x9b9924b801acdcc,0xb8ad2e3249d0135,0x43ae04985699c08,0x9a1925a409a8ad3,0xacdcc92e200d456,0x98389b9ea64809,0x9ba68024d374420,0x24d374d4009838,0x432e04d438a866e,0x9a1a6006a1c4dd3,0xc4dd3437804d66e,0x9b9923e4bb00881,0x24dcc91f25e0044,0x1126e648f92f402,0x893734c7c97e0,0x200449b9923e4c2,0x3141224dcd31f26,0x5c5608e5e648f9,0x8d6506c80134dc0,0xa8ac11ca0c92140,0x110569a1924e809,0x89373247c98c0,0x580449b9a63e4ca,0x3380224dcc91f26,0xc9a401126e698f9,0x3e4d80089373247,0x91f26d00449b9a6,0x9a1a63940224dcc,0x73a2c91f201126e,0x300359b9d2004d3,0x9b9d1004d3739ed,0x3504e7a74828044,0x327405126375c01,0x1d00298ad3439ed,0xd00449b9a63e49f,0x1d4029cdcc91f25,0xd00449b9a63e49f,0x1d8029cdcc91f25,0xd00449b9a63e49f,0x1dc029cdcc91f25,0xd00449b9a63e49f,0x1e0029cdcc91f25,0xd00449b9a648c9f,0x1e4029cdcc92465,0xd00539b9923e4ba,0xa7373247c9743,0x9a6e668f927c7b,0x648fc006b3734c0,0xacdcc920a00d66e,0x158239a5924e811,0x20ac11cd0cd0226,0x8d66e648f92b002,0x20ac11cd0c92740,0x14e6e648f92e802,0x9cdcc91f25d0fa0,0x9b99248cba1f802,0x734c7c93e3f8053,0x9b9923e4ba00893,0x734c7c93e400053,0x9b9923e4ba00893,0x834c9d13e408053,0x941924e8ba00892,0x83249d174410053,0x698f927c8300a72,0x26e])
def b35 : List Row := readPages 115 [] (limbs [0xf9081a022030280,0x30ac11cbcc91f24,0x9022608e5069809,0x7140930ac11ca0d,0xc93e42815308e50,0x2180298472834c7,0xd00449b9a63e49f,0x21c029cdcc91f25,0xd00449b9a648c9f,0x220029cdcc92465,0x480539b99248cba,0x6b5134c7c93e4,0xc9740111854e905,0x64923006ac2a747,0xb542c927404d66e,0xa81924e90500882,0x13247c93e460153,0x9b99248c01a8475,0xad44c91f25d0044,0x280449b99248c01,0x2380a9cdcc91f27,0xd423a89923e49f,0x4e809acdcc92460,0x92be04d456a8592,0x3e4e5008811cd0c,0x43249d00359b992,0x6993a3e48f00a73,0x24a0d32be00d69e,0x14e9e6493a41402,0xad3cd32747c9220,0x28044941a657c01,0x2540a9d3cc92748,0x94c56941924e923,0xc53cc92747c92c0,0x9419257c01a8ac1,0xb4a0c9274918144,0x6493a3e49702a62,0x8324af803515a9e,0x941924e92302892,0x32be7c936014c56,0x57cf9278029ca0d,0x19584f8053941a6,0x3e4ba0089373249,0xad12c900269b985,0x180359b99244801,0x9b9bc004d373249,0x30313430a9d0135,0x4d4560628664811,0x26a0c4d0c929c0,0x480440e2a19b992,0x3800224dcc92466,0xc9ca01126e698f9,0x69923006b373347,0x24d0cd27400d66e,0x112686495f3d002,0x892834caf9ea0,0xc00449419257cf7,0x3e40224a0d32be7,0xd24600d66e69921,0x941874e801acdcc,0x9ed8b004d370017,0x6980134f6cd0026,0xa1400bcf8005e7b,0x5e89002f440017,0x28026a6800bd2c0,0x9a9e7640134f6e,0x6694e006b3dbc60,0x2f2834c009a50,0xa2400bcf6005e6e,0x78c0134a0e28026,0xaca0d32a800d650,0xb0035941a655401,0x69959006b2834ca,0xaca0d32b400d650,0xe8035941a657001,0x6995e006b3734ca,0x34a0c3abe00d650,0x8318009a5062c01,0xb00179419a004d2,0xbcdc005e68002f2,0x34a0ce8026a4800,0x833e009a5067801,0x10026941a1004d2,0x9a506900134a0d,0x735a6004d2834a0,0x5e3d002f040017,0x8801794000bc880,0x4a6005e52002f2])
def t32 : BT := .nd (blockTree b34) [6,31,31744,1019904,1083361,2164802,8659208,32641156] (blockTree b35)
def t33 : BT := .nd t31 [6,31,31744,1015808,1083361,2164802,8659208,30544004] t32
def b36 : List Row := readPages 116 [] (limbs [0xc93e1a022030080,0x96c00bcb4d32be7,0x5e60002f2e8017,0x700179b000bccc0,0xbcf8005e7b002f3,0x34a0d38026a4400,0x8352009a506a001,0x78026941ac004d2,0x9a506c80134a0d,0x941b7004d283680,0x7140134a0e00026,0x7640134dc005e50,0xaca0d32c000d650,0x10035941a658401,0x69965006b2834cb,0xaca0d32cc00d650,0x70035a79a65a401,0x6696f006b2834cb,0xaca0d32f000d650,0x280359419a5e401,0x9b9a6004d37316c,0x4d37324c38035,0x34dd0780269b9a6,0xb544005e6e94001,0x6b5100179b800,0x14a0009a507f18b,0x10017a7a6e004d5,0xd68969992006b5,0x9400134dd0d3340,0x2f4f4dc009aa2,0x34dce3b4c00d6a2,0x83f8009a6e72001,0x7802694203004d2,0x9a6e8640135130,0x9ba34004d2845a0,0x9400135451f0026,0x950013544005e89,0x4d514b2009aa2,0x3545310026a8a61,0xdcdc009aa29a001,0xbd3c005e89002f3,0x3545388026a8800,0x14ec009aa29c801,0xd8026a8a7a004d5,0x9aa2a080135133,0x9a89002d515060,0xa8a8e004d5151a0,0xa54013545490026,0x35452838a00d6a2,0x2544005e9e9b801,0x112506995f3ec02,0x24d2830a9d1f80,0x929c00d4569ed92,0x9599257c01aca0c,0x9419a004d370017,0x3f80224a0d30026,0xfa020112506995f,0x4e90500892834ca,0x2f30801794185,0x22e1c4dc045e68,0x2f41001715a7b,0x2f3db24009a92,0x22e2b50c045e85,0xb8714481170e288,0x2f4b8017a5800,0x24d3db2e009a9a,0xdb780098389eda6,0x50026a09c7004d3,0x29e75c0134f6e])
def b37 : List Row := readPages 116 [] (limbs [0x293e1a022030080,0x6480134a0c2a848,0xbca0c929c00d67b,0x2f3700179a000,0xa4800bd12005e7b,0x6f00134a0d30026,0x6b283c2009a50,0x92b200d65064954,0x9419256801aca0c,0x2f2b324af8035,0x66801352a005e6e,0x2f2834c009a50,0x4d37378009a6e,0xf324b48035941c5,0xd66e6496f006b4,0x64801aca0fe30a0,0xacdd170026941fc,0x70026a8a5069801,0x38044a8800bd3d3,0x4240224a0d32be8,0xfa1c0112506995f,0x57d1100892834ca,0xd274890044941a6,0xd67b6980134a0c,0x57c01aca0d329c0,0x734cc90035941a6,0x941924e91304893,0x834caf803515838,0x9ed924e91402892,0xa8ac1c50c085c38,0xd80449419253801,0x4880224a0d32be8,0xd2460112506993a,0x15a56022f283349,0x5e6e002f340017,0x9a506740135240,0x941a2004d283420,0x6c80134f6d30026,0x6b28380009a50,0xd2be00d6506994e,0x5e506980134a0c,0xd6507140134dc0,0x5cc01aca0cd2d60,0x8334bc80359419a,0xd66e6497c006b2,0x64801acdcc92fc0,0x34dcd300269b99a,0x73c6009a6e71401,0xd66e69997006b3,0x9400134dd07b340,0x69801acdc005a6e,0x34dce500269b9bc,0x73fc009a6e78401,0xb00269ba1a004d3,0x9a6e9240134dd1,0xa0a6e004d514a00,0x5e9e002f468017,0xe0035a9c00bd440,0x4e92602893738ad,0xc4d2085c5695992,0x15a506680930ac1,0x24a0d32be940044,0xd69e6993a4b402,0x4bc0a24a0d32be0,0xd00440e29e6493a,0x61409acd0cd2be9,0x434c0098389a18b,0xe023941f0044d3,0x62c01acd1098026,0x334cc90135a7a68,0xe28684c0930714,0x4d34434cd0035,0xbd3d340026a8650,0x438ed30035a8400,0xf00179ee68004d3,0xf4d4009aa2002f4,0x10026a1a7b004d4,0xa7a6871401ad434])
def t34 : BT := .nd (blockTree b36) [6,31,31744,1082401,2165730,4329604,9741609,32768000] (blockTree b37)
def b38 : List Row := readPages 116 [] (limbs [0x713e1a022030080,0x69801acd109b24a,0x32e2af80449a250,0x9a1a65e809aca0d,0xacd0c92fc00d438,0x498389a19a64809,0x7140930713434c0,0x34d10680260e268,0x332e04d6688fc01,0x83d9a006a1c4d0d,0x22d344a0009a68,0x4378d301350e668,0x49a687280130ad3,0x7a80130ad343c20,0x4d343fc009a50,0x34a11080269a204,0x4492009a688d801,0x500179a250004d3,0x44a8009aa1002f3,0x180269a261004d3,0x5e6e9a00134d13,0xf0017a4800bd040,0xad4e005ea2002f4,0xd4389a1c56f009,0x6480224d12838a0,0xcdc049aa29a1a6,0x9a20f6980220475,0x3545344a000d6a2,0x74d000d6a2a8401,0xf0026a8800bd3d3,0x70035a8800b5454,0x3e4a000a750d3d3,0xc942014e506995f,0x28c029ca0d32be7,0x30053941a657cf9,0xa72834caf9f25,0x1126e649232e8aa,0x6b3db4c9d1f20,0xd2be00d6506994e,0x9a506980134a0c,0x941a6006b2838a0,0x894f4dc009aa2,0x90026941854e905,0x9419253801acf6c,0x892834caf8035,0xf80359419a4e923,0x6993a00892834ca,0x3324af8044a7a68,0x9a25069801acd0d,0x834caf9f2558053,0x648f9394ac00a72,0x24d0c927400d66e,0xd66e648f93ac02,0x3e40224d0c92740,0x2a7400d66e64923,0x15a7b6480934a0c,0x6b28324a70035,0x34dc005e566495f,0x834c009a5066801,0x49a6e86992006b2,0xa8800b8714f4dc0,0x24a0c92be7e0044,0x512506495f41402,0x20ad283249d2240,0x15a506493a48c0a,0x9a008b8ad2b0117,0xa4800bcdc005c56,0x24c2b4a0cb8126,0x83780498569419a,0x941925cc09a8ad2,0x34dd07b2400d456,0x701160e26e94009,0x6493a4980a20733,0x92be9d004415a50,0x9a21a64801acd0c,0x24c1c543280126,0xc542045c38a7a68,0x6493a48caf02a61,0xf9f258005315a50,0x48cb202a72834ca,0x9815315a506493a,0x98ad283249d2465,0x941a657cf92d002,0x83249d2465b0153,0x4e9232dc0a98ad2,0x1970054c5694192,0x2a62b4a0c92749,0x15a506493a48cb9,0x7324919745d0053,0x9b99248cbe00893])
def b39 : List Row := readPages 115 [] (limbs [0x49741a022030080,0x3380224dcc92466,0x927400d66e648f9,0x648f93800224d0c,0xb4d0c927404d66e,0x9b9923e4e100882,0x34dcc91f2728044,0x920a00d66e6f001,0x9b99248c01acdcc,0x4d343249d0035,0x74d0c900359a1bc,0x9b99248cee00893,0x24dcc9246798044,0xd66e649123e402,0x48c01acdcc92420,0xacdcde00269b992,0xd00359b9924d401,0x45e61002f2830a9,0x15a7b022e1c4dc0,0x22e2b4f6c90126,0xb8ad44011715a85,0xb52c045c38a2408,0xb812615a9a022e2,0x9eda6024c2b4f6c,0x30ad3db78049838,0xf3ae049a7b72801,0x15a7b7840930ad4,0x53801acf6f18026,0x22f37001794192,0x307144811715a7b,0x8378009a5069801,0x18026941e1004d2,0x9419255401aca0f,0x6b28324ac8035,0x92ba00d6506495c,0x9599257c01acdcc,0x9419a004d370017,0x9b800bca0d30026,0x7140134dcde0026,0xb53cc92d204d650,0xd66e6496f006a2,0x61409acdcc92f20,0x83f80098569b992,0x98569ba0f024d2,0xe66e022d374a00,0xa8800b8714f0117,0x30713738ec90135,0x4c1e049a507f001,0x9a6e8600130ad4,0x9ba1a004d374320,0x8980134dd100026,0x4d3745c009a6e,0x35132800269ba35,0x14c4009aa296401,0x5c389ee6e024d5,0x5c38a7808bd120,0x5c38a8408bd400,0x20017a8c00bd440,0x354c005ea5002f5,0x14e4009aa29c401,0xd0026a8a76004d5,0xe2899ec0935453,0xa34013073448116,0x26b5152a009aa2,0x300350e29e9b997,0xa7a6e004d514a0d,0x9b9bc026b510017,0x895100170e29e,0xe00449b99248cfa,0x4140224a0c92be7,0x2a7404d66e64923,0x9ed92024c1c4a0c,0xaca0c929c00d438,0x700179419257c01,0xe0026941a6004d3,0x9ba1a64801aca0d,0x545280026])
def t35 : BT := .nd (blockTree b38) [6,31,31744,1083361,1113121,3115074,8659208,32641156] (blockTree b39)
def t36 : BT := .nd t34 [6,31,31744,1082401,4591748,8659208,8659944,32573506] t35
def t37 : BT := .nd t33 [6,31,31744,1082401,2164802,5214340,8659944,32505984] t36
def b40 : List Row := readPages 116 [] (limbs [0x29741a022030080,0x430022545373248,0x1a2001126e64923,0x4e9120289373249,0xc4dc045c5694192,0xb812615a7b022e1,0x941bc024c2b4a0c,0xa8ad283c2049856,0x4d4569419253809,0x24c2b4dd07b240,0xccdc0458389ba50,0x941924e91802881,0x83249d232051056,0x6493a4680a20ad2,0x92748e814415a50,0x4e91e02882b4a0c,0xd23e05105694192,0x4800a20ad283249,0x1014415a506493a,0x882b4a0c92749,0x200359b99248d23,0x64928006b373249,0xacdcc925800d66e,0x900359b9924c001,0x64935006b373249,0xacdcc926c00d66e,0x4d4389b9924dc09,0x26a2b4a0c92700,0xd013515a5064939,0x6280930ad2830a9,0xb4a0c8012615a50,0x4985694191024c2,0x82008b8ace6b240,0x22e2b47a045c56,0xb8ad28011715a44,0xbca4005c5694408,0xb8ad2b011794c00,0xb4b6045c5696808,0x11715a5d022e2,0x45c5699808b8ad3,0x45e6e002e2b4d80,0x15a91022e2b4f60,0x24c2b4a0c98126,0x832a04985694194,0x15a506580930ad2,0x24c2b4a0cb8126,0x833404985694198,0x15a506800930ad2,0x24c2b4a0d58126,0x8362049856941ad,0x15a506d80930ad2,0x2e2b4a0de0126,0x30ad2837e049a6e,0xe013515a5075c09,0x4f809a8ad283249,0x927e04d45694192,0x64942006a2b4a0c,0xacdcc928600d66e,0x4d4569419251009,0x6a2b4a0c928c0,0x929a04d66e64949,0x6494e026a2b4a0c,0x8324ab813515a50,0x9b99257c01a8ad2,0x5a409aca0d30026,0x92d600d45694192,0x9b9925b401acdcc,0xa8ad28324b90135,0xc80359b9925cc01,0x6497a046b37324b,0x932404d4560e26e,0x9b997024c1c4dcc,0x30713734c049856,0x498560e26e6f011,0x784093071373940,0xc4dcf181260e26e,0x498389b9f2024c1,0x7e8093071373f00,0x34dcff00260e250,0x7416049a6e82801,0x9a6e83c0130ad3,0x9ba13004d374220,0x8680134dd0a0026,0x4d3743a009a6e,0x34dd1180269ba1f,0x8450049a6e89801,0x9a6e8a80130712,0x9ba36024d374620,0x38])
def b41 : List Row := readPages 116 [] (limbs [0x19741a022030180,0x4c2b4dd233249,0x34dd2600269ba49,0x74a0049a6e93801,0x49a6e9500130713,0x984093071374b20,0x34dd3100260e26e,0x281260e26e98c09,0x9ba68024c1c4dd3,0x2e1ccdc045838,0x9c800bce2005e6e,0x5e77002f3b0017,0x101179e800bcf00,0x90117a3400b8714,0xf0117a5400b8714,0x8117a7c00b8714,0x20017a8800b8715,0xc550045ea7002f5,0xe26e94197026a1,0xabbc9b001370316,0x801269ba0f6f001,0xe66e022c1c4dd2,0x4940a24dd188025,0x3014415a506493a,0x2882b4a0c92749,0x51056941924e927,0x20ad283249d2520,0x15a506493a4a80a,0xb53cc9274968144,0x941924e93302882,0x4324b7a74011056,0x15a5064977026b3,0x3071283dcc28135,0xc542045e6894001,0x4d438a7a68024c1,0x24c1c4a0f73240,0x4440009838941f6,0x4983894225024d3,0x94009307150c8c0,0x30715081170e286,0x81260e2a195009,0x9ee68024c1c5433,0x2e1c53c045c38,0xa9400bd44005ea0,0x9b809353d350026,0xc50d3d81260e2a1,0x49838a8682024c1,0x65c11a87150d240,0x4012615838a8650,0x9a1a6006a1c53d3,0xc5432837804d69e,0x11038a7a68024c1,0x89344a0c929c0,0x400269aa506495f,0x9a25069801acdd3,0x1d433741ec90144,0x966e9a21a006a1,0x9ba50026b3748c0,0xf4dd34013508ea1,0x5c23a8408b8474,0xa869e9b809ad440,0x984811d42085823,0x941924e9232ec0a,0x927491978054c56,0x48cbd02a62b4a0c,0xf005315a506493a,0x892834caf9f25,0xf80539419257d05,0xa72834caf9f25,0x54e506493a48cc2,0xc4a0d32be7c9880,0x6493a48cc502a60,0xd24663015315a50,0x3240298ad283249,0xd00359b9923e4e5,0x3e4ca00a7343249,0x1996014e506995f,0x3300a9ca0c92749,0x14c18941a657cf9,0xacdcc91f26919c0,0x110189a1924e809,0x4d283349d1f20,0x834ca700359eda6,0xd6506995f006b2,0x3f00224dcd33240,0xd20a0112506493a,0x45e68002f283249,0x5e7b002e1c4dc0,0x2506f00135240])
def t38 : BT := .nd (blockTree b40) [6,31,31744,1083361,3115074,8659208,29224827,32641156] (blockTree b41)
def b42 : List Row := readPages 116 [] (limbs [0x299c1a022030080,0x4480224a0c929c8,0xd2280512506993a,0x48c022071283249,0x92740512506993a,0x84c0130713434cc,0x92747c9a0014e68,0x941a657c01aca0c,0xdb249d1f2690153,0x9419253809a8ad3,0x83249d224051056,0x6493a48c0a20ad2,0xd20a6a805315a50,0x414d602a7283249,0xb80530e2506493a,0xa7283249d20a6,0x54e506995f3e4d8,0xb4a0c9274919b40,0x6493a414db00a62,0x9274829ba014e50,0x4e9053780a9ca0c,0x29be054c3894192,0xa61c4a0c92748,0x112506993a3e4e2,0xa7283249d20a0,0x112506993a3e4e3,0x2a7283249d20a0,0xe2506493a414e4,0x83249d1ec728053,0x941924e8f700892,0xbca0cd2747c8044,0x34a0cf002695800,0x8348009a5068401,0x900269eda6004d2,0xd6507000134a0d,0x57c01aca0d329c0,0x34a0d300269419a,0xd2d600d65071401,0x9419a5bc01aca0c,0x6b28334b98035,0x833400d66e78d92,0xa8a5069801acdd2,0x3f0022505370026,0x34ac005e506493a,0x8378009a5066801,0xd65064942006b2,0x3f40224a0c92d60,0xd1fe0112506493a,0x4e9000089283249,0x927481004494192,0x6493a40c0224a0c,0x83249d208011250,0x941924e10502892,0xaca0c927200d438,0x28026a097a4e801,0x9a506280134a0c,0x94191024d283200,0x2ee6b24009838,0x91008bc7a005e08,0x94400bca0005c38,0x45e53002f290017,0xe256022e1c4aa0,0x96800b8712c0117,0xe25d022f2d8017,0x9a7b002f300017,0x94195004d283280,0x6640934a0cb0026,0xc4a0cd01260e250,0x9838941a0024c1,0x941ad004d283560,0x4c1c4a0d88126,0x34a0de0026941b6,0x927600d65075c01,0x941924f001aca0c,0x6b283249f0035,0x928400d6506493f,0xd6506f00134a0c,0x51801aca0c92880,0x8324a5803594192,0xd6506494e006b2,0x57c01aca0c92ae0,0x8324b48035941a6,0x9a507e992006b2,0x4e9080289284500,0xd21405103894192,0x42c0a2071283249,0x781440e2506493a,0x881c4a0c92748,0xa0144941a64e912,0x2881c4a0c92748,0x38941924e91c])
def b43 : List Row := readPages 115 [] (limbs [0x19ca1a022030080,0x7140134a0d32749,0xaca0d32be00d650,0x781449ba5069801,0x881c4a0c92749,0x601269a1e36493a,0x9a21f004c11ca0f,0x6a11ca1110126,0x834c00d6689419a,0x112829a00135432,0x89344a0d32be0,0x300539ba6869992,0xa7283249d20a7,0x14e506493a414e7,0x9ca0c9274829d00,0x941a657cf93a402,0x9ca0d3274918044,0x941924e9053a80a,0x92747c9d6054c38,0x9419a024c1c4acc,0x83249d1f8051038,0x6493a4140a20712,0xd20a7681530e250,0x3b8029871283249,0x78053941a657cf9,0x2a7283249d20a7,0xe2506493a414f0,0x83bcc2a747c8053,0x941cf6995f00892,0x83b8c2a74828053,0x9a5077192006b2,0x4e92302a7283ce0,0x900340e25074992,0x1cc3500c537498c,0xd00449b9a63e49f,0x27c029cdcc91f25,0xd0053941a657cf9,0xa7283249d2465,0x18a506493a414e5,0x734c7c93e3986c0,0x9b9923e4ba00893,0x834caf9f24f8053,0x6493a48cba00a72,0x9274829ca014e50,0x27c730e00314a0c,0xc97401126e698f9,0x3e49f00a7373247,0x1974014e506995f,0x394029ca0c92749,0xd0062941924e905,0xacdcc92464f8841,0x14c139a19257c09,0x24dce29f24f8e60,0x14e6e6f0f92e802,0x9ca0e2abe7c93e0,0x941bc4e9232e802,0xa6ef4dcc90125,0x18a506f13a414e5,0x73247c93e280760,0x8e686493a046b3,0x91f24f8e6094c56,0x9b800b8ac11cbcc,0x9b99a004d3d0017,0x6f00134dcd30026,0x6b37380009a6e,0x920a00d66e648fc,0x9419242811acdcc,0x732491803515823,0x8e686493a046b3,0x30ac11cd2085c56,0x1583808e6865c19,0x30ac11cd0cd0226,0x8985608e686f011,0x46a2b047343800,0x8d45608e6864942,0xa8ac11cd0c92860,0x158239a19257c11,0xb04734324b58235,0x8e6864973046a2,0x1cdd3432408d456,0xe0239e810b8701,0x1cd0c9274550344,0x3e4ac00882b0701,0x43249d02359b992,0x3e4ba00882b0473,0x91f26282449b992,0x1ec0298ac11ca0c,0xd02359b9923e49f,0x4a62b047343249,0x8e50648f927c84,0x91f27293e054c56,0x6493a026a0c4dcc,0x92467c804406268,0x941854e811acdcc,0xc4f6c903260e018,0x6494e026a2b0700,0x8324af813506250,0x45c1895808b8312,0x5e6e002e0c4d00,0x62506680935240,0x24c0c4a0d30126,0x8380049818941bc,0x941925bc09a8312,0xc4a0c92f204d418,0x49a6e86992006a0,0x9b8113031514a00,0x2544005c380629e,0x62506495f3f00a,0x4a0c92be828044])
def t39 : BT := .nd (blockTree b42) [6,31,31744,2065441,3115074,4329604,8659336,32505856] (blockTree b43)
def t40 : BT := .nd t38 [6,31,31744,1344545,2165730,4329631,8659208,32505856] t39
def b44 : List Row := readPages 116 [] (limbs [0x193e1d822030180,0x22e2b4a0c92749,0xc03134031715a56,0x900179b800b8ac1,0xe01894197064d4,0x30ad28334049856,0x12615a506f009,0x64942046a2b4a0e,0x928604d45606250,0x6495f026a2b4a0c,0x8324b5813515a50,0x941925cc11a8ad2,0x8324bc813515818,0x9ba0f64801a8ad2,0x42c1c4dd280126,0xd24c0510390526e,0x4e80a20ad283249,0x90135062686495f,0x94009303134434c,0xc53d3402260e2a1,0xe018a8410b8700,0xc4d107b24af8144,0x58189a250024c0,0x98720c8300a4d01,0x9419257cf92a80a,0x83249d246091018,0x3e4ac02a62b0712,0x18144062506495f,0xa62b4a0c92749,0x512506495f3e4ba,0x98ad283249d2460,0x941924e8f93380a,0x92747c9ca054c38,0xe256022e1c4a0c,0x24c1c4a0cd0126,0x8380049838941bc,0x9419250809a8712,0xaca0c928600d438,0x4d4569419257c09,0x6a1c4a0c92d60,0x92e600d6506496f,0x9ba5064801aca0c,0xc4a0c92747e0144,0x941924e90502881,0x83249d246051038,0x941924e80220ad2,0x92747c9d6054e68,0x1cc3e00c41c4a0c,0xf81539b9a63e49f,0x10312834caf9f24,0x648f927c730fc03,0x1cd0c927408d66e,0x57cf927c0a98ac1,0xd24605101894192,0x3940a98ad283249,0x18838941924e8f9,0x734c7c93e398800,0x6995f3e49f02a73,0xf8e620806206250,0x4e811acdcc91f24,0xf8153158239a192,0x203128324af9f24,0x15a506493a48c0a,0x83249d1f2728153,0x27c501080310712,0xe27408d66e6f0f9,0x1cc1298ac11cd0d,0x15823979bc3e49f,0x6f123006b370017,0x1cd0de27408d66e,0x8e686fc1930ac1,0x4378a1023515838,0x6f15f046a2b0473,0x437808d45608e68,0x2a81a207011cdd3,0x1583808e686f13a,0x83787c93e420253,0x27c8700a62b0472,0x92be08d66e64923,0x27c0a98ac11cd0c,0x4d4189b9bc3e4e5,0x880c4d0de2740,0xd02359b9bc48cf9,0x64c1c03130b0a9,0x4d4560e0189edbc,0x26a0c4a0de29c0,0x40117062506f15f,0x901359b800b8313,0x9d8013031514c2c,0xc5452837804d6a2,0xe018a7a6e044c0,0x4e9120689510017,0x510560e018941bc,0xb8ad283789d2460,0x5c560e0189a018,0x62506fc1934dc0,0x8378a1023515838,0x64949006a2b0312,0xb4a0de2be04d66e,0xe26e6f192046a2,0x24d37428009856,0xb4dc0098389ba61,0x7b7800d6a7002f3,0xe26e9400934dd0,0x4e80a2073370116,0x90135062686f15f,0x6f009a87150cc2c,0xf4d0089838a8650,0x62a1042e1c0314,0x4324afa92051038,0x6496857c0a20313,0x6268])
def b45 : List Row := readPages 116 [] (limbs [0xf93e21022030180,0x24c0c4d10a324a,0x3cd00498189a261,0x9a20f6f009a8315,0xb031344a0049818,0x54c39064189a018,0xc4a0de2be7c9540,0x941bc4e92304880,0xd1f267015315838,0x3940a9871283789,0x4d438941bc4e8f9,0x26a1c4a0de2840,0x9003515a506f15f,0x941bc006b374c2c,0x83789d24605126e,0x985924e80220ad2,0x14d12837800d668,0x6f0f927c7312003,0x9cd0de27400d66e,0x941bc4e92327c02,0x83789d1f2728053,0x3e49f1cc4b00c52,0x43789d00359b9bc,0x6f13a48c9f00a73,0xe2747c9ca014e50,0x27c551400314a0d,0xe27404d66e6f0f9,0x27c6000a609cd0d,0xc97401126e698f9,0x2e89f00a7373247,0xe27404d66e6f0f9,0x4e8f900880c4d0d,0x7378d30035941c0,0x1126e715bc006b3,0x89283789d1f80,0xe0026941834e905,0x6f1a64e80224d0d,0xc4d0e2b7804d668,0x600539a213004c1,0xa7283789d1f25,0x18a5060d3a3e4ba,0x83789d1f24f8a60,0x18a506f15f006b2,0x73247c93e300aa0,0x8e686493a046b3,0xe1f24f8e6014c56,0x9a1bc4e801acdcd,0xdb789d1f24f8053,0xd6506f14e006b3,0x4480224a0de2be0,0xd2460112506f13a,0x3e4ce00a7283789,0xc9ca014e506f13a,0x1580314a0de2747,0x18a506f13a3e4ba,0x83789d1f2728ae0,0x4e90527c5800c52,0x193e2d8062941bc,0x1740314a0de2749,0x54e506f0f927c73,0xc4a0de2747c93e0,0x4d6506f15f006a1,0x26a1c4a0de3240,0x781260e250715bc,0x5250062c2b4a10,0xc93e2f00620e419,0x1800314a0de2be7,0x1126e698f927c73,0xa7373247c9740,0xd67b6993a3e49f,0x57c01aca0d329c0,0x9274828044941a6,0x9419253801acf6c,0x24a0d3274890044,0xe2506493a4500a,0x9ca0d3274918044,0x9ed924e8f92e80a,0xb4a0c929c04d456,0x941924e91202882,0x83249d246051056,0x4e8f93380298ad2,0x9274828044941a6,0x4e8f93480a9ca0c,0xc9ca014c5694192,0x4140224a0d32747,0xf8c4098a506493a,0xb03128324af9f24,0x18818941a6024c2,0x73787c93e398d20,0x14e686f13a006b3,0x9ca0de2749193e0,0x941bc4e8f939402,0x31f24f8e6350062,0x648f92e80224dcd,0xc93e398de018a6e,0x21c7300c5373787,0xd00449b9c53e49f,0x230029cdcde1f25,0x700539b9bc3e49f,0x6b373787c93e4,0xf930014e686f13a,0x2e80224dcd31f24,0x927404d66e648f9,0x4e90500882b4d0c,0xc93e4d015398d92,0x2e8022047373247,0x613e054e6e648f9,0x26a0c4dcde1f25,0xd0044062686f13a,0x48c01acdcde1f25,0x43789d01359b9bc,0x9ba686f001a8313,0xacdcde1f2648044,0xa00449a1bc4e801,0x3e40224d0de2747,0x2507013a])
def t41 : BT := .nd (blockTree b44) [6,31,32736,1082401,5214340,8659208,8682760,32573506] (blockTree b45)
def b46 : List Row := readPages 116 [] (limbs [0xc93e39822030080,0x9b800bcd0e02747,0x52401aca0e20026,0x8380af80359b9c5,0xd6507016b006b2,0x5f001aca0e02e60,0x7378bf00359b9bc,0x5e506f181006b3,0x9b9bc60801acdc0,0x6b3734cc18035,0x734c009a6e64984,0xd66e70192006b3,0x7000134dcde3340,0xacdcde34c00d66e,0x280269b9c06f001,0x180269b800bcbce,0xd66e7980134dcf,0x70001acdce2b7e0,0xb4dd2800269ba0f,0x7398e280359b800,0xa00269ba01004d3,0x9a6e8c00134dd0,0x9ba61004d374740,0xa1000bced370026,0x112a7002f478017,0x2f283789d1f80,0x9a400bcd0005e56,0x941c0004d370017,0x8928378b58035,0x10044941bc4e8fd,0x40c0224a0de2748,0xd20a0112506f13a,0x941b9004d283709,0x9a000bcb6de0026,0x6f146006b3d0017,0x24dcde29200d650,0xe2506f13a4280a,0x8928324a48035,0x60044941925250b,0x4341224a0d328c8,0x110560e2686f13a,0x6b283809d2460,0x2b7800d66e6f1a6,0x6f13a4c80224dce,0x4378bf274011268,0xd6686f17f006b3,0x64809acd0d33060,0xe33400d4389a1c0,0xe2687000934d0d,0x26b34378d30035,0x281260e268701bc,0x9a1e3004c1c4d0e,0x7cc0134d0f30026,0x3071343ea049a68,0x4424009a6883401,0xb81269a213004d3,0x9a21f004c1c4d10,0x8e00134d1120026,0x307134478049a68,0x2b7e04d66890c01,0x83dc0006a1c4d0e,0x22d344a0009a68,0x4398e280350e668,0xd00269a201004d3,0x9a689840134d11,0x112a7002f424d00,0x26b34378d32be0,0x300440e268715bc,0x6f00224dd34378d,0xd154014e6e9a1c5,0x4e809acdcde1f25,0xc958014c189a1bc,0x95800bca0de2747,0xe26e022f340017,0x5cc01aca0e00026,0x7378c90135941bc,0x9ba0f6f009a8713,0x42d374a0009856,0xd1f80110390666e,0x4e9230089283789,0xe3249d0144941bc,0x83dbc006a1c4d0d,0x268])
def b47 : List Row := readPages 115 [] (limbs [0xd15839822030270,0xa61c833343789,0x14e506f13a3e4af,0x9ca0de2747c96c0,0x941bc4e8f92dc02,0x73787c98e5d0153,0x9a1bc4e809a8473,0x73787c9ca011023,0x112686f13a006b3,0x6b37378861f20,0xc27400d66e6f130,0x9a506e40134a0d,0x6f144006b2d3780,0xc4dcde29204d650,0xe26e6f16b026a1,0xa8ad37324c18135,0x498569ba146f009,0x8c40130ad3743a0,0x3071374c2049a6e,0xb4dc009a6e98c01,0x254e005e77002f3,0x512506f13a41c02,0x20ad28324a4a120,0xd6686f16b4e802,0x9840934d10eb780,0x34d13180260e268,0x297e014ea79a001,0x4300224a0de2748,0x2988014e506993a,0x314029ca0c92928,0x48135941bc4e8f9,0x3180a98ad28324a,0x14c5694192524f9,0xacb4d32747c98e0,0x38044941a651001,0x394029ca0d32748,0xe0044941c04e8f9,0x1ec0314a0de2747,0x9a566f13a3e49f,0x4e8fc0089283800,0xd1f2560053941bc,0x2e87f00c5283789,0x62941bc4e8f9,0x14a0de2748293e4,0x715bc3e49f2100b,0xc93e4380620e250,0x48c0224a0e2abe7,0x1974054e507153a,0xa62b4a0de2749,0x112507153a3e4e5,0xc5283789d20a0,0xa79bc4e8f927c8e,0x8928378af8035,0x28053941bc4e923,0xc5283789d1f27,0xa79a64e8f927c98,0x892834caf8035,0xd0153a79924e905,0x20ad4f3249d1f25,0x15a506493a48c0a,0x83249d20a728053,0x4e9232b09f00c52,0xc9ca5d0053941bc,0x6f13a026b373787,0xe2467c804404e68,0x9edbc4e801acdcd,0x6b28378a70035,0x737800d66e6f15f,0x90144a8800bd3d3,0x8809ca0de2748,0x40117941bc4e923,0x4d44a9b808b8273,0x6a1c4dcde3240,0x74a0009a6e83dbc,0x729c60e66e062d3,0x9cd0de2be9d0244,0xa86506f001a86a0,0x22e09d3d340126,0xd24664805304ea1,0x3e4e500a7283789,0xe34c00d6507013a,0x9b9c56f001acdcd,0x24a0de2747e0044,0x112686f13a41402,0x26b34378d32740,0x980260e268715bc,0x57cf93d0029cd10,0xe274918044941bc,0x4e9053e4029ca0d,0x8378a700359edbc,0x1126e6f15f006b2,0x6b283809d2460,0x2b7800d66e6f1a6,0x7015f4e80224dce,0xaca0dc31600d650,0xa00269edbc69801,0x9edc56f001acf70,0x70001acf7098026,0xf4c2e28035a7a50,0x48044a7a84004d4,0x5380224a0e2abea,0x8428009a506f1a6,0x12])
def t42 : BT := .nd (blockTree b46) [6,31,1015808,1082529,4329604,8682760,32505856,32573506] (blockTree b47)
def t43 : BT := .nd t41 [6,31,1015808,1082401,2164802,4329604,8682888,32505984] t42
def t44 : BT := .nd t40 [6,31,31872,1082401,2426946,4329604,8659208,32505856] t43
def t45 : BT := .nd t37 [6,31,31744,1083361,2165730,8659208,32641156,33521664] t44
def b48 : List Row := readPages 116 [] (limbs [0x71f24f822030080,0x57c0224a109b78a,0xe2fc00d65071568,0x941a660c01aca0d,0x6b28380c90035,0x8380009a506f19a,0x5e506f1a6006b2,0x900179b800bcd00,0xa00269420e004d4,0x941c06f001acdd0,0x9a000bca0e28026,0x9420d004d370017,0x8fc0134dd098026,0xaca0e2b7e00d650,0x800169420f70001,0x9a50731c5006b2,0x94206004d284020,0x8c00134a10a0026,0x4d28474009a50,0x2f42001798650,0x7434de34c0112a7,0x70026a8a50004d3,0xe0044a8800bd3d3,0x9b80135452838ad,0x3f0029d44005e9e,0x30044941bc4e923,0x4e80224a0de2749,0x837800d6506f15f,0x4e912414029d3d2,0xe274918044941bc,0x701179a000bca0d,0x6f13a4d40220953,0x4378afa74091250,0x6f179006a1a8473,0xc4a0dc30a04d650,0xd69e941b8006a1,0x984013543283780,0x2f4f4d0009a9e,0x8378afa920112a1,0x6f13a48d0d04a72,0xa224014c560e250,0x4e80224a0de2748,0x2b7804d6506f1a6,0x94213004c1c4a0e,0x83789d264918053,0x941bc5f93a00892,0xa87128380c90135,0x126941bc66801,0x6f1a6006a1c4a0e,0x9b808bcd0005e50,0x6f009ad24005c52,0x838a049838941c0,0x45c389a008b8712,0x941e3004c1c4dc0,0x7cc0134a0f30026,0x3071283ea049a50,0x8424009a5083401,0x4001794213004d2,0xb81261be6e022f3,0x9421f004c1c4a10,0x8e00134a1120026,0x307128478049a50,0x2b7e04d65090c01,0x83dc0006a1c4a0e,0x6a1cca0045a50,0x8402009a50731c5,0x800269423a004d2,0xf8044a9c00bd092,0x6f001aca0de34ca,0xe34cc90044941c5,0x9b9c56f001acdcd,0x34dd07b78d30044,0x24dc005a6e94001,0x9a6e83dc56f002,0x966e002d374a00,0x57d3a02a753cdc0,0xe013512a686f1a6,0x84c0930713438ad,0xd378d3004419e68,0x9aa19400134d10,0x2a1002f4f4d00])
def b49 : List Row := readPages 116 [] (limbs [0xe2744f822030180,0x22e11d3d3438ad,0xca109803508ea1,0x8017a7a68004d5,0x6f1a66495f02a75,0x438ade023508e68,0x6f1a600881c0473,0xb4d12800269a20f,0xe01446dc399a010,0x24c11cd107b8ad,0x1cd00858239a250,0x32a79a00928481,0x4669b231508215,0x18936466a19b9bc,0x83789d2465d1540,0x4e8f9394ac00c52,0xd1f2758053941bc,0x48cf900a7283789,0xfa740512506f13a,0x6f001a84728378a,0x9274918153a7a50,0x6f001a87128378c,0x10732801169420f,0x6f13a48cc72e803,0xe2747c99c014e50,0x4e8f9394029ca0d,0x22f340017941bc,0x7378c901350e26e,0x9ba0f6f009a8713,0x42d374a0009856,0xd2460111c60e66e,0x6493a0289283789,0x7b7800d4389a1bc,0x45a689400134d10,0x4d4f900a61ccd00,0x7a740112506f13a,0x6e185026b28378b,0xf4a0dc00350e250,0x49aa0941bc006b4,0x5240a20714f4c20,0x6015308e506f15f,0x98ad283789d2468,0x941bc4e92c48c0a,0x83789d260011056,0x941bc4e93500892,0xaca0de2929d0044,0x18135941bc5ac01,0x64809a8ad28324c,0xa37804d4389420e,0x9421d004c1c4a10,0x9400934a1188026,0x2f3180170e261,0x7cdcde32404d2a7,0x38062a7e6e004aa,0x14a0de274829ca6,0x6f13a3e4e532403,0xd1f26919c018a50,0x414f900a7283789,0x32740112506f13a,0x715bc006b28378d,0xc528426009a50,0x941bc4e9053c8e5,0x83789d1f27a0053,0x6f13a3f0f900a72,0x83789d20a011250,0x941bc4e90d00892,0x24a0de274990044,0xd6506f17e4e802,0x66801aca0e03240,0xaca0e00026941bc,0xe0135941bc69801,0x71401307128380d,0x4d283c6009a50,0x34a0f98026941e6,0x841a009a507d401,0x9802694212004d2,0x9a5085c0134a10,0x94224004d2843e0,0x8f00134a11c0026,0x6b28486009a50,0x7b8004d650715bf,0x9250042c2b4a10,0x34a0e638a00d439,0xd012615a5080409,0xa1250004c2b4a11,0x6995f0089538017,0x838ade0035941bc,0x9ba506f1a600892,0x9cdd2838ade0044,0x941bc4e9053e802,0x8378c92747e0153,0x9420f6f009a8712,0x9872124a0085856,0x941bc4e90c41402,0x24a0de274918044,0x112506f13a4c002,0x489283789d26a0,0xe023941bc5253a])
def t46 : BT := .nd (blockTree b48) [6,31,1082401,4329604,8682760,8683496,32505856,33523778] (blockTree b49)
def b50 : List Row := readPages 116 [] (limbs [0xd20a72822030080,0x64801aca0c93069,0x8428de00359420e,0x8802694223004d2,0x5e619400134a11,0x40016a9c00bcd00,0x6f1a64e92300a73,0xc4a0e2b7804d650,0xd005394213004c1,0x289344a0de34c9,0xd4239a250715bc,0x57c119cd1284260,0x682424d91b9a1bc,0x8a6478d0507a928,0x57cf92a83404803,0x9868098071941a6,0x893734c7c93e3,0xf80539b9923e4ba,0x2a72834caf9f24,0x15a506493a48cba,0xc93e398680a8071,0x64905006b373247,0xaca0c92e600d66e,0xb0035941925d001,0x3e49f02a728324b,0x2804423e506495f,0x394029ca0c92be8,0x10035941924e8f9,0x50905008928324a,0xc93e39826294192,0x891e15ca0de2747,0x3e49f1cc3405803,0xacdcd300269b99a,0x280359b9923f001,0x6493a026b373248,0x24d0cd002615a69,0x4d66e648f92b002,0x882b4d0c92740,0xd80539b9923e4ba,0x46b373247c93e3,0x14c5608e686493a,0x34acc92be7c93e0,0x834c009a5066801,0x9419257cfc00892,0x24a0c92be828044,0x15a566493a48c0a,0x4980a24a0cd0026,0x6005315a506493a,0x28928324af9f25,0x14c56941924e923,0x24a0c92be7c9740,0x15a506493a48c0a,0xb3249d1f2728053,0xe00449419a004d2,0x4140224a0c92747,0xc9d6014e506493a,0xec0314a0c92747,0x8d66e648f927c73,0x98ac11cd0c92740,0x9419257cf927c0a,0x83249d246051018,0x4e8f93940a98ad2,0xf8e601883894192,0x4d2b3789d1f24,0xe2747e0044941c0,0x4e8f92b0029ca0d,0xc93e3d8062941bc,0x5c038ca0de2747,0x9b9a63e49f1cc34,0x9cdcc91f25d0044,0x941a657cf927c02,0x83249d2465d0153,0x1cc340600388ad2,0xd00449b9a63e49f,0x27c029cdcc91f25,0xd0153941a657cf9,0x88ad283249d2465,0x57cf92a83407803,0x120a728053941a6,0xd01f00e328324a,0x54e506995f3e4aa,0x1ca0c9284829ca0,0x27c730d02000e21,0xc97401126e698f9,0x3e49f00a7373247,0x1974054e506995f,0xa62b4a0c92749,0x18a506493a414e5,0x83789d1f25d0e60,0x3e4aa0d02200e32,0x1974154e506995f,0xc04609ca0cba749,0x414e500a63d8ac1,0x50e6018a5064942,0xe32834c9d2185,0x6489f1cc3409c23,0x8324af93e01126e,0x941924e8e500892,0x83789d13e398053,0x27c730d02900c52,0x98741a006294192,0x2e801acdcd313e3,0x32be4f80449b992,0x27c73108029ca0d,0x92be4f80449b992,0x6493a3940224a0c,0x32744f8a0014e50,0x6493a2e80224a0d,0x91744f8e6014e50,0x9b9a63e401acdcc,0x4d283349d0035,0xb8ad2e0117941a6,0xc4a0d802269b800,0x4d6507140130f61,0x6a2b4a0d328e0,0x2506995f])
def b51 : List Row := readPages 115 [] (limbs [0xf8e61a046030080,0x9400134dd07b4c4,0x2a80224dc005a6e,0xd1580112506993a,0x3e4ba0289283249,0x927400d4569b992,0x5c5697008bca0c,0x1ee5065c0934dc0,0x6b81134a0d30026,0x837800987b0e250,0x4d47b941bf024d2,0x6a2b4a0c928e0,0x74a0009a6e83d92,0xd18001126e002d3,0x4e8c300892834c9,0x327472804494192,0x4e89f204029ca0d,0x92745d0044941a6,0x57cf927c029ca0c,0x32be9d0044941a6,0xa7a5069801aca0d,0xaca0d3324af8044,0x800169420f69801,0x6493a394ba00a72,0x83249d246051250,0x6495f4e80220ad2,0x34a10d32400d650,0x29ca014e9e94001,0x4e80224a0c92748,0x8426009a5069992,0x4e89f1cc3500c52,0x92745d0044941a6,0x1cc420e80314a0c,0xf93e05126e6489f,0x3940a20f728324a,0x980531ee506493a,0x892838a9d13e3,0xd8062941bc4e8ba,0x14a0c92744f8e61,0x6f13a27c7310803,0xd8312837e089a50,0x4e8ba27c7300c43,0xe274828044941bc,0x6993a4300a24a0d,0xe34c9d00440e250,0xd6508500134a0d,0x84c0134a0e2b780,0xdca0e2b7e04d650,0x27c730d02400e23,0xc97401126e698f9,0x3e49f00a7373247,0x1974054e506995f,0xa62b4a0c92749,0x18a506493a414e5,0x83789d20a4f8e60,0x941a64e90c00892,0xd13e39868128071,0x64942006b283249,0xf8e61a04c01c650,0x2a80224d0cba744,0x193e014e686493a,0x2a8029ca0cba749,0x280539419257cf9,0xe328324a11f27,0x6489f1cc3a0d027,0x8324af93e01126e,0x941924e8e500892,0xe3249d13e398153,0x9419250801a8ad2,0x98ad28324a38135,0x941924e89f20402,0x92744f8e61a8062,0x27c730e80314a0c,0xa05801c6506f13a,0x9ca0d32be7c9541,0x941925090539402,0xc93e39868168071,0x3e4ba00893734c7,0xf9f24f80539b992,0x48cba02a72834ca,0x2805315a506493a,0xe3283249d20a7,0x649424149f1cc2f,0x32747c954014e50,0x2a8340c0038ca0d,0x28053941a657cf9,0xe328324a120a7,0x698f927c730d031,0x73247c97401126e,0x6995f3e49f00a73,0x927491974054e50,0x414e500a62b4a0c,0x986601c6506493a,0x9ca0c92848293e3,0x941a64e8f92a802,0xf9f2550681a0071,0x414e500a72834ca,0x986a018a5064942,0x2893734c7c93e3,0x14c5b9b9923e4ba,0x9ca0d32be7c93e0,0x941924e9232e80a,0x9274829ca014c5b,0x27c420e80314a0c,0xf8a0014e6e64923,0x2e80224dcd31f24,0xf8e6014e6e648f9,0x6980134dccd1f24,0x6b3738a009a6e,0x324600d66e69905,0x9a19a4e801acdcd,0x69801acb8d30026,0x91f25600449ba68,0x4dcc])
def t47 : BT := .nd (blockTree b50) [6,2050,31744,1015808,1082401,8659208,8659944,32641156] (blockTree b51)
def t48 : BT := .nd t46 [6,31,2065441,2165730,4329604,6494406,8682760,32505856] t47
def b52 : List Row := readPages 116 [] (limbs [0xd0e61d068030080,0x6980134dcc91f25,0x6b37378009a6e,0x924600d66e64905,0x971924e809acdcc,0xf4dd3432404d45b,0x6993a27c8100a61,0x83249d174011250,0x649232e89f00a72,0xdb4c9d1f201126e,0xd6506994e006b3,0x6980134a0cd2be0,0x7140134dc005e50,0x35452834c00d650,0x2544005e9e9b801,0x9a506153a41402,0x6494e006b3db240,0x34dcc92be00d650,0xd24601125069801,0x6995f006b283349,0x24dcd332400d650,0x5129e9a1a64e802,0xa87d3434cc92be0,0x500539a25069801,0x2a72834caf9f25,0x16e506493a48cac,0x73247c9ca5d0053,0x112686493a006b3,0x6b37324919f20,0xdb24049a506153a,0x9419253801a8b73,0x4d37324af8035,0x7434c90035941a6,0x5c3ea7a6e024d3,0x6495f4140225440,0x83249d224051250,0x6493a48c0a20b72,0x44d37001716e50,0xe012616c1694197,0x941bf044c2dca0d,0x741ec9003516c16,0x4583e9ba50024d3,0x6493a02881fcdc0,0xf4d004983ea8650,0x4e90533802987d4,0xd1f272805394192,0x6995f006b283349,0x83249d1f8011250,0x941924e90500892,0x50801aca0de0026,0x327491804494192,0x3e4aa1100314a0d,0x29ca054e506995f,0xc415ca0c92848,0x941a657cf92a845,0x31f24f8e6230062,0x648f92e80224dcd,0x32be7c93e014e6e,0x4e905394029ca0d,0xc95424806294192,0x2e81a9ca0d32be7,0xf82b941974e923,0x9284829ca014c80,0x414e51280314a0c,0x9896018a5064942,0x893432e9d13e3,0xf80539a1924e8aa,0xa72832e9d2464,0x18a50649423e4e5,0x834c9d154398980,0x941974e8ba00892,0x92844f8e6268062,0x27c521400314a0c,0xc97401126e698f9,0x2a89f00a7373247,0xe1f201126e698f9,0x5f942006b2834c9,0x6b3734c009a50,0x8b4c00d66e69997,0x649423f00a24dd0,0xd2848280440ae50,0x5e506480134a0b,0x5c2b9ec08bcd00,0x9a5065c0135240,0x941ca004d283780,0x54001aca0f08026,0xd1f250005394192,0x2e8aa00a72834c9,0xd1f201126e648f9,0x9419a004d282fc9,0x9ec00bca0d30026,0x78c0134a0e28026,0xaca0d329c00d650,0x30035941a657c01,0x4e8fc0089374a0d,0x927482804494192,0xd65065c0134d0c,0x4480224a0c92840,0x2506993a])
def b53 : List Row := readPages 116 [] (limbs [0xd15428068030080,0x69801acd109b249,0x120a6701539a250,0x33c02985728324a,0x28153941a64e8f9,0x105728324a120a7,0x6993a3e49f14403,0x83249d20a011250,0x1108094197024d2,0x2a72834c9d2460,0xfa506493a3e4ba,0x210015ca0cb8226,0x16e506493a48c0a,0xf0560eca0cb8526,0x1545200c4400b61,0x980539b9923e49f,0x893734c7c93e3,0xf80539b9923e4ba,0x6b3db4c9d1f24,0x32be00d6506994e,0x6493a4140224a0d,0x24a0c929c00d67b,0x112506993a44802,0x89283249d2280,0xd0153941a64e923,0xa8b73db249d1f25,0x901449419253801,0x2882dca0c92748,0x14c5b941924e923,0x24a0d32747c99c0,0x14e506493a41402,0x9ca0c92747c9a40,0x941a64e8f939402,0x14a0c9274828044,0x6995f3e49f15003,0x120a4f8c6018a50,0x3e4aa00a728324a,0xf8c8018a506993a,0xa728324a120a4,0x94e506993a3e4aa,0x5ca0cba747c9740,0x4149f1980311001,0xc954014e5064942,0x19c0314a0d32747,0x54e506995f3e4aa,0x5ca0c9284829ca0,0x3e49f1cc6800c41,0x91f25d00449b9a6,0x57cf927c029cdcc,0xd20a728053941a6,0x27c6b00c5283249,0x500539419250905,0xc52834c9d1f25,0x941925090527c6c,0x834c9d1f2550053,0x65d3a3e4ba02a72,0x293e3900620ae50,0x2a8029ca0c92848,0x98062941a64e8f9,0x24dcd31f2551123,0x54e636494241402,0x1cd0c92745d1140,0x698f927c8b00a63,0x73247c97401126e,0x18e686493a026b3,0x73247c974468053,0x649424148f00a73,0x32747c920014e50,0x6493a4140224a0d,0x928482922014e50,0x4e8f924c029ca0c,0x120a4d8053941a6,0x3e49c00a728324a,0xc93a014e506993a,0x4140224a0d32747,0x13e014e506493a,0x2a80224dcd31f25,0x734c009a6e668f9,0xd00359b9c5004d3,0x9a1a6006b343349,0x734c7c99001126e,0x9a1974e8f400893,0x24a0c92847b8044,0xae5066d3a3e412,0x78572b33808988f,0x9a506693c006a4,0x5e51002f2834c0,0x400269bc00bcdc0,0xd6507140134a0d,0x50001aca0d327a0,0x834ca08035941a6,0x9a5062d42006b2,0x9a6e002f2b3340,0x959a6004d2834a0,0x9b9c5004d370017,0xa8472834ca38135,0x600359b9a652801,0x6997b006b3734cb,0xacdccbaf800d66e,0xf00359b9a65f401,0x69994006b3732eb,0x6b37350009a6e,0x734c009a6e66997,0x180269b9c5004d3,0x9b99c66801acdcf,0x69801acdd088026,0x34dcf100269b9bf,0x26e7fc01])
def t49 : BT := .nd (blockTree b52) [6,31744,262144,1082431,4329604,8659208,8659944,32573506] (blockTree b53)
def b54 : List Row := readPages 116 [] (limbs [0xc93e39868030080,0x8440134dd0834c7,0x4d3742a009a6e,0x34dd1580269ba1e,0x7494009a6e8dc01,0xd66e715bf006b3,0x3f00224dd08b8a0,0x928400d6506493c,0x4001795800bca0c,0x700170ae69022f3,0x832e009a92002f3,0x300269419a004d2,0xd6506f00134a0d,0x5b001aca0cbad60,0x92847e804494192,0x649423fc0224a0c,0x8324a1200011250,0x941925090200892,0x24a0c9284818044,0x112506494241002,0x4d412f4a120a0,0x34a0c5002694185,0x6b24009a5064001,0xbc7a005e08002ee,0x2f28801794000,0x95c00bca6005e52,0x5e5b002f2d0017,0x4001799800bcc00,0xbcf6005e7a002f3,0x2f490017a4400,0x4d28326009a93,0x34a0ca802694194,0x832e009a5065801,0x8336009a68002f2,0x58026941aa004d2,0x9a506b40134a0d,0x941bc004d2836c0,0x6fc013047340117,0x6b283ae009a50,0x928e00d65064945,0x9419252001aca0c,0x6b37324a50035,0x92a000d6506494c,0x9419256001aca0c,0x6b28324b50035,0x8452009a507ed92,0x9b9a665d2300892,0xdcdd3434ccb8144,0x648f92e8a000a62,0x24d0c927400d66e,0x766e648f92ec0a,0x203b343249d0135,0x9a506693a3e402,0x5e51002f2834c0,0x9a506a00134dc0,0x6993c006b2838a0,0xaca0d32be00d650,0x300359b9a664801,0x9ba50004d3741ed,0x4e8fc0089370016,0x927482804494192,0xa00269a000bca2c,0xd65065c0134a0c,0x50801aca0c92780,0x32e69d004494192,0x9a1a664801aca0d,0x69801acd1098026,0x120a5080539a250,0x3e4a200a728324a,0x2946014e506993a,0x290029ca0c92848,0x28053941a64e8f9,0xa72834c9d1f25,0x14e5064942414a6,0x9ca0d32747c94e0,0x941a64e8f92a002,0x834c9d1f2548053,0x648f92e8aa00a72,0x24d3734c009a6e,0x189b9bc])
def b55 : List Row := readPages 115 [] (limbs [0x395439868030080,0x3240224dcd31f26,0x927404d66e648f9,0x3e4e50088294d0c,0x92747a00449b9a6,0x6993a3d40224d0c,0x834c9d1f0011250,0x9b9a64c0f900892,0x6b2834c9c0035,0x5a7400d65069939,0x9a506300134a0c,0x5e56002f283340,0x9a506740134d00,0x9419f004d2833c0,0x6880134a0d08026,0x4d28346009a50,0x34a0d28026941a4,0xbc10005dcd69801,0x2f2200178f400,0x95800bca2005e50,0x5e5b002f2d0017,0x3001798000bcba0,0xbcf6005e6c002f3,0x34a0d38026a4400,0x8352009a506a001,0x78026941ac004d2,0x9a506c80134a0d,0x941b7004d283680,0x7140134a0e00026,0x6b283b2009a50,0x327800d6506993b,0x941a64fc01aca0d,0x6b2834ca20035,0x329600d65069946,0x941a653401aca0d,0x6b2834ca70035,0xd2be00d65069957,0x9a506980134a0c,0x69969006b2838a0,0xaca0cd2d600d650,0x98035941a65c801,0x78d92006b28334b,0xacdd2833400d66e,0x180269b9e169801,0x9a507e80134dcf,0x94228004d3743a0,0x9400134dd208026,0x964013544005e6e,0x4d374c2009a6e,0x34dd3400269ba63,0xbd06005e829b801,0x2f4f0017a4800,0x24dd2838a00d6a8,0x5e506493a3f002,0x480179a000bcac0,0xd002694197004d3,0x9a506980134a0c,0x64942006b283780,0xaca0c92d600d650,0xf0044941925b001,0x3fc0224a0d32747,0xd2020112506493a,0x4e90200892834c9,0x927482004494192,0x6493a4140224a0c,0x6500134d0005e51,0x2f2832e009a50,0x4d34378009a68,0x83249e0035941bf,0x5e5064942006b2,0x9a5065c0134d00,0x941bc004d2834c0,0x4a0d3274838044])
def t50 : BT := .nd (blockTree b54) [6,31744,1015808,1082431,1083361,8659208,32573506,32641156] (blockTree b55)
def t51 : BT := .nd t49 [6,31744,1015808,1082401,2164802,8659944,16777247,32641156] t50
def t52 : BT := .nd t48 [6,31744,31775,1015808,1082529,4329604,8659208,32573506] t51
def b56 : List Row := readPages 116 [] (limbs [0x515439868030080,0x4340a24a0c92748,0x8804414a686493a,0x4480224a0d32748,0xd2360112506993a,0x4e92d00892834c9,0x9274990044941a6,0x699714e80224d0c,0x34d0d32f404d650,0xd6686497e006a2,0x6980134d0cd3240,0x30df3438a049a68,0x43e6009a6878c01,0x900269a20d004d3,0x49a6884c0134d10,0x87c0130df3442e0,0x4d34448009a68,0xacd12180269a238,0x980269a1a665c01,0x9a20f66801acd10,0x9a000b4d1280026,0x4d34378d30035,0x34d0f080269a1ca,0x83d4009a6878801,0x80269a1fe004d2,0x9a688d80134a11,0x9a250004d344920,0x9840134d12a0026,0x4d344c6009a68,0xbcdd3400269a264,0x2f490017a0800,0x6f009ad4e005e9e,0x442600986f9a1c5,0x11268941c5006b3,0x6b3434cc92be0,0x3324011268941a6,0x83da60089374d0d,0x74d12800359ba68,0x681539ba68004b3,0x211f283249d1f25,0x14e506494241402,0x34acc92747c95c0,0x834c009a5066801,0x941924e8fc00892,0x834c9d1f2588053,0x6993a3e4b500a72,0x92848297c014e50,0x509052fc029ca0c,0xd1f260005394192,0x3e4c100a72834c9,0xc984014e506993a,0x328029ca0cba747,0x580539419250905,0xa72832e9d1f26,0x14e5064942414ce,0x9ca0d32747c99e0,0x941925090536002,0x834c9d1f26c8053,0x6993c3e4e500a72,0x8324a11f8011250,0x941925090500892,0x6f00134a0cb8026,0xba74829d2014e50,0x9419250801aca0c,0x83a4cba747c8153,0x6494241402983b2,0x293e3a0062941cf,0x2a8029ca0c92848,0xa8062941a64e8f9,0x34a2d32747c93e3,0x327800d6506a001,0x6493a4140224a0d,0x4d28328009a51,0x83249e003594197,0x14e5064942006b2,0x24a0d32747c9400,0x14e506493a41402,0x24a0d32747c9540,0x14e506493a41402,0x34a2c92747c9740,0xb81260ae5065009,0x6493c006a15ca0c,0x92747c976014e50,0x4149f1d80314a0c,0xc954014e5064942,0x1dc0314a0d32747,0x14e50649424149f,0x14a0d32747c9540,0x6995f3e4aa1e003,0xba7491974014e50,0x50905394029ca0c,0x293e3e006294192,0x1fc0314a0c92848,0x14e50649424149f,0x14a0d32747c9540,0x649424149f20003,0x32747c954014e50,0x4e8f92e80a9ca0d,0x2b94197])
def b57 : List Row := readPages 116 [] (limbs [0xc95443068030080,0x21c0314a0d32747,0x14e506995f3e4aa,0x94a0c9284829ca0,0x6995f3e4aa22002,0x394021885280117,0x14a0045d9250905,0x5090527c8902c42,0xc954014c2ba7992,0x57c01ad3cd32747,0x120a728153941a6,0x22c03105728324a,0xd69e6993a3e49f,0x4140224a0d32be0,0xc974054e9e6493a,0x2882dd3cc92747,0x14c5b941924e923,0x14a0c9274829ca0,0x809925090523c12,0x9284829220908f1,0x2809f00c480408c,0x50053941a657cf9,0x6b3db4c9d1f25,0xd2be00d6506994e,0x5e506980134a0c,0xd6507140134dc0,0x9b80135452834c0,0x4e8022544005e9e,0x92be05129e9a1a6,0x69801a88d3434cc,0xf9f26400539a250,0x414ce00a72834ca,0x29c0014e5064942,0x394029ca0c92848,0xe00449b9a665cf9,0x4140224a0c92847,0xbcd0005e5064942,0x9ca0de0026a4800,0x941974e9233d002,0xdb2e9d20a7c8153,0x9418550801a9113,0x48c0224f6c90026,0x327409126e69997,0x26a440c728316c,0x981262227b69997,0x57d3c0088444f70,0x834cb08035941a6,0x1129e941a6006b2,0x6b2834ca72840,0x834c009a506695f,0x838a009a6e002f2,0x18e5062d85026b2,0x6b4f4a0c58035,0xf4b2009aa2941a6,0x10017a7a6e004d4,0x941a657d4a00895,0xaca0d32a0a70044,0xd488941a665c09,0x57c0224a108b4c0,0x32f604d6506996c,0x69994026a444a0d,0x44a0d4012622250,0x2225066997026a4,0x22e444a0d30126,0x2f37001722268,0x40df2838a089a92,0x222506719a026a4,0x69809aca1088026,0x83c4049888941bf,0x9a507fc0131112,0x94210004d284180,0x9b800bca1088026,0x8780134a10a8026,0x4d28456009a50,0xaca125002694237,0x2206f941c56fc11,0x8928422e28035,0x800269ba1a69997,0x2229e9b80935452,0x845a60089510017,0xbd3d370026a8a50,0x12467e0053a8800,0x50926028928324a,0xfa8401108894192,0x86992006b28324a,0xa74f4a0009a50,0x112506494244905,0x8928324a12420,0x400179419250923,0x3524005e6e002f3,0x8378049a5065c01,0x649424d40220312,0x8324bca84011250,0x25064985006b2])
def t53 : BT := .nd (blockTree b56) [6,31744,1032192,1082401,2165730,4329631,8659208,32505856] (blockTree b57)
def b58 : List Row := readPages 116 [] (limbs [0x120a4f868030170,0xa7800b88f2830aa,0x4d2838ec90035,0x34a10c00269ee0f,0x8434009a5086401,0x3524005e68002f2,0x844c009a5088001,0x8002694235004d2,0x17a7800bcf72,0x354a005ea1002f5,0xf4c2009a9e95001,0x40026a7a62004d4,0x50026a8400bd3d3,0x100269ec00b53d3,0x5e9ea4801353d4,0xa7a5065c01ad4a0,0x42b4f4a0de0035,0xfa94011100811d7,0x6494c044928324a,0x92a0a7004440204,0x65d5f48c029ca0c,0x332ec90044941a6,0x83da665c0224dcd,0xb0c7374a0049a6e,0xc9400189509b808,0x6b2834cafa747,0x92be01129e941a6,0x83da6006b2834cc,0x414029ca0005a50,0x50062941924e923,0x9ca0d32be7c9545,0x9b9923e4e52e802,0xacdcc92467c8044,0x8988f941854e809,0x26a478b73db240,0xf803523e506494e,0x941a6004d37324a,0x4d37434c90035,0x98cf510117a7a6e,0x941a657cf92f802,0x834caf9f2638053,0x6995f3e4c800a72,0x32747c9c0014e50,0x4e8f9394029ca0d,0x834caf80359419a,0x1126e69992006b2,0x89283249d1f80,0x100359a1924e905,0x6493a008928324a,0x9cd10980269a1a6,0x941a657cf93a402,0x834caf9f2798053,0x6495f3e4f400a72,0x32be7c9f2014e50,0x6995f3e80224a0d,0x830a9d20a011250,0x700359ed92004d2,0x6995f006b28324a,0x834cafa18011250,0x941a64e92100892,0xaca0cd274918044,0x80044941a657c01,0x4c40224a0d32be9,0xfa6e0112506995f,0x5393a00892834ca,0x834cae8035941a6,0x9a506695f006b2,0x941c5004d2834c0,0x4d28316c28035,0xaca1098026941a6,0x90035a7a5062c01,0x9ee13004d3db4cc,0x4d28434cd0035,0x838ed30035a7a50,0xc80269ee0f004d2,0x9a508d00134a10,0x5e9e002f3dca00,0x9a9e9500135440,0xa7a61004d4f4b20,0x9a001353d310026,0x2d4f4dc009a9e,0x4d4f504009a7b,0xad3d490026a7a83,0x10044a7a5071401,0x50c0224a0d32bea,0x2506995f])
def b59 : List Row := readPages 115 [] (limbs [0x71f255068030080,0x84c0134a0d3324a,0xb4a107b4c00d650,0x32beaf804494000,0x941a658c01aca0d,0x6b2834cb20035,0x32d600d65069968,0x941a65b001aca0d,0x6b2834cb78035,0x32e600d65069970,0x941a65e401aca0d,0x6b2834cbd0035,0xd32400d6506497e,0x5e506980134a0c,0x1be507140934d00,0x8fc0134a1068026,0xaca0d332e00d650,0x800169420f66801,0x9a50699a6006b2,0x941bc004d283540,0x4c37ca0e28126,0x34a0e58026941ca,0x83c4009a5078401,0x20026941e3004d2,0x9a507c80134a0f,0x941fe004d283e60,0x8100134a1000026,0x4d2840a009a50,0x34a10580269420a,0x8422009a5083c01,0xa002694213004d2,0x9a508680134a10,0x9421e004d2843a0,0x8a80134a1118026,0x4d2845c009a50,0x34a118802694230,0x8470009a508d801,0x80269423e004d2,0x9a509240134a12,0x9424e004d2849a0,0x5e50002f280016,0x801796400bca80,0xbcc6005e62002f3,0x2f34001799000,0xa0c00bd04005e6e,0x5e9e002f490017,0x38017a8800bd3e0,0xecd0045aa8002f5,0xe01353d2a2022c7,0x71401a8df2838ad,0x28a72801169420f,0x33240112508c001,0xa7a6e004d514a0d,0x35452841ed30044,0x847c00969e9b801,0x5e9e9ba50006b2,0x5aa2a780135440,0x14e9e9b8012d440,0x24a0c9274919f80,0x112506493a49802,0x6b28324afa740,0xf4a0009a5086992,0x6493a4490500a74,0x83249d246011250,0x832e009a68002f2,0x10035941bc004d2,0x57d3a028928324a,0x92f200d4359a192,0x9a21a64801aca0c,0x9400134a1130026,0x4d4f4a8009aa1,0x1508017a7a68])
def t54 : BT := .nd (blockTree b58) [6,31744,1082431,2164802,4357252,5214340,8659944,32505856] (blockTree b59)
def t55 : BT := .nd t53 [6,31744,1082401,2165730,4329631,8650752,17318416,32505856] t54
def b60 : List Row := readPages 116 [] (limbs [0x120a55068030080,0x64801aca0c92bea,0x9d3d2800269421a,0x941924e92343402,0x83249d228890053,0x941a66493a00892,0x48c029ca1098026,0x980269a1a66493a,0x9a6884c0134a0f,0x69997006b284480,0x4a728426009a50,0x19e686999257d3a,0xa8cf3442604986f,0x900449a25069801,0x9a00134d10d34cc,0x84c01ad42005e9e,0xbd3d3400269a21a,0x441ed30044a8400,0xa7a6894001ad3d3,0x57c029d3d340025,0x800269a20f69992,0x6dc4c9a018b4d12,0xa81953cd00495b9,0x300444d8eaa8410,0x924012cd12841ed,0xc5344a0009650,0x941924e8f93acae,0x9284829ca638062,0x414f93380314a0c,0xba7405125064942,0x4140299112834cc,0x800169420f64942,0x4e8f9348cf02c52,0x29ca01888f94192,0xa728324a120a7,0x14e5064942414e9,0x9ca0c9284829e40,0x94192509053cc02,0x8324a11f27a0053,0x649423f0f900a72,0x83289d20a011250,0xce506493c026b2,0x4d28324a10035,0x9284868144941bc,0x6513a0288294a0c,0x8350049838941a6,0xd65084c0130712,0x7140134a0d332e0,0x4d283e6009a50,0x838adf803594238,0x941a66493c00892,0x5080224a1098026,0x92fc04d6506995f,0x83592026a234a0c,0x24a121002618e50,0xd6506999757c02,0x65c0224a108b4c0,0x29f4014e6e941a6,0x3f0029ca0c92848,0x800169420f64942,0x649424150500a72,0x8324a120c011250,0x941925090c00892,0x94a0c9284868144,0x941925092300882,0x24a0c9284940044,0x11250649424c002,0x8928324a12640,0xb00449419250935,0x5080a24a0c92849,0xa003514a5064973,0x64976006b28324b,0x34a0c92f404d650,0x9a5064992006a2,0x941bc004d2832e0,0x7840134a0e50026,0x4d283d0009a50,0x34a0f98026941f2,0x581261be5082809,0x9420f004c31ca10,0x8500134a1088026,0x4d28434009a50,0x34a11000269421d,0x8448009a5088c01,0x986f94231024d2,0x94240024d2846c0,0x24d28482009877,0x849c04986f9424b,0x8001794000b0df2,0xbcc2005e54002f2,0xbcc6005c9398808,0x9a000])
def b61 : List Row := readPages 115 [] (limbs [0x120a72868030080,0xa4800bd0528324a,0x5e9f002f4f0017,0xe0035a9c00bd400,0x9650002d2841ed,0x649630449284620,0x8480c900344093e,0x9a19257ce904852,0x32be7c80524d8ee,0x5090504852849ad,0x580254cd2589d92,0x4e90093c10aca12,0x8a654141ea50233,0x5122b6496304667,0xf8e62106a05c4f5,0x46a2b4dcc91f24,0x54c5610a686493a,0xb4a0c92be7c93e0,0x941924e92304882,0xd1f272825315842,0x2c42b085283249,0x9b9923e49f1cc43,0x14d0c927408d456,0x57cf927c0a98ac2,0xd24609105694192,0x4a62b085283249,0x10a506493a3e4e5,0xd1f24f8a0018856,0x4e90500892834c9,0xd1f25d005394192,0x27c7302c5283249,0x4d4569b9923e4ba,0x882b4d0c92740,0x300269419a4e8f9,0x7001794400bca0d,0x28026941a8004d3,0xd6507180134a0e,0x57c01aca0d32780,0x734cc90035941a6,0x9a6e83da6006b3,0x1126e002d374a00,0x2892834c9d1f40,0x11056941924e8fc,0x2f283249d20a0,0x2e2b4d0045e51,0x650013524005e6e,0x4d2832e009a50,0x34a0de0026941a6,0x927800d6506f401,0x9419250801aca0c,0x24a0d3274918044,0x112506993a4c002,0x89283249d2640,0x90135941a65cd3a,0x84c0930713434cc,0x44a0d300350e268,0x6993a3e4a000a73,0x83249d20a011250,0x6993a3e4aa00a72,0x83249d20a011250,0x6493a3e4ac02a72,0xd1f25d005315a50,0x5e51002f283249,0x9a506500134dc0,0x941a6004d2832e0,0x6f40134a0de0026,0xaca0c927800d650,0x800269ba0f64801,0xd00449b800b4dd2,0x4140224a0c92747,0xd2460112506493a,0x4e9300289283249,0xd26401105694192,0x5cd3a0089283249,0x44a0c9003594192,0x6493a3e4bb00a73,0x32747c9ca014e50,0x6493a4140224a0d,0xd1f24f8ea018a50,0x4e90500892834c9,0xd1f25d005394192,0x2e89f02c5283249,0x14c56941924e923,0x9ca0c9274829ca0,0x941a657d3a3e402,0x894f4a0d30035,0x30035941a66495f,0x54e50002d2841ed,0xb4a0c927491a0a0,0x9419257d3a00882,0x4d28434c90035,0x9274918153a7a50,0x84c0930712834cc,0xc9ca5d01620e250,0xa62b4a0c92747,0x112506493a48cf9,0x6b28324afa740,0xf4a0009a5086992,0x14])
def t56 : BT := .nd (blockTree b60) [6,31744,2065441,2165730,4329631,8659208,32505856,32574434] (blockTree b61)
def b62 : List Row := readPages 116 [] (limbs [0xd2465d06a030070,0x3e4e500c5283249,0xd0144941924e905,0x4c1c4a0d33249,0x927482805394213,0x1c650002d2841ec,0xba747c9743986c0,0x27c730dc038ca0c,0x28044941a64e8f9,0x2e8029ca0c92748,0xc0071941924e8f9,0x832e9d1f25d0e61,0x3e49f1cc3900e32,0xd20a0112506993a,0x3e4ba00a7283249,0x107401c6506493a,0x9cdcc91f24f8a02,0x979923e49f1cc0a,0x6980134dc005c56,0x4d37378009a6e,0x73248280359b9c5,0x8d66e64923006b3,0x20c61c4dd343240,0x15a686493a2a80a,0x83249d13e408153,0x3e4e527c0298ad2,0x92467c80449b992,0x941854e809acdcc,0x78ad3db2408988f,0x23e506494e026a4,0xb91f28324af8135,0xbcdc005c8f9a008,0x34a0d30026a4800,0x2802623e506f009,0x9ba1a64801aca0e,0x9b8113545280026,0x2544005c8f0e29e,0x512506495f41402,0xa8ad28324afa460,0x802269ba0f64801,0x9b808b0d61c4dd2,0x92be7c954014c39,0x6493a48c0a24a0c,0xd1f267015315a50,0x39402991f283249,0xe0126941924e8f9,0x64942006a214a0d,0xb4a0c92be04d650,0x18a6e94192006a2,0x838a9d1f24f8a00,0x941bc4e90500892,0x83789d1f25d0053,0x3e49f21c7300c52,0x91f25d00449b9a6,0x3e4ba27c0a9cdcc,0xe27404d4189b9bc,0x430f900880c4d0d,0x83809d00359b9a6,0x70017941c5004d2,0xd6507155f006b3,0x69801acdce2b240,0x34dce280269b9bc,0x74c2009a6e85001,0xe0035aa26e004d3,0x83dc5006b3738ad,0x2d374a0009a6e,0x83789d1f801126e,0x941bc4e90500892,0x9a6e002f340017,0x4e90d02892838a0,0xd2460110569a192,0x6493a02892838a9,0x442e0498389a1c5,0x9a1bc69801a8713,0x6f011acd1308026,0x980261bc389a1c5,0x9a25071401acd10,0x83789d1f2560053,0x6490c3e4ba00a72,0xbca0de27400d66e,0x838a0098389b808,0x9a6e6f192006b2,0x9ba61024d374280,0x26b544dc009838,0x8002615a6e83dbc,0x280449b800b4dd2,0x48c0224a0de2748,0x92740512506f13a,0x6f001a871344c2c,0xd1f27280539a250,0x4e90500892838a9,0xc93e438062941bc,0x48c0224a0d32be7,0x1974054e506993a,0xa62b4a0c92749,0x112506993a3e4e5,0xc5283249d20a0,0x941bc4e9232e89f,0x83789d20a728053,0x6995f430f900a72,0x250])
def b63 : List Row := readPages 115 [] (limbs [0xd1f24f874030080,0x71401ad3d30b4c9,0x2b24af8044a7a50,0x941bc69801aca0e,0x8500134a0e28026,0x2f30ca0009a50,0xaca0e2b7800d6a8,0x800169420f71401,0x6f13a48d0500a72,0x8378afa74011250,0xd69e98592006b2,0x4340a9d3d283780,0x54c56941924e923,0xc4a0e2b249d2460,0xd43894217024c1,0x6f011aca0de34c0,0x980261bc38941c5,0x3e4e52e80314a10,0x19f2014e506f13a,0x4e80a24a0de2749,0x9013508e506f15f,0x6f001a8714f4c2c,0xd246860153a7a50,0x48c0a98ad283249,0x11056941924e92c,0x24d28378c92740,0xca004983894214,0xe0035aa000b8713,0x18a50002d2841ed,0x83789d20a7c9ca0,0x941924e90d00892,0x34a0e2b249d0044,0xe34c00d65085c01,0x941c56f009aca0d,0xa72842600986f,0x112506493a43105,0x89283249d21a0,0xa0026941bc6493a,0x5e619400134a10,0x9420f6f001ad500,0x430121049280116,0x908f399a8284d3a,0x91e34141e9d21a0,0x3e49f1cc3c04e29,0x8d48f0ae506493a,0x211e15ca0c92840,0x1c6506494241402,0x2747c93e3987a0,0x27c601400b8ca0e,0x14c239419250905,0x14a0d32747c9540,0x715bf4e8f927c13,0xd15409888806250,0x7847283789d1f25,0x3e49f1545202e24,0x6223e506f13a,0x24a0d32747c93e3,0x14e506493a41402,0x8ca0c92747c9740,0x5090527c7318003,0xd1f255005394192,0x1cc6a00e32834c9,0x14e50649424149f,0x8ca0d32747c9540,0x5090527c871cc03,0xd1f2550053941bc,0x27c9800c52838a9,0x500539419250905,0xc52834c9d1f25,0x9b9bc3e4ba2a89f,0xaca0e02747c8044,0xe00359b9bc69801,0x4e8fc00893738ad,0xe274828044941bc,0x6f1a64e80224d0d,0x7cd0e2b7804d668,0x380539a213004c3,0x4a728378a120a6,0x62506f53a414f9,0xc4a0de27808d488,0x9b9bc50801a9100,0xc4a0dfa74868244,0x941bc50819a9100,0xba7409108814818,0x4c4403128380c,0x8380ce023594216,0x715bd066a440312,0x303262206f06250,0x44c440de0c4a0e,0xf82352201894213,0x62e440312838ad,0xa82262206306268,0x85c1131100c4a0f,0x847808988806250,0x6993c0088440312,0xaca10a0026941bc,0x98026941c56f001,0x715495080224a10,0x34dcde34c00d650,0x2b7800d66e85001,0x5126e84c0134dce,0x21112838adfabe0,0x1126e715bf64802,0x6b37378d332e0,0xe34c01126e715bc,0x9ba11004d3737ed,0xacdce2b7ede0044,0xf80449ba1171401,0x4dd07b8ad])
def t57 : BT := .nd (blockTree b62) [6,31775,1082401,2164802,4329604,5214340,8683496,32505856] (blockTree b63)
def t58 : BT := .nd t56 [6,31746,1083361,3115074,4329604,8659208,17318416,32505856] t57
def t59 : BT := .nd t55 [6,31744,1082431,2165730,4329604,8659231,32505856,33521664] t58
def t60 : BT := .nd t52 [6,31744,1015808,1082431,2168898,4329604,8659944,32505856] t59
def t61 : BT := .nd t45 [6,31,1082401,2164802,4591748,8682760,8683496,32505856] t60
def t62 : BT := .nd t30 [6,31,31744,32736,1082401,3115074,8682760,32641156] t61
def b64 : List Row := readPages 116 [] (limbs [0xf9f24f8e6030070,0x4310500a73738ad,0x9a840112506f142,0x64983006b28378b,0xaca10732400d650,0x88026942146f001,0x18a619400134a11,0x83789d1f25d1400,0x6f13a3e4bb02a72,0xd20a7c805304e50,0x6993a0089283789,0xaca10a0026941bc,0x986f941c56f009,0x2e8aa02c5284260,0x85c8f941bc4e8f9,0x64801a91e11cd00,0x741ede01359b9bc,0x45a6e9400130b73,0x3e4c900a6e54dc0,0x69f2014e506f13a,0x4c80224a0de2748,0x4a740112506f13a,0x69983006b2838aa,0xaca10734c00d650,0xf8026942176f001,0x9421471401aca10,0x9400134a1180026,0xe2748620a014e61,0x6f1a64e80a1ca0d,0xd1f27281626de68,0x4a20c4a0e2b7e9,0x46e686f15f27c78,0x120a4f930094536,0x27c038a0102324a,0x941bc6995f3e4aa,0x98df2838ade0135,0x941bc4e92341402,0x2b7e9d1f2728162,0x414f902c4444a0e,0xd4c80941bc57d42,0xeca0e2b7e9d2460,0x6fd3a04a6400b60,0x14c8016e9e941c5,0x34a0de34cafa840,0x2b7804d65085001,0x94213004c37ca0e,0x838adfb24af8153,0x6f1a665c0a21012,0x838ade023520250,0x6f1a60288400cf2,0x8422009880941bf,0x941c56fdbc04892,0x8422e2813520067,0x83dc56fc0a20952,0xd89728031620250,0x951bc48c1210b82,0xd15405c5194da6e,0x7ca0de2747c9ca5,0x6f13a48cf902a64,0x83789d014422250,0x3e4e500c431d3d2,0xd0044941bc4e905,0x6f009aca0de34c9,0x842600986f941c5,0x4da686f13a04672,0x2b4caf9f201491b,0x1c69f940012ca0e,0xe2849d20a7c9ca0,0x941bc65c01aca0d,0x4d2837ede0035,0xfb249d005394211,0x6999700892838ad,0x838ade0135941bc,0x5125084c0130cf2,0x30cf2838adfb780,0x9c2200d65084c01,0x83dc56fc0a24a10,0x58692803161ae50,0x649424140290b82,0x8d3f280025941bc,0xa7a1c65d3a3e412,0x1422a482423ea38,0x57c1211e726d3d4,0x890faa8a9e845a6,0x4a2bf9f5284360,0xa9a638699250cfa,0x7b24a521a094657,0x1c04826478ca10,0x48c9f0d01904400,0xc93e3980549b992,0x3e49f02a9373787,0x280542f2506f15f,0xc7283789d1f27,0x9b9a63e49f1cc34,0xa4dcc91f25d0045,0x941a657cf927c02,0x83249d2465d0154,0x4e90539402a1012,0xf8e61a007294192,0xa928324a120a4,0x206506993a3e4aa,0x193e1a032088020,0x6495f086d373249,0x1507b1583804e68,0xb4dcde1f24f8e60,0xe0139a1bc4e819,0xe2be7c93e015056,0x6f13a48c1a2ca0d,0x280541582304e50,0xc7283789d1f27,0x9b9a63e49f1cc34,0xa4dcc91f25d0045,0x941a657cf927c02,0x83249d2465d0054,0x6493a414e500a92,0xf8e61a03211ca50,0xb07009cd0cba744,0x6493a2a82a28f62,0x1ec560e02304e68,0x832e9d2464f8454,0x8a83d8ac118272,0x4e506495f3e4aa,0x7b15823])
def b65 : List Row := readPages 116 [] (limbs [0xf8e61a002038090,0xa928324a120a4,0x952506993a3e4aa,0x1ca0cba747c9740,0x64110080408f61,0xda6e6492327c34,0xd8ac09cd0c92be1,0x3e49f1cc02a14e3,0x43789d04369b9bc,0xa8538f62b0273,0x516506f15f3e49f,0xc027283789d2461,0x39402a14e3d8ac1,0xa0063941bc4e8f9,0x2cdcd31f24f8e61,0x1526e648f92e802,0xa4a0d32be7c93e0,0x941924e9232e802,0x83249d20a728054,0x27c730d01406e52,0x1ec380626e648f9,0xc03128324b98336,0x57cf927c22a0f61,0x2f07b08c1894192,0x83249d1f2728354,0x1cc2b18f62b0312,0x8e506f13a3e49f,0xc81722f07b15846,0x73244f8e61a0440,0x6495f27c0a28313,0x927472814506250,0x27c7302a80c4a0c,0xa0463062506f13a,0xc4dcc91f24f8a01,0x4e821b0f61c0460,0x1ec3808c189a192,0x73247c93e398354,0x9bc28c0f61c0313,0xc9c7b0e02306013,0xc0460c027373281,0x69811394e3d8ac1,0x73780c9c380626e,0x3e809b0f61c0313,0x920a04d8189b992,0x64923046c0c4dcc,0x926008d87b0626e,0x4e801b0f60c4dcc,0xc03134031896d92,0xe0189e818c0f61,0xc027343281c9c7b,0x394e3d8ac1c0460,0x8c1804e6865c39,0xe032729c7b15838,0xa6c3d8700c4d0d,0x8c1804e686493c,0x4324a105361ec38,0xb0f61c0460c0273,0xf83369419251801,0xb0f61c03134324a,0xe0189b9925cc19,0xc4dd343240cd87b,0x9ea6e064e2b0700,0xc9401d14560e018,0xc0460c027373247,0x4e839b14e3d8ac1,0xe023060139a192,0xd1541d14a71ec56,0xc0460c027343249,0x2e812294e3d8ac1,0x1147b0626e648f9,0xaa9283249d17e0,0x4e6e648f927c75,0xd053629c7b0e018,0xb0700c027343249,0x4e89f20002a0f62,0xc9ca4f835494192,0xb0f611831373247,0x8c189a1924e819,0x7324919f20d147b,0x4e821b0f6118313,0x1ec5608c1894185,0xb0460c4f6c90427,0x9419253821b0f62,0xf83361ec5608c18,0xc0f61183128324a,0x158230601394428,0xd8460c4d00c607b,0x1ec230626e06303,0x38f611831490318,0x8c1804e5065039,0x3022729c7b15838,0x6f01938460c4a0d,0x85361ec2306250,0xd8460c02728324b,0x9ba1a64819b14e3,0x14a00c9c5608c18,0x9b81938ac118315,0x10318158230629e,0x3e80a28ac118315,0x28145062506495f,0x88a0c4a0c92be8,0x8c18941924e912,0x92749182451ec56,0x94428c0f60c4a0c,0x607b1582306013,0xc0f62b0460c4d01,0x902181ec189b810,0x941940e4e3d8314,0x1ec560e02306013,0xc0272832e1c9ca7,0x394e3d8ac1c0460,0x4d87b062506f011,0x183009ca0c92781,0x649420a6c538f61,0x29c7b08c1804e50,0xd83128324af8236,0x626e83d92046c3,0xb031374a0089c56,0x158190626e082e2,0x8324afa60091457,0x4e935048a3d8312,0xd04451ec1894192,0x10460c4d0c92be9,0x941925e411b0f62,0x4434c903361ec18,0x9401138ac118313,0xf4d00c9c56062a1,0xa8418c0ac118314,0x9abe0d145608c18,0xb0f61183128324b,0x1ec18941925e411,0x18313441ec90336,0x62689401938ac1,0xc83134071715823,0xa0ae2b086120460,0x9419257cf92803a,0x1ec560e02306013,0x83249d2461514a7,0xa14e3d8ac0c0272,0x9419257cf92a83a,0x1ec560e02306013,0x83249d2461514a7,0xa14e3d8ac0c0272,0x9419257cf92e812,0x92749182451ec18,0x33822a0f60c4a0c,0x8c18941924e8f9,0xd1f27283541ec56,0xc0f62b031283249,0x158230601394428,0xc027283281c9c7b,0x394e3d8ac1c0460,0x1ec56062506f019])
def t63 : BT := .nd (blockTree b64) [7,1,992,31744,2065441,2164802,4329631,8659208,32505856] (blockTree b65)
def b66 : List Row := readPages 116 [] (limbs [0x28680c804038790,0xc02728324a11f27,0xb14e3d8ac1c0460,0x1ec189419257c11,0xb031374a0c90236,0x941924e8fa028a2,0x83249d20a091418,0x4e923048a2b0312,0x803451ec1894192,0xd8ac0c4a0c92749,0x941924e935048a3,0x92e69d02451ec18,0x64811b0f60c4a0c,0x30554158189a250,0xc027283249d1f27,0xd43b194e3d8ac0,0x4e6e648f927c73,0x29c7b1583808c18,0xc027343249d0736,0xa14e3d8ac1c0460,0x9419257cf927c3a,0x1ec560e02306013,0x83249d2461d14a7,0xd8ac1c0460c0272,0x4e8f93943aa14e3,0xe0230601394192,0xf8a0118ca71ec56,0x1831283789d1f24,0x27c7306c63d8ac1,0x15823941bc4e8f9,0x183009ca214607b,0x8e6806303d8ac1,0xb0473703181ec56,0x4e506f43938f62,0x29c7b1583808c18,0xc027283789e0736,0xb14e3d8ac1c0460,0x1ec23941bc57c11,0xb04737378c90336,0x9ba0f6f019b0f62,0x74a0089c7b15823,0x8e6e0a2e2b0473,0x181455bc5715824,0x48a3dca0de2749,0x1ec56941bc4e930,0x1ca0de2e69d0245,0x9a1bc64819b0f61,0x7b7808d87b15823,0x9401138ac11cd10,0x1cd0145c5608e68,0xea82b8ac218481,0x4e506f13a3e4a0,0x29c7b1583808c18,0x83789d1f2728254,0x27c750ac63d8ad2,0x8c13941bc4e8f9,0x293e0d8ca71ec56,0xb031283789d1f27,0x4e9233e41aa0f62,0xd147b15818941bc,0xc03128378afa740,0xa7a506f019b0f61,0x92be0d14560e018,0xb0f62b03128378c,0x158189420f6f019,0xb0320c4a0145c7b,0x4e92304a8b78ae2,0x4d87b15a506f192,0x62e2b4a107b780,0x2836315c5610e50,0xc4a0de3249d1f27,0x83dbc066c3d8ac1,0x805171ec560e250,0x92de2b8ac1c8712,0x3e49f1cc3406c2b,0x1ec3808c189b992,0xc4d0c927414d8a7,0xaa83d8ac1c0460,0x62506495f3e49f,0x1854529c7b15823,0xb0460c4a0c92749,0x3e4e50aa8538f62,0x15823062506493a,0xc93e39856329c7b,0xb0460c4a0de2747,0xd02200e4538f62,0x116506993a27c73,0xe5283249d1740,0x6493a27c730d026,0xf8e61a05211ca50,0xc03009ca0c91f24,0x1cc420d01390f61,0x1ec389b9923e49f,0xd871343249d0236,0x6495f3e49f04a83,0xd24605147b08e50,0x39412a0f7283249,0x1ec56941924e8f9,0x32747c93e280063,0x6493a4140a2ca0d,0xd1f25d025415a50,0x2c63d8ad283249,0x9b9923e4ba27c73,0xdcd0c927404d87b,0x9419a4e8f9008a3,0x94408c4a0d30027,0x6a0093cdc00607b,0xb4a0e2802729e50,0xf8036941a64f001,0x69992006d2834ca,0x3cdd07b4c00da6e,0x7cdc045e6e94001,0x941a64e8fa008ab,0xdca0c92747e0145,0x941924e905028a3,0xc0f62b4a2086056,0x701181ec569a010,0x89c56a4808c0ad3,0x44e538ad283280,0x3012729c5694197,0x941bc024e2b4a0d,0xc4a0c927810d856,0x50801b14e3d8ac1,0x327491804594192,0x6993a4c00a2ca0d,0x927499014515a50,0x5cd3a008a2b4a0c,0x434cc90136941a6,0x15a6884c0938ad3,0xa9344a0d30036,0x116506993a3e4a0,0xa9283249d20a0,0x116506993a3e4aa,0x4a9283249d20a0,0x15a506493a3e4ac,0x92747c97409507b,0x94418c0f62b4a0c,0xb4dc08607b15823,0x8e506502938f62,0xb852729c7b15838,0x38f62b07011ca0c,0x89c56941a6024e5,0xa6c3d8ad283780,0x1583808e506493c,0x29c7b])
def b67 : List Row := readPages 115 [] (limbs [0xd0e61a004038190,0xb8ad374a0c91f25,0x1156e15c569b818,0x28b283249d1f40,0x51456941924e905,0x28f7283249d2460,0x15a506493a4c012,0x83249d26405147b,0x649734e80a28ad2,0x44a0c901361ee50,0x4e8f92ec1aa0ad3,0x150a71ec5694192,0x2ca0d32747c9ca0,0x15a506493a4140a,0x32747c93e3a8063,0x6493a414022ca0d,0x92747c974015250,0x48cba27c0b1ca0c,0x281541ee506493a,0xa0ad283249d20a7,0x941a657d3a3e402,0x8b4f4a0d30036,0x30036941a66495f,0x5be50022f2841ed,0x83249d246828254,0x57d3a028a3d8ad2,0xd32404d83894192,0xa7a50024e1c4a10,0x33249d246055038,0x94213024e2b4a0d,0xd1f272974098c56,0x4a83d8ad283249,0x15a506493a48cf9,0x8324afa7409147b,0x86992046c3d8712,0xf4a0089c560e250,0x4e92302a82b0714,0x8021715a5083d92,0x3e4e500c62b8ad2,0xd0045941924e905,0x84c013ca0d33249,0x7b249d20a055250,0xe250042e1c4a10,0xc93e3986a01c839,0x414022ca0d32747,0xc9740152506493a,0xec1b94a0c92747,0x941924e8f927c73,0x98840dc87b15823,0x1ca0de2747c93e3,0x27c7304e43d8ac1,0x15a506f13a3e4ba,0xe274829f201507b,0x6f1a64e80a2ca0d,0xdca10a01271ee50,0x9e50715bc006c3,0x64030503284260,0x9b9923e49f1cc34,0x43249d02361ec38,0x3e49f04a83d8713,0x5147b08e506495f,0xa0f7283249d2460,0x941924e8f93940a,0xd1f24f8e6098c56,0xe42b047283789,0x6993a3e49f1cc34,0x83249d20a051650,0x4e8f92e80aa0ad2,0x880802047b94192,0x73249193e1a0320,0x4e686495f046d3,0xe1f24f8e6015056,0x9a1bc4e811b4dcd,0xf9f24f805415813,0x4e923068b28378a,0x150a715813941bc,0x1ca0de2747c9ca0,0x698f927c730d003,0x73247c97401166e,0x6995f3e49f00a93,0x927491974015250,0x4e90539402a4a0c,0x98680c837294192,0xb0713432e9d13e3,0x6493a2a82228f62,0xd507b1583808e68,0x1ca0cba749193e0,0x3e4aa04a83d8ac1,0x1505608e506495f,0x1ca0c92847c9ca1,0xd003914e3d8ac1,0x941925090527c73,0x834c9d1f2550054,0x65d3a3e4ba04a92,0xc80c02047b15a50,0x73247c93e398680,0xe2686493a046d3,0x92be7c93e05507b,0x4e923028a11ca0c,0xc9ca09507b94192,0x18f62b4a0c92747,0x6f13a3e49f1cc13,0x986801c85608e50,0x2ca0d32747c93e3,0x15a506493a4140a,0x83249d1f25d0254,0x440801023d8ad2,0x9b99248c9f0d019,0xd82734324af8236,0x6f0f927c7300a83,0x9cd0de27408da6e,0x57cf927c02a0f60,0xe274918245941bc,0x39402a0f609ca0d,0xa0063941bc4e8f9,0x2cdcd31f24f8e61,0x1526e648f92e802,0xa4a0d32be7c93e0,0x941924e9232e802,0x83249d20a728054,0x27c730d0190ae52,0xe01804e6865d3a,0x92745504451ec56,0xa0f62b07009cd0c,0x941974e92327c2a,0xd507b1582306013,0x9ca0c92be7c9540,0x3e4e504a83d8460,0x1c87b15a5064942,0x92848293e398680,0x4e8f92a802a4a0c,0xd1f25d0354941a6,0x8f62b0472832e9,0x27c730d0190281c,0x1ec380626e648f9,0xc031343249d0336,0x57cf927c1aa0f61,0x9147b08c1894192,0xd831283249d2460,0x6493a3e4e506a83,0x981631ec5606250,0xdca0de2747c93e3,0x3])
def t64 : BT := .nd (blockTree b66) [7,2,31744,1015808,1083361,2164802,8659208,17318416,32641156] (blockTree b67)
def t65 : BT := .nd t63 [7,2,992,31744,2065441,2164802,4329606,8659208,32505856] t64
def b68 : List Row := readPages 116 [] (limbs [0xf8e61a014038190,0xa0ad283249d20a4,0x941924e8f92e812,0xa0320580811ec56,0xb4dcc91f24f8e61,0x1ec389a1924e811,0x8324af9f24f8154,0x6493a48c0a28472,0xd1f27281541ee50,0x1cc0318ad283249,0x1ca506f13a3e49f,0x32747c93e398680,0x6493a4140a2ca0d,0xd1f25d015415a50,0x300408f7283249,0x6492327c3406411,0x9cd0c92be0cda6e,0x27c7300a83d8ac0,0xe2740cda6e6f0f9,0xa83d8ac09cd0d,0x116506f15f3e49f,0xb027283789d2461,0x3e4e500a8538f62,0x9868018e506f13a,0x8b3734c7c93e3,0xf80549b9923e4ba,0xa92834caf9f24,0x152506493a48cba,0x94a0c9274829ca0,0x4e89f1cc340642b,0x15838060139a197,0x43249d15415147b,0xa0f62b070118273,0x941974e92327c2a,0x1507b1582306013,0x9ca0c92be7c9541,0x39422a0f62b0460,0x1582394192508f9,0xf8e61a007229c7b,0xa928324a120a4,0xd52506993a3e4aa,0x1ca0cba747c9740,0x640d07023d8ac1,0x9b9923e49f1cc34,0x92740cd87b0e018,0x6a83d8700c4d0c,0x62506495f3e49f,0x92749182451ec23,0x3941aa0f60c4a0c,0x15818941924e8f9,0xd1f24f8e60d8c7b,0x90f62b047283789,0x4e8f927c730d003,0x9274828145941a6,0x3e4ba04a82b4a0c,0x2047b15a506493a,0xc93e398680c81c0,0x6493a046d373247,0xc93e05507b0e268,0x28a11ca0c92be7,0x5507b941924e923,0xb4a0c92747c9ca0,0x4e8f927c7304c62,0xa007215823941bc,0x834c9d1f24f8e61,0x941924e905028b2,0x92747c974055056,0x640f05023dca0c,0x9b9923e49f1cc34,0x43249d02361ec38,0x3e49f04a83d8713,0x5147b08e506495f,0xa0f7283249d2460,0x941924e8f93940a,0xd1f24f8e6018c56,0x1cc3400e5283789,0x116506993a3e49f,0x2a9283249d20a0,0x1ee506493a3e4ba,0xf8e61a032080081,0x4e811b4dcc91f24,0xf81541ec389a192,0x284728324af9f24,0x1ee506493a48c0a,0x83249d1f2728254,0x27c7300c63d8ad2,0xa0072941bc4e8f9,0x834c9d1f24f8e61,0x941924e905028b2,0x92747c974095056,0x440408f62b4a0c,0x6492327c3406411,0x8cd0c92be08da6e,0x3e49f1cc02a0240,0x43789d02369b9bc,0x3e49f00a8090233,0xd2460916506f15f,0xa809023283789,0x18e506f13a3e4e5,0x734c7c93e398680,0x9b9923e4ba008b3,0x834caf9f24f8054,0x6493a48cba00a92,0x9274829ca015250,0xd01e0640394a0c,0x980549b99248c9f,0x2a9373787c93e3,0x2f2506f15f3e49f,0x83789d1f2728054,0x48c9f0d01f02c72,0xf8e60550189b992,0x8a0c4dcde1f24,0xf83549b9923e4c7,0x183128378af9f24,0x4e8f939412a1781,0x1016311818941bc,0xc4dcc92464f8681,0x62686495f0c6c0,0x550b2220630e033,0xc4dcde1f24f8e60,0x62686f13a086c0,0xc93e0550b222063,0xa8a0c4a0de2be7,0x11818941bc4e923,0xc9ca0550b222063,0xc60c4a0de2747,0x9b99227c730d023,0xc4a0c92be4f8245,0x6493a3941229641,0xf8e60550b215a50,0x2c6594a0de2744,0x9b99248c9f0d02c,0xe1f24f8e6055018,0x3e49f04a80c4dcd,0x550bc062506f15f,0xc4a0de2747c9ca0,0x3e49f1cc2f00c60,0xf9f24f82549b992,0x2a85e04728324a,0x15a506493a3e4e5,0x92464f868180163,0x27c7302a80c4dcc,0xf82540626e6f0f9,0xe03128378af9f24,0x6f13a3e4e502a85,0xf8e619806306250,0x27c12a4dcc91f24,0x2f0239419257cf9,0x83249d1f2728154,0x27c340d00b18ad2,0xd01540626e64923,0xb047373249193e1,0x9c239a19257c21,0xe035])
def b69 : List Row := readPages 116 [] (limbs [0x48680c822038090,0x66d373249193e2,0x2d86b0e2686495f,0x73244f8e6260054,0x9419257c9f048b3,0x92747281452d838,0x27c5004a82b4a0c,0x9c7b0e1cd4e8f9,0x9b992004f372f40,0x698013847448118,0x383137378049e6e,0x280360e26e78409,0x64912026d373248,0x732491813608e6e,0x9ba6864819b0473,0xd1540d148f15838,0x28f62b071343249,0x8e6e648f93380a,0xb4a0e7a747c8345,0x27c6300a85e0f62,0xf8c801526e648f9,0x4e821b4dcc91f24,0x2d87b1ac389a192,0x73247c93e330054,0x6492327c6700a93,0x91f24f8d601526e,0x3e49f1b002a4dcc,0x43249d03369b992,0x1b80220f6358713,0xa4dc00619248c9f,0x9b9923e49f1c802,0x73247c91e398054,0x9b9923e491008b3,0xb4dcc91f24d8045,0x1ec389a1924e811,0xb4dcc91ea4f8045,0xc80369b9923e001,0x9b98a004f3730a7,0x644013cdcc80027,0x3103b24009e6e,0x97810c48e006209,0x4312f80181ec38,0xc4dc00607b0e26d,0x313800189bc00,0x9e400c4e8006273,0x9e940031448018,0x9b994004f373260,0x660013cdccb0027,0x4f37332009e6e,0x3cdcd000279b99a,0x7356009e6e69801,0x880279b9ad004f3,0x49e6e6d8013cdcd,0x714093831373780,0xc4dceb81270626e,0xda6e648fb006c1,0x3f801b4dcc91f80,0x73248080369b992,0x9e6e64905006d3,0x9b9bc024f3734c0,0xb4dcc920e00d818,0x700369b99242401,0x64911006d373248,0xb4dcc922400da6e,0x180369b99246c01,0x9b9a6004f373249,0x6c0c4dcde0127,0x925a04da6e64928,0x64971006c1c4dcc,0xb4dcf532404da6e,0x403279ba21004e2,0x630478ac1c4dd3,0x1021823c560e271,0x9a197066c2b0715,0xe043629c560e26e,0x78ac1c031374d0d,0x9b9923e4a0008a4,0xb071343249d0336,0x6493a2841228f62,0xc94601147b0e268,0x6493a046d373247,0xc94c01147b0e268,0x6493a046d373247,0xd1540d147b0e268,0x38f62b071343249,0x1ec560e26865c19,0xd8ac1c4d0de0327,0xe26864942066c3,0x4324af85361ec56,0xb0f62b070138473,0x158389ba6864819,0x73247c97e0114a7,0xe2686493a046d3,0x73247c99401147b,0x9b9923e4ce008b3,0x2cdcc91f26c0045,0x15a6e9a1923940a,0xb504e7a747c8145,0x1584e98dd7044e2])
def t66 : BT := .nd (blockTree b68) [7,31,992,31744,32768,1082401,3115074,8659208,32641156] (blockTree b69)
def b70 : List Row := readPages 116 [] (limbs [0xa0680c822038090,0x46d373247c93e3,0x1506b0e2686493a,0xb4dcc91f24f8ea0,0x158389a1924e821,0xc93e3b00541ec6b,0x6493a046d373247,0xf8ee01506b0e268,0x4e811b4dcc91f24,0xc00541ac389a192,0x46d373249193e3,0x1503809e686495f,0xa4dcc91f24f8fe0,0x9b9923e49f20002,0x5871343249d0336,0x4e89f2040aa0f63,0xf90405507b94192,0xa83dca0c92744,0x5526e648f927c86,0xc4dcc92464f90e0,0x6492327c8800a80,0xd1f24f9120d526e,0x44e3d8d61c30a9,0x181360e023a8992,0x3940a2847373249,0xc814508e6e648f9,0x6c2b540c92747,0xc91e1152636495f,0xd8ac11d3cc92747,0x9419257c11b1783,0xd1f24884542f023,0xe0f62b0474f3249,0x8e506495f046c5,0x92be7c9360550bc,0x4e923028a11ca0c,0xf93e01507b94192,0x2a8022cdcc92464,0x92be10da6e64923,0x28a41e07011cd0c,0x5166e6492331c02,0x2847373247c99c0,0x8e6e648f93800a,0x1cdcc91f2728145,0x8c189b9bc044e1,0x6d37324828036,0x432404da6e64923,0x48cf3008a11cdd3,0x4324af83369b992,0x3d4122978398473,0x914bc08e506495f,0xe04728324af9f00,0x9b992448f9008a5,0x6d37324908036,0x7378049e6e64923,0x9b9924d409b0313,0x1ca0c2a740cd823,0x626106305e0ac1,0xb04734031815823,0x158239ec20c1782,0xc0ad4101182f07b,0xdb24109c56a4808,0x8305e0f62b0473,0x60bc1ec5608e85,0xc1783d8ac11d0c1,0x2f07b15823a5820,0xa6820c0ad4b8118,0xb84272f07b15823,0x39783d8ac11cf6c,0x158230627b6f029,0xb504e381272f07b,0x158239edca044e2,0xd8ac11d3ceb8427,0x8e7b7842139783,0x2a840cd8bc1ec56,0x84e5e0ac11ca0c,0x2f07b158239ed92,0xe04728324a70236,0x60bc08e6804305,0x158239ec20c4dc0,0xf8ad4482182f07b,0x834c049e9200302,0x62506f01938472,0x1ca0f082272f023,0x9419255011b1781,0x8324aa82362f023,0x64956046c5e0472,0x92b208d8bc08e50,0x56811b17811ca0c,0xe02362f02394192,0x6c5e04728324a,0x92bc0cda6e6495d,0x46c5e0f611ca0c,0x89cbc08e506155f,0x44e5e047283140,0x882272f02394190,0x64811397811ca0c,0x1c100860bc08dcd,0x2f0238f410c1781,0x4305e047220218,0x1ca20860bc08e50,0x9801894800c1781,0x860bc08e5504312,0x96010c17811cac0,0xe0472d02182f023,0x860bc08e5b04305,0x98008c17811cba0,0xc17811ccc086023,0x602182f0239a010,0x626e00305e0473,0x1ec239ec18c4f40,0xc17811d220860bc,0x31498018a4800,0x295])
def b71 : List Row := readPages 115 [] (limbs [0xf8680c822038290,0xe04728328af9f24,0x2f02394196044e5,0x397811ca0cc0227,0xd022708e5066409,0x68011397811ca0c,0x834c049cbc08e50,0x582279b800c0472,0x6b411397811ca0d,0x8362089cbc08e50,0x941b6044e5e0472,0xc4a0de03272f023,0x626806305e0460,0x38313701182f023,0x89c230625071411,0x46c5e047283ae0,0x8d8bc08e5064960,0xb17811ca0c92c20,0x2f0239419258811,0xe04728324b28236,0x8e5064966046c5,0x1d3cc92d210d8bc,0x5b811b1783d8ac1,0x780362f02394192,0x64978046d37324b,0x92f200d8bc08e50,0x9b99261409b4dcc,0xd847283f80c9c7b,0x1ee6e83c0939783,0x23011cdd280127,0x203337051708ea2,0xa7818c10a2b85a1,0x75440460bc15823,0x15a6e71d92026c5,0x397811ca0fe0227,0x49cbc08e5080c11,0x8600138f744c1e0,0x4f37432009e6e,0x1cdd1001279ba1a,0x682279ba26004e1,0x8b801397811ca11,0x24f3746a009e6e,0x4ca0049c23a8a3e,0x9c23a8808c0474,0xa8a59024f514a80,0x1831514c2089c23,0x40127a8a62004e1,0x9ee6e064e11d453,0x25120460bc15823,0x2f05608e9e06304,0xa8418c047500118,0xc5440060bc15823,0x231520018a8c00,0x64f53001808ea5,0x60bc15823a7a71,0x9ea29c8013d440,0xa8a7a004f514ec0,0x38ac11d133d8227,0x45c5608ea2a0811,0x28ae168480cd121,0x90127a8a8d004e4,0xa8a95004e11d454,0xb0474f4dccb8336,0xa8a5069811b0f62,0x1d3d37012725c23,0x837808daa200301,0x9b82138460c5452,0x460bc158230629e,0x48cfa008a0c5440,0x4324af82369b992,0x57cfb008a1e0473,0x92be7e024594192,0x3f80a297811ca0c,0x824508e506495f,0x297811ca0c92be8,0xda6e6492341402,0x57c01b4a0c929c0,0x104734021894192,0x3d2400626e00302,0x8378049e5069801,0x9ba1a64801b0312,0x9b8013d45280027,0x41c122d4400629e,0x914bc08e506495f,0xe04728324afa120,0x9b99248d0c028a5,0xc4d0c92be0cd818,0x57d0e008a250460,0x924688004594192,0x6495f444122cdcc,0x72241114bc08e50,0xe0f62b04728324a,0x8e506495f066c5,0x741ec901362f07b,0x8e6e9401938f73,0x203337051725c56,0x46c12290a2b85a1,0x114bc08e506495f,0x13732491a460])
def t67 : BT := .nd (blockTree b70) [7,31,992,31744,1082401,2164802,5214340,8659209,32505856] (blockTree b71)
def t68 : BT := .nd t66 [7,31,992,31744,1015808,2164802,8659208,9471009,32641156] t67
def t69 : BT := .nd t65 [7,10,31744,1015808,1082401,2164802,4329604,8659944,32505856] t68
def b72 : List Row := readPages 116 [] (limbs [0xf8680c822038090,0x26d37324942464,0x800360626e6492c,0x64935006d373249,0xdca0c92be04da6e,0x607b08e6804303,0x8e5065c193d240,0xc4a0de02271ec56,0x9419258c09b0f60,0xdca0c92d208d87b,0x9b9925ac09b1783,0xdca0c92e404d85f,0x17e6e64973026c3,0xb0bf37324bc8136,0x1ec569b9925e811,0x38ad37324c90136,0x301271ee6e65c09,0x9b9bc064e2b4dcd,0x7394049c7b15818,0x15a6e7840938ad3,0x24e2b4dcf90127,0x83f4049c569b9f8,0x2126e7f80938ad2,0x24e424dd050127,0x741e009c7b9ba0b,0x980279ba11004f3,0x626e850093cdd0,0x874013cdd0d0027,0x4f37446009e6e,0xb4a11401279ba26,0x49c849ba2a024e2,0x8d8093909374620,0xb4dd20812715a6e,0x2107b9ba46044e2,0x24e424dd248127,0x74a0089c849ba4e,0x8e7106304b8ad3,0x38ad51011825c56,0x74b2049e6e95001,0x626e9841138ad3,0x24f374c4009c56,0x74d00c9c569ba63,0x9b820b92e2b0473,0x70118214570b419,0x60ae9c408c1093,0x460ae9d808c4e40,0x2127a0430574ee0,0x2302b5040460ae,0xc0ad4901182ba8d,0xb53c0860aea5408,0x8218a7c00c1782,0x2baa202305e0ad5,0xa9c00c15d520118,0xb1702b031540318,0x158239ba5065c19,0x426c004dc105ca7,0x5566e698193422a,0x741ede013683df8,0x626e9401938313,0xc83137071725c56,0x3118428ae1683c0,0x7b2405166e8c401,0x86809b047514d10,0x447c0898239ba68,0x9a250026c118193,0xc54550812708ea2,0x8e9e9ba68066c1,0xc04750831830838,0x8ea2a781139841,0x20460cd441c5c38,0x2a8428801c85a1,0x8e506495f3e4a0,0xb4a0c9274918245,0x57cf92840aa0f62,0xd24605142394192,0x28c0aa0f7283249,0x514239419257cf9,0xa0f7283249d2460,0x9419257cf92980a,0x83249d246051423,0x3e4e52a80aa0f72,0x927408d8239b992,0x3e41228ac11cd0c,0xc9c5608e506153a,0xb0f62b0473db240,0x4d8239419253809,0x43011ca0c92be0,0x834c049c3808e68,0x8e506f00938472,0x3847514a0c90136,0x1ec5608e9e9b819,0x2ca0c92be828045,0x8e506493a4481a,0x92749182451ec56,0x9a018c0f62b4a0c,0x832e0c9c7b15823,0x6f01138f62b0472,0x92840cd87b15a50,0x26c3d8ac11ca0c,0x902361ee506495f,0x68a538ad374a0c,0xe0239a19257d3a,0x42])
def b73 : List Row := readPages 116 [] (limbs [0x50680c822038390,0xb07150ca0c92745,0x8e9e9a01938f62,0xc04750841815838,0x6495f048a3d8ac1,0x803271ec239a20f,0x1c2e3f0f611cd12,0x701905c1400268,0x1f05710c3909023,0xc97c0151f655136,0x2fc0aa4a0c92be7,0x514239419257cf9,0xa0f7283249d2460,0x9b9923e4e531c0a,0x92be7c994015023,0x6493a48c0a2ca0c,0xd1f26702541ee50,0x4305e0ad283249,0x1cf61060bc15a68,0xa4808c1783d8ac1,0xb031283780c9c56,0x9419250811b1782,0x8324a704362f056,0x66c5e0f62b0472,0x2f07b08e506495f,0x38f73741ec90136,0xccdc105e6e94001,0x3540aa10a2b8480,0x55056941924e8f9,0xb4a0c92747c9ae0,0x6495f3e4d804a82,0xc9b60950bc08e50,0xa1782b4a0c92747,0x941924e8f93740a,0x92747c9c4095056,0x38c0aa0f62b4a0c,0x95056941924e8f9,0xb4a0c92747a9ca0,0x6493a3e00a29782,0x92607c804515a50,0xa097a4e809b4dcc,0x38ad2830a049c56,0x8012715a5062809,0x73592024e2b4a0c,0x2302b410046056,0xc0ad28011815a3d,0xb4a404605694408,0xd011815a5302302,0x4605696c08c0ad2,0x15a7b04302b4c00,0x38ad28328049c7b,0xb012715a5065409,0x941ab024e2b4a0c,0x38ad2835a049c56,0xe022715a506d809,0x75c1138ac0c4a0d,0x927604d8bc15a50,0x6493c026c2b4a0c,0x83249f013615a50,0x941924fc09b0ad2,0xb4a0c928404d856,0x4d856941bc024e2,0x26c2b4a0c92880,0x5813615a5064946,0x53401b0ad28324a,0x8324a7023694192,0x64957026c3d8ad2,0x8324af813615a50,0x1ee5065c0938f72,0x6f0113ca0d30027,0x92c600d87b06250,0x941925a411b4a0c,0x8324b900362f056,0x1ee6e78592026d2,0x24e3dca0fd0127,0x8450049c7b9ba1d,0x9e6e9040138f72,0x462710031374a00,0x9ba54004e2b5440,0x24e4bcdd2c8127,0x74c4009c189ba61,0x400279ba63004f3,0x15a829b8093cdd3,0x941bc026d490018,0x92848281450626e,0x6495f006c2b4a0c,0xbcdd2832404da50,0x9419257d23028a4,0xb4dd2832404d87b,0x9ba6883d92008a2,0x84d374d1280036,0x2145d0e4199ba68,0x83249d1f2730154,0x4e8f939c0aa0ad2,0xc9d005505694192,0xa82b4a0c92747,0x516506495f3e4e9,0xa0f7283249d2460,0x941924e8f93bc0a,0xe30a9d1f2115056,0xb16c3d8d61c4a0e,0x2d838941dc64811,0x48a1c4a0f38127,0x2d87b941cf6495f,0x1cdd27324918044,0x648f927c730d40b,0x43249d043615a6e,0x4a8440f62b0713,0x8e506495f3e49f,0x83249d246111438,0x4a8440f62b0472,0xe2506493a3e4e5,0x56])
def t70 : BT := .nd (blockTree b72) [7,31,992,31744,1082431,4329604,8659208,17809936,32573506] (blockTree b73)
def b74 : List Row := readPages 116 [] (limbs [0x986c0c822038290,0x40f7343249d13e3,0x6495f3e49f00a84,0x83249d246091650,0x3e4e500a8440f72,0x9870018e506493a,0x46d373247c93e3,0x150881ee686493a,0x2ca0c92be7c93e0,0x1ee506493a48c12,0x92747c9ca015088,0x27c730e80b1ca0c,0xd02360626e6f0f9,0x2a80d831343789,0x62506f15f3e49f,0xc4a0de274918245,0x26e6481930360,0x4324af843584536,0x2a90a26c318013,0x62506f13a3e4e5,0xe1f24f8e6220163,0x3e49f04a80c4dcd,0x950bc062506f15f,0xc4a0de2747c9ca0,0x27c7312403188c0,0xe2740cda6e6f0f9,0xa8590c619cd0d,0xd16506f15f3e49f,0x188d283789d2460,0x4e8f939402a1643,0xf8e6260163941bc,0x2c6594a0de2744,0x9b9923e49f18050,0xe1f24f8e6055018,0x3e49f06a80c4dcd,0x2f05608e5060d3a,0xc178234a0de0227,0xd83182f0469a010,0x53811b178230313,0xf82362f018941bc,0x26c5e03128378a,0xe013615a6e6f192,0x9400138f73741ed,0xb8480ccdc105e6e,0x4e8f93381aa10a2,0x950bc11818941bc,0xc4a0de2747c9ca0,0x3e49f1581b188c0,0x2f04608e506f13a,0x83789d1f2728254,0x27c5802c6230312,0x51446941bc4e8f9,0x3031283789d2461,0x180031964440c62,0x1526e648f927c73,0x1cf6c92747c93e1,0x53821b1783d8ac1,0x2f07b1582394192,0xd84728324af8336,0x4e8f933822a1783,0x2f07b1582394192,0x83249d1f2728254,0x27c6304c63d8ad2,0x2f046941bc4e8f9,0xe2747c93e320163,0x27c6604c6234a0d,0x2f046941bc4e8f9,0xe1f24f8e6338163,0x3e49f04a80c4dcd,0x950bc062506f15f,0xc4a0de2747c9ca0,0x27c731a803188c0,0xf8d6098e6e648f9,0xe08d283789d1f24,0x4e8f927c6c02c65,0x98dc054c46941bc,0x30b0b787c93e3,0xd1f24f8e4098e6e,0xc65e08d283789,0x9b9bc3e49f1cc73,0x73787c93e3c0054,0x9e686f13a046d3,0xe1f24f90e015035,0x3e49f22002a4dcd,0xc93e4481549b9bc,0x3e40a2847373787,0x7825411a636f13a,0xe08d283789d1f24,0x6f13a3e49104a85,0xf9300550bc11a50,0x48a1c4dcc91f24,0x1584698d924e8f9,0x83789d1f24d8054,0x6f0f927c9f02a92,0xe1f255014508e6e,0x6f13a066c1c4dcd,0x382451483c0e268,0x287011cdcde1f26,0x8e6e6f0f93940a,0xb4dcde1f2798045,0x1cc469a1bc4e819,0x83789d1ea0914bc,0x4e8f8048a5e08d2,0xc80452f046941bc,0x3e801b4dcde1f27,0x73788280369b9bc,0xda6e6f10c006d3,0x4c009b4dcde2460,0xaa7408d8239b9bc,0x6e0213978234a0d,0x89cbc1584608e50,0x44e5e08d283720,0x402182f046735bc,0x11a3d04305e08d0,0xc178234a00860bc,0x901182f04694410,0xc604694c08c08d2,0x4305e08c11cb40,0x34cc0860bc11a5b,0x2f0469a010c1782,0xc0be2b08d3d0318,0x882182f0469ec10,0x941bd044e5e08d4,0x34a0df02272f046,0x11a507681139782,0x34a0de27608d8bc,0x941bc4f011b1782,0x83789f82362f046,0x6f142066c5e08d2,0x1813617c5611a6e,0x51019b08d37378a,0x8d8bc11823941bc,0xb178234a0de28c0,0x158469b9bc52419,0x5f])
def b75 : List Row := readPages 115 [] (limbs [0xf8e60c822038290,0xe08d28378a69f24,0x11a506f14e046c5,0x34a0de2ae08d8bc,0x941bc57c09b1782,0x4305e4d00460bc,0xe2d204d85f11a6e,0x6f16b046c5e4a0d,0xe2e404d85f15a6e,0x6f173026c5e4a0d,0x7378bd013617e6e,0x9b9bc60009b0ad3,0xdcdcc930604d856,0x15a6e6f192026c3,0xb0ad37378cb8136,0xe01369b9bc69801,0x6fc0938ad37378d,0xb4dce281271ee6e,0x601279b9ca004e2,0x9b9e1024e2b4dce,0x38f7373ca049c7b,0x73e8049e6e7c801,0x2f2507e80938ad3,0x59083dcdcff0327,0x2107b9ba01064e4,0x390937414049c8b,0x781271ee6e82c09,0x9ba11024e3dcdd0,0x24f37426009c7b,0x7434009c7b9ba14,0x1ec239ba1d044f3,0x8a0093cdd118027,0xdcdd1502272f250,0x2126e8bc0939083,0x24e424dd188127,0x7474089c7b9ba36,0x9ba41004e3d8ad3,0x59083dcdd248327,0x9c849ba4e024e4,0x9ea20031374a00,0x9ba59004f374a80,0x38ac11cdd308227,0x74c6049e6e98801,0xc5e6e9a00138473,0x230428ae124dc0,0xc15d3881182126e,0xc15d3b01189c800,0x24f40860ae9dc08,0x20118a0800c15c4,0x2ccaea3410c0ad4,0x305995d478218,0x2305752a046292,0x2314f80182f29e,0x6315380182baa2,0x102172e05608ea8,0x9b9bf044ccd2535,0x7cdce281264d800,0x5156f9ba2f024cb,0x28f728324a4a120,0x4da506f15f48c02,0x6c2b4dcde3240,0x74a0049e6e83dbc,0x15c1e9b838b92f3,0x9152a4a51923085,0x4071374d0de3240,0x9ba6883dbc028a4,0xb01934482049888,0x898889ba6894009,0x28c61c849374d01,0x3e4a000a84490a3,0xc9420152506f13a,0x29802a4a0de2747,0x50444941bc4e8f9,0x2a6c004dcde1f25,0x9a1bc4e821aaa8a,0xf80545a5544d800,0x48b283789d1f25,0x15823941924e90c,0xd3249d1f2638254,0x64944046c5e0f72,0xc9940150bc1ee50,0x33812a4a0de2747,0x2f046941bc4e8f9,0x83789d1f26c0254,0x3e4e502a85e08d2,0xf803611a506f13a,0x941bc006d28378a,0x1ba2954dc0c5e6e,0x73dbc4e8f904a8f,0x737804d4b60ce50,0x27c7400c6b7cdd2,0xa8163941bc4e8f9,0x34a0de2747c93e3,0x4e8f927c7600c62,0xc93e3b8063941bc,0x1e0031ca0de2747,0x516506f15f3e49f,0xa037283789d2460,0x941bc4e8f939402,0xe2747c93e3f8363,0x2c65e08c11ca0d,0x941bc4e8f927c80,0xf9f24f90e0d8c46,0x1783d84728378a])
def t71 : BT := .nd (blockTree b74) [7,31,992,1015808,1082401,2164802,4362372,8682760,32505856] (blockTree b75)
def t72 : BT := .nd t70 [7,31,992,31752,1015808,1082401,2164802,8659208,32641156] t71
def b76 : List Row := readPages 116 [] (limbs [0xf9100c822038180,0x430b3b78af9f24,0xc9ca0910bc19e50,0x230b3a6cde2747,0xc93e44836319e50,0xe08c0c53cde2747,0x62506f15f066c5,0xd1f27283542f046,0x197823031283789,0x6493a3e49f26023,0x8d8bc1ec5608e9e,0xa17811ca0c92be0,0x941924e8f939412,0xc93e4f82632f056,0xa1780c4a0de2be7,0x941bc57cf92a80a,0x83789d246091423,0x3e4c706a81a84f2,0x2f023062506f15f,0x83789d1f2670254,0x3e4e004a85e0312,0x950bc13a506f13a,0xc4a0de2747c9ca0,0x138189a018c1780,0xc4a0de2be08d8bc,0x9b9bc64811b1780,0x741ede023615818,0x9ba50024e3d8313,0xf0320c4dc185c18,0x3cc02a532428ae0,0x18245941bc57cf9,0xa16c274a0de2749,0x941bc57cf93e402,0x2ca0de2be7d0045,0x516506f15f41402,0x283128378afa180,0x13a506f13a44812,0x83789d2420914b6,0x4e923048a5b09d2,0x402182d84e941bc,0x13a6e08305b09d3,0xe2be00d8b617c56,0x9b9bc64809b4a0d,0xdcdd07b7804d856,0x707179ba50004e3,0xe9f4428ae188333,0x6f15f4c0122c127,0xd26a0914b606250,0x68a5b031283789,0x10838941bc5e53a,0xc4a0dc30a14d8b6,0x44e5b0d62b0700,0xa00272d86b941bc,0x9edbc64811b4a10,0xb4f70a01272d856,0x629e941b8086c2,0x3b7808d8b623c38,0x83c11396c47ca0e,0x8432089cb61ee7b,0x94233024e5b11f2,0xb11f3dca0089cb6,0x860b623e9e04305,0xa8410c11e0c5400,0xb53d2a01272d88f,0xe018a7a61084e5,0xb53d3101272d856,0x2d88fa7a68044e5,0xe2e5b11f508218,0x23c5710c390667b,0xb53d41012726490,0x2d856a7a84044e5,0x68a5b53d490127,0x10838941bc57d42,0x8378afa860514b6,0x6f15f52422296d2,0x914b61083806250,0xb0ad28378c929c0,0xe023694214004e5,0xc2e5b0f72841ed,0x23c5710c3906650,0x8378afabe091490,0x6f163046c5b0852,0xe2c804d8b617e50,0x6f168066c5b4a0d,0x584362d85f06250,0xb0be2b03128378b,0x62506f16f086c5,0xe2e608d8b617c42,0x5e419b16c2fca0d,0xcd8b617c42941bc,0xb0d62b4a0de2f40,0x625064983046c5,0xb4a0de32408d8b6,0x1ac569a020c16c2,0xc0ad3701182d86f,0x841c049c56a4808,0x8da6e8500138312,0xb16c2b4a0de32e0,0x8d8b6941bc69809,0x396c2b4a0de3780,0xc9cb61ee506fc11,0x396c4d8ad2838a0,0x602272da5072809,0x78411396c2b4a0e,0x83ca089cb61ee50,0x941f2024e5b0f72,0xb0ad283e8089cb6,0x2107b941fe064e5,0x20f7284020c9cb6,0x2125081011396c4,0xb1092840c089cb6,0x2d8849420a044e5,0xb11e3dca1058327,0x2d87b9420f044e5,0xb126478f7340418,0x882271ee6e02305,0x84c09396c3dca10,0xc4a10a03272da50,0x9421a024e5b0f60,0xd8312843a0c9cb6,0x2da5088c09396c3,0xb1083dca1150327,0x2d8849422e044e5])
def b77 : List Row := readPages 116 [] (limbs [0xc93e0c822038390,0x203128462de2be7,0x1ee508d811396c4,0xd8ad284740c9cb6,0x2da508f809396c3,0x64e5b4a1208127,0x89cb62107b94249,0xa2e5b1092849c0,0x2408f15c4306650,0x95008c11f280118,0x43047cb204608f,0x7cc404608f06261,0x8608f0626304304,0x9b810c16c47cd00,0xc11f4101182b88f,0x9011823c56a1010,0x2d88fa7810c11f4,0xa8818c11f4f8118,0x7d4e0460ae23c42,0x23c56062a808304,0x8832034d0345cb3,0x60ae278861b0681,0xc2f039fa4811e3,0x2147815c430666e,0x3432c5544085d8a,0x4d88f002506fc19,0x32de47ca0e28226,0x8d56f23e508bc11,0x2c9d18d3d3730a0,0xe26e869bc6480a,0x44e1c545280127,0x101182d838a7a6e,0x9420f6f00a28715,0xb53d37022715aa2,0x49856a8808c16c2,0x94009b2992847c0,0x5d440860b6a7a6e,0x5ea2a780139083,0x3336428720cd441,0x705265526e98809,0x811e300720cd3d3,0x18039066a20c2e4,0xfa4605521b62885,0x6c2b4a0de324a,0x1ca0145e5083dbc,0x28ad2252480ae2,0x89c389ba0f6f192,0xa2e47871374a00,0x21457110390e26e,0xbcd922d3d370226,0x841ede0145a7c00,0xe66e062e47cdd2,0x64a120812621461,0x1ac399ba500a4c0,0x4dc64599b2146c,0x90440f83c030040,0xe9f2310c0228721,0x7ab4a2a6c94a3c7,0xb435043aeddb14b,0xa8a9e9a19206894,0x2954058e718ad9a,0x2031283789d1f27,0x2506f15f3e41a,0xc9ca63836354936,0xe0ac0c4a0de2747,0x3f6688699204685,0x92747c99c098d63,0x4e5b0ad28378c,0x841ede023694214,0x66500e2e5b0f72,0x2649023c5710c39,0xe2747c9ca728063,0x4e8f93a402a4a0d,0xd1f2790154941bc,0x3cc02a0ad283789,0xc8054941bc4e8f9,0x8b283789d1f27,0x28045941bc4e8fa,0x4300a2ca0de2748,0x1814515a506f13a,0x8a274a0de2749,0xa8045941bc4e930,0x4e81a2ca0de2749,0x17c420e2506f173,0x58ad28378bd0236,0xe25064983026c3,0x38ad28378c90136,0xb81360e25083809,0x6f009b0ad28378c,0x837e049c56941bc,0x49e507280138f72,0x7841138ad283980,0x83ca089cb61ee50,0x941e8004e5b0f72,0x7c8013ca0f48027,0x38ad283e8049e50,0x582272125082809,0x83c09391e3dca10,0xdca10881271ee50,0x1ec3894214044e3,0x874113ca10d0027,0x8440009cb61ee50,0x7812794223004f2,0x94231044e424a11,0xdca11b012721038,0x1ec569423a044e3,0x92c113ca1208027,0x849c049c9b21250,0x10c3994020b9092,0xc11f28011824057,0xc4c208608f95008,0x2fc8f98810c11e1])
def t73 : BT := .nd (blockTree b76) [7,31,992,1082401,2164802,5214340,8682760,24871671,32505856] (blockTree b77)
def b78 : List Row := readPages 116 [] (limbs [0xc9ca0c822038190,0xc16d344a0de2747,0xb50808608fa0808,0x4608fa4808c11e2,0x629f00305b53c0,0x40217a9c00c5400,0x941bf044c7e80d3,0xb4a11782264d800,0x941bc50819aade9,0x92be05156753400,0x6f009b0ad28378c,0x1ca0105c7b9420f,0x6480a2b4a480ae2,0xe01450e26e941bc,0x24c2b4dd2841ed,0x74a00c99d894241,0x3e4129b36428733,0x535369424b6f13a,0x44a127378af8244,0xa962e64811a2de4,0x7a928605433e987,0x15b679cd211d050,0x9422e8999204878,0x98680d00725f8e9,0x46d373247c93e3,0x5507b0e2686493a,0x1ca0c92be7c93e0,0x941924e923028a1,0x92747c9ca01507b,0x3e49f1cc031ca0c,0xa03601ca506f13a,0xb4dcc91f24f8e61,0x158389a1924e819,0x92be7c93e05507b,0x4e923068a11ca0c,0x5507b1582394192,0xb4a0c92747c9ca0,0x4e8f927c7300c62,0x98680e0072941bc,0x46d373247c93e3,0x5507b0e2686493a,0x1ca0c92be7c93e0,0x941924e923028a1,0x92747c9ca01507b,0x3e49f1cc031ca0c,0xa03a01ca506f13a,0xb4dcc91f24f8e61,0x1ec389a1924e811,0x8324af9f24f8154,0x6493a48c0a28472,0xd1f27280541ee50,0x27c7300c7283249,0xf0072941bc4e8f9,0x734c7c93e398680,0x1166e64905006d3,0xa9373247c9740,0x116506995f3e49f,0xa928324afa0a0,0x516506495f3e4ba,0xa0f7283249d2460,0x941924e90539402,0xc93e398680f8072,0x3e4ba008b3734c7,0xf9f24f80549b992,0x48cba02a92834ca,0x280541ee506493a,0xc7283249d20a7,0x941bc4e8f92e873,0x834c9d1f2638054,0x27c730d02100e52,0x927408da6e648f9,0x27c0aa0f61c4d0c,0x514239419257cf9,0xa0f7283249d2460,0x941924e8f93940a,0xd1f24f8e6058c56,0x88039047283789,0x9b9a63e49f1cc34,0xa4dcc91f25d0045,0x941a657cf927c02,0x83249d2465d0054,0x6493a414e500a92,0xd20a4f8e6018e50,0x4e90c008b283789,0x9868118072941a6,0x8b2834c9d13e3,0x30072941924e8ba,0x73247c93e398681,0x152686493a006d3,0x2ca0c92be7c93e0,0x152506493a48c02,0x1ca0c92747c9ca0,0x6f13a3e49f1cc03,0xf8e61a04e01ca50,0xa00b94a0c92744,0x9b9a63e49f1cc34,0x73247c974051413,0x57cf927c12a0273,0xd025408c13941a6,0xd827283249d2465,0x6493a414e504a83,0xf8e6018c5604e50,0x2a928324a4a0a4,0x1ee50649493e4ba,0xf8e621068148472,0xd8ac0c027343244,0x9419248c9f068a3,0xc9ca09147b06013,0x4a80c027283247,0xe250648f927c50,0x91f24f8e609507b,0x97818c0f61c4a0c,0xc4d008607b0e013,0x900189b800c0f61,0x1ec3894197044f4,0x44e1c4a0d30127,0xe03271ec38941b2,0x44e3d8700c4a0d,0x281360e018941c5,0x42819b027283248,0x4d87b0e01394192,0x46c3dca0c92460,0x8d87b0e2686493a,0x38ac1c4d107b240,0x85c560e26894011,0xb0721c0320a4d01,0x648f92a81228ae2,0xc97405147b0e250,0x3141228f7283247,0x7b0e250648f9])
def b79 : List Row := readPages 115 [] (limbs [0x206814822038390,0xc027283247c93e4,0x3e4e527c0aa0f61,0x19f209142394192,0x26c3d847283249,0x9013608e506495f,0x94011384728434c,0xd24605145608e9e,0x64809b0f7283249,0xa4a0105c569420f,0x3940aa0ae2b0320,0x4d856941924e8f9,0x62e3dca107b240,0xd836315c1905250,0x9ca0c91f24f8e61,0x1cc4206c63d8700,0xe013941bc3e49f,0xd1f24f8e6058c7b,0x52409b0ad283789,0xe32404d87b94192,0x94214024e2b4a0d,0xb4a0e2b7804d856,0xc5c7b9420f024e2,0xe42b8480a4a00,0x648f927c730d02a,0xc4d0c927408da6e,0x57cf927c0aa0f61,0xd24605142394192,0x3940aa0f7283249,0x58c56941924e8f9,0x83789d1f24f8e60,0x9419252409b0ad2,0xf8e61a05801c87b,0x2e8022cdcd31f24,0xc93e01526e648f9,0x2e80aa4a0d32be7,0x1507b941924e923,0x94a0c9274829ca0,0x3e49f1cc340b803,0x43249d02369b992,0x3e49f02a83d8713,0x1814508e506495f,0x2a83dca0c92749,0x15a506493a3e4e5,0xe2747c93e398063,0x27c730bc0394a0d,0x28045941a64e8f9,0x2e80aa4a0c92748,0x1c87b941924e8f9,0x31f24f8e61a0600,0x648f92e8022cdcd,0x32be7c93e01526e,0x4e9232e80aa4a0d,0x29ca01507b94192,0xc80394a0c92748,0x9b9923e49f1cc34,0xd871343249d0236,0x6495f3e49f02a83,0x927491814508e50,0x3e4e502a83dca0c,0x9806315a506493a,0x94a0de2747c93e3,0x4e8f927c730cc03,0x9274828045941a6,0x4e8f92e80aa4a0c,0xa06801c87b94192,0x2cdcd31f24f8e61,0x1526e648f92e802,0xa4a0d32be7c93e0,0x941924e9232e80a,0x9274829ca01507b,0x27c730e8031ca0c,0xc97401166e698f9,0x3e49f00a9373247,0x19740152506995f,0x39402a4a0c92749,0xd8163941924e905,0x9cdcc91f24f8e61,0x4e686493a066c0,0xf9f24f82541ec38,0x48a1182728324a,0x1ec13941924e923,0x83249d1f2728254,0x1404200c62b0272,0xd03369b9923e49f,0xa0f61c027343249,0x979923e49f1cc12,0x4f3700181ec38,0x3cdcde00279b9a6,0x920a00da6e71401,0x9b99248c01b4dcc,0xc027343249d0336,0x4e6865c2138f61,0x43780c9c7b15838,0x50819b0f61c0273,0xcd87b0e0139a192,0xd87009cd0c92be0,0xe26e9a192046c3,0x43249d1540d1456,0x2e80a28f62b0713,0x2035404e6e648f9,0xc027283247c93e4,0x3e4e527c0aa0f61,0x927408d8239b992,0x3e402284609cd0c,0x2a7408da6e64923,0x6481938ac11ca0c,0x701361ec5608e7b,0x57c09b04728324a,0x1cd004602394192,0x3d2400626e00301,0xe012708e5069809,0x941c5024e11ca0d,0x3cdd0d32400d823,0x7022708ea294009,0xa8800c0ac11d3d3,0x2ca0c92be828045,0x4e506493a44822,0xd24609147b15823,0x8303d827283249,0x4607b1582304e68,0x4e92023009cdc0,0xb04609ca0cb8427,0x4e506f01138f62,0x9ca0c92840cd87b,0x3d8460])
def t74 : BT := .nd (blockTree b78) [7,31,4224,31744,1015808,2065441,2164802,8659208,32505856] (blockTree b79)
def t75 : BT := .nd t73 [7,31,992,2065441,2164802,4329604,8682760,32505856,32539681] t74
def t76 : BT := .nd t72 [7,31,992,1047552,2065441,2164802,4329604,8682760,32505856] t75
def t77 : BT := .nd t69 [7,31,992,31744,1082401,3115074,3115103,8659208,32641156] t76
def b80 : List Row := readPages 116 [] (limbs [0xf8841a022038090,0x24f3741ec92464,0xbcdc045c569ba50,0x9a19257d3a048a2,0x4434c9023608c13,0xa8650044e118273,0x9d3d34032715813,0x4ea106302b0460,0x7b24af824515823,0x94011384609cd10,0x9cd0145c2304e68,0x2a82b848118280,0x8e506495f3e4aa,0xb4a0c9274918245,0x57cf92e80aa0f62,0xd24609141394192,0x2a83d827283249,0x15a506493a3e4ce,0x83249d1f2728154,0x15a506f00938ad2,0xb0ad28324a10136,0xd87b9419257c09,0x414122cdd283240,0x9145604e506493a,0xd827283249d2460,0x9a2506493a028a3,0xc93e39888018c13,0x3e4ba008b3734c7,0xf9f24f80549b992,0x48cba02a92834ca,0x280541ee506493a,0x2c7283249d20a7,0x941924e9232e847,0xc93e39890018c7b,0x6493a046d373247,0x193e05507b0e268,0x2a83dca0c92749,0x15a506493a3e4e5,0x31f24f8e6248063,0x648f92e8022cdcd,0x32be7c93e01526e,0x4e9232e802a4a0d,0xd20a72805494192,0x3944a00c7283249,0x58063941924e905,0xb4dcc91f24f8e62,0xf80549a1924e801,0xa9283249d2464,0x18e506493a3e4e5,0x834c9d13e398980,0x941924e8ba008b2,0x92744f8e6268063,0x27c731380b1ca0c,0xd01450626e698f9,0x4a80c4dcc91f25,0x62506995f3e49f,0x927491974055023,0x414e504a83dca0c,0x58c56062506493a,0x834c7c93e3989e0,0x9419241409b0712,0x83247c974051418,0x27c551400318f72,0x92740cda6e648f9,0xa83d8700c4d0c,0x1166e698f927c73,0xa9373247c9740,0x8da6e648f92e89f,0x28f611cd0c92740,0x9e505f93a3e402,0x941a6004f283340,0x9e7b0031370018,0x941e3004f2838a0,0x6d2834ca70036,0x332400da506995f,0x9ba0f69801b4dcd,0x9b800bcdd280027,0xdca0c92747e0145,0x9417a4e905028a3,0x23128324009c7b,0xc0ad3701181ee68,0x4f4900189ec00,0xb4a0d3012794197,0x50027941bc004e2,0xda50784013ca0e,0x53801b4a0c92840,0x327489004594192,0x6493a4500a2ca0d,0x327491804515a50,0x699924e80a2ca0d,0xb4d109812715a68,0x15268941a6006c2,0x2ca0d32747c9540,0x552506493a41402,0xdca0c92747c9580,0x5e93a3e4ba02a83,0xdca0c901271ee50,0xd811815a6e02303,0x1ee5065c0938f73,0x24e2b4a0d30127,0x8394009c7b941bc,0x9c7b941e1024f2,0x6494e026d283c60,0x741ec901361ee50,0x15a6e9400938f73,0x28aaa0af370217,0x51456941924e905,0x28f7283249d2240,0x1ee506493a48c0a,0xb4d1283249d0145,0x6993a3e4ce00a82,0x250])
def b81 : List Row := readPages 116 [] (limbs [0x90a01a022038190,0xa0f7283249d1f26,0x941a64e8f939402,0x1ca0c9274828045,0x6493a3e49f14c1b,0x302271ec5608e50,0x57c11b0ac11ca0d,0x301271ec2394192,0x1cc5500c611ca0d,0xd02369b9923e49f,0x6a83d871343249,0x8e7b6493a3e49f,0x8324a703361ec56,0x57c11b0f62b0472,0x903451ec2394192,0xd8ac11ca0c92748,0x941924e923028a3,0x92747c99c0d507b,0x4a83d8ac11ca0c,0x15a506493a3e4e5,0xd1f24f8c6018c7b,0x4e905008b2834c9,0xd1f25d015494192,0x1900318f7283249,0x116506993a3e49f,0xa9283249d20a0,0x58e506493a3e4ba,0x834c9d1f24f8ca0,0x6493a4140a28472,0xd1f25d015415a50,0x1980318f7283249,0x116506993a3e49f,0x2a9283249d20a0,0x1ee506493a3e4ba,0x31f24f8e6338063,0x648f92e8022cdcd,0x32be7c93e01526e,0x4e9232e80aa4a0d,0x29ca01507b94192,0x1a4031ca0c92748,0x8da6e648f927c73,0xa0f61c4d0c92740,0x941924e92327c0a,0x92747c9ca05507b,0x27c6b00c62b4a0c,0x28045941a64e8f9,0x2e80aa4a0c92748,0x18c7b941924e8f9,0x834c9d1f24f8d80,0x941924e905008b2,0x83249d1f25d0054,0x3e49f1cc6e02a72,0x46b370018581a6,0x615e551923e4ba,0x648f92e811a4dc0,0xf8e63780636f954,0x1c00b1cdcc91f24,0x8e506993a3e49f,0xb4a0c9274828145,0x6493a3e4ba02a82,0xc93e3900631ee50,0x414022ca0d32747,0xc9740552506493a,0xc63dca0c92747,0x9b9a63e49f1cc73,0xa4dcc91f25d0045,0x9b9a63e49f1e002,0xa4dcc91f25d0045,0x9b9a63e49f1f802,0x8b37324828036,0x380549b9923e4ba,0x8b3734c7c93e4,0x400549b9923e4ba,0x6d3734c7c93e4,0xc97401166e64905,0x27c8900a9373247,0xc97401166e698f9,0x6493a026d373247,0x92748280451ee68,0x3e49f2300aa4c6c,0xc9740114389b992,0x27c8e02a9373247,0xd02360e26e648f9,0xa83d871343249,0x116506993a3e48f,0xa9283249d20a0,0x116506993a3e491,0x4a9283249d20a0,0x15a506493a3e496,0x92747c92e05507b,0x3e49b00a83dca0c,0xd20a0116506993a,0x3e49e00a9283249,0xd20a0516506993a,0x27c02a0ad283249,0x500459b9a63e49f,0x2b00a2cdcd31f25,0xd023608e6e648f9,0x8a3d847343249,0x300279b9923e4ba,0xda6e6f0013cdcd,0x48c01b4dcc920a0,0x43249d02369b992,0x9a197044e3d8473,0x1cd0de02271ec23,0x9ba6864809b0f61,0x734c7c98e011456,0x9b9923e4c9008b3,0x28f7343249d0136,0x1166e698f939402,0x8b3734c7c9e60,0xa80459a1924e8f4,0x3dc022ca0d32747,0xd1f00116506493a,0x3e4f9008b2834c9,0x734c7d00369b9a6,0xda6e69905006d3,0x48c01b4dcd32180,0x734c9800369b9a6,0x15a6e69937026d3,0x6d2834c9c0036,0x25069939])
def t78 : BT := .nd (blockTree b80) [7,31,31744,262144,1344545,2165730,4329604,8659208,32505856] (blockTree b81)
def b82 : List Row := readPages 116 [] (limbs [0xf8e61a022038090,0x4f283189d1f24,0x312b00189419a,0xa4800c4dc006268,0x678013ca0ce8027,0x4f2833e009e50,0x3ca0d10027941a1,0x834a009e5069001,0x40018735a6004f2,0xc48800623d00310,0x3128801894000,0x95800c4a6006252,0x625b00312d0018,0x3001898000c4ba0,0xc4dc00626c00313,0x4f4880189ec00,0x3ca0d40027941a7,0x8358009e506a401,0x90027941af004f2,0x9e506d0013ca0d,0x941c0004f2836e0,0x9b800c4a0e28027,0x4ec01b4a0ec8027,0x834c9e0036941a6,0xda506993f006d2,0x50c01b4dcd32840,0x834ca200369b9a6,0xda5069946006d2,0x52c01b4dcd32920,0x834ca68036941a6,0xda506994e006d2,0x57c01b4a0d32ae0,0xc4a0d300279419a,0xb4a0e280279b800,0x58036941a65a401,0x9b9a6004f28334b,0x6d2834cb90036,0x734c009e5066973,0xda6e6997a006d3,0x698013cdcc92f80,0xb4dcc92fc00da6e,0x300279b99a64801,0x9e6e714013cdcd,0x69997006d373c60,0x3cdd07b3400da6e,0xb4dc005e6e94001,0x500279b9a669801,0x9e6e6f0013cdcd,0x9b9ca004f3738a0,0x784013cdce58027,0x4f373c6009e6e,0x3cdcf980279b9f2,0x73fc009e507e801,0x500279ba00004f3,0x9e6e82c013cdd0,0x9ba11004f3741e0,0x850013cdd098027,0x4f37434009e6e,0x3cdd1180279ba1d,0x7454009e508a001,0x880279ba30004f3,0x9e6e8d8013cdd1,0x9ba41004f374700,0x938013cdd248027,0x31374a0009e6e,0x4f374a8009ea2,0x3cdd3080279ba59,0x74c6009e6e98801,0x9ba68004f3])
def b83 : List Row := readPages 115 [] (limbs [0xf8e61a022038090,0x31374dcd31f24,0x9d800c4e4006271,0x627a00313b8018,0x68018a0c00c5040,0xc52400628e00314,0x314f0018a5400,0xa9c00c54400629f,0x4a6a2042f540018,0xb4dce2b7800d98e,0x800279ba0f71401,0x801269b800bcdd2,0x4e8fb008a9b4dd1,0x92747e0145941a6,0x1ee5602303dca0c,0x9a408c0f7340118,0xa4800c4dc00607b,0x24e3dca0cb8127,0x834c009c7b9419a,0xd87b941bc024f2,0x5ac01b4a0c92840,0x92747e814594192,0x4e8fe008a3dca0c,0x92747f8045941a6,0x6493a400022ca0c,0x834c9d202011650,0x941924e902028b2,0x83249d20605147b,0x6493a4100228f72,0x83249c20a051650,0x941924e401b0ad2,0x24f412f49d0036,0x8314009c7b94185,0x49c7b94190024f2,0x6480138ad283220,0x8f400c4100061cd,0x94000c0ad220118,0x94800c0f7288118,0x15a550231298018,0x96008c0ad2b0118,0x96c00c4b4006056,0x98000c0ad2e8118,0x1ee680231330018,0x9b808c0ad360118,0x9ec00c4f4006056,0x62920031488018,0x9c56a5408c5260,0x94194004f283260,0x658013ca0ca8027,0x2312832e009e50,0xb4a0cc01271ee68,0x49c5694199024e2,0x6800938ad283340,0xb4a0d3012715a50,0x5002715a6e02302,0x9e506ac013ca0d,0x941b1024f2835a0,0x4f2836c009c56,0xc0f7340118941bc,0x837e009c569b808,0x9c56941c5024f2,0x6493b006d283ae0,0xdca0c927804da50,0xda506493e006c3,0x50801b4a0c927e0,0x23134001894192,0x4f49001815a6e,0xb4a0d3012794197,0x18036941bc004e2,0x64944006d37324a,0xb4a0c928c00da50,0x580369b99252401,0x128324a])
def t79 : BT := .nd (blockTree b82) [7,31,31744,1015808,1082401,2164802,8659944,32641156] (blockTree b83)
def t80 : BT := .nd t78 [7,31,31744,1015808,1082401,2164802,4329604,8651744,32505856] t79
def b84 : List Row := readPages 116 [] (limbs [0xf8e61a022038090,0x6d28324aba0a4,0x834c009e6e6495f,0xda5064969006d2,0x64801b4dcc92d60,0x3ca0fd00279b9a6,0x7426009e6e7f801,0x5002794228004f3,0xda6e924013cdd1,0x940013cdd07b4c0,0x41c022cdc005e6e,0xd2100516506993a,0x4240228ad283249,0xd2140916506993a,0x28a3d8ad283249,0x91456941924e90b,0xd8ad343249d21a0,0x941a64e90e008a3,0xb4a0c9274878145,0x941a64e911008a2,0x2ca0d3274890045,0x15a506493a4500a,0x2ca0d32748d8045,0x15a506493a4700a,0x3ca0cd274918045,0x3cdc00625069801,0x32be00da5071401,0x9b9a664801b4a0d,0x4f3741ed30036,0x52533702179ba50,0x941a64e928008a9,0x2ca0d3274968045,0x15a506493a4bc0a,0xdcd0c9274990145,0x941a65c53a008a3,0xb0ad3434cbd0136,0x4d87b9a1925f809,0x24e2b4d0cd3240,0x438a049c569a1a6,0x15a6878c0938ad3,0x24e1c4a0f60127,0x441a049c569a1f3,0x15a688480938ad3,0x24e2b4d1098127,0x443e049c569a217,0xe2508880938ad3,0x24e2b4d1120127,0x4486049c569a238,0x9a1a665c09b0ad3,0xb0ad34426049c56,0x800279a20f66801,0x4d8579a008bcd12,0x4e3dcd0de34c0,0xdcd0f081279a1ca,0xf0027941ea004e3,0x9e50884013cd0f,0x9a249004f3446c0,0x9a800c4d1280027,0x9a254004f508018,0x98c013cd1308027,0x31374d0009e68,0xa7800c524006282,0x715bc026d538018,0xb4d109812715a68,0x51668941c5006c2,0xb0ad3434cc92be0,0x900459a25069801,0x698022cdd3434cc,0x7492009a6e9a20f,0x9a6e9a250006d3,0x3e4a000a9374d00,0xd20a0116506993a,0x3e4a100a9283249,0xd20a0116506993a,0x3e4a300a9283249,0xd20a0116506993a,0x3e4a600a9283249,0xd20a0116506993a,0x2e8aa00a9283249,0x927408da6e648f9,0x3e40228f611cd0c,0x834c009e506693a,0xf8036941c5004f2,0x941a6006d2834ca,0x2aa89b4dc085e6e,0x116506493a3f002,0x31283249d20a0,0x4f2832e009e68,0xb4a0de0027941a6,0x9419250801])
def b85 : List Row := readPages 116 [] (limbs [0x50e61a022038090,0x4f3434cc92745,0x44a0d300369a213,0x6993a3e4ab00a93,0x83249d20a051650,0x4e8f92b00aa0ad2,0xb4ac08607b94192,0x4607b9a008c0f62,0x49e9200302b4dc0,0x6681138f72832e0,0x834c049c7b15a50,0x1ee506f00938ad2,0xb0f728324b98136,0x49c7b9ba0f64809,0x9b810b8ad374a00,0x92747e024515c24,0x4140a28f62b4a0c,0x1814515a506493a,0x28a3dca0c92749,0x49c569a20f6493a,0x9a018b8ad344a00,0xc95e05505715824,0xa83dca0c92747,0x516506993a3e4b0,0xa0ad283249d20a0,0x941924e8f92c80a,0x92747c96605507b,0x3e4b400a83dca0c,0xd20a0516506993a,0x2d80aa0ad283249,0x5507b941924e8f9,0xdca0c92747c96e0,0x6493a3e4b802a83,0xd1f25c82541ee50,0xa83d8ad283249,0x1166e648f92e8ba,0x28b373247c97c0,0x8d8389b9923e4c7,0x28f61c4d0c92740,0x1166e648f932402,0x26d373247c9ca0,0x700451ee686493a,0x3cc022cdcc91f27,0xd1ea05166e648f9,0x3e00a28f7283249,0xc80451ee506493a,0x3e801b4dcc91f27,0x73248280369b992,0xda6e6490c006d3,0x4c001b4dcc92460,0x73249900369b992,0x15a6e64937026d3,0xb0f7283249c0136,0x4d87b941924e409,0x24e3dca0c2a740,0x8320049c7b9418a,0x1ee506440938f72,0x2303db9ac90127,0xc0f71e81181ee08,0xdca004607b91008,0x900181ee5102303,0xb4ac08625300312,0x4607b96808c0f62,0x1ee5d02303dcb60,0x99808c0f7300118,0x2303dcd804607b,0xc0f73d811815a6e,0x8326049c7ba4408,0x1ee506500938f72,0x24e3dca0ca8127,0x832e049c7b94196,0x1ee506600938f72,0x668113ca0cc8027,0x8340049c7b15a50,0x15a506980938f72,0x6a80138ad370118,0x38f728356049e50,0x881271ee506b409,0x941b6024e3dca0d,0xc0f728378049c7b,0x837e049c569b808,0x15a507140938f72,0x26c3dca0eb8127,0xf01361ee506493c,0x4fc09b0f7283249,0x928404d87b94192,0x941a6024e2b4dcc,0xb4dcc928600d856,0x4d87b9419251009,0x26c3dca0c928c0,0x6813615a6e64949,0x53809b0f728324a,0x92ae04d87b94192,0x6495f006c3dca0c,0x26d2834c009e6e,0x581361ee5064969,0x5b401b0ad37324b,0x9b992])
def t81 : BT := .nd (blockTree b84) [7,31,31744,1015808,1082431,3115074,4329604,8659944,32505856] (blockTree b85)
def b86 : List Row := readPages 116 [] (limbs [0xd0e61a022038090,0x46d37324b99f25,0x4d87b15a6e6497a,0x24e2b4dcc93240,0x734c049c7b9b997,0x15a6e6f01138ad3,0x38ad37394049c7b,0x49c7b15a6e78411,0x7c80938ad373c60,0xb4a0fd012715a6e,0x9c7b9b9fe024e2,0x9ba0b024f374140,0x38f73741e049c7b,0x980271ee6e84409,0x1ee6e850093cdd0,0x874093cdd0d0027,0x3cdd0f80271ee6e,0x8450049e6e88c01,0x1ee6e8a80938ad2,0x8d8113cdd188027,0x7482049c7b15a6e,0x1ee6e9240938ad3,0x938013cdd260027,0x38ad374a0049e6e,0x74b2049e6e95001,0x15a6e9840938ad3,0x98c093cdd310027,0xb4dd32812715a6e,0x45c569ba68024e2,0x626e00302bcdc0,0xb00189c800c4e20,0xc4f000627700313,0xc0ad4101189e800,0xc0ad490118a3400,0xc0ad4f0118a5400,0x31510018a7c00,0x42e2b5500462a7,0x832e04d97f45ea2,0x26e062e2b4dd2,0x741ed3013677936,0x45e6e9400138f73,0x83dbc026cfc4dc0,0xb4dd2801271ee6e,0x8812615e6e022e2,0x4e8fb028ab74dd1,0xd1f809147b94192,0x8a3d8ad283249,0x8145941924e8fe,0x28a3dca0c92748,0x46056941924e905,0x94197024e2b4dc0,0x38ad2834c049c56,0x1023615a506f009,0x6c3d8ad28324a,0x7b2400da506495f,0x85e6e940013cdd0,0x41c0a2b7c8ecdc0,0x481451ee506493a,0x28a3dca0c92748,0x5147b941924e90e,0x28f7283249d2220,0x1ee506493a4480a,0xdca0c92748d8145,0x941924e923028a3,0x65c113cdc00607b,0x834c009c7b06e50,0xd87b941bc024f2,0x940093cdd07b240,0xb8af37031715a6e,0x6493a4a0022a328,0x83249d25a051650,0x6496b4e80a28f72,0x8324b881361ee68,0x9a1e164811b0f72,0xb4a0f501271ec56,0x49c569a21d024e2,0x9240938ad284420,0xb4d128012715a68,0xb54204626a00302,0x49c569a254024e2,0x98c0938ad344c20,0xb4dd34012715a68,0x9011815a8202302,0x46056a7808c0ad4,0x94197046c2b54e0,0x834c00d87b15a68,0x9a2506f009b4d12,0x56])
def b87 : List Row := readPages 115 [] (limbs [0xd0e61a022038180,0x26cdf4dd24b245,0x402260e26e9a250,0x2ec0aa0721c4dd3,0x5507b941924e8f9,0xdca0c92747c9780,0x6493a3e4bd02a83,0xd1f25f00541ee50,0x4e905008b2834c9,0xd1f25f805494192,0x4e905008b2834c9,0xd1f261005494192,0x3e4c402a9283249,0x2814508e506993a,0x2a82b4a0c92748,0x1ee506493a3e4c5,0x83249d1f2630154,0x4e8f932802a0f72,0x9274828045941a6,0x4e8f932c02a4a0c,0xd1f266015494192,0x4140a28472834c9,0x7005415a506493a,0x8b2834c9d1f26,0x90154941924e905,0xa0f7283249d1f26,0x941a64e8f936002,0xa4a0c9274828045,0x941924e8f93680a,0xd2747c9ca01507b,0x9e50698013ca0c,0x6995f006d2838a0,0x2cdd2834c00da50,0x1ee506493a3f00a,0x3ca0c9274828045,0x834c049e5065c01,0xda506f00138ad2,0x48c022ca0c92840,0x32740116506993a,0x3e4e900a9344a0d,0xd20a0116506993a,0x3e4ee02a9283249,0x2814515a506993a,0xa82b4a0c92748,0x4da50749924e8f9,0x46a3dca0e7b4c0,0x4d5544da6e93192,0xa8b7cdd2734c0,0x18e5073d924e905,0x834c9d1f24f8e80,0x941924e905008b2,0x83249d1f25d0054,0x4e8f927c7500c72,0x9274828045941a6,0x4e8f92e802a4a0c,0xc93e3b006394192,0x414022ca0d32747,0xc9740152506493a,0x1dc031ca0c92747,0x116506993a3e49f,0xa9283249d20a0,0x18e506493a3e4ba,0x834caf9f24f8f00,0x941a64e923008b2,0x83249d2465d0054,0x6993a3e4e500a92,0x83249d20a011650,0x4e90527c7902c72,0xc97405505694192,0x2c63dca0c92747,0x941924e90527c7a,0x92747c974055056,0x27c7b06c63dca0c,0x15823959924e8f9,0xb047283340c9c7b,0x8e506981138f62,0x83249d1f80d1456,0x4140a28f62b0472,0x6035415a506493a,0xb047283249d1f25,0x4e8f92e812a0f62,0xe81631ec5694192,0xb4a0c92748293e3,0x6493a3e4ba02a82,0xc93e3f01631ee50,0x2a811ca0d32be7,0x1ee506493a48cba,0x83249d20a728154,0x3e49f1fc0318ad2,0xd20a0116506993a,0x3e4ba02a9283249,0x631ee506493a,0x2ca0d32747c93e4,0x152506493a41402,0x1ca0c92747c9740,0x6993a3e49f20c0b,0x927482814508e50,0x3e4ba02a82b4a0c,0x300631ee506493a,0x2ca0d32747c93e4,0x552506493a41402,0xdca0c92747c9740,0x57cf927c8700c63,0x3274918045941a6,0x4e9232e80aa4a0d,0xc9ca01507b94192,0x414022ca0d32747,0xf910054e506493a,0x30b3b4caf9f24,0x927491974051250,0x1107b94008c0f6c,0x30c9274829ca0,0xd1f24f912018e50,0x6995f006d4f34c9,0xf3249d20a011650,0x6493a3e4ba02a94,0x92749181451ee9e,0x414e500a83dca0c,0xf91c0d8e506493a,0xb0474f3249d1f24,0x9419257c09b0f62,0x83249d246051423,0x4e8f93940aa0f72,0x291e090c5694192,0x991e2c92748])
def t82 : BT := .nd (blockTree b86) [7,31,31744,1015808,1083361,8659208,17318416,32573506,32641156] (blockTree b87)
def t83 : BT := .nd t81 [7,31,31744,1015808,1083361,2164802,6426756,8659208,32505856] t82
def t84 : BT := .nd t80 [7,31,31744,1015808,1082401,2165730,4591748,8659208,32505856] t83
def b88 : List Row := readPages 116 [] (limbs [0xf93e1a022038090,0xa92834caf9f24,0x552506995f3e4aa,0xdca0c9274919580,0x648f9394ba00a83,0xc4d0c927404da6e,0x9b99248cf9008a0,0x24f2830a9d0036,0x929c00d87b9ed92,0x9b99257c01b4a0c,0x64801b4a0d30027,0xb53d3701279ba1a,0xfa0a0116a200302,0x4e912048b28324a,0x181451ec1894192,0x4303dca0c92749,0x7cdc04607b06268,0x832e089e9200303,0x941bc024e3d8312,0x3cdd07b2400d87b,0x7041715a6e94009,0x48ae7394e30af3,0x148189a19257d3a,0x383134434c90136,0x4022715aa194009,0xa8410c0ac0c53d3,0xf9f263805415818,0x48cc902a92834ca,0x700541ee506493a,0xa9283249d20a6,0x116506993a3e4e0,0xa9283249d20a0,0xda506693a3e4e5,0x64801b4a0d32be0,0x92747e00459b9a6,0x6493a414022ca0c,0x9b808c4d0006250,0x6f0013d24006056,0x2ca0c928400da50,0x516506993a48c02,0x38ad3434cc92740,0xc9e601526884c01,0x3d002a4a0d32be7,0x180459419257cf9,0x3e402a4a0c92749,0xd0045941a657cf9,0x414022ca0d32be7,0xdb24009e506153a,0xda506494e006d3,0x698013cdcc92be0,0x834cafa18011650,0x941a64e921008b2,0xb4a0cd274918045,0x90036941a657c01,0x9b9a6044d3734cc,0x32be9800453f4fa,0x6995f4dc0a2ca0d,0x329c9d00450e250,0x941a657401b4a0d,0x4f28334af8036,0x4f370018941a6,0x8316c28036941c5,0x98027941a6004f2,0xa7a5062c01b4a10,0x4f3db4cc90036,0x8434cd00369ee13,0x30036a7a50004f2,0x9ee0f024f2838ed,0x4f28432009c7b,0xc4f728002794234,0x4f510018a7800,0x3d3d2c8027a7a54,0xf4c4009e9e98401,0x70027a7a68004f4,0xd8117a8800c53d3,0x9e9ea080138733,0xa7a92004f4f5060,0x8b4f4a0e28036,0x18045941a657d42,0x524022ca0d32bea,0x929c0116506995f,0x94213004f2834cc,0x2f2841ed30036,0x834cafabe011650,0xda5069963006d2,0x5a001b4a0d32c80,0x834cb58036941a6,0xda506996f006d2,0x5e401b4a0d32e60,0x834cbd0036941a6,0x2506497e006d2])
def b89 : List Row := readPages 116 [] (limbs [0xc93e1a022038090,0x312834cc92be7,0xa4800c4dc006268,0x834013ca0e28027,0x4f37426009e50,0x834ccb80369423f,0x5e5083d9a006d2,0x941a669801b4a00,0x6f0013ca0d50027,0x4f2838a009e50,0x3ca0e58027941ca,0x83c6009e5078401,0x98027941f2004f2,0x9e507f8013ca0f,0x94204004f284000,0x828013ca1028027,0x4f28416009e50,0x4f3700189420f,0x3ca109802794211,0x8434009e5085001,0x180279421d004f2,0x9e508a8013ca11,0x94230004f2845c0,0x8d8013ca1188027,0x4f28470009e50,0x3ca12080279423e,0x849c009e5092401,0xc4a0006250002f2,0x312c801895000,0x98c00c4c4006261,0x626e0031340018,0x90018a0c00c5040,0xc53e00629e00314,0x31538018a8800,0x22e7ecd0045ea8,0xca5351021794a6e,0xda50715bc006cb,0x94000bca107b8a0,0x8a9b4a1180126,0x800279ba1a69992,0x629e9b8013d452,0x9420f698022d440,0x314f4dc009ea2,0xb2972847c049aa2,0x10018a7a6e94001,0x10117a8a9e004f5,0x5526e98809331f5,0xa8810bd3d370026,0xd2467e01546297a,0x4980a28f7283249,0xd00451ee506493a,0x64801b4a0c92be9,0xb53d2801279421a,0x6493a4490502a82,0x92749080451ee50,0x6493a48c0a2ca0c,0xc0f73401181ee50,0x3d2400606f9b808,0xe01271ee5065c09,0x64942006c3dca0d,0x49db37324089a50,0x941924e935008b0,0xc4a0c929c9d0145,0xe2506495d026c1,0xc07128324af8136,0x70118148389a010,0x49c38a4808c0713,0x6f00938712834c0,0x8324b781360e250,0x941925e401b0712,0x4f28324c28036,0xb8732802179420f,0x9003615a9e02302,0x9ee0f004f2838ec])
def t85 : BT := .nd (blockTree b88) [7,31,31744,1082401,2164802,5214340,8659208,8659336,32505856] (blockTree b89)
def b90 : List Row := readPages 116 [] (limbs [0x293e1a022038090,0x4f28432c92748,0x2313400189421a,0x4f4900180e26e,0x3ca113002794220,0xa80270e2508b809,0x627b940013ca11,0x8118a8000c53c0,0x6038a8808c0ad5,0x15a9e950093d4a0,0x4e1c53d2c8127,0x3d3d310027a7a61,0x811815a9e9a009,0x49e9e9a80138ad5,0xa8808c0714f4dc0,0x4e1ccf6045c38,0xc53d490027a7a82,0xf4a0cb8136a9400,0xa7a5069809b0f74,0xb53d2837800d838,0x101454e92575c10,0x6c1c4a0c92bea,0xf4a0009e5086992,0x9419257d43008b4,0x2ca0c92bea48045,0x1153a4959252c11,0x2f2841ec929c0,0x8324b5abe011650,0x9e5069992006d2,0x9ba0f004f283fc0,0x8a8013ca1098027,0x4f28492009e50,0x3131001896650,0xbc0e984d0085e6e,0x3a5ad302169b800,0x801179420f004eb,0x495925a4112b612,0xd3d3732404d53a,0x551249b9a6044b4,0x83249d246868254,0x4e90f06683d8ad2,0x902544e9250e192,0xd8ad283249d2288,0x941a66493a028a3,0xa0ad28426049c56,0x941924e93248c0a,0x834cafa7401147b,0x1ee506497e026d2,0x38ad28334c90136,0x4011815a5069809,0x26c569b810c0ad3,0x7140938ad490118,0xb4a0f1812715a50,0x49c56941f3024e2,0x8480938ad2841a0,0xb4a109812715a50,0x7011815a6802302,0xb8127a4800c1373,0x9421f024e2b4a10,0x38ad28448049c56,0x1812715a508e009,0x69997026c2b4a12,0xb4a109812715a50,0x45e5083d9a006c2,0x6f1a6026c2bca00,0x3ca0e500271ee50,0x83fc009e5078401,0xb00279421a004f2,0x9e50924013ca11,0x629e0031414a00,0x941c56f009b54e0,0x28ad28426049c56,0xda506999257c02,0x94010bca107b4c0,0x7b4cc9004563529,0x45e6e940013cdd0,0xa9e6e004d34cdc0,0x434cc92be9d0254,0x9a213024e498ad3,0x2cd12834c00d893,0xe268869a66480a,0x24e1c543280127,0xc542046038a7a68,0x26886a13006c1])
def b91 : List Row := readPages 115 [] (limbs [0xd13e1a022038190,0xc0714f4d109b249,0x7b4c011438a8408,0x9a250006d4f4d10,0x4d50d3c009e9e,0x3324af8154a7a68,0x9400938713441ed,0xc8713403170e268,0x3ea79a00933721,0x2ddc9b231508316,0x9a689420f69802,0x9a250004d284920,0xb23350cdcc90334,0x48cba2a80b1de09,0x280541ee506493a,0xa9283249d20a7,0xda506995f4e8f9,0x57c022d3d2834c0,0x7b4c00da5069992,0x52d3694010bca10,0x83249d246828054,0x9419257d3a008b2,0x4f28434c90036,0x9274918054a7a50,0x94213004f2834cc,0x92747c9ca560063,0x4e8f93ac02a4a0c,0xd2467c815494192,0x4e80a28f7283249,0x900360e2506495f,0xa7a50024f28434c,0x7b249d246055056,0x15a50042e2b4a10,0xd2465d174058c57,0x2f80aa0f7283249,0x5507b941924e923,0xdca0c92749198e0,0x6493a48cc902a83,0xd1f26700541ee50,0x3e4e002a9283249,0x280541ee506493a,0x31283249d1f27,0x302b4dc046268,0x26d28378009e92,0x800271ee6e83d92,0x718579b810bcdd2,0xb4a0c9274828145,0x941924e923028a2,0x441ec927401147b,0x402179a250004f3,0x48cee02a94a8af3,0x981541ee506493a,0xa0f7283249d2467,0x9419257d053e402,0xdca0c9274890145,0x941924e921028a3,0x83249d24605147b,0x89c569b808c0f72,0x24e3d8472832e0,0x7b2404d87b941bc,0x9ba50024e3dcdd0,0x68ae1b4dc145c56,0x4e935008aaa1fa7,0x929c9d014594192,0x6495d026c1c4a0c,0x8324af81361ee50,0x49c389b808c0712,0x6f00938712834c0,0x8324b780360e250,0xe25064979026d2,0x38f728324c28136,0x802171ee5083c09,0x15a9e02302b8732,0x38ad2838ec90136,0x9c7b15a7b83c11,0x94219024f284300,0x23128434009c56,0x3ca11000270e26e,0x845c049e5089801,0x49e508d40138712,0xa7808c0ad3dca00,0xa8408c540006056,0x301c544046056,0x38ad4f4a8049ea5,0x49c560e29e96411,0x9880938ad4f4c20,0xb53d34012715a9e,0x15838a7a6e044e2,0x9ec18b871510118,0xf504049c5715839,0x15a9ea480938ad4,0xd8ad4f4a0cb8236,0xe29e941a6026c3,0x28ad4f4a0de0136,0xe2506495f5080a,0x2ca0c92bea18045,0xe2506495f5240a,0xdca107b24a70145,0x114570e650042e3,0x128324b9abe0])
def t86 : BT := .nd (blockTree b90) [7,31,31744,1082401,4329604,8659208,17318896,32505856,33523778] (blockTree b91)
def t87 : BT := .nd t85 [7,31,31744,1082401,2165730,4329604,8659208,17580560,32505856] t86
def b92 : List Row := readPages 116 [] (limbs [0xc9741a022038190,0x38f7283fcc92be7,0x980271ee6e83c09,0x1ee508a8093ca10,0x940013ca1270027,0x9b800c4c4006259,0xb35ac50af370317,0x85c7b9420f69809,0x5a4112b5cb7ca00,0x7b240515be55192,0x9b81138ad374350,0xb5440460560e29e,0xc5e6e9421a006c2,0x26d192fa1ccdc0,0x100180e29e9ba50,0x6f9549ba62044d5,0x42eaa3b7370216,0xcd44105c390e29e,0x9c410b2dcaa3141,0xa1fb3d02166f95e,0x6f9db9b997084aa,0xa4dcd30225d2f3a,0x76e6e8c4112beea,0x9274919f4055154,0x48d0504a83dca0c,0x5147b15a506493a,0xb07128324afa740,0x49c389421a64809,0x57c0228714f4a00,0xeca0045e5083d92,0x551fe9b992044a8,0x83249d246860154,0x6493a44812a0f72,0x803171ec569420f,0x48c0aa0ae2b0732,0x5147b941924e923,0x28f7283249d2480,0x1ee506493a4a00a,0xdca0c9274960145,0x941924e930028a3,0x83249d26405147b,0x6493a4d40a28f72,0x92749b01451ee50,0x4e937048a3dca0c,0xd01451ec3894192,0x26c3dca0c92749,0x181361ee5064942,0x52409b0f728324a,0x92be04d87b94192,0x6496b026c3dca0c,0x8324b681361ee50,0x941925cc09b0f72,0xdca0c92f204d87b,0x15a506497a046c3,0xb4a0c932404d87b,0x1ec5694197044e2,0x44e2b4a0d30127,0x501271ec56941bc,0x941e1024e2b4a0e,0x38ad283c6049c56,0xc012715a507c809,0x941fe024e2b4a0f,0x38ad28414049c56,0x49c7b15a5082c11,0x9b800c0ad2841e0,0x24e2b4a1088127,0x8428049c5694213,0x15a508680938ad2,0x24e2b4a10e8127,0x8446049c569421f,0x15a508980938ad2,0x24e2b4a1150127,0x846c049c5694231,0x15a509040938ad2,0x38f62b4a1230227,0x6012715a5092409,0x9424e024e2b4a12,0xc0ae2b4a0085c56,0xb4a804605694008,0x811815a5902302,0x4605698808c0ad3,0x15a6502302b4c60,0x9b808c0ad340118,0x2302b504046056,0xc0ad4f011815a92,0xb542046056a7c08,0x4011815aa702302,0x8d4fd9a010b8ad5,0x68ae2b099370517,0x3f456a8410bb14b,0xd8ad2841ecb8236,0x641700250182e3,0x1fc7c15c560e424,0x7b7804da6c56536,0x15a50042e2b4a10,0x28b28462009857,0x85c389ba5083d92,0x9040930d21ccdc0,0xe250])
def b93 : List Row := readPages 115 [] (limbs [0x19741a022038f70,0x589a1c801373249,0x6ab2abaa89b1fa7,0xa486f3b66c52deb,0x559286493a4a011,0xa3b737324980234,0x5526e649320668a,0x92be9d0054c75c2,0x83d92028b344a0c,0xf4d0049c38a8650,0x9a25086801b0714,0x26c1c4a1230126,0x81180e29e9a250,0xe2a1a780938715,0x44c1c871508217,0x982340e438a7a68,0x468aa31537324b,0x895c25f66e86992,0x44abeaa93746c0,0x40225551be9ba49,0x9b8112aa8edcdd3,0xc97c0d0d5462a7a,0x1e96df26d373247,0x6493a414e531c03,0xd1f272992018e50,0x348ce00c7283249,0xc8054941924e8f9,0x8b283249d20a7,0x98027941a66493a,0x6493a41402a4a10,0x18732801179420f,0x6493a414e539403,0x9274829d2015250,0x4e9053b80aa4a0c,0x29e401505694192,0x3cc02a4a0c92748,0xa0054941924e905,0xa9283249d1f27,0x116506493a3f0f9,0x4f283249d20a0,0x8324a10036941bc,0x941924e90d008b2,0x2ca0d3274918045,0x116506493a4c802,0x6d2834cafa740,0xd32404da506497e,0x941a6004e2b4a0c,0x78c013ca0e28027,0x4f283e6009e50,0x3ca10900279420d,0x842e009e5084c01,0x200279421f004f2,0x9e508e0013ca11,0x69997006d284860,0xdca107b3404da50,0x4d8570e650042e3,0x4e3dca0de34c0,0x3ca0f90027941ca,0xd00271ee507f809,0x1ee508d8093ca10,0x940013ca1270027,0xa9c00c53c006282,0x4f2838ade0036,0x3324af804594213,0x9420f69801b4a0d,0x648022b1d280117,0x29f401526e941a6,0x3f00aa4a0c92748,0x85c7b9420f6493a,0x41402a0ae1cca00,0x30045941924e905,0x430022ca0c92748,0xd21a0116506493a,0x4e923028b283249,0xd25001147b94192,0x4e930008b283249,0x927499004594192,0x6493a4d4022ca0c,0x83249d26c011650,0x941924e937048b2,0x92749d014515838,0x64942046c1c4a0c,0x928604d8560e250,0x64949046c1c4a0c,0x92be04d8560e250,0x6496b026c1c4a0c,0x8324b781360e250,0x941925cc01b0712,0xb07128324ba8136,0xd856941925e809,0x65c013ca0c93240,0x38712834c049e50,0x8394009e506f001,0x40027941e1004f2,0x9e507c8013ca0f,0x941fe024f283e60,0x24f28414009c38,0x841e009c7b9420b,0x9812794211004f2,0x1c4a10])
def t88 : BT := .nd (blockTree b92) [7,31,31744,1083361,3115074,8659208,32505856,32641156] (blockTree b93)
def b94 : List Row := readPages 116 [] (limbs [0x29ca1a022038090,0x4f28434c92748,0x3ca11000279421d,0x8448009e5088c01,0x9c389422a024f2,0x94236004f284620,0x920113ca1208027,0x8492049c7b0e250,0x9e5092c0138712,0xe650022f2849c0,0x462540031280018,0x626100301c4b20,0x4001898c00c4c40,0xc4dc04626a00313,0xc52400628200301,0x314f8018a7800,0xaa008c54e0062a0,0x6cb64d0045c38,0xcca0045e5083dbc,0x1004594231004c1,0x94028bca107b24a,0x89567509320e400,0x6a9f250c92be0,0xd24605525090592,0x24e2b4a0d33249,0x7b4c00d85694213,0xcd12a94008bca10,0xf2501c3249d2500,0x941a66493a02a89,0x44a10980360e268,0xcd02394248024d3,0x6a6c8dcd0c92be0,0x9b9924c8f906877,0x32be0512bc3b5be,0x64811a2df2849cd,0x282435524d9ba4c,0x326692c4ec92748,0x2c9e085a5092c01,0xa0a0f52411a2749,0x9a748603433c585,0x687812a879d050,0x3c423a0a0f4e90d,0x63249d246054d32,0x4e92806861c4a12,0x1c9334a42389192,0x32747c93e3986a0,0x6493a414022ca0d,0x92747c974015250,0x27c730d80394a0c,0x28045941a64e8f9,0x2e802a4a0c92748,0xc0072941924e8f9,0x834c9d1f24f8e61,0x941924e905008b2,0x83249d1f25d0054,0x27c731083a00e52,0x92740cda6e648f9,0xa83d8ac09cd0c,0xd16506495f3e49f,0xb027283249d2460,0x4e8f939402a0f62,0xc93e39806394192,0x6981134a0e2a747,0xd20a0115544da6e,0x3e4ba00a9283789,0x7324089a506f13a,0x3e49f04a6ef2a93,0xd0d674da506995f,0xf3b7373247c9740,0x6493a48c122674d,0x29ca094e6c59e50,0x92cea14a0c92748,0x4e8f927c500ec1b,0xd8c7b1582394192,0x83249d1f24f8e60,0x95818c0f62b0472,0x1cd00c607b15823,0x15a6e02303d8ac1,0x65c1938ad490118,0xd03271ec5608e50,0x44e3d8ac11ca0c,0xe032715823941a6,0x64e3d8ac11ca0d,0xcd87b15823941c0,0xd8ac11ca0c92840,0x8e5064943046c3,0x1ca0c92be08d87b,0x941925ac19b0f61,0x92e608d87b15823,0x64809b0f611ca0c,0x74a0089c7b9ba0f,0x526e062e2b0473,0x92747e034515c24,0x28a3d8ac11ca0c,0x51456941924e905,0x28f7283249d2460,0x8e6883d924e812,0xb047344a0089c56,0x9023052680a2e2,0xd1f255035415c56,0xa0f62b047283249,0x941924e8f92b01a,0xc97409507b15823,0xa0f62b4a0c92747,0x941924e8f939412,0xc93e3d83631ec56,0xd8ac11ca0c92747,0x4e8f93949f04c63,0xc83541581894192,0xb031283249d2467,0x6495f4e81228f62,0xd32408d83806250,0x9401938700c4a10,0x158380629e])
def b95 : List Row := readPages 115 [] (limbs [0xc93e1d822038480,0xc8300a4a0c92be7,0x6493a48c0aa0ae0,0xa4a00c5c569420f,0x3e4e504c62b8ac0,0x1ec389420f6493a,0xb8721c029280417,0x3e49f1cc3e02e42,0xf837208e506993a,0x83249d1f24f8e61,0x1000b90f62b0472,0x941a64e8f927c73,0xc93e398820dc823,0xd8ac11ca0c92747,0x3e49f1404206e43,0x1ec5608e506f13a,0x91f24f90e398063,0x9a1924e811b4dcc,0xd1f24f83541ec38,0xc0f62b047283789,0x4607b158239a018,0x941bf064e2b4dc0,0xe2840cd87b15823,0x26c3d8ac11ca0d,0xf823615a6e64949,0x46c3d84728378a,0x49c7b15a6e6f192,0x9841138f7374280,0xb4dc009c5608e6e,0x7b7804daa700313,0x9ba50044e3dcdd0,0xb84937021715823,0x941bc4e923028a2,0x4324a4a7409147b,0x6f192066c3d8473,0xa02271ec5608e68,0x9841138ac11cd10,0x3cd0089c5608e68,0x83dbc046c2b0475,0x44a0089c5608e68,0x8e68082e2b0473,0xc9540d505715824,0xd8ac11ca0de2747,0x6f13a3e4e504a83,0xf90e098c7b15a50,0xd84728324af9f24,0x941924e923028a3,0x92747c9ca09507b,0x27c1318f62b4a0c,0x62506f13a3e4e5,0xe274919f20d5056,0x48a3d8ac0c4a0d,0xe018941bc57d3a,0xc0314f4c2c90336,0xa7a506f019b0ac1,0xfa920914560e018,0x28a1c03128324a,0xcd818941925a15f,0xd8ac0c4a0de3240,0x1ec1894214044e3,0x2300c4c3280127,0x3c2ed30216062a7,0x89d676fdbc042cb,0x62e3d8312841e0,0x3022515c1906250,0x6f0112aa8fecdcd,0xd2460551546fa6e,0x46c3dca0c92929,0x49c7b15a506f192,0x9400938ad284280,0xb0ad53811815a61,0x781274a5d06f010,0x15a50042e2b4a10,0xa4d0de2740cd057,0x3e4e504c78bb7ca,0x15838941925253a,0xb07128378c90336,0xe2508501138f62,0xc07130ca0049c7b,0x7b7808d838a9c08,0x94018b8f61c4a10,0x49f2110c570e438,0x9cd01c0474141ea,0x3e49f1cc4800e47,0x989601ca506f13a,0x94a0de2747c93e3,0x4e8f927c5514003,0xc93e300063941bc,0x414022ca0d32747,0xc9740552506493a,0xc63dca0c92747,0x941bc4e8f92e89f,0x83789d20a7c8054,0x941bc6993a008b2,0x6f001b4a10a0027,0x94a1098027941c5,0x4e8f927c601541b,0x18c7b1582394192,0x83789d1f24f8e60,0x3e49f1cc6000e52,0xd20a0116506993a,0x3e4ba02a9283249,0x480721ee506493a,0x83789d1f24f8e63,0x3e49f1cc6a00e52,0xd20a0116506993a,0x3e4ba02a9283249,0x882521ee506493a,0xb390de2744f8e63,0x3e49f21c7300e49,0xd20a0116507153a,0x3e4ba02a9283789,0x700631ee506f13a,0x1ca0de2747c93e4,0x6993a3e49f26003,0x83249d20a011650,0x6493a3e4ba02a92,0xc9584f81631ee50,0xa80c4a0de2747,0x62506f13a3e4ba,0x158189b818c4d00,0xb4dcde32404d86f,0x1ee6e83dbc026c2,0x9b810bcdd280027,0xe27491804571857,0x6f1924e8122ca0d,0x7b7804d85606268,0xc4d10])
def t89 : BT := .nd (blockTree b94) [7,31,31872,1082401,2164802,5214340,8659208,17318416,32505856] (blockTree b95)
def t90 : BT := .nd t88 [7,31,31744,2065441,2165730,4329604,8659208,17333776,32505856] t89
def t91 : BT := .nd t87 [7,31,31744,1083361,2164802,5214340,8659208,8659944,32505856] t90
def t92 : BT := .nd t84 [7,31,31744,1049633,2165730,4329604,8659208] t91
def t93 : BT := .nd t77 [7,31,31744,32736,1082401,3115074,5214340,8659208,32505856] t92
def b96 : List Row := readPages 116 [] (limbs [0xd13e39822038680,0x98320c4d0de2745,0x31c02a3c28d8ae2,0x48054941bc4e905,0xa9283789d1f26,0x152506f13a3e4f4,0x2ca0de2747e1f20,0x62506f13a41402,0x114779b808c4d00,0x8b283789d21a0,0xd0145941bc4e932,0x6c2b4a0e2a929,0x330600da506f17e,0x941c064801b4a0d,0x66801b4a10b0027,0x3ca0e00027941bc,0xe34c00da5085001,0x701189a000c4a0d,0x70027a4800c0ef3,0x6250850013ca10,0x4da508e8013cdc0,0x4e2b4a0e03780,0x231340018941c5,0x3ca0f1802715a6e,0x83e6009e5079801,0x68027941f5004f2,0x9e50848013ca10,0x462680031284260,0x94217004e4dcdc0,0x890013ca10f8027,0x4f28470009e50,0xb4a12180279423c,0x136941c56fc01,0x94010b8f72841ee,0x8398e2803615c39,0x49c7b94201024f2,0x8c00138f7284280,0x38f728474049e50,0xc50800626194001,0xe34caf8045a9c00,0x941c56f001b4a0d,0xb4dcde34cc90045,0x300459b9c56f001,0x940013cdd07b78d,0x7140934dc005e6e,0x7d3f3701265be6e,0x9ba0f715bc008ab,0x9b800bcdd280027,0xa89b54f370126,0x552506f13a414fa,0xb4a0de3249d1f80,0x4d85694214024e2,0x42e3dca107b780,0x620a0550570e650,0x8a3dca0de2748,0x80045941bc4e923,0x4e8122ca0de2749,0xd8560e2506f149,0x60c01b4a0de2e60,0x4378c9013694192,0x49e508380138ad3,0x6f009b0ad344280,0x8428009c7b9a20f,0x8802794223004f2,0x6261940013ca11,0x40417a9c00c4d00,0xa9038ae298733,0x4da506f1a64e923,0x4e2b4a0e2b780,0x33249d015494213,0x6f011b07134378d,0x98127158389a1c5,0x6f1a6008a1c4d10,0xbcd12800279a20f,0xe014515c549a010,0x24e1c4d107b8ad,0xc4d00c5c389a250,0x84e0f006c8d8721,0xbcd12842600da68,0x402161c4399a010,0x3ea7042e9b2373,0x2a6c8dd4208591b,0x8950b936686fc11,0x4689b2373445e0,0x8d13646e686f15f,0x2a6c8dcd120b780,0xc213646a6e9a019,0xe2747c974550063,0x9a1bc4e821a4a0d,0xc5ec13ba4d])
def b97 : List Row := readPages 116 [] (limbs [0xc95839822038190,0xb0ad28428c92747,0xc5c7b9420f6f009,0x2c62b8720cca00,0x941bc4e8f931cba,0xe2747c9ca015023,0x4e90c3e40aa4a0d,0xd26001147b941bc,0x5253a048b283789,0x5813615838941bc,0x60c09b0ad28378b,0x732404d87b94192,0x851bc046c2b4a10,0x843a049c7b15a50,0x49e508c40138f72,0x98c00c0ad30ca00,0x6f192026b538018,0xa53f3702260e26e,0x83da631c121adca,0xc9ca018d8a87e6e,0x8b283789d20a7,0xe0036941bc6993a,0x94213004f2838ad,0xb237343789d0334,0x83d49414121dc69,0xd218090cf661a82,0x4867bcd3414269,0x5f915941a65ad30,0xe9f52834cb98234,0x9a24e6f13a04867,0x32e6b582434d91b,0x1e0229314964a0d,0x5511b9a1bc4e89f,0xc93e3f0162c5ee4,0x66b3cd3cc2a747,0x9c19b462a2a7992,0xc5434f3249d0244,0x48c9f2201294d88,0x28243465d06f13a,0x926ce83789d1f27,0x6493a4149f26012,0xd1f25d02434e925,0x27c03937caa3249,0x941bc4e8f9394ba,0x83789d2467c8054,0x941bc57d3a068b2,0x837800d84a0e013,0x6493a48c0aa53d2,0x7b7800d856941bc,0x15c4b94028bca10,0xc9ca018e9975d19,0x8b283789d20a7,0xe0036941bc6993a,0x94213004f2838ad,0xb237343789d0334,0x48d053e4031e0e9,0xfa740516506f13a,0x6f001b0a528378a,0x3274918054a7a50,0x715bc006d28378d,0x2a928426009e50,0x1be506f1a657d3a,0x6f009b4a10a0027,0x8426049c56941c5,0x869bc6980229272,0x6d4f4a0009e50,0x2b7801169e94214,0x94213006d4f4a0e,0xe34cc92be01529e,0x941c56f001b4a0d,0xbca107b78d30045,0x838a0499b794008,0x5be9f9400932df2,0x8b38b2d4f0216,0x800179420f715bc,0x85936a9e50024d2,0x69811a3489b53c0,0xe02349ea4ea7a6e,0x2c726a6d4f4dcd,0x941bc6493a48d05,0xb0ad28428049c56,0x45c7b9420f6f009,0x49f42b8961cca01,0x699924e92302c70,0x2b7808d838941bc,0x84c0938ac1c4a0e,0x7b78d300450e250,0x15c5494010bca10,0xc4a107b8ade0145,0x464390e250062e1,0x64d28427078036,0x859561c43994213,0xa9c10ba33454a00,0xcd152a03164640f,0x4da4d9a010b5c88,0x62c94d154f0216,0xf8225ae536a2aa1,0x8bc112a13454a0d,0xe2be08d119a2a50,0x6f011a231454a0d,0x802254668a94241,0x4d41a1a6c8ccdd2,0xc1d36466506f13a,0xaca1233789d0243,0x466a1940112a6cd,0xb237344c4089536,0x93536a7a68044a9,0x95749b49b508316,0x941bc4e9232a81a,0x297405cac03ae8a,0xb4a0de3249d1f27,0xe013694214004e2,0x94020b8f72841ed,0xc8243a645710c39,0x9aa92ed3f373247,0x941bc6493a48c0a,0x14f])
def t94 : BT := .nd (blockTree b96) [7,31,1015808,1082529,2164802,4329604,8659208,8682760,32505856] (blockTree b97)
def b98 : List Row := readPages 116 [] (limbs [0x92925d022038270,0x4a5352fb28434c,0x68a137293a3e4c7,0xd20a7c9ca01c963,0x6f001b4a0de3249,0xd0a72803179420f,0x699924e802a26c7,0x838ade0036941bc,0x3014594213004f2,0x82e3dca107b78d,0x5157515c5409250,0xb8f72841ee2b780,0x780364d82494010,0x94213044d284270,0x126d2802161c424,0xc59e24daa7042ef,0x62d9e3c4b3ca80,0xf8225ae536a2a68,0x8bc112d14f14a0d,0xe28410d1e24da50,0xa6799dd14f14a0d,0x78536941bc57c11,0x126d28482de0234,0x6f1924e90502a6f,0x1d3f2800264de50,0xa2a506f13a48c12,0x83789d260090d36,0x4e93506872326d2,0x90f0aa2936941bc,0xb3c528492de2740,0x789369a250064a9,0xe2747c9d20d4b08,0x6a59dbc4a6ca0d,0x78a506f13a4d4f9,0xe3249d0243adcfa,0xa9410b1f526d3d0,0xf434d303343ea4d,0x6f011a1f52b0714,0x182434d9b89424b,0x1cb5544c70d324a,0x6169ea0a0f5241a,0x9b24af8343b64f3,0x4699c9f554d3d0,0x894faa8a9e83da6,0x4a47d313284340,0x626508699252505,0x7b24a4a1a0948fa,0x48c12926478ca10,0x4d8fa941bc4e930,0xd4a0de2749a8343,0x6493a06875c26c7,0xc94f8ab023a7a13,0xa31275847284380,0x4d9199424e6f011,0x64a109b24af8343,0x6493a04a59bb027,0x205893ae5089a1c,0xd1f2550e61a0240,0xd01301032834c9,0x941a64e8f927c73,0x83249d1f25d0154,0x1cc340541408f72,0x11a506493a3e49f,0x34a0c928408d8bc,0x649424140229782,0xf8e61a02c020650,0x4f2b3249d1f24,0x2ca0d300279419a,0x1ee506493a3f00a,0xa4a0c9274828045,0x941924e8f92b00a,0x92747c97405507b,0x27c7b04c63dca0c,0x1ec23941924e8f9,0xd1f24f8e61d8372,0x8f62b047283249,0x3e49f1cc3405c04,0xc9740552506993a,0x1023dca0c92747,0x4e8f927c730d018,0xd1f25d0154941a6,0x780408f7283249,0x649424149f1cc34,0x32747c954015250,0x57cf927c121ca0d,0x734c08956f59da6,0x3e4aa0486b7aa93,0xd02344d9a46495f,0x3029b37d343249,0x5090527c730d01f,0xc95401503894192,0x80040ca0d32747,0x6993a3e49f1cc34,0x83249d20a011650,0x6493a3e4ba02a92,0x98681100811ee50,0xa4a0c92848293e3,0x941a64e8f92a802,0x832e9d1f25d0554,0x94e3d8ac1c0272,0x27c730d02708c04,0xd06801ca506493a,0x2ca0d32744f8e61,0x18e506493a2e802,0x83249d13e398840,0x4e8ba27c7300c72,0x32747c804594192,0x6493a414022ca0d,0x834cc9274011650,0x3003694213004f2,0x95250002f2841ed,0xb4a0c92747c9740,0x83d924e80228f62,0xe80b94a0005e50,0x941924e89f1cc42,0xf8e61a0480204a7,0x8b2834c9d1f24,0xd0154941924e905,0x8f7283249d1f25,0x3e49f1cc3409804,0x928400da5065d3a,0x4e8f92a802a4a0c,0xd06813808194192,0xca0c92744f8e61,0x4149f1cc340b004,0xc95401525064942,0xb4040ca0d32747,0x6993a3e49f1cc34,0x83249d20a011650,0x6493a3e4ba02a92,0x98681800811ee50,0xa4a0c92848293e3,0x941a64e8f92a802,0xc93e39868188081,0x414022ca0d32747,0xc9740552506493a,0x1023dca0c92747,0x5090527c730d034,0x94192])
def b99 : List Row := readPages 115 [] (limbs [0xf8e61a868038090,0x8b2834c9d1f24,0xd0154941924e905,0x9101283249d1f25,0x3e49f1cc420e803,0xf9f24f81549b992,0x3940aa17928324a,0x18c67941924e8f9,0x834c9d1f24f8a00,0x941924e905008b2,0x83249d1f25d0154,0x2e89f1cc0b19012,0xd02360ae6e648f9,0x8a40057343249,0x300279419a4e8f9,0x280279b800c4a0d,0x941a657c01b4a0e,0x6d3734cc90036,0x74a0009e6e83da6,0x515fe5be6e042f3,0x2901283249d1f80,0x462506493a41402,0x626e0030404d00,0x9e5065c013d240,0x941bc004f2834c0,0x50801b4a0df8027,0x327491804594192,0x699924e80a2ca0d,0xdcd109812716e68,0x15268941a6006c2,0x2ca0d32747c9540,0x552506493a41402,0x4a0c92747c9580,0x6493a3e4ba02a84,0x38b737011820250,0x9c8005a5065c11,0x941bc024f2834c0,0x2d2837e089c80,0x2026e83d92026c4,0x62e2dcdd280127,0x280457f96e1726e,0x48c0a2ca0c92748,0xd0145202506493a,0xa82dcd1283249,0x116506993a3e4e5,0x2c7283249d20a0,0x941924e9232e89f,0x9274829ca015080,0x57d3a3e402a4a0c,0xf4a0d30036941a6,0x941a66495f008b4,0x42f2841ed30036,0x1a0a0552185be50,0x8a404a0c92749,0x900369419257d3a,0xa7a50004f28434c,0x834cc9274918154,0x16e5084c0938b72,0x92747c9ca5d0063,0x4e9233e40aa4a0c,0xfa7405148094192,0x64801b07d28324a,0xdd3d2801279421a,0x6f9549b992064a2,0x7b249d24605531b,0x16e50062e2dca10,0x29f27280635605c,0x4e80a2ca0c92748,0x9802716e5069992,0x6493a41402a4a10,0x87f2802179420f,0xa0a134e8f90486a,0x7a748282433cd54,0x1100b91e2995050,0x941925090527c73,0x32747c95401503e,0x5090527c221ca0d,0x1cb54402040ad92,0x32747c93e3988c0,0x6493a414022ca0d,0x92747c974015250,0x4e90527c121ca0c,0x989201c93a49592,0xa4a0c92848293e3,0x941a64e8f92a802,0x832e9d1f25d0454,0xe4558b61f03b2,0x65d3a3e49f1cc4b,0xa4a0c928400da50,0x941924e8f92a802,0xd1f24f8a4280072,0x4e905008b2834c9,0xd1f25d015494192,0x1cc0b1911283249,0xfa50649424149f,0x834c9d1f2550054,0x4e8f92a89f00c72,0xd20a7c8254941a6,0x6c5b0572832e9,0xba7409165064942,0x44e5b0572834cc,0x280542d82b94213,0x42f2841ec92848,0xd1540d8d000b650,0x407d283249d1f25,0x4e9053e402a1784,0x33249d004594192,0xda5084c013ca0d,0x94000bca107b4c0,0xd1f24f8aa290372,0x19782d857283249,0x6993a3e49f1cc03,0x83249d20a011650,0x6493a3e4ba02a92,0xf8e633817220250,0x7d28324a120a4])
def t95 : BT := .nd (blockTree b98) [7,31744,31744,1015808,1082431,2164802,4329604,8659944,32505856] (blockTree b99)
def t96 : BT := .nd t94 [7,31,1083361,3115074,4329604,8659208,32505856,33522687] t95
def b100 : List Row := readPages 116 [] (limbs [0xf8e634068038090,0x8b2834c9d1f24,0xd0054941924e905,0x4a5283249d1f25,0x581a63e49f1cc6e,0xf3247c97408d16f,0x27c731cc0392dea,0x500549419250905,0xc72834c9d1f25,0x941974e90527c78,0xa928324a10036,0x116506993a3e4aa,0x2a9283249d20a0,0x825065d3a3e4ba,0x92848293e438063,0x4e8f92a802a4a0c,0x293e440253941a6,0x23080204c92848,0xd1f255004419e50,0x58c6794008c34c9,0x8324a120a4f9120,0x4e8f92a802a08d2,0xc93e458063941a6,0x414022ca0d32747,0xc9740552506493a,0xc6444a0c92747,0x941925090527c9f,0x834c9d1f2500054,0x648f92e8aa00a92,0x83349d1f201166e,0x70018941a6004f2,0xf8036941c5004f3,0x69992006d2834ca,0x3cdd07b4c00da6e,0x7cdc0c5e6e94001,0x4e8fc008b4c3d0b,0x927482804594192,0xda5065c013cd0c,0x4e80a2ca0c92840,0x980271ae6869992,0x9a25069801b4d10,0x8324a120a638054,0x6993a3e4c800a92,0x9284829ca015250,0x509053cc02a4a0c,0xd1f27a005494192,0x64942006d2832e9,0xba747e1f20d5250,0x6c5b09c15ca0c,0xd20a09165064942,0x44e5b057283289,0x403182d82b94197,0x6fc19396c270573,0xe03362d82b08e50,0xb16c27057283249,0x400189419250801,0x9001813a6e02313,0x3012794197004f4,0x941bc004e274a0d,0x5ca0cba74868345,0x64942066c5b0ee1,0x902452d8770ae50,0x296c15ca0cba749,0x18e506997b4e812,0x5ca0d33280cd8b6,0x941a8064e5b0ac1,0x8426089cb61582b,0x69997046c5b0572,0x5cd00c60b60ae50,0xae9202305b11e1,0xb13615ca0e28327,0x2d82b941e3044e5,0x396c15ca0f98227,0x89cb60ae5083411,0x44e5b057284240,0x403182d82b94213,0x85c19396c478573,0xf82272d89b0ae50,0x89011396c15ca10,0x8470089cb60ae50,0x94243044e5b0572,0x838adf83362d82b,0x84c11396c4d8572,0x92780114b60ae50,0x94213004f2834cc,0x22f2841ed30036,0x3286a100450d250,0x941a652401b4a0d,0x6d2834caf8036,0x32e600da506996b,0x941925f809b4a0d,0x3cdcd332400d86b,0x9802723e5083409,0xda50908013cdd0,0x84c013cdd07b4c0,0x4f28454009e50,0xc4b328002794231,0x2f5400189b800,0x834ccbabe05166e,0x9421169801b16d2,0xb4dcd332ec90045,0xb80459ba1169801,0x940013cdd07b4cc,0x8b34cdc045e6e,0x9ba1183da6])
def b101 : List Row := readPages 116 [] (limbs [0xc93e39868038180,0x42ce5cdd08b4c7,0x7d50045d6f5ea6e,0xb496f5eaa2062cc,0x2a6cb7cdce28225,0xb517a5be6e78c19,0xa2f49b4dd180225,0x94192509053e802,0xa3ff4141ea18135,0x9420f649423f002,0x4150500a9280017,0x120c01165064942,0x5090c008b28324a,0x928486814594192,0x50923008a3bca0c,0x928494004594192,0x649424c0022ca0c,0x8324a1264011650,0x941925cd42028b2,0xb4a0c92e800d877,0xd0136941925d801,0x64810b0d728324b,0x3ca0c9002740a06,0x8378009e5065c01,0x8027941ca004f2,0x9e507c8013ca0f,0x9420a024f283e60,0x391f28416049c9b,0xc4d000625083c01,0x3ca1088027a4800,0x8434009e5085001,0x180279421d004f2,0x49e50890013ca11,0x8d8013937284620,0x191728480089e50,0x7012794241004e5,0x6250002e4dca12,0x801895000c4a00,0x180182fe6202313,0xc4d400626800313,0x31490018a0800,0xa9c00c53e00629e,0xbad82984b340317,0x153c105e6da4808,0x65c01b40a9fa068,0xb2852801179420f,0x800179420f6f001,0x859027a1e1042d2,0x94000ba7c814620,0x2a049f324b18225,0x85d029fe4064811,0x65c11a204804a00,0x634d90b9a241,0xa4a0c92747c9745,0x941924e8f92ec0a,0x9274829f201501d,0x699924e8022ca0c,0x6d28426009e50,0x1ca0005e5083da6,0x6993a3e4aa2a803,0x92747c974055250,0xfa6804305e4a0c,0x65c113d240060bc,0x8378089cbc0fa50,0x83d92026c5e0312,0xbcdd2800272226e,0x728941901a9b828,0x32747c97c0151e8,0x4e8f931c02a4a0d,0xd1f2640054941a6,0x3e4c902a92834c9,0x280541be506493a,0xa92834c9d1f27,0x152506993a3e4e9,0xa4a0d32747c9e60,0x941924e8f93d002,0x834c9d1f27c8054,0x941a64e8fa008b2,0x2ca0c92747e0045,0x62506493a41402,0x9e5065c013cd00,0x941bc004f2834c0,0x8b28324a10036,0x68145941a64e90c,0x8a3bca0c92748,0x80045941a64e923,0x4c4022ca0d32749,0xd2640116506993a,0x4e937008b283249,0x32749d0045941a6,0x941a650801b4a0d])
def t97 : BT := .nd (blockTree b100) [7,31744,1015808,1082401,2164802,8659944,17318431,32505856,32641156] (blockTree b101)
def b102 : List Row := readPages 116 [] (limbs [0xc95439868038090,0x26d2834ca4a747,0x5803610a506995f,0x6996c006d2834cb,0xb4a0d32e600da50,0xd863941a65e809,0x64801b4a0c92fc0,0xc4a0d300279419a,0xdca0e281279a000,0x98027941e3004e4,0x9e50834013ca0f,0x94213004f284240,0x94217024f340018,0x4f2843e009c9b,0x3ca11c002794224,0x332e00da5090c01,0xda5084c013ca0d,0x94000bca107b340,0x4f2834cd30036,0x3ca0de0027941aa,0x5002726e5071409,0x9e5072c013ca0e,0x941e2004f283c20,0x790013ca0f18027,0x4f283e4009e50,0x24a0ff0127941f3,0x9c8494200024e4,0x9420b004f284140,0x844013ca1078027,0x4f28426009e50,0x3ca10d002794214,0x843c009e5087401,0x5002794223004f2,0x9e508c0013ca11,0x94236004f284620,0x904013ca11c0027,0x390928492049e50,0x849c009e5093401,0xc4a0006250002f2,0x312c801895000,0x98c00c4c4006261,0x62680031320018,0x18018a0800c4dc0,0xc53c00629200314,0x31538018a7c00,0xba8c7ecd0085ea8,0xf0317948f49b810,0x6f009b3aacb1f14,0x8426009c9b941c5,0x45e5083dc5006d2,0x94230004c3c4a00,0xb4a0d3324af8045,0x803179420f69801,0x648022b2cc731b2,0x7b4c01166e941a6,0x94241004d374a10,0x3e802a4dd280026,0xe0054941924e905,0x2f2841ec92747,0x92748620a015250,0x6493a48c022ca0c,0x8324a1274011650,0xda5064973006d2,0x7c8013ca0cbb240,0x4f3441e009e50,0x3ca111802794211,0xa4a0009e5093801,0xbd4e00626800312,0xb80364c0539a010,0x11650002f2841ec,0x22f2841ec92840,0x33249d00544ca50,0x9a250004f3441ed,0xb4d2770e3340317,0x9a21383c01])
def b103 : List Row := readPages 115 [] (limbs [0xd15439868038180,0x42c38cd109b249,0x7d4e0c5d363ba68,0x3baa1042caa1dc0,0x69dd3432e089536,0x9a25083da6008b2,0x9400134a1248026,0x749b34378089668,0x4d91b9a1e1044a7,0xc3d0774d0f10325,0x4d8ee9a231044b7,0xb1dd34324af8234,0x3ba689059204689,0xd20a7c9ca058d36,0x50801b0572832e9,0x332e9d014594192,0x94213024e15ca0d,0x7af53734c0c942b,0x6494241419a5a2b,0x841e009d028182b,0x7ac430fe50082f2,0x43249d1d2090dec,0x4e8f904a69b1dd3,0xcd01d0325093197,0xbadcb7cdcf1b240,0x5b9369ba4c044b6,0x7b37373c2d30234,0x8b97a9b9e3064ab,0xd2df3749c0896da,0x83d9250cfa02a6b,0x92848282439ce63,0x89020b205033c2c,0x70216bd93380c1d,0x40250022e9f20b2,0xb202f44c7078225,0xc02523da69a0810,0x12a8c92848293e3,0x46e686495f04688,0x43249d1540d0d36,0x394121e2eaa1dd3,0x9493e4a1924e905,0x74dcd31f24f90e0,0x6494241411a2a91,0x9274550243409fe,0x2201291dd26cd0c,0x5bd676995f3e49f,0x3fcc9284828234,0x5090527c8904a48,0x513e01c90081192,0xb4a0d32be9d1f25,0xf8045a7a5069801,0x69801b4a0d3324a,0x78c12804179420f,0x48d0500a94e3c8b,0xc9ca018e506493a,0x28b28324a120a7,0xc94b6941a665d3a,0xa5c4b7c5d3734c0,0x9420f6494241402,0x2a001f861280617,0x414f906c74d5328,0x11833941974e923,0x2ca0c928400d8b2,0x2229e941974e812,0x8324afa840914b2,0x86992006c590672,0x6a94f4a0009e50,0xce50699974e923,0x9ca10983272c888,0x65d3a02a8591101,0x802272ca50869a6,0x84c11b1644453d2,0x101542c888a7a50,0x39372834cc92bea,0x7b4c00da5084c01,0x5ec7894010bca10,0x834ccbb24af8154,0x9421169801b1652,0x94a107b4ccb8145,0x224881c650082e5,0x842307b4c0115b9,0x8021694211004d2,0x63aa8022ebcadf2,0x42cb3d41308216,0xd3c08596fa066e,0x5be81a8818b2df4,0xb2df2838a0896d3,0x5e56f941e3064a9,0xca6d284600896d4,0x5e6506996f0668b,0x847cd30234b896f,0xa8a50064ab7a972,0x74c40896d55bd79,0xa7a6e044ab7aa93,0x7c5d5103165be2e,0x729433e8029daab,0x12468282439420f,0x83c013aba9f324a,0xd0960d4a00c5e50,0x56d925092806687,0x5324a10234ba13e,0x86a0f006c80408e,0x42d4f4a0009e50,0xdca00c5d3e4161a,0x7fa50042d192047,0xba04804c4085d00,0xa1e814006da7828,0xb200b3ca8085aad,0x102164021898410,0x4ea68042c8140d3,0xb274b5cd408596a,0x85b1f401fea0818,0x728112a74805240,0x141e08953a4020f,0x9d2014])
def t98 : BT := .nd (blockTree b102) [7,31744,1015808,1082431,4329604,8659208,17318896,32505856,32573506] (blockTree b103)
def t99 : BT := .nd t97 [7,31744,1015808,1082431,2164802,4329604,4330468,8659944,32505856] t98
def t100 : BT := .nd t96 [7,31744,524288,1015808,1082431,2164802,4329604,8659944,32505856] t99
def b104 : List Row := readPages 116 [] (limbs [0x620a4f868038370,0xa63a8027528324b,0x4022d9424064811,0x1a009d4e3280225,0x4666e9519248c12,0x4ca120b2e08d136,0x394ba2a80b926c8,0x550bc941924e8f9,0xb4a0c9274919f20,0x9421a6493a028a5,0xa91f4f4a0049cb6,0x785629419257c19,0xf2a9373240895e4,0x9a1924e8be0686d,0xc9ca018f1d4d9be,0x8b283249d20a7,0x98027941a66493a,0xa62506981134a10,0x83249d20a05129c,0x9a1924e811a5352,0x927474834346e4d,0xc7839dd26cd0c,0x941924e923414f9,0x94a0c92be9d0145,0x9e5086992006c2,0x4e92300a94f4a00,0x8426009e5069992,0x6999257d3a04a92,0x8426049c9b24e50,0x9420f69801b1272,0xd8f038053280617,0x69992008b29314b,0xb53d2800279421a,0x800279421a84c01,0x9420f698022d3d2,0x22f314a0009a9e,0x3324af80549429e,0x1c650082f2841ed,0x3ca00499b96ddb4,0x69136a7810b01f5,0xb0f32841ed30135,0x3e8551342a94078,0x5e56f52d36420fd,0x18ead861af64d8a,0x841ec927491a0a0,0x927408d250002f2,0x698112a74df4d0c,0x928408d1543c250,0x48c1219e2ff4a0c,0x89536936686493a,0x46875d152832e0,0x90d363aa506495f,0xf2a934426c92740,0x4d8ee9a21a044ad,0x29dcdf4d12c8225,0x895363ba6898811,0x42c98b7d354d00,0x6d420c5a4d4da9e,0x752a7042d77a6d2,0x44d10d32414cd54,0x6a57e5f09ac987,0x6f25065d3a3e4be,0x29f2728272d2d36,0x906728324a12748,0x9e5065d92006c2,0x64942008b284220,0xd0072804179420f,0x6493a00a8b62247,0x8426009e5069997,0x5165084e11006d2,0xb92f2841ed332e0,0x510891403a94018,0xb01f53ca0c92840,0x8973c59df295018,0x468f93432832e0,0x14e815be506995f,0x4ca107b24a120a1,0x940d8b44c828da3,0xb82a0980501003,0x414721b85113432,0x59d424c910400f1,0x91a3a8b2238616b,0xc9d20d4aada1e81,0xdaa8f6ca0c92847,0x4da506495f04699,0x14229d1f209496f,0x57c1219e726d3d4,0xcd16f626506996b,0x8adec4ca0d32de0,0x9a650785a604696,0xcb59283c60c959a,0x62650844112db4b,0xcadf284460894fa,0x5e56f9424e044ab,0x7b24a1250828352,0x4c0121a66ad8b70,0xd0d323ea5064942,0x91f528324a12640,0x83d92508121de69,0xd5040c58f186261,0x1221a0e2b8fa647,0xbf6f6c2e034ccf5,0x44a9a1f5280216,0x702253c5fe94236,0x83c292274804a12,0xc7dfe4c8f105682,0x94a107b24a50243,0x1cc420d41409e29,0x17e506493a3e49f,0xc93e3988609c87b,0x90f62fca0c92747,0x4e8f92e89f1cc0b,0x29f201507b94192,0x4e80a2ca0c92748,0x9802715a5069992,0x9420f69809b4a10,0x41402a4a0005c7b,0x800179420f6493a,0x6493a3e4ba00c72,0x7032800179420f,0x4e8f927c501083a,0xd8cbc1ec4694192,0x83249d1f24f8e60,0x9a018c1783d88d2,0x35240460bc1ec46,0x1ec4694197064e2,0xf88d28378109cbc,0x941bf064e5e0f62,0xbc1ec46])
def b105 : List Row := readPages 116 [] (limbs [0xf8e621074038290,0xe0f728324af9f24,0x1ee6e83d92026c5,0x22e2b4dd280127,0xd1f255015415e6e,0x39412a0f7283249,0x1ec46941924e8f9,0x92747c9ca4f8163,0x48cf906a85e4a0c,0x2d87b13a506493a,0xb4a10d3249d0145,0x23c56a7a50064e5,0x841ec92be0914b6,0x15e50062e5b0f72,0xf4dcc902252408f,0x4e8f93940b1aa8d,0x804171ee5083d92,0x686480ae220732,0x9a423a0a0f4e8f9,0xc93e438e601c8f3,0x414022ca0d32747,0xc9740552506493a,0x2c63dca0c92747,0x941bc4e8f92e89f,0xe274829f2015018,0x6993a430022ca0d,0x83249d21a011650,0x941c56493a008b2,0x69801b4a10b8027,0x3ca0e28027941bc,0xca0009e5085001,0x2b7804daa800313,0x94213004e4dca0e,0xb8f72841ee28136,0x281541e03994010,0x28f7283249d2188,0x116506493a43402,0x4f28378c92740,0xc4c328002794214,0x841ede0036aa000,0xd02340e650022f2,0x44b26a173432e9,0xd016346d369a1bc,0xdca0c9274861f25,0x941bc6493a008a3,0x24e2b4a10a0127,0xb55000605698650,0x45c7b9420f6f009,0x27c7804a41cca00,0x8d128551924e905,0x9236aa4d0c92740,0x985924e90527c12,0xba749182434953a,0x6f0112c8484ca0c,0xc9740949194da50,0x2b7d104c2c92747,0xce9da6fa5065c19,0x83789d1f2728252,0x4e8f904a4eca6d2,0x948fa5526184d92,0x94c307b249d20a0,0x6493a4301291e29,0x68252550fa94213,0x91e32841ec92748,0x4e89f1e07306c29,0x94ae34d91b9a1bc,0xd4dcd31f24f90e0,0x6494241411a2deb,0x927455024340a06,0x27c0b926c774d0c,0x941bc4e8f92e8aa,0xe274829f20150bc,0x6f1a64e8022ca0d,0x26d28428009e50,0x9802726e50715bc,0x9a1bc4e819a4a10,0x29f2098ef846d36,0x903128378a12748,0x62506f197046c5,0x903128428089cb2,0x62506fdbc046c5,0x903128422089cb2,0x715bf6493a04a85,0xbc2a00d8b206250,0x6f1a665c122ca10,0x8428009cb206250,0x6250715bc066d2,0xc4a10982272c893,0x9421484c01b1640,0x29272842f0a0136,0x6250715bf6f01a,0xc4a10982272c893,0x9421384401b1640,0xc4a107b8adf8345,0x6250102e5912e0,0x224881c0500901a,0xdcdcde34c08d091,0x5ea6e714112adec,0xecf52846e08962e,0x9398f9ba54044a7,0xa2f4b7d3f370225,0x4d96f9b9c56f011,0x43369b4dd2a0325,0x66d36a9e6e044b8,0x6d24c92867d0243,0x64942414029cb14,0x53f280226941bc,0x40aaba7c10b2048,0x92747c974550172,0x85001396d28378c,0x4a107b7808da50,0xfc3994038b96c4,0x54de175c992408f,0xbca0de34c9d1f20,0x80026941c5004cd,0x9e6506a8112d3f2,0x4378c9274090d36,0xa7e68044a7726d3,0xba747c84524d8ee,0xc9f54f8274f426c,0x624139421c064b9,0xfa])
def t101 : BT := .nd (blockTree b104) [7,31775,32736,1015808,1082401,2164802,4329631,8659208,32505856] (blockTree b105)
def b106 : List Row := readPages 116 [] (limbs [0xba747c8e6038270,0x4689b1f528472c,0x90cfa9ea508ddaa,0xb55131c22c92860,0xa0a508454904868,0x8b4caf83433ea68,0x4a5939f4c4ca10,0xa9a6383d9250cfa,0xd1f24f8f0098658,0x44b3d45d4f34c9,0xf82348b936a79bc,0x44b14b1d2834ca,0x5025266936941bc,0xa4f52834c9d1f25,0x6f13a3e4e506a4a,0xc8252b8de04da50,0xd45d4f426c92747,0x3ea2e9421c044a7,0x70714f41ed30334,0x8e6508681129f51,0x8426c92be090cfa,0x83da60468bf9f52,0x513e0d857f3ea50,0xca6d283789d2465,0x65d3a3e41295f08,0xe02344da2fa7a61,0x4872526d4f4a8d,0x6696f941bc6995f,0x2d02bcca0e28225,0x8596f5e66194011,0x6f011a2f2b7d3e0,0x803254d96f941c5,0x42ccd2de1f4b32,0x19f409499a4daa7,0x94af31ca10d324a,0x986506494241412,0x4bf4f821640204,0x4e8f9394aa04c28,0xc825276536941bc,0x6a6d4f4c2c92747,0x4e8f93a4e506c32,0x94b0a76136941bc,0xb4a0de32e9d1f20,0x941bf6f011a3e49,0xb4a108822576536,0x4da54940192bc49,0xc26d538216c21e2,0x6995f430f904c2e,0xd02525bd7b9420f,0xd49b4f4c308b249,0x8ba508721b04687,0x8434d332e090cfa,0x9860f04687d4612,0x92920948fa8929e,0x19f526d3d28422c,0x8929e9420f65c1a,0x7b4caf8252b64fa,0x1407d55b30ca10,0x1cc340641100008,0xf82559b9923e49f,0xd87d28324af9f24,0x6493a3e4e502aa6,0xc93e39826420250,0x99b635ca0de2747,0x4e8f927c730d003,0x9274828046941a6,0x4e8f92e80aaca0c,0x88020244ab94192,0x91f24f8e61a0320,0x9a1924e821bcdcc,0xf805529c7b15813,0x88d28324af9f24,0xe013941924e923,0xd1f272805529c7b,0x27c7300c9283249,0xa0073941bc4e8f9,0x834c9d1f24f8e61,0x941924e905008d2,0x83249d1f25d0055,0x27c730d01909052,0xe013941974e8f9,0x8324a1043729c7b,0xaaa538f61c0472,0x4e506493a3e4aa,0x1009129c7b0e023,0xc93e398680c8220,0x6493a086f373247,0x154cc29c7b04e68,0x34a0c92be7c93e0,0x4e506493a48c2a,0x28055330a71ec56,0xc9283249d1f27,0x941bc4e8f927c73,0xd1f24f8e61a0073,0x4e905008d2834c9,0xd1f25d005594192,0xd0140d05283249,0x941924e8f927c73,0x36ca71ec6b0e018,0xf8e61a0440c8182,0xae60c4a0c92744,0x6493a3e49f14034,0x29c7b0e02306250,0x92747c93e398464,0xc94e3d8700c4a0c,0xe0230601394430,0xc03134041929c7b,0x626e0832538f61,0xc5241064a71ec38,0x65041414e3d8700,0x1583808c1804e50,0x832e20a0cc29c7b,0xd8ac1c0460c0272,0x941a606506614e3,0x837810a07b0e018,0x106e538f61c0312,0x8c1804e506493c,0xdccc29c7b15838,0x183009ca0c92842,0xb998538f62b0701,0xe0189419257c19,0xc4dd07b2410dca7,0x94019414e3d8700,0x707181ec380626e,0xe0f61c8700c8313,0x6493a3e80a32de3,0x927482824606250,0x48c1230f60c4a0c,0xd18a7062506493a,0xd831283249d2600,0x649734e81a314e3,0x9033729c3806250,0x40f61c0313441ec,0x1ec380626894019,0xc8700c831340718,0x28042a8f83d8c01,0x6013941924e8f9,0x330a71ec560e023,0x83249d1f2550855,0xd8ac1c0460c0272,0x3e4ba06aa6614e3,0x29c7b062506493a,0x83249d1f2728355,0x1d433214e3d8312,0x4e506493a3e49f,0x190cc29c7b0e018,0x83249d1f27293e1,0x8aa538f6118312,0x62506493a48cf9,0xfa741118a71ec23,0x38ac1183128324a,0x625086992086e5,0xf4a010a07b15823,0x88c3d8ac118314,0x8c189420f6495f,0xc83128071829c7b,0xaade3e0f6120460,0x9420f6493a48c12,0xc8312805181ec18,0x3942320f83d8c00,0x625083d924e8f9,0xa71ec56])
def b107 : List Row := readPages 115 [] (limbs [0x986a0c8040408a0,0x9ca0c92747c93e3,0x38f62b070118300,0x3e49f1cc2399985,0x15823941bc6493a,0x1ca10a042829c7b,0x6f021b94e3d8ac1,0x29c7b158239420f,0xb8ac12047280718,0x6c3412de3e0f62,0x6493a3e49f1cc34,0x29c7b0e02306250,0xf8e6210680e08cc,0xd871283249d1f24,0x2e89f1cc13994e3,0x29c7b941924e8f9,0x83249d20a7c8055,0x941a66493a008d2,0x69809bca1098028,0xbca00860a79420f,0x6493a4140aaade2,0xb4a00860569420f,0x4e8f92e81b20ae2,0x29c7b15a5083d92,0xe0f62b8ad280518,0xd01900c1c8ade3,0x941924e8f927c73,0x88080244a71ec38,0x91f24f8e61a0320,0x9a1924e819bcdcc,0xc93e0154a71ec13,0x48c2234a0c92be7,0x29c7b04e506493a,0x92747c9ca0154cc,0x3e49f1cc0324a0c,0x986801ce506f13a,0x34a0d32747c93e3,0x156506493a41402,0x14a0c92747c9740,0x3e49f1cc340641c,0x29c7b0e25065d3a,0xc04728324a10537,0x2a822a998538f61,0xe023941924e8f9,0xa03203039129c7b,0x83249d1f24f8e61,0x2004894e3d8712,0x3e49f1cc3406411,0x43249d03379b992,0x27c02a94e3d8273,0x183469419257cf9,0x38f609ca0c92749,0x6493a3e4e500aa5,0xd1f24f8e6019250,0x1cc3400e7283789,0x11a506993a3e49f,0xab283249d20a0,0x60a506493a3e4ba,0xd1f24f8e61a0321,0xd8700c0272832e9,0x9419250819b94e3,0xc9541154a71ec38,0xd87009ca0c92747,0xd01902824894e3,0x941924e8f927c73,0x5839129c7b0e018,0xd1f24f8e61a0320,0x894e3d871283249,0x1cc340641103004,0xd03379b9923e49f,0xa94e3d827343249,0x9419257cf927c02,0x9ca0c9274918446,0x39402a998538f60,0x98064941924e8f9,0x9ca0de2747c93e3,0x4e8f927c730d003,0x9274828046941a6,0x4e8f92e802aca0c,0x98680c858294192,0x9ca0cba747c93e3,0xa6e538f61c0300,0x1ec3808e5064942,0xd1f2550555330a7,0xd87011827283249,0xd01903424894e3,0x941924e8f927c73,0x7039129c7b0e018,0xd1f24f8e61a0320,0x894e3d871283249,0x27c730d01903c1c,0x1ec38941924e8f9,0x98680c8200e44a7,0xc4a0c92747c93e3,0x44110122538f61,0x648f927c730d019,0x8cd0c927410de6e,0x27c02a94e3d8240,0x184469419257cf9,0xd82408ca0c92749,0x4e8f939402a94e3,0xc93e39806494192,0xd0039ca0de2747,0x941a64e8f927c73,0xaca0c9274828046,0x941924e8f92e802,0xf8e61a03c0c8082,0x27c12acdcc91f24,0x36c389419257cf9,0x83249d1f2728155,0x3e49f1cc1320f72,0x5ccdb1ae506f13a,0x91f24f8e61a03e0,0x3e49f06aa0c4dcc,0x36c38062506495f,0x83249d1f2728355,0x1cc2b20f6318312,0x62506f13a3e49f,0x3835536c6b18c38,0x38c7283249d1f26,0x1cc340880b99b65,0xcdc189b9923e49f,0xb0660c4d0c92741,0x4aa6a964539102,0x62506495f3e49f,0x83249d2461d1838,0x914e440c6198312,0x4e8f939412a9aa5,0x981641ec1894192,0xc4a0de2747c93e3,0x941924e90c088c0,0x184732207b0e018,0x83249d13e398681,0x2e66a94e3d8ad2,0x648f927c730d02c,0xf9f24f83550626e,0xa9b61c03128324a,0x941924e8f939412,0xc93e3983641ec18,0xd8d60c4a0de2747,0x3e49f1cc2f0ae66,0x1ec6b0e2506493a,0x986818017336ca7,0xa831373247c93e3,0x9419257cf927c1a,0xc9ca0954db0e018,0x20f60c4a0c92747,0x6f13a3e49f1cc1b,0x9857336c6b06250,0x83249d1f24f8e61,0x99b6538f6358712,0x3e49f1cc340d00b,0xc93e0d54189b992,0xd8700c4a0c92be7,0x6493a3e4e504aa6,0x987405907b06250,0xb847373247c93e3,0x9c239a1924e839,0x954b629c7b15835,0x1ca0c92be7c93e0,0x6493a48c3a30701,0x1ec380d42708e50,0xd1f27282552d8a7,0x2c83d847283249,0x9b9923e49f1cc44,0x92be7c93e0d5423,0x6aa6d87011ca0c,0x8e506493a3e4e5,0xf8e62480641ec6b,0x4e829bcdcc91f24,0x29c8f1584e9a192,0x92be7c93e0554d6,0x4e923088c1c4a0c,0x358a723c6b94192,0x83249d1f2728155,0x27c731302320f72,0x29c7b15a506493a,0xc93e398a00590d6,0x47373247])
def t102 : BT := .nd (blockTree b106) [8,2,992,31744,2065441,2164802,4329604,8659208,32505856] (blockTree b107)
def t103 : BT := .nd t101 [7,1015808,2164802,4329604,8659231,25977848,32505856] t102
def b108 : List Row := readPages 116 [] (limbs [0x80680c8220405a0,0xc4a0c92747c93e2,0xa326d94e3d8d61,0x36ca71ec6b0e268,0xd8d61c0473d8619,0x1ae9204326d94e3,0x58712832e14a07b,0x6f03141b6538f63,0x29c7b1ac3806250,0xd8712839408a0db,0x1ac38941e10a503,0x928414dcdb29c7b,0xd94e3d8d61c4a0c,0x8e506494e0a6e6,0xf843736ca71ec38,0xd94e1c04728324a,0x29e6e83d92026e6,0xc0f61c4dd280228,0x10039090199b838,0xc9540d55542bc7c,0x38f61c4a0c92747,0x6493a3e4ce0caa5,0x29c7b1ac3808e50,0x92747c9ca1154db,0x214e3d8d611ca0c,0x6493a3e49f18c2b,0x36ca71ec6b0e250,0x92747c93e320464,0x214e3d8d61c4a0c,0x6493a3e49f1982b,0x36ca71ec6b0e250,0x91f24f8e6338164,0x3e49f06aa11cdcc,0x36c3808e506495f,0x83249d1f2728355,0x1ac2b20f6358472,0xe2506493a3e49f,0x6046436ca71ec6b,0xc4a0c92747c93e3,0x1b812a14e3d8d61,0x58554648f927c73,0x3e49f046b370019,0xf8e41591547f992,0x5871283249d1f24,0x1cc0321b6538f63,0x1566e648f927c73,0xbcdcc91f24f8f00,0x1483c9a1924e831,0x3815529c971ec56,0xa831373247c93e4,0x9b9923e49f22002,0x73247c93e448255,0x4e8f9048c2b0713,0x785551ec6b98d92,0x5871283249d1f24,0x2442aa9b6538f63,0x1ac38941924e8f9,0xc9360d54db29c7b,0x38f61c4a0c92747,0x648f927c9f02aa5,0x91f25501460e26e,0x6493a0c6e2b4dcc,0x1ec77168560e268,0x73247c98e0918a7,0x3e4e5028c2b0713,0xc9e60118389b992,0x6493a0a6f373247,0x36ca727c6b0e268,0xc4a0c92747a8546,0xa8c6d94e3d8d61,0x1ac38941924e8f8,0xc9f20118db29c7b,0x648fa006f373247,0xbcdcc920a00de6e,0xdc189b99243009,0x4c009bcdcc92460,0xd27404dc389b992,0x941850a503dd04b,0x4a0db29c7b1ac38,0x38f635871283141,0xe2506402941b65,0x9052836ca71ec6b,0xd94e3d8d61c39ac,0x1ec6b0e2080a326,0x58711e851936ca7,0x94028c9b6538f63,0x464db29c7b1ac38,0xd94e3d8d61c4a21,0x8647b1ae5204326,0x96828c8f635ca60,0x464db29c7b1ac38,0xd94e3d8d61c4b61,0x1ec6b0e26008326,0xd8d61c4cc1464a7,0xe2680a326d94e3,0xd031936ca71ec6b,0x9ec28c9083d8d73,0x464db29c7b1ac38,0xd94e3d8d61c5221,0x8647b1ae9204326,0x64c2940f635d260,0x36ca71ec6b0e250,0xd8d61c4a0ca0528,0x941950a506d94e3,0x4a0db29c7b1ac38,0x38f6358712832c1,0xe25065c2941b65,0x4061936ca71ec6b,0xd94e3d8d62b0713,0x1ec38941aa04506,0xd8d61c4a0d58528,0x941ad0a506d94e3,0x4a0db29c7b1ac38,0x38f6358712836c1,0x62506f03141b65,0xc64db29c7b1ac38,0xd8d6318700c4d01,0x941bf0a506d94e3,0x4a0db29c7b1ac38,0x38f635871283ae1,0x941924ec29b9b65,0x4dcdb29c7b1ac38,0xd8d61c4a0c92781,0x6493e0a6e6d94e3,0x36ca71ec6b0e250,0x5871283249f8537,0x50829b9b6538f63,0x29c7b1ac3894192,0x58ac1c4d01864db,0x9b818c9b6538f63,0x5d240864841ec6b,0xe25065c2940f63,0x3032836ca71ec6b,0xa50538f61c4a0d,0x29c7b1ac38941bc,0x5cdcc928604dcdb,0xe250649440a6e3,0x3063736ca71ec6b,0xd8d63187128324a,0x64949066e6d94e3,0x585372107b1ae6e,0x38f63587128324a,0x9419253421b9b65,0x7053736ca71ac38,0x38f63587128324a,0x9419255c29b9b65,0xcdcdb29c7b1ac38,0xd94e1c4a0c92be0,0x36ca70e26806326,0x32420d7370219,0xd8712832e10a292,0x941a604506d94e3,0xc4a0de04281ac38,0x58c19b9b6538700,0xdb29c3894192])
def b109 : List Row := readPages 116 [] (limbs [0x98680c8220402a0,0xdcdcc92d67c93e3,0x941925c819b9083,0x92e604dcdb29c38,0x6497a046e424dcc,0x932404dca71ee6e,0x9b99702503dcdcc,0x20f73734c08a0a7,0x1ec189b9bc06504,0x40f73739404a0a7,0x29c7b0e26e78419,0x8503dcdcf90128,0x36ca71ec38941fa,0xc15c53cdcff0328,0x4a0ae9ba0a02505,0x83c09414f374160,0x3cdd08812829e6e,0xa02289ba1300505,0x86801414e0c4dd0,0x38713743a08a26e,0x404289ba2300505,0x41b6538f61c4a11,0x4a0ae29e6e8a811,0x8d811415d374620,0x748208a0a71ee6e,0x9ba4906503d8713,0x749c04a0b82b8a7,0xe26e94011415d3,0xc8f61c4e208647b,0xa00281ec38a8810,0xe26e9641944dd2,0xc4dd3083283087b,0x9ba6200503d8700,0x40f61c4dd318228,0x4607b0e26e9a011,0x78f8200720ccdc1,0x881192ba6e02325,0xb01199c800c9a53,0x864d29dc08c9a53,0xa0810c9a4574f40,0xb9a54682191ec38,0x4647b0e29204326,0xe29e06326952a0,0x2334f801936c7b,0x83353801934aa2,0x860da1ec38062a8,0x65c19bb3494d440,0x60cc1ec389ba50,0xbc42fd26c004dc1,0x2b8a79ba0f69811,0xc1841c4dd280228,0x10c400e4199b840,0xe02379e96f2bc60,0x650538313741ed,0x4607b0e0189ba50,0x720f0320c4dc2,0x24eb7968578f82,0x120a0d196f9ba31,0xb94e3d87128324a,0xdc6b9419257c09,0x9400944dd07b240,0x3337051830a6e,0x48c0a3388df15e2,0x9003729e506495f,0x9ba5004513741ec,0x68333709183087b,0x4a325c95e3e0801,0x9a20f6481a32549,0x84272d8560e26e,0xbaa82b07007cd12,0x158389ba6894019,0xc033374d0309cb6,0x10ba2b8ac200721,0x6aa5b95e4891e4,0xe2506493a3e4a0,0xd1f250835529c7b,0xa94e3d871283249,0x941924e8f928c1a,0xc94c0d54a71ec38,0x38f61c4a0c92747,0x6493a3e4aa06aa5,0x4041929c7b0e250,0x650538f62b0713,0xca0a71ec3894197,0x414e3d8712834c0,0x29c7b0e2506f019,0xd87128324a10337,0x9419257c29b94e3,0xcdca71ec3809c23,0x60f61c4dd283240,0x521360026e0a306,0x92748282467e954,0x48c12314e3dca0c,0x118a71ee506493a,0xb0713441ec92741,0x9a2500a50538f62,0x460a929c7b15838,0xe0320b828004d04,0xb8ac1c870140480,0xa26c540f83d8c02,0x6493a3e4be06aaa,0xf835529c7b1ae50,0xd871283249d1f25,0x4e8f932812a94e3,0x7055529c7b94192,0x5871283249d1f26,0x3602aa9b6538f63,0x1ac38941924e8f9,0xc9ca0d54db29c7b,0x38f635ca0c92747,0x1ac389419708505,0xc4a0de042829c7b,0x50831b94e3d8d60,0x1ac3809c2394192,0x8324af813729c7b,0x9ba5064809b94f2,0x5a5526cdc10607b,0x4e8f93a412ac7ef,0xc855529c7b94192,0xb09d2839ec92747,0x64811b1b0538f62,0xa02645bd549ba4e,0xc4a0c92747c93e3,0x3e49f1d42320f61,0x1ec6b0e2506493a,0xd1f24f8ec0990a7,0x4c83d871283249,0x941924e8f927c77,0xc93e3c01641ec38,0x48c1c4a0c92be7,0x29c27941924e923])
def t104 : BT := .nd (blockTree b108) [8,31,992,31744,1015808,1082401,2164802,5378180,8659208,32505856] (blockTree b109)
def b110 : List Row := readPages 116 [] (limbs [0xf8680c8220405a0,0xc4a0c92747c93e3,0x8c86d94e3d8d61,0x941924e8f927c80,0x3046429c7b1ac38,0xc4a0c92747c93e4,0x21c2321b6538f61,0x62506495f3e49f,0xc9ca0d54db29c38,0x38f60c4a0c92747,0x57cf927c8806a85,0x80319691670e192,0x3941a29b6498712,0x59d361ed924e8f9,0xcc8498f7280219,0xa79924e8f927c89,0x36ca71ec6b0e023,0xc04728324af8437,0x3e4e508aa6d8d61,0x1ec6b08e506493a,0x92747c91e0d10db,0x2441a22a9080acc,0x55210159924e8f9,0x92be7c93e4f8264,0x2a812a9b611ca0c,0xe0239419257cf9,0xe4a0c9274918446,0x31c1aa94e3d8a41,0xe0239419257cf9,0x92747c99c0d54db,0xaaa6d8f611ca0c,0x8e506493a3e4e0,0x2835536ca71ec73,0xd847283249d1f27,0x1cc239a020c9b63,0xd84749021936c7b,0x8c18941bc08503,0x8324a1033736c7b,0x57c19b9b63d8472,0x8dcdb29c2394192,0x414e11cdd07b240,0x7091808e6e94009,0x78f816848118333,0x3cc0aad30aa5325,0xd18239419257cf9,0x38e7283249d2460,0x57cf93e40aa9b05,0xf9f405182394192,0x4140a304728324a,0x6024608e506495f,0x30460c4a0c92be8,0x8e506493a4482a,0x8546360a71ec73,0xd8e611ca0c92749,0x4e9230a8c6c14e3,0x29c7b1cc2394192,0xd8e611cd01464d8,0x1ce6e08326c14e3,0x9d240c64d82107b,0x941970c506c0f63,0x360a71ec730e023,0x30460c4a0de0728,0xc6e6c14e3d8e62,0x1cc3808e5064942,0x92be08dcd829c7b,0x64809b94e11ca0c,0x74a008a0a79ba0f,0x666e12303d8473,0x3e8af1f0440b424,0x92be980246550fd,0x4d41a31b011ca0c,0x3607b08e506493a,0x1ca0c92f29d0446,0x61429b9b02f8ac1,0x29c971582394192,0xb0472841e10a0d8,0x66501a306c14e2,0x15c561002d09023,0x310bd2f0981f060,0xe0f62b0474f0519,0x941c764829b9b05,0x4a0d82f07b15823,0x38f62b0473dc1e1,0x8e508601941b05,0x1ca10c852836056,0x6506c1783d8ac1,0x64d8158239421a,0xc9b05e0ac11cd01,0x84400ca056a4808,0x8981941b02b0472,0xa83283605608e50,0xa506c0ac11ca11,0x2f07b158239ee50,0xd8ac11d3c1464d8,0x8ea006326c1783,0xb0475085192f056,0xa9418c9b05e0f62,0xf4a810a0bc15823,0xa506c0f62b0474,0x1ec5608c18a7a61,0xb0474f4c410a0d8,0xa7a680a506c0f62,0x464d82f07b15823,0xc1783d8ac11d421,0x90230667b1c306,0x1ec6015c561002d,0xa0c42f4bc2087c,0xc0f62b0474f5041,0x15823a7a9208506,0xb8ad5281193607b,0x15823a7a5065c31,0xe0637360bc29c7b,0xd8ac118314f4a0d,0xa09ca0a4e6c1783,0xc5dfe76dd45d925,0x88caa4202b3ae0,0x158239419257d42,0x8434c903373605f,0x9403141b02b0472,0x2f0a71ec5608e9e,0x8324afa860918d8,0x57d49088c6c0472,0x3605f1582394192,0x22a82b324a58326,0x9420f6494e068cd,0xcca02460d829c23,0xe0c02b85a120460,0x57d5f068c5e9783,0xcdcd817c2394192,0xc10811ca0c92c60,0x8e5064964046e6,0x1ca0c92d00cdcd8,0x6496b086e6c1081,0xdcd82107b08e50,0x20be11ca0c92de1,0x941925cc19b9b04,0x92f210dcd821023,0xb9b0420be11ca0c,0x1ec23941925e821,0x3c30c9021736097,0x1ec23941920650b,0x38472832e0ca0d8,0x8e506982141b05,0x837814a0d82107b,0x41b0538f6118312,0x3607b08e5072819,0x38f611ca0f08428,0x8e507c81941b05,0x1ca0ff04283607b,0x8101941b05714e1,0x50328360ae08e50,0x8506c15c11ca10,0x360bc29c239420b,0xc14e11ca1078328,0x2f0a708e680a326,0xc94f370119360bf,0xa7a4808])
def b111 : List Row := readPages 115 [] (limbs [0xf8680c8220402a0,0x1ca109b24af9f24,0x62508502141b01,0x84340ca0d829c23,0x8741941b03d8472,0x18228360a708e50,0x8a82141b011ca11,0xca0d82b8a708e50,0x41b0570472845c0,0x360ae08e508c419,0x38f611ca11b0428,0x8e508f81141b05,0xd847284820ca0d8,0x8e509242141b03,0x849c0ca0d82b8a7,0x94040c1b0570472,0x1f0600b42408c19,0xe0472802192f4bc,0xc64bc08e5404325,0x6326c17811cb20,0x102192f02306261,0x8e6304325e0473,0xc17811cd00c64bc,0x348bc08e6e06326,0xc9783d847410319,0xf04192f023a4810,0x4326c1783d8474,0x1d441064bc08e9f,0xa9c10c9a45e0be1,0x18315405192f023,0x9a080c1ae5e0f61,0x140440902306409,0x270981f07418054,0x7091859cfd2f4bc,0xe0c016848118333,0xa4830c46ec515e3,0x8a9b61f06009019,0x7314b3847510418,0xbb9bf691970a2f1,0xe001280518d3b39,0x69818bc3cfb26c5,0x841e0ca30065967,0x94058c15c538472,0x10c300b42408c19,0xc5e715bcbd2f060,0x850d22ce0c3780,0x360a708c189420f,0x183c0c831280c18,0xe0f8340c0168481,0x691e1062eb797a5,0x3c31188217ad167,0x5bcbc08e500630b,0x22a811b24b18326,0x551fe64969044cd,0xa1fad2324bc8326,0x9ba1a83d92028d5,0xd847514a008a07b,0x15823a7a6e08503,0xb8f75101193607b,0x60239ba5086809,0x78ae168480ccdc2,0x8f810bc64e5b925,0x604728031859e90,0xa7a6e94019bacea,0x1d440c64d815823,0xa8a9e04505712e1,0x183351071815823,0x3b36578ae168481,0x85dbe5526e98811,0xa7850c2a8ff4dc0,0x15c560b42408c19,0x10918a04bd2f085,0x790a2b85a120335,0x9c410bd02aa3145,0xebfd3d02176f967,0xc7cfda4298062e7,0x83fcdf4dccb8526,0x9b9a6044da5e757,0xc4dcde0426551fe,0x8c4113636aa37c0,0xfa0a0cd5547fa6e,0x5180318b3b24a,0x68332807189420f,0x3362d83a05e8c01,0x8d5547fa6e64811,0x42cf0c324afa460,0x80c181ee5083c09,0xe0f630080168332,0x233294a2e5e9043,0x558fd64973044cd,0xa1fb09324bc8326,0x9ba5083d92048d5,0x68333705182f056,0x90410b95e430ae1,0xb01f28031855929,0x666e940413a522,0x2bc9825c571582d,0x4804004dc845d9b,0x905c1683e0f0320,0x710e428c42b88a1,0x426c94a3c7e9f24,0xf314b7ab8abaa8a,0xb509404d326bd0d,0xcd66b3f692042f4,0xeaa8ff4dcc92600,0x8e6864973086b8,0xd3240cd6fa550fd,0x84d379fa11cd10,0xc75543f4239a236,0xa3fc11cd1208326,0x7f8239ba68064ca,0xa1fa11cf40c5d54,0x4e8f9394aa04c8a,0xc84551ec2394192,0xc047283249d2467,0x57d3a068c538f61,0x8dc5f1582394192,0x40ac11ca10d3240,0x1ec5608e9e94021,0xc0acc92be1098a7,0x9420f0451a73490,0xa00128101829c23,0xc848118380c82e0,0xb154540f8300ae1,0x9b992084cfb2a89,0x18355d2eef7f9be,0xd8ad2841ec92749,0x641494060c14e3,0x1f07b180571582d,0xd0535521454d8a8,0xf0ac1c047343249,0x3e4e531c1b237cf,0x36c7b08e506493a,0x7b249d1f2670364,0x14306c14e2b4a10,0x15c561002406650,0x590c42f4bc1f060,0x83249d1f2729ca0,0x4e8f93a40aa8f72,0xc9e405547b94192,0x2aa3dca0c92747,0x1ee506493a3e4f3,0x83249d1f27c8155,0x6493a3e80a30f72,0x92748283461ee50,0x3d8e6214a0c])
def t105 : BT := .nd (blockTree b110) [8,31,992,31744,1082401,2164802,5214340,8659208,17318431,32505856] (blockTree b111)
def t106 : BT := .nd t104 [8,31,992,31744,1015839,2065441,2164802,4329604,8659208,32505856] t105
def t107 : BT := .nd t103 [8,31,992,31744,262144,1082401,2164802,4329604,8388608,32505856] t106
def t108 : BT := .nd t100 [7,31744,1082401,2165730,4329631,24895223,32505856] t107
def b112 : List Row := readPages 116 [] (limbs [0x28680c8220403a0,0x9ca0c9274919f27,0x4e930028c538f63,0xd26a05187b94192,0x4e81a30f7283249,0x2105f15a5064973,0xd8ad28324bd0337,0x9419264811b92e3,0xb4a0cb82281ec56,0x62506f021414e2,0x839408a0a71ec56,0x941e106503d8ad2,0x83d004a0d829c56,0x15a507c81140ad2,0x70ad2841408a07b,0x29c569420b06505,0x38ad2841e08a0bc,0x29c569421104505,0x38ac0c4a10a0328,0x1ec569421a04505,0xc14e2b4a10e8328,0x4a0569422002506,0x8c41140ad284460,0x846c0ca0ae15a50,0x90409414e3d8ad2,0xb4a125832815a50,0x9424e06506315c2,0xcca01c60ae1ec56,0xe8f8300ae2b0800,0x864bc15a5004325,0x98418c9782b4a80,0xb4c40c64bc15818,0x15a6304326f1782,0xc9b02b4d00864bc,0x864bc1ec56a0818,0xa7818c9782b5240,0xb53e0464d81ec56,0x3811915aa002322,0x3f4099a018c0ad5,0xb0012832e149d6c,0x6f019bbf8d0a849,0x460a7158189420f,0xb0800f0320c4a03,0xe8f8340c8300ae2,0x94231064eb7a6c5,0x928409196f4d856,0x2230538ad2841ec,0x701905c1400250,0x1f06015c560e424,0x68567550bd2a8a8,0x22ce2b324af8326,0x29c7b9420f0450d,0xd8c016833280918,0x33e2d2c5c5e8f83,0x1ee6e9420f6480a,0xa4ef5ca1208127,0xa04af15c199ba50,0x7324981f2111297,0x88b865787d3fd3,0x4f90498e1a6493a,0xc4a12583279e273,0xe24f062ea8a6c1,0x141ea4853555210,0xae0479cd22b0714,0x59e187859257c19,0xc2cf0c49c085ebd,0x902355bcb694010,0x488aa3fd3749cc,0x55115941925ad30,0xe9f528324b98235,0x3e49f1cc3508e67,0x1ec560e2506493a,0xc93e3986c05cca7,0x2e653ca0c92747,0x6493a3e49f1cc38,0xf8e61d017329e50,0x3831283789d1f24,0x551360026e64821,0x4d0c927414da21,0x8893caa89b1100,0x6fda46495f3e49f,0xb001280418ce6eb,0x9b992084d0f2ce9,0x18435ceaec7f9be,0x5a52e80f6c92749,0x4d888002500a317,0x43249d04359b167,0x8a97537cff0ad3,0x2506493a3e4e5,0x988811cdfc59d36,0xc4a0de2747c93e3,0x1240399b6358c60,0x941bc4e8f927c73,0xd1f24f8c0280673,0xd8c61c031283249,0x27c7308c86d94e3,0x18c18941bc4e8f9,0xd1f24f836436c6b,0xc0f6234a0de3249,0x1ec469421404506,0x388d2841ede0337,0x901994058c1b05,0x1f0641805712046,0x98c015ccc42f4bc,0xc4a0c92747c93e3,0x8e66d94e3d8d61,0x6f13a3e49f1cc67,0x1ccdb1ac6306250,0x92747c93e398d41,0x99b6538f61c4a0c,0x4e8f927c731cc13,0xc006436c63941bc,0x24a0de2747c93e3,0x6f13a3e49f21c2b,0x36ca71ec630e250,0xe2747c93e440354,0x94018cace9b0c6d,0xf9121190db24c63,0x1847283789d1f24,0x27c980ac86d8d63,0x18c38941924e8f9,0xf93e0d90db29c7b,0x1847283789d1f24,0x4e8f92a80aa9b63,0xc98e155438941bc,0x187011ca0de2747,0x3e4e506aa6d8f63,0x36c6308e506f13a,0x83789d1f2798055,0x6f13a3e4f900ab2,0x83789d1f4091a50,0x4e905048c6c08d2,0x6054636046941bc,0xd88c11ca0de2748,0x4e923068c6c14e3,0xd18d81cc46941bc,0x3047283789d2600,0x6f1734e82a31b02,0x3608417c5611a50,0xd88d28378bd0437,0x649830a6e6c12e3,0x360a71584608e50,0xc49d18ca0c28227,0x9e59644c18a7828,0x746328314089e7a,0x11a506f192066f2,0xd88d3405193607b,0xa4810c9b04d92e3,0x1ca10704281ec46,0x8500940f62b08c1,0x1ee50])
def b113 : List Row := readPages 116 [] (limbs [0xf8e60c8220400a0,0x45250a3249d1f24,0xb83371ee508e809,0x41b03d88d28378c,0xe03371ee5085009,0x41b03d88d28378d,0x360a711a506fc19,0x41b0234a0e50228,0x3607b11a5073019,0xc14e234a0f08328,0x29c46941e506506,0xc08d283e408a0d8,0x1ec46941f406506,0x708d284140ca0d8,0x11a5082c2141b05,0x841e0ca0d82f0a7,0x9a028c9b05388d2,0xca0d82fcbc29c46,0x41b05388d284220,0x1584608e5085031,0x843408a0d829c7b,0x9421d08506c08d2,0x18228360a711823,0x8bc1941b0234a11,0x88528360ae11a50,0xc15c2b08c11ca11,0x29c469423606506,0xd88d2847410a0d8,0x9424104506c14e3,0x34a127032836046,0x925014306c15c2,0x1f0641805712046,0x34a00864c42f4bc,0x2f04695010c9782,0xd8ac23047308519,0x2f04698818c9783,0xe08c11cc60c64de,0x360bc11a6806325,0x6325e08d410219,0x902192f07b11a84,0x11a9e06325e08d4,0xe08d4f8219360bc,0x60bc11aa704325,0x20801d04804cd05,0xae2a0a02408c2,0xe1303e0f03a0c83,0xa7828c2367e97a5,0x9e4d8b9a44a4bc,0xb178230012837e1,0x2f0469422f084e9,0xb4a11900275bd36,0x55000941bc50831,0x482366716956967,0x48c9c25f4141ea,0x3607b941bc6495f,0xc14f2841ede0237,0x1802407a5010306,0x919a4668bd2f07c,0x38ad3741ede3240,0xc60569ba5002505,0xe0c22b8ac124dc1,0xa8a500e4eb795e3,0x8ad9d66d9a4851f,0xc5d4f4dc189e71,0x4313d4f32fc9a9,0x153c189d6f5529f,0x8ce0cda52908315,0x9ba5083dbc028d3,0xd8ae124dc1c607b,0x24eb795e430f83,0x74a0109e2e94241,0x402ecd95e2b8493,0x901f024020026e,0x18857114320b82d,0x3f4fa66c8e21c85,0x6296f591544d90f,0x86e09741cb711be,0x921808d6999362e,0x48c3a2cde7ed24c,0x47d1e4666e94192,0x505549b24566d21,0xa001283789d1f25,0x31c4aa338a2a6ca,0x4791c98d924e8f9,0x801e872d9d5c163,0xc4d107b240cd601,0x3e4e504c87ec261,0x1ec46941bc6493a,0x388d2841ede0237,0x1204607a5018305,0x2f07c1a06418057,0x832420d9e578cbd,0x5b3acda428f4dd2,0x3e422a47b12be4f,0x2d8339424e6f13a,0x141ea483355bd36,0x4c01a21f5348ad4,0x65d1515a506496b,0xd0ad28324b98335,0x3e49f2602299fa7,0x55210158236493a,0x92747c9ca4f8373,0x41b03d83128378c,0xe03370625085009,0xc1b0538312841ed,0x841e0641894080,0x2f07c1b06418057,0x5bd36a7299310bd,0xe3249d2467c8564,0xb126478f6274a0d,0x3587b9421404506,0x389d2841ede0537,0x940a0c1ac5c16c5,0xd0310b42506406,0x1b06015c4f13836,0x3e8b72d8901f070,0x830a9d0545464fd,0x55032746247d3d2,0x9421a6f192048d4,0xb53d28032835856,0x86a14006e6b16c2,0x30ad4f4a004a250,0x1ee9e9420f6f01a,0x7cc5280327358b6,0x669e1a30aa26c4,0x2408f2085710c39,0x972592f8b72d899,0x32cb0b428e50226,0xd15548428285011,0xc24f2841ee52920,0x6f19257c1aab069,0xc60d629c569420f,0xb8ac218320c4a02,0x7ace5b96c3e0c22,0xa048fa7a500e4eb,0x628a9c62b6911f,0xbadeb391e0c53e1,0x85f39ab5a4a7818,0x6f051b2cf56d3e0,0x1ec5710c199420f,0x6fd6f2dcb62187c,0xc80c01001282517,0xb88a218641103e0,0xd13c4811e3d0c42,0x926c871fa7d2cec,0x5b48ceb14c4adea,0xc3303bc2e8362d,0x648322d394cd154,0x8ad9a47ea2a7a50,0xf4dc189a93a4a71,0xd49b173fd2f9214,0xd115497e9f042f9,0xe83128434c92180,0x4e8f931c129cde7,0x5032658e1886992,0x430b1c2c3dc1ee,0xd3241895a249e50,0xad697c396b19fb0,0x9ccfda7250042f5,0x7b78c92747c9ca0,0x94060c14e2b4a10,0x17457158430e438,0x5bd362dc7c1d461,0xf51540d3d280627,0xa7c18c47b12b3a8,0x16f4d838])
def t109 : BT := .nd (blockTree b112) [8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32573506] (blockTree b113)
def b114 : List Row := readPages 116 [] (limbs [0xc9ca0c822043080,0x1002004a0de2747,0x68440f8100380c0,0x2886208761c8641,0x10bc2e8ae268922,0xd132481063d0ec3,0x61fa7d3caf193c4,0x5312b7acea6a6c8,0xbc4ec3a0dc322c,0x3e41a9d394cd154,0xab41898e1a6493a,0x68ac1c53c105e5f,0x18c56a9420b9f55,0xd324a482443eaad,0x57c2221f4c4ca10,0x3eaad15a9e83d92,0x48ad28434109b39,0x8699206899c1f4c,0x54cfa624389422e,0x1ca107b24a4a181,0xaa7815b6aa1f41,0x15a5083d9257d23,0xd0282cdf27604ef,0x92747c93e398680,0x6c1c114e1c4a0c,0x6493a3e49f1cc34,0xe028229c7b0e250,0x92747c93e398680,0x7414114e1c4a0c,0x6493a3e49f1cc34,0xa03c0208a70e250,0x834c9d1f24f8e61,0x941924e905008d2,0x83249d1f25d0155,0x57cf927c22214f2,0x49aeebada44d992,0x7dd8df26d373241,0x6493a48c29ade17,0xd6ebb29298487b,0xf26c2b4d0c92741,0x1cc3407c0415d4d,0x11a506993a3e49f,0x2ab283249d20a0,0x29e506493a3e4ba,0xc93e39868108382,0x38f61c4a0c92747,0x27c730d02201045,0x28046941a64e8f9,0x2e802aca0c92748,0x30082941924e8f9,0x92747c93e398681,0x1cc340a01414a0c,0x4e506993a3e49f,0x83249d20a091838,0x3e4ba04aa3d8272,0x208a704e506493a,0xc93e398841a0521,0x38ac0c027283247,0x4e8f927c7306c85,0xcdca71ec3894192,0x38f61c4a107b240,0xe019052500c305,0xa0540e087c1ec39,0x83249d1f24f8e61,0xb004114e3d8712,0x6993a3e49f1cc34,0x83249d20a011a50,0x6493a3e4ba02ab2,0x986817038229e50,0xc4a0c92747c93e3,0x27c7304c6538f61,0x93a31941924e8f9,0xc93e39868180082,0x4140234a0d32747,0xc9740556506493a,0x70453ca0c92747,0x4e8f927c730d032,0x208a71ec3894192,0xd1f24f8e61a0680,0x4e905008d2834c9,0xd1f25d015594192,0xe803994f283249,0x941a64e8f927c73,0xaca0c9274828046,0x941924e8f92e802,0xd1f24f8e61d8473,0x38f61c027283249,0x3e49f1404206e65,0x29c7b0e2506493a,0x92747c93e398364,0x632538f61c4a0c,0x7021929c7b0e268,0x1ee9202323d8273,0x38f61c4a0cb8328,0xe013941a606505,0xd871283780ca07b,0x4e5071419414e3,0x8324a103371ec38,0x57c11b94e3d8712,0x9013729c3894192,0x94011414f3741ec,0xccdc0c607b0e26e,0x4e905048ce68f81,0x182461ec1394192,0x314e09ca0c92749,0x4e6883d924e81a,0x9cd12803281ec38,0x4e6810303d8700,0x46c7c1ec390e014,0x92747c9540d55fe,0x6aa538f61c4a0c,0x4e506493a3e4ba,0xd1f272825529c7b,0x4c8538f7283249,0x941924e8f93949f,0xd2467c83551ec23,0x314e3d847283249,0x4e506495f4e81a,0x8434c9023715823,0xa7a5006502b0472,0x92be0c987b15823,0x83c114622b3b7ec,0x1ca01060a708e50,0x6481133823e0481,0xd2460cd5546fa6e,0x45188aac94b249,0x806181ec139420f,0xc2323e0f60a0272,0x4e686493a086b0,0xc9ca0991be55023,0x38ad2841ec92747,0x1f05715a500a305,0x7a747c844486136,0x99e7348ac1c5050,0x4e8f927c7311003,0x9274828046941a6,0x4e8f92e80aaca0c,0x293e0d10a794192,0x9ea892c08c92748,0x4e8f927c731201b,0xd10a71ec3894192,0x80acc92747c93e0,0x27c73124039aa90,0x28046941a64e8f9,0x2e802aca0c92748,0x58073941924e8f9,0x83249d1f24f8e62,0x3e49f1cc4e04e72,0x91838062506993a,0xd831283249d20a0,0x6493a3e4ba04aa3,0xa8a00dcca706250,0xc4a0c92747c93e2,0x27c7300c8538f61,0x28046941a64e8f9,0x2e80aaca0c92748,0x590a7941924e8f9,0x83249d1f25d13e0,0x4e9053e402a94f2,0x33249d004694192,0x4de5084c0144a0d,0x23053ca107b4c0,0x927482805515e50,0x15e5004312841ec,0x125])
def b115 : List Row := readPages 115 [] (limbs [0xd0a01a022040490,0xd8af283249d1f25,0x1cc5506e6aa0f83,0xe2506493a3e49f,0xf8e633807329c7b,0x8d2834c9d1f24,0xd0155941924e905,0x994f283249d1f25,0x4e8f927c731a41b,0x14ca71ec3894192,0xc3249d13e398e21,0x1cc039a6ce40f61,0x941a64e8f927c73,0xaca0c9274828046,0x941924e8f92e80a,0xd1f24f8f00190a7,0x4e905008d2834c9,0xd1f25d005594192,0x27c7e04c9283249,0x1ec38941a64e8f9,0xdca0c9274828146,0x6493a3e4ba04aa3,0xf90e0190a71ee50,0x8d2834c9d1f24,0xd0155941924e905,0xa14f283249d1f25,0x6993a3e49f22012,0x46d28001985d67,0x65254a1924e905,0x4e8f92e81a2ca00,0x8011959d5429d92,0x3e49f22403214f2,0xd20a011a506993a,0x3e4ba02ab283249,0x7036429e506493a,0xc4a0c92747c93e4,0x27c9f00c8538f61,0x28046941a64e8f9,0x2a802aca0c92748,0x28046941a64e8f9,0x2b012aca0c92748,0x29c23941924e8f9,0x83249d1f25d0155,0xc64a79a008c94f2,0x324d8f611cdc0,0x414f2832e04a292,0x4a07b08e5069811,0x64809b94f283780,0x74a004a0a79ba0f,0x7a07c9b828c0f73,0xd20a0519c65bd54,0x48c0a30f7283249,0xd024629e506493a,0x40f611cd107b249,0x607b08e6894011,0xe0f63c04811cd02,0x31c02ad18f42363,0x28046941a64e8f9,0x3240aaca0c92748,0x154a7941924e8f9,0x34a0d32747c9ca0,0x156506493a41402,0x34a0d32747c9e60,0x156506493a41402,0xaca0c92747c9e80,0x941a64e8f93e402,0x34a0d32747d0046,0x11a506493a3f002,0x33283249d20a0,0x3251cdc046668,0x40712832e04a292,0x837800a25069801,0xc9e5064942006f2,0x3412891f5373240,0x11a506993a43002,0x8d283249d21a0,0x80046941a64e923,0x4c80234a0d32749,0xd26e051a506493a,0x4e80a30ad2834c9,0x1013715a506993a,0x50c01b8f72834ca,0x834ca48137941a6,0x941a657c01b8f72,0xb8f72834cb58137,0xd0037941a65cc01,0x6497e026f2834cb,0x8334c9013729e50,0x66506980140f72,0x3187b9b810ccd00,0x941c50051490019,0x7cc0144a0f18028,0x512841a00a250,0xcca109802894212,0xc98d3701199a000,0x44a10b8028a4800,0x844800a25087c01,0x180289423800512,0x941a665c01bca12,0x66809bca1098028,0xbca00860a79420f,0x941a669801b8f82,0x6f00944a0d50028,0x44a0e2802829e50,0x839600a25072801,0xa0a7941e102512,0x1283c60])
def t110 : BT := .nd (blockTree b114) [8,31,31744,262144,1083361,2164802,4329604,8659208,17318416,32505856] (blockTree b115)
def t111 : BT := .nd t109 [8,31,992,2065441,2164802,4329604,8682760,17318416,32505856] t110
def b116 : List Row := readPages 116 [] (limbs [0xf8e61a0220400a0,0x44a0f9b4c9d1f24,0x2829e507f809,0x4a2508280144a10,0x83c09414f284160,0x414f37011929e50,0x9802829e5084409,0x29e508500944a10,0x8740944a10d0028,0x44a111802829e50,0x8002829e508a809,0x4a2508c40144a11,0x8e001414f2846c0,0x2512848200a250,0x849c00a0a794249,0x8001915e5002312,0xccb200665400332,0x3331001998400,0x9b800ccd0006663,0x66830033410019,0xf8019a7800cd240,0xc5500066a700334,0x70518950fd9a010,0xc328c52f4520af3,0x97e2e65929a7820,0x512838ade0037,0x841ee2813794213,0x89c5794008c14f2,0x66cee26d284600,0x7bd675525069942,0xfa2d4141ea18236,0x941a66495f008cf,0x4312841ed30037,0x332401199663a50,0x9ba5000513741ed,0x3b8eb7cd3370318,0x119544daa79b811,0x831374a107b4c0,0x49dcb5cd8f2966e,0x940093c5d284820,0xd0e537181763e6e,0xb2147e9f4ca31e3,0x1b14bd2deb02a89,0xfc5cff3d0e8396e,0x2ab4cd3134cbf1,0x29e506493a414fa,0x841ec92747e0255,0x15e500630538f72,0xd20a8280551f07b,0x4e906008d283249,0x927486014694192,0x4e90d008c53ca0c,0x927491814694192,0x4e928008c53ca0c,0x927498014694192,0x4e932008c53ca0c,0x92749b824694192,0x4e80a30f62b4a0c,0x1033715a506493a,0xb94e3d8ad28324a,0x8dc569419250c09,0xb8f62b4a0c92920,0x4dc569419257c09,0x26e2b4a0c92d60,0xa813729e5064973,0x5e809b8ad28324b,0x4324085c7b94192,0xa25064801427c9,0x941a602512832e0,0x512837800a056,0x44a0f08028941ca,0x83e600a2507c801,0xa056941fe02512,0x9420b0251284140,0x4332841e00a0a7,0xb4dc0464a71ee68,0x842204a29200322,0x15a5084c0940f72,0x8680144a10a0028,0x2512843a00a250,0x844800a07b94223,0x4a0569422a02512,0x8d80140f7284620,0x4512848200a250,0x4812829c5694248,0x9424e00502b4a12,0x94000c8af280118,0x96408c8f72a0119,0x98800ccc2006456])
def b117 : List Row := readPages 116 [] (limbs [0xf8e61a0220401a0,0xdcd1283249d20a4,0xb4dc04666a00323,0xcd2400668200322,0x2334f8019a7800,0xc0ad5401191eea7,0x1f07b1e0579a020,0x40f22b8ad370518,0x4e057a4810c38a9,0x627e94a514f0518,0x9420f65c09bc0ac,0x11502bca01060a7,0x59d2d69818bcf2a,0xc0ad2841e04a2f4,0x9d12315c5694020,0x2312841ede0037,0xf250f0831715e50,0x4f9288c410bdf09,0x64942084d280018,0x78028b1ac440a06,0x15c0094020c4a10,0x4324af832659d54,0x8ba5006316fa7c9,0x4482c902267c58c,0x4a12594010c27c9,0xad2f40cdd280227,0x941a66493a48c0a,0xb8f72842604a07b,0x802189420f69801,0x4e928066b202532,0xd01554f92815992,0x40ad3441ed33249,0x4051815a6894009,0xbcd28d93a2b8ad3,0x4dc569a21383c09,0x8302b4d1284260,0xc5d632745715a68,0x6309f50a1c4900,0x403174f93a0e250,0xa9c20c26c8d8ad3,0x83175511b15810,0x65c21326c8d8ad5,0x11ac19360d15a68,0x4f344a107b4c0,0x34d128002794249,0x46e4d15a686f019,0xb2362b4d0f08426,0x46e688c41135f09,0xdcd0c92be0cd536,0x90592046b76a6c8,0x74d014993646e68,0xae11785de9b2353,0x70d8a9ba0f69811,0x92747c974550064,0x4e9053e402aca0c,0x33249d004694192,0xde5084c0144a0d,0x94018c4a107b4c0,0xd20a0155ef55136,0x94008c4a107b249,0x6cd0c92740cd554,0x3e4ac04c960c9b0,0x29c7b9420f6493a,0xe0f62b849280418,0x4e8f92e8ba02c83,0xc97c0554a794192,0x4aa53ca0c92747,0xe2506493a3e4c7,0x92747c9920554a7,0x3e4e502aa53ca0c,0x7015529e506493a,0xa94f283249d1f27,0x941924e8f93cc0a,0x92747c9f20554a7,0x4e8fa028c53ca0c,0xd20a0918a794192,0x28c538f7283249,0x518a7941924e90c,0x314f283249d2460,0x29e506493a4c00a,0x3ca0c9274990146,0x941924e937048c5,0x92749d024629c56,0x50811b94e2b4a0c,0x1823729c7b94192,0x66e538ad28324a,0x29c7b15a5064949,0x38ad28324af8237,0x1ee506496b046e5,0x3ca0c92da04dca7,0x15a5064973046e5,0xdca0c92f408dca7,0x9419264809b94e3,0x38f72832e08a07b,0x1ec56941a604505,0x414e3dca0de0228,0x82281ee5072809,0x78c09414e3dca0f,0xdca0f901281ee50,0x1ec56941fe06503,0x40f72841404a0a7,0x8a0a71ee5082c11,0x432538f72841e0,0x842208a0a715a6e,0x942130450538f72,0xdca10a02281ec56,0x1ee5086809414e3,0x414e3dca10e8228,0x181281ee5087c09,0x9422a06503dca11,0x846204a0a71ec56,0x1ee508d81140f72,0xa7])
def t112 : BT := .nd (blockTree b116) [8,31,31744,1015808,1082401,2165730,4329604,8659208,32505856,32539681] (blockTree b117)
def b118 : List Row := readPages 116 [] (limbs [0xd0e61a0220402a0,0xdca124b249d1f25,0x1ee5093009414e3,0xc0f62b4a1270228,0x4647c1ec5794018,0x1ee5402323dca00,0x2323d8ad2c8219,0xc8f73101191ee61,0xdcca04647b98c08,0x702191ee6802323,0x1ee8202323d8ad3,0xa7808c8f7490119,0x2323dd3e04647b,0xd8ad5402191eea7,0x60fd1ee6804303,0xe0f6388ae2b4dc2,0xa7828c314b72a83,0x8de2e775884a47b,0xc14e3dca107b2e0,0x901c05c0094068,0x2a8a81f07b15c39,0x7b4c08de799d936,0x94028c14e2b4a10,0x8ddfb7e16f15c56,0xc14e3dca107b780,0x49c7c1ec5794018,0x50829b2df284620,0x5655459c0094192,0xbca0c92be10da76,0x64812344ec42fe8,0x607b15a6e9420f,0xe92a3e0f62bcdc2,0x904193cdab72a8b,0x804277a55415a50,0xbaa8c00ae2b4dd2,0x1c857154009b8d0,0x4d9123f4ed73180,0x629825bd6e57954,0x8b9fe7a1d2709be,0x284359aa6997e4d,0x5ccb3a50c92748,0x460569420f02518,0x523adf0ae2b4a01,0x83d924e92302aaf,0xe0f72805181ee50,0x4e80aaa528ca2e3,0x89c569a25083d92,0x44edf0ad284920,0x9023515c569a250,0xc8e12fb3741ec,0x941924e9053e4e5,0x44a0d33249d0046,0x7b4c04de5084c01,0x15e50063053ca10,0x92748282358fe2e,0x9420f00509440cc,0x93e2f58af280418,0x15a686493a086af,0xd1f20952e34d91b,0xb2a89b4a1263249,0x8996f9424e69809,0x42e893d131c260,0x92860d14fa9a682,0x24f0a522d31c1ec,0x819e16493a4141a,0x4a67120317bf528,0x4f92e93810bd7ac,0x83c11324b280118,0x4d04085d127a263,0x7853a4c01221ed3,0x927415113649a50,0xb2362b071343c2c,0xe2689381935f69,0x293e3c03534d91b,0xad94aa250c92748,0x5511b9a1924e819,0xd20a4f8fc0d4ee4,0x66ab3b7c2b3249,0xb9119741924e923,0x3b249d1f25d0344,0x3e4e5068973b7cb,0xd4dd059c566493a,0xf3249d20a4f90e0,0x6493a086b89250f,0x94eea46e4d15a68,0x2b249d20a4f9100,0x6493a48c19aa749,0xc9740911197407b,0x488df2a8c92747,0x4d9d06493a3e4e5,0x92748293e448253,0x3e4ba048892c08c,0xf80736f9546493a,0x83249d1f2729744,0x6493a48cf902ab2,0x92be9d034629e50,0x6e378ac0c4a0c,0xf4a004a25086992,0x9419257c21b0f74,0x90326a31e145de8,0x2ab8eaa9084dcc,0x1ee5083d924e923,0xe0f638031280818,0x86b4cbd0aba323,0x6f954062686493a,0xd20a7c9ca01931d,0x6493a008d283249,0x3ca1098028941a6,0xa6123a725069819,0x841ec9274828055,0x4945712e500c312,0x927410d69ca652e,0x260e9b2362b4d0c,0x6493a48d053e403,0x8324afa74051a50,0x9421a64801b8ef2,0x57c21353d280028,0x62bdad13e69192,0x340e981f4894a01,0xaf13a6fa6e64821,0x33249d24601570c,0x9e5084c0144a0d,0xa28c7d1fb2834c1,0x6999257d3a04ab2,0x842604a0bf1ee50,0x9420f69809b97f2,0xc9381cca01860a7,0x648023320c5312b,0xf4a000a250869a6,0x25086a13006f4])
def b119 : List Row := readPages 115 [] (limbs [0xc93e1a0220401a0,0xdd3d2841ed32747,0x7f55498a50044e3,0x34a1250734f0318,0x8996568a1372811,0x48aaa347414260,0x458e89420f72943,0x841ed3324af8055,0x6d16f59e5008312,0x3a6d53ca0089db9,0xbb9a44da9e062eb,0x66cb3d13538217,0x5cd8e2965083da6,0x3b1c390d5281817,0x5a6c841fa7d320b,0xb326c5312bcadea,0xcd030c3c8d7b58c,0x9b992086b56d394,0x85ef0bbe4d4da9e,0x4141222a8ff54e0,0x8a13e741924e923,0xa30538f72841e0,0x3e87c1ec7015e50,0xf37cc9274940335,0x6495f4e821ad689,0x78128be13e4a038,0xe2500a301c4a10,0x902264958915039,0x83c01ba4b02394c,0xbd3d2800289421a,0x804184f9d286810,0x42e9f2707d8732,0x2cc408613a49650,0x49439a7828c2509,0x2ca80c5eada2a81,0xe259082f892ce9,0xc4c2085eca551d0,0x4f92898810ba4b0,0x42e9d37d340217,0xc4dc0c5d3a7426a,0x7fa82062e9d24a1,0xd37d490217c7d25,0x55124941a6064c9,0xd39907b94089af1,0x4e9bea0a0f044c9,0xaa7492ca1188226,0x401fe9419250819,0x2ca0c92d610d6c2,0x64811ae3b64a749,0x803264e92594241,0x6896fa7492cdd2,0x4f9d06493a4a123,0x7b4cc92740556b4,0x15a500a302b4a10,0x781374666927457,0x84c10b8ad284270,0xb8ad280518559d2,0x94018baaca493a2,0x854e10613646456,0x95020ba528c8ac0,0x8417c46e44668a,0x62f75a33520ad3,0x902174da4d15a68,0x15a9e082e9b49b4,0xb542105eca4d929,0xa9c10bd729b5142,0xb4a0cb84264a68a,0x6f019358084d142,0x85264668a15a50,0xc5ba9b2322b4a0f,0x4d91994231044d7,0xb23128324af8335,0x9424164811adda9,0xccdd2803264d919,0x3f6920a2d7826c8,0x90444be6b74da41,0xd24a1c4a0c92749,0x6493a4d422263a9,0x913074d91915a50,0xf2a934426c92740,0xc7d8a55282062ed,0x326d524d10d0226,0x4d9b50e25091819,0xd48e11ca1240326,0x494239aa50064c9,0xb2321c5420c5d3a,0x5528a9a259064c9,0xd871344c40c9ae4,0x6fa6a9a011326c8,0x6a6c1c53c0c5d3a,0x4da4d0e2a1082f2,0x23fcaa54e085eba,0x6ca5083da657c12,0xecd10d32414d18a,0x6a77e5729b4987,0x6fa506493a414aa,0x9274918344b09fe,0x2e7601d7454a0c,0x83d924e8f9394ba,0xb8ad28071829e50,0x2532aa0f83d8d02,0x83d924e9233e413,0xb4a01c60a71ee50,0xa1fa7d0f83d8ae1,0x83d9257d3a04aaa,0xc4a01c60a70e250,0x6aa8c50f8260721,0x9421a83d92028cd,0xd8ad4f4a008a07b,0x15c399421a0a4e3,0xa4a0085e7e8c97d,0x5505698818c37ca,0xb8ac1cd3c1861be,0x95020bd5b40aa82,0x8217c4ae76f967,0x6fa68062eaa4313,0xa071370317be954,0xe25065c19337ca,0xc4a0d3052676dbe,0x44da85e2fbaa80,0x104356f95494231,0x3bb6df0ad28324a,0x6fa5064973086b7,0x7b240cd6faaf0fd,0x44cdf2a82b4dd0,0x803266f95494241,0x142cdf2a82b4dd2,0x6f95415c190026e,0xd1341c771baf1db,0xa071283249d20a0,0x3fca])
def t113 : BT := .nd (blockTree b118) [8,31,31744,1082401,2164802,4329604,8659208,17318896,32505856,33521664] (blockTree b119)
def t114 : BT := .nd t112 [8,31,31744,1015808,1083361,2164802,4329604,8659208,29224827,32505856] t113
def t115 : BT := .nd t111 [8,31,31744,1015808,1082401,2164802,4329604,8659944,10824010,32505856] t114
def b120 : List Row := readPages 116 [] (limbs [0x19741a022041980,0xb09a004a0c92749,0xc9fa75aae350ae2,0x6aceacaa89b2408,0xc3ced9b2ac52deb,0x68956d0337c870,0x6cd54941924e930,0x83249d2640d12b2,0x4e81a263aedaa92,0xbed8a5525064973,0xed3328434c90235,0x5f55494236064cb,0xa37d28492089afb,0x6f9549a250044ca,0xa2fb3741ec90634,0x4a7a065b5e366a,0x4da506493a3e4be,0xd20a7c9ca01cdbe,0x94020c4a107b249,0xd01554d9123e878,0xc14f2841ed33249,0x4da6a2743994028,0x3ca109c1e00de3b,0x7fc9d0e65084c29,0x926d28021766174,0xc5df24daa70430f,0x62f89be4b3ca80,0x40317bad36a2a61,0x65c1935729b5153,0xe0226c428a7ca50,0x7c81933ca9b4a0d,0x88226ad5127ca50,0x50811abe49b4a11,0xf8335a29f294192,0xaddaf826d28324a,0x7c9369424164811,0x841ec9274828354,0x940e0ba804a8732,0x3c52e1c8550e400,0x509384d93249510,0x861d07159562567,0xa066f91a3a8b223,0x18344ab69ca5e8a,0x526c2b4a0c92749,0x941924e93006894,0xd26a0d12b391936,0x26154526d283249,0x4da507c9924e81a,0xcca1098226bedf2,0x4da508a81933154,0x94a1248226bee3a,0x4da6894019326cf,0xd1f2748253c21f2,0x6a6f92a9283249,0x6fa506493a4c8f9,0x92749a8344af0fa,0x4895b9f526ca0c,0x3ea18986136493a,0x363eaa1f5410317,0x899366ea5092c11,0x66aedaa9284980,0xb64f39369ea0a0f,0x2aa879d05098525,0x6995f04898163ec,0x282533e9899420f,0x9b7d07b249d2508,0x941924e93006889,0xd2640d130c4c8fa,0x2578991f5283249,0x8e506496b4e822,0x7b2408d6fb4e925,0xa0818ba6478cc30,0x4c34185b1f4c8fa,0xbd7b85d68999eb3,0xb0326624fa94010,0x44d7d9e2ff4a11,0x784254e9259424e,0x263e991e2ff5050,0x6265083d9252412,0x9b249d2180d4cf1,0x6a7812a87d4a10,0x8e5083d924e90d,0xd2609183534c8f1,0x226c7d0ad283249,0x15a506493a4d422,0x92741112b84d8fa,0xda6c8c871283c2c,0x625473e2130a2d7,0xd071280317c3ab4,0xe2508a82133127,0x849c0c9afb4d8eb,0xe804126c8c8712,0x6493a3e49f1cc42,0xd1f24f8e6118e50,0x3aa89b49d2834c9,0x819924e905066ab,0x3aa9280318b6128,0x9a1924e811acf2b,0x6b154903179351b,0x4e8f92e81aa5792,0x14e7959d5494192,0xf4a0c92748293e1,0x48c1a26256b24af,0xc4519a2a506493a,0x54a10d3249d0344,0x3e4ba06a75a48ec,0xc49db6fa506493a,0x83249d1f2728453,0x68989e21453e52,0x62a469420f6493a,0xc93e39876120ab4,0xb0472841ec92747,0x52500e30538f62,0x1f07b15c5609023,0xc93e438e6210382,0x38f61c4a0c92747,0x5253a3e49f08c85,0x29c7b1582394192,0xb04728378c90437,0x942140850538f62,0x8032829c7b15823,0x6323d8ac11cc32,0x304171ec5608ea7,0x62f94deb0baced,0x78428cf1d059dbc,0xc14e3d8ac11ca10,0x15c560902394030,0xc93e3f03531f07b,0x9acf0a8acc92747,0x985924e8f927c22,0x30526552150e018,0x55e4feaa80c4a0d,0x6f954941bc084d9,0x92747c8453cef17,0xd37c2b04730c1ec,0x9420f6494908887,0x983623e98915823,0x33249d20a4f90e3,0x6493a086b702510,0x94ee14d91b15a68,0xbb4c9d1f24f9100,0x4d9d06f010bc9d0,0x92747c9744f8173,0x8500940f728378c,0x841ede01371ee50,0x1c05794030c14f2,0xc8064a65e14d87c,0x44a0de3249d20a7,0x7b7800de5085001,0x3e87894028c4a10,0x927401560981d36,0x8500144a0de34cc,0x44a0e2b7800de50,0x25084c01])
def b121 : List Row := readPages 116 [] (limbs [0xc93e398220400a0,0x34a10bc28c92747,0x29e5083dbc6980a,0xa8f83c873280418,0x5be4e941c5044eb,0x38f728429078137,0x85c7c0e65085011,0xa7c10c49d3d4a00,0x72cf2a04175be4e,0xa969e062f7adc12,0xb4a0d50226ca67a,0x83dc56f00a349c9,0xb07328021829e50,0xc9e5084e0f006e9,0xbb4c4e873284260,0x382184da4d94010,0x59e54082f26a6d5,0x6cd00c5f45cf24d,0x4da9e042f5ca6d2,0x549b2837e089a8a,0x449dc9422c084d4,0x6ca1178226cf6bb,0x772508c011326d2,0xd4a0d328414d64e,0xe4d8c5eb7949d3,0xb06c0a2a4d941bc,0x4a861d173ccef16,0x4a6c8da3328324a,0x64811345ed5352c,0x929208d65ba3a92,0x57c21aa6d51d24c,0xca319a9671941a6,0xad149b4a0de0226,0x93a7a941a65ac11,0x71fb2834cb98235,0x9ea508d9a6046b2,0x74f5284820898fd,0x93a7a9ba50064d2,0x6ca120b7808d72a,0x4da6e94019326d2,0x9274828154c224d,0x940113a6f28378c,0xfcb20c5d284969f,0xaae9f042f6c2512,0xfcf92834c089928,0x84d924e90c08a92,0x9128369da25be50,0x526d283789d2460,0x941a64e93004894,0x6ca0de032693a99,0x5253a08897c26d2,0xcf6bb93536a4992,0x73152834cb98235,0x62a9269992086b2,0x43780c9b1db1e4e,0x8e021326c8d8713,0xc9b1d9398a0e250,0x34be8d871344b20,0x4d91b0e29f9a019,0x73152846cd30235,0x9118a94238084d2,0xd4a1248226c76b6,0x9a20f6f011ac9d3,0x6ca12482264da0a,0x4da6894011326d2,0x6872004d0245a4d,0x15f160d749b2372,0x4da92649490c69a,0xd4f3daf2bb9358a,0xd4a0d32747c9540,0x941bc084d8c49d3,0xd0163c5f16a2a4d,0xb4a0de3249d1f25,0x55056a7e50064e2,0xd0ad2834c0c996f,0x83d925241224bf3,0xc98e094e6a5f650,0xc2c711426c92747,0x8c5a26296394020,0x1b1509b249d0634,0x42f5ed795a390b,0x7b4c08d58aa6650,0x394129b15354a10,0xa2936941bc4e8f9,0x834c9d2607c8253,0x941bc064d271f52,0x5a740912b53ea4d,0x66b273132834cb,0x67aae0626384d92,0x44c7d55b4f0217,0xc03263e9899421c,0x86b969f552ca11,0x3eaa215a9e83da6,0x10ad28434109b29,0x94236064d941f55,0x84701498faa9456,0x365a7d3122b0712,0x8d64e9f25093811,0x2a6d26ca1273780,0x6491279a6384c29,0x7b24a18244cfb2e,0x5242224b7544c70,0xb64fa9a2829420f,0x8426c92be0d1348,0x69819ae6e7d3132,0x94f273e9899420f,0x4ca107b24a4a0a0,0x6493a4301299f4c,0x30235624fa94213,0x6a6c49f52841ed,0xe25084d924e923,0xc93e3c0462624fa,0x49caa4a0d32747,0x552506f02935e57,0xf0462d173bc5e4d,0xb53cc92747c93e3,0x4141a2502df49a2,0xb592597e506493a,0xb4a0c9274918344,0x3e4ba06a756a322,0x6fa5d15a506493a,0x83249d1f2728353,0x3e4229e2156be52,0x15838a7a0f6493a,0xc4a10d04263ea4d,0x48c2299f4c48ac1,0x158389420f6493a,0xc9ca4f8362624eb,0x3c9a9b4a0de2747,0x6f13a48cf906a78,0xd0244add36a2a50,0xac9a9b53d30b249,0x9e9fd98a5069811,0x56253d49d4f0417,0x6fa62941bc046b9,0x249a9b53c085d36,0x992508699250c12,0x8434c929209125a,0x4e90506a69b4ab2,0xb81258126194192])
def t116 : BT := .nd (blockTree b120) [8,31,1015808,1082401,2164802,4329604,8659208,17318896,17333776,32505856] (blockTree b121)
def b122 : List Row := readPages 116 [] (limbs [0xd2464f822040380,0xcd141c4a0de3249,0xab43898650084c8,0x50714f8317b9519,0x9420f6f011aa334,0xc801280a164da08,0x5709b5148c8ae1,0x5253a08a7a15f16,0xaee474da5086992,0x8434d332411133d,0xc878ed8723b152,0x629369421a64949,0xd0362cf6b4aee47,0xdcc3283249d1f25,0x9769f042f702a8e,0x92747c9ca098954,0x64cf926d28378c,0x85ece7c93698650,0x6f011abe49b53e0,0x80816789369420f,0x456b453c49b0012,0x5253a04a7a16158,0x1893691a5083d92,0x8434c92929d1f21,0x6899ed769b1f52,0x624fa9421a69992,0x6d3d30c1e08d72d,0x9421c86811a9f52,0x6cc32803263e989,0x6494906a75a1f55,0xad0fa9369e9420f,0x4a6c7d4a10d0725,0x6c5a45775a67ac,0x9420f649494e923,0x7b241111363e838,0xa26c7584730ca10,0x27c730d01e08e35,0x4d9d0119974e8f9,0x92747c9540d12ee,0x1e0129d949b39ec,0x4d9546493a3e49f,0xa3249d1f24f8253,0x94197084c9b2cd2,0x50353bc1366f48f,0xf26d283249d1f25,0x3e49f1cc1315ded,0x94e5f4da5065d3a,0xfca0c92747c9540,0x1083a0d0248a6d2,0x941924e8f927c73,0x9827336cab22c6b,0x83249d1f25d13e3,0x414f900aa558572,0x9274051a506493a,0x84c0141012834cc,0x5ca107b4c04de50,0x7f96f1725008305,0xf3249d20a10d618,0x83c014659892509,0xa762e4a00c6250,0x16e686493a086aa,0xc9740992ea46d36,0x59012841ec92747,0x20480172500c305,0x293e0d4e187f96f,0x5a4a9d4a0c92748,0x941924e92308899,0xd0353bad194d85b,0xf2a9283249d1f25,0x4e8f93941a9e36d,0x94eeb7c93694192,0xa4a109b249d1f20,0x6493a4141299f4a,0x984623c5329420f,0x73249d20a4f8f03,0x4e821adc16fa511,0xb8ee14d91b9a192,0xba747c93e440353,0x2a812226ce807cc,0x5cd3673d924e8f9,0x92747c9745513e0,0x414f900aa6dca0c,0x9274051a506493a,0x84c01411f2834cc,0xb4a107b4c04de50,0x5bc8c1b2500c305,0xd20a09169c93de8,0x86a9e539283249,0x4d91b1ae686493a,0x1274829f21192f8,0xb0ee2705728324a,0xae5065d92046e6,0xb0572842208a0d6,0xae5083d97066e6,0x584b280a18358b6,0xb96c3c0d81a05a1,0x64942084c9b1f45,0x78028af6b44f977,0x3e80694028c4a10,0x927409551240900,0x41ac15ca0d332ec,0xdcd60ae5084c11,0x65c1a34a109c220,0x358c20ae5083da6,0xc07e16857280b18,0xf16e5b13a3a8ca2,0x9421383c11bcd25,0x5ca10987273582b,0x89f45b96c4e85a1,0x4d88f0ae50082f1,0x78560854e14622f,0xae61082f18c5e4,0x5cd0145f054da18,0xc2f5ca6d4511e1,0xbb936a288f0ae9e,0x78572837e109b1a,0x941e20a4cb7cee4,0x89af87a13623c2b,0x88b1726d284600,0x5c66a941a664942,0x854f2803278ed75,0x93654082eb3aa80,0x454e085f3cb9167,0x9de5065c2132cf4,0x32be0cd6c1b024d,0x86b68d02b7ca0d,0xad22e5be506996b,0xdcdcd33240cd6f7,0x9ba54064d6badec,0x3cdc089b0866d36,0x90597046acda6d5,0x7b4c08d62f4da50,0x9041132debd4dd0,0x74a00c9a2e5be50,0x9b848b5ab172df3,0xb46b48ba1d5bc06,0x19f4115332b6ad5,0x9ccb174a107b24a,0x6494241461a53b3,0x4f9028183f0b406,0xcb325bf6f8bdae8,0xc6169f205078317,0x409002649594038,0x34a09c5e6d41905,0x87a1d86e0400e0,0xf1343b0e42488a2,0x91fc7d20a812004,0x5aceadaa8a1a688,0xfc9317430ff3d0b,0xcd0f40cdd354d32,0x7a20f0c2d56d354,0x85f0dd032e4f501,0x65c29a27a80ca00,0xbe1368a0fd9a20f,0xd1f25d15409cefb,0xc1b0594a107b249,0x1905c0f81a94050,0x7a0c42f4bc22470,0x7b249d20a7c8064,0x4487894020c4a10,0x33249d00554d930,0x2765008312841ed,0x26a9a536])
def b123 : List Row := readPages 115 [] (limbs [0xc95439868040490,0x913b28426c92747,0x4da50042f419f87,0xa3dc0854e0c624d,0xc1536a0a61062ea,0xbd729b49b340317,0xc6acaa0936a7820,0xb51526ca0cb8226,0x93ca59420f69811,0x908a1e807281917,0xb2247e9f5278f43,0xab14bdadeaa28c9,0xfc8117430ff350c,0x6f011355b4dcd52,0x83c20c993693650,0x7881935bb26bd12,0x90326be24d7a250,0x44d5aa6c894a0f,0x503263c9e894213,0x44d5a9e526ca11,0x105359353694231,0xd80f6c9b28324a,0x9419257c11ae2d6,0x8482c90235a0936,0x4e923068926a6d2,0xd12caa093694192,0x6a6d283e4c92740,0x3ba6883c1135f72,0x6a6d28492089936,0x4da4d9a250064d2,0x381801cd0285aef,0xddf177a6c7749a2,0x9a20f64829a62b7,0x54efbbe135934e8,0x5ca0cba747c9ca1,0x4a776d149b11e1,0x4da506493a3e4e9,0xba74981f2114e2e,0x256a9b1f40eca0c,0x22250789924e822,0x8498089afb8bd36,0x78597086b1726d2,0x49a249a48807650,0x24d24403b283c41,0x765084c1935f71,0xeca11504263ea69,0x93821356a9b1f40,0x8d62f4d88807650,0x19f534d05284220,0xb20f6494241442,0xbdb0b80d333d46d,0x12687d4a0085efd,0x6493a3e49f1e013,0x928410d62e4da9e,0xae77722a925ca0c,0x669369419257c11,0x83249d1f2550353,0x3941a9e2f26aa92,0x7ad36941924e8f9,0xd1f24f90e118ae3,0x2a6cff11f2832e9,0x6493a3e4aa06a78,0xf8462c153693650,0x2ca0c9274829544,0x48c2a263b64a749,0x4d91918e506493a,0xd1f2728653be2dd,0x7a6c478672832e9,0x414f906a783d671,0xaf13a5da5064942,0xeca0cba74918644,0x256e9b514440660,0x4da9e951924e812,0x1cc52832e0cd64a,0x18e9e0a2e9b37a3,0x10544bc1368bc88,0xa514444b328324a,0x92ea7042f82dc8a,0x834cc92be0d1154,0x9402135aecd2df2,0x85f095be8a18e59,0x69811ab349b54e0,0x809165e56f9420f,0x8d6940c38b78072,0x4141a9e5f6d5ab6,0x4e9009420f64942,0x603c01ca0305b1f,0x9a74ff200368c81,0x83c312e578edf77,0xc131d4e5e83fe50,0x841ecba46150f0d,0x15f17da6d451fb2,0x6493a3e4ba2a81b,0xf03536f95423e50,0xb37d283249d1f25,0x4e8f9394129e3a9,0x483539353694192,0xa49b283249d1f27,0x4e9053e41a9e0ea,0xd12bc4e9be94192,0xb49b283249d2460,0x84d924e812256e9,0x84340899be55250,0x96650064d26a6d2,0xf4c4085f05551be,0x93536a7818ba6cd,0x2aa926d4e085eef,0x54d953ca5084c31,0xd32414d2dec1adc,0xe5909ac98744a10,0x4e8f93a4e506c57,0xd4f0a8b93694192,0xb4a0cbb249d1f20,0x94211044d7dbe49,0xb4a928042693536,0xa9c10be11673e49,0x8422c905347ad36,0x15f7664789b1fb2,0x942116493a3e413,0x7b2e0d10fa9369e,0x1db27d4494f4a10,0x3ea5083da657c2a,0x28552d1eb45e56f,0xf02b2841ec92848,0xe8248e3a991e2f,0x6493a3e49f1cc42,0x360a71ec469420f,0x8ae2408d280b18,0xe978410f83d8c83,0x4e8f927c1a99885,0xd4d5474c8f94192,0x1ca107b249d1f20,0x27c7306c47d2a81,0x93679941974e8f9,0xb49b28378089b10,0x4e8f927c7804c49,0x983715524d94192,0x834c9d1f24f8f03,0x6f0113633174f52,0xd1f2094d368ba50,0xab127d4a109b249,0x3e85b9420f69819,0xd1f24f90e118989,0xd4be9b11f2832e9,0x6493a3e4aa06a78,0xf8362c693697e50,0xb4a0de2747c9544,0x3e8f904a77c49a9,0x912489d6506993a,0x72df2834c9d2181,0x84d9965f925d31,0xc92e95be2e94213,0x8ca0d332e9d0244,0x4da506a81935431,0xc4a0de0426c7631,0x6fc21345e9b1100,0x89a8a8bc8806250,0x44d50c67284260,0x804268bd3694214,0xbe3518cf231cb32,0x5e2f4d81898418,0x45e9b0c60c53e1])
def t117 : BT := .nd (blockTree b122) [8,31744,1015808,1082431,2164802,4329604,8659208,17318416,17318896,32505856] (blockTree b123)
def t118 : BT := .nd t116 [8,31,1082401,2165730,4329604,8659208,32505856,33522687] t117
def b124 : List Row := readPages 116 [] (limbs [0xd1f24f8e6040480,0xb1100c4a0dfb789,0x4da5084411345e9,0x8312a4a00c9a4d,0x8b936a9c10ba6d4,0xb4a108b24a18244,0x9420f65c11acb68,0x8b24a482448bd07,0x65c11ac9a9b4a10,0x904448bd369420f,0xec9c7eca108b4cc,0x83da665c22265b8,0x94f01bfe313f650,0x3ca107b24a19f40,0x4e8f92a81314b15,0x89a4d4da506f192,0x42e9b49b30ca00,0x61f21189369369f,0x7af928426c92748,0x83da6086b925d2b,0x14f24ba57b5c650,0xd4a109b2ec92741,0x84411ae7d8eb127,0xb83443eaad98650,0x49f435ca107b4cc,0x3ea5083daa046ac,0x9cc32841e0cd536,0x942130e4a7d55a0,0xcdf1d624fa89415,0x8422c9292150f3e,0xa5a19eb129b1f52,0x3e9899420f65c31,0xc0271b66cfcf536,0x83249d1f24f8fc3,0x4e8f906a726c5d2,0x3ea2e15a5083d92,0xa032088000485b0,0x83249d1f24f8e61,0x9ca679564b8b72,0x1cc340641100405,0x286506493a3e49f,0xf8e61a032088040,0xb25283249d1f24,0x4e8f927c730d019,0x1ec380625083d92,0xc831280919330a7,0x414e3e0f61c8700,0x6411010050ade5,0x6493a3e49f1cc34,0xa03208810028650,0x83249d1f24f8e61,0xd0190440c01432,0x941924e8f927c73,0x98680c8220880a1,0x94a0c92747c93e3,0x27c730d01e0642c,0x25c56941924e8f9,0xa03e1e0ce5330a7,0x83249d1f24f8e61,0x614e4b9102b0312,0x1cc340882419ca6,0x62506493a3e49f,0xa0581a0ccc29c56,0x83249d1f24f8e61,0x29985392e2b0312,0x4e8f927c730ec87,0x97e4e8c41894192,0xa0601a0e7e9f67b,0x83249d1f24f8e61,0x29985392e2b0312,0x27c730d0340d067,0x15818941924e8f9,0xd0474394cc29c97,0x83249d1f24f8e61,0xee86614e2b0472,0x6493a3e49f1cc44,0x29c9723c5608e50,0xd1f24f8645394cc,0xa4203d8d611b249,0x27c731241ba6a8a,0x29c56941924e8f9,0xc93e398a01dd0cc,0x78ac11ca0c92747,0xcca729985392e4,0x9420f6493a3e49f,0x38ccc29c7b1ac38,0xc87012033281319,0xe0f6368d62e8801,0xd9585414e4810a3,0x19c3ba2a86f9b86,0x941924e8f927c73,0x330a725c8f15823,0xc93e398e615d0e5,0x391e2b4a0c92747,0x27c7806ca729985,0x29c56941924e8f9,0xd1f24f90e1994cc,0x391e2b031283249,0x27c8810aa729985,0x29c8f159924e8f9,0x86a18551d059ccc,0x617e5391e2b4a01,0x3e49f2243b29ca6,0x23c560e2506493a,0xf8565394cc29c97,0xc4a0c92747c93e4,0x8ac729985391e1,0xe2506493a3e4aa,0xc98e1958cc29c56,0x78ac1c4a0c92747,0x3942ab1ca6614e4,0x23c38941924e8f9,0xc9e60d58e5330a7,0x614e1c4a0c92747,0x6493a3e4f906ac6,0xd0547330a70e250,0x38d61c4a0c92747,0x4e9050e8e719985,0x27c6b17c3894192,0xd218191ce3330a7,0x38d61c031283249,0x4e9230c8e719985,0x29c9f1ac3894192,0x927498054738ccc,0x1998538d61c4a0c,0x941925cd3a0e8e7,0x330ae2107b1ac38,0xc4a0c92f41ce0e3,0x19986114e3d8d61,0x8607b1ad9208307,0x58712832414a567,0x65c3149c6538f63,0x330a71ec6b0e250,0xc031283781ca4e3,0x49c66614e3d8d61,0x1ec6b0e25072829,0xc4a0f0862938ca7,0x49c66614e3d8d61,0x1ec6b0e2507c829,0xc4a105062938ca7,0x49c66914e3d8d61,0x1ec6b0e25082c39,0x7862938cdb330a7,0x614e3d8d61c4a10,0x1ac389a040d1c66,0x38cde36ccc29c7b,0x49983d8d749031a,0x1ec6b0e25084431,0x84281ca4e3330a7,0x614e3d8d61c0312,0xe2508682949c66,0xe862938ca71ec6b,0x614e3d8d61c4a10,0xe25088c2949c66,0x8862938ca71ec6b,0x914e3d8d61c4a11,0xe2508d83149c66,0x4a4e3330a71ec6b,0x38f635871284821,0xe2509383149c65,0x464e3348a71ec6b,0xe8801c8700cca04,0x810a3e0f6368d62,0xf9b86d9585414e4,0x1ec6b0e2500a346,0x58712a051a36ca7,0x98430d1b6538f63,0x36ca71ec6b0e018,0x38f63587131061a,0xe2630a34739b65,0x4061a36ca71ec6b,0x19b6538f6358713,0x1ec6b0e2820a347,0x587149051a36ca7,0xa7830d1b6538f63,0x38cdb29c7b1ac38,0x38f6358714f851a,0x1ac38a9c28d1b65,0x3cc62864db29c7b,0x43a0d22ee94a50b,0x9a0e8ccc529c6cf,0x174580e4380640c,0x1e4751b46b19461,0x290a0240851f07b,0x370db31cc32a0a7,0x865675952246cfd,0x2f0aba5cb45042,0xccd2ffbbeeb3a4e,0x1ac5d0e419a4878,0x2a0902147c1ec6d,0x866b1ac29ea74df,0x39b6538f61c53c2,0xc4bf26c5cd2252b,0x7407b1ac1865c38,0x841e18a74eb1a18,0x1998538f6358712,0x5c140025032327,0xe4380a02407019,0x1ec6d1ac5d15c40,0x338cd2a0a72147c,0xe06189e536370db,0xe658e82ce35830d,0xe0189420f0e539,0xc64e3330a71ec6b,0xc8700f0320c4a05,0xe0f6368d62e8801,0x414e481184490a3,0x7a6c6f9b86d9585,0x59c7b1ade10c30b,0x141e24a2f8ad1d0,0x25e831e6318ad4,0x8c420c41cffb4ea,0x59e181ec6b])
def b125 : List Row := readPages 115 [] (limbs [0x98680c822048790,0xc046c92847c93e3,0x4c30e814e3d8d61,0x1ec6b0e25083c31,0x4a06064e3330a7,0x40480e0320b8280,0x68d62b8801c8701,0x69505390a3e0f63,0x3aceaa1b86d99c6,0x8607b08d9257c21,0x38712841e10a567,0x66501832719985,0x29c85100390e02d,0x9da48b8dc36ca8,0xed687ec30c92e61,0x9ba5083d92068f5,0xccdc3064a71ec38,0x8150538f8200720,0xc4dae5b92df1a65,0x8051959e1890410,0x445cb3aa83d8712,0xe4380666e94049,0x5528134c7c1ec40,0xc81801001372a18,0x8801c85c0f83c0,0x895e438f83108a2,0xd340e63365d96a5,0x7aceaa26c891fa7,0x43a4e8396df314b,0x54d32fc9b173fcf,0x3f69204314cd033,0xc4d107b2410da6f,0x2a83a2cde7e8ac1,0x7407b08d924e8f9,0x78429d3ac5b1218,0xc998538f61c4a10,0x64170500094098,0x15c390e0280901c,0x334a829c851f07b,0xc9ca1515544d8ce,0xc0f635846c92747,0x1ae5083c214acf0,0xcca04864cc29c7b,0xd8da358ba2005a0,0x414e4a120428f83,0x2c9b171b86d9585,0x139e16493a3e432,0x4a2fdaf56786056,0x6a08ab07131c1e2,0xc416dfb4c9f2568,0x59e181584e93820,0xc0f62b09d280719,0x83c213adeaa26c6,0x461127a07b15a63,0xd4d23d8ac235041,0x4e8f927c780aa87,0x741541ec3806192,0x92747c93e438554,0xa635892ceff0f6c,0x6493a3e49f22022,0x48554551fe1ec38,0x5870c92747c93e4,0x27c23a2a9080f63,0x9420f6493a3e4e5,0x8171938ccc1ec23,0xe86216848118332,0x39304810a3e0f62,0xb2a86f9b86d9505,0x2d394ccc0b7ad09,0x1cd924e9233e42a,0x78829ad1567407b,0x614e3d8e611ca10,0x940f0c9c46d1b06,0xe82d0902306409,0x1cc541404811040,0x270982147c1ec74,0x364d8300bd2a0a7,0x55129479193f4fa,0xb0ace53249d0536,0x94048cdfb5eacb0,0x731be5d96549554,0xd41e10e1fe76dd4,0x49c4538ac11ca10,0x1ec5608e9e94031,0xb4340c60e2360a7,0x66502632e82d02,0x15c561002d09023,0x374d9360c41f060,0x3ea7e9f67b9e273,0xf1782b047280518,0x1582398840caa8f,0x7f9676f9542f07b,0x6848118334f1619,0xe0f6300ae2b0801,0xc1885e978561043,0x6d1540aa86e9b26,0x6f96715a5408315,0xb0460c4c2146312,0x15a620630aa4302,0xb04734051859e18,0xa0840c2a8ff1782,0xc7efeafd547f856,0xa0ad490318d4b4d,0x625065c393b7ca,0xb09fe6f8bc15823,0xa1780c4a0de0827,0x3e7795e378bb7ca,0x858a715a0f72821,0x908c1c4a0246565,0xcb44c227493a027,0x1ec56a0a0f084ef,0x1ca118852755210,0xe6caa3fc5e0ac1,0x1ec5608e5064942,0xf90267f9be2f0a7,0xf0320a01200324a,0xa37ed22ce3a0ae0,0xc687805fb7c57b5,0xc65bf5a0a783c18,0x5a120460cca03,0xc9b058150538f83,0x5c31152d0dfb6c6,0x78190240200250,0xc82e0b42408c1f,0x21c7c1a86218045,0x5a1a4668c92f4bc,0x55136448fd3e99d,0x701be67d8a6256f,0x9aa698ba187a1d0,0x8daada7299a2a81,0xe0ac11ca0c92d61,0x5cc21b63aaa3fc5,0xaf0fd7f82394192,0xf0f73741ec90336,0x7f87ba0830c2a8d,0xd0517d331faf8fd,0xc5f1a03a0b39fb0,0x49e6f3f42394018,0xe1faff0472846c1,0x8e50904193e3b5,0x1cdd280527551fe,0x1e2eaa3fc538f61,0x7819050090026e,0x6f9542607c0b424,0x90717c76feaf1fe,0xe67d7db7caa1fb4,0x83d9248c29ae3b5,0xc6340be1d0558fd,0x106b359fa2b4a00,0x6f8fd08e6883d92,0x5531dafb3ebed54,0x1ca0c92747c9541,0x22c8ff37c3d8ac1,0x9420f6493a3e4e5,0x1f06015c5610019,0x364c42c0ac2a0a7,0x4623e899ffa468f,0x501201002004a0f,0x905c0f83c0c8160,0xf0b22b8ac228801,0x90dc350cc310c02,0x694443906410f83,0x93d66498a6217a5,0xb2247e9f54a2d0f,0xf32ac5312b7aa89,0x7430ffbfcfaba0d,0xcd1540cdf3549b1,0x83d92066d56d394,0xc84543f69c1ee50,0xf0ad283249d2607,0x6493a0a8b5e1f4f,0x8607b0e0189860f,0xd0f61c5041460fa,0xe21a0c2f8faa87,0x62f8ad18959cfa,0x3b127d07019ca01,0x3e9fe0e2508d829,0xc4a1270427beebc,0x83c4132a8ff16c1,0x3cc560e03406682,0x929215171f61554,0xd3123d8712841ec,0x83d9257c31ae047,0xad2f8621673e87b,0x19f4c48f7280318,0x4e8f927c730e82b,0xbae18740a708d92,0xa26d2f801280619,0x3e49f0aa93cacea,0x7f9be1ee506493a,0xf90e398563c4aea,0x3c303db249d1f24,0x27c8806a982dc0b,0x97e1829d924e8f9,0x92747c98e4f8854,0xae4b7c568b1c30c,0x97e501633a1e6d9,0x72d9d5c1634791c,0xc8c55a729993a31,0x71283249d2187,0x9b40cfae47e9f53,0x8ad41c9f19be8f,0x11a5083dbc6493a,0x1ca05464e23307b,0xae2b090230481,0x90c410f83d8c83,0x3a6c6e9b26c1505,0x8520f04712fadeb,0x3c280860a71ee50,0x15c2494058cba0b,0x2a0821f07b19060,0xdca00c620e7e4dd,0x11a9e163356cbe3,0x9e65f9362e360bc,0xf8919ab68aa067a,0xf9783d8ac230474,0x95028c2deb3a6d2,0x462e0b3a5f59c56,0x7e95a4cbf56cc61,0xab65f0e2920631a,0xe8f6230314f0818,0x831455030c55a5,0x49d67ab45611a9f,0xf8f62b0472832e1,0x9420f6f091bd5b2,0x1906015c4811824,0x310b02b0a829c7c,0x82d6f4d8dd364d8,0x480400801283a18,0x705a1203e058140,0xb8902308a200641,0x30c8310c02f0b22,0x3906410f8370d43,0x217a5e15a531444,0xd2cf2dcb06498a6,0x4adeaa26c891fa7,0x73d0e837ccab14c,0xe533455033149b1,0x14])
def t119 : BT := .nd (blockTree b124) [9,31,992,31744,1015808,1082401,2164802,4329604,24895223,32505856] (blockTree b125)
def b126 : List Row := readPages 116 [] (limbs [0xf8e60c822048290,0x93d1284289d1f24,0xab65f94231044e8,0xd83128324a10636,0xc8d8c55b2f94e3,0x4e0a79420f64949,0xf8936ac67e8d28b,0xc55a5e83128324a,0xb67198e45455030,0xa707b941925ac21,0x8324b98436c765f,0xc6d96cbe7e8f72,0x3f47b15a508d992,0x84820c9f2dc765f,0x940393d5b2f8ad2,0x9362e7fa5f1ee6e,0xe8af490917ceb34,0xee03a0e7d37cbe7,0x83d924301a2e5b8,0x505549bcfd08e50,0xd831283249d1f25,0x31c1aa63156cbe3,0x860a783d924e8f9,0x5ac653ca0186563,0x6483934f727462e,0xbe1cb58cfd1ee0f,0xd8ad280418ad353,0x3e4e514a87ed383,0xab4bd062506493a,0xc8319c428aa0618,0x9274981f2115322,0x2e5b2f9f43dca0c,0x8e6383d924e822,0xc53c18625fab47b,0x39f5568f62b0660,0x158330625086839,0xb0627c79893e87b,0x6b127d0f62b4a11,0x15a50938193e7d9,0xb4c7078626ab660,0x2e7d97324893cc2,0x15a5083d9252422,0x92be1514fa6247b,0xd3123d8312841ec,0x3e49f1e0331e6e7,0x5505608e506493a,0xc93e098ee0b365f,0xa3fd28428c92747,0x97c239421a064ea,0xc03130ca0189ead,0x63182dc0aa4201,0xf0918ab5fe15a62,0x73fd2f96e478ad4,0xa7c28c6358949b1,0x8995497c8f0e018,0x1aa8caa25284281,0x86992126b5ed799,0xcfe64968fd0e650,0xc8953cb71dbff40,0xb87328434c92747,0x6e3cc49f52f0c82,0x1cc340781b967d9,0x741366493a3e49f,0x92747c93e0d52eb,0x8c77537c9b4a0c,0x941924e8f927c73,0xa0572b3acd97d36,0x92747c93e398841,0x4e3588ba0b38f6c,0x29c7b0e25083c21,0xd8721c4a02464cc,0xc3fc9b150538f83,0x6493a3e49f08a90,0x151be5505608e50,0xc4a107b249d1f21,0x1cc2b19f4df0f61,0x1ed924e8f927c7e,0x40254d130559e18,0xb3a0c92747c93e4,0x4e8f92e89f04e89,0x64cc29e5083d92,0x414e4e0f83dca03,0x3d0b7ad0aa26c5,0x4e9053e4222d333,0xa6bdad13e74192,0x292500e332841e0,0x4d9284951c448fa,0xb4a0c92869d0946,0x93dccab128da329,0x69992028f2dc5ef,0xbca02064cc9420f,0x4c9cb7ace9b1902,0x9421383c01c4d53,0xcd68b3ba1098318,0x689983205794040,0x802185d16869da6,0x4daa7083326a6d2,0x3ca810625f59e4d,0x98420c68988c9ab,0x40318c16eb4da18,0xa4810c5729b49b3,0x526d4f03184da4d,0x59e8aa9c10c6354,0xbd1526ca0cb8227,0x29c579420f69841,0x5ce4f93a4832ca8,0xf12c2b801281f18,0xd49eb3c9d2414c4,0x4adeaa26c891fa7,0x7430ff3d0cab14c,0xcd534cbf29ca31,0x6f0113d5b4e5334,0x83c20c9d3693650,0x7c8213df0f426d2,0x45f55ad53644a50,0x7d7ab3a24f44261,0x9d9544a5004318,0xc56a8949b284541,0x9353694231044f7,0x549b28324a10436,0x64943108d60d814,0x5291641ce89420f,0xf8336a7a7899d5f,0xb5db4526d28324a,0x935369424164811,0x7c9a9b4dd280527,0x3f6920a2f845e17,0x28d35be6b593536,0x440c2b800c92748,0xc58d6257b5a27c9,0x83c18c65992dfb7,0xbca01c66b44fa06,0xc228a027c9d1822,0x15c550025044309,0x471284949e1f07a,0x551384d9123e92e,0x7a1d06f99562567,0x9a65f9362e861fe,0xa7299a2a819be6a,0xf224f441e185ead,0x94010c57ba065c9,0x927491834562d12,0x88b4526c3dca0c,0x4d87b941924e930,0x93249d0445be24d,0x3e397dc9a9b4a0f,0x4da4d15a6883c19,0xa390b3b15098517,0x62a6a94010c65d5,0xc49a9b4a1150427,0x15a50924193df77,0xb4d128032793536,0x268162f26a6c2,0xae93646e4d15c56,0x90717ccefbbe2c1,0xc5795ac9ac526d4,0x9420f69811b5f77,0x441ec9053562a6a,0xa5f75ca6d269fb3,0x941924e8f92a812,0xd1f25d0b64a2a4d,0xe0f62bca107b249,0xa50ced9745414e3,0x250463145cda8,0x2587c1ec7215c55,0x3f4fa981687a5db,0x629895bd544d912,0x7f9f37a1df6f995,0x9be6a9a64d8ba18,0x78327ab699a2e81,0x48ac24183dca10,0x5f6af9420f6493a,0x83249d1f2728254,0x4c0f908a94526d2,0xad5363ea506493a,0x83c2c9274111755,0xa2f8e5f726a6d2,0xc3ab4625673ea13,0x84ec49f5280218,0xbeeb54d8fa9422a,0xb49a9b4a1270227,0x3e87b9420f69819,0x4d052841e14d989,0xc89a468d6c9f53,0x3d66983d924e905,0xaf70bad133])
def b127 : List Row := readPages 115 [] (limbs [0xf8f01a022048390,0x6aa9283249d1f24,0x3e49f21c231e892,0xba9367fa506493a,0xd1f25d13e118f05,0xeb7caa0ad283249,0x6493a3e4e506a98,0xc8354c1e4d4da50,0xd37d283249d20a7,0x6493a48c1a2d789,0xd0345add3693650,0xfaa8df4a109b249,0x4da4d9421a044f8,0x2aa8ff4b3280427,0x4d9be98810c6898,0x43126a6d4f0218,0x8426189954936a7,0xee0d5e2a8caa252,0x3f650869920a6b5,0x28354be2b593136,0xd4092841ec92748,0xe40094058be3e9,0xb0abc4e9fe4947c,0x841e189b2bc76fb,0xed798ea74c5a232,0x83d924e92306a95,0x80c174da4d15a50,0x52323e0ae2b0012,0x85f77c5815c26d4,0x3f65083d920a6b9,0xd0844be2b74da41,0xaaa8c54a109b249,0x365b8edf75ed78d,0x91d8a4da5086839,0xd0363beef8ad2b5,0xdca107b249d1f25,0x250182eaa3b63,0x76dbe5507c0e419,0xc9b52c771bbeebc,0xa308890ad2841e1,0x4e842257b5e606a,0x6cd7d5525083d92,0x98f51cb6fbaf6bc,0x841ec92747c9ca0,0x250122f26a6d2,0xc22fbad68a7c936,0x841ec90535c870a,0x25f75ac789b1fb2,0x4da5083d924e832,0xd8efbad2b58e98a,0xf4a107b249d1f20,0x84c3935687d49b4,0xaf31d625543ea50,0xd4a10d0826c0afb,0xdd6b5a5f0c4a6c7,0x6493a4142a9e917,0xc75323c5fe9420f,0x7b249d246214efb,0xc26c75b121c4a10,0xe81b968d7dd697,0x941924e8f927c73,0x9274111711a2a4d,0xe56926b152841ec,0x3e49f1f87306e55,0xab64d1ee506493a,0x841ec92747c8454,0x8c6c49f43d8ad2,0x941924e8f927c87,0xf8463c6acd4da5f,0xdca0c92869d1f24,0x52451b67d554b63,0xaee4d4d87b94192,0xd0b3dccf30c8715,0xb2243dca1078627,0x64821b67b8a5769,0xcb71da964e941a6,0x3c9a9b4a0de0227,0xab66108e5084c19,0x3c9a9b4a10a0227,0xc465fa2a5994021,0x726d56cc20c631a,0x861369369f04316,0x69821b55b2fd4e0,0xa96511ec239420f,0x70f82b801280d17,0x56518ee333d54b2,0x6f011b69f9f65b9,0x807174da4d9420f,0xc56b4549a9b0012,0x7a25084c2936857,0xa0726cbb1d65512,0xedf68932a9b4a10,0x64943048b7c56b7,0x4824596eaa9420f,0x2c9a9b4a107b24a,0x3f65083da664832,0x1532dc7701bfe4e,0x54a107b24a4a741,0x6482a2e7b5da6d3,0x9398a0e25083da6,0xcca1098826cb71d,0xee5d96cd52fb141,0x9420f69839ae7d8,0xadb2dcba6a9118a,0x841ec92921d131d,0xe5695dc9ac526d2,0x5253a3e4331e7b5,0x3e87b15a5083d92,0x332415173daed36,0xeb127d0f72841ed,0x9865083c19b65b8,0x8426189ab43eaad,0xf65b8eb127d4bf2,0xe65083da6106b9,0xc9b1d624fa8f456,0x841ec929219132d,0xdd699eb129b1f52,0x27c730e83409035,0x4da4d941924e8f9,0xf8f0398372baeea,0xb45d283249d1f24,0x3e4aa27c1b1d9a9,0xbe24d4da506493a,0x832ec92747c8554,0x3df717a6c5b0572,0x9e4d4da5084411,0x726d408572a4a01,0xda2e4daa704316,0xb16c15ca107b2e1,0x300694080bc5e9,0x2408f0e4340b42b,0xbc2edad68a8bd36,0xcca1088826beef8,0xadfb7da6c893d01,0x9421164829adf15,0x4d6f8b324d4d8fd,0xb4507eca107b2e1,0x3e4aa04c77c5969,0x935369420f6493a,0x126d26807280917,0x362b7ddf177d6b4,0x4d8f26565083c39,0x90535c52b5bf6fb,0x426b269d12841ec,0x6493a3e43a9df76,0x625363e82494211,0x7b2e20d6fbad6f8,0xb1f4c48480eca10,0x28bc85b35adf09,0x3e49f1cc3406411,0x6414030006493a,0x1ac5d1002d0901e,0x2b0a02407c1ec6d,0xbe2bdad21874167,0x60f635c1e1866fd,0x94120d568b3c306,0x17456100390e019,0x2147c1ec6d1ac63,0x334cc2b0a829c90,0x398e438cdf350d0,0x5a18a5bd123f4fa,0x9b65f551149ca4d,0x600400801284719,0x703e0f0320701a0,0xb88a208801c8701,0xe0f6368d6310ba2,0x51124390a418fa3,0x39344b1244811c4,0x89945895a561505,0xb1c2701be6e1b66,0xf3a52fadeb3aa89,0x91fa7d55b26c5cd,0xc3fcf432ac53128,0xcd1540cdf354d30,0x29c7b83c38c5394,0x466fdaf567449e8,0xaa24538f61c4a01,0x3f4a783d920c4ec,0x80519be34074167,0x2cde7e94e3d8712,0x13a0f6493a3e442,0xad18959cfa29c56,0xb09c234a01c66f8,0xec87d4d2538f62,0x9420f6493a3e49f,0x551fe360a715823,0xa012004a068631f,0x5a120460f0320,0x10e8360ae2b0a02,0xa1885e978561504,0x3e3b7dd78ff37ca,0x1ec5608e5083c49,0xaf6fbaf15465512,0xd8472841ec90a36,0xe5f79f37caa1fa3,0x4e8f914a98edfb5,0xe0340665083d92,0xaf31d625543e87b,0xd1f24f8e615cefb,0x38f61c4a107b249,0x2502e3156cbe5,0xe42d0781905009,0x1ec741b05012040,0x97cbd2b0a82087c,0x78627cfb2dc76ad,0xeb2a893d03dca10,0x9420f64851b65d8,0x9be5f3f47b15c56,0xc8b54cb71dd033e,0xa0332841ec92747,0x49f52f8f62b8ac1,0xd014167d96e3ac,0x83d924e8f927c73,0x4a01c624d4da50,0xddf15ad1526a6c0,0x449e89420f0e4f7,0x4daf8ad6fdbed36,0x6a6c7eca107b241,0x6493a108b7c56b2,0xad64d629369420f,0xc8754beef8af2b4,0xb1f52841ec92747,0x5f75ad697c3129])
def t120 : BT := .nd (blockTree b126) [9,31,31744,1015808,2165730,4329604,8659208,17318416,32505856] (blockTree b127)
def t121 : BT := .nd t119 [9,31,992,1015808,1082401,2164802,4329604,17333776] t120
def t122 : BT := .nd t118 [8,1015808,1082401,2164802,4329604,8659231,32505856,33553439] t121
def t123 : BT := .nd t115 [8,31,31744,1083361,3115074,4329604,8659208,17318416,32505856] t122
def t124 : BT := .nd t108 [8,31,992,31744,2065441,2164802,2194498,4329604,8659208,32505856] t123
def t125 : BT := .nd t93 [7,31,1015808,1082401,1083361,4329604,8682760,32505856,32573506] t124
def t126 : BT := .nd t62 [6,1015808,1082401,2164802,8682783,8683496,32505856,32641156] t125
def mT : BT := t126
def mP := bigStep 33554431 Y_ PD_ PM_ G_ mT
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb0 : Covered mP (blockTree b0) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb1 : Covered mP (blockTree b1) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb2 : Covered mP (blockTree b2) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb3 : Covered mP (blockTree b3) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb4 : Covered mP (blockTree b4) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb5 : Covered mP (blockTree b5) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb6 : Covered mP (blockTree b6) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb7 : Covered mP (blockTree b7) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb8 : Covered mP (blockTree b8) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb9 : Covered mP (blockTree b9) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb10 : Covered mP (blockTree b10) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb11 : Covered mP (blockTree b11) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb12 : Covered mP (blockTree b12) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb13 : Covered mP (blockTree b13) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb14 : Covered mP (blockTree b14) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb15 : Covered mP (blockTree b15) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb16 : Covered mP (blockTree b16) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb17 : Covered mP (blockTree b17) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb18 : Covered mP (blockTree b18) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb19 : Covered mP (blockTree b19) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb20 : Covered mP (blockTree b20) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb21 : Covered mP (blockTree b21) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb22 : Covered mP (blockTree b22) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb23 : Covered mP (blockTree b23) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb24 : Covered mP (blockTree b24) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb25 : Covered mP (blockTree b25) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb26 : Covered mP (blockTree b26) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb27 : Covered mP (blockTree b27) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb28 : Covered mP (blockTree b28) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb29 : Covered mP (blockTree b29) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb30 : Covered mP (blockTree b30) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb31 : Covered mP (blockTree b31) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb32 : Covered mP (blockTree b32) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb33 : Covered mP (blockTree b33) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb34 : Covered mP (blockTree b34) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb35 : Covered mP (blockTree b35) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb36 : Covered mP (blockTree b36) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb37 : Covered mP (blockTree b37) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb38 : Covered mP (blockTree b38) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb39 : Covered mP (blockTree b39) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb40 : Covered mP (blockTree b40) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb41 : Covered mP (blockTree b41) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb42 : Covered mP (blockTree b42) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb43 : Covered mP (blockTree b43) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb44 : Covered mP (blockTree b44) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb45 : Covered mP (blockTree b45) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb46 : Covered mP (blockTree b46) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb47 : Covered mP (blockTree b47) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb48 : Covered mP (blockTree b48) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb49 : Covered mP (blockTree b49) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb50 : Covered mP (blockTree b50) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb51 : Covered mP (blockTree b51) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb52 : Covered mP (blockTree b52) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb53 : Covered mP (blockTree b53) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb54 : Covered mP (blockTree b54) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb55 : Covered mP (blockTree b55) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb56 : Covered mP (blockTree b56) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb57 : Covered mP (blockTree b57) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb58 : Covered mP (blockTree b58) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb59 : Covered mP (blockTree b59) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb60 : Covered mP (blockTree b60) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb61 : Covered mP (blockTree b61) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb62 : Covered mP (blockTree b62) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb63 : Covered mP (blockTree b63) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb64 : Covered mP (blockTree b64) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb65 : Covered mP (blockTree b65) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb66 : Covered mP (blockTree b66) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb67 : Covered mP (blockTree b67) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb68 : Covered mP (blockTree b68) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb69 : Covered mP (blockTree b69) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb70 : Covered mP (blockTree b70) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb71 : Covered mP (blockTree b71) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb72 : Covered mP (blockTree b72) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb73 : Covered mP (blockTree b73) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb74 : Covered mP (blockTree b74) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb75 : Covered mP (blockTree b75) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb76 : Covered mP (blockTree b76) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb77 : Covered mP (blockTree b77) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb78 : Covered mP (blockTree b78) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb79 : Covered mP (blockTree b79) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb80 : Covered mP (blockTree b80) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb81 : Covered mP (blockTree b81) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb82 : Covered mP (blockTree b82) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb83 : Covered mP (blockTree b83) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb84 : Covered mP (blockTree b84) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb85 : Covered mP (blockTree b85) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb86 : Covered mP (blockTree b86) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb87 : Covered mP (blockTree b87) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb88 : Covered mP (blockTree b88) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb89 : Covered mP (blockTree b89) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb90 : Covered mP (blockTree b90) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb91 : Covered mP (blockTree b91) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb92 : Covered mP (blockTree b92) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb93 : Covered mP (blockTree b93) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb94 : Covered mP (blockTree b94) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb95 : Covered mP (blockTree b95) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb96 : Covered mP (blockTree b96) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb97 : Covered mP (blockTree b97) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb98 : Covered mP (blockTree b98) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb99 : Covered mP (blockTree b99) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb100 : Covered mP (blockTree b100) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb101 : Covered mP (blockTree b101) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb102 : Covered mP (blockTree b102) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb103 : Covered mP (blockTree b103) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb104 : Covered mP (blockTree b104) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb105 : Covered mP (blockTree b105) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb106 : Covered mP (blockTree b106) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb107 : Covered mP (blockTree b107) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb108 : Covered mP (blockTree b108) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb109 : Covered mP (blockTree b109) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb110 : Covered mP (blockTree b110) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb111 : Covered mP (blockTree b111) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb112 : Covered mP (blockTree b112) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb113 : Covered mP (blockTree b113) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb114 : Covered mP (blockTree b114) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb115 : Covered mP (blockTree b115) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb116 : Covered mP (blockTree b116) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb117 : Covered mP (blockTree b117) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb118 : Covered mP (blockTree b118) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb119 : Covered mP (blockTree b119) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb120 : Covered mP (blockTree b120) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb121 : Covered mP (blockTree b121) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb122 : Covered mP (blockTree b122) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb123 : Covered mP (blockTree b123) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb124 : Covered mP (blockTree b124) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb125 : Covered mP (blockTree b125) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126 : Covered mP (blockTree b126) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb127 : Covered mP (blockTree b127) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct0 : Covered mP t0 := coveredNode cb0 cb1 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct1 : Covered mP t1 := coveredNode cb2 cb3 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct2 : Covered mP t2 := coveredNode ct0 ct1 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct3 : Covered mP t3 := coveredNode cb4 cb5 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct4 : Covered mP t4 := coveredNode cb6 cb7 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct5 : Covered mP t5 := coveredNode ct3 ct4 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct6 : Covered mP t6 := coveredNode ct2 ct5 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct7 : Covered mP t7 := coveredNode cb8 cb9 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct8 : Covered mP t8 := coveredNode cb10 cb11 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct9 : Covered mP t9 := coveredNode ct7 ct8 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct10 : Covered mP t10 := coveredNode cb12 cb13 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct11 : Covered mP t11 := coveredNode cb14 cb15 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct12 : Covered mP t12 := coveredNode ct10 ct11 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct13 : Covered mP t13 := coveredNode ct9 ct12 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct14 : Covered mP t14 := coveredNode ct6 ct13 (h := [(96,0),(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct15 : Covered mP t15 := coveredNode cb16 cb17 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct16 : Covered mP t16 := coveredNode cb18 cb19 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct17 : Covered mP t17 := coveredNode ct15 ct16 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct18 : Covered mP t18 := coveredNode cb20 cb21 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct19 : Covered mP t19 := coveredNode cb22 cb23 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct20 : Covered mP t20 := coveredNode ct18 ct19 (h := [(56,0),(72,0),(96,0),(128,0),(168,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct21 : Covered mP t21 := coveredNode ct17 ct20 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct22 : Covered mP t22 := coveredNode cb24 cb25 (h := [(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct23 : Covered mP t23 := coveredNode cb26 cb27 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct24 : Covered mP t24 := coveredNode ct22 ct23 (h := [(96,0),(128,0),(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct25 : Covered mP t25 := coveredNode cb28 cb29 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct26 : Covered mP t26 := coveredNode cb30 cb31 (h := [(128,0),(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct27 : Covered mP t27 := coveredNode ct25 ct26 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct28 : Covered mP t28 := coveredNode ct24 ct27 (h := [(240,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct29 : Covered mP t29 := coveredNode ct21 ct28 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct30 : Covered mP t30 := coveredNode ct14 ct29 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct31 : Covered mP t31 := coveredNode cb32 cb33 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct32 : Covered mP t32 := coveredNode cb34 cb35 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct33 : Covered mP t33 := coveredNode ct31 ct32 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct34 : Covered mP t34 := coveredNode cb36 cb37 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct35 : Covered mP t35 := coveredNode cb38 cb39 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct36 : Covered mP t36 := coveredNode ct34 ct35 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct37 : Covered mP t37 := coveredNode ct33 ct36 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct38 : Covered mP t38 := coveredNode cb40 cb41 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct39 : Covered mP t39 := coveredNode cb42 cb43 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct40 : Covered mP t40 := coveredNode ct38 ct39 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct41 : Covered mP t41 := coveredNode cb44 cb45 (h := [(72,0),(128,0),(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct42 : Covered mP t42 := coveredNode cb46 cb47 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct43 : Covered mP t43 := coveredNode ct41 ct42 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct44 : Covered mP t44 := coveredNode ct40 ct43 (h := [(72,0),(128,0),(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct45 : Covered mP t45 := coveredNode ct37 ct44 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct46 : Covered mP t46 := coveredNode cb48 cb49 (h := [(96,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct47 : Covered mP t47 := coveredNode cb50 cb51 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct48 : Covered mP t48 := coveredNode ct46 ct47 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct49 : Covered mP t49 := coveredNode cb52 cb53 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct50 : Covered mP t50 := coveredNode cb54 cb55 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct51 : Covered mP t51 := coveredNode ct49 ct50 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct52 : Covered mP t52 := coveredNode ct48 ct51 (h := [(176,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct53 : Covered mP t53 := coveredNode cb56 cb57 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct54 : Covered mP t54 := coveredNode cb58 cb59 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct55 : Covered mP t55 := coveredNode ct53 ct54 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct56 : Covered mP t56 := coveredNode cb60 cb61 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct57 : Covered mP t57 := coveredNode cb62 cb63 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct58 : Covered mP t58 := coveredNode ct56 ct57 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct59 : Covered mP t59 := coveredNode ct55 ct58 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct60 : Covered mP t60 := coveredNode ct52 ct59 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct61 : Covered mP t61 := coveredNode ct45 ct60 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct62 : Covered mP t62 := coveredNode ct30 ct61 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct63 : Covered mP t63 := coveredNode cb64 cb65 (h := [(96,0),(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct64 : Covered mP t64 := coveredNode cb66 cb67 (h := [(168,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct65 : Covered mP t65 := coveredNode ct63 ct64 (h := [(56,0),(72,0),(96,0),(128,0),(168,0),(216,0),(272,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct66 : Covered mP t66 := coveredNode cb68 cb69 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct67 : Covered mP t67 := coveredNode cb70 cb71 (h := [(96,0),(304,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct68 : Covered mP t68 := coveredNode ct66 ct67 (h := [(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct69 : Covered mP t69 := coveredNode ct65 ct68 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct70 : Covered mP t70 := coveredNode cb72 cb73 (h := [(96,0),(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct71 : Covered mP t71 := coveredNode cb74 cb75 (h := [(144,0),(304,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct72 : Covered mP t72 := coveredNode ct70 ct71 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct73 : Covered mP t73 := coveredNode cb76 cb77 (h := [(228,0),(296,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct74 : Covered mP t74 := coveredNode cb78 cb79 (h := [(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct75 : Covered mP t75 := coveredNode ct73 ct74 (h := [(240,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct76 : Covered mP t76 := coveredNode ct72 ct75 (h := [(168,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct77 : Covered mP t77 := coveredNode ct69 ct76 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct78 : Covered mP t78 := coveredNode cb80 cb81 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct79 : Covered mP t79 := coveredNode cb82 cb83 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct80 : Covered mP t80 := coveredNode ct78 ct79 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct81 : Covered mP t81 := coveredNode cb84 cb85 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct82 : Covered mP t82 := coveredNode cb86 cb87 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct83 : Covered mP t83 := coveredNode ct81 ct82 (h := [(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct84 : Covered mP t84 := coveredNode ct80 ct83 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct85 : Covered mP t85 := coveredNode cb88 cb89 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct86 : Covered mP t86 := coveredNode cb90 cb91 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct87 : Covered mP t87 := coveredNode ct85 ct86 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct88 : Covered mP t88 := coveredNode cb92 cb93 (h := [(128,0),(129,0),(1024,234550)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct89 : Covered mP t89 := coveredNode cb94 cb95 (h := [(72,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct90 : Covered mP t90 := coveredNode ct88 ct89 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct91 : Covered mP t91 := coveredNode ct87 ct90 (h := [(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct92 : Covered mP t92 := coveredNode ct84 ct91 (h := [(1024,37449),(1024,39492)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct93 : Covered mP t93 := coveredNode ct77 ct92 (h := [(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct94 : Covered mP t94 := coveredNode cb96 cb97 (h := [(168,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct95 : Covered mP t95 := coveredNode cb98 cb99 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct96 : Covered mP t96 := coveredNode ct94 ct95 (h := [(128,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct97 : Covered mP t97 := coveredNode cb100 cb101 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct98 : Covered mP t98 := coveredNode cb102 cb103 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct99 : Covered mP t99 := coveredNode ct97 ct98 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct100 : Covered mP t100 := coveredNode ct96 ct99 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct101 : Covered mP t101 := coveredNode cb104 cb105 (h := [(144,0),(216,0),(304,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct102 : Covered mP t102 := coveredNode cb106 cb107 (h := [(72,0),(73,0),(168,0),(169,0),(216,0),(217,0),(1024,231463)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct103 : Covered mP t103 := coveredNode ct101 ct102 (h := [(1024,757110),(1024,33430)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct104 : Covered mP t104 := coveredNode cb108 cb109 (h := [(128,0),(216,0),(272,0),(376,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct105 : Covered mP t105 := coveredNode cb110 cb111 (h := [(96,0),(272,0),(368,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct106 : Covered mP t106 := coveredNode ct104 ct105 (h := [(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct107 : Covered mP t107 := coveredNode ct103 ct106 (h := [(128,0),(216,0),(272,0),(376,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct108 : Covered mP t108 := coveredNode ct100 ct107 (h := [(1024,343630),(1024,35401)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct109 : Covered mP t109 := coveredNode cb112 cb113 (h := [(144,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct110 : Covered mP t110 := coveredNode cb114 cb115 (h := [(216,0),(272,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct111 : Covered mP t111 := coveredNode ct109 ct110 (h := [(129,0),(141,0),(169,0),(216,0),(217,0),(226,0),(230,0),(250,0),(297,0),(1024,39139),(1024,231463)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct112 : Covered mP t112 := coveredNode cb116 cb117 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct113 : Covered mP t113 := coveredNode cb118 cb119 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct114 : Covered mP t114 := coveredNode ct112 ct113 (h := [(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct115 : Covered mP t115 := coveredNode ct111 ct114 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct116 : Covered mP t116 := coveredNode cb120 cb121 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct117 : Covered mP t117 := coveredNode cb122 cb123 (h := []) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct118 : Covered mP t118 := coveredNode ct116 ct117 (h := [(1024,603472),(1024,37449)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct119 : Covered mP t119 := coveredNode cb124 cb125 (h := [(128,0),(192,0),(216,0),(376,0),(1024,39139),(1024,231463)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct120 : Covered mP t120 := coveredNode cb126 cb127 (h := [(1024,33430),(1024,235159)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct121 : Covered mP t121 := coveredNode ct119 ct120 (h := [(1024,341584),(1024,36433),(1024,54913),(1025,36598),(1025,238327)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct122 : Covered mP t122 := coveredNode ct118 ct121 (h := [(1024,609601),(1024,593232)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct123 : Covered mP t123 := coveredNode ct115 ct122 (h := [(168,0),(169,0),(238,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct124 : Covered mP t124 := coveredNode ct108 ct123 (h := [(72,0),(216,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct125 : Covered mP t125 := coveredNode ct93 ct124 (h := [(72,0)]) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ct126 : Covered mP t126 := coveredNode ct62 ct125 (h := []) (by decide +kernel)
theorem mgood : Covered mP mT := ct126
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (9706626 : ℕ).testBit (5 * u.val + v.val)) C) :=
  bigSigned 9706626 10 1 0 PD_ PM_ XS_ G_ mT (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mgood (by decide +kernel)
end PEqualNP.Outside.L_meta_70044_aux

theorem PEqualNP.Outside.L_meta_70044 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706626 (5 * i.val + j.val)) C) := by
  rintro ⟨C,hF,_,hsize,hrep⟩
  exact PEqualNP.Outside.L_meta_70044_aux.result ⟨C,hF,hsize,hrep⟩
