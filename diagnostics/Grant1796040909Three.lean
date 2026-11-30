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




def essential (f : BFn 10) (p : Fin 10) := ∃ x, f (Function.update x p (!(x p))) ≠ f x
theorem insensitive {f : BFn 10} {p : Fin 10} (h : ¬essential f p) (x : Fin 10 → Bool) (b : Bool) :
    f (Function.update x p b) = f x := by
  classical
  by_cases eq : x p = b
  · rw [←eq, Function.update_eq_self]
  · have nb : b = !(x p) := by cases v:x p <;> cases b <;> simp_all
    rw [nb]
    exact not_ne_iff.mp (fun ne=>h ⟨x,ne⟩)
theorem encProfile {n k : Nat} (L : Fin k → Nat) (g : BFn n) (m : Nat)
    (hm : m < 2^k) (agree : ∀ j, g (pt n (L j)) = m.testBit j.val) :
    encL g (List.ofFn L) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [encL_testBit]
  by_cases hj:j<k
  · rw [List.getD_eq_getElem _ _ (by simp [hj])]
    simp only [List.getElem_map,List.getElem_ofFn]
    exact agree ⟨j,hj⟩
  · rw [List.getD_eq_default _ _ (by simp;omega)]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))

def π9 : Fin 10 → Fin 9 := ![0,1,2,3,4,5,6,7,8,0]
def l9 (k : Fin 20) : Nat := (#[33,65,129,257,34,66,130,258,36,68,132,260,40,72,136,264,48,80,144,272] : Array Nat)[k.val]?.getD 0
def cell9 (k : Fin 20) : Fin 25 := (![0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,20,21,22,23] : Fin 20 → Fin 25) k
def Floor9 := ∀ g : BFn 9, (∀ j, g (pt 9 (l9 j)) = (624450 : Nat).testBit j.val) → ∀ s, HasCircuitSize 9 g s → 10 ≤ s
theorem row9 : ∀ j : Fin 20, Function.update (pt 9 (l9 j) ∘ π9) 9 false = pt 10 (code (cell9 j).val) := by decide +kernel
theorem bits9 : ∀ j : Fin 20, (9706626 : Nat).testBit (cell9 j).val = (624450 : Nat).testBit j.val := by decide +kernel
def π93 : Fin 10 → Fin 8 := ![0,1,2,0,3,4,5,6,7,0]
def l93 (k : Fin 20) : Nat := (#[17,33,65,129,1,18,34,66,130,2,20,36,68,132,4,24,40,72,136,8] : Array Nat)[k.val]?.getD 0
def cell93 (k : Fin 20) : Fin 25 := (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,20,21,22,23,24] : Fin 20 → Fin 25) k
def Floor93 := ∀ g : BFn 8, (∀ j, g (pt 8 (l93 j)) = (302210 : Nat).testBit j.val) → ∀ s, HasCircuitSize 8 g s → 10 ≤ s
theorem row93 : ∀ j : Fin 20, Function.update (Function.update (pt 8 (l93 j) ∘ π93) 3 false) 9 ((pt 10 (code (cell93 j).val)) 9) = pt 10 (code (cell93 j).val) := by decide +kernel
theorem bits93 : ∀ j : Fin 20, (9706626 : Nat).testBit (cell93 j).val = (302210 : Nat).testBit j.val := by decide +kernel
def π39 : Fin 10 → Fin 8 := ![0,1,2,0,3,4,5,6,7,0]
def l39 (k : Fin 25) : Nat := (#[17,33,65,129,1,18,34,66,130,2,20,36,68,132,4,16,32,64,128,0,24,40,72,136,8] : Array Nat)[k.val]?.getD 0
def cell39 (k : Fin 25) : Fin 25 := (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] : Fin 25 → Fin 25) k
def Floor39 := ∀ g : BFn 8, (∀ j, g (pt 8 (l39 j)) = (9706626 : Nat).testBit j.val) → ∀ s, HasCircuitSize 8 g s → 11 ≤ s
theorem row39 : ∀ j : Fin 25, Function.update (Function.update (pt 8 (l39 j) ∘ π39) 3 ((pt 10 (code (cell39 j).val)) 3)) 9 ((pt 10 (code (cell39 j).val)) 9) = pt 10 (code (cell39 j).val) := by decide +kernel
theorem bits39 : ∀ j : Fin 25, (9706626 : Nat).testBit (cell39 j).val = (9706626 : Nat).testBit j.val := by decide +kernel

theorem joint (h9:Floor9) (h93:Floor93) (h39:Floor39) : ¬ (∃ C : Circuit, FanInTwo C ∧ C.size≤10 ∧
    PEqualNP.Represents.Represents (fun (i j:Fin 5)=>(9706626:Nat).testBit (5*i.val+j.val)) C) := by
  classical
  rintro ⟨C,fc,cap,rep⟩
  let f : BFn 10 := fun x=>C.eval (List.ofFn x)
  have valid : HasCircuitSize 10 f 10:=⟨C,fc,cap,fun _=>rfl⟩
  have board (k:Fin 25): f (pt 10 (code k.val))=(9706626:Nat).testBit k.val := rep_val _ C rep k.val k.isLt
  have nc (p : Fin 10) (ha : (pt 10 (code 0)) p = false) (hb : (pt 10 (code 1)) p = false) :
      ∃ x y, f (Function.update x p false) ≠ f (Function.update y p false) := by
    refine ⟨pt 10 (code 0),pt 10 (code 1),?_⟩
    have va : Function.update (pt 10 (code 0)) p false=pt 10 (code 0) := by rw [←ha,Function.update_eq_self]
    have vb : Function.update (pt 10 (code 1)) p false=pt 10 (code 1) := by rw [←hb,Function.update_eq_self]
    rw [va,vb]
    have aa:=board (0:Fin 25)
    have bb:=board (1:Fin 25)
    change f (pt 10 (code 0))=false at aa
    change f (pt 10 (code 1))=true at bb
    simp [aa,bb]
  by_cases c:essential f 9
  · obtain ⟨s,ss,hs⟩:=one_gate_at 9 f 9 false 10 c (nc 9 (by decide) (by decide)) valid
    have ht:=relabel_size π9 _ s hs
    apply Nat.not_le_of_lt (show s<10 by omega) (h9 _ (fun j=>?_) s ht)
    change f (Function.update (pt 9 (l9 j) ∘ π9) 9 false)=_
    rw [row9,board,bits9]
  by_cases r:essential f 3
  · obtain ⟨s,ss,hs⟩:=one_gate_at 9 f 3 false 10 r (nc 3 (by decide) (by decide)) valid
    have ht:=relabel_size π93 _ s hs
    apply Nat.not_le_of_lt (show s<10 by omega) (h93 _ (fun j=>?_) s ht)
    change f (Function.update (pt 8 (l93 j) ∘ π93) 3 false)=_
    rw [← insensitive c _ ((pt 10 (code (cell93 j).val)) 9),row93,board,bits93]
  · have ht:=relabel_size π39 _ 10 valid
    apply Nat.not_le_of_lt (show 10<11 by decide) (h39 _ (fun j=>?_) 10 ht)
    change f (pt 8 (l39 j) ∘ π39)=_
    rw [← insensitive r _ ((pt 10 (code (cell39 j).val)) 3),
        ← insensitive c _ ((pt 10 (code (cell39 j).val)) 9),row39,board,bits39]

namespace P9
def xy : List Nat := [15,240,3840,61440,983040,69905,139810,279620,559240]
def pd : List (Nat × Nat) := [(1,345315),(2,255634),(3,47018),(4,7990),(5,19320),(6,8543),(7,5196),(8,3781),(9,897),(10,291),(11,114),(12,218),(13,14),(14,36),(15,17),(16,11),(17,6),(19,1)]
def pm : List (Nat × Nat) := [(0,624450),(2,624450),(3,624450),(4,624450),(5,624450),(7,624450),(11,624450),(12,624450),(13,624450),(14,624450),(17,624450),(18,624450)]
def gr : List (List Nat) := [[4,6,5,7,0,2,1,3,8,10,9,11,12,14,13,15,16,18,17,19]]
abbrev wa : Nat := 3840
abbrev wb : Nat := 983040
abbrev wc : Nat := 139810
abbrev wd : Nat := 69905
abbrev we : Nat := 559240
abbrev wf : Nat := 279620
abbrev wg : Nat := 61440
abbrev wh : Nat := 240
abbrev wi : Nat := 1000516
abbrev wj : Nat := 559352
abbrev wk : Nat := 561032
abbrev wl : Nat := 140018
abbrev wm : Nat := 70129
abbrev wn : Nat := 324676
abbrev wo : Nat := 193058
abbrev wp : Nat := 991778
abbrev wq : Nat := 127249
abbrev wr : Nat := 69919
abbrev ws : Nat := 279631
abbrev wt : Nat := 1017992
abbrev wu : Nat := 3855
abbrev wv : Nat := 282436
abbrev ww : Nat := 1044480
abbrev wx : Nat := 4080
abbrev wy : Nat := 559247
abbrev wz : Nat := 561144
abbrev wA : Nat := 279796
abbrev wB : Nat := 559304
abbrev wC : Nat := 1045572
abbrev wD : Nat := 32768
abbrev wE : Nat := 986880
abbrev wF : Nat := 69969
abbrev wG : Nat := 987409
abbrev wH : Nat := 73489
abbrev wI : Nat := 587912
abbrev wJ : Nat := 561096
abbrev wK : Nat := 143346
abbrev wL : Nat := 139874
abbrev wM : Nat := 1015808
abbrev wN : Nat := 102673
abbrev wO : Nat := 557056
abbrev wP : Nat := 312388
abbrev wQ : Nat := 143138
abbrev wR : Nat := 139823
abbrev ha : Nat × Nat := (168,0)
abbrev hb : Nat × Nat := (1024,33298)
abbrev hc : Nat × Nat := (128,0)
abbrev hd : Nat × Nat := (216,0)
abbrev he : Nat × Nat := (96,0)
abbrev hf : Nat × Nat := (1024,38083)
abbrev hg : Nat × Nat := (72,0)
abbrev hh : Nat × Nat := (1024,35014)
abbrev hi : Nat × Nat := (1024,201235)
abbrev hj : Nat × Nat := (1024,33256)
abbrev hk : Nat × Nat := (1024,37348)
abbrev hl : Nat × Nat := (304,0)
abbrev hm : Nat × Nat := (1025,33298)
abbrev hn : Nat × Nat := (1024,46564)
abbrev ho : Nat × Nat := (1024,498895)
abbrev hp : Nat × Nat := (1025,204271)
abbrev hq : Nat × Nat := (1025,201235)
abbrev hr : Nat × Nat := (1025,273901)
abbrev hs : Nat × Nat := (1024,36334)
abbrev ht : Nat × Nat := (272,0)
abbrev hu : Nat × Nat := (1024,201763)
abbrev hv : Nat × Nat := (169,0)
abbrev hw : Nat × Nat := (240,0)
abbrev hx : Nat × Nat := (1024,504076)
abbrev hy : Nat × Nat := (192,0)
abbrev hz : Nat × Nat := (1025,274029)
abbrev hA : Nat × Nat := (144,0)
abbrev hB : Nat × Nat := (1025,36334)
abbrev hC : Nat × Nat := (1024,33266)
abbrev hD : Nat × Nat := (1024,38372)
abbrev hE : Nat × Nat := (73,0)
abbrev hF : Nat × Nat := (1025,306670)
abbrev hG : Nat × Nat := (376,0)
abbrev hH : Nat × Nat := (1025,40562)
abbrev hI : Nat × Nat := (1024,273901)
abbrev hJ : Nat × Nat := (1025,35014)
abbrev hK : Nat × Nat := (129,0)
abbrev hL : Nat × Nat := (1024,200739)
abbrev hM : Nat × Nat := (1024,211432)
abbrev hN : Nat × Nat := (1025,36466)
abbrev hO : Nat × Nat := (1024,274924)
abbrev hP : Nat × Nat := (1024,198694)
abbrev hQ : Nat × Nat := (1024,38401)
abbrev hR : Nat × Nat := (1025,339571)
abbrev hS : Nat × Nat := (1025,332307)
abbrev hT : Nat × Nat := (1024,50433)
abbrev hU : Nat × Nat := (1024,505132)
abbrev hV : Nat × Nat := (1024,504868)
abbrev hW : Nat × Nat := (1025,306802)
abbrev hX : Nat × Nat := (1025,204403)
abbrev hY : Nat × Nat := (1025,339439)
abbrev hZ : Nat × Nat := (1024,50689)
abbrev h1a : Nat × Nat := (1025,35142)
abbrev h1b : Nat × Nat := (1024,275052)
abbrev h1c : Nat × Nat := (1024,35310)
abbrev h1d : Nat × Nat := (1024,35304)
abbrev h1e : Nat × Nat := (1024,37377)
abbrev h1f : Nat × Nat := (1024,38211)
abbrev h1g : Nat × Nat := (1024,211461)
abbrev h1h : Nat × Nat := (1024,215301)
abbrev h1i : Nat × Nat := (1024,32966)
abbrev h1j : Nat × Nat := (1024,506056)
abbrev h1k : Nat × Nat := (1024,498957)
abbrev h1l : Nat × Nat := (1024,634162)
abbrev h1m : Nat × Nat := (1024,503053)
abbrev h1n : Nat × Nat := (1024,204271)
def b0 : List Row := [([4,15,33856,wd,wk,wp],[]),([4,15,wd,wo,wJ,wi],[]),([4,15,wd,wn,wJ,wp],[]),([4,15,wF,wo,wk,wi],[]),([4,wa,wr,wn,wB,wp],[]),([4,wa,wr,wj,wp,wC],[]),([4,3842,wm,wo,we,wi],[]),([4,wu,wm,wo,wk,wi],[]),([4,wd,wo,561039,wz,wi],[]),([4,wK,282447,wt],[hj,hk]),([5,2,wh,wd,wo,wk,wi],[hc]),([5,2,wh,wd,wn,wk,wp],[hg,hc]),([5,2,wa,wm,wo,we,wi],[hc]),([5,15,wh,wd,wc,wk,1033284],[]),([5,15,wh,wd,172578,wk,wi],[]),([5,15,wh,wd,wo,wk,wi],[]),([5,15,wh,wd,wk,wp,wC],[]),([5,15,wh,wN,wc,wk,wi],[]),([5,15,wh,wq,wk,wp,wi],[]),([5,15,1088,wg,wd,wk,wp],[]),([5,15,1088,wd,wo,wk,wb],[]),([5,15,1088,wq,wc,wk,wb],[]),([5,15,wa,wd,wc,557120,wi],[]),([5,15,wa,wd,wc,wj,1033284],[]),([5,15,wa,wd,wo,wB,wi],[]),([5,15,wa,wd,wn,wB,wp],[]),([5,15,wa,wd,wj,wp,wC],[]),([5,15,wa,wF,wo,we,wi],[]),([5,15,wa,wm,wc,wO,wi],[]),([5,15,wa,wm,wc,we,1033284],[]),([5,15,wa,wm,172578,we,wi],[]),([5,15,wa,wm,wo,we,wi],[]),([5,15,wa,wm,wo,wk,wi],[]),([5,15,wa,wm,we,wi,1045026],[he]),([5,15,3904,wd,wo,we,wi],[]),([5,15,3904,wd,wn,we,wp],[hg]),([5,15,wx,wd,wo,wk,wi],[]),([5,15,wx,wd,wn,wk,wp],[hg]),([5,15,33856,wd,wc,wk,wb],[]),([5,15,wg,wd,wc,wJ,wi],[]),([5,15,wg,wd,wf,wJ,wp],[]),([5,15,wg,wF,wc,wk,wi],[])]
def b1 : List Row := [([5,15,wd,wm,wo,wk,wi],[]),([5,15,wd,wc,wn,wJ,wb],[]),([5,15,wd,wo,wf,wJ,wb],[]),([5,15,wd,wo,wj,wk,wi],[]),([5,15,wd,wo,wk,wz,wi],[]),([5,15,wd,wn,wj,wk,wp],[]),([5,15,wd,wn,wk,wz,wp],[he]),([5,15,wF,wo,wf,wk,wb],[]),([5,15,wm,wq,wc,wk,wi],[]),([5,15,wm,wq,wf,wk,wp],[]),([5,15,wq,wc,wf,wJ,wb],[]),([5,15,wq,wL,wf,wk,wb],[]),([5,15,wK,wv,wt],[hj,hk]),([5,514,wa,wg,wd,wj,wi],[]),([5,514,wa,wg,wm,we,wi],[]),([5,514,wa,wd,wn,wj,wb],[]),([5,wa,wu,wm,wo,we,wi],[]),([5,wa,wg,69907,wc,wj,wi],[]),([5,wa,wg,wr,wf,wB,wp],[]),([5,wa,wg,wr,wj,wp,wi],[]),([5,wa,wd,wl,ws,wO,wb],[]),([5,wa,wd,wl,ws,we,wM],[]),([5,wa,wd,wo,wy,wj,wi],[]),([5,wa,69907,wc,wn,wj,wb],[]),([5,wa,wr,wc,wf,wj,wM],[]),([5,wa,wr,wc,wP,wj,wb],[]),([5,wa,wr,wc,wn,wB,wb],[]),([5,wa,wr,wc,wn,wj,wb],[]),([5,wa,wr,wc,wn,wz,wb],[]),([5,wa,wr,wc,wj,wb,wC],[]),([5,wa,wr,wc,wj,wi,ww],[]),([5,wa,wr,wf,wj,wp,ww],[]),([5,wa,wr,wn,we,wj,wp],[]),([5,wa,wr,wn,wj,wb,wp],[]),([5,wa,wN,wl,ws,we,wb],[]),([5,wa,wq,wL,ws,we,wb],[]),([5,wa,wq,wl,ws,we,wb],[]),([5,wa,wq,wl,ws,wk,wb],[]),([5,wa,wl,282447,wt],[hk,hj]),([5,3842,wg,wd,wc,wj,wi],[]),([5,3842,wg,wm,wc,we,wi],[]),([5,3842,wd,wc,wn,wj,wb],[])]
def t0 : BT := .nd (blockTree b0) [5,15,wg,wF,wf,wk,wp] (blockTree b1)
def b2 : List Row := [([5,3842,wq,wl,wf,we,wb],[]),([5,wu,wx,wd,wo,we,wi],[]),([5,wu,wg,wd,wc,wz,wi],[]),([5,wu,wg,wm,wc,wk,wi],[]),([5,wu,wd,wc,wn,wz,wb],[]),([5,wu,wm,wo,wf,wk,wb],[]),([5,wu,wq,wl,wf,wk,wb],[]),([5,wu,wK,wf,wt],[hj,hk]),([5,wg,wd,wc,561039,wz,wi],[]),([5,wg,wr,wm,wc,wk,wi],[]),([5,wd,wc,wn,561039,wz,wb],[(176,0)]),([5,wq,wc,wf,561039,wz,wb],[]),([5,wK,282447,we,wb],[hj,hk]),([6,2,wh,wa,wd,wo,we,wi],[hg,ha]),([6,2,wh,wa,wd,wn,we,wp],[hg,he,ha]),([6,2,wh,wg,wd,wc,wk,wi],[he,ha]),([6,2,wh,wg,wd,wf,wk,wp],[he,ha]),([6,2,wh,wd,wc,wn,wk,wb],[hg,ha]),([6,2,wh,wd,wo,wf,wk,wb],[ha]),([6,2,wh,wq,wc,wf,wk,wb],[hc,ha]),([6,2,wa,wg,wd,wc,wj,wi],[]),([6,2,wa,wg,wm,wc,we,wi],[ha]),([6,2,wa,wd,wc,wn,wj,wb],[]),([6,2,wa,wm,wo,wf,we,wb],[ha]),([6,2,wa,wq,wl,wf,we,wb],[hc]),([6,15,wh,wa,wd,wc,wO,wi],[]),([6,15,wh,wa,wd,wc,we,1033284],[]),([6,15,wh,wa,wd,172578,we,wi],[]),([6,15,wh,wa,wd,wo,we,wi],[]),([6,15,wh,wa,wd,wo,wk,wi],[hg]),([6,15,wh,wa,wd,we,wp,wC],[he]),([6,15,wh,wa,wr,wn,we,wp],[he]),([6,15,wh,wa,wN,wc,we,wi],[]),([6,15,wh,wa,wq,we,wp,wi],[]),([6,15,wh,wD,wd,wc,wk,wi],[]),([6,15,wh,wg,wd,wc,wk,wi],[]),([6,15,wh,wg,wd,wo,wk,wi],[]),([6,15,wh,wg,wd,wk,wp,wi],[(184,0)]),([6,15,wh,wd,wq,wc,wk,wi],[hg]),([6,15,wh,wd,wc,wo,wk,wi],[]),([6,15,wh,wd,wc,wf,wk,wM],[hw]),([6,15,wh,wd,wc,wP,wk,wb],[hw])]
def b3 : List Row := [([6,15,wh,wd,wc,wn,wk,wp],[hw]),([6,15,wh,wd,wc,wn,wk,wi],[]),([6,15,wh,wd,wc,wk,wb,wC],[]),([6,15,wh,wd,wc,wk,wi,ww],[hw]),([6,15,wh,wd,wc,wk,wi,wC],[]),([6,15,wh,wd,wo,wn,wk,wb],[]),([6,15,wh,wd,wo,we,wk,wi],[hc]),([6,15,wh,wd,wo,wk,wb,wi],[hy]),([6,15,wh,wd,wo,wk,wi],[hK,(181,0)]),([6,15,wh,wN,wc,wf,wk,wb],[hw]),([6,15,wh,wq,wc,wf,wk,wb],[]),([6,15,wh,wq,wc,wn,wk,wb],[]),([6,15,wh,wq,wc,wk,wb,wi],[]),([6,15,wh,wQ,wv,wt],[he,hx,hC]),([6,15,1088,wa,wg,wd,we,wp],[hc,ha]),([6,15,1088,wa,wd,wo,we,wb],[ha]),([6,15,1088,wa,wq,wc,we,wb],[]),([6,15,1088,wg,wd,wc,wk,wb],[]),([6,15,wa,wx,wd,wo,we,wi],[]),([6,15,wa,wx,wd,wn,we,wp],[(56,0),he]),([6,15,wa,wD,wd,wc,wj,wi],[]),([6,15,wa,wD,wm,wc,we,wi],[]),([6,15,wa,wg,wd,wc,wB,wi],[]),([6,15,wa,wg,wd,wc,wj,wi],[]),([6,15,wa,wg,wd,wc,wz,wi],[]),([6,15,wa,wg,wd,wl,wj,wi],[]),([6,15,wa,wg,wd,wo,wj,wi],[]),([6,15,wa,wg,wd,wf,wB,wp],[]),([6,15,wa,wg,wd,wj,wp,wi],[]),([6,15,wa,wg,wF,wc,we,wi],[]),([6,15,wa,wg,wF,wf,we,wp],[ha]),([6,15,wa,wg,wm,wc,we,wi],[]),([6,15,wa,wg,wm,wc,wj,wi],[]),([6,15,wa,wg,wm,wc,wk,wi],[]),([6,15,wa,wg,wm,wl,we,wi],[]),([6,15,wa,wg,wm,wo,we,wi],[]),([6,15,wa,wg,wm,we,wp,wi],[hc]),([6,15,wa,wd,wm,wo,we,wi],[]),([6,15,wa,wd,wc,wf,wj,wM],[]),([6,15,wa,wd,wc,wP,wj,wb],[]),([6,15,wa,wd,wc,wn,wB,wb],[]),([6,15,wa,wd,wc,wn,wj,wb],[])]
def t1 : BT := .nd (blockTree b2) [6,15,wh,wd,wc,wn,wk,wb] (blockTree b3)
def t2 : BT := .nd t0 [5,3842,wm,wo,wf,we,wb] t1
def b4 : List Row := [([6,15,wa,wd,wc,wn,wz,wb],[]),([6,15,wa,wd,wc,wj,wb,wC],[]),([6,15,wa,wd,wc,wj,wi,ww],[]),([6,15,wa,wd,wc,wj,wi,wC],[]),([6,15,wa,wd,wl,wf,wO,wb],[]),([6,15,wa,wd,wl,wf,we,wM],[]),([6,15,wa,wd,wl,wP,we,wb],[]),([6,15,wa,wd,wl,wn,we,wi],[]),([6,15,wa,wd,wl,wn,wj,wb],[]),([6,15,wa,wd,wo,wf,wB,wb],[]),([6,15,wa,wd,wo,wn,wj,wb],[]),([6,15,wa,wd,wo,we,wj,wi],[]),([6,15,wa,wd,wf,wj,wp,ww],[]),([6,15,wa,wd,wn,we,wj,wp],[hc]),([6,15,wa,wd,wn,wj,wb,wp],[]),([6,15,wa,wr,wc,wn,wj,wb],[]),([6,15,wa,wF,wo,wf,we,wb],[ha]),([6,15,wa,wm,wq,wc,we,wi],[]),([6,15,wa,wm,wq,wf,we,wp],[]),([6,15,wa,wm,wc,wo,we,wi],[]),([6,15,wa,wm,wc,wf,wO,wb],[]),([6,15,wa,wm,wc,wf,we,wM],[ha]),([6,15,wa,wm,wc,wP,we,wb],[]),([6,15,wa,wm,wc,wn,we,wi],[]),([6,15,wa,wm,wc,wn,wj,wb],[]),([6,15,wa,wm,wc,we,wi,ww],[hc]),([6,15,wa,wm,wc,we,wi,wC],[]),([6,15,wa,wm,wl,wn,we,wb],[]),([6,15,wa,wm,172578,wf,we,wb],[ha]),([6,15,wa,wm,wo,wf,we,wb],[ha]),([6,15,wa,wm,wo,wf,we,wi],[]),([6,15,wa,wm,wo,wf,wy,wb],[ha]),([6,15,wa,wm,wo,wf,wk,wb],[ha]),([6,15,wa,wm,wo,we,wb,wi],[hc]),([6,15,wa,wm,wo,we,wi],[hK]),([6,15,wa,wm,wf,we,wb,1045026],[hc]),([6,15,wa,wm,wf,we,wp,ww],[hc]),([6,15,wa,wN,wl,wf,we,wb],[]),([6,15,wa,wq,wc,wf,wB,wb],[]),([6,15,wa,wq,wc,wn,wj,wb],[]),([6,15,wa,wq,wL,wf,we,wb],[]),([6,15,wa,wq,wl,wf,we,wb],[])]
def b5 : List Row := [([6,15,wa,wq,wl,ws,we,wb],[]),([6,15,wa,wq,wo,wf,wj,wb],[]),([6,15,wa,wl,wv,wt],[(1024,201203),hj]),([6,15,wa,wK,wf,wt],[he,hj,hk]),([6,15,3904,wg,wd,wc,we,wi],[]),([6,15,3904,wg,wd,wf,we,wp],[he,ha]),([6,15,3904,wd,wc,wn,we,wb],[hg]),([6,15,3904,wd,wo,wf,we,wb],[ha]),([6,15,3904,wq,wc,wf,we,wb],[hc]),([6,15,wx,wg,wd,wc,wk,wi],[]),([6,15,wx,wg,wd,wf,wk,wp],[he,ha]),([6,15,wx,wd,wc,wn,wk,wb],[hg]),([6,15,wx,wd,wo,wf,wk,wb],[ha]),([6,15,wx,wq,wc,wf,wk,wb],[hc]),([6,15,wx,wc,wv,wt],[he,(1024,504012),hC]),([6,15,wg,wd,wm,wc,wk,wi],[]),([6,15,wg,wd,wm,wf,wk,wp],[hg]),([6,15,wg,wd,wc,wf,wJ,wb],[]),([6,15,wg,wd,wc,wj,wk,wi],[]),([6,15,wg,wd,wc,wk,wz,wi],[]),([6,15,wg,wd,wL,wf,wk,wb],[]),([6,15,wg,wd,wl,wf,wk,wp],[]),([6,15,wg,wd,wf,wj,wk,wp],[]),([6,15,wg,wd,wf,wk,wz,wp],[hc]),([6,15,wg,wF,wc,wf,wk,wb],[]),([6,15,wg,wH,wj,wi],[hu,(1024,214052)]),([6,15,wg,wl,wv,wt],[(1024,201228),(1024,33288)]),([6,15,wd,wm,wo,wf,wk,wb],[]),([6,15,wd,wc,wn,wj,wk,wb],[]),([6,15,wd,wc,wn,wk,wz,wb],[]),([6,15,wd,wl,wo,wf,wk,wb],[]),([6,15,wd,wo,wf,wj,wk,wb],[]),([6,15,wd,wo,wf,wk,wz,wb],[hc]),([6,15,wm,wq,wc,wf,wk,wb],[]),([6,15,wq,wc,wl,wf,wk,wb],[]),([6,15,wq,wc,wf,wj,wk,wb],[]),([6,15,wq,wc,wf,wk,wz,wb],[]),([6,15,wc,wv,wt,ww],[(1024,201203),hC,hH]),([6,15,wc,wn,wj,ww],[(1024,201229),hb]),([6,15,wK,wv,we,wb],[hj,hk]),([6,514,wa,wg,wd,wf,wj,wb],[]),([6,514,wa,wg,wm,wf,we,wb],[])]
def t3 : BT := .nd (blockTree b4) [6,15,wa,wq,wl,wf,wk,wb] (blockTree b5)
def b6 : List Row := [([6,wa,wu,wg,wm,wc,we,wi],[]),([6,wa,wu,wd,wc,wn,wj,wb],[]),([6,wa,wu,wm,wo,wf,we,wb],[(176,0)]),([6,wa,wu,wq,wl,wf,we,wb],[]),([6,wa,wu,wl,wf,wt],[hk,hj]),([6,wa,wD,wd,wl,ws,we,wb],[]),([6,wa,wD,wr,wc,wf,wj,wb],[]),([6,wa,wg,wd,wr,wc,wj,wi],[]),([6,wa,wg,wd,wc,279622,wj,wb],[]),([6,wa,wg,wd,wc,ws,wj,wi],[]),([6,wa,wg,wd,wc,wy,wj,wi],[]),([6,wa,wg,wd,wR,wA,wt],[h1b]),([6,wa,wg,wd,wL,ws,we,wb],[]),([6,wa,wg,wd,wl,ws,we,wb],[]),([6,wa,wg,wd,wl,ws,we,wp],[]),([6,wa,wg,wd,wl,ws,wy,wb],[]),([6,wa,wg,wd,wl,ws,wk,wb],[]),([6,wa,wg,69907,wc,wf,wj,wb],[]),([6,wa,wg,wr,wm,wc,we,wi],[]),([6,wa,wg,wr,wc,wf,wB,wb],[]),([6,wa,wg,wr,wc,wf,wj,wb],[]),([6,wa,wg,wr,wc,wf,wz,wb],[]),([6,wa,wg,wr,wc,wn,wj,wb],[]),([6,wa,wg,wr,wc,wj,wb,wi],[]),([6,wa,wg,wr,wL,wf,we,wb],[]),([6,wa,wg,wr,wl,wf,we,wp],[]),([6,wa,wg,wr,wl,wf,wy,wb],[]),([6,wa,wg,wr,wl,ws,we,wb],[]),([6,wa,wg,wr,wf,we,wj,wp],[]),([6,wa,wg,wr,wf,wj,wb,wp],[]),([6,wa,wg,wq,wl,ws,we,wb],[]),([6,wa,wg,wR,wA,we,wG],[]),([6,wa,wg,wl,ws,wG],[h1c,(1024,38383)]),([6,wa,wg,wl,ws,wt],[(1024,33288),(1024,37380)]),([6,wa,wd,wr,wc,wn,wj,wb],[]),([6,wa,wd,wq,wl,ws,we,wb],[]),([6,wa,wd,wc,ws,wn,wj,wb],[]),([6,wa,wd,wc,wn,wy,wj,wb],[(232,0)]),([6,wa,wd,wR,wA,wI,wb],[]),([6,wa,wd,wl,wo,ws,we,wb],[]),([6,wa,wd,wl,ws,we,wb,ww],[]),([6,wa,wd,wl,ws,wI],[h1d,hD])]
def b7 : List Row := [([6,wa,wr,wc,wf,wn,wj,wb],[]),([6,wa,wr,wc,wf,wj,wb,ww],[]),([6,wa,wr,wc,wn,we,wj,wb],[]),([6,wa,wr,wc,wn,wj,wb],[]),([6,wa,wr,wl,wo,wf,we,wb],[]),([6,wa,wq,wc,wl,ws,we,wb],[]),([6,wa,wq,wc,wf,wy,wj,wb],[]),([6,wa,wq,wl,ws,we,wb],[(1024,35432),(1024,491820)]),([6,wa,wl,193266,ws,we],[(1024,47592),h1e]),([6,wa,wl,ws,we,wE],[hx,hj]),([6,wa,wl,ws,we,wt],[hb,hk,hz]),([6,wa,wl,ws,wt],[(58,0),hj,hk,hO,hz]),([6,wa,wl,282447,we,wb],[hk,hj]),([6,3842,wg,wd,wc,wf,wj,wb],[]),([6,3842,wg,wd,wl,wf,we,wb],[]),([6,3842,wg,wm,wc,wf,we,wb],[]),([6,wu,wx,wg,wd,wc,we,wi],[]),([6,wu,wx,wd,wc,wn,we,wb],[hw]),([6,wu,wx,wq,wc,wf,we,wb],[]),([6,wu,wx,wc,wf,wt],[he,hx,hC]),([6,wu,wg,wd,wc,wf,wz,wb],[]),([6,wu,wg,wd,wl,wf,wk,wb],[]),([6,wu,wg,wm,wc,wf,wk,wb],[]),([6,wu,wl,wf,we,wE],[hk,hj]),([6,wu,wK,wf,we,wb],[hj,hk]),([6,wg,wd,wc,wf,561039,wz,wb],[hg,(232,0)]),([6,wg,wr,wm,wc,wf,wk,wb],[hw]),([6,wg,wR,wA,we,wG],[(1024,633889),(1024,502830)]),([6,61455,wc,wf,wj,ww],[(1024,494638),hb]),([6,61455,wc,wn,wj,wb],[hb,(1024,200750)]),([6,wc,wQ,wn,wj,wb],[(1024,200211),hP]),([6,wc,wf,wy,wE,ww],[(1024,491727),hb]),([6,wc,wv,wy,wb,ww],[(1024,491727),hb,hH]),([6,wc,wn,wj,wb,wE],[hb,hP]),([7,2,wh,wa,wg,wd,wc,we,wi],[hg,hc,hd]),([7,2,wh,wa,wg,wd,wf,we,wp],[hg,hc,hd]),([7,2,wh,wa,wd,wc,wn,we,wb],[hg,he,hd]),([7,2,wh,wa,wd,wo,wf,we,wb],[hg,hd]),([7,2,wh,wa,wq,wc,wf,we,wb],[hg,ha,hd]),([7,2,wh,wg,wd,wc,wf,wk,wb],[he,ha,hd]),([7,2,wa,wg,wd,wc,wf,wj,wb],[])]
def t4 : BT := .nd (blockTree b6) [6,wa,wd,wl,ws,wt] (blockTree b7)
def t5 : BT := .nd t3 [6,wa,wu,wg,wd,wc,wj,wi] t4
def t6 : BT := .nd t2 [6,15,wa,wd,wc,wn,wj,wi] t5
def b8 : List Row := [([7,2,wa,wg,wm,wc,wf,we,wb],[ha,hd]),([7,15,wh,wa,wD,wd,wc,we,wi],[]),([7,15,wh,wa,wg,wd,wc,we,wi],[]),([7,15,wh,wa,wg,wd,wc,wj,wi],[]),([7,15,wh,wa,wg,wd,wc,wk,wi],[hg]),([7,15,wh,wa,wg,wd,wl,we,wi],[]),([7,15,wh,wa,wg,wd,wo,we,wi],[]),([7,15,wh,wa,wg,wd,we,wp,wi],[hc,ha,hw]),([7,15,wh,wa,wg,wr,wf,we,wp],[hc,ha,hd]),([7,15,wh,wa,wd,wq,wc,we,wi],[he]),([7,15,wh,wa,wd,wc,wo,we,wi],[]),([7,15,wh,wa,wd,wc,wf,wO,wb],[he,ha,hl]),([7,15,wh,wa,wd,wc,wf,we,wM],[he,ha,hd,hl]),([7,15,wh,wa,wd,wc,wP,we,wb],[he,hl]),([7,15,wh,wa,wd,wc,wn,we,wb],[he,hl]),([7,15,wh,wa,wd,wc,wn,we,wp],[he,hl]),([7,15,wh,wa,wd,wc,wn,we,wi],[]),([7,15,wh,wa,wd,wc,wn,wj,wb],[he]),([7,15,wh,wa,wd,wc,wn,wk,wb],[hg,he,hl]),([7,15,wh,wa,wd,wc,we,wb,wC],[he]),([7,15,wh,wa,wd,wc,we,wi,ww],[he,ha,hl]),([7,15,wh,wa,wd,wc,we,wi,wC],[]),([7,15,wh,wa,wd,wl,wn,we,wb],[]),([7,15,wh,wa,wd,wo,wn,we,wb],[hd]),([7,15,wh,wa,wd,wo,we,wb,wi],[ha,(248,0)]),([7,15,wh,wa,wd,wo,we,wi],[hE,(106,0),hv,(229,0)]),([7,15,wh,wa,wr,wc,wn,we,wb],[he]),([7,15,wh,wa,wr,wo,wf,we,wb],[ha,hd]),([7,15,wh,wa,wN,wc,wf,we,wb],[ha,hl]),([7,15,wh,wa,wq,wc,wf,we,wb],[ha]),([7,15,wh,wa,wq,wc,wf,wk,wb],[hg,ha]),([7,15,wh,wa,wq,wc,ws,we,wb],[ha]),([7,15,wh,wa,wq,wc,wn,we,wb],[hd]),([7,15,wh,wa,wq,wc,we,wb,wi],[]),([7,15,wh,wa,wc,wv,wt],[hc,hx,hC]),([7,15,wh,wD,wd,wc,wf,wk,wb],[hA,hl]),([7,15,wh,wg,wd,wc,wf,wk,wb],[hA,hl]),([7,15,wh,wg,wd,wc,wf,wk,wp],[hA,hl]),([7,15,wh,wg,wd,wc,wv,wt],[h1f]),([7,15,wh,wg,wd,wc,wn,wk,wb],[hl]),([7,15,wh,wg,wd,wc,we,wk,wi],[ha]),([7,15,wh,wg,wd,wc,wk,wb,wi],[])]
def b9 : List Row := [([7,15,wh,wg,wH,we,wp],[hc,hh,hT]),([7,15,wh,wg,wq,wc,wf,wk,wb],[hA]),([7,15,wh,wg,wc,wv,wt],[hx,hb]),([7,15,wh,wd,wq,wc,wf,wk,wb],[hg,hl]),([7,15,wh,wd,wc,wo,wf,wk,wb],[(152,0),(296,0)]),([7,15,wh,wd,wc,wf,wk,wb,ww],[hw,(296,0)]),([7,15,wh,wd,wc,wv,wI,wb],[h1f,(1024,201196)]),([7,15,wh,wd,wc,wn,we,wk,wb],[ha,(296,0)]),([7,15,wh,wd,wc,wn,wk,wb],[hE,(141,0),hv,hw,(241,0),h1g]),([7,15,wh,wH,wc,wf,wI],[(1024,312812),hT]),([7,15,wh,wH,wc,wf,wI,wb],[]),([7,15,wh,wq,wc,wf,we,wk,wb],[ha]),([7,15,wh,wq,wc,wf,wk,wb],[hK,(141,0),hv,(241,0)]),([7,15,wh,wc,wn,we,ww],[(1024,201229),hb,(1025,330227)]),([7,15,wh,wQ,wv,we,wb],[he,hb,hn]),([7,15,wh,wo,wn,we,wb],[(1024,33101),(1024,201005),(1025,300527),(1025,330223)]),([7,15,1088,wa,wg,wd,wc,we,wb],[hc,hd]),([7,15,wa,wx,wg,wd,wc,we,wi],[]),([7,15,wa,wx,wg,wd,wf,we,wp],[(56,0),hc,hd]),([7,15,wa,wx,wd,wc,wn,we,wb],[he]),([7,15,wa,wx,wd,wo,wf,we,wb],[(56,0),hd]),([7,15,wa,wx,wq,wc,wf,we,wb],[ha]),([7,15,wa,wx,wc,wf,wt],[hc,hx,hC]),([7,15,wa,wD,wd,wc,wf,wj,wb],[]),([7,15,wa,wD,wd,wl,wf,we,wb],[]),([7,15,wa,wD,wm,wc,wf,we,wb],[hd]),([7,15,wa,wg,wd,wm,wc,we,wi],[]),([7,15,wa,wg,wd,wm,wf,we,wp],[he,hd]),([7,15,wa,wg,wd,wc,wf,wB,wb],[]),([7,15,wa,wg,wd,wc,wf,wj,wb],[]),([7,15,wa,wg,wd,wc,wf,wj,wi],[]),([7,15,wa,wg,wd,wc,wf,wz,wb],[]),([7,15,wa,wg,wd,wc,wA,wt],[h1b]),([7,15,wa,wg,wd,wc,wn,wj,wb],[]),([7,15,wa,wg,wd,wc,we,wj,wi],[]),([7,15,wa,wg,wd,wc,wj,wb,wi],[]),([7,15,wa,wg,wd,wc,wj,wi],[(1024,198956),(1024,203811),h1h]),([7,15,wa,wg,wd,wL,wf,we,wb],[hd]),([7,15,wa,wg,wd,wl,wf,we,wb],[]),([7,15,wa,wg,wd,wl,wf,we,wp],[hd]),([7,15,wa,wg,wd,wl,wf,we,wi],[ha]),([7,15,wa,wg,wd,wl,wf,wy,wb],[])]
def t7 : BT := .nd (blockTree b8) [7,15,wh,wg,wd,wc,wk,wi] (blockTree b9)
def b10 : List Row := [([7,15,wa,wg,wd,wl,wf,wk,wb],[]),([7,15,wa,wg,wd,wl,ws,we,wb],[]),([7,15,wa,wg,wd,wo,wf,wj,wb],[]),([7,15,wa,wg,wd,wf,we,wj,wp],[ha]),([7,15,wa,wg,wd,wf,wj,wb,wp],[]),([7,15,wa,wg,wd,wj,wi],[hu,(1024,214052)]),([7,15,wa,wg,wr,wc,wf,wj,wb],[]),([7,15,wa,wg,wr,wl,wf,we,wb],[]),([7,15,wa,wg,wF,wc,wf,we,wb],[hd]),([7,15,wa,wg,wm,wc,wf,we,wb],[hd]),([7,15,wa,wg,wm,wc,wf,we,wi],[ha]),([7,15,wa,wg,wm,wc,wf,wy,wb],[hd]),([7,15,wa,wg,wm,wc,wf,wj,wb],[ha]),([7,15,wa,wg,wm,wc,wf,wk,wb],[hd]),([7,15,wa,wg,wm,wc,we,wb,wi],[ha]),([7,15,wa,wg,wm,wc,we,wi],[hv,hL,hU]),([7,15,wa,wg,wm,wl,wf,we,wb],[ha]),([7,15,wa,wg,wm,wo,wf,we,wb],[hd]),([7,15,wa,wg,wm,wf,we,wb,wp],[ha]),([7,15,wa,wg,wm,we,wi],[hL,(1024,214049)]),([7,15,wa,wg,wq,wc,wf,wj,wb],[]),([7,15,wa,wg,wq,wl,wf,we,wb],[]),([7,15,wa,wg,wc,wA,we,wG],[(1024,46275)]),([7,15,wa,wg,wl,wf,wG],[hs,hQ]),([7,15,wa,wg,wl,wf,wt],[(1024,33288),(1024,37380)]),([7,15,wa,wd,wm,wo,wf,we,wb],[hd]),([7,15,wa,wd,wq,wl,wf,we,wb],[]),([7,15,wa,wd,wc,wf,wn,wj,wb],[]),([7,15,wa,wd,wc,wf,wj,wb,ww],[]),([7,15,wa,wd,wc,wA,wI,wb],[h1i]),([7,15,wa,wd,wc,wn,we,wj,wb],[]),([7,15,wa,wd,wc,wn,wj,wb],[(1024,203822),(1024,198956)]),([7,15,wa,wd,wl,wo,wf,we,wb],[hd]),([7,15,wa,wd,wl,wf,wn,we,wb],[hc]),([7,15,wa,wd,wl,wf,we,wb,ww],[]),([7,15,wa,wd,wl,wf,wI],[(1024,215528),hD]),([7,15,wa,wd,wl,wf,wt],[hM,hD]),([7,15,wa,wd,wo,wf,we,wj,wb],[ha]),([7,15,wa,wd,wn,wj,wb],[(1024,210220),hu]),([7,15,wa,wm,wq,wc,wf,we,wb],[]),([7,15,wa,wm,wc,wo,wf,we,wb],[hd]),([7,15,wa,wm,wc,wf,wn,we,wb],[hc])]
def b11 : List Row := [([7,15,wa,wm,wc,we,wi],[hM,hn]),([7,15,wa,wm,wo,wf,we,wb],[ha,hv]),([7,15,wa,wm,we,wi],[hL,hn,(1024,210977),hB,hF,hR]),([7,15,wa,wq,wc,wl,wf,we,wb],[]),([7,15,wa,wq,wc,wf,we,wj,wb],[]),([7,15,wa,wq,wl,wf,we,wb],[hK,(1024,38500)]),([7,15,wa,wc,wf,wt,ww],[ho,hC,hH]),([7,15,wa,wc,wn,wj,wb],[hi,hb]),([7,15,wa,wl,193266,wf,we],[hM,h1e]),([7,15,wa,wl,wf,we,wE],[hj,hk]),([7,15,wa,wl,wf,we,wt],[hb,hk,hz]),([7,15,wa,wl,wf,wt],[hO,hj,hk,hz]),([7,15,wa,wl,wv,we,wb],[hi,hj]),([7,15,wa,wK,wf,we,wb],[he,hj,hk]),([7,15,wu,wq,wf,we,wb],[(1024,498721),hu,hm]),([7,15,3904,wg,wd,wc,wf,we,wb],[he,ha,hd]),([7,15,wx,wg,wd,wc,wf,wk,wb],[he,ha,hd]),([7,15,wx,wc,wf,we,wE],[he,hb,hn]),([7,15,wx,wc,wv,we,wb],[he,hb,hn]),([7,15,wg,wd,wm,wc,wf,wk,wb],[]),([7,15,wg,wd,wc,wl,wf,wk,wb],[]),([7,15,wg,wd,wc,wf,wj,wk,wb],[]),([7,15,wg,wd,wc,wf,wk,wz,wb],[]),([7,15,wg,wd,wf,wk,wp],[(1024,302291),hf]),([7,15,wg,wm,wv,we,wb],[hL,hV]),([7,15,wg,wH,wf,wj,wb],[hV,hu]),([7,15,wg,wc,wf,wj,ww],[(1024,626994),hb,(1025,300530)]),([7,15,wg,wc,wA,we,wG],[(1024,634053),(1024,502991)]),([7,15,wg,wc,wv,wb,wt],[(1024,504012),hb,hH]),([7,15,wg,wc,wn,wj,wb],[hi,hb,(1025,300527)]),([7,15,wg,wl,wv,we,wb],[hi,hb]),([7,15,wg,wQ,wf,wj,wb],[(1024,504070),hb]),([7,15,61680,wc,wf,we,ww],[hc,ho,hb]),([7,15,61680,wo,wf,we,wb],[hc,(1024,32975),hi]),([7,15,wd,wo,wf,wk,wb],[(1024,302287),hf]),([7,15,wq,wc,wf,wk,wb],[(1024,269519),hf]),([7,15,wq,wf,wv,we,wb],[(1024,498721),hf]),([7,15,wc,wf,we,wE,ww],[ho,hb]),([7,15,wc,wv,we,wb,ww],[ho,hb,hm]),([7,15,wo,wf,wv,we,wb],[hc,hb,hf]),([7,15,wo,wf,we,wb,wE],[he,(1024,32975),hf,hm]),([7,wa,wu,wg,wd,wc,wf,wj,wb],[])]
def t8 : BT := .nd (blockTree b10) [7,15,wa,wm,wc,wf,we,wb,ww] (blockTree b11)
def t9 : BT := .nd t7 [7,15,wa,wg,wd,wl,wf,wj,wb] t8
def b12 : List Row := [([7,wa,wu,wg,wm,wc,wf,we,wb],[(224,0)]),([7,wa,wu,wl,wf,we,wb],[hk,hj]),([7,wa,wg,wd,wr,wc,wf,wj,wb],[]),([7,wa,wg,wd,wc,wl,wf,wy,wb],[(104,0),(296,0)]),([7,wa,wg,wd,wc,wl,ws,we,wb],[]),([7,wa,wg,wd,wc,wf,wy,wj,wb],[(104,0),(296,0)]),([7,wa,wg,wd,wc,wj,wi],[(1024,199730),hP]),([7,wa,wg,wd,wR,wA,we,wb],[(1024,494638),(1024,503844)]),([7,wa,wg,wd,wl,ws],[hI,h1c,(1024,38383),hW,hR,(1025,214643)]),([7,wa,wg,wd,wl,ws,we],[(1024,35333),hQ,(1025,214547)]),([7,wa,wg,wd,wl,ws,we,wb],[h1d,(1024,35333),(1024,35432),(1024,35442),hU]),([7,wa,wg,wd,wl,ws,wb],[h1c,(1024,38383)]),([7,wa,wg,wd,wy,wp],[hh,(1024,493775),hf,hq,hp]),([7,wa,wg,wr,wm,wc,wf,we,wb],[hl]),([7,wa,wg,wr,wc,wl,wf,we,wb],[]),([7,wa,wg,wr,wc,wf,we,wj,wb],[]),([7,wa,wg,wr,wc,wf,wj,wb],[(1024,498990)]),([7,wa,wg,wr,wf,we,wp],[(1024,32979),hf]),([7,wa,wg,wr,we,wp],[h1i,ho,(1024,38081),hq,hp]),([7,wa,wg,wl,ws,we],[(105,0),(1024,33285),h1e,(1024,299628),(1025,214547),(1025,200306),hX]),([7,wa,wg,wl,ws,we,wb],[hb,(1024,37395)]),([7,wa,wd,wc,wn,wj,wb],[hP,(1024,199726)]),([7,wa,wd,wl,ws,we,wb],[h1d,hD,hz]),([7,wa,wd,wl,ws,wb],[(1024,35302),hI,(1024,38371),hr,(1025,210415),(1025,214643)]),([7,wa,wd,wo,wy,wb],[hh,(1024,528595),hf,hp,hq]),([7,wa,wc,wf,wy,wb,ww],[(1024,491727),hb,hH]),([7,wa,wc,wn,wj,wb],[hb,hP,(1024,199726),hm,(1025,499315)]),([7,wa,wl,ws,we,wb],[(58,0),hO,hj,hk,hr]),([7,wu,wx,wg,wd,wc,wf,we,wb],[hA,hd,hl]),([7,wu,wx,wc,wf,we,wb],[he,hn,hb]),([7,wg,61455,wc,wf,wj,wb],[hb,hi]),([7,wg,wd,wc,wA,wy,wb],[(1024,36038),(1024,494799)]),([7,wg,wd,wc,wv,wy,wb],[hf,(1024,494799)]),([7,wg,wd,wc,wy,wj,wb],[hh,(1024,494861)]),([7,wg,wd,wR,wA,we,wb],[(1024,633906),(1024,502830)]),([7,wg,wc,wQ,wf,wj,wb],[(1024,198924),(1024,200211),(1025,198982),(1025,295442)]),([7,wg,wc,wf,wy,wj,wb],[hb,hi]),([7,wg,wc,wf,wy,559359,wb],[hb,hf]),([7,wg,wc,wf,wy,wb,wE],[(56,0),hb,hf]),([7,wg,wc,wv,wy,wb],[hi,hb,hf,hS,(1025,38220),hH]),([7,61455,61680,wc,wf,we,wb],[(1024,494638),hb]),([8,2,wh,wa,wg,wd,wc,wf,we,wb],[hg,hc,hd,ht])]
def b13 : List Row := [([8,15,wh,wa,wg,wd,wc,wf,we,wb],[hc,hy,hd,ht,hG]),([8,15,wh,wa,wg,wd,wc,wf,we,wp],[hc,hy,hd,ht,hG]),([8,15,wh,wa,wg,wd,wc,wf,wy,wb],[hc,hy,hd,ht,hG]),([8,15,wh,wa,wg,wd,wc,wf,wk,wb],[hg,hc,hy,hd,ht,hG]),([8,15,wh,wa,wg,wd,wc,wf,wt],[ha,(184,0),hC,(1024,35442),(1024,38500),h1b]),([8,15,wh,wa,wg,wd,wc,ws,we,wb],[hc,hy,hd,ht,hG]),([8,15,wh,wa,wg,wd,wc,wn,we,wb],[hc,ht,hG]),([8,15,wh,wa,wg,wd,wc,we,wb,wi],[hc,hd]),([8,15,wh,wa,wg,wd,wc,we,wi],[hE,hK,(138,0),(217,0),(285,0),(1024,542753),h1h,hU]),([8,15,wh,wa,wg,wd,we,wp],[hc,ha,hh,h1j]),([8,15,wh,wa,wg,wr,wc,wf,we,wb],[hc,hd,ht]),([8,15,wh,wa,wg,wq,wc,wf,we,wb],[hy,hd,ht]),([8,15,wh,wa,wg,wc,wf,we,wG],[hc,(1024,46593),(1024,35346),(1024,36114),hQ,h1g,(1024,306706)]),([8,15,wh,wa,wg,wc,wf,wG],[ha,hI,hs]),([8,15,wh,wa,wg,wc,wf,wt],[hA,ha,hx,hb]),([8,15,wh,wa,wd,wq,wc,wf,we,wb],[he,hd,hG]),([8,15,wh,wa,wd,wc,wo,wf,we,wb],[he,(200,0),hd,ht,(368,0)]),([8,15,wh,wa,wd,wc,wf,we,wb,ww],[he,ha,hd,hl,(368,0)]),([8,15,wh,wa,wd,wc,wf,wI],[ha,(1024,312812),(1024,50660)]),([8,15,wh,wa,wd,wc,wf,wI,wb],[hc,hA,(1024,33262),h1c,hD,(1024,201199)]),([8,15,wh,wa,wd,wc,wf,wt],[ha,(1024,308716),hn]),([8,15,wh,wa,wd,wc,wn,we],[(1024,50788),h1g]),([8,15,wh,wa,wd,wc,wn,we,wb],[hE,he,(97,0),(106,0),(181,0),(217,0),hl,(305,0),(1024,210982),h1g,(1024,50788),(1024,493868)]),([8,15,wh,wa,wd,wc,we,wi],[hM,hn]),([8,15,wh,wa,wd,wc,we,wt],[hO,hh,(1025,36467),hz,(1025,527987)]),([8,15,wh,wa,wd,wo,we],[hh,(1024,46593),(1024,215557),hq,hR]),([8,15,wh,wa,wd,wo,we,wb],[ha,hh,(1024,505032)]),([8,15,wh,wa,wd,we,wp],[he,hh,hM,hn,hp,hY,(1025,36467),hr]),([8,15,wh,wa,wq,wc,wf,we,wb],[hE,(138,0),ha,hv,(181,0),(217,0),(305,0),h1b,(1024,503844),(1024,504008),(1024,491820),(1024,495948)]),([8,15,wh,wa,wq,wc,we,wb],[(1024,542917),hh]),([8,15,wh,wa,wc,wf,we,wE],[hg,hc,(1024,312940),hb]),([8,15,wh,wa,wc,wf,we,wt],[hc,hb,hn,hz]),([8,15,wh,wa,wc,wf,wt],[hE,(114,0),hc,hC,hn,(1024,201203),hz]),([8,15,wh,wa,wc,wv,we,wb],[hc,hi,hb]),([8,15,wh,wa,wc,wn,we],[hb,hZ,(1024,201229),hq,hm]),([8,15,wh,wa,wc,wn,we,wb],[hi,hb]),([8,15,wh,wg,wd,wc,wf,we,wk,wb],[hA,hd,(368,0)]),([8,15,wh,wg,wd,wc,wf,wk,wb],[(97,0),hA,(146,0),hv,(181,0),(185,0),(217,0),hl,(305,0),(314,0),(1024,306706)]),([8,15,wh,wg,wd,wc,wv,we,wb],[h1f,(1024,528723),(1024,494927)]),([8,15,wh,wg,wd,wQ,we,wb],[he,hh,h1j]),([8,15,wh,wg,wH,wc,wf,we],[(1024,312940),hT]),([8,15,wh,wg,wH,wc,wf,we,wb],[hT,h1h,(1024,494861),h1k])]
def t10 : BT := .nd (blockTree b12) [8,15,wh,wa,wD,wd,wc,wf,we,wb] (blockTree b13)
def b14 : List Row := [([8,15,wh,wg,wH,wc,we,wb],[ha,(1024,542917),hh]),([8,15,wh,wg,wc,wf,we,wG],[he,h1l,h1m]),([8,15,wh,wg,wc,wf,we,ww],[hg,(112,0),ha,h1l,hb]),([8,15,wh,wg,wc,wf,wG],[(1024,273714),hs,(1024,204051),hW,hY]),([8,15,wh,wg,wc,wv,we,wb],[ha,hi,hb]),([8,15,wh,wg,wc,wn,we,wb],[hg,hi,hb,(1025,330223)]),([8,15,wa,wx,wg,wd,wc,wf,we,wb],[hc,hd,ht]),([8,15,wa,wx,wc,wf,we,wb],[hc,hM,hb]),([8,15,wa,wg,wd,wm,wc,wf,we,wb],[ht]),([8,15,wa,wg,wd,wc,wl,wf,we,wb],[]),([8,15,wa,wg,wd,wc,wf,we,wj,wb],[]),([8,15,wa,wg,wd,wc,wf,wj,wb],[hv,hi,(1024,203811),(1024,198956),h1k,(1024,498990)]),([8,15,wa,wg,wd,wc,wA,we,wb],[h1i,(1024,36038),(1024,46275),(1024,50371),(1024,504008)]),([8,15,wa,wg,wd,wl,wf],[hI,hs,hQ,hW,hN,hR]),([8,15,wa,wg,wd,wl,wf,we],[(1024,300652),hQ,hm]),([8,15,wa,wg,wd,wl,wf,we,wb],[hv,hD,hQ,(1024,38500),(1024,36466),h1f]),([8,15,wa,wg,wd,wl,wf,wb],[hs,(1024,202223)]),([8,15,wa,wg,wd,wf,we,wp],[ha,(1024,528595),hf]),([8,15,wa,wg,wd,wf,wj,wb],[hV,hu]),([8,15,wa,wg,wd,we,wp],[hh,ho,hf,(1025,35027),hp]),([8,15,wa,wg,wm,wc,wf,we,wb],[hv,hd,(217,0),hL,(1024,201199),(1024,36466),hU,(1024,528723)]),([8,15,wa,wg,wm,wc,wf,wb],[hI,hs]),([8,15,wa,wg,wm,wf,we,wb],[(1024,541729),hL]),([8,15,wa,wg,wc,wf,wj,wb],[hx,hb]),([8,15,wa,wg,wc,wf,wb,wt],[hx,hb,hH,(1025,499314)]),([8,15,wa,wg,wl,wf,we],[hx,(1024,33285),h1e,hm,(1025,214547),hN]),([8,15,wa,wg,wl,wf,we,wb],[hb,hi]),([8,15,wa,wd,wl,wf,we,wb],[(1024,300524),hD,hz]),([8,15,wa,wd,wl,wf,wb],[(1024,36326),(1024,202223),hD,hr,hB,hN]),([8,15,wa,wd,wo,wf,we,wb],[ha,ho,hf]),([8,15,wa,wd,wo,we,wb],[hh,(1024,496840),hf,(1025,35023),hq]),([8,15,wa,wm,wc,wf,we,wb],[(1024,266732),hn]),([8,15,wa,wm,wc,wf,wb],[hs,(1024,201199),hn,(1025,209391),hB,hN]),([8,15,wa,wm,wf,we,wb],[hn,hL,(1024,210977),hB,hN,hp,hF,(1025,532082)]),([8,15,wa,wq,wc,wf,we,wb],[ho,hf]),([8,15,wa,wq,wc,we,wb],[hh,hf,(1024,495816),hJ,hp]),([8,15,wa,wq,wf,we,wb],[hf,hu,(1024,495652),hJ,hm,hp]),([8,15,wa,wc,wf,we,wb,ww],[ho,hb,hm]),([8,15,wa,wl,wf,we,wb],[hO,hj,hk,hr,hp]),([8,15,wa,wo,wf,we,wb],[hc,hi,(1024,32975),hf,hq,hm,hp,(1025,499314)]),([8,15,wu,wg,wd,wf,we,wb],[hu,ho,hm,hB]),([8,15,wg,61680,wc,wf,we,wb],[ha,hi,hb])]
def b15 : List Row := [([8,15,wg,wd,wc,wf,wj,wb],[he,(1024,499023),(1024,630066)]),([8,15,wg,wd,wc,wf,wk,wb],[ho,hf]),([8,15,wg,wd,wc,wA,we,wb],[(1024,634067),(1024,502991)]),([8,15,wg,wd,wc,wv,we,wb],[hf,ho]),([8,15,wg,wd,wc,we,wj,wb],[hh,h1k,hr,hF]),([8,15,wg,wd,wf,wv,we,wb],[hV,hf,h1a,hS]),([8,15,wg,wd,wf,we,wj,wb],[hc,hu,h1k,hr,hF]),([8,15,wg,wd,wf,wj,wb],[hu,(1024,496909),hV,hW,hF,(1025,35020),hr]),([8,15,wg,wd,wv,we,wb],[hf,hu,ho,h1a,hm,hB,hS]),([8,15,wg,wc,wf,wv,we,wb],[ha,hb,hf,h1a,hS]),([8,15,wg,wc,wf,we,wj,wb],[hb,hi,hr,hF]),([8,15,wg,wc,wf,we,wb,wE],[h1l,hb,hm]),([8,15,wg,wc,wf,wj,wb],[hK,(1024,495885),hb,hi,hr,(1025,300526),hF]),([8,15,wg,wc,wv,we,wb],[hb,hf,hi,hS,hm,h1a]),([8,wa,wg,wd,wc,wf,wy,wb],[(104,0),hw,hf,(1024,494799)]),([8,wa,wg,wd,wc,wy,wb],[hh,(1024,493775),hf,(1025,38088),hq]),([8,wa,wg,wr,wc,wf,we,wb],[hf,ho]),([8,wa,wg,wr,wc,wf,wb],[h1n,(1024,33262),hf,hp,hX,hJ,(1025,264524)]),([8,wa,wg,wr,wc,we,wb],[h1i,ho,(1024,38081),(1025,37062),hp]),([8,wa,wg,wc,wf,wy,wb],[(80,0),(97,0),hi,hb,hf,hq,hJ,hH]),([9,15,wh,wa,wg,wd,wc,wf],[hd,hI,hs,hZ,hN,hX]),([9,15,wh,wa,wg,wd,wc,wf,we],[hy,hd,(1024,312940),hZ,hm]),([9,15,wh,wa,wg,wd,wc,wf,we,wb],[hE,hc,hK,(138,0),ha,(178,0),(184,0),hy,(194,0),hd,(217,0),(229,0),(241,0),ht,(273,0),(282,0),hG,(377,0),(386,0),hb,hh,hs,hu,hP,hU,(1024,506188),(1024,36466),(1024,50788)]),([9,15,wh,wa,wg,wd,wc,wf,wb],[hc,hd,hs,h1n]),([9,15,wh,wa,wg,wd,wc,we],[hh,hZ,(1024,215557),hR,hq]),([9,15,wh,wa,wg,wd,wc,we,wb],[hc,hd,hh,h1j]),([9,15,wh,wa,wg,wc,wf,we],[(152,0),ha,hb,hZ,hi,hm,hq]),([9,15,wh,wa,wg,wc,wf,we,wb],[hA,(152,0),ha,hd,hx,hb]),([9,15,wh,wa,wd,wc,wf,we,wb],[he,ha,hl,hO,hn,hz]),([9,15,wh,wa,wd,wc,wf,wb],[he,ha,hs,h1n,hn,hB,hp,hN]),([9,15,wh,wa,wd,wc,we,wb],[he,hh,hn,hM,hY,hp,hB,hX,hr]),([9,15,wh,wa,wc,wf,we,wb],[hE,(114,0),hc,hb,hn,hi,hr,hB,hp]),([9,15,wh,wg,wd,wc,wf,we,wb],[hc,hd,h1m,h1l]),([9,15,wh,wg,wd,wc,wf,wb],[hI,hs,h1n,hr,hW]),([9,15,wh,wg,wd,wc,we,wb],[ha,hv,hh,h1m,h1j,hY,hR,hr,hF]),([9,15,wh,wg,wc,wf,we,wb],[hE,(114,0),ha,hv,h1m,hb,hi,hr,hF,hY]),([9,15,wa,wg,wd,wc,wf,we,wb],[hf,ho]),([9,15,wa,wg,wd,wc,wf,wb],[hI,hs,hf,hp,hX,hJ,hq]),([9,15,wa,wg,wd,wc,we,wb],[hh,hf,ho,hJ,hq]),([9,15,wa,wg,wd,wf,we,wb],[hf,hu,ho,hJ,hm,hB,hq,hp]),([9,15,wa,wg,wc,wf,we,wb],[hb,hf,hi,hq,hm,hJ,hp])]
def t11 : BT := .nd (blockTree b14) [8,15,wg,wd,wc,wf,wv,wb] (blockTree b15)
def t12 : BT := .nd t10 [8,15,wh,wg,wH,wc,we] t11
def t13 : BT := .nd t9 [7,wa,wu,wg,wd,wl,wf,we,wb] t12
def t14 : BT := .nd t6 [7,2,wa,wg,wd,wl,wf,we,wb] t13
def tab : BT := t14
def pred := bigStep 1048575 624450 pd pm gr tab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb0 : Covered pred (blockTree b0) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1 : Covered pred (blockTree b1) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb2 : Covered pred (blockTree b2) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb3 : Covered pred (blockTree b3) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb4 : Covered pred (blockTree b4) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb5 : Covered pred (blockTree b5) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb6 : Covered pred (blockTree b6) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb7 : Covered pred (blockTree b7) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb8 : Covered pred (blockTree b8) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb9 : Covered pred (blockTree b9) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb10 : Covered pred (blockTree b10) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb11 : Covered pred (blockTree b11) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb12 : Covered pred (blockTree b12) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb13 : Covered pred (blockTree b13) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb14 : Covered pred (blockTree b14) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb15 : Covered pred (blockTree b15) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct0 : Covered pred t0 := coveredNode cb0 cb1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct1 : Covered pred t1 := coveredNode cb2 cb3 (h := [hw]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct2 : Covered pred t2 := coveredNode ct0 ct1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct3 : Covered pred t3 := coveredNode cb4 cb5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct4 : Covered pred t4 := coveredNode cb6 cb7 (h := [h1d,hD]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct5 : Covered pred t5 := coveredNode ct3 ct4 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct6 : Covered pred t6 := coveredNode ct2 ct5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct7 : Covered pred t7 := coveredNode cb8 cb9 (h := [(97,0),hv,(229,0)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct8 : Covered pred t8 := coveredNode cb10 cb11 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct9 : Covered pred t9 := coveredNode ct7 ct8 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct10 : Covered pred t10 := coveredNode cb12 cb13 (h := [hc,hy,hd,ht,hG]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct11 : Covered pred t11 := coveredNode cb14 cb15 (h := [hs,hf,h1a,(1025,264524),hS]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct12 : Covered pred t12 := coveredNode ct10 ct11 (h := [hh,hT,h1h,hq,(1025,536179),hm]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct13 : Covered pred t13 := coveredNode ct9 ct12 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct14 : Covered pred t14 := coveredNode ct6 ct13 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price : Floor9 := by
  intro g ag s hs
  have non : ∃ x y, g x ≠ g y := by
    refine ⟨pt 9 (l9 1),pt 9 (l9 0),?_⟩
    rw [ag,ag]
    decide
  exact bigLB g (List.ofFn l9) 1048575 624450 xy pd pm gr tab 9 10 rfl
    (by decide +kernel) (encProfile l9 g 624450 (by decide) ag) (by decide +kernel) non
    (by decide +kernel) (by decide +kernel) ct14 (by decide +kernel) s hs
end P9
namespace P93
def xy : List Nat := [31,992,31744,1015808,33825,67650,135300,270600]
def pd : List (Nat × Nat) := [(1,447171),(2,113570),(3,3858),(4,54602),(5,14438),(6,3824),(7,5563),(8,2078),(9,1740),(10,421),(11,17),(12,203),(13,38),(14,16),(15,11),(16,6),(18,3)]
def pm : List (Nat × Nat) := [(0,302210),(2,302210),(3,302210),(4,302210),(5,302210),(6,302210),(8,302210),(9,302210),(13,302210),(14,302210),(16,302210),(17,302210),(19,302210)]
def gr : List (List Nat) := [[5,7,6,8,9,0,2,1,3,4,10,12,11,13,14,15,17,16,18,19]]
abbrev wa : Nat := 31744
abbrev wb : Nat := 67650
abbrev wc : Nat := 33825
abbrev wd : Nat := 135300
abbrev we : Nat := 1015808
abbrev wf : Nat := 270600
abbrev wg : Nat := 1020036
abbrev wh : Nat := 992
abbrev wi : Nat := 294152
abbrev wj : Nat := 271336
abbrev wk : Nat := 34785
abbrev wl : Nat := 68578
abbrev wm : Nat := 1017922
abbrev wn : Nat := 33855
abbrev wo : Nat := 135327
abbrev wp : Nat := 31775
abbrev wq : Nat := 304425
abbrev wr : Nat := 294888
abbrev ws : Nat := 270623
abbrev wt : Nat := 31746
abbrev wu : Nat := 262144
abbrev wv : Nat := 305129
abbrev ww : Nat := 32736
abbrev wx : Nat := 2050
abbrev wy : Nat := 293888
abbrev wz : Nat := 33953
abbrev wA : Nat := 295969
abbrev wB : Nat := 67778
abbrev wC : Nat := 294912
abbrev wD : Nat := 270728
abbrev wE : Nat := 33827
abbrev wF : Nat := 263136
abbrev wG : Nat := 294280
abbrev wH : Nat := 31872
abbrev wI : Nat := 4224
abbrev wJ : Nat := 202950
abbrev wK : Nat := 1022150
abbrev wL : Nat := 1047552
abbrev wM : Nat := 101475
abbrev wN : Nat := 296929
abbrev wO : Nat := 1016865
abbrev wP : Nat := 294175
abbrev wQ : Nat := 169125
abbrev wR : Nat := 1047583
abbrev wS : Nat := 1015839
abbrev wT : Nat := 135302
abbrev wU : Nat := 102371
abbrev wV : Nat := 777975
abbrev wW : Nat := 913275
abbrev wX : Nat := 162948
abbrev wY : Nat := 97346
abbrev wZ : Nat := 262272
abbrev w1a : Nat := 64545
abbrev w1b : Nat := 294016
abbrev w1c : Nat := 1014750
abbrev w1d : Nat := 304447
abbrev w1e : Nat := 397444
abbrev w1f : Nat := 32767
abbrev w1g : Nat := 1024264
abbrev w1h : Nat := 1016831
abbrev w1i : Nat := 296097
abbrev w1j : Nat := 1024
abbrev w1k : Nat := 326656
abbrev w1l : Nat := 2048
abbrev w1m : Nat := 1016800
abbrev w1n : Nat := 430212
abbrev w1o : Nat := 67679
abbrev w1p : Nat := 38049
abbrev w1q : Nat := 329794
abbrev w1r : Nat := 1020032
abbrev w1s : Nat := 270602
abbrev w1t : Nat := 32768
abbrev w1u : Nat := 980925
abbrev w1v : Nat := 136164
abbrev w1w : Nat := 1015936
abbrev w1x : Nat := 35873
abbrev w1y : Nat := 1015810
abbrev w1z : Nat := 64512
abbrev w1A : Nat := 326953
abbrev w1B : Nat := 262175
abbrev w1C : Nat := 98274
abbrev w1D : Nat := 1021093
abbrev w1E : Nat := 68674
abbrev w1F : Nat := 1048544
abbrev w1G : Nat := 338250
abbrev w1H : Nat := 274824
abbrev w1I : Nat := 23552
abbrev w1J : Nat := 136324
abbrev w1K : Nat := 1017858
abbrev w1L : Nat := 295904
abbrev w1M : Nat := 1016832
abbrev w1N : Nat := 294154
abbrev w1O : Nat := 71874
abbrev w1P : Nat := 271338
abbrev w1Q : Nat := 294880
abbrev w1R : Nat := 65505
abbrev w1S : Nat := 777239
abbrev w1T : Nat := 1018050
abbrev w1U : Nat := 1020038
abbrev w1V : Nat := 137348
abbrev w1W : Nat := 65536
abbrev w1X : Nat := 295040
abbrev w1Y : Nat := 304553
abbrev w1Z : Nat := 34787
abbrev w2a : Nat := 1017856
abbrev w2b : Nat := 338922
abbrev w2c : Nat := 137350
abbrev w2d : Nat := 1025000
abbrev w2e : Nat := 271359
abbrev w2f : Nat := 405900
abbrev w2g : Nat := 1021060
abbrev w2h : Nat := 330722
abbrev w2i : Nat := 303368
abbrev w2j : Nat := 168068
abbrev w2k : Nat := 1022086
abbrev w2l : Nat := 169151
abbrev w2m : Nat := 327657
abbrev w2n : Nat := 295999
abbrev w2o : Nat := 1020063
abbrev w2p : Nat := 1022146
abbrev w2q : Nat := 266368
abbrev w2r : Nat := 1022084
abbrev w2s : Nat := 397471
abbrev w2t : Nat := 100418
abbrev w2u : Nat := 294911
abbrev w2v : Nat := 1020900
abbrev w2w : Nat := 1047684
abbrev w2x : Nat := 1013790
abbrev w2y : Nat := 1018850
abbrev w2z : Nat := 1015812
abbrev ha : Nat × Nat := (168,0)
abbrev hb : Nat × Nat := (128,0)
abbrev hc : Nat × Nat := (96,0)
abbrev hd : Nat × Nat := (72,0)
abbrev he : Nat × Nat := (216,0)
abbrev hf : Nat × Nat := (1024,39139)
abbrev hg : Nat × Nat := (56,0)
abbrev hh : Nat × Nat := (1024,231463)
abbrev hi : Nat × Nat := (129,0)
abbrev hj : Nat × Nat := (240,0)
abbrev hk : Nat × Nat := (1024,496882)
abbrev hl : Nat × Nat := (304,0)
abbrev hm : Nat × Nat := (1024,49633)
abbrev hn : Nat × Nat := (169,0)
abbrev ho : Nat × Nat := (1024,603505)
abbrev hp : Nat × Nat := (73,0)
abbrev hq : Nat × Nat := (97,0)
abbrev hr : Nat × Nat := (176,0)
abbrev hs : Nat × Nat := (1024,491569)
abbrev ht : Nat × Nat := (1024,37106)
abbrev hu : Nat × Nat := (1024,247270)
abbrev hv : Nat × Nat := (136,0)
abbrev hw : Nat × Nat := (184,0)
abbrev hx : Nat × Nat := (2,0)
abbrev hy : Nat × Nat := (1024,377422)
abbrev hz : Nat × Nat := (272,0)
abbrev hA : Nat × Nat := (1024,598385)
abbrev hB : Nat × Nat := (232,0)
abbrev hC : Nat × Nat := (1024,35047)
abbrev hD : Nat × Nat := (296,0)
abbrev hE : Nat × Nat := (1024,507937)
abbrev hF : Nat × Nat := (1024,33265)
abbrev hG : Nat × Nat := (1024,37265)
abbrev hH : Nat × Nat := (1025,234994)
abbrev hI : Nat × Nat := (106,0)
abbrev hJ : Nat × Nat := (1024,238641)
abbrev hK : Nat × Nat := (1024,35302)
abbrev hL : Nat × Nat := (1024,33010)
abbrev hM : Nat × Nat := (1024,491762)
abbrev hN : Nat × Nat := (1024,39393)
abbrev hO : Nat × Nat := (217,0)
abbrev hP : Nat × Nat := (1024,609601)
abbrev hQ : Nat × Nat := (1024,509158)
abbrev hR : Nat × Nat := (1024,36433)
abbrev hS : Nat × Nat := (1024,37350)
abbrev hT : Nat × Nat := (57,0)
abbrev hU : Nat × Nat := (1024,235555)
abbrev hV : Nat × Nat := (1024,607558)
abbrev hW : Nat × Nat := (1024,609606)
abbrev hX : Nat × Nat := (180,0)
abbrev hY : Nat × Nat := (1024,593265)
abbrev hZ : Nat × Nat := (1025,238162)
abbrev h1a : Nat × Nat := (144,0)
abbrev h1b : Nat × Nat := (104,0)
abbrev h1c : Nat × Nat := (1024,37198)
abbrev h1d : Nat × Nat := (181,0)
abbrev h1e : Nat × Nat := (82,0)
abbrev h1f : Nat × Nat := (228,0)
abbrev h1g : Nat × Nat := (241,0)
abbrev h1h : Nat × Nat := (1024,606244)
abbrev h1i : Nat × Nat := (368,0)
abbrev h1j : Nat × Nat := (1024,229425)
abbrev h1k : Nat × Nat := (1024,36326)
abbrev h1l : Nat × Nat := (1024,238162)
abbrev h1m : Nat × Nat := (18,0)
abbrev h1n : Nat × Nat := (140,0)
abbrev h1o : Nat × Nat := (1024,232497)
abbrev h1p : Nat × Nat := (138,0)
abbrev h1q : Nat × Nat := (22,0)
abbrev h1r : Nat × Nat := (196,0)
abbrev h1s : Nat × Nat := (224,0)
abbrev h1t : Nat × Nat := (1024,592274)
abbrev h1u : Nat × Nat := (1024,37190)
abbrev h1v : Nat × Nat := (148,0)
abbrev h1w : Nat × Nat := (112,0)
abbrev h1x : Nat × Nat := (192,0)
abbrev h1y : Nat × Nat := (1024,237617)
abbrev h1z : Nat × Nat := (229,0)
abbrev h1A : Nat × Nat := (1024,234994)
abbrev h1B : Nat × Nat := (1024,36082)
abbrev h1C : Nat × Nat := (156,0)
abbrev h1D : Nat × Nat := (1025,37106)
abbrev h1E : Nat × Nat := (141,0)
abbrev h1F : Nat × Nat := (1025,35047)
abbrev h1G : Nat × Nat := (1025,33265)
abbrev h1H : Nat × Nat := (376,0)
abbrev h1I : Nat × Nat := (1024,247110)
abbrev h1J : Nat × Nat := (1024,367182)
abbrev h1K : Nat × Nat := (1024,606529)
abbrev h1L : Nat × Nat := (1024,246817)
abbrev h1M : Nat × Nat := (1024,238916)
abbrev h1N : Nat × Nat := (1024,238926)
abbrev h1O : Nat × Nat := (1024,603538)
abbrev h1P : Nat × Nat := (1024,593138)
abbrev h1Q : Nat × Nat := (1024,37105)
abbrev h1R : Nat × Nat := (1024,333390)
abbrev h1S : Nat × Nat := (1024,596337)
abbrev h1T : Nat × Nat := (1024,595313)
abbrev h1U : Nat × Nat := (1024,342243)
abbrev h1V : Nat × Nat := (1025,36433)
abbrev h1W : Nat × Nat := (1024,33009)
abbrev h1X : Nat × Nat := (1024,49473)
abbrev h1Y : Nat × Nat := (1024,49380)
abbrev h1Z : Nat × Nat := (1024,375026)
abbrev h2a : Nat × Nat := (1024,247369)
abbrev h2b : Nat × Nat := (1024,377417)
abbrev h2c : Nat × Nat := (1024,497009)
abbrev h2d : Nat × Nat := (1024,607553)
abbrev h2e : Nat × Nat := (1024,238961)
abbrev h2f : Nat × Nat := (1024,592114)
abbrev h2g : Nat × Nat := (1025,231924)
abbrev h2h : Nat × Nat := (1025,396879)
abbrev h2i : Nat × Nat := (1025,374353)
abbrev h2j : Nat × Nat := (1024,36241)
abbrev h2k : Nat × Nat := (1024,237889)
abbrev h2l : Nat × Nat := (1024,246821)
abbrev h2m : Nat × Nat := (1024,491889)
abbrev h2n : Nat × Nat := (1024,37449)
abbrev h2o : Nat × Nat := (1025,35058)
abbrev h2p : Nat × Nat := (1025,332175)
abbrev h2q : Nat × Nat := (1025,341359)
abbrev h2r : Nat × Nat := (1025,369231)
abbrev h2s : Nat × Nat := (1025,231826)
abbrev h2t : Nat × Nat := (1025,39281)
abbrev h2u : Nat × Nat := (1025,328166)
def b0 : List Row := [([2,wa,296099,wK],[]),([2,wt,w1i,wK],[]),([2,wc,294018,wK],[]),([2,wc,294282,wK],[]),([2,wE,w1b,wK],[]),([2,wE,wG,wK],[]),([2,33955,wi,wK],[]),([3,2,wa,w1i,wK],[]),([3,2,wc,w1b,wK],[]),([3,2,wc,wG,wK],[]),([3,2,wz,wi,wK],[hd]),([3,31,wc,wG,w2p],[]),([3,31,w1p,wi,w2p],[]),([3,31,w1p,wG,wm],[]),([3,31,wb,326784,w1D],[]),([3,31,wb,326784,1021925],[]),([3,31,wb,327048,w1D],[]),([3,130,wc,wi,wK],[]),([3,wx,wa,w1i,wg],[]),([3,wx,wa,wN,wg],[]),([3,wx,wc,w1b,wg],[]),([3,wx,wc,wG,wg],[]),([3,wx,wz,wi,wg],[]),([3,wx,wk,wy,wg],[]),([3,2178,wc,wi,wg],[]),([3,3042,wc,wi,w2k],[]),([3,6274,wc,wi,we],[]),([3,wa,wc,262274,wK],[]),([3,wa,wc,264322,wg],[]),([3,wa,wc,270730,wK],[]),([3,wa,wc,273386,w2k],[]),([3,wa,wc,363490,430239],[]),([3,wa,wE,wZ,wK],[]),([3,wa,wE,wD,wK],[]),([3,wa,wn,wb,299136],[]),([3,wa,wn,w2q,wm],[]),([3,wa,wn,w1H,w2p],[]),([3,wa,33955,wf,wK],[]),([3,wa,35875,wj,w2k],[])]
def b1 : List Row := [([3,wa,wb,w2l,w1X],[]),([3,wa,wb,296099,wg],[]),([3,wa,wB,w2l,wC],[]),([3,wa,wl,wo,295936],[]),([3,wa,wl,136351,wC],[]),([3,wt,wc,wZ,wK],[]),([3,wt,wc,wD,wK],[]),([3,wt,wc,wj,w2k],[]),([3,wt,wz,wf,wK],[hd]),([3,wt,wk,wf,w2k],[]),([3,wt,35875,wj,wg],[]),([3,wt,36835,wf,wg],[]),([3,wt,wb,w1i,wg],[]),([3,wt,wb,wN,wg],[]),([3,wt,wM,wv,wg],[]),([3,wt,wU,wd,wC],[]),([3,wt,wU,wv,wg],[]),([3,31874,wc,wf,wK],[]),([3,wc,wb,294018,wg],[]),([3,wc,wb,294282,wg],[]),([3,wc,wl,w1k,430239],[]),([3,wc,wJ,294282,we],[]),([3,wE,wb,w1b,wg],[]),([3,wE,wb,wG,wg],[]),([3,wE,wd,wG,wm],[]),([3,wE,wJ,wG,we],[]),([3,wn,wb,326784,wg],[]),([3,wn,wd,w1b,wm],[]),([3,wn,wQ,wG,wm],[]),([3,wn,w1b,wm,wg],[]),([3,33955,wb,wi,wg],[]),([3,33955,wJ,wi,we],[]),([3,wl,wo,wA,w1k],[]),([3,wl,wo,w1k,wO],[]),([4,2,128,wc,wi,wK],[hd,hc]),([4,2,wh,wc,wi,w2r],[]),([4,2,wh,w1x,wi,wg],[]),([4,2,wI,wc,wi,wm],[hg,hd,hc])]
def t0 : BT := .nd (blockTree b0) [3,wa,36835,wf,w2k] (blockTree b1)
def b2 : List Row := [([4,2,wa,wc,wD,wK],[]),([4,2,wa,wc,wj,w2r],[]),([4,2,wa,wz,wf,wK],[hc]),([4,2,wa,wk,wf,w2r],[]),([4,2,wa,w1x,wj,wg],[]),([4,2,wa,36833,wf,wg],[]),([4,2,wa,wb,w1i,wg],[]),([4,2,wa,wb,wN,wg],[]),([4,2,wa,wM,wv,wg],[]),([4,2,wa,wU,wd,wC],[hc,hb]),([4,2,wa,wU,wv,wg],[]),([4,2,wH,wc,wf,wK],[hd,hc]),([4,2,wc,wb,w1b,wg],[]),([4,2,wc,wb,wG,wg],[]),([4,2,wc,wd,wG,wm],[hc]),([4,2,wc,wJ,wG,we],[]),([4,2,wz,wb,wi,wg],[hc]),([4,2,wz,wd,wi,wm],[hg,hc]),([4,2,wz,wJ,wi,we],[hc]),([4,2,wk,wb,wy,wg],[hc]),([4,2,wk,wM,wi,wg],[hc]),([4,31,wh,wb,w1A,w2g],[]),([4,31,wh,w1E,w1A,wg],[]),([4,31,wI,wa,wA,wm],[hc]),([4,31,wI,wc,wy,wm],[hd]),([4,31,wI,wc,wi,wm],[]),([4,31,wI,wc,wi,w2p],[hg]),([4,31,wI,wc,wG,wm],[]),([4,31,wI,w1p,wi,wm],[]),([4,31,w1I,wb,wv,wg],[]),([4,31,wa,wc,wb,299136],[]),([4,31,wa,wc,w2q,wm],[]),([4,31,wa,wc,w1H,w2p],[hc]),([4,31,wa,wc,363490,w1n],[]),([4,31,wa,wk,wb,299136],[]),([4,31,wa,wk,362562,w1n],[]),([4,31,wa,w1p,wf,w2p],[hd,hc]),([4,31,wa,w1p,w1H,wm],[])]
def b3 : List Row := [([4,31,wa,wb,169957,w1X],[]),([4,31,wa,wb,w1X,w1D],[]),([4,31,wa,wb,w1X,1021925],[]),([4,31,wa,wb,w1i,wg],[]),([4,31,wa,wb,w1i,wK],[]),([4,31,wa,wb,296105,wg],[]),([4,31,wa,wb,296161,wg],[]),([4,31,wa,wb,wN,w1n],[]),([4,31,wa,wb,wN,wg],[]),([4,31,wa,wb,296937,wg],[]),([4,31,wa,wb,300193,wg],[]),([4,31,wa,wb,301025,wg],[]),([4,31,wa,wb,303496,w1D],[]),([4,31,wa,wb,wv,w2g],[]),([4,31,wa,wB,wQ,wC],[]),([4,31,wa,wl,wd,295936],[]),([4,31,wa,wl,w1J,wC],[]),([4,31,wa,wl,wA,w1n],[]),([4,31,wa,wl,w1i,wg],[]),([4,31,wa,wl,wN,wg],[]),([4,31,wa,w1E,wv,wg],[]),([4,31,wa,69602,wd,wC],[hc]),([4,31,wa,wd,w1i,wm],[]),([4,31,wa,w1i,329922,wg],[]),([4,31,wa,w1i,wm,wg],[]),([4,31,wa,wN,w1q,wg],[]),([4,31,wa,wN,w2h,wg],[]),([4,31,wa,wN,wm,wg],[]),([4,31,wH,wc,wf,w2p],[hd,hc]),([4,31,wH,w1p,wf,wm],[hd,hc]),([4,31,wH,wb,wQ,wC],[hc]),([4,31,wH,wb,wA,wg],[]),([4,31,wH,wd,wA,wm],[hc]),([4,31,wH,wQ,wq,wm],[hc]),([4,31,32896,wb,wi,w1D],[]),([4,31,wc,wb,w1b,wg],[]),([4,31,wc,wb,w1b,wK],[]),([4,31,wc,wb,294024,wg],[])]
def t1 : BT := .nd (blockTree b2) [4,31,wa,wb,wQ,w1X] (blockTree b3)
def t2 : BT := .nd t0 [4,2,wa,wc,wZ,wK] t1
def b4 : List Row := [([4,31,wc,wb,wG,w1r],[]),([4,31,wc,wb,wG,wg],[]),([4,31,wc,wb,wG,wK],[]),([4,31,wc,wb,326784,wg],[]),([4,31,wc,wb,327048,wg],[]),([4,31,wc,wB,wG,wg],[]),([4,31,wc,wl,w1b,wg],[]),([4,31,wc,wl,w1k,w1n],[]),([4,31,wc,w1O,wG,we],[]),([4,31,wc,wd,w1b,wm],[]),([4,31,wc,wd,wG,wm],[]),([4,31,wc,wd,wG,w1T],[]),([4,31,wc,wd,w1k,363490],[hd]),([4,31,wc,wQ,wG,wm],[]),([4,31,wc,wJ,wG,wm],[]),([4,31,wc,w2q,wi,wm],[]),([4,31,wc,w1b,329922,wg],[]),([4,31,wc,w1b,wm,wg],[]),([4,31,wc,wG,wm,wg],[]),([4,31,wc,wG,wm,wK],[]),([4,31,33920,wb,wi,wg],[]),([4,31,wz,wb,wy,wg],[]),([4,31,wz,wb,wi,wg],[]),([4,31,wz,wb,wi,wK],[]),([4,31,wz,wb,wG,wg],[]),([4,31,wz,wB,wi,wg],[]),([4,31,wz,wd,wy,wm],[]),([4,31,wz,wd,wi,wm],[]),([4,31,wz,wd,wi,w1T],[]),([4,31,wz,wd,wG,wm],[]),([4,31,wz,wJ,wi,wm],[]),([4,31,wz,wi,wm,wg],[]),([4,31,wz,wi,wm,wK],[]),([4,31,34017,wb,wi,wg],[]),([4,31,34529,wb,wi,wg],[]),([4,31,wk,wb,wy,wg],[]),([4,31,wk,wb,293896,wg],[]),([4,31,wk,wb,w1b,wg],[]),([4,31,wk,wb,wi,w2g],[])]
def b5 : List Row := [([4,31,wk,wb,w1k,wg],[]),([4,31,wk,wb,326784,wg],[]),([4,31,wk,wl,wy,wg],[]),([4,31,wk,w1E,wi,wg],[]),([4,31,wk,wd,w1k,362562],[]),([4,31,wk,wd,w1k,wm],[]),([4,31,wk,wy,w1q,wg],[]),([4,31,wk,wy,wm,wg],[]),([4,31,w1p,wb,wi,w1r],[]),([4,31,w1p,wb,wi,wg],[]),([4,31,w1p,wb,wG,we],[]),([4,31,w1p,w1O,wi,we],[]),([4,31,w1p,wd,wi,wm],[]),([4,31,w1a,wb,wj,w2g],[]),([4,31,w1a,w1E,wj,wg],[]),([4,31,64640,wb,wf,w1D],[]),([4,31,wb,wd,wN,w1k],[]),([4,31,wb,wy,wN,wg],[]),([4,31,wb,w1b,w1i,wg],[]),([4,31,wb,wi,w1i,wg],[]),([4,31,wb,wi,300193,wg],[]),([4,31,wl,wd,wA,w1k],[]),([4,31,wl,wd,w1k,wO],[]),([4,130,wa,wc,wf,wK],[]),([4,130,wc,wb,wi,wg],[]),([4,130,wc,wJ,wi,we],[]),([4,159,wc,wb,wG,wg],[]),([4,159,wc,wB,wi,wg],[]),([4,159,wc,wd,wi,w1T],[]),([4,159,wc,wd,wG,wm],[]),([4,159,wz,wb,wi,wg],[]),([4,159,wz,wd,wi,wm],[]),([4,w1j,wa,wl,wo,wC],[hd]),([4,1055,wa,wb,wv,wg],[]),([4,1055,wa,wl,wd,wC],[]),([4,1055,wk,wb,wi,wg],[]),([4,wx,3042,wc,wi,wg],[]),([4,wx,wI,wc,wi,we],[])]
def t3 : BT := .nd (blockTree b4) [4,31,wk,wb,w1k,w1n] (blockTree b5)
def b6 : List Row := [([4,wx,wa,wc,wF,wg],[]),([4,wx,wa,wc,wD,wg],[]),([4,wx,wa,wc,wj,wg],[]),([4,wx,wa,wc,wj,w2k],[]),([4,wx,wa,wc,273386,wg],[]),([4,wx,wa,wc,wr,wg],[]),([4,wx,wa,wc,wv,wg],[]),([4,wx,wa,wz,wf,wg],[]),([4,wx,wa,wk,wd,wC],[hb]),([4,wx,wa,wk,wu,wg],[hc]),([4,wx,wa,wk,wf,wg],[]),([4,wx,wa,wk,wf,w2k],[hc]),([4,wx,wa,wk,wj,wg],[]),([4,wx,wa,wk,272650,wg],[hb]),([4,wx,wa,wk,wi,wg],[]),([4,wx,wa,wk,wq,wg],[]),([4,wx,wa,wk,wv,wg],[]),([4,wx,wa,35875,wj,wg],[]),([4,wx,wa,36835,wf,wg],[]),([4,wx,wa,wd,wN,we],[]),([4,wx,wt,wc,wj,wg],[]),([4,wx,wt,wk,wf,wg],[]),([4,wx,wp,wc,wr,wg],[]),([4,wx,wp,wk,wi,wg],[]),([4,wx,wH,wc,wf,wg],[]),([4,wx,ww,wc,wi,wg],[]),([4,wx,wc,wk,wi,wg],[]),([4,wx,wc,wd,wG,we],[]),([4,wx,wc,wj,wi,wg],[]),([4,wx,wc,wi,wr,wg],[]),([4,wx,wc,wP,wr,wg],[]),([4,wx,wz,wd,wi,we],[]),([4,wx,wk,wd,wy,we],[]),([4,2178,wa,wc,wf,wg],[]),([4,2178,wc,wd,wi,we],[]),([4,3042,wa,wc,wf,w2k],[]),([4,3042,wt,wc,wf,wg],[]),([4,3042,wp,wc,wi,wg],[])]
def b7 : List Row := [([4,3042,wc,w2c,wi,we],[]),([4,6274,wa,wc,wf,we],[]),([4,19475,wa,wb,wv,wg],[]),([4,19475,wc,wb,wr,wg],[]),([4,w1I,wl,wo,wq,we],[]),([4,23575,wa,wb,wv,wg],[]),([4,23575,wc,wb,wr,wg],[]),([4,27675,wc,wb,wr,wg],[]),([4,27675,wk,wb,wi,wg],[]),([4,wa,wp,wb,w1i,wg],[]),([4,wa,wp,wb,wN,wg],[]),([4,wa,33792,wl,wo,wu],[]),([4,wa,wc,wb,wo,w1X],[]),([4,wa,wc,wb,262274,wg],[]),([4,wa,wc,wb,270730,wg],[]),([4,wa,wc,wb,w1P,w1U],[]),([4,wa,wc,wb,274847,w1r],[h1a]),([4,wa,wc,wb,w1L,430239],[]),([4,wa,wc,wB,wo,wC],[]),([4,wa,wc,wl,wo,wC],[]),([4,wa,wc,wl,wC,430239],[]),([4,wa,wc,w1O,274847,we],[h1a]),([4,wa,wc,wJ,270730,we],[]),([4,wa,wc,262303,329922,wg],[]),([4,wa,wc,w2h,w2s,we],[]),([4,wa,wE,wb,wZ,wg],[]),([4,wa,wE,wb,wF,wg],[]),([4,wa,wE,wb,wD,wg],[]),([4,wa,wE,wb,wj,wg],[]),([4,wa,wE,wb,wj,w1U],[]),([4,wa,wE,wb,w1P,wg],[]),([4,wa,wE,wb,wr,wg],[]),([4,wa,wE,wb,wv,wg],[]),([4,wa,wE,wb,305131,wg],[]),([4,wa,wE,wd,wD,wm],[]),([4,wa,wE,wJ,wD,we],[]),([4,wa,wE,wJ,wj,wg],[]),([4,wa,wE,wj,wm,wg],[])]
def t4 : BT := .nd (blockTree b6) [4,3042,wc,wd,wi,w1K] (blockTree b7)
def t5 : BT := .nd t3 [4,wx,wa,wc,wZ,wg] t4
def t6 : BT := .nd t2 [4,31,wc,wb,wi,299136] t5
def b8 : List Row := [([4,wa,33835,wb,wj,wg],[]),([4,wa,33851,wb,wj,wg],[]),([4,wa,wn,wb,wd,w1X],[]),([4,wa,wn,wb,w2q,we],[]),([4,wa,wn,wb,wj,w1r],[]),([4,wa,wn,wb,w1H,w1r],[]),([4,wa,wn,wb,wr,w1r],[]),([4,wa,wn,wb,w1X,wg],[]),([4,wa,wn,wb,w1L,w1n],[]),([4,wa,wn,wb,w1L,wg],[]),([4,wa,wn,wb,w1i,wg],[]),([4,wa,wn,wb,wN,wg],[]),([4,wa,wn,wb,303496,wg],[]),([4,wa,wn,wb,304104,wg],[]),([4,wa,wn,wb,w1Y,wg],[]),([4,wa,wn,wb,wv,w1n],[]),([4,wa,wn,wb,wv,wg],[]),([4,wa,wn,wb,w2m,wg],[]),([4,wa,wn,wB,wd,wC],[]),([4,wa,wn,wl,wd,294914],[]),([4,wa,wn,wl,wo,wC],[]),([4,wa,wn,w1O,w1H,we],[]),([4,wa,wn,w2t,wj,wg],[]),([4,wa,wn,wd,wZ,wm],[]),([4,wa,wn,wd,wD,wm],[]),([4,wa,wn,wd,wD,w1T],[]),([4,wa,wn,wd,270760,wm],[]),([4,wa,wn,wd,271272,wm],[]),([4,wa,wn,wd,wj,w1K],[]),([4,wa,wn,wd,w1H,wm],[]),([4,wa,wn,wd,291720,wm],[]),([4,wa,wn,wd,292776,wm],[]),([4,wa,wn,wd,wG,wm],[]),([4,wa,wn,wd,w1Y,wm],[]),([4,wa,wn,wQ,wD,wm],[]),([4,wa,wn,wJ,wD,wm],[]),([4,wa,wn,wZ,wm,wg],[]),([4,wa,wn,wF,w1e,wm],[]),([4,wa,wn,wF,wm,wg],[])]
def b9 : List Row := [([4,wa,wn,wD,wm,wK],[]),([4,wa,wn,wj,w1e,wm],[]),([4,wa,wn,wj,wm,wg],[]),([4,wa,wn,wr,wm,wg],[]),([4,wa,wn,wv,wm,wg],[]),([4,wa,33955,wb,wf,wg],[]),([4,wa,33955,wJ,wf,we],[]),([4,wa,33983,wb,w1Y,wg],[]),([4,wa,33983,wd,wf,w1T],[]),([4,wa,33983,wd,wD,wm],[]),([4,wa,33983,wd,w1Y,wm],[]),([4,wa,35875,wb,wj,wg],[]),([4,wa,35875,wd,wj,w1K],[]),([4,wa,35875,w2c,wj,we],[]),([4,wa,36835,wd,wf,w1K],[]),([4,wa,36835,w2c,wf,we],[]),([4,wa,wb,wT,wN,we],[]),([4,wa,wb,wo,w1i,wg],[]),([4,wa,wb,wo,wN,wg],[]),([4,wa,wb,w2l,wv,wg],[]),([4,wa,wb,w1B,wN,wg],[]),([4,wa,wb,262303,w1i,wg],[]),([4,wa,wb,ws,w1i,wg],[]),([4,wa,wb,ws,wN,wg],[]),([4,wa,wb,w2n,wN,wg],[]),([4,wa,wb,w1i,296127,wg],[]),([4,wa,wB,wo,wA,we],[]),([4,wa,wB,wQ,w1d,we],[]),([4,wa,wB,w2l,wq,we],[]),([4,wa,wB,w2l,w1d,we],[]),([4,wa,wl,wM,wo,wC],[]),([4,wa,wl,wU,wo,wC],[]),([4,wa,wl,wo,wC,wA],[]),([4,wa,wl,wo,wC,wO],[]),([4,wa,wl,wo,wA,we],[]),([4,wa,wl,wo,wA,wm],[]),([4,wa,wl,wo,wA,w1g],[]),([4,wa,wl,wo,wA,wL],[])]
def t7 : BT := .nd (blockTree b8) [4,wa,wn,wD,wm,wg] (blockTree b9)
def b10 : List Row := [([4,wa,wl,wo,w2n,we],[]),([4,wa,wl,wo,296233,we],[]),([4,wa,wl,wo,w2i,wO],[]),([4,wa,wl,wo,wq,w1M],[]),([4,wa,wl,136351,wq,we],[]),([4,wa,wl,wA,w2s,we],[]),([4,wa,wl,w2n,w2s,we],[]),([4,wt,wc,wb,wZ,wg],[]),([4,wt,wc,wb,wF,wg],[]),([4,wt,wc,wb,wD,wg],[]),([4,wt,wc,wb,wj,wg],[]),([4,wt,wc,wb,wj,w1U],[]),([4,wt,wc,wb,w1P,wg],[]),([4,wt,wc,wb,wr,wg],[]),([4,wt,wc,wb,294890,wg],[]),([4,wt,wc,wb,wv,wg],[]),([4,wt,wc,w1o,wj,wg],[]),([4,wt,wc,wl,wd,wC],[]),([4,wt,wc,wl,wj,wg],[]),([4,wt,wc,wM,wj,wg],[]),([4,wt,wc,wd,wD,wm],[hc]),([4,wt,wc,wd,wj,w1K],[]),([4,wt,wc,w2c,wj,we],[]),([4,wt,wc,wJ,wD,we],[]),([4,wt,wc,wJ,wj,wg],[]),([4,wt,wc,wj,wm,wg],[]),([4,wt,wc,wj,wg,wK],[]),([4,wt,wE,wb,wj,wg],[]),([4,wt,wz,wb,wf,wg],[hc]),([4,wt,wz,wd,wf,wm],[hc]),([4,wt,wz,wJ,wf,we],[hc]),([4,wt,wk,wb,wd,wC],[]),([4,wt,wk,wb,wu,wg],[hc]),([4,wt,wk,wb,wf,wg],[]),([4,wt,wk,wb,wf,w1U],[]),([4,wt,wk,wb,w1s,wg],[]),([4,wt,wk,wb,wj,wg],[]),([4,wt,wk,wb,wi,wg],[])]
def b11 : List Row := [([4,wt,wk,wb,wq,wg],[]),([4,wt,wk,wb,wv,wg],[]),([4,wt,wk,w1o,wf,wg],[]),([4,wt,wk,wl,wf,wg],[]),([4,wt,wk,wM,wf,wg],[hc]),([4,wt,wk,wU,wf,wg],[]),([4,wt,wk,wd,wf,w1K],[]),([4,wt,wk,wd,wq,wm],[]),([4,wt,wk,w2c,wf,we],[]),([4,wt,wk,wJ,wf,wg],[]),([4,wt,wk,wf,wm,wg],[]),([4,wt,wk,wf,wg,wK],[]),([4,wt,w1Z,wb,wf,wg],[]),([4,wt,35875,wd,wj,we],[]),([4,wt,36835,wd,wf,we],[]),([4,wt,wb,wd,wN,we],[]),([4,wt,wl,wd,wA,we],[]),([4,wt,wM,wd,wv,we],[]),([4,wt,wU,wd,wq,we],[]),([4,wt,wU,wd,wv,we],[]),([4,31754,wc,wb,wj,wg],[]),([4,31754,wk,wb,wf,wg],[]),([4,31770,wk,wb,wf,wg],[]),([4,wp,ww,wb,wA,wg],[]),([4,wp,wc,wb,w1b,wg],[]),([4,wp,wc,wb,wG,wg],[]),([4,wp,wc,wb,w1Q,wg],[]),([4,wp,wc,wb,wr,w1r],[]),([4,wp,wc,wb,wr,wg],[]),([4,wp,wc,wl,wr,wg],[]),([4,wp,wc,wd,292776,wm],[]),([4,wp,wc,wd,wG,wm],[]),([4,wp,wc,wd,wr,w1K],[]),([4,wp,wc,wr,wm,wg],[]),([4,wp,wz,wb,wi,wg],[]),([4,wp,wz,wd,wi,wm],[]),([4,wp,wk,wb,wy,wg],[]),([4,wp,wk,wb,wi,wg],[])]
def t8 : BT := .nd (blockTree b10) [4,wt,wk,wb,w1N,wg] (blockTree b11)
def t9 : BT := .nd t7 [4,wa,wl,wo,295977,we] t8
def b12 : List Row := [([4,wp,wk,wl,wi,wg],[]),([4,wp,wk,wd,wi,w1K],[]),([4,wp,wk,wi,wm,wg],[]),([4,wp,wb,wd,wN,wL],[]),([4,wp,wl,wd,wA,wL],[]),([4,31874,wc,wb,wf,wg],[]),([4,31874,wc,wl,wf,wg],[]),([4,31874,wc,wJ,wf,we],[]),([4,31874,wc,202975,wf,we],[]),([4,31874,wc,203775,wf,we],[]),([4,31903,wc,wb,wG,wg],[]),([4,31903,wc,wd,wG,wm],[]),([4,wc,wn,wb,w1b,wg],[]),([4,wc,wn,wb,wG,wg],[]),([4,wc,wn,wd,wG,wm],[]),([4,wc,w1z,wl,wo,wu],[]),([4,wc,wb,wd,294282,we],[hv]),([4,wc,wb,wT,wG,we],[]),([4,wc,wb,wo,w1b,we],[]),([4,wc,wb,wo,w1b,wg],[]),([4,wc,wb,wo,wG,wg],[]),([4,wc,wb,wo,w1L,w1k],[h1b]),([4,wc,wb,162975,wr,wg],[]),([4,wc,wb,262303,w1b,wg],[]),([4,wc,wb,ws,w1b,wg],[]),([4,wc,wb,ws,wG,wg],[]),([4,wc,wb,270751,wG,wg],[]),([4,wc,wb,wj,w1N,wg],[]),([4,wc,wb,w1P,w1N,wg],[]),([4,wc,wb,293919,w1Q,wg],[]),([4,wc,wb,w1b,294047,wg],[]),([4,wc,wb,w1N,wr,wg],[]),([4,wc,wb,w1N,294890,wg],[]),([4,wc,wb,wP,wG,wg],[]),([4,wc,wb,wP,wr,w1r],[]),([4,wc,wb,wP,wr,wg],[]),([4,wc,wb,wG,294303,wg],[]),([4,wc,wb,wr,425375,wg],[])]
def b13 : List Row := [([4,wc,wB,wo,wy,we],[]),([4,wc,wB,wo,wi,wg],[]),([4,wc,wl,wo,wy,we],[]),([4,wc,wl,wo,wy,wm],[]),([4,wc,wl,wo,wi,wK],[]),([4,wc,wl,wo,wC,w1k],[h1b]),([4,wc,wl,wo,w1k,we],[]),([4,wc,wl,w2c,wi,we],[]),([4,wc,wl,162975,wi,wg],[]),([4,wc,wl,wy,w2s,we],[]),([4,wc,w1O,wX,ws,we],[]),([4,wc,wP,wr,wm,wg],[]),([4,wE,wk,wb,wi,wg],[]),([4,wE,wk,wd,wi,wm],[]),([4,wE,w1Z,wb,wi,wg],[]),([4,wE,w1Z,wd,wi,wm],[]),([4,wE,wb,wd,wG,we],[]),([4,wE,wb,wj,wi,wg],[]),([4,wE,wb,wi,wr,wg],[]),([4,wE,wB,wd,wi,we],[]),([4,wE,wl,wd,wi,wm],[]),([4,wE,wd,wj,wi,wm],[]),([4,wE,wd,wi,wr,wm],[(108,0)]),([4,wn,wk,wb,wy,wg],[]),([4,wn,wk,wb,wi,wg],[]),([4,wn,wk,wi,wm,wg],[]),([4,wn,w1z,wb,wj,wg],[]),([4,wn,64640,wb,wf,wg],[]),([4,wn,w1R,wb,wi,wg],[]),([4,wn,w1R,wd,wi,wm],[]),([4,wn,wb,wd,w1b,we],[]),([4,wn,wb,wd,w1L,w1k],[]),([4,wn,wb,wQ,wG,we],[]),([4,wn,wb,w1b,we,wg],[]),([4,wn,wb,wr,wg,wL],[]),([4,wn,wB,wd,wy,we],[]),([4,wn,wB,wQ,wi,we],[]),([4,wn,wl,wd,wy,wm],[])]
def t10 : BT := .nd (blockTree b12) [4,wc,wB,wT,wi,we] (blockTree b13)
def b14 : List Row := [([4,wn,wY,w1V,wj,we],[]),([4,wn,w1C,wd,wi,wm],[]),([4,wn,wU,wd,wi,wm],[]),([4,wn,wd,wF,wy,wm],[]),([4,wn,wd,wj,wy,wm],[]),([4,wn,wd,wy,w1Q,wm],[(108,0)]),([4,wn,wd,wr,wm,wL],[]),([4,33955,wb,wd,wi,we],[hv]),([4,35875,wY,wd,wj,we],[]),([4,35903,wY,wd,wj,we],[]),([4,w1z,wl,wo,wf,wO],[]),([4,wl,wo,wy,wA,we],[]),([5,2,128,wa,wc,wf,wK],[hd,hc,hb]),([5,2,128,wc,wb,wi,wg],[hd,hb]),([5,2,128,wc,wJ,wi,we],[hd,hb]),([5,2,wh,w1l,wc,wi,wg],[hd]),([5,2,wh,wa,wc,wf,w2r],[]),([5,2,wh,wa,w1x,wf,wg],[]),([5,2,wh,wa,wb,wA,wg],[hd,hb]),([5,2,wh,wa,wM,wd,wC],[hd,hb,ha]),([5,2,wh,wa,wM,wq,wg],[hd]),([5,2,wh,wa,wd,wA,wm],[hd,hb]),([5,2,wh,wc,wb,wy,wg],[hd,hb]),([5,2,wh,wc,wb,wi,wg],[hd,hb]),([5,2,wh,wc,wb,wi,w1U],[hg,hd,hb]),([5,2,wh,wc,wb,w1N,wg],[hg,hd,hc,hb,ha]),([5,2,wh,wc,wM,wi,wg],[hb]),([5,2,wh,wc,wd,wy,wm],[hd,hb]),([5,2,wh,wc,wd,wi,w2a],[]),([5,2,wh,wc,wd,wi,wm],[hd,hb]),([5,2,wh,wc,wd,wi,wK],[hd,hb]),([5,2,wh,wc,wd,w1N,wm],[hg,hd,hc,hb,ha]),([5,2,wh,wc,wT,wi,wm],[hg,hd,hb]),([5,2,wh,wc,w1V,wi,we],[]),([5,2,wh,wc,wJ,wi,wg],[hd,hb]),([5,2,wh,wc,wi,wm,wg],[hd,hc]),([5,2,wh,wc,wi,wg,wK],[hd,hc]),([5,2,wh,wE,wb,wi,wg],[hg,hd,hc,hb,ha])]
def b15 : List Row := [([5,2,wh,w1x,wd,wi,we],[]),([5,2,994,wc,wb,wi,wg],[hd,hb,ha]),([5,2,994,wc,wd,wi,wm],[hd,hc,hb]),([5,2,w1l,wa,wc,wj,wg],[]),([5,2,w1l,wa,wk,wf,wg],[]),([5,2,3040,wa,wc,wf,wg],[]),([5,2,wI,wa,wc,wf,wm],[hg,hd,hc,hb]),([5,2,wI,wc,wb,wi,we],[hg,hd,hb]),([5,2,wa,wc,wb,wZ,wg],[]),([5,2,wa,wc,wb,wF,wg],[]),([5,2,wa,wc,wb,wD,wg],[]),([5,2,wa,wc,wb,wj,wg],[]),([5,2,wa,wc,wb,wj,w1U],[]),([5,2,wa,wc,wb,w1P,wg],[]),([5,2,wa,wc,wb,wr,wg],[]),([5,2,wa,wc,wb,wv,wg],[]),([5,2,wa,wc,w1o,wj,wg],[]),([5,2,wa,wc,wl,wd,wC],[hb,ha]),([5,2,wa,wc,wl,wj,wg],[]),([5,2,wa,wc,wM,wj,wg],[]),([5,2,wa,wc,wd,wD,wm],[hb]),([5,2,wa,wc,wd,wj,w2a],[]),([5,2,wa,wc,w1V,wj,we],[]),([5,2,wa,wc,wJ,wD,we],[]),([5,2,wa,wc,wJ,wj,wg],[]),([5,2,wa,wc,wj,wm,wg],[]),([5,2,wa,wc,wj,wg,wK],[]),([5,2,wa,wE,wb,wj,wg],[]),([5,2,wa,wz,wb,wf,wg],[hb]),([5,2,wa,wz,wd,wf,wm],[hd,hb]),([5,2,wa,wz,wJ,wf,we],[hb]),([5,2,wa,wk,wb,wd,wC],[hb,ha]),([5,2,wa,wk,wb,wu,wg],[hb]),([5,2,wa,wk,wb,wf,wg],[hb]),([5,2,wa,wk,wb,wf,w1U],[hd,hb]),([5,2,wa,wk,wb,w1s,wg],[hd,hc,hb,ha]),([5,2,wa,wk,wb,wj,wg],[]),([5,2,wa,wk,wb,wi,wg],[hb])]
def t11 : BT := .nd (blockTree b14) [5,2,wh,wE,wd,wi,wm] (blockTree b15)
def t12 : BT := .nd t10 [4,wn,wl,wo,wy,we] t11
def t13 : BT := .nd t9 [4,wp,wk,wb,wr,wg] t12
def t14 : BT := .nd t6 [4,wa,wE,wj,wg,wK] t13
def b16 : List Row := [([5,2,wa,wk,wb,wv,wg],[]),([5,2,wa,wk,w1o,wf,wg],[]),([5,2,wa,wk,wl,wf,wg],[]),([5,2,wa,wk,wM,wf,wg],[hb]),([5,2,wa,wk,wU,wf,wg],[]),([5,2,wa,wk,wd,wf,w2a],[]),([5,2,wa,wk,wd,wq,wm],[hb]),([5,2,wa,wk,w1V,wf,we],[]),([5,2,wa,wk,wJ,wf,wg],[hb]),([5,2,wa,wk,wf,wm,wg],[hc]),([5,2,wa,wk,wf,wg,wK],[hc]),([5,2,wa,w1Z,wb,wf,wg],[hb,ha]),([5,2,wa,w1x,wd,wj,we],[]),([5,2,wa,36833,wd,wf,we],[]),([5,2,wa,wb,wd,wN,we],[]),([5,2,wa,wl,wd,wA,we],[hc]),([5,2,wa,wM,wd,wv,we],[hc]),([5,2,wa,wU,wd,wq,we],[hc]),([5,2,wa,wU,wd,wv,we],[hc]),([5,2,wt,wc,wb,wj,wg],[]),([5,2,wt,wk,wb,wf,wg],[]),([5,2,wH,wc,wb,wf,wg],[hd,hb]),([5,2,wH,wc,wd,wf,wm],[hg,hd,hb]),([5,2,wH,wc,wJ,wf,we],[hd,hb]),([5,2,ww,wc,wb,wi,wg],[hd,hb]),([5,2,ww,wc,wd,wi,wm],[hd,hb]),([5,2,wc,wk,wb,wi,wg],[hb]),([5,2,wc,wk,wd,wi,wm],[hb]),([5,2,wc,wb,wd,wG,we],[]),([5,2,wc,wb,wj,wi,wg],[]),([5,2,wc,wb,wi,wr,wg],[]),([5,2,wc,wB,wd,wi,we],[hb]),([5,2,wc,wl,wd,wy,we],[hc,hb]),([5,2,wc,wl,wd,wi,wm],[hc,hb]),([5,2,wc,wd,wj,wi,wm],[hb]),([5,2,wc,wd,wi,wr,wm],[hc]),([5,2,wz,wb,wd,wi,we],[hc,hb]),([5,2,wk,wb,wd,wy,we],[hc,hb]),([5,2,wk,wM,wd,wi,we],[hc,hb])]
def b17 : List Row := [([5,3,wh,wc,wd,wi,wm],[hd]),([5,3,wa,wc,wb,wj,wg],[]),([5,3,wa,wk,wb,wf,wg],[hb]),([5,6,wh,wc,wb,wi,wg],[]),([5,6,wh,wc,wd,wi,wm],[hd]),([5,6,wa,wc,wb,wj,wg],[]),([5,6,wa,wk,wb,wf,wg],[]),([5,10,wh,wc,wb,wi,wg],[hb]),([5,10,wh,wc,wd,wi,wm],[hb]),([5,10,wa,wc,wb,wj,wg],[]),([5,10,wa,wk,wb,wf,wg],[hb]),([5,23,wh,wc,wb,wi,wg],[]),([5,23,wh,wc,wd,wi,wm],[hd]),([5,23,wa,wc,wb,wj,wg],[]),([5,23,wa,wk,wb,wf,wg],[]),([5,27,wh,wc,wb,wi,wg],[]),([5,27,wh,wc,wd,wi,wm],[]),([5,27,wa,wc,wb,wj,wg],[]),([5,27,wa,wk,wb,wf,wg],[hb]),([5,30,wh,wc,wb,wi,wg],[]),([5,30,wh,wc,wd,wi,wm],[]),([5,30,wa,wc,wb,wj,wg],[]),([5,30,wa,wk,wb,wf,wg],[]),([5,31,wh,w1j,wb,w1A,wg],[]),([5,31,wh,wx,wc,wi,wg],[]),([5,31,wh,2114,wc,wi,wg],[]),([5,31,wh,w1I,wb,wq,wg],[]),([5,31,wh,wa,wc,362562,w1n],[hc,ha]),([5,31,wh,wa,wb,wd,295936],[hb]),([5,31,wh,wa,wb,w1J,wC],[hb]),([5,31,wh,wa,wb,wA,w1n],[]),([5,31,wh,wa,wb,wA,wg],[]),([5,31,wh,wa,wb,295977,wg],[]),([5,31,wh,wa,wb,w1i,wg],[]),([5,31,wh,wa,wb,296225,wg],[]),([5,31,wh,wa,wb,296233,wg],[]),([5,31,wh,wa,wb,wN,wg],[]),([5,31,wh,wa,wb,300065,wg],[])]
def t15 : BT := .nd (blockTree b16) [5,3,wh,wc,wb,wi,wg] (blockTree b17)
def b18 : List Row := [([5,31,wh,wa,wl,wA,wg],[]),([5,31,wh,wa,w1E,wq,wg],[]),([5,31,wh,wa,wA,w1q,wg],[]),([5,31,wh,wa,wA,wm,wg],[hc]),([5,31,wh,33792,wb,wi,wg],[]),([5,31,wh,33793,wb,wi,wg],[]),([5,31,wh,33793,wd,wi,wm],[]),([5,31,wh,wc,67586,wi,wg],[]),([5,31,wh,wc,wb,wy,wg],[]),([5,31,wh,wc,wb,293896,wg],[]),([5,31,wh,wc,wb,w1b,wg],[]),([5,31,wh,wc,wb,294144,wg],[]),([5,31,wh,wc,wb,wi,w1n],[]),([5,31,wh,wc,wb,wi,954500],[]),([5,31,wh,wc,wb,wi,w1r],[]),([5,31,wh,wc,wb,wi,wg],[]),([5,31,wh,wc,wb,wi,w1U],[]),([5,31,wh,wc,wb,wi,w2g],[]),([5,31,wh,wc,wb,wi,w2r],[]),([5,31,wh,wc,wb,w1N,wg],[]),([5,31,wh,wc,wb,wG,wg],[]),([5,31,wh,wc,wb,w1k,w1n],[hd,ha]),([5,31,wh,wc,wb,w1k,wg],[hd]),([5,31,wh,wc,wb,326920,wg],[]),([5,31,wh,wc,67682,wi,wg],[]),([5,31,wh,wc,wB,wi,wg],[]),([5,31,wh,wc,wl,wy,wg],[]),([5,31,wh,wc,w1E,wi,wg],[]),([5,31,wh,wc,71746,wi,wg],[]),([5,31,wh,wc,w2t,wi,wg],[]),([5,31,wh,wc,198722,wi,wg],[]),([5,31,wh,wc,wy,w1q,wg],[]),([5,31,wh,wc,wy,wm,wg],[hd]),([5,31,wh,wc,wi,w1q,wg],[]),([5,31,wh,wc,wi,333890,wg],[]),([5,31,wh,wc,wi,wm,wg],[]),([5,31,wh,wE,wb,wi,wg],[]),([5,31,wh,wE,wd,wi,wm],[])]
def b19 : List Row := [([5,31,wh,wn,wd,wy,wm],[hd,hc]),([5,31,wh,w1x,wb,wi,wg],[]),([5,31,wh,w1x,wd,wi,wm],[]),([5,31,wh,w1a,wb,wf,w2g],[]),([5,31,wh,w1a,w1E,wf,wg],[]),([5,31,wh,wb,wd,wA,w1k],[hc,hb]),([5,31,wh,wb,wd,w1k,wO],[hc]),([5,31,wh,wb,wd,326920,wO],[]),([5,31,wh,wb,wd,w1A,w1M],[hw]),([5,31,wh,wb,w1J,w1A,we],[hw]),([5,31,wh,wb,wy,wA,wg],[]),([5,31,wh,wb,wi,wA,wg],[]),([5,31,wh,wb,wi,300065,wg],[]),([5,31,993,wc,wb,wi,wg],[]),([5,31,993,wc,wd,wi,wm],[]),([5,31,994,wc,wb,wi,wg],[]),([5,31,994,wc,wd,wi,wm],[]),([5,31,1000,wc,wb,wi,wg],[]),([5,31,1000,wc,wd,wi,wm],[]),([5,31,w1j,wa,wb,wv,wg],[]),([5,31,w1j,wa,wl,wd,wC],[]),([5,31,w1j,wk,wb,wi,wg],[]),([5,31,w1j,w1a,wb,wj,wg],[]),([5,31,2016,wa,wb,wd,wC],[hb]),([5,31,2016,wa,wb,wq,wg],[]),([5,31,2016,wa,wd,wq,wm],[hb]),([5,31,2016,wc,wb,wi,wg],[]),([5,31,2016,wc,wd,wi,wm],[hd]),([5,31,wx,wa,wc,wj,wg],[]),([5,31,wx,wa,wk,wf,wg],[]),([5,31,2114,wa,wc,wj,wg],[]),([5,31,2114,wa,wk,wf,wg],[]),([5,31,3040,wc,wb,wi,wg],[]),([5,31,3040,wc,wd,wi,wm],[]),([5,31,3042,wa,wc,wf,wg],[]),([5,31,wI,wa,wc,wb,wC],[hc]),([5,31,wI,wa,wc,wu,wm],[hc,hb]),([5,31,wI,wa,wc,wf,wm],[hc,hb])]
def t16 : BT := .nd (blockTree b18) [5,31,wh,33829,wd,wi,wm] (blockTree b19)
def t17 : BT := .nd t15 [5,31,wh,wa,wb,wq,w2g] t16
def b20 : List Row := [([5,31,wI,wa,wc,ws,wm],[hc,hb]),([5,31,wI,wa,wc,w1H,wm],[hc,hb]),([5,31,wI,wa,wc,wi,wm],[hd,hc,hb]),([5,31,wI,wa,wc,wq,wm],[hc,hb]),([5,31,wI,wa,wn,wf,wm],[hc,hb]),([5,31,wI,wa,w1p,wf,wm],[hc,hb]),([5,31,wI,wa,wb,wA,we],[hb]),([5,31,wI,wH,wc,wf,wm],[hg,hc,hb]),([5,31,wI,ww,wc,wi,wm],[hg,hc,hb]),([5,31,wI,wc,wb,wy,we],[hd]),([5,31,wI,wc,wb,wi,we],[]),([5,31,wI,wc,wb,wi,wm],[]),([5,31,wI,wc,wb,wi,w1r],[hg]),([5,31,wI,wc,wb,wi,wg],[]),([5,31,wI,wc,wb,wG,we],[]),([5,31,wI,wc,w1O,wi,we],[hg]),([5,31,wI,wc,wd,wi,wm],[]),([5,31,wI,wc,wf,wi,wm],[hc]),([5,31,wI,wc,wi,wr,wm],[hc]),([5,31,wI,wc,wi,we,wm],[]),([5,31,wI,wc,wi,wm],[hT,hp,hq]),([5,31,wI,w1p,wb,wi,we],[]),([5,31,5088,wc,wb,wi,wg],[]),([5,31,5088,wc,wd,wi,wm],[]),([5,31,9184,wc,wb,wi,wg],[]),([5,31,9184,wc,wd,wi,wm],[]),([5,31,w1I,wc,wb,wj,wg],[]),([5,31,w1I,wk,wb,wf,wg],[]),([5,31,w1I,wb,wd,wv,we],[]),([5,31,w1I,wl,wd,wq,we],[]),([5,31,28667,wc,wb,wi,wg],[]),([5,31,30624,wc,wd,wi,wm],[hd,hb]),([5,31,wa,ww,wb,wA,wg],[]),([5,31,wa,ww,wd,wA,wm],[hg,hb]),([5,31,wa,32896,wb,wf,w1D],[]),([5,31,wa,33792,wb,wj,wg],[]),([5,31,wa,33792,wl,wd,wu],[]),([5,31,wa,33793,wb,wj,wg],[])]
def b21 : List Row := [([5,31,wa,wc,67586,wj,wg],[]),([5,31,wa,wc,wb,wd,w1X],[]),([5,31,wa,wc,wb,wZ,wg],[]),([5,31,wa,wc,wb,wZ,wK],[]),([5,31,wa,wc,wb,262280,wg],[]),([5,31,wa,wc,wb,262304,wg],[]),([5,31,wa,wc,wb,262336,wg],[]),([5,31,wa,wc,wb,wF,wg],[]),([5,31,wa,wc,wb,263144,wg],[]),([5,31,wa,wc,wb,w2q,we],[]),([5,31,wa,wc,wb,w2q,wg],[]),([5,31,wa,wc,wb,267232,wg],[]),([5,31,wa,wc,wb,270464,wg],[]),([5,31,wa,wc,wb,wD,wg],[]),([5,31,wa,wc,wb,wD,wK],[]),([5,31,wa,wc,wb,270760,wg],[]),([5,31,wa,wc,wb,270792,wg],[]),([5,31,wa,wc,wb,271272,wg],[]),([5,31,wa,wc,wb,271304,wg],[]),([5,31,wa,wc,wb,271328,wg],[]),([5,31,wa,wc,wb,wj,w1n],[]),([5,31,wa,wc,wb,wj,954500],[]),([5,31,wa,wc,wb,wj,w1r],[]),([5,31,wa,wc,wb,wj,wg],[]),([5,31,wa,wc,wb,wj,w1U],[]),([5,31,wa,wc,wb,wj,w2g],[]),([5,31,wa,wc,wb,wj,w2r],[]),([5,31,wa,wc,wb,271337,wg],[]),([5,31,wa,wc,wb,w1P,wg],[]),([5,31,wa,wc,wb,272360,wg],[]),([5,31,wa,wc,wb,273384,wg],[]),([5,31,wa,wc,wb,w1H,w1r],[]),([5,31,wa,wc,wb,w1H,wg],[]),([5,31,wa,wc,wb,275432,wg],[]),([5,31,wa,wc,wb,290811,wg],[]),([5,31,wa,wc,wb,w1b,wg],[]),([5,31,wa,wc,wb,wG,wg],[]),([5,31,wa,wc,wb,w1Q,wg],[])]
def t18 : BT := .nd (blockTree b20) [5,31,wa,33824,wb,wj,wg] (blockTree b21)
def b22 : List Row := [([5,31,wa,wc,wb,wr,wg],[]),([5,31,wa,wc,wb,w1X,wg],[]),([5,31,wa,wc,wb,w1L,w1n],[]),([5,31,wa,wc,wb,w1L,wg],[]),([5,31,wa,wc,wb,w1i,wg],[]),([5,31,wa,wc,wb,wN,wg],[]),([5,31,wa,wc,wb,303496,wg],[]),([5,31,wa,wc,wb,304104,wg],[]),([5,31,wa,wc,wb,w1Y,wg],[]),([5,31,wa,wc,wb,wv,w1n],[]),([5,31,wa,wc,wb,wv,wg],[]),([5,31,wa,wc,wb,w2m,wg],[]),([5,31,wa,wc,67682,wj,wg],[]),([5,31,wa,wc,wB,wd,wC],[]),([5,31,wa,wc,wB,wD,wg],[]),([5,31,wa,wc,wB,wj,wg],[]),([5,31,wa,wc,67906,wj,wg],[]),([5,31,wa,wc,wl,wd,wC],[]),([5,31,wa,wc,wl,wo,wC],[]),([5,31,wa,wc,wl,w2j,wu],[]),([5,31,wa,wc,wl,wZ,wg],[]),([5,31,wa,wc,wl,wF,wg],[]),([5,31,wa,wc,wl,wf,w1n],[]),([5,31,wa,wc,wl,wf,954500],[]),([5,31,wa,wc,wl,wD,wg],[]),([5,31,wa,wc,wl,wj,wg],[]),([5,31,wa,wc,wl,wr,wg],[]),([5,31,wa,wc,wl,wC,w1n],[]),([5,31,wa,wc,wl,wq,w1n],[]),([5,31,wa,wc,wl,wv,wg],[]),([5,31,wa,wc,w1E,wj,wg],[]),([5,31,wa,wc,71746,wj,wg],[]),([5,31,wa,wc,w1O,w1H,we],[]),([5,31,wa,wc,w2t,wj,wg],[]),([5,31,wa,wc,wd,wZ,wm],[]),([5,31,wa,wc,wd,wD,wm],[]),([5,31,wa,wc,wd,wD,w1T],[hb]),([5,31,wa,wc,wd,270760,wm],[])]
def b23 : List Row := [([5,31,wa,wc,wd,wj,w1K],[]),([5,31,wa,wc,wd,w1H,wm],[]),([5,31,wa,wc,wd,292776,wm],[]),([5,31,wa,wc,wd,wG,wm],[]),([5,31,wa,wc,wd,wC,363490],[hc,hb]),([5,31,wa,wc,wd,w1Y,wm],[]),([5,31,wa,wc,wQ,wD,wm],[]),([5,31,wa,wc,198722,wj,wg],[]),([5,31,wa,wc,wJ,wD,wm],[]),([5,31,wa,wc,wZ,329922,wg],[]),([5,31,wa,wc,wZ,wm,wg],[]),([5,31,wa,wc,wF,w1q,wg],[]),([5,31,wa,wc,wF,w2h,wg],[]),([5,31,wa,wc,wF,w1e,wm],[]),([5,31,wa,wc,wF,wm,wg],[]),([5,31,wa,wc,wD,wm,wg],[]),([5,31,wa,wc,wD,wm,wK],[]),([5,31,wa,wc,wj,w1q,wg],[]),([5,31,wa,wc,wj,329922,wg],[]),([5,31,wa,wc,wj,w1e,wm],[]),([5,31,wa,wc,wj,wm,wg],[]),([5,31,wa,wc,wj,w2y,wg],[]),([5,31,wa,wc,wr,wm,wg],[]),([5,31,wa,wc,wv,wm,wg],[]),([5,31,wa,wc,w2h,w1e,we],[]),([5,31,wa,wE,wb,wj,wg],[]),([5,31,wa,33833,wb,wj,wg],[]),([5,31,wa,wn,wb,wv,wg],[]),([5,31,wa,wn,wl,wd,wC],[]),([5,31,wa,wn,wd,wD,wm],[]),([5,31,wa,wn,wj,wm,wg],[]),([5,31,wa,33889,wb,wj,wg],[]),([5,31,wa,33920,wb,wf,wg],[]),([5,31,wa,wz,wb,wd,wC],[]),([5,31,wa,wz,wb,wu,wg],[]),([5,31,wa,wz,wb,wf,wg],[]),([5,31,wa,wz,wb,wf,wK],[]),([5,31,wa,wz,wb,wD,wg],[])]
def t19 : BT := .nd (blockTree b22) [5,31,wa,wc,wd,271272,wm] (blockTree b23)
def t20 : BT := .nd t18 [5,31,wa,wc,wb,wr,w1r] t19
def t21 : BT := .nd t17 [5,31,wI,wa,wc,wf,w2p] t20
def b24 : List Row := [([5,31,wa,wz,wb,wi,wg],[]),([5,31,wa,wz,wb,wq,wg],[]),([5,31,wa,wz,wb,w1Y,wg],[]),([5,31,wa,wz,wB,wf,wg],[]),([5,31,wa,wz,wl,wf,wg],[]),([5,31,wa,wz,wd,wu,wm],[hb]),([5,31,wa,wz,wd,wf,wm],[hb]),([5,31,wa,wz,wd,wf,w1T],[hb]),([5,31,wa,wz,wd,ws,wm],[hb]),([5,31,wa,wz,wd,wD,wm],[hb]),([5,31,wa,wz,wd,wi,wm],[hb]),([5,31,wa,wz,wd,wq,wm],[hb]),([5,31,wa,wz,wd,w1Y,wm],[hb]),([5,31,wa,wz,wJ,wf,wm],[hb]),([5,31,wa,wz,wf,wm,wg],[hc]),([5,31,wa,wz,wf,wm,wK],[hc]),([5,31,wa,34017,wb,wf,wg],[]),([5,31,wa,34081,wb,wj,wg],[]),([5,31,wa,34209,wb,wf,wg],[]),([5,31,wa,34209,wd,wf,wm],[hb]),([5,31,wa,34529,wb,wf,wg],[]),([5,31,wa,34721,wb,wf,wg],[]),([5,31,wa,34721,wd,wf,wm],[hb]),([5,31,wa,34784,wb,wf,wg],[]),([5,31,wa,wk,67586,wf,wg],[]),([5,31,wa,wk,wb,wd,wC],[]),([5,31,wa,wk,wb,wd,w1X],[hb]),([5,31,wa,wk,wb,w2j,wu],[]),([5,31,wa,wk,wb,wu,wg],[]),([5,31,wa,wk,wb,262152,wg],[]),([5,31,wa,wk,wb,wZ,wg],[]),([5,31,wa,wk,wb,262400,wg],[]),([5,31,wa,wk,wb,262408,wg],[]),([5,31,wa,wk,wb,wF,wg],[]),([5,31,wa,wk,wb,266240,wg],[]),([5,31,wa,wk,wb,270336,wg],[]),([5,31,wa,wk,wb,270344,wg],[]),([5,31,wa,wk,wb,270592,wg],[]),([5,31,wa,wk,wb,wf,w1n],[])]
def b25 : List Row := [([5,31,wa,wk,wb,wf,w1r],[hb]),([5,31,wa,wk,wb,wf,wg],[]),([5,31,wa,wk,wb,wf,w1U],[]),([5,31,wa,wk,wb,wf,w2g],[]),([5,31,wa,wk,wb,wf,w2r],[]),([5,31,wa,wk,wb,270601,wg],[]),([5,31,wa,wk,wb,w1s,wg],[]),([5,31,wa,wk,wb,270632,wg],[]),([5,31,wa,wk,wb,270664,wg],[]),([5,31,wa,wk,wb,wD,wg],[]),([5,31,wa,wk,wb,wj,wg],[]),([5,31,wa,wk,wb,271624,wg],[]),([5,31,wa,wk,wb,272648,wg],[]),([5,31,wa,wk,wb,274696,wg],[]),([5,31,wa,wk,wb,290683,wg],[]),([5,31,wa,wk,wb,wy,wg],[]),([5,31,wa,wk,wb,wi,wg],[]),([5,31,wa,wk,wb,wr,wg],[]),([5,31,wa,wk,wb,wC,w1n],[]),([5,31,wa,wk,wb,wC,wg],[]),([5,31,wa,wk,wb,w1X,wg],[]),([5,31,wa,wk,wb,wA,wg],[]),([5,31,wa,wk,wb,wN,wg],[]),([5,31,wa,wk,wb,w2i,wg],[]),([5,31,wa,wk,wb,303496,wg],[]),([5,31,wa,wk,wb,wq,w1n],[]),([5,31,wa,wk,wb,wq,wg],[]),([5,31,wa,wk,wb,wv,w1n],[]),([5,31,wa,wk,wb,wv,wg],[]),([5,31,wa,wk,wb,w1A,wg],[]),([5,31,wa,wk,wb,w2m,wg],[]),([5,31,wa,wk,67682,wf,wg],[]),([5,31,wa,wk,wB,wf,wg],[]),([5,31,wa,wk,67906,wf,wg],[]),([5,31,wa,wk,wl,wd,wC],[hb]),([5,31,wa,wk,wl,wu,wg],[]),([5,31,wa,wk,wl,wf,wg],[]),([5,31,wa,wk,wl,wj,wg],[])]
def t22 : BT := .nd (blockTree b24) [5,31,wa,wk,wb,wf,954500] (blockTree b25)
def b26 : List Row := [([5,31,wa,wk,wl,wq,wg],[]),([5,31,wa,wk,wl,wv,wg],[]),([5,31,wa,wk,w1E,wf,wg],[]),([5,31,wa,wk,71746,wf,wg],[]),([5,31,wa,wk,w2t,wf,wg],[]),([5,31,wa,wk,100546,wf,wg],[]),([5,31,wa,wk,wd,wf,w1K],[hb]),([5,31,wa,wk,wd,wC,362562],[hb]),([5,31,wa,wk,wd,wC,wm],[hb]),([5,31,wa,wk,wd,wA,wm],[hb]),([5,31,wa,wk,wd,w2i,wm],[hb]),([5,31,wa,wk,wd,wq,362562],[hb]),([5,31,wa,wk,wd,wq,wm],[hb]),([5,31,wa,wk,wd,w1d,wm],[hb]),([5,31,wa,wk,wd,w1A,wm],[hb]),([5,31,wa,wk,w2j,wf,wm],[hb]),([5,31,wa,wk,198722,wf,wg],[]),([5,31,wa,wk,wu,w1q,wg],[hc]),([5,31,wa,wk,wu,wm,wg],[hc]),([5,31,wa,wk,wf,w1q,wg],[hc]),([5,31,wa,wk,wf,wm,wg],[hc]),([5,31,wa,wk,wf,w2y,wg],[]),([5,31,wa,wk,ws,wm,wg],[hc]),([5,31,wa,wk,wj,wm,wg],[]),([5,31,wa,wk,wi,wm,wg],[hc]),([5,31,wa,wk,wq,wm,wg],[hc]),([5,31,wa,wk,wv,wm,wg],[]),([5,31,wa,wk,w1q,w1e,we],[]),([5,31,wa,w1Z,wb,wf,wg],[]),([5,31,wa,34793,wb,wf,wg],[]),([5,31,wa,34815,wb,wv,wg],[]),([5,31,wa,w1x,wb,wj,wg],[]),([5,31,wa,36833,wb,wf,wg],[]),([5,31,wa,37921,wb,wj,wg],[]),([5,31,wa,w1p,wb,wf,w1r],[hd,hb]),([5,31,wa,w1p,wb,wf,wg],[]),([5,31,wa,w1p,wb,w1H,we],[]),([5,31,wa,w1p,w1O,wf,we],[hd,hb])]
def b27 : List Row := [([5,31,wa,38881,wb,wf,wg],[]),([5,31,wa,wb,wM,wv,wg],[]),([5,31,wa,wb,wU,wd,wC],[]),([5,31,wa,wb,wU,wv,wg],[]),([5,31,wa,wb,wd,wC,wN],[]),([5,31,wa,wb,wd,w1i,we],[]),([5,31,wa,wb,wd,w1i,wg],[]),([5,31,wa,wb,wd,wN,we],[]),([5,31,wa,wb,wd,wN,wg],[]),([5,31,wa,wb,wd,wN,wL],[]),([5,31,wa,wb,wd,296937,we],[]),([5,31,wa,wb,wd,wv,w1M],[]),([5,31,wa,wb,w1J,wv,we],[]),([5,31,wa,wb,wQ,wv,wg],[]),([5,31,wa,wb,169957,wv,wg],[]),([5,31,wa,wb,wu,wN,wg],[]),([5,31,wa,wb,wZ,w1i,wg],[]),([5,31,wa,wb,wF,wA,wg],[]),([5,31,wa,wb,wF,wN,wg],[]),([5,31,wa,wb,wf,w1i,wg],[]),([5,31,wa,wb,wf,wN,wg],[]),([5,31,wa,wb,wj,wA,wg],[]),([5,31,wa,wb,wj,w1i,wg],[]),([5,31,wa,wb,wA,wN,wg],[]),([5,31,wa,wb,w1i,we,wg],[]),([5,31,wa,wb,w1i,wg],[]),([5,31,wa,wb,wN,w1e,we],[]),([5,31,wa,wb,wN,we,wg],[]),([5,31,wa,wb,wN,wg],[]),([5,31,wa,wb,wv,w1S,wg],[]),([5,31,wa,wb,wv,wV,wg],[]),([5,31,wa,wb,wv,wO,wg],[]),([5,31,wa,wb,wv,1017825,wg],[]),([5,31,wa,wb,wv,wg,w1D],[]),([5,31,wa,wb,wv,wg,1021925],[]),([5,31,wa,wB,wd,wA,we],[hb]),([5,31,wa,wB,wQ,wq,we],[]),([5,31,wa,wl,wM,wd,wC],[])]
def t23 : BT := .nd (blockTree b26) [5,31,wa,w1p,wd,wf,wm] (blockTree b27)
def t24 : BT := .nd t22 [5,31,wa,wk,wl,wi,wg] t23
def b28 : List Row := [([5,31,wa,wl,wd,wQ,wC],[hc]),([5,31,wa,wl,wd,wC,wA],[]),([5,31,wa,wl,wd,wC,wO],[]),([5,31,wa,wl,wd,wA,we],[]),([5,31,wa,wl,wd,wA,wm],[hb]),([5,31,wa,wl,wd,wA,wg],[hc]),([5,31,wa,wl,wd,wA,w1g],[]),([5,31,wa,wl,wd,wA,wL],[]),([5,31,wa,wl,wd,295977,we],[]),([5,31,wa,wl,wd,w2n,we],[]),([5,31,wa,wl,wd,296225,we],[hc]),([5,31,wa,wl,wd,296233,we],[]),([5,31,wa,wl,wd,wN,we],[hc]),([5,31,wa,wl,wd,w2i,wO],[]),([5,31,wa,wl,wd,wq,w1M],[]),([5,31,wa,wl,wo,wA,we],[]),([5,31,wa,wl,w1J,wq,we],[]),([5,31,wa,wl,wQ,wq,wg],[]),([5,31,wa,wl,wA,w1e,we],[]),([5,31,wa,w1E,wd,wv,we],[]),([5,31,wa,69602,wd,wq,we],[hc]),([5,31,wa,wU,wd,wq,wm],[hb]),([5,31,wa,wd,wF,wA,wm],[hb]),([5,31,wa,wd,wj,wA,wm],[hb]),([5,31,wa,wd,wA,wN,wm],[hc]),([5,31,wa,wd,wA,w2h,we],[hd]),([5,31,wa,wd,wN,w1q,we],[]),([5,31,wa,wd,wN,w2h,we],[hd]),([5,31,wa,wd,wN,we,wm],[]),([5,31,wa,wd,wv,wO,wm],[]),([5,31,wt,wc,wb,wj,wg],[]),([5,31,wt,wk,wb,wf,wg],[]),([5,31,31752,wc,wb,wj,wg],[]),([5,31,31752,wk,wb,wf,wg],[]),([5,31,wp,wc,wb,wr,wg],[]),([5,31,wp,wk,wb,wi,wg],[]),([5,31,wH,wc,wb,wd,wC],[hd,hb]),([5,31,wH,wc,wb,wu,wg],[])]
def b29 : List Row := [([5,31,wH,wc,wb,wf,wg],[]),([5,31,wH,wc,wb,wf,wK],[]),([5,31,wH,wc,wb,wD,wg],[]),([5,31,wH,wc,wb,wj,wg],[]),([5,31,wH,wc,wb,wi,wg],[]),([5,31,wH,wc,wb,wG,wg],[]),([5,31,wH,wc,wb,wq,wg],[hd]),([5,31,wH,wc,wB,wf,wg],[]),([5,31,wH,wc,wl,wf,wg],[]),([5,31,wH,wc,w1O,wf,we],[hd,hb]),([5,31,wH,wc,wd,wu,wm],[hd,hb]),([5,31,wH,wc,wd,wf,wm],[hd,hb]),([5,31,wH,wc,wd,wf,w1T],[hd,hb]),([5,31,wH,wc,wd,ws,wm],[hd,hc,hb]),([5,31,wH,wc,wd,wD,wm],[hd,hb]),([5,31,wH,wc,wd,wi,wm],[hd,hb]),([5,31,wH,wc,wd,wG,wm],[hd,hb]),([5,31,wH,wc,wd,wq,wm],[hd,hb]),([5,31,wH,wc,wo,wf,wm],[hd,hb]),([5,31,wH,wc,w1v,wf,wm],[hd,hb]),([5,31,wH,wc,wQ,wf,wm],[hd,hb]),([5,31,wH,wc,wJ,wf,wm],[hd,hb]),([5,31,wH,wc,wf,wm,wg],[hd,hc]),([5,31,wH,wc,wf,wm,wK],[hd,hc]),([5,31,wH,wn,wd,wf,wm],[hd,hc,hb]),([5,31,wH,wz,wb,wf,wg],[]),([5,31,wH,wz,wd,wf,wm],[hd,hb]),([5,31,wH,wk,wb,wf,wg],[]),([5,31,wH,w1p,wb,wf,we],[hd,hb]),([5,31,wH,wb,wd,wA,we],[hc,hb]),([5,31,wH,wb,wQ,wq,we],[hc,hb]),([5,31,32000,wc,wb,wj,wg],[]),([5,31,32128,wc,wb,wf,wg],[]),([5,31,32128,wc,wd,wf,wm],[hd,hb]),([5,31,ww,wc,wb,wy,wg],[]),([5,31,ww,wc,wb,wi,w1r],[hd,hb]),([5,31,ww,wc,wb,wi,wg],[]),([5,31,ww,wc,wd,wy,wm],[hd,hb])]
def t25 : BT := .nd (blockTree b28) [5,31,wH,wc,wb,wf,w1r] (blockTree b29)
def b30 : List Row := [([5,31,ww,wc,wd,wP,wm],[hd,hc,hb]),([5,31,ww,wc,wo,wi,wm],[hd,hb]),([5,31,ww,wc,wi,wm,wg],[hd,hc]),([5,31,ww,wn,wd,wi,wm],[hd,hc,hb]),([5,31,ww,wb,wd,wA,wL],[hc,hb]),([5,31,32896,wc,wb,wi,wg],[]),([5,31,33760,wc,wb,wi,wg],[]),([5,31,33760,wc,wd,wi,wm],[]),([5,31,wc,wz,wb,wi,wg],[hg]),([5,31,wc,wz,wd,wi,wm],[hg]),([5,31,wc,wk,wb,wy,wg],[]),([5,31,wc,wk,wb,wi,wg],[]),([5,31,wc,wk,wd,wy,wm],[hg]),([5,31,wc,wk,wd,wi,wm],[hg]),([5,31,wc,wk,wi,wm,wg],[]),([5,31,wc,w1z,wb,wj,wg],[]),([5,31,wc,w1z,wl,wd,wu],[]),([5,31,wc,64640,wb,wf,wg],[]),([5,31,wc,w1R,wb,wi,wg],[]),([5,31,wc,w1R,wd,wi,wm],[]),([5,31,wc,66528,wd,wi,wm],[]),([5,31,wc,wb,wd,w1b,we],[]),([5,31,wc,wb,wd,w1b,wg],[]),([5,31,wc,wb,wd,wG,we],[]),([5,31,wc,wb,wd,wG,w1w],[]),([5,31,wc,wb,wd,wG,wm],[]),([5,31,wc,wb,wd,wG,wg],[]),([5,31,wc,wb,wd,w1L,w1k],[]),([5,31,wc,wb,wX,wr,wg],[]),([5,31,wc,wb,wQ,wG,we],[]),([5,31,wc,wb,wJ,wG,we],[]),([5,31,wc,wb,wZ,w1b,wg],[]),([5,31,wc,wb,wZ,wi,wg],[]),([5,31,wc,wb,wF,wy,wg],[]),([5,31,wc,wb,wF,wi,wg],[]),([5,31,wc,wb,w2q,wi,we],[]),([5,31,wc,wb,w2q,wi,wg],[]),([5,31,wc,wb,267232,wi,wg],[])]
def b31 : List Row := [([5,31,wc,wb,wf,wG,wg],[]),([5,31,wc,wb,wD,wi,wg],[]),([5,31,wc,wb,wD,wG,wg],[]),([5,31,wc,wb,wj,wy,wg],[]),([5,31,wc,wb,wj,w1b,wg],[]),([5,31,wc,wb,wj,wi,wg],[]),([5,31,wc,wb,wy,w1Q,wg],[]),([5,31,wc,wb,w1b,we,wg],[]),([5,31,wc,wb,w1b,wg],[]),([5,31,wc,wb,wi,wG,wg],[]),([5,31,wc,wb,wi,wr,w1r],[]),([5,31,wc,wb,wi,wr,wg],[]),([5,31,wc,wb,wi,wv,wg],[]),([5,31,wc,wb,wi,w2m,wg],[]),([5,31,wc,wb,wP,wr,wg],[]),([5,31,wc,wb,wG,we,wg],[]),([5,31,wc,wb,wG,wg],[]),([5,31,wc,wb,wr,425356,wg],[]),([5,31,wc,wb,wr,w1S,wg],[]),([5,31,wc,wb,wr,wg,wL],[]),([5,31,wc,wb,wr,wg,wR],[]),([5,31,wc,wb,wr,wg,w2w],[]),([5,31,wc,wb,wr,wg,1047816],[]),([5,31,wc,wb,wr,wg,1047948],[]),([5,31,wc,wB,wd,wy,we],[]),([5,31,wc,wB,wd,wi,we],[]),([5,31,wc,wB,wd,wi,w1w],[]),([5,31,wc,wB,wd,wi,wm],[]),([5,31,wc,wB,wd,wi,w1T],[]),([5,31,wc,wB,wd,wi,wg],[]),([5,31,wc,wB,wd,wG,we],[]),([5,31,wc,wB,wQ,wi,we],[]),([5,31,wc,67810,wd,wi,we],[]),([5,31,wc,68322,wd,wi,we],[]),([5,31,wc,wl,wd,wy,we],[]),([5,31,wc,wl,wd,wy,wm],[]),([5,31,wc,wl,wd,wy,wg],[hc]),([5,31,wc,wl,wd,293896,we],[])]
def t26 : BT := .nd (blockTree b30) [5,31,wc,wb,wf,w1b,wg] (blockTree b31)
def t27 : BT := .nd t25 [5,31,ww,wc,wd,wi,wm] t26
def t28 : BT := .nd t24 [5,31,wa,wl,wU,wd,wC] t27
def t29 : BT := .nd t21 [5,31,wa,wz,wb,wj,wg] t28
def t30 : BT := .nd t14 [5,2,wa,wk,wb,wq,wg] t29
def b32 : List Row := [([5,31,wc,wl,wd,wi,wm],[]),([5,31,wc,wl,wd,wi,wK],[]),([5,31,wc,wl,wd,wC,w1k],[hb]),([5,31,wc,wl,wd,w1k,we],[]),([5,31,wc,wl,wo,wy,we],[]),([5,31,wc,wl,w1V,wi,we],[]),([5,31,wc,wl,wX,wi,wg],[]),([5,31,wc,wl,wy,w1e,we],[]),([5,31,wc,w1O,wd,wi,we],[hc]),([5,31,wc,w1O,wX,wf,we],[]),([5,31,wc,72674,wX,wf,we],[]),([5,31,wc,wY,w1V,wj,we],[]),([5,31,wc,w1C,wd,wi,wm],[hc,hb]),([5,31,wc,wU,wd,wi,wm],[]),([5,31,wc,wd,wF,wy,wm],[]),([5,31,wc,wd,wF,wi,wm],[]),([5,31,wc,wd,265184,wi,wm],[]),([5,31,wc,wd,wf,wG,wm],[hc]),([5,31,wc,wd,wD,wi,wm],[]),([5,31,wc,wd,wD,wG,wm],[hc]),([5,31,wc,wd,wj,wy,wm],[]),([5,31,wc,wd,wj,wi,wm],[]),([5,31,wc,wd,wy,w1Q,wm],[hc]),([5,31,wc,wd,wy,w2h,we],[hd]),([5,31,wc,wd,wi,wG,wm],[hc]),([5,31,wc,wd,wi,wr,wm],[hc]),([5,31,wc,wd,wi,wv,wm],[]),([5,31,wc,wd,wi,w2m,wm],[]),([5,31,wc,wd,wi,w2b,wm],[]),([5,31,wc,wd,wi,360426,wm],[hc]),([5,31,wc,wd,wi,913403,wm],[]),([5,31,wc,wd,wP,wr,wm],[hc]),([5,31,wc,wd,wG,we,wm],[]),([5,31,wc,wd,wG,wm],[hq]),([5,31,wc,wd,wr,425356,wm],[]),([5,31,wc,wd,wr,wm,wL],[]),([5,31,wc,wd,wr,wm,wR],[]),([5,31,wc,wd,wr,wm,1047816],[]),([5,31,wc,wj,wi,wm,wg],[])]
def b33 : List Row := [([5,31,wn,wk,wb,wi,wg],[]),([5,31,wn,wk,wd,wi,wm],[hg]),([5,31,wn,wl,wd,wy,we],[]),([5,31,wz,wb,wd,wy,we],[]),([5,31,wz,wb,wd,wi,we],[]),([5,31,wz,wb,wd,wi,w1w],[]),([5,31,wz,wb,wd,wi,wm],[]),([5,31,wz,wb,wd,wi,wg],[hc]),([5,31,wz,wb,wd,wG,we],[]),([5,31,wz,wb,wJ,wi,we],[]),([5,31,wz,wb,wf,wi,wg],[hc]),([5,31,wz,wb,wi,we,wg],[]),([5,31,wz,wb,wi,wg],[hT,hq]),([5,31,wz,wB,wd,wi,we],[]),([5,31,wz,wd,wf,wi,wm],[hc]),([5,31,wz,wd,wi,we,wm],[]),([5,31,wz,wd,wi,wm],[hT,hq]),([5,31,34017,wb,wd,wi,we],[]),([5,31,34529,wb,wd,wi,we],[]),([5,31,wk,w1z,wb,wd,wu],[]),([5,31,wk,w1z,wb,wf,wg],[]),([5,31,wk,w1z,wd,wf,wm],[hb]),([5,31,wk,w1a,wb,wi,wg],[hd]),([5,31,wk,w1a,wd,wi,wm],[hd]),([5,31,wk,64640,wb,wf,wg],[]),([5,31,wk,wb,wY,wi,wg],[]),([5,31,wk,wb,wM,wi,wg],[]),([5,31,wk,wb,wd,wy,we],[]),([5,31,wk,wb,wd,wy,wg],[hc]),([5,31,wk,wb,wd,293896,we],[]),([5,31,wk,wb,wd,wi,w1M],[]),([5,31,wk,wb,wd,wC,w1k],[hb]),([5,31,wk,wb,wd,w1k,we],[]),([5,31,wk,wb,w1J,wi,we],[]),([5,31,wk,wb,wX,wi,wg],[hc]),([5,31,wk,wb,wQ,wi,wg],[hc]),([5,31,wk,wb,wu,wy,wg],[hc]),([5,31,wk,wb,wf,wy,wg],[hc])]
def t31 : BT := .nd (blockTree b32) [5,31,wc,wi,wr,wm,wg] (blockTree b33)
def b34 : List Row := [([5,31,wk,wb,wy,we,wg],[]),([5,31,wk,wb,wy,wg],[hq]),([5,31,wk,wb,wi,wV,wg],[]),([5,31,wk,wb,wi,wO,wg],[]),([5,31,wk,wb,wi,wg,w1D],[]),([5,31,wk,wb,wi,wg,wL],[hc]),([5,31,wk,wb,wi,wg,wR],[]),([5,31,wk,wb,wi,wg,w2w],[]),([5,31,wk,wl,wd,wy,we],[hc]),([5,31,wk,w1E,wd,wi,we],[]),([5,31,wk,71746,wX,wf,we],[hb]),([5,31,wk,wd,wQ,wi,wm],[]),([5,31,wk,wd,wy,w1q,we],[]),([5,31,wk,wd,wy,we,wm],[]),([5,31,wk,wd,wi,wO,wm],[]),([5,31,wk,wd,wi,wm,wL],[hc]),([5,31,wk,wd,wi,wm,wR],[]),([5,31,w1x,wl,wd,wi,we],[]),([5,31,w1x,wY,wd,wj,we],[]),([5,31,37921,wl,wX,wf,we],[]),([5,31,w1p,wb,wd,wi,we],[]),([5,31,w1p,wb,wX,wf,we],[hb]),([5,31,38881,wb,wX,wf,we],[hb]),([5,31,w1z,wl,wd,wf,wO],[]),([5,31,w1a,wb,wd,wj,w1M],[]),([5,31,w1a,wb,w1J,wj,we],[]),([5,31,w1a,w1E,wd,wj,we],[]),([5,31,wb,wd,wy,wN,we],[]),([5,31,wb,wv,wg,w2d],[h1u,h1j]),([5,31,wl,wd,wy,wA,we],[]),([5,63,wa,wc,wb,wj,wg],[]),([5,63,wa,wk,wb,wf,wg],[]),([5,130,wa,wc,wb,wf,wg],[]),([5,130,wa,wc,wl,wf,wg],[]),([5,130,wa,wc,wJ,wf,we],[]),([5,130,wa,wc,202975,wf,we],[]),([5,130,wa,wc,203775,wf,we],[]),([5,130,wc,wb,wd,wi,we],[hw])]
def b35 : List Row := [([5,159,wa,wc,wb,wj,wg],[]),([5,159,wa,wc,wB,wf,wg],[]),([5,159,wa,wc,wl,wf,wg],[]),([5,159,wa,wc,wd,wf,w1T],[hb]),([5,159,wa,wc,wd,wD,wm],[]),([5,159,wa,wz,wb,wf,wg],[]),([5,159,wa,wz,wd,wf,wm],[hb]),([5,159,wa,wk,wb,wf,wg],[]),([5,159,wH,wc,wb,wf,wg],[]),([5,159,wH,wc,wd,wf,wm],[hd,hb]),([5,159,wc,wb,wd,wi,w1w],[]),([5,159,wc,wb,wd,wG,we],[]),([5,159,wc,wB,wd,wi,we],[]),([5,159,wz,wb,wd,wi,we],[]),([5,287,wa,wc,wb,wj,wg],[]),([5,287,wa,wk,wb,wf,wg],[]),([5,w1j,wa,wl,wo,wq,we],[hd]),([5,1055,wa,wc,wb,wj,wg],[]),([5,1055,wa,wk,wb,wf,wg],[]),([5,1055,wa,wb,wd,wv,we],[]),([5,1055,wa,wl,wd,wq,we],[]),([5,1055,wk,wb,wd,wi,we],[]),([5,w1l,wn,wY,wd,wj,we],[]),([5,wx,3042,wa,wc,wf,wg],[]),([5,wx,3042,wc,wd,wi,we],[]),([5,wx,wI,wa,wc,wf,we],[]),([5,wx,wa,wp,wc,wj,wg],[]),([5,wx,wa,wp,wk,wf,wg],[]),([5,wx,wa,ww,wc,wf,wg],[]),([5,wx,wa,wc,wk,wf,wg],[]),([5,wx,wa,wc,wb,wj,wg],[]),([5,wx,wa,wc,wd,wF,we],[]),([5,wx,wa,wc,wd,wD,we],[]),([5,wx,wa,wc,wd,wj,we],[]),([5,wx,wa,wc,wd,wj,w1K],[hb]),([5,wx,wa,wc,wd,wj,wg],[]),([5,wx,wa,wc,wd,273386,we],[hc,ha]),([5,wx,wa,wc,wd,wr,we],[])]
def t32 : BT := .nd (blockTree b34) [5,159,wa,wc,wb,wD,wg] (blockTree b35)
def t33 : BT := .nd t31 [5,31,wk,wb,wy,w1e,we] t32
def b36 : List Row := [([5,wx,wa,wc,w2c,wj,we],[hb]),([5,wx,wa,wc,wf,wj,wg],[]),([5,wx,wa,wc,wj,we,wg],[]),([5,wx,wa,wc,wj,wg],[]),([5,wx,wa,wn,wd,wj,we],[]),([5,wx,wa,wz,wd,wf,we],[]),([5,wx,wa,wk,wb,wf,wg],[hb]),([5,wx,wa,wk,wd,wu,we],[hb]),([5,wx,wa,wk,wd,wf,we],[]),([5,wx,wa,wk,wd,wf,w1K],[hb]),([5,wx,wa,wk,wd,wf,wg],[]),([5,wx,wa,wk,wd,ws,we],[ha]),([5,wx,wa,wk,wd,wj,we],[]),([5,wx,wa,wk,wd,272650,we],[hc,ha]),([5,wx,wa,wk,wd,wi,we],[]),([5,wx,wa,wk,wd,wP,we],[ha]),([5,wx,wa,wk,wd,wq,we],[]),([5,wx,wa,wk,wd,wv,we],[]),([5,wx,wa,wk,w2c,wf,we],[hb]),([5,wx,wa,wk,wf,we,wg],[]),([5,wx,wa,wk,wf,wg],[]),([5,wx,wa,35875,wd,wj,we],[]),([5,wx,wa,36835,wd,wf,we],[]),([5,wx,wt,wc,wd,wj,we],[]),([5,wx,wt,wk,wd,wf,we],[]),([5,wx,wp,ww,wc,wf,wg],[]),([5,wx,wp,wc,wd,wr,we],[]),([5,wx,wp,wk,wd,wi,we],[]),([5,wx,wH,wc,wd,wf,we],[]),([5,wx,ww,wc,wd,wi,we],[]),([5,wx,ww,wc,wd,wP,we],[ha]),([5,wx,wc,wk,wd,wi,we],[]),([5,wx,wc,wl,wd,wi,we],[]),([5,wx,wc,wY,wd,wj,we],[hc]),([5,wx,wc,wd,wj,wi,we],[]),([5,wx,wc,wd,wi,wr,we],[]),([5,wx,wc,wd,wP,wr,we],[ha]),([5,2079,wa,wc,wb,wj,wg],[]),([5,2079,wa,wk,wb,wf,wg],[])]
def b37 : List Row := [([5,2079,wc,wY,wd,wj,we],[]),([5,2114,wa,wn,wd,wj,we],[]),([5,2114,wa,wk,wd,ws,we],[]),([5,2178,wa,wc,wd,wf,we],[]),([5,2178,wa,wc,wo,wf,we],[]),([5,3040,wa,wc,wd,ws,wm],[]),([5,3040,wa,wn,wd,wf,wm],[]),([5,3042,wa,wp,wc,wf,wg],[]),([5,3042,wa,wc,wd,wf,w1K],[hb]),([5,3042,wa,wc,wo,wf,we],[]),([5,3042,wa,wc,w2c,wf,we],[hb]),([5,3042,wt,wc,wd,wf,we],[]),([5,3042,wp,wc,wd,wi,we],[]),([5,8223,wa,wc,wb,wj,wg],[]),([5,8223,wa,wk,wb,wf,wg],[]),([5,19475,wa,wc,wb,wj,wg],[]),([5,w1I,wc,wl,wo,wf,we],[]),([5,w1I,wn,wb,wd,wj,we],[]),([5,23575,wa,wc,wb,wj,wg],[]),([5,23575,wa,wb,wd,wv,we],[]),([5,23575,wc,wb,wd,wr,we],[]),([5,26650,wa,wk,wb,wf,wg],[hb]),([5,27675,wa,wc,wb,wj,wg],[]),([5,27675,wa,wk,wb,wf,wg],[hb]),([5,27675,ww,wc,wb,wf,wg],[hb]),([5,30750,wa,wk,wb,wf,wg],[]),([5,wa,wt,wc,wb,wj,wg],[]),([5,wa,wt,wk,wb,wf,wg],[hv]),([5,wa,wp,wc,wb,wZ,wg],[]),([5,wa,wp,wc,wb,wF,wg],[]),([5,wa,wp,wc,wb,wD,wg],[]),([5,wa,wp,wc,wb,wj,wg],[]),([5,wa,wp,wc,wb,wr,wg],[]),([5,wa,wp,wc,wb,wv,wg],[]),([5,wa,wp,wc,wl,wd,wC],[]),([5,wa,wp,wc,wl,wj,wg],[]),([5,wa,wp,wc,wd,wD,wm],[]),([5,wa,wp,wc,wd,wj,w1K],[])]
def t34 : BT := .nd (blockTree b36) [5,2079,wc,wl,wd,wi,we] (blockTree b37)
def b38 : List Row := [([5,wa,wp,wz,wb,wf,wg],[]),([5,wa,wp,wz,wd,wf,wm],[hv]),([5,wa,wp,wk,wb,wd,wC],[]),([5,wa,wp,wk,wb,wu,wg],[]),([5,wa,wp,wk,wb,wf,wg],[]),([5,wa,wp,wk,wb,wj,wg],[]),([5,wa,wp,wk,wb,wi,wg],[]),([5,wa,wp,wk,wb,wq,wg],[]),([5,wa,wp,wk,wb,wv,wg],[]),([5,wa,wp,wk,wl,wf,wg],[]),([5,wa,wp,wk,wd,wf,w1K],[hv]),([5,wa,wp,wk,wd,wq,wm],[hv]),([5,wa,wp,wk,wf,wm,wg],[h1b]),([5,wa,wp,wb,wd,wN,we],[]),([5,wa,wp,wl,wd,wA,we],[]),([5,wa,w1t,wc,wl,wo,wu],[]),([5,wa,w1t,wn,wb,wj,wg],[]),([5,wa,w1t,wl,wo,wf,wO],[]),([5,wa,32770,wk,wd,wf,wm],[hg,hv]),([5,wa,32799,wc,wb,wj,wg],[]),([5,wa,32799,wk,wb,wf,wg],[]),([5,wa,32799,wk,wd,wf,wm],[hv]),([5,wa,32927,wk,wb,wf,wg],[]),([5,wa,33792,wl,wo,wf,we],[]),([5,wa,33793,wl,wo,wf,we],[]),([5,wa,33815,wb,wd,wj,we],[]),([5,wa,33823,wb,wd,wj,we],[]),([5,wa,33823,wl,wd,wf,we],[]),([5,wa,wc,wE,wb,wj,wg],[]),([5,wa,wc,wn,wb,wZ,wg],[]),([5,wa,wc,wn,wb,wF,wg],[]),([5,wa,wc,wn,wb,wD,wg],[]),([5,wa,wc,wn,wb,wj,wg],[]),([5,wa,wc,wn,wb,wr,wg],[]),([5,wa,wc,wn,wb,wv,wg],[]),([5,wa,wc,wn,wd,wD,wm],[]),([5,wa,wc,wn,wj,wm,wg],[]),([5,wa,wc,64575,wb,wj,wg],[])]
def b39 : List Row := [([5,wa,wc,wb,wl,wo,wC],[]),([5,wa,wc,wb,wd,270730,we],[hw]),([5,wa,wc,wb,wd,270751,w1w],[hw]),([5,wa,wc,wb,wd,294943,w1L],[hw]),([5,wa,wc,wb,wT,wF,we],[]),([5,wa,wc,wb,wT,wD,we],[]),([5,wa,wc,wb,wT,wj,we],[]),([5,wa,wc,wb,wT,wj,w1y],[]),([5,wa,wc,wb,wT,wj,wg],[]),([5,wa,wc,wb,wT,wj,w1U],[]),([5,wa,wc,wb,wT,w1P,we],[]),([5,wa,wc,wb,wT,wr,we],[]),([5,wa,wc,wb,wT,wv,we],[(80,0)]),([5,wa,wc,wb,135303,wj,we],[]),([5,wa,wc,wb,135319,wj,we],[]),([5,wa,wc,wb,wo,wZ,we],[]),([5,wa,wc,wb,wo,wZ,wg],[]),([5,wa,wc,wb,wo,wF,we],[]),([5,wa,wc,wb,wo,wF,wg],[]),([5,wa,wc,wb,wo,wF,wL],[]),([5,wa,wc,wb,wo,wD,w1w],[]),([5,wa,wc,wb,wo,wD,wg],[]),([5,wa,wc,wb,wo,271328,we],[]),([5,wa,wc,wb,wo,wj,w1w],[]),([5,wa,wc,wb,wo,wj,wg],[]),([5,wa,wc,wb,wo,w1Q,we],[]),([5,wa,wc,wb,wo,wr,wg],[]),([5,wa,wc,wb,wo,wC,w1L],[hw]),([5,wa,wc,wb,wo,w1L,we],[]),([5,wa,wc,wb,wo,wv,wg],[]),([5,wa,wc,wb,w2c,wj,we],[hd]),([5,wa,wc,wb,162975,wj,wg],[]),([5,wa,wc,wb,w2l,wj,wg],[]),([5,wa,wc,wb,w1B,wF,wg],[]),([5,wa,wc,wb,w1B,wj,wg],[]),([5,wa,wc,wb,wZ,262303,wg],[]),([5,wa,wc,wb,wZ,ws,wg],[]),([5,wa,wc,wb,262303,wj,wg],[])]
def t35 : BT := .nd (blockTree b38) [5,wa,wc,66528,wd,ws,wm] (blockTree b39)
def t36 : BT := .nd t34 [5,wa,wp,wc,wj,wm,wg] t35
def t37 : BT := .nd t33 [5,wx,wa,wc,wd,wv,we] t36
def b40 : List Row := [([5,wa,wc,wb,wF,w2s,we],[]),([5,wa,wc,wb,w1s,wj,wg],[]),([5,wa,wc,wb,w1s,w1P,wg],[]),([5,wa,wc,wb,ws,wD,wg],[]),([5,wa,wc,wb,ws,wj,wg],[]),([5,wa,wc,wb,ws,wr,wg],[]),([5,wa,wc,wb,ws,wv,wg],[]),([5,wa,wc,wb,wD,270751,wg],[]),([5,wa,wc,wb,wj,wP,wg],[]),([5,wa,wc,wb,wj,w1d,wg],[]),([5,wa,wc,wb,wj,405919,wg],[]),([5,wa,wc,wb,wj,980927,wg],[]),([5,wa,wc,wb,wP,wr,wg],[]),([5,wa,wc,wb,w1d,wv,wg],[]),([5,wa,wc,wB,wT,wf,we],[]),([5,wa,wc,wB,wo,wu,we],[]),([5,wa,wc,wB,wo,wf,we],[]),([5,wa,wc,wB,wo,wf,w1w],[]),([5,wa,wc,wB,wo,wf,wm],[]),([5,wa,wc,wB,wo,wf,w1T],[]),([5,wa,wc,wB,wo,wf,wg],[]),([5,wa,wc,wB,wo,ws,we],[]),([5,wa,wc,wB,wo,wD,we],[]),([5,wa,wc,wB,wo,wj,we],[]),([5,wa,wc,wB,wo,wi,we],[]),([5,wa,wc,wB,wo,wq,we],[]),([5,wa,wc,wB,wQ,ws,we],[]),([5,wa,wc,wB,w2l,wf,we],[]),([5,wa,wc,67810,wo,wf,we],[]),([5,wa,wc,68034,wo,wf,we],[]),([5,wa,wc,68322,wo,wf,we],[]),([5,wa,wc,68546,wo,wf,we],[]),([5,wa,wc,wl,wo,wu,we],[]),([5,wa,wc,wl,wo,wu,wm],[]),([5,wa,wc,wl,wo,wu,w1g],[]),([5,wa,wc,wl,wo,wu,wL],[]),([5,wa,wc,wl,wo,262152,we],[]),([5,wa,wc,wl,wo,w1B,we],[]),([5,wa,wc,wl,wo,262408,we],[])]
def b41 : List Row := [([5,wa,wc,wl,wo,270344,we],[]),([5,wa,wc,wl,wo,wf,wC],[]),([5,wa,wc,wl,wo,wf,884736],[]),([5,wa,wc,wl,wo,wf,we],[]),([5,wa,wc,wl,wo,wf,w1y],[]),([5,wa,wc,wl,wo,wf,w2z],[]),([5,wa,wc,wl,wo,wf,1015938],[]),([5,wa,wc,wl,wo,wf,w1M],[]),([5,wa,wc,wl,wo,wf,w2a],[]),([5,wa,wc,wl,wo,wf,wm],[]),([5,wa,wc,wl,wo,wf,wK],[]),([5,wa,wc,wl,wo,270601,we],[]),([5,wa,wc,wl,wo,w1s,we],[]),([5,wa,wc,wl,wo,270604,we],[]),([5,wa,wc,wl,wo,ws,we],[]),([5,wa,wc,wl,wo,ws,wm],[]),([5,wa,wc,wl,wo,270730,we],[]),([5,wa,wc,wl,wo,w2e,we],[]),([5,wa,wc,wl,wo,271624,we],[]),([5,wa,wc,wl,wo,272648,we],[]),([5,wa,wc,wl,wo,wy,we],[]),([5,wa,wc,wl,wo,wi,we],[]),([5,wa,wc,wl,wo,wi,wm],[hd]),([5,wa,wc,wl,wo,wP,we],[]),([5,wa,wc,wl,wo,w2u,we],[]),([5,wa,wc,wl,wo,wC],[(105,0),(145,0),hK]),([5,wa,wc,wl,wo,wC,wq],[]),([5,wa,wc,wl,wo,wC,we],[]),([5,wa,wc,wl,wo,wA,we],[]),([5,wa,wc,wl,wo,w2i,we],[]),([5,wa,wc,wl,wo,wq,we],[]),([5,wa,wc,wl,wo,wq,wm],[]),([5,wa,wc,wl,wo,w1d,we],[]),([5,wa,wc,wl,wo,w1A,we],[]),([5,wa,wc,wl,136351,wf,we],[]),([5,wa,wc,wl,w2c,wf,we],[]),([5,wa,wc,wl,137375,wf,we],[]),([5,wa,wc,wl,162975,wf,wg],[])]
def t38 : BT := .nd (blockTree b40) [5,wa,wc,wl,wo,270336,we] (blockTree b41)
def b42 : List Row := [([5,wa,wc,wl,wu,w2s,we],[]),([5,wa,wc,wl,w1B,w1e,we],[]),([5,wa,wc,wl,w1B,w2s,we],[]),([5,wa,wc,wl,wf,w2s,we],[]),([5,wa,wc,ws,wj,wm,wg],[]),([5,wa,wE,wk,wb,wf,wg],[hv]),([5,wa,wE,wk,wd,wf,wm],[hv]),([5,wa,wE,w1Z,wb,wf,wg],[hv]),([5,wa,wE,w1Z,wd,wf,wm],[hv]),([5,wa,wE,wb,wd,wF,we],[]),([5,wa,wE,wb,wd,wD,we],[]),([5,wa,wE,wb,wd,wj,we],[]),([5,wa,wE,wb,wd,wj,w1y],[]),([5,wa,wE,wb,wd,wj,wg],[]),([5,wa,wE,wb,wd,w1P,we],[]),([5,wa,wE,wb,wd,wr,we],[]),([5,wa,wE,wb,wd,wv,we],[]),([5,wa,wE,wb,wd,305131,we],[]),([5,wa,wE,wb,wT,wj,we],[]),([5,wa,wE,wb,wf,wj,wg],[]),([5,wa,wE,wb,wj,we,wg],[]),([5,wa,wE,wb,wj,wg],[]),([5,wa,wE,wB,wd,wf,we],[]),([5,wa,wE,wl,wd,wf,w1y],[]),([5,wa,wE,wl,wd,wf,wm],[]),([5,wa,wE,wl,wd,w1s,we],[]),([5,wa,wE,wl,wd,ws,we],[]),([5,wa,wE,wl,wT,wf,we],[]),([5,wa,wE,wl,wo,wf,we],[]),([5,wa,wE,wd,wJ,wj,we],[]),([5,wa,wE,wd,wf,wj,wm],[]),([5,wa,wE,wd,wj,we,wm],[]),([5,wa,33829,wl,wo,wf,we],[]),([5,wa,33831,wb,wd,wj,we],[]),([5,wa,33833,wl,wo,wf,we],[]),([5,wa,33835,wb,wd,wj,we],[]),([5,wa,33847,wb,wd,wj,we],[]),([5,wa,33851,wb,wd,wj,we],[])]
def b43 : List Row := [([5,wa,wn,wk,wb,wu,wg],[]),([5,wa,wn,wk,wb,wf,wg],[]),([5,wa,wn,wk,wb,wj,wg],[]),([5,wa,wn,wk,wb,wi,wg],[hg]),([5,wa,wn,wk,wb,wq,wg],[]),([5,wa,wn,wk,wb,wv,wg],[]),([5,wa,wn,wk,wf,wm,wg],[h1b]),([5,wa,wn,w1a,wb,wj,wg],[]),([5,wa,wn,w1R,wb,wf,wg],[]),([5,wa,wn,w1R,wd,wf,wm],[(116,0)]),([5,wa,wn,66528,wd,wf,wm],[]),([5,wa,wn,67586,wd,wj,we],[]),([5,wa,wn,wb,wl,wd,wC],[]),([5,wa,wn,wb,wM,wj,wg],[]),([5,wa,wn,wb,135296,wj,we],[]),([5,wa,wn,wb,wd,wZ,we],[]),([5,wa,wn,wb,wd,wF,we],[]),([5,wa,wn,wb,wd,wF,wL],[]),([5,wa,wn,wb,wd,263144,we],[]),([5,wa,wn,wb,wd,wD,we],[]),([5,wa,wn,wb,wd,wD,w1w],[]),([5,wa,wn,wb,wd,wD,wm],[]),([5,wa,wn,wb,wd,270760,we],[]),([5,wa,wn,wb,wd,270792,we],[]),([5,wa,wn,wb,wd,271272,we],[]),([5,wa,wn,wb,wd,271296,we],[]),([5,wa,wn,wb,wd,271304,we],[]),([5,wa,wn,wb,wd,271328,we],[]),([5,wa,wn,wb,wd,wj,wC],[]),([5,wa,wn,wb,wd,wj,884736],[]),([5,wa,wn,wb,wd,wj,950272],[]),([5,wa,wn,wb,wd,wj,we],[]),([5,wa,wn,wb,wd,wj,w1y],[]),([5,wa,wn,wb,wd,wj,w1w],[]),([5,wa,wn,wb,wd,wj,w1M],[]),([5,wa,wn,wb,wd,wj,w2a],[]),([5,wa,wn,wb,wd,wj,1019904],[]),([5,wa,wn,wb,wd,271337,we],[])]
def t39 : BT := .nd (blockTree b42) [5,wa,wn,wk,wb,wd,wC] (blockTree b43)
def t40 : BT := .nd t38 [5,wa,wc,wl,168095,wf,we] t39
def b44 : List Row := [([5,wa,wn,wb,wd,272360,we],[]),([5,wa,wn,wb,wd,273384,we],[]),([5,wa,wn,wb,wd,w1H,we],[]),([5,wa,wn,wb,wd,275432,we],[]),([5,wa,wn,wb,wd,293832,we],[]),([5,wa,wn,wb,wd,wG,we],[]),([5,wa,wn,wb,wd,w1Q,we],[]),([5,wa,wn,wb,wd,wr,we],[]),([5,wa,wn,wb,wd,wC,w1L],[]),([5,wa,wn,wb,wd,wC,wv],[]),([5,wa,wn,wb,wd,w1L,we],[]),([5,wa,wn,wb,wd,wN,we],[]),([5,wa,wn,wb,wd,304104,we],[]),([5,wa,wn,wb,wd,w1Y,we],[]),([5,wa,wn,wb,wd,wv,we],[]),([5,wa,wn,wb,wd,wv,wg],[]),([5,wa,wn,wb,wd,w2m,we],[]),([5,wa,wn,wb,135301,wj,we],[]),([5,wa,wn,wb,wT,wj,we],[]),([5,wa,wn,wb,wo,wF,we],[]),([5,wa,wn,wb,w1J,wj,we],[]),([5,wa,wn,wb,w1V,wj,we],[]),([5,wa,wn,wb,w2j,wj,we],[]),([5,wa,wn,wb,wQ,wD,we],[]),([5,wa,wn,wb,200836,wj,we],[]),([5,wa,wn,wb,wJ,wD,we],[]),([5,wa,wn,wb,wZ,we,wg],[]),([5,wa,wn,wb,wF,w1e,we],[]),([5,wa,wn,wb,wF,we,wg],[]),([5,wa,wn,wb,wf,wv,wg],[]),([5,wa,wn,wb,wD,we,wg],[]),([5,wa,wn,wb,wj,wq,wg],[]),([5,wa,wn,wb,wj,wv,wg],[]),([5,wa,wn,wb,wj,w1e,we],[]),([5,wa,wn,wb,wj,wW,wg],[]),([5,wa,wn,wb,wj,we,wg],[]),([5,wa,wn,wb,wj,w1m,wg],[]),([5,wa,wn,wb,wj,wO,wg],[])]
def b45 : List Row := [([5,wa,wn,wb,wj,wg,w1g],[]),([5,wa,wn,wb,wj,wg,w2d],[]),([5,wa,wn,wb,wj,wg,wL],[]),([5,wa,wn,wb,wj,wg,w1F],[]),([5,wa,wn,wb,wr,we,wg],[]),([5,wa,wn,wb,wq,wv,wg],[]),([5,wa,wn,wb,wv,we,wg],[]),([5,wa,wn,wb,wv,wg],[]),([5,wa,wn,wB,wd,wu,we],[hv]),([5,wa,wn,wB,wd,wf,we],[]),([5,wa,wn,wB,wd,wf,w1w],[]),([5,wa,wn,wB,wd,wf,wm],[]),([5,wa,wn,wB,wd,wf,w1T],[]),([5,wa,wn,wB,wd,ws,we],[]),([5,wa,wn,wB,wd,wD,we],[]),([5,wa,wn,wB,wd,wj,we],[]),([5,wa,wn,wB,wd,wi,we],[]),([5,wa,wn,wB,wd,wq,we],[]),([5,wa,wn,wB,wd,w1d,we],[]),([5,wa,wn,wB,wo,wf,we],[]),([5,wa,wn,wB,wQ,wf,we],[]),([5,wa,wn,wB,w2l,wf,we],[]),([5,wa,wn,67906,wd,wj,we],[]),([5,wa,wn,68034,wd,wf,we],[]),([5,wa,wn,68546,wd,wf,we],[]),([5,wa,wn,wl,wd,wu,wm],[hv]),([5,wa,wn,wl,wd,w1B,we],[]),([5,wa,wn,wl,wd,wf,w1y],[]),([5,wa,wn,wl,wd,wf,wm],[]),([5,wa,wn,wl,wd,w1s,we],[]),([5,wa,wn,wl,wd,ws,we],[]),([5,wa,wn,wl,wd,ws,wm],[]),([5,wa,wn,wl,wd,wi,wm],[]),([5,wa,wn,wl,wd,wP,we],[]),([5,wa,wn,wl,wd,wq,wm],[]),([5,wa,wn,wl,wd,w1d,wm],[]),([5,wa,wn,wl,wT,wf,we],[]),([5,wa,wn,wl,wo,wu,we],[])]
def t41 : BT := .nd (blockTree b44) [5,wa,wn,wb,wj,wm,wg] (blockTree b45)
def b46 : List Row := [([5,wa,wn,wl,wo,wf,wm],[]),([5,wa,wn,wl,wo,ws,we],[]),([5,wa,wn,wl,wo,wj,we],[]),([5,wa,wn,wl,wo,wi,we],[]),([5,wa,wn,wl,wo,wq,we],[]),([5,wa,wn,wl,wo,w1d,we],[]),([5,wa,wn,w1E,wd,wj,we],[]),([5,wa,wn,71746,wd,wj,we],[]),([5,wa,wn,w1O,wd,wf,we],[]),([5,wa,wn,w1C,wd,wf,wm],[(116,0)]),([5,wa,wn,w2t,wd,wj,we],[]),([5,wa,wn,wU,wd,wf,wm],[hv]),([5,wa,wn,wd,198722,wj,we],[]),([5,wa,wn,wd,wu,wF,wm],[h1b]),([5,wa,wn,wd,wu,wj,wm],[h1b]),([5,wa,wn,wd,wF,wf,wm],[]),([5,wa,wn,wd,wF,w1q,we],[]),([5,wa,wn,wd,wF,we,wm],[]),([5,wa,wn,wd,wf,wD,wm],[]),([5,wa,wn,wd,wf,wj,wm],[]),([5,wa,wn,wd,wf,wr,wm],[h1v]),([5,wa,wn,wd,wf,wv,wm],[]),([5,wa,wn,wd,wf,w2b,wm],[]),([5,wa,wn,wd,wf,913403,wm],[]),([5,wa,wn,wd,ws,wj,wm],[]),([5,wa,wn,wd,wD,we,wm],[]),([5,wa,wn,wd,wD,wm],[]),([5,wa,wn,wd,wj,wi,wm],[]),([5,wa,wn,wd,wj,wq,wm],[]),([5,wa,wn,wd,wj,w1d,wm],[]),([5,wa,wn,wd,wj,w1q,we],[]),([5,wa,wn,wd,wj,w2f,wm],[]),([5,wa,wn,wd,wj,w1u,wm],[]),([5,wa,wn,wd,wj,we,wm],[]),([5,wa,wn,wd,wj,wS,wm],[]),([5,wa,wn,wd,wj,wO,wm],[]),([5,wa,wn,wd,wj,1016895,wm],[]),([5,wa,wn,wd,wj,wm,wg],[])]
def b47 : List Row := [([5,wa,wn,wd,wj,wm,wL],[]),([5,wa,wn,wd,wj,wm,wR],[]),([5,wa,wn,wd,wi,wr,wm],[h1v]),([5,wa,wn,wd,wr,we,wm],[]),([5,wa,wn,wd,wq,wv,wm],[]),([5,wa,wn,wd,wv,we,wm],[]),([5,wa,wn,wf,wj,wm,wg],[]),([5,wa,wn,wj,we,wm,wg],[]),([5,wa,wn,wj,wm,wg],[]),([5,wa,33955,wb,wd,wf,we],[hw]),([5,wa,33955,wl,wo,wf,we],[]),([5,wa,33983,wb,wd,wf,w1w],[]),([5,wa,33983,wb,wd,wD,we],[]),([5,wa,33983,wb,wd,wj,we],[]),([5,wa,33983,wb,wd,w1Y,we],[]),([5,wa,33983,wB,wd,wf,we],[]),([5,wa,34111,wb,wd,wj,we],[]),([5,wa,34815,wl,wo,wf,we],[]),([5,wa,w1x,wl,wo,wf,we],[]),([5,wa,35875,wb,wd,wj,we],[]),([5,wa,35903,wb,wd,wj,we],[]),([5,wa,36833,wb,wd,ws,we],[]),([5,wa,wb,wl,wd,w2n,we],[hr]),([5,wa,wb,wl,wo,wA,we],[]),([5,wa,wb,wU,wd,w1d,we],[hr]),([5,wa,wb,wd,w1B,wN,we],[]),([5,wa,wb,wd,ws,wN,we],[]),([5,wa,wb,wd,w2n,wN,we],[hr]),([5,wa,wb,wo,wF,wA,we],[h1b]),([5,wa,wb,wo,wF,wN,we],[h1b]),([5,wa,wb,ws,wv,wg],[]),([5,wa,wb,wN,wg],[h1j,hh]),([5,wa,wb,wv,1017825,wg],[h1j]),([5,wa,wb,wv,wg,1021925],[h1j,(1024,341031)]),([5,wa,wb,wv,wg,w2d],[h1c]),([5,wa,wb,wv,wg,1029100],[h1c]),([5,wa,wl,wM,wo,wq,we],[]),([5,wa,wl,wU,wo,wq,we],[])]
def t42 : BT := .nd (blockTree b46) [5,wa,wn,wd,wj,wm,w1g] (blockTree b47)
def t43 : BT := .nd t41 [5,wa,wn,wl,wo,wf,we] t42
def t44 : BT := .nd t40 [5,wa,wn,wb,wd,w1P,we] t43
def t45 : BT := .nd t37 [5,wa,wc,wb,wF,ws,wg] t44
def b48 : List Row := [([5,wa,wl,wo,wf,wA,we],[]),([5,wa,wl,wo,wA],[hK,hN]),([5,wa,wl,wo,wA,we],[]),([5,wa,wl,wo,wq,wV,we],[]),([5,wa,wl,wo,wq,we,wO],[]),([5,wt,ww,wc,wb,wf,wg],[hb]),([5,wt,ww,wc,wd,wf,wm],[(108,0),hb]),([5,wt,32738,wc,wb,wf,wg],[hb]),([5,wt,32738,wc,wd,wf,wm],[(108,0),hb]),([5,wt,wc,wk,wb,wf,wg],[hb]),([5,wt,wc,wk,wd,wf,wm],[hb]),([5,wt,wc,wb,wd,wF,we],[]),([5,wt,wc,wb,wd,wD,we],[]),([5,wt,wc,wb,wd,wj,we],[]),([5,wt,wc,wb,wd,wj,w1y],[]),([5,wt,wc,wb,wd,wj,wg],[]),([5,wt,wc,wb,wd,w1P,we],[]),([5,wt,wc,wb,wd,wr,we],[]),([5,wt,wc,wb,wd,294890,we],[]),([5,wt,wc,wb,wd,wv,we],[]),([5,wt,wc,wb,wT,wj,we],[]),([5,wt,wc,wb,wf,wj,wg],[]),([5,wt,wc,wb,wj,we,wg],[]),([5,wt,wc,wb,wj,wg],[]),([5,wt,wc,w1o,wd,wj,we],[]),([5,wt,wc,wB,wd,wf,we],[hb]),([5,wt,wc,wl,wd,wu,we],[hb]),([5,wt,wc,wl,wd,wf,we],[]),([5,wt,wc,wl,wd,wf,w1y],[]),([5,wt,wc,wl,wd,wf,wm],[hb]),([5,wt,wc,wl,wd,wf,wg],[]),([5,wt,wc,wl,wd,w1s,we],[]),([5,wt,wc,wl,wd,ws,we],[]),([5,wt,wc,wl,wd,wj,we],[]),([5,wt,wc,wl,wd,wi,we],[]),([5,wt,wc,wl,wd,w1N,we],[]),([5,wt,wc,wl,wd,wq,we],[]),([5,wt,wc,wl,wT,wf,we],[]),([5,wt,wc,wl,wo,wf,we],[])]
def b49 : List Row := [([5,wt,wc,wU,wd,wf,we],[]),([5,wt,wc,wd,wJ,wj,we],[]),([5,wt,wc,wd,wf,wj,wm],[hc]),([5,wt,wc,wd,wj,we,wm],[]),([5,wt,wE,wb,wd,wj,we],[]),([5,wt,wE,wl,wd,wf,we],[]),([5,wt,wn,wb,wd,wj,we],[]),([5,wt,wn,wl,wd,wf,we],[]),([5,wt,wz,wb,wd,wf,we],[hb]),([5,wt,wk,wb,wd,wu,we],[hb]),([5,wt,wk,wb,wd,wf,we],[]),([5,wt,wk,wb,wd,wf,w1y],[]),([5,wt,wk,wb,wd,wf,wg],[]),([5,wt,wk,wb,wd,w1s,we],[]),([5,wt,wk,wb,wd,ws,we],[]),([5,wt,wk,wb,wd,wj,we],[]),([5,wt,wk,wb,wd,wi,we],[]),([5,wt,wk,wb,wd,w1N,we],[]),([5,wt,wk,wb,wd,wq,we],[]),([5,wt,wk,wb,wd,wv,we],[]),([5,wt,wk,wb,wT,wf,we],[]),([5,wt,wk,wb,wf,we,wg],[]),([5,wt,wk,wb,wf,wg],[]),([5,wt,wk,w1o,wd,wf,we],[]),([5,wt,wk,wl,wd,wf,we],[]),([5,wt,wk,wM,wd,wf,we],[hb]),([5,wt,wk,wU,wd,wf,we],[]),([5,wt,wk,wd,wJ,wf,we],[]),([5,wt,wk,wd,wf,we,wm],[]),([5,wt,w1Z,wb,wd,wf,we],[]),([5,31752,wk,wb,wd,ws,we],[]),([5,31754,wc,wb,wd,wj,we],[]),([5,31754,wc,wl,wd,wf,we],[]),([5,31754,wk,wb,wd,wf,we],[]),([5,wp,ww,wc,wb,wd,wC],[]),([5,wp,ww,wc,wb,wu,wg],[]),([5,wp,ww,wc,wb,wf,w1r],[hb]),([5,wp,ww,wc,wb,wf,wg],[])]
def t46 : BT := .nd (blockTree b48) [5,wt,wc,wM,wd,wj,we] (blockTree b49)
def b50 : List Row := [([5,wp,ww,wc,wb,wi,wg],[]),([5,wp,ww,wc,wb,wr,wg],[]),([5,wp,ww,wc,wb,wq,wg],[]),([5,wp,ww,wc,wl,wf,wg],[]),([5,wp,ww,wc,wf,wm,wg],[hc]),([5,wp,ww,wn,wd,wf,wm],[hb]),([5,wp,ww,wb,wd,wA,we],[hw]),([5,wp,wc,wk,wb,wi,wg],[hg]),([5,wp,wc,wk,wd,wi,wm],[hg]),([5,wp,wc,wb,wY,wj,wg],[]),([5,wp,wc,wb,wd,wF,wL],[]),([5,wp,wc,wb,wd,wG,we],[]),([5,wp,wc,wb,wd,w1Q,we],[]),([5,wp,wc,wb,wd,wr,we],[]),([5,wp,wc,wb,wd,wr,wg],[]),([5,wp,wc,wb,wf,wr,wg],[]),([5,wp,wc,wb,wj,wi,wg],[]),([5,wp,wc,wb,wj,wr,wg],[]),([5,wp,wc,wb,wj,wg,wL],[]),([5,wp,wc,wb,wj,wg,w1F],[]),([5,wp,wc,wb,wi,wr,wg],[]),([5,wp,wc,wb,wr,we,wg],[]),([5,wp,wc,wb,wr,wg],[]),([5,wp,wc,wB,wd,wi,we],[]),([5,wp,wc,wl,wd,wu,wL],[]),([5,wp,wc,wl,wd,wy,we],[]),([5,wp,wc,wl,wd,wi,we],[]),([5,wp,wc,wl,wd,wi,wm],[]),([5,wp,wc,wl,wd,wi,wg],[]),([5,wp,wc,wl,wd,wr,we],[]),([5,wp,wc,w1C,wd,wf,wm],[hb]),([5,wp,wc,wd,wf,wr,wm],[hc]),([5,wp,wc,wd,wj,wi,wm],[]),([5,wp,wc,wd,wj,wm,wL],[]),([5,wp,wc,wd,wi,wr,wm],[hc,h1v]),([5,wp,wc,wd,wr,we,wm],[]),([5,wp,wz,wb,wd,wi,we],[]),([5,wp,wk,wb,wY,wf,wg],[])]
def b51 : List Row := [([5,wp,wk,wb,wd,wy,we],[]),([5,wp,wk,wb,wd,wi,we],[]),([5,wp,wk,wb,wd,wi,wg],[hc]),([5,wp,wk,wb,wd,wr,we],[]),([5,wp,wk,wb,wf,wi,wg],[]),([5,wp,wk,wb,wf,wg,wL],[hc]),([5,wp,wk,wb,wf,wg,w1F],[]),([5,wp,wk,wb,wi,we,wg],[]),([5,wp,wk,wb,wi,wg],[]),([5,wp,wk,wl,wd,wi,we],[]),([5,wp,wk,wd,wf,wm,wL],[hc]),([5,wp,wk,wd,wi,we,wm],[]),([5,31874,wc,wb,wd,wf,we],[hw]),([5,31874,wc,wb,wo,wf,we],[hw]),([5,31874,wc,wl,wo,wf,we],[]),([5,31903,wc,wb,wd,wG,we],[]),([5,wc,wn,wk,wb,wi,wg],[]),([5,wc,wn,wb,wd,wG,we],[]),([5,wc,wn,wb,wj,wi,wg],[]),([5,wc,wn,wb,wi,wr,wg],[]),([5,wc,wn,wB,wd,wi,we],[]),([5,wc,wn,wl,wd,wi,wm],[]),([5,wc,wn,wd,wj,wi,wm],[]),([5,wc,wn,wd,wi,wr,wm],[h1v]),([5,wc,w1z,wl,wo,wf,we],[]),([5,wc,w1a,wl,wo,wi,we],[]),([5,wc,wb,wl,wd,w1N,we],[hr]),([5,wc,wb,wl,wT,wi,we],[hr]),([5,wc,wb,wl,wo,wy,we],[]),([5,wc,wb,wl,wo,wi,wg],[]),([5,wc,wb,w1C,wd,wP,we],[hr]),([5,wc,wb,w1C,wo,wi,we],[(116,0),hr]),([5,wc,wb,wd,ws,wG,we],[hr]),([5,wc,wb,wd,270751,wG,we],[hr]),([5,wc,wb,wd,293919,w1Q,we],[hr]),([5,wc,wb,wd,w1N,wr,we],[h1v,hr]),([5,wc,wb,wd,w1N,294890,we],[h1v,hr]),([5,wc,wb,wd,wP,wr,we],[hr])]
def t47 : BT := .nd (blockTree b50) [5,wp,wk,wb,wd,wu,wL] (blockTree b51)
def t48 : BT := .nd t46 [5,wp,ww,wc,wb,wj,wg] t47
def b52 : List Row := [([5,wc,wb,wd,wP,360426,we],[hr]),([5,wc,wb,wT,wj,wi,we],[]),([5,wc,wb,wT,wi,wr,we],[]),([5,wc,wb,wo,wX,wr,we],[]),([5,wc,wb,wo,wF,wy,we],[h1b]),([5,wc,wb,wo,wj,wi,wg],[]),([5,wc,wb,wo,wy,w1Q,we],[]),([5,wc,wb,wo,wi,wr,wg],[]),([5,wc,wb,wf,wP,wr,wg],[]),([5,wc,wb,ws,wj,wi,wg],[]),([5,wc,wb,ws,wi,wr,wg],[]),([5,wc,wb,wj,wi,wP,wg],[]),([5,wc,wb,wi,wP,wr,wg],[]),([5,wc,wb,wP,wr,we,wg],[]),([5,wc,wb,wP,wr,wg],[]),([5,wc,wb,wr,w1m,wg],[]),([5,wc,wb,wr,wg,w2v],[]),([5,wc,wb,wr,wg,w2d],[]),([5,wc,wb,wr,wg,1029100],[]),([5,wc,wl,wY,wo,wi,we],[]),([5,wc,wl,wo,wJ,wi,we],[]),([5,wc,wl,wo,wu,wy,we],[h1b]),([5,wc,wl,wo,wf,wy,we],[]),([5,wc,wl,wo,wy,we],[]),([5,wc,wl,wo,wi,wV,we],[]),([5,wc,wl,wo,wi,we,wL],[]),([5,wE,wk,wb,wd,wi,we],[]),([5,wE,w1Z,wb,wd,wi,we],[]),([5,wE,wb,wl,wd,wi,we],[]),([5,wE,wb,wd,wj,wi,we],[]),([5,wE,wb,wd,wi,wr,we],[h1v]),([5,wn,wk,wb,wd,wy,we],[hw]),([5,wn,wk,wb,wd,wi,we],[hw]),([5,wn,wk,wb,wd,wi,wm],[hw]),([5,wn,wk,wb,wf,wi,wg],[]),([5,wn,wk,wb,wi,we,wg],[]),([5,wn,wk,wb,wi,wg],[]),([5,wn,w1z,wb,wd,wj,we],[])]
def b53 : List Row := [([5,wn,wb,wl,wd,wy,we],[]),([5,wn,wb,w1C,wd,wi,we],[]),([5,wn,wb,wU,wd,wi,we],[]),([5,wn,wb,wd,wX,wr,we],[]),([5,wn,wb,wd,wF,wy,we],[]),([5,wn,wb,wd,wj,wy,we],[]),([5,wn,wb,wd,wy,w1Q,we],[h1v]),([5,wn,wb,wd,wr,w1S,we],[]),([5,wn,wb,wd,wr,we,wL],[]),([5,wn,wl,wY,wd,wi,we],[]),([5,wn,wd,wj,wi,wm],[]),([5,wn,wd,wy,wm],[hL,hf]),([5,wn,wd,wi,wS,wm],[(14,0),h1W]),([5,wn,wd,wi,wm,1017951],[h1m,(1024,32999)]),([6,0,31,wh,wc,wb,wi,wg],[]),([6,0,31,wa,wc,wb,wj,wg],[]),([6,0,31,wa,wk,wb,wf,wg],[]),([6,0,wa,wc,wl,wo,wf,we],[]),([6,0,wa,wn,wb,wd,wj,we],[]),([6,1,31,wh,wc,wb,wi,wg],[]),([6,1,31,wh,wc,wd,wi,wm],[hg,hc,hb]),([6,1,31,wa,wc,wb,wj,wg],[]),([6,1,31,wa,wk,wb,wf,wg],[]),([6,1,wh,wa,wc,wd,ws,wm],[hg,hc,hb,ha]),([6,1,wh,wa,wn,wd,wf,wm],[hg,hc,hb,ha]),([6,1,wa,wc,wl,wo,wf,we],[]),([6,1,wa,wn,wb,wd,wj,we],[]),([6,1,wa,wk,wb,wd,ws,we],[hd,ha]),([6,2,31,wh,wc,wb,wi,wg],[]),([6,2,31,wh,wc,wd,wi,wm],[hg,hb,ha,he]),([6,2,31,wa,wc,wb,wj,wg],[]),([6,2,31,wa,wk,wb,wf,wg],[]),([6,2,128,wa,wc,wb,wf,wg],[hd,hc,ha]),([6,2,128,wa,wc,wJ,wf,we],[hd,hc,ha]),([6,2,128,wc,wb,wd,wi,we],[hd,hb,ha,hj]),([6,2,wh,w1l,wa,wc,wf,wg],[hd]),([6,2,wh,w1l,wc,wd,wi,we],[hd]),([6,2,wh,wa,wc,wb,wd,wC],[hd,hc,ha,he])]
def t49 : BT := .nd (blockTree b52) [5,wn,w1R,wb,wd,wi,we] (blockTree b53)
def b54 : List Row := [([6,2,wh,wa,wc,wb,wf,wg],[hd,hc,ha]),([6,2,wh,wa,wc,wb,wf,w1U],[hg,hd,hc,ha]),([6,2,wh,wa,wc,wb,w1s,wg],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wc,wb,wj,wg],[hd,hc]),([6,2,wh,wa,wc,wb,wi,wg],[hd,hc,ha]),([6,2,wh,wa,wc,wb,wq,wg],[hd,hc,ha]),([6,2,wh,wa,wc,w1o,wf,wg],[hd]),([6,2,wh,wa,wc,wl,wf,wg],[hd]),([6,2,wh,wa,wc,wM,wf,wg],[hd,ha]),([6,2,wh,wa,wc,wd,wu,wm],[hd,hc,ha]),([6,2,wh,wa,wc,wd,wf,w2a],[]),([6,2,wh,wa,wc,wd,wf,wm],[hd,hc,ha]),([6,2,wh,wa,wc,wd,wf,wK],[hd,hc,ha]),([6,2,wh,wa,wc,wd,w1s,wm],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wc,wd,ws,wm],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wc,wd,wi,wm],[hd,hc,ha]),([6,2,wh,wa,wc,wd,wq,wm],[hd,hc,ha]),([6,2,wh,wa,wc,wT,wf,wm],[hg,hd,hc,ha]),([6,2,wh,wa,wc,wo,wf,wm],[hg,hd,hc,ha]),([6,2,wh,wa,wc,w1V,wf,we],[]),([6,2,wh,wa,wc,wJ,wf,wg],[hd,hc,ha]),([6,2,wh,wa,wc,wf,wm,wg],[hd,hc,hb]),([6,2,wh,wa,wc,wf,wg,wK],[hd,hc,hb]),([6,2,wh,wa,wE,wb,wf,wg],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wE,wd,wf,wm],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wn,wd,wf,wm],[hg,hd,hc,hb,ha,he]),([6,2,wh,wa,wk,wb,wf,wg],[hd,ha]),([6,2,wh,wa,w1x,wd,wf,we],[]),([6,2,wh,wa,wb,wd,wA,we],[hd,hb,ha]),([6,2,wh,wa,wM,wd,wq,we],[hd,hb]),([6,2,wh,wt,wc,wb,wf,wg],[hg,hd,hc,hb,ha,he]),([6,2,wh,wt,wc,wd,wf,wm],[hg,hd,hc,hb,ha,he]),([6,2,wh,wc,wb,wd,wy,we],[hd,hb,ha]),([6,2,wh,wc,wb,wd,wi,we],[hd,hb,ha]),([6,2,wh,wc,wb,wd,wi,w1y],[hg,hd,hb,ha]),([6,2,wh,wc,wb,wd,wi,wm],[hd,hb,ha]),([6,2,wh,wc,wb,wd,wi,wg],[hd,hb,ha]),([6,2,wh,wc,wb,wd,w1N,we],[hg,hd,hc,hb,ha,he])]
def b55 : List Row := [([6,2,wh,wc,wb,wf,wi,wg],[hd,hb,ha]),([6,2,wh,wc,wb,wi,we,wg],[hd,hb]),([6,2,wh,wc,wb,wi,wg],[hd,hp,hb,hi,hh]),([6,2,wh,wc,wM,wd,wi,we],[hb,ha]),([6,2,wh,wc,wd,wJ,wi,we],[hd,ha]),([6,2,wh,wc,wd,wf,wi,wm],[hd,hb,ha]),([6,2,wh,wc,wd,wi,we,wm],[hd,hb]),([6,2,wh,wc,wd,wi,wm],[hd,hp,(109,0),hb,hi]),([6,2,wh,wE,wb,wd,wi,we],[hg,hd,hc,hb,ha,he]),([6,2,994,wa,wc,wb,wf,wg],[hd,hc,ha,he]),([6,2,994,wa,wc,wd,wf,wm],[hd,hc,hb,ha]),([6,2,994,wc,wb,wd,wi,we],[hd,hb,ha,he]),([6,2,w1l,wa,wc,wd,wj,we],[]),([6,2,w1l,wa,wk,wd,wf,we],[]),([6,2,3040,wa,wc,wd,wf,we],[]),([6,2,wI,wa,wc,wb,wf,we],[hg,hd,hc,ha]),([6,2,wa,ww,wc,wb,wf,wg],[hc,ha]),([6,2,wa,ww,wc,wd,wf,wm],[hc,ha]),([6,2,wa,wc,wk,wb,wf,wg],[ha]),([6,2,wa,wc,wk,wd,wf,wm],[ha]),([6,2,wa,wc,wb,wd,wF,we],[]),([6,2,wa,wc,wb,wd,wD,we],[]),([6,2,wa,wc,wb,wd,wj,we],[]),([6,2,wa,wc,wb,wd,wj,w1y],[ha]),([6,2,wa,wc,wb,wd,wj,wg],[]),([6,2,wa,wc,wb,wd,w1P,we],[he]),([6,2,wa,wc,wb,wd,wr,we],[]),([6,2,wa,wc,wb,wd,wv,we],[]),([6,2,wa,wc,wb,wT,wj,we],[]),([6,2,wa,wc,wb,wf,wj,wg],[]),([6,2,wa,wc,wb,wj,we,wg],[]),([6,2,wa,wc,wb,wj,wg],[hh]),([6,2,wa,wc,w1o,wd,wj,we],[]),([6,2,wa,wc,wB,wd,wf,we],[ha]),([6,2,wa,wc,wl,wd,wu,we],[hb,ha]),([6,2,wa,wc,wl,wd,wf,we],[hb]),([6,2,wa,wc,wl,wd,wf,w1y],[hb,ha]),([6,2,wa,wc,wl,wd,wf,wm],[hb,ha])]
def t50 : BT := .nd (blockTree b54) [6,2,wh,wc,wb,wT,wi,we] (blockTree b55)
def t51 : BT := .nd t49 [6,2,wh,wa,wc,wb,wu,wg] t50
def t52 : BT := .nd t48 [5,wc,wb,wd,wP,wr,wm] t51
def b56 : List Row := [([6,2,wa,wc,wl,wd,w1s,we],[hb,he]),([6,2,wa,wc,wl,wd,ws,we],[hb,he]),([6,2,wa,wc,wl,wd,wj,we],[hb]),([6,2,wa,wc,wl,wd,wi,we],[hb]),([6,2,wa,wc,wl,wd,wq,we],[hb]),([6,2,wa,wc,wl,wT,wf,we],[hc,hb,ha,he]),([6,2,wa,wc,wl,wo,wf,we],[]),([6,2,wa,wc,wM,wd,wj,we],[hb]),([6,2,wa,wc,wU,wd,wf,we],[hb]),([6,2,wa,wc,wd,wJ,wj,we],[]),([6,2,wa,wc,wd,wf,wj,wm],[hb]),([6,2,wa,wc,wd,wj,we,wm],[]),([6,2,wa,wE,wb,wd,wj,we],[]),([6,2,wa,wE,wl,wd,wf,we],[]),([6,2,wa,wn,wb,wd,wj,we],[]),([6,2,wa,wn,wl,wd,wf,we],[]),([6,2,wa,wz,wb,wd,wf,we],[hb,ha]),([6,2,wa,wk,wb,wd,wu,we],[hb,ha]),([6,2,wa,wk,wb,wd,wf,we],[hb,ha]),([6,2,wa,wk,wb,wd,wf,w1y],[hd,hb,ha]),([6,2,wa,wk,wb,wd,wf,wg],[hb,ha]),([6,2,wa,wk,wb,wd,w1s,we],[hd,hc,hb,ha,he]),([6,2,wa,wk,wb,wd,ws,we],[hd,hc,hb,ha,he]),([6,2,wa,wk,wb,wd,wj,we],[hb]),([6,2,wa,wk,wb,wd,wi,we],[hb,ha]),([6,2,wa,wk,wb,wd,wq,we],[hb,ha]),([6,2,wa,wk,wb,wd,wv,we],[hb]),([6,2,wa,wk,wb,wT,wf,we],[hd,hc,hb,ha,he]),([6,2,wa,wk,wb,wf,we,wg],[hb]),([6,2,wa,wk,wb,wf,wg],[hb,hi,h1j]),([6,2,wa,wk,w1o,wd,wf,we],[]),([6,2,wa,wk,wl,wd,wf,we],[hb]),([6,2,wa,wk,wM,wd,wf,we],[hb,ha]),([6,2,wa,wk,wU,wd,wf,we],[hb]),([6,2,wa,wk,wd,wJ,wf,we],[ha]),([6,2,wa,wk,wd,wf,we,wm],[hb]),([6,2,wa,w1Z,wb,wd,wf,we],[hb,ha,he]),([6,2,wt,wc,wb,wd,wj,we],[]),([6,2,wt,wc,wl,wd,wf,we],[])]
def b57 : List Row := [([6,2,wH,wc,wb,wd,wf,we],[hd,hb,ha]),([6,2,ww,wc,wb,wd,wi,we],[hd,hb,ha]),([6,2,wc,wk,wb,wd,wi,we],[hb,ha]),([6,2,wc,wb,wl,wd,wi,we],[]),([6,2,wc,wb,wd,wj,wi,we],[ha]),([6,2,wc,wb,wd,wi,wr,we],[]),([6,3,wh,wa,wc,wb,wf,wg],[hc,ha]),([6,3,wh,wa,wc,wd,wf,wm],[hc,ha]),([6,3,wh,wc,wb,wd,wi,we],[hd,hb]),([6,3,wa,wc,wb,wd,wj,we],[]),([6,3,wa,wc,wl,wd,wf,we],[hb]),([6,3,wa,wk,wb,wd,wf,we],[ha]),([6,4,31,wh,wc,wb,wi,wg],[]),([6,4,31,wh,wc,wd,wi,wm],[hg,hb]),([6,4,31,wa,wc,wb,wj,wg],[]),([6,4,31,wa,wk,wb,wf,wg],[]),([6,4,wh,wa,wc,wd,ws,wm],[hc,hb,ha]),([6,4,wh,wa,wn,wd,wf,wm],[hc,hb,ha]),([6,4,wa,wc,wl,wo,wf,we],[]),([6,4,wa,wn,wb,wd,wj,we],[]),([6,4,wa,wk,wb,wd,ws,we],[hb,ha]),([6,6,wh,wa,wc,wb,wf,wg],[]),([6,6,wh,wa,wc,wd,wf,wm],[hc,ha]),([6,6,wh,wc,wb,wd,wi,we],[hd,hb]),([6,6,wa,wc,wb,wd,wj,we],[]),([6,6,wa,wc,wl,wd,wf,we],[hb]),([6,6,wa,wk,wb,wd,wf,we],[hb,ha]),([6,8,31,wh,wc,wb,wi,wg],[]),([6,8,31,wh,wc,wd,wi,wm],[hg,ha]),([6,8,31,wa,wc,wb,wj,wg],[]),([6,8,31,wa,wk,wb,wf,wg],[]),([6,8,wh,wa,wc,wd,ws,wm],[hg,hd,hc,hb,ha]),([6,8,wh,wa,wn,wd,wf,wm],[hg,hc,hb,ha]),([6,8,wa,wc,wl,wo,wf,we],[]),([6,8,wa,wn,wb,wd,wj,we],[]),([6,8,wa,wk,wb,wd,ws,we],[hd,hb,ha]),([6,10,wh,wa,wc,wb,wf,wg],[hd,hc,ha]),([6,10,wh,wa,wc,wd,wf,wm],[hd,hc,ha])]
def t53 : BT := .nd (blockTree b56) [6,2,wt,wk,wb,wd,wf,we] (blockTree b57)
def b58 : List Row := [([6,10,wa,wc,wb,wd,wj,we],[]),([6,10,wa,wc,wl,wd,wf,we],[hb]),([6,10,wa,wk,wb,wd,wf,we],[hb,ha]),([6,23,wh,wa,wc,wb,wf,wg],[]),([6,23,wh,wa,wc,wd,wf,wm],[hc,ha]),([6,23,wh,wc,wb,wd,wi,we],[hd,hb]),([6,23,wa,wc,wb,wd,wj,we],[]),([6,23,wa,wc,wl,wd,wf,we],[hb]),([6,23,wa,wk,wb,wd,wf,we],[ha]),([6,27,wh,wa,wc,wb,wf,wg],[hc,ha]),([6,27,wh,wa,wc,wd,wf,wm],[hc,ha]),([6,27,wh,wc,wb,wd,wi,we],[]),([6,27,wa,wc,wb,wd,wj,we],[]),([6,27,wa,wc,wl,wd,wf,we],[]),([6,27,wa,wk,wb,wd,wf,we],[ha]),([6,30,wh,wa,wc,wb,wf,wg],[]),([6,30,wh,wa,wc,wd,wf,wm],[hc,ha]),([6,30,wh,wc,wb,wd,wi,we],[]),([6,30,wa,wc,wb,wd,wj,we],[]),([6,30,wa,wc,wl,wd,wf,we],[hb]),([6,30,wa,wk,wb,wd,wf,we],[hb,ha]),([6,31,31,wh,wc,wb,wi,wg],[]),([6,31,31,wh,wc,wd,wi,wm],[(48,0),(52,0)]),([6,31,31,wa,wc,wb,wj,wg],[]),([6,31,31,wa,wk,wb,wf,wg],[]),([6,31,wh,1023,wc,wb,wi,wg],[]),([6,31,wh,w1j,wa,wb,wd,wC],[hd,h1a,ha]),([6,31,wh,w1j,wa,wb,wq,wg],[hd]),([6,31,wh,w1j,wc,wb,wi,wg],[hd]),([6,31,wh,w1j,w1a,wb,wf,wg],[]),([6,31,wh,w1j,wb,wd,w1A,we],[h1w,hj]),([6,31,wh,w1l,wc,wb,wi,wg],[hd]),([6,31,wh,w1l,wc,wd,wi,wm],[hd,h1a,hw,hB]),([6,31,wh,wx,wa,wc,wf,wg],[]),([6,31,wh,wx,wc,wd,wi,we],[hB]),([6,31,wh,2114,wa,wc,wf,wg],[]),([6,31,wh,2114,wc,wd,wi,we],[hB]),([6,31,wh,8192,wc,wb,wi,wg],[hd])]
def b59 : List Row := [([6,31,wh,w1I,wb,wd,wq,we],[hb,ha,hj]),([6,31,wh,28539,wc,wb,wi],[(1024,49386)]),([6,31,wh,28539,wc,wb,wi,wg],[]),([6,31,wh,wa,33792,wb,wd,wu],[ha]),([6,31,wh,wa,33792,wb,wf,wg],[]),([6,31,wh,wa,33793,wb,wf,wg],[]),([6,31,wh,wa,33793,wd,wf,wm],[hc,ha]),([6,31,wh,wa,wc,67586,wf,wg],[]),([6,31,wh,wa,wc,wb,wd,wC],[hc,ha]),([6,31,wh,wa,wc,wb,wo,wC],[hc,ha]),([6,31,wh,wa,wc,wb,w2j,wu],[]),([6,31,wh,wa,wc,wb,wu,wg],[]),([6,31,wh,wa,wc,wb,262152,wg],[]),([6,31,wh,wa,wc,wb,wZ,wg],[]),([6,31,wh,wa,wc,wb,262400,wg],[]),([6,31,wh,wa,wc,wb,262408,wg],[]),([6,31,wh,wa,wc,wb,wF,wg],[]),([6,31,wh,wa,wc,wb,266240,wg],[]),([6,31,wh,wa,wc,wb,270336,wg],[]),([6,31,wh,wa,wc,wb,270344,wg],[]),([6,31,wh,wa,wc,wb,270592,wg],[]),([6,31,wh,wa,wc,wb,wf,w1n],[]),([6,31,wh,wa,wc,wb,wf,954500],[]),([6,31,wh,wa,wc,wb,wf,w1r],[hc,ha]),([6,31,wh,wa,wc,wb,wf,wg],[]),([6,31,wh,wa,wc,wb,wf,w1U],[]),([6,31,wh,wa,wc,wb,wf,w2g],[]),([6,31,wh,wa,wc,wb,wf,w2r],[]),([6,31,wh,wa,wc,wb,270601,wg],[]),([6,31,wh,wa,wc,wb,w1s,wg],[]),([6,31,wh,wa,wc,wb,270632,wg],[]),([6,31,wh,wa,wc,wb,270664,wg],[]),([6,31,wh,wa,wc,wb,wD,wg],[]),([6,31,wh,wa,wc,wb,wj,wg],[]),([6,31,wh,wa,wc,wb,271624,wg],[]),([6,31,wh,wa,wc,wb,272648,wg],[]),([6,31,wh,wa,wc,wb,274696,wg],[]),([6,31,wh,wa,wc,wb,290683,wg],[])]
def t54 : BT := .nd (blockTree b58) [6,31,wh,w1I,wc,wb,wf,wg] (blockTree b59)
def t55 : BT := .nd t53 [6,10,wh,wc,wb,wd,wi,we] t54
def b60 : List Row := [([6,31,wh,wa,wc,wb,wi,wg],[hd]),([6,31,wh,wa,wc,wb,wr,wg],[hd]),([6,31,wh,wa,wc,wb,wC,w1n],[hc,he]),([6,31,wh,wa,wc,wb,wC,wg],[hc]),([6,31,wh,wa,wc,wb,wA,wg],[hc]),([6,31,wh,wa,wc,wb,w2i,wg],[hc]),([6,31,wh,wa,wc,wb,wq,w1n],[hc]),([6,31,wh,wa,wc,wb,wq,wg],[hc]),([6,31,wh,wa,wc,wb,wv,wg],[hc]),([6,31,wh,wa,wc,wb,w1A,wg],[hc]),([6,31,wh,wa,wc,67682,wf,wg],[]),([6,31,wh,wa,wc,wB,wf,wg],[]),([6,31,wh,wa,wc,67906,wf,wg],[]),([6,31,wh,wa,wc,wl,wu,wg],[]),([6,31,wh,wa,wc,wl,wf,wg],[]),([6,31,wh,wa,wc,wl,wj,wg],[]),([6,31,wh,wa,wc,wl,wi,wg],[hd]),([6,31,wh,wa,wc,wl,wq,wg],[]),([6,31,wh,wa,wc,w1E,wf,wg],[]),([6,31,wh,wa,wc,71746,wf,wg],[]),([6,31,wh,wa,wc,w2t,wf,wg],[hc]),([6,31,wh,wa,wc,198722,wf,wg],[]),([6,31,wh,wa,wc,wu,w1q,wg],[hb]),([6,31,wh,wa,wc,wu,wm,wg],[hc,hb]),([6,31,wh,wa,wc,wf,w1q,wg],[hb]),([6,31,wh,wa,wc,wf,wm,wg],[hc,hb]),([6,31,wh,wa,wc,wf,wm,w2o],[hc,hb]),([6,31,wh,wa,wc,ws,wm,wg],[hc,hb,he]),([6,31,wh,wa,wc,wi,wm,wg],[hd,hc,hb]),([6,31,wh,wa,wc,wq,wm,wg],[hc,hb]),([6,31,wh,wa,wc,w1q,w1e,we],[hc,ha]),([6,31,wh,wa,wE,wb,wf,wg],[]),([6,31,wh,wa,wE,wd,wf,wm],[hc,hb,ha]),([6,31,wh,wa,33829,wd,wf,wm],[hc,ha]),([6,31,wh,wa,33833,wb,wf,wg],[]),([6,31,wh,wa,33833,wd,wf,wm],[hc,ha]),([6,31,wh,wa,wn,wb,wd,wC],[hc,ha]),([6,31,wh,wa,wn,wb,wq,wg],[hc])]
def b61 : List Row := [([6,31,wh,wa,wn,wd,wf,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wd,ws,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wd,wi,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wd,wq,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wd,w1d,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wo,wf,wm],[hc,hb,ha]),([6,31,wh,wa,wn,wf,wm,wg],[hc,hb,he]),([6,31,wh,wa,w1x,wb,wf,wg],[]),([6,31,wh,wa,w1x,wd,wf,wm],[hc,ha]),([6,31,wh,wa,wb,wM,wd,wC],[ha]),([6,31,wh,wa,wb,wM,wq,wg],[]),([6,31,wh,wa,wb,wd,wC,wA],[hb,h1x,he]),([6,31,wh,wa,wb,wd,wC,wO],[hb]),([6,31,wh,wa,wb,wd,wA,we],[hb,ha,hj]),([6,31,wh,wa,wb,wd,wA,wm],[hb,ha,hj]),([6,31,wh,wa,wb,wd,wA,w1g],[hb]),([6,31,wh,wa,wb,wd,wA,wL],[hd,hb,ha]),([6,31,wh,wa,wb,wd,295977,we],[hb,ha,hj]),([6,31,wh,wa,wb,wd,w2n,we],[hb,ha,hj]),([6,31,wh,wa,wb,wd,296233,we],[hb,ha,hj]),([6,31,wh,wa,wb,wd,w2i,wO],[hb]),([6,31,wh,wa,wb,wd,wq,w1M],[hb,ha,hj]),([6,31,wh,wa,wb,wo,wA,we],[hb,ha,hj]),([6,31,wh,wa,wb,w1J,wq,we],[hb,ha,hj]),([6,31,wh,wa,wb,wQ,wq,wg],[hb]),([6,31,wh,wa,wb,wu,wA,wg],[hb]),([6,31,wh,wa,wb,wf,wA,wg],[hb]),([6,31,wh,wa,wb,wA,w1e,we],[hb,ha,hj]),([6,31,wh,wa,wb,wA,we,wg],[hb]),([6,31,wh,wa,wb,wA,wg],[hp,hi,h1d]),([6,31,wh,wa,wb,wq,wV,wg],[]),([6,31,wh,wa,wb,wq,wO,wg],[hb]),([6,31,wh,wa,wb,wq,wg,w1D],[]),([6,31,wh,wt,wc,wb,wf,wg],[hb]),([6,31,wh,wt,wc,wd,wf,wm],[hc,hb,ha,hw]),([6,31,wh,31752,wc,wb,wf,wg],[]),([6,31,wh,31752,wc,wd,wf,wm],[ha,hw]),([6,31,wh,wp,wc,wb,wi,wg],[hd])]
def t56 : BT := .nd (blockTree b60) [6,31,wh,wa,wn,wd,wu,wm] (blockTree b61)
def b62 : List Row := [([6,31,wh,w1f,wc,wb,wi,wg],[]),([6,31,wh,w1f,wb,wd,wA],[]),([6,31,wh,w1t,wc,wb,wi,wg],[hd]),([6,31,wh,w1t,wb,wd,wi,wO],[]),([6,31,wh,33792,wb,wd,wi,we],[hj]),([6,31,wh,33793,wb,wd,wi,we],[]),([6,31,wh,wc,wc,wb,wi,wg],[hd]),([6,31,wh,wc,wn,wb,wi,wg],[hc]),([6,31,wh,wc,wn,wd,wi,wm],[hc,(100,0),(116,0)]),([6,31,wh,wc,w1z,wb,wd,wu],[hd,ha]),([6,31,wh,wc,w1z,wb,wf,wg],[hd]),([6,31,wh,wc,w1a,wb,wi,wg],[hd,hc]),([6,31,wh,wc,w1W,wb,wi,wg],[]),([6,31,wh,wc,w1W,wd,wi,wm],[(152,0),hj]),([6,31,wh,wc,67586,wd,wi,we],[hj]),([6,31,wh,wc,wb,wb,wi,wg],[]),([6,31,wh,wc,wb,w1o,wi,wg],[]),([6,31,wh,wc,wb,wl,wi,wg],[]),([6,31,wh,wc,wb,wY,wi,wg],[]),([6,31,wh,wc,wb,wM,wi,wg],[hd]),([6,31,wh,wc,wb,wd,wy,we],[hd,hb,hj]),([6,31,wh,wc,wb,wd,wy,wm],[hd,hb,hj]),([6,31,wh,wc,wb,wd,293896,we],[hj]),([6,31,wh,wc,wb,wd,wi,wC],[hj]),([6,31,wh,wc,wb,wd,wi,884736],[hj]),([6,31,wh,wc,wb,wd,wi,we],[hj]),([6,31,wh,wc,wb,wd,wi,w1y],[hj]),([6,31,wh,wc,wb,wd,wi,w2z],[]),([6,31,wh,wc,wb,wd,wi,w1M],[hd,hj]),([6,31,wh,wc,wb,wd,wi,w2a],[hj]),([6,31,wh,wc,wb,wd,wi,wm],[hj]),([6,31,wh,wc,wb,wd,wi,wK],[hb,h1n]),([6,31,wh,wc,wb,wd,w1N,we],[hj]),([6,31,wh,wc,wb,wd,wC,w1k],[hd,hb,ha,h1x]),([6,31,wh,wc,wb,wd,w1k,we],[hd,hb,hj]),([6,31,wh,wc,wb,wd,326920,we],[hj]),([6,31,wh,wc,wb,135301,wi,we],[hj]),([6,31,wh,wc,wb,wT,wi,we],[hj])]
def b63 : List Row := [([6,31,wh,wc,wb,wo,wi,wg],[hb,h1n]),([6,31,wh,wc,wb,w1v,wi,wg],[]),([6,31,wh,wc,wb,w1J,wi,we],[hd,hj]),([6,31,wh,wc,wb,w1V,wi,we],[hj]),([6,31,wh,wc,wb,wX,wi,wg],[hb,h1n]),([6,31,wh,wc,wb,w2j,wi,we],[hj]),([6,31,wh,wc,wb,wQ,wi,wg],[hb,h1n]),([6,31,wh,wc,wb,200836,wi,we],[hj]),([6,31,wh,wc,wb,wJ,wi,wg],[h1n]),([6,31,wh,wc,wb,wu,wy,wg],[hb]),([6,31,wh,wc,wb,wu,wi,wg],[hb]),([6,31,wh,wc,wb,266240,wi,wg],[hb]),([6,31,wh,wc,wb,wf,wy,wg],[hb]),([6,31,wh,wc,wb,wf,wi,wg],[hb]),([6,31,wh,wc,wb,ws,wi,wg],[hb]),([6,31,wh,wc,wb,wj,wi,wg],[]),([6,31,wh,wc,wb,wy,w1e,we],[hd,ha,hj]),([6,31,wh,wc,wb,wy,we,wg],[hd]),([6,31,wh,wc,wb,wy,wg],[hp,h1e,hi,h1d]),([6,31,wh,wc,wb,wi,wi,wg],[hb]),([6,31,wh,wc,wb,wi,wP,wg],[ha]),([6,31,wh,wc,wb,wi,wr,wg],[hb]),([6,31,wh,wc,wb,wi,wq,wg],[ha]),([6,31,wh,wc,wb,wi,w1A,wg],[ha]),([6,31,wh,wc,wb,wi,w1G,wg],[]),([6,31,wh,wc,wb,wi,359754,wg],[hb]),([6,31,wh,wc,wb,wi,w1e,we],[hj]),([6,31,wh,wc,wb,wi,w2f,wg],[ha,hX]),([6,31,wh,wc,wb,wi,425356,wg],[ha,hX]),([6,31,wh,wc,wb,wi,754423,wg],[hX]),([6,31,wh,wc,wb,wi,wV,wg],[hX]),([6,31,wh,wc,wb,wi,wW,wg],[]),([6,31,wh,wc,wb,wi,w1u,wg],[ha,hX]),([6,31,wh,wc,wb,wi,w1c,wg],[hX]),([6,31,wh,wc,wb,wi,we,wg],[]),([6,31,wh,wc,wb,wi,wS,wg],[]),([6,31,wh,wc,wb,wi,w1m,wg],[]),([6,31,wh,wc,wb,wi,w1h,wg],[])]
def t57 : BT := .nd (blockTree b62) [6,31,wh,wc,wb,wo,wy,we] (blockTree b63)
def t58 : BT := .nd t56 [6,31,wh,wp,wc,wd,wi,wm] t57
def t59 : BT := .nd t55 [6,31,wh,wa,wc,wb,wy,wg] t58
def t60 : BT := .nd t52 [6,2,wa,wc,wl,wd,wf,wg] t59
def t61 : BT := .nd t45 [5,wa,wl,wo,wu,wA,we] t60
def t62 : BT := .nd t30 [5,31,wc,wl,wd,wi,w2a] t61
def b64 : List Row := [([6,31,wh,wc,wb,wi,wm,wg],[]),([6,31,wh,wc,wb,wi,wg],[hp,hi,h1d]),([6,31,wh,wc,wb,wi,wg,wg],[hX]),([6,31,wh,wc,wb,wi,wg,w2o],[h1f]),([6,31,wh,wc,wb,wi,wg,w2v],[]),([6,31,wh,wc,wb,wi,wg,w1D],[h1f]),([6,31,wh,wc,wb,wi,wg,wK],[hX,h1f]),([6,31,wh,wc,wb,wi,wg,w1g],[]),([6,31,wh,wc,wb,wi,wg,1028492],[h1f]),([6,31,wh,wc,wb,wi,wg,wL],[hd,hb]),([6,31,wh,wc,wb,wi,wg,wR],[]),([6,31,wh,wc,wb,wi,wg,w2w],[h1f]),([6,31,wh,wc,wb,wi,wg,1047816],[hb]),([6,31,wh,wc,wb,wi,wg,1047948],[h1f]),([6,31,wh,wc,wb,wi,wg,w1F],[hd,hb,(236,0)]),([6,31,wh,wc,wb,wP,wg],[hx,hf]),([6,31,wh,wc,wb,wr,wg],[hh]),([6,31,wh,wc,wb,w2u,wg],[]),([6,31,wh,wc,wb,753664,wg],[h2j,h1y]),([6,31,wh,wc,wb,754423,wg],[hh]),([6,31,wh,wc,71746,wX,wf,we],[ha]),([6,31,wh,wc,wf,wi,wm,wg],[hc]),([6,31,wh,wc,wi,wW,wm],[h1m]),([6,31,wh,wc,wi,we,wm,wg],[]),([6,31,wh,wc,wi,wm,wg],[hp,hq,h1d]),([6,31,wh,wc,w1q,w1e,we],[]),([6,31,wh,wE,wb,wd,wi,we],[]),([6,31,wh,33829,wb,wd,wi,we],[]),([6,31,wh,wn,wb,wd,wy,we],[hd,hb]),([6,31,wh,wn,wb,wi,wg],[hx,hf]),([6,31,wh,wn,wd,wi,wm],[hx,hf,(1024,50564)]),([6,31,wh,w1x,wb,wd,wi,we],[]),([6,31,wh,w1x,wY,wd,wf,we],[hd,hb]),([6,31,wh,w1z,wb,wd,wf,wO],[hb]),([6,31,wh,w1a,wb,wd,wf,w1M],[ha,hj]),([6,31,wh,w1a,wb,w1J,wf,we],[ha,hj]),([6,31,wh,wb,wd,wy,wA,we],[hc,ha,hB]),([6,31,wh,wb,wd,wi,wA,we],[hB]),([6,31,wh,wb,wd,wA,we],[])]
def b65 : List Row := [([6,31,wh,wb,wd,wA,w1g],[]),([6,31,wh,wb,wd,295977,we],[]),([6,31,wh,wb,wd,w2n,we],[hf,h2k]),([6,31,wh,wb,wd,296233,we],[]),([6,31,wh,wb,wd,w1A,wO],[h1X,h1I]),([6,31,wh,wb,wd,752606,we],[]),([6,31,wh,wb,wo,wA,we],[hm,h2k]),([6,31,wh,wb,wi,w1c,wg],[hh]),([6,31,wh,wb,wA,w1e,we],[]),([6,31,wh,wb,wA,wW,we],[]),([6,31,wh,wb,wA,we,wg],[h2j,h1y]),([6,31,wh,wb,wq,wO,w1D],[hG]),([6,31,wh,wb,wq,wg,w1g],[h1c,hJ]),([6,31,993,wa,wc,wb,wf,wg],[]),([6,31,993,wa,wc,wd,wf,wm],[hc,ha]),([6,31,993,wc,wb,wd,wi,we],[]),([6,31,994,wa,wc,wb,wf,wg],[]),([6,31,994,wa,wc,wd,wf,wm],[hc,hb,ha]),([6,31,994,wc,wb,wd,wi,we],[]),([6,31,1000,wa,wc,wb,wf,wg],[]),([6,31,1000,wa,wc,wd,wf,wm],[hc,ha]),([6,31,1000,wc,wb,wd,wi,we],[]),([6,31,1023,wa,wc,wb,wj,wg],[]),([6,31,1023,wa,wc,wl,wf,wg],[]),([6,31,1023,wa,wk,wb,wf,wg],[]),([6,31,w1j,wa,wc,wb,wj,wg],[]),([6,31,w1j,wa,wk,wb,wf,wg],[]),([6,31,w1j,wa,wb,wd,wv,we],[]),([6,31,w1j,wa,wl,wd,wq,we],[]),([6,31,w1j,wk,wb,wd,wi,we],[]),([6,31,w1j,w1a,wb,wd,wj,we],[]),([6,31,2016,wa,wc,wb,wf,wg],[]),([6,31,2016,wa,wc,wd,wf,wm],[hc,ha]),([6,31,2016,wa,wb,wd,wq,we],[hb,ha]),([6,31,2016,wc,wb,wd,wi,we],[hd]),([6,31,w1l,wa,wc,wb,wj,wg],[]),([6,31,w1l,wa,wk,wb,wf,wg],[]),([6,31,w1l,wc,wl,wd,wi,we],[])]
def t63 : BT := .nd (blockTree b64) [6,31,wh,wb,wd,wA,wO] (blockTree b65)
def b66 : List Row := [([6,31,wx,wa,wc,wd,wj,we],[]),([6,31,wx,wa,wk,wd,wf,we],[]),([6,31,2114,wa,wc,wd,wj,we],[]),([6,31,2114,wa,wk,wd,wf,we],[]),([6,31,3040,wa,wc,wb,wf,wg],[]),([6,31,3040,wa,wc,wd,wf,wm],[]),([6,31,3040,wc,wb,wd,wi,we],[]),([6,31,3042,wa,wc,wd,wf,we],[]),([6,31,4096,wa,wc,wb,wj,wg],[hg]),([6,31,4096,wa,wk,wb,wf,wg],[hg]),([6,31,4096,wc,wl,wX,wf,we],[]),([6,31,4096,wk,wb,wX,wf,we],[ha]),([6,31,wI,wa,ww,wc,wf,wm],[hg,hd,hb,ha]),([6,31,wI,wa,wc,wb,wu,we],[hc,ha]),([6,31,wI,wa,wc,wb,wf,we],[hc,ha]),([6,31,wI,wa,wc,wb,wf,wm],[hc,ha]),([6,31,wI,wa,wc,wb,wf,w1r],[hg,hc,ha]),([6,31,wI,wa,wc,wb,wf,wg],[]),([6,31,wI,wa,wc,wb,ws,we],[hc,ha]),([6,31,wI,wa,wc,wb,wj,we],[hc]),([6,31,wI,wa,wc,wb,w1H,we],[hc,ha]),([6,31,wI,wa,wc,wb,wi,we],[hd,hc,ha]),([6,31,wI,wa,wc,wb,wr,we],[hd,hc]),([6,31,wI,wa,wc,wb,wq,we],[hc,ha]),([6,31,wI,wa,wc,wl,wf,we],[hg]),([6,31,wI,wa,wc,w1O,wf,we],[hg,hc,ha]),([6,31,wI,wa,wc,wd,wf,wm],[hc,ha]),([6,31,wI,wa,wc,wf,we,wm],[hc,hb]),([6,31,wI,wa,wc,wf,wm],[hT,hp,hc,hq,hb,hi]),([6,31,wI,wa,wn,wb,wf,we],[hc,ha]),([6,31,wI,wa,wk,wb,wf,we],[ha]),([6,31,wI,wa,w1p,wb,wf,we],[hc,ha]),([6,31,wI,wH,wc,wb,wf,we],[hg,hc,ha]),([6,31,wI,ww,wc,wb,wi,we],[hg,hc,ha]),([6,31,wI,wc,wb,wd,wi,we],[hb]),([6,31,wI,wc,wb,wX,wf,we],[ha]),([6,31,wI,wc,wb,wf,wi,we],[hb]),([6,31,wI,wc,wb,wi,wr,we],[hb])]
def b67 : List Row := [([6,31,4228,wa,wc,wb,wj,we],[hc]),([6,31,4228,wa,wc,wl,wf,we],[hg]),([6,31,4228,wa,wk,wb,wf,we],[ha]),([6,31,5088,wa,wc,wb,wf,wg],[]),([6,31,5088,wa,wc,wd,wf,wm],[hc,ha]),([6,31,5088,wc,wb,wd,wi,we],[hb]),([6,31,5088,wc,wb,wX,wf,we],[ha]),([6,31,8192,wa,wc,wb,wj,wg],[]),([6,31,8192,wa,wk,wb,wf,wg],[]),([6,31,9184,wa,wc,wb,wf,wg],[]),([6,31,9184,wa,wc,wd,wf,wm],[hc,ha]),([6,31,9184,wc,wb,wd,wi,we],[]),([6,31,9184,wb,wd,wq,we],[]),([6,31,w1I,wc,wb,wd,wj,we],[]),([6,31,w1I,wc,wl,wd,wf,we],[]),([6,31,w1I,wk,wb,wd,wf,we],[ha]),([6,31,28539,wa,wc,wb,wj],[h1Y]),([6,31,28539,wa,wc,wb,wj,wg],[]),([6,31,28539,wa,wk,wb,wf],[(1024,49377),(1024,247366)]),([6,31,28539,wa,wk,wb,wf,wg],[]),([6,31,28667,wa,wc,wb,wf,wg],[]),([6,31,30624,wa,wc,wd,wf,wm],[hd,hc,ha]),([6,31,30653,wc,wd,wi],[h2l,hf]),([6,31,wa,wa,wc,wb,wj,wg],[]),([6,31,wa,wa,wk,wb,wf,wg],[]),([6,31,wa,wp,wc,wb,wj,wg],[]),([6,31,wa,wp,wk,wb,wf,wg],[]),([6,31,wa,wH,wc,wb,wf,wg],[hg]),([6,31,wa,wH,wc,wd,wf,wm],[hg,hc,ha]),([6,31,wa,ww,wc,wb,wd,wC],[hc,ha]),([6,31,wa,ww,wc,wb,wu,wg],[]),([6,31,wa,ww,wc,wb,wf,w1r],[hc,ha]),([6,31,wa,ww,wc,wb,wf,wg],[]),([6,31,wa,ww,wc,wb,wj,wg],[]),([6,31,wa,ww,wc,wb,wi,wg],[]),([6,31,wa,ww,wc,wb,wr,wg],[]),([6,31,wa,ww,wc,wb,wq,wg],[hc]),([6,31,wa,ww,wc,wl,wf,wg],[])]
def t64 : BT := .nd (blockTree b66) [6,31,wI,wc,wb,wi,we] (blockTree b67)
def t65 : BT := .nd t63 [6,31,w1l,wc,wY,wd,wj,we] t64
def b68 : List Row := [([6,31,wa,ww,wc,wd,wf,wm],[hg,hc,ha]),([6,31,wa,ww,wc,wd,ws,wm],[hg,hc,hb,ha]),([6,31,wa,ww,wc,wd,wi,wm],[hg,hc,ha]),([6,31,wa,ww,wc,wd,wq,wm],[hg,hc,ha]),([6,31,wa,ww,wc,wo,wf,wm],[hg,hc,ha]),([6,31,wa,ww,wc,wf,wm,wg],[hc,hb]),([6,31,wa,ww,wn,wd,wf,wm],[hc,hb,ha]),([6,31,wa,ww,wk,wb,wf,wg],[hg]),([6,31,wa,ww,wb,wd,wA,we],[hb,ha]),([6,31,wa,w1f,wc,wb,wj,wg],[]),([6,31,wa,w1f,wc,wl,wf,wg],[]),([6,31,wa,w1f,wk,wb,wf,wg],[]),([6,31,wa,w1t,wc,wb,wj,wg],[]),([6,31,wa,w1t,wc,wl,wd,wu],[]),([6,31,wa,w1t,wk,wb,wd,wu],[]),([6,31,wa,w1t,wk,wb,wf,wg],[]),([6,31,wa,w1t,wk,wd,wf,wm],[ha]),([6,31,wa,w1t,wl,wd,wf,wO],[]),([6,31,wa,32896,wc,wb,wf,wg],[hc]),([6,31,wa,32896,wk,wb,wf,wg],[]),([6,31,wa,33760,wc,wb,wf,wg],[hc]),([6,31,wa,33760,wc,wd,wf,wm],[hc,ha]),([6,31,wa,33792,wb,wd,wj,we],[]),([6,31,wa,33792,wl,wd,wf,we],[]),([6,31,wa,33793,wb,wd,wj,we],[]),([6,31,wa,33793,wl,wd,wf,we],[]),([6,31,wa,33824,wb,wd,wj,we],[]),([6,31,wa,33824,wl,wd,wf,we],[hb]),([6,31,wa,wc,wc,wb,wj,wg],[]),([6,31,wa,wc,wn,wb,wj,wg],[]),([6,31,wa,wc,wz,wb,wf,wg],[hd]),([6,31,wa,wc,wz,wd,wf,wm],[hd,ha]),([6,31,wa,wc,wk,wb,wd,wC],[]),([6,31,wa,wc,wk,wb,wu,wg],[]),([6,31,wa,wc,wk,wb,wf,wg],[]),([6,31,wa,wc,wk,wb,wj,wg],[]),([6,31,wa,wc,wk,wb,wi,wg],[]),([6,31,wa,wc,wk,wb,wq,wg],[]),([6,31,wa,wc,wk,wb,wv,wg],[])]
def b69 : List Row := [([6,31,wa,wc,wk,wd,wu,wm],[hd,ha]),([6,31,wa,wc,wk,wd,wf,wm],[hd,ha]),([6,31,wa,wc,wk,wd,ws,wm],[hd,ha]),([6,31,wa,wc,wk,wd,wi,wm],[hd,ha]),([6,31,wa,wc,wk,wd,wq,wm],[hd,ha]),([6,31,wa,wc,wk,wf,wm,wg],[hb]),([6,31,wa,wc,w1a,wb,wj,wg],[]),([6,31,wa,wc,w1R,wb,wf,wg],[]),([6,31,wa,wc,w1R,wd,wf,wm],[ha]),([6,31,wa,wc,w1W,wb,wj,wg],[]),([6,31,wa,wc,66528,wd,wf,wm],[]),([6,31,wa,wc,67586,wd,wj,we],[]),([6,31,wa,wc,wb,wb,wj,wg],[]),([6,31,wa,wc,wb,w1o,wj,wg],[]),([6,31,wa,wc,wb,wl,wd,wC],[]),([6,31,wa,wc,wb,wl,wj,wg],[]),([6,31,wa,wc,wb,wY,wj,wg],[]),([6,31,wa,wc,wb,wM,wj,wg],[]),([6,31,wa,wc,wb,131072,wj,wg],[hb]),([6,31,wa,wc,wb,135296,wj,we],[]),([6,31,wa,wc,wb,wd,wZ,we],[]),([6,31,wa,wc,wb,wd,wZ,wg],[]),([6,31,wa,wc,wb,wd,wF,we],[]),([6,31,wa,wc,wb,wd,wF,wg],[]),([6,31,wa,wc,wb,wd,wF,wL],[]),([6,31,wa,wc,wb,wd,263144,we],[]),([6,31,wa,wc,wb,wd,wD,we],[]),([6,31,wa,wc,wb,wd,wD,w1w],[]),([6,31,wa,wc,wb,wd,wD,wm],[]),([6,31,wa,wc,wb,wd,wD,wg],[]),([6,31,wa,wc,wb,wd,270760,we],[]),([6,31,wa,wc,wb,wd,270792,we],[]),([6,31,wa,wc,wb,wd,271272,we],[]),([6,31,wa,wc,wb,wd,271304,we],[]),([6,31,wa,wc,wb,wd,271328,we],[]),([6,31,wa,wc,wb,wd,wj,wC],[]),([6,31,wa,wc,wb,wd,wj,884736],[]),([6,31,wa,wc,wb,wd,wj,950272],[])]
def t66 : BT := .nd (blockTree b68) [6,31,wa,wc,wk,wl,wf,wg] (blockTree b69)
def b70 : List Row := [([6,31,wa,wc,wb,wd,wj,w1y],[]),([6,31,wa,wc,wb,wd,wj,w2z],[]),([6,31,wa,wc,wb,wd,wj,w1w],[]),([6,31,wa,wc,wb,wd,wj,w1M],[]),([6,31,wa,wc,wb,wd,wj,w2a],[]),([6,31,wa,wc,wb,wd,wj,1019904],[]),([6,31,wa,wc,wb,wd,wj,wg],[]),([6,31,wa,wc,wb,wd,271337,we],[]),([6,31,wa,wc,wb,wd,w1P,we],[]),([6,31,wa,wc,wb,wd,272360,we],[]),([6,31,wa,wc,wb,wd,273384,we],[]),([6,31,wa,wc,wb,wd,w1H,we],[]),([6,31,wa,wc,wb,wd,275432,we],[]),([6,31,wa,wc,wb,wd,wG,we],[]),([6,31,wa,wc,wb,wd,w1Q,we],[]),([6,31,wa,wc,wb,wd,wr,we],[]),([6,31,wa,wc,wb,wd,wr,wg],[]),([6,31,wa,wc,wb,wd,wC,w1L],[]),([6,31,wa,wc,wb,wd,wC,wv],[]),([6,31,wa,wc,wb,wd,w1L,we],[]),([6,31,wa,wc,wb,wd,wN,we],[]),([6,31,wa,wc,wb,wd,304104,we],[]),([6,31,wa,wc,wb,wd,w1Y,we],[]),([6,31,wa,wc,wb,wd,wv,we],[]),([6,31,wa,wc,wb,wd,wv,wg],[]),([6,31,wa,wc,wb,wd,w2m,we],[]),([6,31,wa,wc,wb,135301,wj,we],[]),([6,31,wa,wc,wb,wT,wj,we],[]),([6,31,wa,wc,wb,wo,wF,we],[]),([6,31,wa,wc,wb,wo,wj,wg],[]),([6,31,wa,wc,wb,w1v,wj,wg],[]),([6,31,wa,wc,wb,w1J,wj,we],[]),([6,31,wa,wc,wb,w1V,wj,we],[]),([6,31,wa,wc,wb,wX,wj,wg],[]),([6,31,wa,wc,wb,w2j,wj,we],[]),([6,31,wa,wc,wb,wQ,wD,we],[]),([6,31,wa,wc,wb,wQ,wj,wg],[]),([6,31,wa,wc,wb,200836,wj,we],[])]
def b71 : List Row := [([6,31,wa,wc,wb,wJ,wj,wg],[]),([6,31,wa,wc,wb,wu,wF,wg],[]),([6,31,wa,wc,wb,wu,wj,wg],[]),([6,31,wa,wc,wb,wZ,wf,wg],[]),([6,31,wa,wc,wb,wZ,wj,wg],[]),([6,31,wa,wc,wb,wZ,we,wg],[]),([6,31,wa,wc,wb,wZ,wg],[]),([6,31,wa,wc,wb,wF,wf,wg],[]),([6,31,wa,wc,wb,wF,w1e,we],[]),([6,31,wa,wc,wb,wF,we,wg],[]),([6,31,wa,wc,wb,wF,wg],[]),([6,31,wa,wc,wb,wf,wD,wg],[]),([6,31,wa,wc,wb,wf,wj,wg],[]),([6,31,wa,wc,wb,wf,wr,wg],[]),([6,31,wa,wc,wb,wf,wv,wg],[]),([6,31,wa,wc,wb,ws,wj,wg],[]),([6,31,wa,wc,wb,wD,we,wg],[]),([6,31,wa,wc,wb,wD,wg],[]),([6,31,wa,wc,wb,wj,wj,wg],[]),([6,31,wa,wc,wb,wj,w2e,wg],[]),([6,31,wa,wc,wb,wj,wi,wg],[]),([6,31,wa,wc,wb,wj,wr,wg],[]),([6,31,wa,wc,wb,wj,wq,wg],[]),([6,31,wa,wc,wb,wj,wv,wg],[]),([6,31,wa,wc,wb,wj,w1G,wg],[]),([6,31,wa,wc,wb,wj,w2b,wg],[]),([6,31,wa,wc,wb,wj,w1e,we],[]),([6,31,wa,wc,wb,wj,w2f,wg],[]),([6,31,wa,wc,wb,wj,406508,wg],[]),([6,31,wa,wc,wb,wj,w1S,wg],[]),([6,31,wa,wc,wb,wj,wV,wg],[]),([6,31,wa,wc,wb,wj,wW,wg],[]),([6,31,wa,wc,wb,wj,w1u,wg],[]),([6,31,wa,wc,wb,wj,w1c,wg],[]),([6,31,wa,wc,wb,wj,we,wg],[]),([6,31,wa,wc,wb,wj,wS,wg],[]),([6,31,wa,wc,wb,wj,w1m,wg],[]),([6,31,wa,wc,wb,wj,w1h,wg],[])]
def t67 : BT := .nd (blockTree b70) [6,31,wa,wc,wb,wJ,wD,we] (blockTree b71)
def t68 : BT := .nd t66 [6,31,wa,wc,wb,wd,wj,we] t67
def t69 : BT := .nd t65 [6,31,wa,ww,wc,wd,wu,wm] t68
def b72 : List Row := [([6,31,wa,wc,wb,wj,wm,wg],[]),([6,31,wa,wc,wb,wj,wg],[]),([6,31,wa,wc,wb,wj,wg,wg],[]),([6,31,wa,wc,wb,wj,wg,w2o],[]),([6,31,wa,wc,wb,wj,wg,w2v],[]),([6,31,wa,wc,wb,wj,wg,w1D],[]),([6,31,wa,wc,wb,wj,wg,wK],[]),([6,31,wa,wc,wb,wj,wg,w1g],[]),([6,31,wa,wc,wb,wj,wg,w2d],[]),([6,31,wa,wc,wb,wj,wg,1028492],[]),([6,31,wa,wc,wb,wj,wg,1029100],[]),([6,31,wa,wc,wb,wj,wg,wL],[]),([6,31,wa,wc,wb,wj,wg,wR],[]),([6,31,wa,wc,wb,wj,wg,w2w],[]),([6,31,wa,wc,wb,wj,wg,w1F],[]),([6,31,wa,wc,wb,wi,wr,wg],[]),([6,31,wa,wc,wb,wr,we,wg],[]),([6,31,wa,wc,wb,wr,wg],[]),([6,31,wa,wc,wb,wq,wv,wg],[]),([6,31,wa,wc,wb,wv,we,wg],[]),([6,31,wa,wc,wb,wv,wg],[h1L]),([6,31,wa,wc,wb,w1S,wg],[hf]),([6,31,wa,wc,67682,wd,wj,we],[]),([6,31,wa,wc,wB,wd,wu,we],[ha]),([6,31,wa,wc,wB,wd,wf,we],[ha]),([6,31,wa,wc,wB,wd,wf,w1w],[ha]),([6,31,wa,wc,wB,wd,wf,wm],[ha]),([6,31,wa,wc,wB,wd,wf,w1T],[ha]),([6,31,wa,wc,wB,wd,wf,wg],[]),([6,31,wa,wc,wB,wd,ws,we],[ha]),([6,31,wa,wc,wB,wd,wD,we],[ha]),([6,31,wa,wc,wB,wd,wj,we],[]),([6,31,wa,wc,wB,wd,wi,we],[ha]),([6,31,wa,wc,wB,wd,wq,we],[ha]),([6,31,wa,wc,wB,wo,wf,we],[]),([6,31,wa,wc,wB,wQ,wf,we],[]),([6,31,wa,wc,67810,wd,wf,we],[ha]),([6,31,wa,wc,67906,wd,wj,we],[]),([6,31,wa,wc,68034,wd,wf,we],[])]
def b73 : List Row := [([6,31,wa,wc,68546,wd,wf,we],[]),([6,31,wa,wc,wl,135296,wf,we],[]),([6,31,wa,wc,wl,wd,wu,we],[ha]),([6,31,wa,wc,wl,wd,wu,wm],[ha]),([6,31,wa,wc,wl,wd,wu,wg],[hb]),([6,31,wa,wc,wl,wd,wu,w1g],[]),([6,31,wa,wc,wl,wd,wu,wL],[ha]),([6,31,wa,wc,wl,wd,262152,we],[ha]),([6,31,wa,wc,wl,wd,w1B,we],[ha]),([6,31,wa,wc,wl,wd,262400,we],[hb]),([6,31,wa,wc,wl,wd,262408,we],[]),([6,31,wa,wc,wl,wd,wF,we],[hb]),([6,31,wa,wc,wl,wd,270336,we],[ha]),([6,31,wa,wc,wl,wd,270344,we],[ha]),([6,31,wa,wc,wl,wd,270592,we],[hb]),([6,31,wa,wc,wl,wd,wf,wC],[]),([6,31,wa,wc,wl,wd,wf,884736],[]),([6,31,wa,wc,wl,wd,wf,950272],[hb]),([6,31,wa,wc,wl,wd,wf,we],[]),([6,31,wa,wc,wl,wd,wf,w1y],[ha]),([6,31,wa,wc,wl,wd,wf,w2z],[]),([6,31,wa,wc,wl,wd,wf,1015872],[hb]),([6,31,wa,wc,wl,wd,wf,w1w],[hb]),([6,31,wa,wc,wl,wd,wf,w1M],[]),([6,31,wa,wc,wl,wd,wf,w2a],[]),([6,31,wa,wc,wl,wd,wf,wm],[ha]),([6,31,wa,wc,wl,wd,wf,1019904],[hb]),([6,31,wa,wc,wl,wd,wf,wg],[hb]),([6,31,wa,wc,wl,wd,wf,wK],[]),([6,31,wa,wc,wl,wd,270601,we],[]),([6,31,wa,wc,wl,wd,w1s,we],[]),([6,31,wa,wc,wl,wd,270604,we],[]),([6,31,wa,wc,wl,wd,ws,we],[]),([6,31,wa,wc,wl,wd,ws,wm],[ha]),([6,31,wa,wc,wl,wd,270632,we],[hb]),([6,31,wa,wc,wl,wd,270664,we],[hb]),([6,31,wa,wc,wl,wd,wD,we],[hb]),([6,31,wa,wc,wl,wd,wj,we],[hb])]
def t70 : BT := .nd (blockTree b72) [6,31,wa,wc,68322,wd,wf,we] (blockTree b73)
def b74 : List Row := [([6,31,wa,wc,wl,wd,w2e,we],[]),([6,31,wa,wc,wl,wd,271624,we],[]),([6,31,wa,wc,wl,wd,272648,we],[]),([6,31,wa,wc,wl,wd,274696,we],[hb]),([6,31,wa,wc,wl,wd,wy,we],[ha]),([6,31,wa,wc,wl,wd,wi,we],[]),([6,31,wa,wc,wl,wd,wi,wm],[ha]),([6,31,wa,wc,wl,wd,wi,wg],[hb]),([6,31,wa,wc,wl,wd,wP,we],[]),([6,31,wa,wc,wl,wd,wr,we],[hb]),([6,31,wa,wc,wl,wd,w2u,we],[]),([6,31,wa,wc,wl,wd,wC],[hi,hn,h1k]),([6,31,wa,wc,wl,wd,wC,wq],[]),([6,31,wa,wc,wl,wd,wC,we],[ha]),([6,31,wa,wc,wl,wd,wA,we],[]),([6,31,wa,wc,wl,wd,w2i,we],[]),([6,31,wa,wc,wl,wd,wq,we],[]),([6,31,wa,wc,wl,wd,wq,wm],[ha]),([6,31,wa,wc,wl,wd,wq,wg],[hb]),([6,31,wa,wc,wl,wd,w1d,we],[]),([6,31,wa,wc,wl,wd,wv,we],[hb]),([6,31,wa,wc,wl,wd,w1A,we],[]),([6,31,wa,wc,wl,135301,wf,we],[]),([6,31,wa,wc,wl,wT,wf,we],[ha]),([6,31,wa,wc,wl,135308,wf,we],[]),([6,31,wa,wc,wl,wo,wu,we],[]),([6,31,wa,wc,wl,wo,wf,we],[]),([6,31,wa,wc,wl,wo,wf,wm],[]),([6,31,wa,wc,wl,wo,wf,wg],[hb]),([6,31,wa,wc,wl,wo,ws,we],[]),([6,31,wa,wc,wl,wo,wj,we],[hb]),([6,31,wa,wc,wl,wo,wi,we],[]),([6,31,wa,wc,wl,wo,wq,we],[]),([6,31,wa,wc,wl,w1v,wf,wg],[]),([6,31,wa,wc,wl,w1J,wf,we],[]),([6,31,wa,wc,wl,w1V,wf,we],[]),([6,31,wa,wc,wl,wX,wf,wg],[]),([6,31,wa,wc,wl,w2j,wf,we],[])]
def b75 : List Row := [([6,31,wa,wc,wl,wu,w1e,we],[]),([6,31,wa,wc,wl,wf,wj,wg],[]),([6,31,wa,wc,wl,wf,w1e,we],[]),([6,31,wa,wc,wl,wf,w2f,wg],[]),([6,31,wa,wc,wl,wf,w1u,wg],[]),([6,31,wa,wc,wl,wj,we,wg],[]),([6,31,wa,wc,wl,wj,wg],[]),([6,31,wa,wc,w1E,wd,wj,we],[]),([6,31,wa,wc,69602,wd,wf,we],[hb]),([6,31,wa,wc,71746,wd,wj,we],[]),([6,31,wa,wc,w1O,wd,wf,we],[hb,ha]),([6,31,wa,wc,72674,wd,wf,we],[hb]),([6,31,wa,wc,w1C,wd,wf,wm],[hb,ha]),([6,31,wa,wc,w2t,wd,wj,we],[]),([6,31,wa,wc,101346,wd,wf,we],[hb]),([6,31,wa,wc,wU,wd,wf,wm],[ha]),([6,31,wa,wc,wd,198722,wj,we],[]),([6,31,wa,wc,wd,wu,wF,wm],[hb]),([6,31,wa,wc,wd,wu,wj,wm],[hb]),([6,31,wa,wc,wd,wu,w2h,we],[hc,hb]),([6,31,wa,wc,wd,wF,wf,wm],[ha]),([6,31,wa,wc,wd,wF,w1q,we],[hc]),([6,31,wa,wc,wd,wF,w2h,we],[hc]),([6,31,wa,wc,wd,wF,we,wm],[]),([6,31,wa,wc,wd,wf,wD,wm],[hb]),([6,31,wa,wc,wd,wf,wj,wm],[hb]),([6,31,wa,wc,wd,wf,wr,wm],[hb]),([6,31,wa,wc,wd,wf,wv,wm],[hb]),([6,31,wa,wc,wd,wf,w2h,we],[hc]),([6,31,wa,wc,wd,wf,w2b,wm],[hb]),([6,31,wa,wc,wd,wf,913403,wm],[hb]),([6,31,wa,wc,wd,ws,wj,wm],[hb]),([6,31,wa,wc,wd,wD,we,wm],[]),([6,31,wa,wc,wd,wD,wm],[hi]),([6,31,wa,wc,wd,wj,wi,wm],[ha]),([6,31,wa,wc,wd,wj,wq,wm],[ha]),([6,31,wa,wc,wd,wj,w1q,we],[]),([6,31,wa,wc,wd,wj,w2f,wm],[])]
def t71 : BT := .nd (blockTree b74) [6,31,wa,wc,wl,wQ,wf,wg] (blockTree b75)
def t72 : BT := .nd t70 [6,31,wa,wc,wl,wd,wj,wg] t71
def b76 : List Row := [([6,31,wa,wc,wd,wj,we,wm],[]),([6,31,wa,wc,wd,wj,we,w2y],[]),([6,31,wa,wc,wd,wj,wS,wm],[]),([6,31,wa,wc,wd,wj,wO,wm],[]),([6,31,wa,wc,wd,wj,wm,wg],[]),([6,31,wa,wc,wd,wj,wm,w1g],[]),([6,31,wa,wc,wd,wj,wm,wL],[]),([6,31,wa,wc,wd,wj,wm,wR],[]),([6,31,wa,wc,wd,wi,wr,wm],[hb]),([6,31,wa,wc,wd,wr,we,wm],[]),([6,31,wa,wc,wd,wq,wv,wm],[hb]),([6,31,wa,wc,wd,wv,we,wm],[]),([6,31,wa,wc,wf,wj,wm,wg],[]),([6,31,wa,wc,wj,w1u,wg],[]),([6,31,wa,wc,wj,we,wm,wg],[]),([6,31,wa,wc,wj,wm,wg],[]),([6,31,wa,wE,wb,wd,wj,we],[]),([6,31,wa,wE,wl,wd,wf,we],[]),([6,31,wa,33829,wb,wd,wj,we],[]),([6,31,wa,33829,wl,wd,wf,we],[]),([6,31,wa,33833,wb,wd,wj,we],[]),([6,31,wa,33833,wl,wd,wf,we],[]),([6,31,wa,wn,wk,wb,wf,wg],[]),([6,31,wa,wn,wk,wd,wf,wm],[hd,ha]),([6,31,wa,wn,wb,wd,wF,we],[]),([6,31,wa,wn,wb,wd,wD,we],[]),([6,31,wa,wn,wb,wd,wj,we],[]),([6,31,wa,wn,wb,wd,wr,we],[]),([6,31,wa,wn,wb,wd,wv,we],[]),([6,31,wa,wn,wb,wj,we,wg],[]),([6,31,wa,wn,wb,wj,wg],[hf]),([6,31,wa,wn,wB,wd,wf,we],[]),([6,31,wa,wn,wl,wd,wu,we],[]),([6,31,wa,wn,wl,wd,wf,we],[]),([6,31,wa,wn,wl,wd,wf,wm],[]),([6,31,wa,wn,wl,wd,ws,we],[]),([6,31,wa,wn,wl,wd,wj,we],[]),([6,31,wa,wn,wl,wd,wi,we],[])]
def b77 : List Row := [([6,31,wa,wn,wl,wd,w1d,we],[]),([6,31,wa,wn,wl,wo,wf,we],[]),([6,31,wa,wn,wd,wf,wj,wm],[]),([6,31,wa,wn,wd,wj,we,wm],[]),([6,31,wa,33889,wb,wd,wj,we],[]),([6,31,wa,33889,wl,wd,wf,we],[hb]),([6,31,wa,wz,wb,wd,wu,we],[ha]),([6,31,wa,wz,wb,wd,wf,we],[ha]),([6,31,wa,wz,wb,wd,wf,w1w],[hb,ha]),([6,31,wa,wz,wb,wd,wf,wm],[ha]),([6,31,wa,wz,wb,wd,wf,wg],[hb]),([6,31,wa,wz,wb,wd,ws,we],[ha]),([6,31,wa,wz,wb,wd,wD,we],[hb,ha]),([6,31,wa,wz,wb,wd,wj,we],[hb]),([6,31,wa,wz,wb,wd,wi,we],[ha]),([6,31,wa,wz,wb,wd,wq,we],[ha]),([6,31,wa,wz,wb,wd,w1Y,we],[ha]),([6,31,wa,wz,wb,wJ,wf,we],[ha]),([6,31,wa,wz,wb,wf,we,wg],[hb]),([6,31,wa,wz,wb,wf,wg],[hp,hi]),([6,31,wa,wz,wB,wd,wf,we],[hb,ha]),([6,31,wa,wz,wl,wd,wf,we],[hb]),([6,31,wa,wz,wd,wf,we,wm],[hb]),([6,31,wa,wz,wd,wf,wm],[hp,hb,hi]),([6,31,wa,34017,wb,wd,wf,we],[ha]),([6,31,wa,34081,wb,wd,wj,we],[]),([6,31,wa,34081,wl,wd,wf,we],[hb]),([6,31,wa,34209,wb,wd,wf,we],[ha]),([6,31,wa,34529,wb,wd,wf,we],[ha]),([6,31,wa,34721,wb,wd,wf,we],[ha]),([6,31,wa,34784,wb,wd,wf,we],[hb,ha]),([6,31,wa,wk,wk,wb,wf,wg],[]),([6,31,wa,wk,34815,wb,wf,wg],[]),([6,31,wa,wk,w1a,wb,wf,wg],[hc]),([6,31,wa,wk,w1a,wd,wf,wm],[hc,ha]),([6,31,wa,wk,w1R,wb,wf,wg],[]),([6,31,wa,wk,w1W,wb,wf,wg],[]),([6,31,wa,wk,67586,wd,wf,we],[ha])]
def t73 : BT := .nd (blockTree b76) [6,31,wa,wn,wl,wd,wq,we] (blockTree b77)
def b78 : List Row := [([6,31,wa,wk,wb,w1o,wf,wg],[]),([6,31,wa,wk,wb,wl,wf,wg],[]),([6,31,wa,wk,wb,wY,wf,wg],[]),([6,31,wa,wk,wb,wM,wf,wg],[]),([6,31,wa,wk,wb,wU,wf,wg],[]),([6,31,wa,wk,wb,131072,wf,wg],[hb]),([6,31,wa,wk,wb,135296,wf,we],[ha]),([6,31,wa,wk,wb,wd,wu,we],[ha]),([6,31,wa,wk,wb,wd,wu,wg],[hb]),([6,31,wa,wk,wb,wd,wu,wL],[ha]),([6,31,wa,wk,wb,wd,262152,we],[ha]),([6,31,wa,wk,wb,wd,w1B,we],[ha]),([6,31,wa,wk,wb,wd,262400,we],[ha]),([6,31,wa,wk,wb,wd,262408,we],[ha]),([6,31,wa,wk,wb,wd,wF,we],[hb]),([6,31,wa,wk,wb,wd,270336,we],[ha]),([6,31,wa,wk,wb,wd,270344,we],[ha]),([6,31,wa,wk,wb,wd,270592,we],[ha]),([6,31,wa,wk,wb,wd,wf,wC],[ha]),([6,31,wa,wk,wb,wd,wf,884736],[ha]),([6,31,wa,wk,wb,wd,wf,950272],[ha]),([6,31,wa,wk,wb,wd,wf,we],[ha]),([6,31,wa,wk,wb,wd,wf,w1y],[ha]),([6,31,wa,wk,wb,wd,wf,w2z],[]),([6,31,wa,wk,wb,wd,wf,w1w],[hb,ha]),([6,31,wa,wk,wb,wd,wf,w1M],[ha]),([6,31,wa,wk,wb,wd,wf,w2a],[ha]),([6,31,wa,wk,wb,wd,wf,1019904],[ha]),([6,31,wa,wk,wb,wd,wf,wg],[hb]),([6,31,wa,wk,wb,wd,270601,we],[ha]),([6,31,wa,wk,wb,wd,w1s,we],[ha]),([6,31,wa,wk,wb,wd,270604,we],[ha]),([6,31,wa,wk,wb,wd,ws,we],[ha]),([6,31,wa,wk,wb,wd,270632,we],[ha]),([6,31,wa,wk,wb,wd,270664,we],[]),([6,31,wa,wk,wb,wd,wD,we],[hb,ha]),([6,31,wa,wk,wb,wd,wj,we],[hb]),([6,31,wa,wk,wb,wd,wj,wg],[hb])]
def b79 : List Row := [([6,31,wa,wk,wb,wd,271624,we],[ha]),([6,31,wa,wk,wb,wd,272648,we],[ha]),([6,31,wa,wk,wb,wd,274696,we],[ha]),([6,31,wa,wk,wb,wd,wy,we],[ha]),([6,31,wa,wk,wb,wd,wi,we],[ha]),([6,31,wa,wk,wb,wd,wi,wg],[hb]),([6,31,wa,wk,wb,wd,wP,we],[ha]),([6,31,wa,wk,wb,wd,wr,we],[hb]),([6,31,wa,wk,wb,wd,w2u,we],[]),([6,31,wa,wk,wb,wd,wC],[hi,hn]),([6,31,wa,wk,wb,wd,wC,wq],[he]),([6,31,wa,wk,wb,wd,wC,wv],[]),([6,31,wa,wk,wb,wd,wC,we],[ha]),([6,31,wa,wk,wb,wd,wA,we],[ha]),([6,31,wa,wk,wb,wd,wN,we],[]),([6,31,wa,wk,wb,wd,w2i,we],[ha]),([6,31,wa,wk,wb,wd,wq,we],[ha]),([6,31,wa,wk,wb,wd,wq,wm],[ha]),([6,31,wa,wk,wb,wd,wq,wg],[hb]),([6,31,wa,wk,wb,wd,w1d,we],[ha]),([6,31,wa,wk,wb,wd,wv,we],[]),([6,31,wa,wk,wb,wd,wv,wg],[hb]),([6,31,wa,wk,wb,wd,305151,we],[]),([6,31,wa,wk,wb,wd,w1A,we],[ha]),([6,31,wa,wk,wb,wd,w2m,we],[]),([6,31,wa,wk,wb,wT,wf,we],[ha]),([6,31,wa,wk,wb,135308,wf,we],[ha]),([6,31,wa,wk,wb,wo,wf,wg],[hb]),([6,31,wa,wk,wb,wo,wj,we],[hb]),([6,31,wa,wk,wb,w1v,wf,wg],[]),([6,31,wa,wk,wb,w1J,wf,we],[ha]),([6,31,wa,wk,wb,w1V,wf,we],[ha]),([6,31,wa,wk,wb,wX,wf,wg],[hb]),([6,31,wa,wk,wb,w2j,wf,we],[ha]),([6,31,wa,wk,wb,wQ,wf,wg],[hb]),([6,31,wa,wk,wb,169957,wf,wg],[]),([6,31,wa,wk,wb,200836,wf,we],[ha]),([6,31,wa,wk,wb,wJ,wf,wg],[])]
def t74 : BT := .nd (blockTree b78) [6,31,wa,wk,wb,wd,w2e,we] (blockTree b79)
def t75 : BT := .nd t73 [6,31,wa,wk,wb,wb,wf,wg] t74
def t76 : BT := .nd t72 [6,31,wa,wc,wd,wj,w1u,wm] t75
def t77 : BT := .nd t69 [6,31,wa,wc,wb,wj,wO,wg] t76
def b80 : List Row := [([6,31,wa,wk,wb,wu,w1e,we],[hb]),([6,31,wa,wk,wb,wu,we,wg],[hb]),([6,31,wa,wk,wb,wu,wg],[hi]),([6,31,wa,wk,wb,wf,wf,wg],[hb]),([6,31,wa,wk,wb,wf,ws,wg],[ha]),([6,31,wa,wk,wb,wf,wj,wg],[hb]),([6,31,wa,wk,wb,wf,wi,wg],[hb,ha]),([6,31,wa,wk,wb,wf,wq,wg],[hb,ha]),([6,31,wa,wk,wb,wf,wv,wg],[hb]),([6,31,wa,wk,wb,wf,w1G,wg],[hb]),([6,31,wa,wk,wb,wf,w1e,we],[hb]),([6,31,wa,wk,wb,wf,w2f,wg],[ha]),([6,31,wa,wk,wb,wf,wV,wg],[]),([6,31,wa,wk,wb,wf,wW,wg],[hb]),([6,31,wa,wk,wb,wf,w1u,wg],[ha]),([6,31,wa,wk,wb,wf,w2x,wg],[]),([6,31,wa,wk,wb,wf,w1c,wg],[]),([6,31,wa,wk,wb,wf,we,wg],[hb]),([6,31,wa,wk,wb,wf,wS,wg],[]),([6,31,wa,wk,wb,wf,w1m,wg],[hb]),([6,31,wa,wk,wb,wf,w1h,wg],[]),([6,31,wa,wk,wb,wf,wO,wg],[hb]),([6,31,wa,wk,wb,wf,1017825,wg],[hb]),([6,31,wa,wk,wb,wf,wm,wg],[hb]),([6,31,wa,wk,wb,wf,wg],[hi]),([6,31,wa,wk,wb,wf,wg,wg],[]),([6,31,wa,wk,wb,wf,wg,w2o],[]),([6,31,wa,wk,wb,wf,wg,w2v],[]),([6,31,wa,wk,wb,wf,wg,w1D],[]),([6,31,wa,wk,wb,wf,wg,1021925],[]),([6,31,wa,wk,wb,wf,wg,wK],[]),([6,31,wa,wk,wb,wf,wg,w1g],[hb]),([6,31,wa,wk,wb,wf,wg,1028492],[]),([6,31,wa,wk,wb,wf,wg,wL],[hb]),([6,31,wa,wk,wb,wf,wg,wR],[]),([6,31,wa,wk,wb,wf,wg,w2w],[]),([6,31,wa,wk,wb,wf,wg,w1F],[hb]),([6,31,wa,wk,wb,ws,we,wg],[hb]),([6,31,wa,wk,wb,ws,wg],[hx,hf,(1024,333379)])]
def b81 : List Row := [([6,31,wa,wk,wb,wj,wg],[]),([6,31,wa,wk,wb,wi,we,wg],[hb]),([6,31,wa,wk,wb,wi,wg],[hi]),([6,31,wa,wk,wb,wq,we,wg],[hb]),([6,31,wa,wk,wb,wq,wg],[hi]),([6,31,wa,wk,wb,wv,we,wg],[]),([6,31,wa,wk,wb,wv,wg],[hh,(1024,245793)]),([6,31,wa,wk,wb,wV,wg],[h1j,(1024,235090)]),([6,31,wa,wk,67682,wd,wf,we],[ha]),([6,31,wa,wk,wB,wd,wf,we],[hb,ha]),([6,31,wa,wk,67906,wd,wf,we],[]),([6,31,wa,wk,wl,wd,wu,we],[hb,ha]),([6,31,wa,wk,wl,wd,wf,we],[hb]),([6,31,wa,wk,wl,wd,wf,wg],[hb]),([6,31,wa,wk,wl,wd,ws,we],[hb]),([6,31,wa,wk,wl,wd,wj,we],[hb]),([6,31,wa,wk,wl,wd,wi,we],[hb]),([6,31,wa,wk,wl,wd,wq,we],[hb]),([6,31,wa,wk,wl,wd,wv,we],[hb]),([6,31,wa,wk,wl,wo,wf,we],[hb,ha]),([6,31,wa,wk,wl,wf,we,wg],[]),([6,31,wa,wk,wl,wf,wg],[(1024,37193)]),([6,31,wa,wk,w1E,wd,wf,we],[ha]),([6,31,wa,wk,71746,wd,wf,we],[ha]),([6,31,wa,wk,w2t,wd,wf,we],[ha]),([6,31,wa,wk,wd,wQ,wf,wm],[ha]),([6,31,wa,wk,wd,198722,wf,we],[ha]),([6,31,wa,wk,wd,wu,w1q,we],[hb]),([6,31,wa,wk,wd,wu,we,wm],[hb]),([6,31,wa,wk,wd,wf,wq,wm],[hb,ha]),([6,31,wa,wk,wd,wf,w1q,we],[hb]),([6,31,wa,wk,wd,wf,w1u,wm],[hb]),([6,31,wa,wk,wd,wf,we,wm],[hb]),([6,31,wa,wk,wd,wf,we,w2y],[]),([6,31,wa,wk,wd,wf,wS,wm],[hb]),([6,31,wa,wk,wd,wf,wO,wm],[hb]),([6,31,wa,wk,wd,wf,wm,wg],[hb]),([6,31,wa,wk,wd,wf,wm,w1g],[hb])]
def t78 : BT := .nd (blockTree b80) [6,31,wa,wk,wb,wj,we,wg] (blockTree b81)
def b82 : List Row := [([6,31,wa,wk,wd,wf,wm,wR],[hb]),([6,31,wa,wk,wd,ws,we,wm],[hb,ha]),([6,31,wa,wk,wd,wj,we,wm],[]),([6,31,wa,wk,wd,wi,we,wm],[hb]),([6,31,wa,wk,wd,wq,we,wm],[hb]),([6,31,wa,wk,wd,wq,wm],[hb,hi]),([6,31,wa,wk,wd,wv,we,wm],[]),([6,31,wa,wk,wf,w1u,wg],[]),([6,31,wa,wk,wf,we,wm,wg],[hc]),([6,31,wa,wk,wf,wm,wg],[hc,hq]),([6,31,wa,w1Z,wb,wd,wf,we],[ha]),([6,31,wa,34793,wb,wd,wf,we],[ha]),([6,31,wa,34815,wb,wd,wj,we],[]),([6,31,wa,34815,wb,wd,wv,we],[]),([6,31,wa,34815,wl,wd,wf,we],[]),([6,31,wa,w1x,wb,wd,wj,we],[]),([6,31,wa,w1x,wl,wd,wf,we],[]),([6,31,wa,36833,wb,wd,wf,we],[]),([6,31,wa,37921,wb,wd,wj,we],[hd]),([6,31,wa,37921,wl,wd,wf,we],[hb]),([6,31,wa,w1p,wb,wd,wf,we],[ha]),([6,31,wa,38881,wb,wd,wf,we],[ha]),([6,31,wa,wb,wl,wd,wA,we],[]),([6,31,wa,wb,wM,wd,wv,we],[]),([6,31,wa,wb,wU,wd,wq,we],[]),([6,31,wa,wb,wU,wd,wv,we],[]),([6,31,wa,wb,wd,wQ,wv,we],[hb]),([6,31,wa,wb,wd,169957,wv,we],[]),([6,31,wa,wb,wd,wu,wN,we],[]),([6,31,wa,wb,wd,wF,wA,we],[ha]),([6,31,wa,wb,wd,wF,wN,we],[]),([6,31,wa,wb,wd,wf,wN,we],[]),([6,31,wa,wb,wd,wj,wA,we],[ha]),([6,31,wa,wb,wd,wA,wN,we],[]),([6,31,wa,wb,wd,wN,we],[hq]),([6,31,wa,wb,wd,wv,w1S,we],[]),([6,31,wa,wb,wd,wv,wV,we],[]),([6,31,wa,wb,wd,wv,we,wO],[])]
def b83 : List Row := [([6,31,wa,wb,wf,wv,wg],[h1c]),([6,31,wa,wb,wf,w2x,wg],[hf]),([6,31,wa,wb,wj,wv,wg],[h1c,hh]),([6,31,wa,wb,wj,w1c,wg],[hh]),([6,31,wa,wl,wM,wd,wq,we],[]),([6,31,wa,wl,wU,wd,wq,we],[]),([6,31,wa,wl,wd,wQ,wq,we],[hc]),([6,31,wa,wl,wd,wu,wA,we],[hb]),([6,31,wa,wl,wd,wf,wA,we],[]),([6,31,wa,wl,wd,wA],[h1k,hN]),([6,31,wa,wl,wd,wA,we],[hq]),([6,31,wa,wl,wd,wq,wV,we],[]),([6,31,wa,wl,wd,wq,we,wO],[]),([6,31,wa,wd,wj,wq,wm],[hb]),([6,31,wa,wd,wA,wm],[hc,h1B,hf]),([6,31,wt,wc,wb,wd,wj,we],[]),([6,31,wt,wc,wl,wd,wf,we],[]),([6,31,wt,wk,wb,wd,wf,we],[]),([6,31,31752,wc,wb,wd,wj,we],[]),([6,31,31752,wc,wl,wd,wf,we],[]),([6,31,31752,wk,wb,wd,wf,we],[]),([6,31,wp,ww,wc,wb,wf,wg],[]),([6,31,wp,ww,wc,wd,wf,wm],[hg,hb,ha]),([6,31,wp,wc,wb,wd,wr,we],[]),([6,31,wp,wc,wb,wj,wg],[hf]),([6,31,wp,wc,wl,wd,wi,we],[]),([6,31,wp,wk,wb,wd,wi,we],[]),([6,31,wp,wk,wb,wf,wg],[(1024,333379)]),([6,31,wH,wc,wb,wd,wu,we],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wf,we],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wf,w1w],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wf,wm],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wf,wg],[hb]),([6,31,wH,wc,wb,wd,ws,we],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wD,we],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wj,we],[hd,hb]),([6,31,wH,wc,wb,wd,wi,we],[hd,hb,ha]),([6,31,wH,wc,wb,wd,wG,we],[hd,hb,ha])]
def t79 : BT := .nd (blockTree b82) [6,31,wa,wb,wd,wv,we,1017825] (blockTree b83)
def t80 : BT := .nd t78 [6,31,wa,wk,wd,wf,wm,wL] t79
def b84 : List Row := [([6,31,wH,wc,wb,wo,wf,we],[hd,hb,ha]),([6,31,wH,wc,wb,w1v,wf,we],[hd,ha]),([6,31,wH,wc,wb,wQ,wf,we],[hd,hb,ha]),([6,31,wH,wc,wb,wJ,wf,we],[hd,ha]),([6,31,wH,wc,wb,wf,we,wg],[hd,hb]),([6,31,wH,wc,wb,wf,wg],[hT,hp,hi]),([6,31,wH,wc,wB,wd,wf,we],[hd,hb,ha]),([6,31,wH,wc,wl,wd,wf,we],[hb]),([6,31,wH,wc,wd,wf,we,wm],[hd,hb]),([6,31,wH,wc,wd,wf,wm],[hT,hd,hp,hb,hi]),([6,31,wH,wn,wb,wd,wf,we],[hd,hb,ha]),([6,31,wH,wz,wb,wd,wf,we],[hd,hb,ha]),([6,31,wH,wk,wb,wd,wf,we],[hb,ha]),([6,31,32000,wc,wb,wd,wj,we],[hd]),([6,31,32128,wc,wb,wd,wf,we],[hd,hb,ha]),([6,31,ww,wc,wb,wd,wu,wL],[hd,hb,ha]),([6,31,ww,wc,wb,wd,wy,we],[hd,hb,ha]),([6,31,ww,wc,wb,wd,wi,we],[hd,hb,ha]),([6,31,ww,wc,wb,wd,wi,wm],[hd,hb,ha]),([6,31,ww,wc,wb,wd,wi,wg],[hb]),([6,31,ww,wc,wb,wd,wP,we],[hd,hb,ha]),([6,31,ww,wc,wb,wo,wi,we],[hd,hb,ha]),([6,31,ww,wc,wb,wX,wf,wg],[hb]),([6,31,ww,wc,wb,wf,wi,wg],[hb,ha]),([6,31,ww,wc,wb,wf,wg,wL],[hd,hb]),([6,31,ww,wc,wb,wf,wg,wR],[]),([6,31,ww,wc,wb,wf,wg,w2w],[]),([6,31,ww,wc,wb,wi,we,wg],[hd,hb]),([6,31,ww,wc,wb,wi,wg],[hp,hi]),([6,31,ww,wc,wd,wX,wf,wm],[hd,ha]),([6,31,ww,wc,wd,wf,wi,wm],[hd,hb,ha]),([6,31,ww,wc,wd,wf,wm,wL],[hd,hb]),([6,31,ww,wc,wd,wf,wm,wR],[hd,hb]),([6,31,ww,wc,wd,wi,we,wm],[hd,hb]),([6,31,ww,wc,wd,wi,wm],[hd,hp,hb,hi]),([6,31,ww,wn,wb,wd,wi,we],[hd,hb,ha]),([6,31,33760,wc,wb,wd,wi,we],[]),([6,31,wc,wz,wb,wd,wi,we],[hg])]
def b85 : List Row := [([6,31,wc,wk,wb,wd,wi,we],[]),([6,31,wc,wk,wb,wd,wi,wm],[]),([6,31,wc,wk,wb,wd,wi,wg],[hg,hb,h1v]),([6,31,wc,wk,wb,wf,wi,wg],[hb]),([6,31,wc,wk,wb,wi,we,wg],[]),([6,31,wc,wk,wb,wi,wg],[hi,h1L]),([6,31,wc,wk,wd,wf,wi,wm],[hg,hb]),([6,31,wc,wk,wd,wi,we,wm],[hg]),([6,31,wc,wk,wd,wi,wm],[hg,hT,(117,0),hi,ht]),([6,31,wc,w1z,wb,wd,wj,we],[]),([6,31,wc,w1z,wl,wd,wf,we],[]),([6,31,wc,w1a,wl,wd,wi,we],[]),([6,31,wc,w1R,wb,wd,wi,we],[]),([6,31,wc,66528,wb,wd,wi,we],[]),([6,31,wc,wb,wB,wd,wi,we],[]),([6,31,wc,wb,wl,wd,wy,we],[]),([6,31,wc,wb,wl,wd,wi,we],[]),([6,31,wc,wb,wl,wd,wi,wm],[]),([6,31,wc,wb,wl,wd,wi,wg],[h1C]),([6,31,wc,wb,w1C,wd,wi,we],[]),([6,31,wc,wb,wU,wd,wi,we],[]),([6,31,wc,wb,wd,wX,wr,we],[hb]),([6,31,wc,wb,wd,wF,wy,we],[]),([6,31,wc,wb,wd,wF,wi,we],[]),([6,31,wc,wb,wd,wf,wG,we],[]),([6,31,wc,wb,wd,wD,wi,we],[]),([6,31,wc,wb,wd,wD,wG,we],[]),([6,31,wc,wb,wd,wj,wy,we],[]),([6,31,wc,wb,wd,wj,wi,we],[]),([6,31,wc,wb,wd,wj,wi,wm],[]),([6,31,wc,wb,wd,wj,wi,wg],[h1C]),([6,31,wc,wb,wd,wy,w1Q,we],[]),([6,31,wc,wb,wd,wi,wG,we],[hb]),([6,31,wc,wb,wd,wi,wr,we],[]),([6,31,wc,wb,wd,wi,wr,wm],[]),([6,31,wc,wb,wd,wi,wr,wg],[hb]),([6,31,wc,wb,wd,wi,wv,we],[]),([6,31,wc,wb,wd,wi,w2m,we],[])]
def t81 : BT := .nd (blockTree b84) [6,31,wc,wk,wb,wd,wy,we] (blockTree b85)
def b86 : List Row := [([6,31,wc,wb,wd,wi,360426,we],[]),([6,31,wc,wb,wd,wi,913403,we],[]),([6,31,wc,wb,wd,wP,wr,we],[]),([6,31,wc,wb,wd,wG,we],[hq,hi]),([6,31,wc,wb,wd,wr,425356,we],[ha]),([6,31,wc,wb,wd,wr,w1S,we],[]),([6,31,wc,wb,wd,wr,we,wL],[]),([6,31,wc,wb,wd,wr,we,wR],[]),([6,31,wc,wb,wd,wr,we,1047816],[]),([6,31,wc,wb,w1v,w1e,we],[]),([6,31,wc,wb,wf,wj,wi,wg],[]),([6,31,wc,wb,wf,wi,wr,wg],[]),([6,31,wc,wb,wj,wi,we,wg],[]),([6,31,wc,wb,wj,wi,wg],[]),([6,31,wc,wb,wj,wr,wg],[hh]),([6,31,wc,wb,wj,w1m,wg],[hh,hG]),([6,31,wc,wb,wj,w1h,wg],[hh]),([6,31,wc,wb,wj,wg,w2d],[hh,hG]),([6,31,wc,wb,wi,wr,we,wg],[]),([6,31,wc,wb,wi,wr,wg],[]),([6,31,wc,wb,wi,we,w2o],[(1024,35057),h1M]),([6,31,wc,wb,wi,wS,wg],[hf]),([6,31,wc,wb,wi,wg,wR],[hf]),([6,31,wc,wb,wP,we,wg],[(1024,36081)]),([6,31,wc,w1o,wl,wd,wi,we],[]),([6,31,wc,wB,wd,wf,wi,we],[hb]),([6,31,wc,wB,wd,wi,we],[hq,hi]),([6,31,wc,wl,wY,wd,wi,we],[ha]),([6,31,wc,wl,wM,wd,wi,we],[]),([6,31,wc,wl,wd,wX,wi,we],[hc,hb]),([6,31,wc,wl,wd,wJ,wi,we],[]),([6,31,wc,wl,wd,wu,wy,we],[hb]),([6,31,wc,wl,wd,wf,wy,we],[]),([6,31,wc,wl,wd,wf,wi,wm],[hb]),([6,31,wc,wl,wd,wy,we],[hq,hi]),([6,31,wc,wl,wd,wi,wV,we],[]),([6,31,wc,wl,wd,wi,we,wm],[]),([6,31,wc,wl,wd,wi,we,wL],[])]
def b87 : List Row := [([6,31,wc,wl,wd,wi,wm],[hq,(117,0),hi]),([6,31,wc,wd,wf,wj,wi,wm],[hc]),([6,31,wc,wd,wf,wi,wr,wm],[hc,hb]),([6,31,wc,wd,wj,wi,we,wm],[]),([6,31,wc,wd,wj,wi,wm],[(118,0),hi]),([6,31,wc,wd,wy,wm],[h1B,hf]),([6,31,wc,wd,wi,wr,we,wm],[hc]),([6,31,wc,wd,wi,wr,wm],[hc,hq,ht]),([6,31,wc,wd,wi,wS,wm],[hc,ht]),([6,31,wc,wd,wi,wm],[ht,hf]),([6,31,wc,wd,wi,wm,1017951],[hc,ht]),([6,31,wc,wd,wi,wm,wR],[h1q,ht]),([6,31,wc,wd,wP,we,wm],[hb,h1B]),([6,31,wc,wd,wP,wm],[hi,h1B,hC,(1024,246820)]),([6,31,wc,wd,754423,wm],[ht,hf]),([6,31,wc,wo,wi,we,wm],[(1024,35058),h1M]),([6,31,wc,wi,wW,wm],[ht,hf]),([6,31,wc,wi,wm,wg],[h1Q,hf]),([6,31,wn,wk,wb,wd,wi,we],[]),([6,31,wn,wb,wi,we,wg],[h1W,h1M]),([6,31,wn,wd,wi,we,wm],[hL,h1M]),([6,31,wn,wd,wi,wm],[hL,hC,h1L,h1D]),([6,31,wz,wb,wd,wf,wi,we],[hb]),([6,31,wz,wb,wd,wi,we],[hT,hq,hi]),([6,31,wk,w1z,wb,wd,wf,we],[ha]),([6,31,wk,w1a,wb,wd,wi,we],[hd]),([6,31,wk,wb,wY,wd,wi,we],[ha]),([6,31,wk,wb,wM,wd,wi,we],[]),([6,31,wk,wb,wd,wX,wi,we],[hc,hb]),([6,31,wk,wb,wd,wQ,wi,we],[hb]),([6,31,wk,wb,wd,wu,wy,we],[hb]),([6,31,wk,wb,wd,wf,wy,we],[hb]),([6,31,wk,wb,wd,wy,we],[hq,hi]),([6,31,wk,wb,wd,wi,wV,we],[]),([6,31,wk,wb,wd,wi,we,wO],[]),([6,31,wk,wb,wd,wi,we,wL],[hb]),([6,31,wk,wb,wd,wi,we,wR],[]),([6,31,wk,wb,wf,wi,wg],[hc])]
def t82 : BT := .nd (blockTree b86) [6,31,wc,wl,wd,wi,we,wR] (blockTree b87)
def t83 : BT := .nd t81 [6,31,wc,wb,wd,wi,w2b,we] t82
def t84 : BT := .nd t80 [6,31,wH,wc,wb,wd,wq,we] t83
def b88 : List Row := [([6,31,wk,wb,wf,w1h,wg],[h1j]),([6,31,wb,wd,w1v,wA,we],[]),([6,31,wb,wd,wA,we,wR],[]),([6,31,wb,wd,wv,we,w2d],[h1u,hh]),([6,31,wb,wj,wq,we,wg],[hG,hJ]),([6,31,wb,wj,wv,we,wg],[h1u,hG,hh,(1024,234545)]),([6,31,wM,wQ,wj,we],[(1024,37094),(1024,234533)]),([6,31,wM,wJ,wj,we],[hF,hC]),([6,31,wd,wj,wq,we,wm],[ht,hG]),([6,31,wd,wi,w1c,wm],[ht,hf]),([6,31,wQ,wJ,wj,we],[(1024,37362),hU]),([6,40,wa,wn,wb,wd,wj,we],[]),([6,63,wa,wc,wb,wd,wj,we],[]),([6,63,wa,wk,wb,wd,wf,we],[ha]),([6,130,wa,wc,wb,wd,wf,we],[hj]),([6,130,wa,wc,wb,wo,wf,we],[hj]),([6,130,wa,wc,wl,wo,wf,we],[]),([6,159,wa,wc,wb,wd,wf,w1w],[]),([6,159,wa,wc,wb,wd,wD,we],[]),([6,159,wa,wc,wb,wd,wj,we],[]),([6,159,wa,wc,wB,wd,wf,we],[ha]),([6,159,wa,wc,wl,wd,wf,we],[]),([6,159,wa,wz,wb,wd,wf,we],[ha]),([6,159,wa,wk,wb,wd,wf,we],[ha]),([6,159,wH,wc,wb,wd,wf,we],[hd,hb,ha]),([6,287,wa,wc,wb,wd,wj,we],[]),([6,287,wa,wk,wb,wd,wf,we],[ha]),([6,1023,wa,wc,wl,wo,wf,we],[]),([6,1023,wa,wn,wb,wd,wj,we],[]),([6,w1j,wa,wc,wl,wo,wf,we],[hc]),([6,w1j,wa,wn,wb,wd,wj,we],[]),([6,1055,wa,wc,wb,wd,wj,we],[]),([6,1055,wa,wc,wl,wd,wf,we],[]),([6,1055,wa,wk,wb,wd,wf,we],[ha]),([6,w1l,wa,wc,wl,wo,wf,we],[]),([6,w1l,wa,wn,wb,wd,wj,we],[]),([6,w1l,wa,wk,wb,wd,ws,we],[hg,hc,hb,ha,he]),([6,wx,3042,wa,wc,wd,wf,we],[]),([6,wx,wa,wp,wc,wd,wj,we],[])]
def b89 : List Row := [([6,wx,wa,ww,wc,wd,wf,we],[]),([6,wx,wa,wc,wk,wd,wf,we],[]),([6,wx,wa,wc,wb,wd,wj,we],[]),([6,wx,wa,wc,wl,wd,wf,we],[]),([6,wx,wa,wc,wd,wf,wj,we],[]),([6,wx,wa,wc,wd,wj,we],[]),([6,wx,wa,wk,wb,wd,wf,we],[hb,ha]),([6,wx,wa,wk,wd,wf,we],[]),([6,wx,wp,ww,wc,wd,wf,we],[he]),([6,2079,wa,wc,wb,wd,wj,we],[]),([6,2079,wa,wc,wl,wd,wf,we],[]),([6,2079,wa,wk,wb,wd,wf,we],[ha]),([6,3040,wa,wc,wb,wd,ws,we],[]),([6,3040,wa,wc,wb,wo,wf,we],[]),([6,3040,wa,wn,wb,wd,wf,we],[]),([6,3042,wa,wp,wc,wd,wf,we],[]),([6,8192,wa,wc,wl,wo,wf,we],[]),([6,8192,wa,wn,wb,wd,wj,we],[]),([6,8223,wa,wc,wb,wd,wj,we],[]),([6,8223,wa,wc,wl,wd,wf,we],[]),([6,8223,wa,wk,wb,wd,wf,we],[ha]),([6,23575,wa,wc,wb,wd,wj,we],[]),([6,28539,wa,wc,wb,wj],[h1Y,hh]),([6,28539,wa,wk,wb,wf],[(1024,49377),hh]),([6,30750,wa,wk,wb,wd,wf,we],[ha]),([6,wa,wa,wc,wl,wo,wf,we],[]),([6,wa,wa,wn,wb,wd,wj,we],[]),([6,wa,wt,wc,wb,wd,wj,we],[]),([6,wa,wt,wc,wl,wd,wf,we],[]),([6,wa,wt,wk,wb,wd,wf,we],[hr]),([6,wa,wp,ww,wc,wb,wf,wg],[]),([6,wa,wp,wc,wk,wb,wf,wg],[(80,0)]),([6,wa,wp,wc,wk,wd,wf,wm],[(80,0),hr]),([6,wa,wp,wc,wb,wd,wF,we],[]),([6,wa,wp,wc,wb,wd,wD,we],[]),([6,wa,wp,wc,wb,wd,wj,we],[]),([6,wa,wp,wc,wb,wd,wj,wg],[]),([6,wa,wp,wc,wb,wd,wr,we],[])]
def t85 : BT := .nd (blockTree b88) [6,wx,wa,wp,wk,wd,wf,we] (blockTree b89)
def b90 : List Row := [([6,wa,wp,wc,wb,wf,wj,wg],[]),([6,wa,wp,wc,wb,wj,we,wg],[]),([6,wa,wp,wc,wb,wj,wg],[hh]),([6,wa,wp,wc,wB,wd,wf,we],[hr]),([6,wa,wp,wc,wl,wd,wu,we],[hr]),([6,wa,wp,wc,wl,wd,wf,we],[]),([6,wa,wp,wc,wl,wd,wf,wm],[hr]),([6,wa,wp,wc,wl,wd,wf,wg],[]),([6,wa,wp,wc,wl,wd,ws,we],[]),([6,wa,wp,wc,wl,wd,wj,we],[]),([6,wa,wp,wc,wl,wd,wi,we],[]),([6,wa,wp,wc,wl,wd,wP,we],[]),([6,wa,wp,wc,wl,wd,wq,we],[]),([6,wa,wp,wc,wl,wo,wf,we],[]),([6,wa,wp,wc,wd,wf,wj,wm],[hv]),([6,wa,wp,wc,wd,wj,we,wm],[]),([6,wa,wp,wn,wb,wd,wj,we],[]),([6,wa,wp,wn,wl,wd,wf,we],[]),([6,wa,wp,wz,wb,wd,wf,we],[hr]),([6,wa,wp,wk,wb,wd,wu,we],[hr]),([6,wa,wp,wk,wb,wd,wf,we],[hr]),([6,wa,wp,wk,wb,wd,wf,wg],[hv]),([6,wa,wp,wk,wb,wd,ws,we],[(60,0),hr]),([6,wa,wp,wk,wb,wd,wj,we],[]),([6,wa,wp,wk,wb,wd,wi,we],[hr]),([6,wa,wp,wk,wb,wd,wP,we],[(60,0),hr]),([6,wa,wp,wk,wb,wd,wq,we],[hr]),([6,wa,wp,wk,wb,wd,wv,we],[]),([6,wa,wp,wk,wb,wf,we,wg],[hv]),([6,wa,wp,wk,wb,wf,wg],[(137,0),h1j]),([6,wa,wp,wk,wl,wd,wf,we],[]),([6,wa,wp,wk,wd,wf,we,wm],[hv]),([6,wa,w1f,wc,wl,wo,wf],[(1024,35401)]),([6,wa,w1f,wc,wl,wo,wf,we],[h1n]),([6,wa,w1f,wn,wb,wd,wj],[]),([6,wa,w1f,wn,wb,wd,wj,we],[h1n]),([6,wa,w1t,wc,wl,wo,wf,we],[h1b]),([6,wa,w1t,wn,wb,wd,wj,we],[])]
def b91 : List Row := [([6,wa,32799,wc,wl,wd,wf,we],[]),([6,wa,32799,wk,wb,wd,wf,we],[hr]),([6,wa,wc,wc,wl,wo,wf,we],[]),([6,wa,wc,wE,wb,wd,wj,we],[]),([6,wa,wc,wn,wk,wb,wf,wg],[]),([6,wa,wc,wn,wb,wd,wF,we],[]),([6,wa,wc,wn,wb,wd,wD,we],[]),([6,wa,wc,wn,wb,wd,wj,we],[]),([6,wa,wc,wn,wb,wd,wj,wg],[]),([6,wa,wc,wn,wb,wd,wr,we],[]),([6,wa,wc,wn,wb,wd,wv,we],[]),([6,wa,wc,wn,wb,wf,wj,wg],[]),([6,wa,wc,wn,wb,wj,we,wg],[]),([6,wa,wc,wn,wb,wj,wg],[hh]),([6,wa,wc,wn,wB,wd,wf,we],[hw]),([6,wa,wc,wn,wl,wd,wf,wm],[hw]),([6,wa,wc,wn,wl,wd,ws,we],[]),([6,wa,wc,wn,wl,wo,wf,we],[]),([6,wa,wc,wn,wd,wf,wj,wm],[h1a]),([6,wa,wc,wn,wd,wj,we,wm],[]),([6,wa,wc,w1a,wl,wo,wf,we],[]),([6,wa,wc,64575,wb,wd,wj,we],[]),([6,wa,wc,w1W,wl,wo,wf,we],[]),([6,wa,wc,66528,wb,wd,ws,we],[]),([6,wa,wc,66528,wb,wo,wf,we],[]),([6,wa,wc,wb,wB,wd,ws,we],[h1w,hB]),([6,wa,wc,wb,wB,wo,wf,we],[]),([6,wa,wc,wb,wl,wd,w1B,we],[h1w,hB]),([6,wa,wc,wb,wl,wd,w1s,we],[hB]),([6,wa,wc,wb,wl,wd,ws,we],[hB]),([6,wa,wc,wb,wl,wd,ws,wm],[h1w,hB]),([6,wa,wc,wb,wl,wd,wP,we],[hd,hB]),([6,wa,wc,wb,wl,wd,w1d,we],[hB]),([6,wa,wc,wb,wl,wT,wf,we],[h1w,hB]),([6,wa,wc,wb,wl,wo,wu,we],[]),([6,wa,wc,wb,wl,wo,wf,we],[]),([6,wa,wc,wb,wl,wo,wf,wm],[]),([6,wa,wc,wb,wl,wo,wf,wg],[h1w])]
def t86 : BT := .nd (blockTree b90) [6,wa,32799,wc,wb,wd,wj,we] (blockTree b91)
def t87 : BT := .nd t85 [6,wa,wp,wc,wb,wd,wv,we] t86
def b92 : List Row := [([6,wa,wc,wb,wl,wo,wj,we],[h1w]),([6,wa,wc,wb,wl,wo,wi,we],[]),([6,wa,wc,wb,wl,wo,wq,we],[]),([6,wa,wc,wb,w1C,wd,ws,we],[h1C,hB]),([6,wa,wc,wb,w1C,wo,wf,we],[h1C,hB]),([6,wa,wc,wb,wU,wd,ws,we],[hB]),([6,wa,wc,wb,wd,w1B,wF,we],[hv,hw,hB]),([6,wa,wc,wb,wd,w1B,wj,we],[hv,hB]),([6,wa,wc,wb,wd,w1s,wj,we],[hb,hB]),([6,wa,wc,wb,wd,w1s,w1P,we],[hb,hB]),([6,wa,wc,wb,wd,ws,wj,we],[hB]),([6,wa,wc,wb,wd,ws,wj,wm],[hw,hB]),([6,wa,wc,wb,wd,ws,wr,we],[h1r,hB]),([6,wa,wc,wb,wd,ws,wv,we],[hB]),([6,wa,wc,wb,wd,ws,w2b,we],[hB]),([6,wa,wc,wb,wd,ws,913403,we],[hB]),([6,wa,wc,wb,wd,wP,wr,we],[h1r,hB]),([6,wa,wc,wb,wd,w1d,wv,we],[hB]),([6,wa,wc,wb,wT,wf,wj,we],[]),([6,wa,wc,wb,wT,wj,we],[h1e]),([6,wa,wc,wb,wo,w1v,wj,we],[]),([6,wa,wc,wb,wo,wX,wj,we],[]),([6,wa,wc,wb,wo,wQ,wj,we],[]),([6,wa,wc,wb,wo,wJ,wj,we],[]),([6,wa,wc,wb,wo,wu,wF,we],[h1a,hw]),([6,wa,wc,wb,wo,wF,wf,we],[h1a]),([6,wa,wc,wb,wo,wF,we],[(145,0)]),([6,wa,wc,wb,wo,wf,wj,wg],[]),([6,wa,wc,wb,wo,wf,913376,we],[]),([6,wa,wc,wb,wo,wj,wV,we],[]),([6,wa,wc,wb,wo,wj,we,w1m],[]),([6,wa,wc,wb,wo,wj,we,wg],[]),([6,wa,wc,wb,wo,wj,we,w1F],[]),([6,wa,wc,wb,wo,wj,wg],[]),([6,wa,wc,wb,wF,wg],[h1y,hh]),([6,wa,wc,wb,wf,ws,wj,wg],[]),([6,wa,wc,wb,ws,wj,we,wg],[]),([6,wa,wc,wb,ws,wj,wg],[])]
def b93 : List Row := [([6,wa,wc,wb,wj,wg],[h1o,hh]),([6,wa,wc,wb,wj,wg,w2v],[hh]),([6,wa,wc,wb,wj,wg,w2d],[h1o]),([6,wa,wc,wb,wj,wg,1029100],[hh]),([6,wa,wc,wb,wj,wg,w1F],[h1y]),([6,wa,wc,wb,wr,wg],[hh,hf]),([6,wa,wc,wb,wv,wg],[hh,h1o,(1025,39409)]),([6,wa,wc,wb,w1S,wg],[hf,h1o]),([6,wa,wc,w1o,wl,wo,wf,we],[]),([6,wa,wc,wB,wo,wf,we],[]),([6,wa,wc,wl,wl,wo,wf,we],[]),([6,wa,wc,wl,68607,wo,wf,we],[]),([6,wa,wc,wl,wY,wo,wf,we],[]),([6,wa,wc,wl,w1C,wo,wf,we],[h1C]),([6,wa,wc,wl,wM,wo,wf,we],[]),([6,wa,wc,wl,wU,wo,wf,we],[]),([6,wa,wc,wl,wo,wJ,wf,we],[h1C]),([6,wa,wc,wl,wo,202975,wf,we],[]),([6,wa,wc,wl,wo,203775,wf,we],[]),([6,wa,wc,wl,wo,wu],[hK,hN]),([6,wa,wc,wl,wo,wu,wf,we],[h1a]),([6,wa,wc,wl,wo,wu,we],[(145,0),hK]),([6,wa,wc,wl,wo,wf],[h1J,hK]),([6,wa,wc,wl,wo,wf,wf,we],[]),([6,wa,wc,wl,wo,wf,ws,we],[]),([6,wa,wc,wl,wo,wf,wi,we],[]),([6,wa,wc,wl,wo,wf,wq,we],[]),([6,wa,wc,wl,wo,wf,w1G,we],[]),([6,wa,wc,wl,wo,wf,w2b,we],[]),([6,wa,wc,wl,wo,wf,wV,we],[h1r]),([6,wa,wc,wl,wo,wf,913248,we],[hX,(204,0)]),([6,wa,wc,wl,wo,wf,wW,we],[]),([6,wa,wc,wl,wo,wf,w1c,we],[h1r]),([6,wa,wc,wl,wo,wf,we],[hK]),([6,wa,wc,wl,wo,wf,we,we],[]),([6,wa,wc,wl,wo,wf,we,wS],[]),([6,wa,wc,wl,wo,wf,we,w1h],[]),([6,wa,wc,wl,wo,wf,we,wO],[])]
def t88 : BT := .nd (blockTree b92) [6,wa,wc,wb,wj,w1m,wg] (blockTree b93)
def b94 : List Row := [([6,wa,wc,wl,wo,wf,we,w2y],[(252,0)]),([6,wa,wc,wl,wo,wf,we,w1g],[]),([6,wa,wc,wl,wo,wf,we,wL],[]),([6,wa,wc,wl,wo,wf,we,wR],[]),([6,wa,wc,wl,wo,wf,wm],[(74,0),(117,0),hK]),([6,wa,wc,wl,wo,ws,we],[hK]),([6,wa,wc,wl,wo,wi,we],[hK]),([6,wa,wc,wl,wo,wq],[h1J,hK]),([6,wa,wc,wl,wo,wq,we],[(105,0),hK,hE,(1024,508966)]),([6,wa,wc,wl,wo,wV],[hK,hN]),([6,wa,wc,wl,wo,wV,we],[(1024,35399)]),([6,wa,wc,wl,wf,913248],[h1J,hK]),([6,wa,wc,wl,wf,913248,we],[hK]),([6,wa,wc,ws,wW,wm],[h1B,hf]),([6,wa,wE,wk,wb,wd,wf,we],[hr]),([6,wa,wE,w1Z,wb,wd,wf,we],[hr]),([6,wa,wE,wb,wl,wd,wf,we],[]),([6,wa,wE,wb,wd,wf,wj,we],[]),([6,wa,wE,wb,wd,wj,we],[]),([6,wa,wn,wn,wb,wd,wj,we],[]),([6,wa,wn,wk,wb,wd,wu,we],[hr,hj]),([6,wa,wn,wk,wb,wd,wf,we],[hr,hj]),([6,wa,wn,wk,wb,wd,wf,wm],[hr,hj]),([6,wa,wn,wk,wb,wd,ws,we],[hr,hj]),([6,wa,wn,wk,wb,wd,wi,we],[hg,hr,hj]),([6,wa,wn,wk,wb,wd,wq,we],[hr,hj]),([6,wa,wn,wk,wb,wd,w1d,we],[hr,hj]),([6,wa,wn,wk,wb,wf,we,wg],[hv]),([6,wa,wn,wk,wb,wf,wg],[(58,0),(137,0),(189,0)]),([6,wa,wn,34815,wb,wd,wj,we],[]),([6,wa,wn,w1a,wb,wd,wj,we],[]),([6,wa,wn,64575,wb,wd,wj,we],[]),([6,wa,wn,w1R,wb,wd,wf,we],[h1v]),([6,wa,wn,w1W,wb,wd,wj,we],[]),([6,wa,wn,66528,wb,wd,wf,we],[]),([6,wa,wn,wb,wb,wd,wj,we],[]),([6,wa,wn,wb,w1o,wd,wj,we],[]),([6,wa,wn,wb,wB,wd,wf,we],[])]
def b95 : List Row := [([6,wa,wn,wb,wl,wd,wf,we],[]),([6,wa,wn,wb,wl,wd,wf,wm],[]),([6,wa,wn,wb,wl,wd,ws,we],[]),([6,wa,wn,wb,wl,wd,wj,we],[]),([6,wa,wn,wb,wl,wd,wi,we],[]),([6,wa,wn,wb,wl,wd,wq,we],[]),([6,wa,wn,wb,wl,wd,w1d,we],[]),([6,wa,wn,wb,wl,wo,wf,we],[]),([6,wa,wn,wb,wY,wd,wj,we],[]),([6,wa,wn,wb,w1C,wd,wf,we],[h1C]),([6,wa,wn,wb,wM,wd,wj,we],[]),([6,wa,wn,wb,101503,wd,wj,we],[]),([6,wa,wn,wb,wU,wd,wf,we],[]),([6,wa,wn,wb,131072,wd,wj,we],[]),([6,wa,wn,wb,wd,wd,wj,we],[]),([6,wa,wn,wb,wd,wo,wj,we],[]),([6,wa,wn,wb,wd,w1v,wj,we],[]),([6,wa,wn,wb,wd,wX,wj,we],[]),([6,wa,wn,wb,wd,wQ,wj,we],[]),([6,wa,wn,wb,wd,w2l,wj,we],[]),([6,wa,wn,wb,wd,wJ,wj,we],[]),([6,wa,wn,wb,wd,wu,wF,we],[hv]),([6,wa,wn,wb,wd,wu,wj,we],[hv]),([6,wa,wn,wb,wd,wF,wf,we],[]),([6,wa,wn,wb,wd,wF,we],[]),([6,wa,wn,wb,wd,wf,wD,we],[]),([6,wa,wn,wb,wd,wf,wj,we],[]),([6,wa,wn,wb,wd,wf,wj,wm],[]),([6,wa,wn,wb,wd,wf,wr,we],[h1r]),([6,wa,wn,wb,wd,wf,wv,we],[]),([6,wa,wn,wb,wd,wf,w2b,we],[]),([6,wa,wn,wb,wd,wf,913403,we],[]),([6,wa,wn,wb,wd,ws,wj,we],[]),([6,wa,wn,wb,wd,wD,we],[]),([6,wa,wn,wb,wd,wj,wj,we],[]),([6,wa,wn,wb,wd,wj,w2e,we],[]),([6,wa,wn,wb,wd,wj,wi,we],[]),([6,wa,wn,wb,wd,wj,wr,we],[h1r])]
def t89 : BT := .nd (blockTree b94) [6,wa,wn,wb,wl,wd,wu,we] (blockTree b95)
def t90 : BT := .nd t88 [6,wa,wc,wl,wo,wf,we,wm] t89
def t91 : BT := .nd t87 [6,wa,wc,wb,wl,wo,ws,we] t90
def t92 : BT := .nd t84 [6,31,wk,wb,wf,w1m,wg] t91
def t93 : BT := .nd t77 [6,31,wa,wk,wb,wu,wf,wg] t92
def b96 : List Row := [([6,wa,wn,wb,wd,wj,w1d,we],[]),([6,wa,wn,wb,wd,wj,wv,we],[]),([6,wa,wn,wb,wd,wj,305151,we],[]),([6,wa,wn,wb,wd,wj,w1G,we],[]),([6,wa,wn,wb,wd,wj,w2b,we],[]),([6,wa,wn,wb,wd,wj,w2f,we],[]),([6,wa,wn,wb,wd,wj,406508,we],[]),([6,wa,wn,wb,wd,wj,w1S,we],[]),([6,wa,wn,wb,wd,wj,wV,we],[]),([6,wa,wn,wb,wd,wj,wW,we],[]),([6,wa,wn,wb,wd,wj,w1u,we],[]),([6,wa,wn,wb,wd,wj,1014720,we],[]),([6,wa,wn,wb,wd,wj,w1c,we],[]),([6,wa,wn,wb,wd,wj,we],[]),([6,wa,wn,wb,wd,wj,we,we],[]),([6,wa,wn,wb,wd,wj,we,wS],[]),([6,wa,wn,wb,wd,wj,we,w1m],[]),([6,wa,wn,wb,wd,wj,we,w1h],[]),([6,wa,wn,wb,wd,wj,we,wO],[]),([6,wa,wn,wb,wd,wj,we,1016895],[]),([6,wa,wn,wb,wd,wj,we,wm],[]),([6,wa,wn,wb,wd,wj,we,wg],[]),([6,wa,wn,wb,wd,wj,we,w1g],[]),([6,wa,wn,wb,wd,wj,we,w2d],[]),([6,wa,wn,wb,wd,wj,we,wL],[]),([6,wa,wn,wb,wd,wj,we,wR],[]),([6,wa,wn,wb,wd,wj,we,w1F],[]),([6,wa,wn,wb,wd,wj,wm],[hC]),([6,wa,wn,wb,wd,wj,wg],[(1024,33251)]),([6,wa,wn,wb,wd,wi,wr,we],[h1r]),([6,wa,wn,wb,wd,wr,we],[(157,0)]),([6,wa,wn,wb,wd,wq,wv,we],[]),([6,wa,wn,wb,wd,wv,we],[(105,0)]),([6,wa,wn,wb,wd,w1S,we],[]),([6,wa,wn,wb,wf,wj,we,wg],[]),([6,wa,wn,wb,ws,we,wg],[h1W]),([6,wa,wn,wb,wj,wW,we],[]),([6,wa,wn,wb,wj,we,wg],[]),([6,wa,wn,w1o,wl,wd,wf,we],[])]
def b97 : List Row := [([6,wa,wn,wl,wY,wd,wf,we],[]),([6,wa,wn,wl,wd,wo,wf,we],[]),([6,wa,wn,wl,wd,wJ,wf,we],[]),([6,wa,wn,wl,wd,wf,ws,we],[]),([6,wa,wn,wl,wd,wf,w1G,we],[]),([6,wa,wn,wl,wd,wf,w1c,we],[]),([6,wa,wn,wl,wd,wf,we,wS],[]),([6,wa,wn,wl,wd,wf,we,wm],[]),([6,wa,wn,wl,wd,wf,we,wR],[]),([6,wa,wn,wl,wd,wf,wm],[(117,0)]),([6,wa,wn,wl,wd,ws,we],[]),([6,wa,wn,wl,wo,wf,we],[(1024,33254)]),([6,wa,wn,wd,wu,wm],[h1b,hL,hf]),([6,wa,wn,wd,wf,wj,we,wm],[]),([6,wa,wn,wd,wf,wj,wm],[h1b,(150,0),hL]),([6,wa,wn,wd,wf,wS,wm],[h1m,hL]),([6,wa,wn,wd,wf,1016895,wm],[h1m,h1b,hL]),([6,wa,wn,wd,wf,wm],[hL,hf]),([6,wa,wn,wd,wf,wm,1017951],[h1q,hL]),([6,wa,wn,wd,wf,wm,1019007],[h1q,h1b,hL]),([6,wa,wn,wd,wf,wm,wR],[h1q,hL]),([6,wa,wn,wd,ws,we,wm],[hL]),([6,wa,wn,wd,ws,wm],[h1Z,hC,h1L]),([6,wa,wn,wd,wj,w1u,we],[]),([6,wa,wn,wd,wj,we,wm],[hL]),([6,wa,wn,wd,wi,wm],[hL,hf]),([6,wa,wn,wd,wq,wm],[ht,hf]),([6,wa,wn,wd,w1d,we,wm],[hv,hL,(1024,509153)]),([6,wa,wn,wd,w1d,wm],[(137,0),h1Z,hC,h1L,hH]),([6,wa,wn,wd,wV,wm],[hf,hL]),([6,wa,wn,wf,wW,wm],[hL,hf]),([6,wa,wb,wd,ws,wv,we],[]),([6,wa,wb,wd,ws,w2x,we],[h1m]),([6,wa,wb,wd,w2n,we],[hv,hf,hM]),([6,wa,wb,wd,w1d,we,1016895],[hv,hM,(1024,341361)]),([6,wa,wb,wd,w1d,we,1024287],[h1q,hv,h1N]),([6,wa,wb,wf,wv,wg],[hh,h1j,(1025,41553)]),([6,wa,wb,wf,w2x,wg],[hf,h1j])]
def t94 : BT := .nd (blockTree b96) [6,wa,wn,wB,wd,wf,we] (blockTree b97)
def b98 : List Row := [([6,wa,wb,wj,wv,we,wg],[h1o,h1c]),([6,wa,wb,wj,wv,wg],[h1o,h1Y,hU,(1025,42577)]),([6,wa,wb,wj,w1c,wg],[h1o,hh]),([6,wa,wl,wo,wf,wq],[h1J,hK]),([6,wa,wl,wo,wf,wq,we],[(1024,35150),(1024,35305),(1024,39246)]),([6,wa,wl,wo,wf,w1c],[(1024,35401),hN]),([6,wa,wl,wo,wf,w1c,we],[hK]),([6,wt,ww,wc,wb,wd,wf,we],[h1n,ha]),([6,wt,32738,wc,wb,wd,wf,we],[h1n,ha]),([6,wt,wc,wk,wb,wd,wf,we],[ha]),([6,wt,wc,wb,wl,wd,wf,we],[]),([6,wt,wc,wb,wd,wf,wj,we],[hb]),([6,wt,wc,wb,wd,wj,we],[]),([6,wt,wc,wl,wd,wf,we],[]),([6,wt,wk,wb,wd,wf,we],[]),([6,wp,ww,wc,wb,wd,wu,we],[ha,hj]),([6,wp,ww,wc,wb,wd,wf,we],[ha,hj]),([6,wp,ww,wc,wb,wd,wf,wm],[ha,hj]),([6,wp,ww,wc,wb,wd,ws,we],[ha,hj]),([6,wp,ww,wc,wb,wd,wi,we],[h1n,ha,hj]),([6,wp,ww,wc,wb,wd,wP,we],[ha,hj]),([6,wp,ww,wc,wb,wd,wq,we],[hj]),([6,wp,ww,wc,wb,wo,wf,we],[ha,hj]),([6,wp,ww,wc,wb,wf,we,wg],[hb]),([6,wp,ww,wc,wb,wf,wg],[hi]),([6,wp,ww,wn,wb,wd,wf,we],[ha]),([6,wp,wc,wk,wb,wd,wi,we],[hg]),([6,wp,wc,wb,wl,wd,wi,we],[]),([6,wp,wc,wb,wY,wd,wj,we],[]),([6,wp,wc,wb,w1C,wd,wf,we],[]),([6,wp,wc,wb,wd,wf,wr,we],[]),([6,wp,wc,wb,wd,wj,wi,we],[]),([6,wp,wc,wb,wd,wj,wr,we],[]),([6,wp,wc,wb,wd,wj,we,wL],[]),([6,wp,wc,wb,wd,wj,we,w1F],[]),([6,wp,wc,wb,wd,wi,wr,we],[h1r]),([6,wp,wc,wb,wd,wr,we],[hq,(157,0)]),([6,wp,wc,wb,wf,wS,wg],[])]
def b99 : List Row := [([6,wp,wc,wl,w1C,wd,wf,we],[]),([6,wp,wc,wl,wd,wf,wi,we],[]),([6,wp,wc,wl,wd,wf,we,wL],[]),([6,wp,wc,wl,wd,wf,we,w1F],[]),([6,wp,wc,wl,wd,wi,we],[hq]),([6,wp,wc,wd,wf,wS,wm],[h1m,hc]),([6,wp,wc,wd,wf,wm,1017951],[h1q,hc]),([6,wp,wc,wd,ws,wm],[h1B,(1024,596289)]),([6,wp,wc,wd,wi,wm],[hf,ht]),([6,wp,wk,wb,wY,wd,wf,we],[ha]),([6,wp,wk,wb,wd,wf,wi,we],[]),([6,wp,wk,wb,wd,wf,we,wL],[hb]),([6,wp,wk,wb,wd,wf,we,w1F],[]),([6,wp,wk,wb,wd,wi,we],[hq]),([6,wc,wn,wk,wb,wd,wi,we],[hj]),([6,wc,wn,wb,wl,wd,wi,we],[]),([6,wc,wn,wb,wd,wj,wi,we],[]),([6,wc,wn,wb,wd,wi,wr,we],[h1r]),([6,wc,wn,wd,wi,wm],[hf,ht,hH]),([6,wc,wb,wl,wd,wo,wi,we],[h1s]),([6,wc,wb,wl,wd,ws,wi,we],[h1s]),([6,wc,wb,wl,wd,wi,wP,we],[h1s]),([6,wc,wb,wd,w1B,wF,we],[]),([6,wc,wb,wd,wf,wP,wr,we],[h1s]),([6,wc,wb,wd,ws,wj,wi,we],[h1s]),([6,wc,wb,wd,ws,wi,wr,we],[(188,0),h1s]),([6,wc,wb,wd,wi,wP,wr,we],[(188,0),h1s]),([6,wc,wb,wd,wP,wr,we],[(114,0),(149,0),hr,(177,0),(186,0)]),([6,wc,wb,wd,wP,we,wS],[h1q,hv]),([6,wc,wb,wd,wP,we,1024287],[h1q,hv]),([6,wc,wb,wo,wi,we,wS],[h1q,hm]),([6,wc,wb,wf,wS,w1m,wg],[]),([6,wc,wb,wf,wS,wg,w2v],[]),([6,wc,wb,ws,wj,we,wg],[hG,hJ]),([6,wc,wb,wj,wi,wg],[hJ,hh]),([6,wc,wb,wj,wr,we,wg],[h1o]),([6,wc,wb,wj,wr,wg],[h1o,h1Y,hU]),([6,wc,wb,wj,wS,wg],[h1y,(1024,592198)])]
def t95 : BT := .nd (blockTree b98) [6,wp,wc,wl,wY,wd,wf,we] (blockTree b99)
def t96 : BT := .nd t94 [6,wa,wb,wj,wq,wg] t95
def b100 : List Row := [([6,wc,wb,wi,wr,wg],[hh,hf]),([6,wc,wb,wi,wS,wg],[hf,hh]),([6,wc,wb,wi,wg,wR],[hf,hJ]),([6,wc,wl,wo,wf,wi,we],[]),([6,wc,wl,wo,wf,we,w1h],[hK]),([6,wc,wl,wo,wf,w1h],[(1024,603495),hK]),([6,wn,wk,wb,wd,wf,wi,we],[hB]),([6,wn,wk,wb,wd,wi,we],[hq,hw,(185,0),(194,0)]),([6,wn,wb,wd,wj,wi,we],[]),([6,wn,wb,wd,wj,wr,we],[]),([6,wn,wb,wd,wj,we,w1h],[]),([6,wn,wb,wd,w2e,we],[hP,hf]),([6,wn,wb,wd,wy,we],[hf,hM]),([6,wn,wb,wd,wi,we,wS],[h1q,h1M]),([6,wn,wd,wf,wi,wm],[hf,hL]),([6,wn,wd,wf,w1h,wm],[hL,hf]),([6,wb,wd,w2e,w1d,we],[hf,(1024,590193)]),([7,0,31,wh,wa,wc,wb,wf,wg],[]),([7,0,31,wh,wc,wb,wd,wi,we],[hl]),([7,0,31,wa,wc,wb,wd,wj,we],[]),([7,0,31,wa,wc,wl,wd,wf,we],[]),([7,0,31,wa,wk,wb,wd,wf,we],[h1s]),([7,1,31,wh,wa,wc,wb,wf,wg],[]),([7,1,31,wh,wa,wc,wd,wf,wm],[hg,hb,ha,he]),([7,1,31,wh,wc,wb,wd,wi,we],[]),([7,1,31,wa,wc,wb,wd,wj,we],[]),([7,1,31,wa,wc,wl,wd,wf,we],[]),([7,1,31,wa,wk,wb,wd,wf,we],[]),([7,1,wh,wa,wc,wb,wd,ws,we],[hg,hc,ha,he]),([7,1,wh,wa,wc,wb,wo,wf,we],[hc,ha,he]),([7,1,wh,wa,wn,wb,wd,wf,we],[hg,hc,ha,he]),([7,2,31,wh,wa,wc,wb,wf,wg],[]),([7,2,31,wh,wa,wc,wd,wf,wm],[hg,ha,he,hz]),([7,2,31,wh,wc,wb,wd,wi,we],[]),([7,2,31,wa,wc,wb,wd,wj,we],[]),([7,2,31,wa,wc,wl,wd,wf,we],[]),([7,2,31,wa,wk,wb,wd,wf,we],[]),([7,2,128,wa,wc,wb,wd,wf,we],[hd,hc,ha,he,hl])]
def b101 : List Row := [([7,2,wh,wa,wc,wb,wd,wu,we],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,wf,we],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,wf,w1y],[hg,hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,wf,wm],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,wf,wg],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,w1s,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wc,wb,wd,ws,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wc,wb,wd,wj,we],[hd,hc,ha]),([7,2,wh,wa,wc,wb,wd,wi,we],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wd,wq,we],[hd,hc,ha,he]),([7,2,wh,wa,wc,wb,wT,wf,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wc,wb,wo,wf,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wc,wb,wf,we,wg],[hd,hc,ha]),([7,2,wh,wa,wc,wb,wf,wg],[hd,hp,hc,hq,ha,hn,hh]),([7,2,wh,wa,wc,w1o,wd,wf,we],[hd]),([7,2,wh,wa,wc,wl,wd,wf,we],[hd,ha]),([7,2,wh,wa,wc,wM,wd,wf,we],[hd,ha,he]),([7,2,wh,wa,wc,wd,wJ,wf,we],[hd,hc,he]),([7,2,wh,wa,wc,wd,wf,we,wm],[hd,hc,ha]),([7,2,wh,wa,wc,wd,wf,wm],[hd,hp,hc,hq,h1E,ha,hn]),([7,2,wh,wa,wE,wb,wd,wf,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wn,wb,wd,wf,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wa,wk,wb,wd,wf,we],[hd,ha,he]),([7,2,wh,wt,wc,wb,wd,wf,we],[hg,hd,hc,hb,ha,he,hz]),([7,2,wh,wc,wb,wd,wf,wi,we],[hd,hb,ha,he]),([7,2,wh,wc,wb,wd,wi,we],[hd,hp,hb,hi,ha,hn,hh]),([7,2,994,wa,wc,wb,wd,wf,we],[hd,hc,ha,he,hz]),([7,2,wa,ww,wc,wb,wd,wf,we],[hc,ha,he]),([7,2,wa,wc,wk,wb,wd,wf,we],[ha,he]),([7,2,wa,wc,wb,wl,wd,wf,we],[]),([7,2,wa,wc,wb,wd,wf,wj,we],[]),([7,2,wa,wc,wb,wd,wj,we],[hi,hh]),([7,2,wa,wc,wl,wd,wf,we],[hb,hi]),([7,2,wa,wk,wb,wd,wf,we],[hb,hi,ha,hn,hh]),([7,3,wh,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,4,31,wh,wa,wc,wb,wf,wg],[]),([7,4,31,wh,wa,wc,wd,wf,wm],[hg,ha,he]),([7,4,31,wh,wc,wb,wd,wi,we],[])]
def t97 : BT := .nd (blockTree b100) [7,2,wh,w1l,wa,wc,wd,wf,we] (blockTree b101)
def b102 : List Row := [([7,4,31,wa,wc,wl,wd,wf,we],[]),([7,4,31,wa,wk,wb,wd,wf,we],[]),([7,4,wh,wa,wc,wb,wd,ws,we],[hc,ha,he]),([7,4,wh,wa,wc,wb,wo,wf,we],[hc,ha,he,hz]),([7,4,wh,wa,wn,wb,wd,wf,we],[hc,ha,he]),([7,6,wh,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,8,31,wh,wa,wc,wb,wf,wg],[]),([7,8,31,wh,wa,wc,wd,wf,wm],[hg,ha,he]),([7,8,31,wh,wc,wb,wd,wi,we],[]),([7,8,31,wa,wc,wb,wd,wj,we],[]),([7,8,31,wa,wc,wl,wd,wf,we],[]),([7,8,31,wa,wk,wb,wd,wf,we],[]),([7,8,wh,wa,wc,wb,wd,ws,we],[hg,hd,hc,ha,he]),([7,8,wh,wa,wc,wb,wo,wf,we],[hc,ha,he]),([7,8,wh,wa,wn,wb,wd,wf,we],[hg,hc,ha,he]),([7,10,wh,wa,wc,wb,wd,wf,we],[hd,hc,ha,he]),([7,23,wh,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,27,wh,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,30,wh,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,31,wh,wa,wc,wb,wf,wg],[]),([7,31,31,wh,wa,wc,wd,wf,wm],[(48,0),(52,0),ha,he]),([7,31,31,wh,wc,wb,wd,wi,we],[]),([7,31,31,wa,wc,wb,wd,wj,we],[]),([7,31,31,wa,wc,wl,wd,wf,we],[]),([7,31,31,wa,wk,wb,wd,wf,we],[]),([7,31,wh,1023,wa,wc,wb,wf,wg],[]),([7,31,wh,1023,wc,wb,wd,wi,we],[hl]),([7,31,wh,w1j,wa,wc,wb,wf,wg],[hd]),([7,31,wh,w1j,wa,wb,wd,wq,we],[hd,h1a,ha,he,hl]),([7,31,wh,w1j,wc,wb,wd,wi,we],[hd,hc,h1a,hl]),([7,31,wh,w1j,w1a,wb,wd,wf,we],[h1a,he,hl]),([7,31,wh,w1l,wa,wc,wb,wf,wg],[hd]),([7,31,wh,w1l,wa,wc,wd,wf,wm],[hd,h1w,hb,hw,he,hB,(288,0)]),([7,31,wh,w1l,wc,wb,wd,wi,we],[hd]),([7,31,wh,w1l,wc,wY,wd,wf,we],[hd,hc,ha,hw]),([7,31,wh,wx,wa,wc,wd,wf,we],[hb,ha,he,(288,0)]),([7,31,wh,2114,wa,wc,wd,wf,we],[hb,ha,he,(288,0)]),([7,31,wh,8192,wa,wc,wb,wf,wg],[hd])]
def b103 : List Row := [([7,31,wh,8192,wb,wd,wq,we],[hd,h1c,h1N]),([7,31,wh,w1I,wc,wb,wd,wf,we],[hc,ha,he,hl]),([7,31,wh,28539,wa,wc,wb,wf],[(1024,49386),h2a]),([7,31,wh,28539,wa,wc,wb,wf,wg],[]),([7,31,wh,28539,wc,wb,wf,we],[hG,(1024,49386),h1t,h1O,hV]),([7,31,wh,wa,wa,wc,wb,wf,wg],[hd]),([7,31,wh,wa,wp,wc,wb,wf,wg],[hc]),([7,31,wh,wa,wp,wc,wd,wf,wm],[hc,(100,0),(116,0),hb,ha,he,hj]),([7,31,wh,wa,w1f,wc,wb,wf,wg],[]),([7,31,wh,wa,w1t,wc,wb,wd,wu],[hb,h1x,he]),([7,31,wh,wa,w1t,wc,wb,wf,wg],[hc,hb]),([7,31,wh,wa,w1t,wb,wd,wf,wO],[ha]),([7,31,wh,wa,33792,wb,wd,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,33793,wb,wd,wf,we],[hc,ha,he]),([7,31,wh,wa,wc,wc,wb,wf,wg],[hc]),([7,31,wh,wa,wc,wn,wb,wf,wg],[hb]),([7,31,wh,wa,wc,wn,wd,wf,wm],[hc,hb,(132,0),h1C,ha,he,(248,0)]),([7,31,wh,wa,wc,w1a,wb,wf,wg],[hc,hb]),([7,31,wh,wa,wc,w1W,wb,wf,wg],[]),([7,31,wh,wa,wc,w1W,wd,wf,wm],[hc,(200,0),he,hl]),([7,31,wh,wa,wc,67586,wd,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wb,wf,wg],[]),([7,31,wh,wa,wc,wb,w1o,wf,wg],[]),([7,31,wh,wa,wc,wb,wl,wf,wg],[]),([7,31,wh,wa,wc,wb,wY,wf,wg],[hd]),([7,31,wh,wa,wc,wb,wM,wf,wg],[hc]),([7,31,wh,wa,wc,wb,wd,wu,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wu,wm],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wu,w1g],[ha]),([7,31,wh,wa,wc,wb,wd,wu,wL],[hd,hc,ha,he]),([7,31,wh,wa,wc,wb,wd,262152,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w1B,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,262408,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,270336,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,270344,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,wC],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,884736],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,we],[hc,ha,he,hl])]
def t98 : BT := .nd (blockTree b102) [7,31,wh,8192,wc,wb,wd,wi,we] (blockTree b103)
def t99 : BT := .nd t97 [7,4,31,wa,wc,wb,wd,wj,we] t98
def t100 : BT := .nd t96 [6,wc,wb,wj,w1h,wg] t99
def b104 : List Row := [([7,31,wh,wa,wc,wb,wd,wf,w2z],[ha]),([7,31,wh,wa,wc,wb,wd,wf,w1M],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,w2a],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,wm],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wf,wK],[ha,hX]),([7,31,wh,wa,wc,wb,wd,270601,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w1s,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,270604,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,ws,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,ws,wm],[hc,hb,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w2e,we],[hc,ha]),([7,31,wh,wa,wc,wb,wd,271624,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,272648,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wy,we],[hd,hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wi,we],[hd,hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wi,wm],[hd,hc,h1a,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wP,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w2u],[(1024,36423),(1024,232009),(1024,328270),h1R]),([7,31,wh,wa,wc,wb,wd,w2u,we],[hc,ha]),([7,31,wh,wa,wc,wb,wd,wC],[hp,hc,hq,hI,h1p,ha,hn,h1d,(193,0),hO,(249,0),hm]),([7,31,wh,wa,wc,wb,wd,wC,wq],[hc,ha,(248,0),hz]),([7,31,wh,wa,wc,wb,wd,wC,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wA,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w2i,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wq,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,wq,wm],[hc,(152,0),ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w1d,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,w1A,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wd,753664],[(1024,36423),hR,(1024,232009),h1l,(1024,328270),h1R]),([7,31,wh,wa,wc,wb,135301,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wT,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,135308,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wo,wu,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wo,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wo,wf,wm],[hc,hb,ha,he,hl]),([7,31,wh,wa,wc,wb,wo,wf,wg],[ha,hX]),([7,31,wh,wa,wc,wb,wo,ws,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wo,wj,we],[hc,ha,he]),([7,31,wh,wa,wc,wb,wo,wi,we],[hc,ha,he,hl])]
def b105 : List Row := [([7,31,wh,wa,wc,wb,w1v,wf,wg],[]),([7,31,wh,wa,wc,wb,w1J,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,w1V,wf,we],[hc,h1a,ha,he,hl]),([7,31,wh,wa,wc,wb,wX,wf,wg],[ha,hX]),([7,31,wh,wa,wc,wb,w2j,wf,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wQ,wf,wg],[ha,hX]),([7,31,wh,wa,wc,wb,200836,wf,we],[hc,he,hl]),([7,31,wh,wa,wc,wb,wJ,wf,wg],[hX]),([7,31,wh,wa,wc,wb,wu,wf,wg],[ha,he]),([7,31,wh,wa,wc,wb,wu,w1e,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wu,we,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wu,wg],[hp,hq,hI,hn,h1z]),([7,31,wh,wa,wc,wb,wf,wf,wg],[ha]),([7,31,wh,wa,wc,wb,wf,ws,wg],[he]),([7,31,wh,wa,wc,wb,wf,wj,wg],[ha,hX]),([7,31,wh,wa,wc,wb,wf,wi,wg],[hd,ha,he]),([7,31,wh,wa,wc,wb,wf,wq,wg],[hc,ha,he]),([7,31,wh,wa,wc,wb,wf,w1G,wg],[ha]),([7,31,wh,wa,wc,wb,wf,w1e,we],[hc,ha,he,hl]),([7,31,wh,wa,wc,wb,wf,w2f,wg],[he,h1f]),([7,31,wh,wa,wc,wb,wf,wV,wg],[h1f]),([7,31,wh,wa,wc,wb,wf,wW,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wf,w1u,wg],[he,h1f]),([7,31,wh,wa,wc,wb,wf,w1c,wg],[h1f]),([7,31,wh,wa,wc,wb,wf,we,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wf,we,w2o],[hc,ha]),([7,31,wh,wa,wc,wb,wf,wS,wg],[]),([7,31,wh,wa,wc,wb,wf,w1m,wg],[hc,ha,(248,0)]),([7,31,wh,wa,wc,wb,wf,w1h,wg],[]),([7,31,wh,wa,wc,wb,wf,wO,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wf,wm,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wf,wg],[hp,hq,hI,hn,h1z]),([7,31,wh,wa,wc,wb,wf,wg,wg],[h1f]),([7,31,wh,wa,wc,wb,wf,wg,w2o],[(284,0)]),([7,31,wh,wa,wc,wb,wf,wg,w2v],[]),([7,31,wh,wa,wc,wb,wf,wg,w1D],[(284,0)]),([7,31,wh,wa,wc,wb,wf,wg,wK],[h1f,(284,0)]),([7,31,wh,wa,wc,wb,wf,wg,w1g],[hc,ha])]
def t101 : BT := .nd (blockTree b104) [7,31,wh,wa,wc,wb,wo,wq,we] (blockTree b105)
def b106 : List Row := [([7,31,wh,wa,wc,wb,wf,wg,wL],[hd,hc,ha]),([7,31,wh,wa,wc,wb,wf,wg,wR],[]),([7,31,wh,wa,wc,wb,wf,wg,w2w],[(284,0)]),([7,31,wh,wa,wc,wb,wf,wg,w1F],[hd,hc,ha,(300,0)]),([7,31,wh,wa,wc,wb,ws,we,wg],[hc,ha,hz]),([7,31,wh,wa,wc,wb,ws,wg],[hx,hf,(1024,342595),(1024,411203)]),([7,31,wh,wa,wc,wb,wj,we,wg],[hc,(248,0)]),([7,31,wh,wa,wc,wb,wj,wg],[hp,hq,hI,(109,0),h1E,h1z,hh,hV]),([7,31,wh,wa,wc,wb,wi,we,wg],[hd,hc,ha]),([7,31,wh,wa,wc,wb,wi,wg],[hd,hp,h1e,hq,hI,hn,h1z,(237,0),hh]),([7,31,wh,wa,wc,wb,wq,we,wg],[hc,ha]),([7,31,wh,wa,wc,wb,wq,wg],[hp,hc,hq,hI,hn,h1z,h1I,hu,hE]),([7,31,wh,wa,wc,wb,wV,wg],[hh,h1l]),([7,31,wh,wa,wc,wl,wo,wf,we],[hc,ha,he]),([7,31,wh,wa,wc,wl,wf,we,wg],[(248,0)]),([7,31,wh,wa,wc,wl,wf,wg],[hp,hI,h1z,(1024,246121)]),([7,31,wh,wa,wc,wf,wW,wm],[h1q,hc,hb]),([7,31,wh,wa,wc,wf,we,wm,wg],[hc,hb]),([7,31,wh,wa,wc,wf,wm,wg],[hp,hc,hq,hI,hb,hi,h1p,(178,0),h1z]),([7,31,wh,wa,wE,wb,wd,wf,we],[hc,ha,he]),([7,31,wh,wa,33829,wb,wd,wf,we],[hc,ha,he]),([7,31,wh,wa,33833,wb,wd,wf,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wu,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wf,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wf,wm],[hc,hb,ha,he]),([7,31,wh,wa,wn,wb,wd,ws,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wj,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wi,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,wq,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wd,w1d,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wo,wf,we],[hc,ha,he]),([7,31,wh,wa,wn,wb,wf,we,wg],[hc,ha,hz]),([7,31,wh,wa,wn,wb,wf,wg],[hx,hf,(1024,342595)]),([7,31,wh,wa,wn,wl,wd,wf,we],[ha,he]),([7,31,wh,wa,wn,wd,wf,we,wm],[hc,hb,ha,he,(220,0)]),([7,31,wh,wa,wn,wd,wf,wm],[hx,hT,(61,0),hp,(77,0),hc,hq,hb,hi,h1E,ha,hn,hO,hf]),([7,31,wh,wa,34815,wb,wd,wf,we],[ha,he]),([7,31,wh,wa,w1x,wb,wd,wf,we],[hc,ha,he])]
def b107 : List Row := [([7,31,wh,wa,wb,wd,wu,wA,we],[hb,ha,h1x,he,hD]),([7,31,wh,wa,wb,wd,wf,wA,we],[hb,ha,he,hD]),([7,31,wh,wa,wb,wd,wA],[hb,hm,hu]),([7,31,wh,wa,wb,wd,wA,we],[hp,hI,hb,hi,h1E,ha,hn,(178,0),hj,h1g,(250,0)]),([7,31,wh,wa,wb,wd,wq,wV,we],[hb,ha,hD]),([7,31,wh,wa,wb,wd,wq,we,wO],[hb,ha,hj]),([7,31,wh,wa,wb,wd,wq,wO],[hm,hS,(1024,231910),hu]),([7,31,wh,wa,wb,wd,wq,w1g],[h1c,(1024,37353),(1024,231913),h1N]),([7,31,wh,wa,wb,wf,wq,wg],[hb,h1c,h1N,(1024,247118)]),([7,31,wh,wa,wb,wf,w1c,wg],[hh]),([7,31,wh,wt,wc,wb,wd,wf,we],[hc,hb,ha,he]),([7,31,wh,31752,wc,wb,wd,wf,we],[he]),([7,31,wh,wp,wc,wb,wd,wi,we],[hd]),([7,31,wh,wp,wc,wb,wf,wg],[hx,hf,(1024,411203)]),([7,31,wh,wp,wc,wd,wf,wm],[hx,hw,hf,h1K]),([7,31,wh,w1f,wc,wb,wd,wu],[(1024,377412),h2b]),([7,31,wh,w1f,wc,wb,wd,wi],[hf,hm]),([7,31,wh,w1f,wc,wb,wd,wi,we],[(188,0),hl]),([7,31,wh,w1f,wc,wb,wd,w2u],[]),([7,31,wh,w1f,wc,wb,wf,wg],[(1024,411203),hV]),([7,31,wh,w1t,wc,wb,wd,wi,we],[hd,h1a,hl]),([7,31,wh,wc,wc,wb,wd,wi,we],[hd,hl]),([7,31,wh,wc,wn,wb,wd,wi,we],[hc]),([7,31,wh,wc,w1z,wb,wd,wf,we],[hd,ha,he,hl]),([7,31,wh,wc,w1a,wb,wd,wi,we],[hd,hc,ha,hl]),([7,31,wh,wc,w1W,wb,wd,wi,we],[]),([7,31,wh,wc,wb,wb,wd,wi,we],[]),([7,31,wh,wc,wb,w1o,wd,wi,we],[hD]),([7,31,wh,wc,wb,wl,wd,wi,we],[hD]),([7,31,wh,wc,wb,wY,wd,wi,we],[hd,ha,he,hD]),([7,31,wh,wc,wb,wM,wd,wi,we],[hd,hD]),([7,31,wh,wc,wb,wd,wJ,wi,we],[hb,h1n,hX,hD]),([7,31,wh,wc,wb,wd,wu,wy,we],[hd,hb,ha,h1x,hD]),([7,31,wh,wc,wb,wd,wu,wi,we],[ha,h1x,hD]),([7,31,wh,wc,wb,wd,wu,we],[hY,hA]),([7,31,wh,wc,wb,wd,wu,wO],[(1024,347713),(1024,347718)]),([7,31,wh,wc,wb,wd,wu,w1g],[]),([7,31,wh,wc,wb,wd,262152,we],[hY,hA])]
def t102 : BT := .nd (blockTree b106) [7,31,wh,wa,wb,wM,wd,wq,we] (blockTree b107)
def t103 : BT := .nd t101 [7,31,wh,wa,wc,wb,wf,wg,1028492] t102
def b108 : List Row := [([7,31,wh,wc,wb,wd,262408,we],[hY,hA]),([7,31,wh,wc,wb,wd,wf,wy,we],[hd,hb,ha,hD]),([7,31,wh,wc,wb,wd,wf,wi,we],[ha,hD]),([7,31,wh,wc,wb,wd,wf,wi,wm],[ha,h1x,h1r,hD]),([7,31,wh,wc,wb,wd,ws,wi,we],[ha,hD]),([7,31,wh,wc,wb,wd,wy,we],[hd,hp,h1e,hI,hb,hi,h1E,hn,hj,h1g,(250,0)]),([7,31,wh,wc,wb,wd,wi,wi,we],[ha,hD]),([7,31,wh,wc,wb,wd,wi,wP,we],[he,hD]),([7,31,wh,wc,wb,wd,wi,wq,we],[he,hD]),([7,31,wh,wc,wb,wd,wi,w1A,we],[he,hD]),([7,31,wh,wc,wb,wd,wi,w1G,we],[hD]),([7,31,wh,wc,wb,wd,wi,359754,we],[ha,hD]),([7,31,wh,wc,wb,wd,wi,754423,we],[h1f,hD]),([7,31,wh,wc,wb,wd,wi,wV,we],[hd,hb,h1f,hD]),([7,31,wh,wc,wb,wd,wi,wW,we],[hD]),([7,31,wh,wc,wb,wd,wi,w1c,we],[h1f,hD]),([7,31,wh,wc,wb,wd,wi,we],[hp,hi,h1E,hn,hj,h1g,(250,0)]),([7,31,wh,wc,wb,wd,wi,we,we],[hj]),([7,31,wh,wc,wb,wd,wi,we,wS],[hj]),([7,31,wh,wc,wb,wd,wi,we,w1h],[hj]),([7,31,wh,wc,wb,wd,wi,we,wO],[hd,hj]),([7,31,wh,wc,wb,wd,wi,we,wm],[hj,hD]),([7,31,wh,wc,wb,wd,wi,we,w1g],[hj]),([7,31,wh,wc,wb,wd,wi,we,wL],[hd,hb,ha,hj]),([7,31,wh,wc,wb,wd,wi,we,wR],[hj]),([7,31,wh,wc,wb,wd,wi,we,1047816],[ha,hj]),([7,31,wh,wc,wb,wd,wi,wO],[hm,hu]),([7,31,wh,wc,wb,wd,wi,wm],[(14,0),hp,(98,0),hI,(110,0),(114,0),(118,0),hi,h1E,(153,0),(157,0),hn,(193,0),hj,h1g,hC,ht]),([7,31,wh,wc,wb,wd,wP,we],[hx,hj,hf]),([7,31,wh,wc,wb,wd,w2u,we],[hj]),([7,31,wh,wc,wb,wd,wC,we],[h2m,h2c]),([7,31,wh,wc,wb,wd,wA,we],[hE,hQ]),([7,31,wh,wc,wb,wd,w1A,we],[h1X,h1I,hE,hQ]),([7,31,wh,wc,wb,wd,w1q,we],[hc,hF,hC,hR]),([7,31,wh,wc,wb,wd,753664,we],[hj,hR,h1l,hs,hk]),([7,31,wh,wc,wb,wd,754423,we],[hj,hf,hh]),([7,31,wh,wc,wb,wd,786167,we],[]),([7,31,wh,wc,wb,wd,786431,we],[])]
def b109 : List Row := [([7,31,wh,wc,wb,wo,wi,we],[hx,hm,(1024,50564),h1M]),([7,31,wh,wc,wb,wu,w1e,we],[(1024,592241),hV]),([7,31,wh,wc,wb,wu,wW,we],[hY,hA]),([7,31,wh,wc,wb,wu,we,wg],[h2j,h1y,h1t,hV]),([7,31,wh,wc,wb,wf,wi,we,wg],[hb]),([7,31,wh,wc,wb,wf,wi,wg],[hp,hb,hi,(142,0),hn,h1z,hh]),([7,31,wh,wc,wb,wf,w1e,we],[(1024,592241),hV]),([7,31,wh,wc,wb,wf,we,wg],[hG,hJ,h1t,hV]),([7,31,wh,wc,wb,wf,we,w2o],[(1024,35217),(1024,238913),h1t,hV]),([7,31,wh,wc,wb,wf,wS,wg],[hf,hJ,hV]),([7,31,wh,wc,wb,wf,w1m,wg],[hh,hG,h1t]),([7,31,wh,wc,wb,wf,w1h,wg],[hh]),([7,31,wh,wc,wb,wf,wO,wg],[hG,(1024,341394),h1t,hV]),([7,31,wh,wc,wb,wf,wO,w1D],[hG,(1024,345665),(1024,345670)]),([7,31,wh,wc,wb,wf,wg,w1g],[hG,hJ,h1t,hV]),([7,31,wh,wc,wb,ws,we,wg],[hf,h1t,h2j,h2d]),([7,31,wh,wc,wb,wj,we,wg],[hh,hV,hG,h1y,(1024,607591)]),([7,31,wh,wc,wb,wi,wW,we],[hs]),([7,31,wh,wc,wb,wi,we,wg],[hp,hi,h1z,hJ]),([7,31,wh,wc,wb,wi,wg],[hx,(5,0),(14,0),hp,h1e,(83,0),(87,0),(111,0),hi,(143,0),h1d,(183,0),hJ,h2e,hF,hC,hf,(1024,49540),hh,hU,(1024,246121),h1I,hu,(1024,368881),(1024,396337),hE]),([7,31,wh,wc,wb,wq,we,wg],[hG,hJ,(1024,341394),hE,hQ]),([7,31,wh,wc,wb,wV,we,wg],[hG,h1l,hJ]),([7,31,wh,wc,wl,wf,we,wg],[h1u,hG,(1024,235569),h1t,(1024,607591)]),([7,31,wh,wc,wf,wW,we,wm],[ht,h1S,h1K]),([7,31,wh,wc,wf,we,wm,wg],[hG,h1Q,hJ,h1K,(1024,606534)]),([7,31,wh,wn,wb,wd,wu,we],[hf,h2k,hA,hP]),([7,31,wh,wn,wb,wd,wi,we],[hx,hf,h1M]),([7,31,wh,wn,wb,wf,we,wg],[(1024,33169),hf,(1024,238913),h2d,hV]),([7,31,wh,wn,wd,wf,we,wm],[ha,hL,(1024,33169),hf,(1024,238913),h1S,h1K]),([7,31,wh,w1a,wb,wd,wf,wO],[h1u,h1X,(1024,231750),h1I,(1024,347713),(1024,347718)]),([7,31,wh,wb,wd,wu,wA,we],[h1a,(1024,590193),h1T]),([7,31,wh,wb,wd,wu,w1c,we],[hY,hA]),([7,31,wh,wb,wd,wf,wA,we],[(1024,590193),h1T]),([7,31,wh,wb,wd,wi,w1c,we],[hB,hf,hh]),([7,31,wh,wb,wd,wA,we],[hx,(10,0),hp,h1e,h1p,(185,0),hF,hC,hf,hm,hh,h1A,hU,hu,hs,hk,hE,hQ]),([7,31,wh,wb,wd,wq,we,wO],[(1024,341361),(1024,341394),hE,hQ]),([7,31,wh,wb,wd,wq,we,w1g],[hw,h1c,h1N,hs,hk]),([7,31,wh,wb,wd,wq,wO],[(185,0),(1024,341361),(1024,377166)])]
def t104 : BT := .nd (blockTree b108) [7,31,wh,wc,wb,wo,wu,we] (blockTree b109)
def b110 : List Row := [([7,31,wh,wb,wf,wq,we,wg],[hc,h1c,hG,hJ,h1N]),([7,31,wh,wb,wf,w1c,we,wg],[hG,hJ,h1t,hV]),([7,31,wh,wM,wQ,wf,we],[hb,(1024,37094),(1024,238625)]),([7,31,wh,wM,wJ,wf,we],[hb,hF,hC]),([7,31,993,wa,wc,wb,wd,wf,we],[hc,he]),([7,31,994,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,1000,wa,wc,wb,wd,wf,we],[hc,he]),([7,31,1023,wa,wc,wb,wd,wj,we],[]),([7,31,1023,wa,wc,wl,wd,wf,we],[]),([7,31,1023,wa,wk,wb,wd,wf,we],[he]),([7,31,w1j,wa,wc,wb,wd,wj,we],[]),([7,31,w1j,wa,wc,wl,wd,wf,we],[]),([7,31,w1j,wa,wk,wb,wd,wf,we],[he]),([7,31,2016,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,w1l,wa,wc,wb,wd,wj,we],[]),([7,31,w1l,wa,wc,wl,wd,wf,we],[]),([7,31,w1l,wa,wk,wb,wd,wf,we],[]),([7,31,3040,wa,wc,wb,wd,wf,we],[]),([7,31,4096,wa,wc,wb,wd,wj,we],[hg,hc]),([7,31,4096,wa,wc,wl,wd,wf,we],[hg,ha]),([7,31,4096,wa,wk,wb,wd,wf,we],[hg,he]),([7,31,wI,wa,ww,wc,wb,wf,we],[hg,hd,hb,he]),([7,31,wI,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,wI,wa,wc,wb,wf,we],[hT,hp,hc,hq,ha,hn]),([7,31,5088,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,8192,wa,wc,wb,wd,wj,we],[]),([7,31,8192,wa,wc,wl,wd,wf,we],[]),([7,31,8192,wa,wk,wb,wd,wf,we],[he]),([7,31,9184,wa,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,9184,wc,wb,wd,wf,we],[hY,hA]),([7,31,30653,wa,wc,wd,wf],[hc,ha,h2l,hf]),([7,31,wa,wa,wc,wb,wd,wj,we],[]),([7,31,wa,wa,wc,wl,wd,wf,we],[]),([7,31,wa,wa,wk,wb,wd,wf,we],[he]),([7,31,wa,wp,wc,wb,wd,wj,we],[]),([7,31,wa,wp,wc,wl,wd,wf,we],[]),([7,31,wa,wp,wk,wb,wd,wf,we],[]),([7,31,wa,wH,wc,wb,wd,wf,we],[hg,hc,ha,he])]
def b111 : List Row := [([7,31,wa,ww,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,wa,ww,wc,wb,wd,wf,wm],[hc,ha,he]),([7,31,wa,ww,wc,wb,wd,wf,wg],[hg,ha]),([7,31,wa,ww,wc,wb,wd,ws,we],[hc,ha,he]),([7,31,wa,ww,wc,wb,wd,wj,we],[hg,hc,ha]),([7,31,wa,ww,wc,wb,wd,wi,we],[hc,ha,he]),([7,31,wa,ww,wc,wb,wd,wr,we],[hg,hc,ha]),([7,31,wa,ww,wc,wb,wd,wq,we],[hc,ha,he]),([7,31,wa,ww,wc,wb,wo,wf,we],[hc,ha,he]),([7,31,wa,ww,wc,wb,wf,we,wg],[hc,ha]),([7,31,wa,ww,wc,wb,wf,wg],[hq,hn]),([7,31,wa,ww,wc,wl,wd,wf,we],[hg,ha]),([7,31,wa,ww,wc,wd,wf,we,wm],[hg,hc,ha]),([7,31,wa,ww,wc,wd,wf,wm],[hg,hT,hc,hq,ha,hn,ht]),([7,31,wa,ww,wn,wb,wd,wf,we],[hc,ha,he]),([7,31,wa,ww,wk,wb,wd,wf,we],[hg,ha,he]),([7,31,wa,w1f,wc,wb,wd,wj],[hm,h2b]),([7,31,wa,w1f,wc,wb,wd,wj,we],[]),([7,31,wa,w1f,wc,wl,wd,wf],[h2n]),([7,31,wa,w1f,wc,wl,wd,wf,we],[]),([7,31,wa,w1f,wk,wb,wd,wf],[he,hm,h1R]),([7,31,wa,w1f,wk,wb,wd,wf,we],[he]),([7,31,wa,w1t,wc,wb,wd,wj,we],[]),([7,31,wa,w1t,wc,wl,wd,wf,we],[]),([7,31,wa,w1t,wk,wb,wd,wf,we],[he]),([7,31,wa,33760,wc,wb,wd,wf,we],[hc,ha,he]),([7,31,wa,wc,wc,wb,wd,wj,we],[]),([7,31,wa,wc,wc,wl,wd,wf,we],[]),([7,31,wa,wc,wn,wb,wd,wj,we],[]),([7,31,wa,wc,wn,wl,wd,wf,we],[]),([7,31,wa,wc,wz,wb,wd,wf,we],[hd,he]),([7,31,wa,wc,wk,wb,wd,wu,we],[he]),([7,31,wa,wc,wk,wb,wd,wf,we],[he]),([7,31,wa,wc,wk,wb,wd,wf,wm],[he]),([7,31,wa,wc,wk,wb,wd,wf,wg],[hd,ha,h1r]),([7,31,wa,wc,wk,wb,wd,ws,we],[he]),([7,31,wa,wc,wk,wb,wd,wj,we],[hd,ha]),([7,31,wa,wc,wk,wb,wd,wi,we],[he])]
def t105 : BT := .nd (blockTree b110) [7,31,wa,ww,wc,wb,wd,wu,we] (blockTree b111)
def t106 : BT := .nd t104 [7,31,wh,wb,wQ,wq,we] t105
def t107 : BT := .nd t103 [7,31,wh,wc,wb,wd,w1B,we] t106
def t108 : BT := .nd t100 [7,31,wh,wa,wc,wb,wd,wf,w1y] t107
def b112 : List Row := [([7,31,wa,wc,wk,wb,wd,wv,we],[hd]),([7,31,wa,wc,wk,wb,wf,we,wg],[ha]),([7,31,wa,wc,wk,wb,wf,wg],[hn,hh,h1L]),([7,31,wa,wc,wk,wl,wd,wf,we],[ha]),([7,31,wa,wc,wk,wd,wf,we,wm],[hd,ha]),([7,31,wa,wc,wk,wd,wf,wm],[hd,hp,(157,0),ha,hn,ht]),([7,31,wa,wc,w1a,wb,wd,wj,we],[]),([7,31,wa,wc,w1a,wl,wd,wf,we],[]),([7,31,wa,wc,w1R,wb,wd,wf,we],[he]),([7,31,wa,wc,w1W,wb,wd,wj,we],[]),([7,31,wa,wc,w1W,wl,wd,wf,we],[]),([7,31,wa,wc,66528,wb,wd,wf,we],[]),([7,31,wa,wc,wb,wb,wd,wj,we],[]),([7,31,wa,wc,wb,w1o,wd,wj,we],[]),([7,31,wa,wc,wb,wB,wd,wf,we],[]),([7,31,wa,wc,wb,wl,wd,wu,we],[]),([7,31,wa,wc,wb,wl,wd,wf,we],[]),([7,31,wa,wc,wb,wl,wd,wf,wm],[]),([7,31,wa,wc,wb,wl,wd,wf,wg],[(204,0)]),([7,31,wa,wc,wb,wl,wd,ws,we],[hc]),([7,31,wa,wc,wb,wl,wd,wj,we],[]),([7,31,wa,wc,wb,wl,wd,wi,we],[]),([7,31,wa,wc,wb,wl,wd,wq,we],[]),([7,31,wa,wc,wb,wl,wo,wf,we],[]),([7,31,wa,wc,wb,wl,wf,wg],[hF,hR,(1024,368881)]),([7,31,wa,wc,wb,wY,wd,wj,we],[]),([7,31,wa,wc,wb,w1C,wd,wf,we],[]),([7,31,wa,wc,wb,wM,wd,wj,we],[]),([7,31,wa,wc,wb,wU,wd,wf,we],[]),([7,31,wa,wc,wb,131072,wd,wj,we],[hb]),([7,31,wa,wc,wb,wd,wd,wj,we],[hb]),([7,31,wa,wc,wb,wd,wo,wj,we],[ha]),([7,31,wa,wc,wb,wd,w1v,wj,we],[]),([7,31,wa,wc,wb,wd,wX,wj,we],[ha]),([7,31,wa,wc,wb,wd,wQ,wj,we],[ha]),([7,31,wa,wc,wb,wd,wJ,wj,we],[]),([7,31,wa,wc,wb,wd,wu,wF,we],[]),([7,31,wa,wc,wb,wd,wu,wj,we],[]),([7,31,wa,wc,wb,wd,wF,wf,we],[he])]
def b113 : List Row := [([7,31,wa,wc,wb,wd,wf,wD,we],[ha]),([7,31,wa,wc,wb,wd,wf,wj,we],[]),([7,31,wa,wc,wb,wd,wf,wj,wm],[]),([7,31,wa,wc,wb,wd,wf,wj,wg],[ha,(252,0)]),([7,31,wa,wc,wb,wd,wf,wr,we],[]),([7,31,wa,wc,wb,wd,wf,wv,we],[]),([7,31,wa,wc,wb,wd,wf,w2b,we],[]),([7,31,wa,wc,wb,wd,wf,913403,we],[]),([7,31,wa,wc,wb,wd,ws,wj,we],[]),([7,31,wa,wc,wb,wd,wD,we],[hi,hn]),([7,31,wa,wc,wb,wd,wj,wj,we],[]),([7,31,wa,wc,wb,wd,wj,w2e,we],[]),([7,31,wa,wc,wb,wd,wj,wi,we],[he]),([7,31,wa,wc,wb,wd,wj,wr,we],[]),([7,31,wa,wc,wb,wd,wj,wq,we],[he]),([7,31,wa,wc,wb,wd,wj,wv,we],[]),([7,31,wa,wc,wb,wd,wj,w1G,we],[]),([7,31,wa,wc,wb,wd,wj,w2b,we],[]),([7,31,wa,wc,wb,wd,wj,w2f,we],[he]),([7,31,wa,wc,wb,wd,wj,406508,we],[]),([7,31,wa,wc,wb,wd,wj,w1S,we],[]),([7,31,wa,wc,wb,wd,wj,wV,we],[]),([7,31,wa,wc,wb,wd,wj,wW,we],[]),([7,31,wa,wc,wb,wd,wj,w1u,we],[he]),([7,31,wa,wc,wb,wd,wj,w1c,we],[]),([7,31,wa,wc,wb,wd,wj,we],[hi]),([7,31,wa,wc,wb,wd,wj,we,we],[]),([7,31,wa,wc,wb,wd,wj,we,wS],[]),([7,31,wa,wc,wb,wd,wj,we,w1m],[]),([7,31,wa,wc,wb,wd,wj,we,w1h],[]),([7,31,wa,wc,wb,wd,wj,we,wO],[]),([7,31,wa,wc,wb,wd,wj,we,wm],[]),([7,31,wa,wc,wb,wd,wj,we,wg],[]),([7,31,wa,wc,wb,wd,wj,we,w1g],[]),([7,31,wa,wc,wb,wd,wj,we,w2d],[]),([7,31,wa,wc,wb,wd,wj,we,wL],[]),([7,31,wa,wc,wb,wd,wj,we,wR],[]),([7,31,wa,wc,wb,wd,wj,we,w1F],[])]
def t109 : BT := .nd (blockTree b112) [7,31,wa,wc,wb,wd,wF,we] (blockTree b113)
def b114 : List Row := [([7,31,wa,wc,wb,wd,wj,wg],[hi,(205,0),h1o,hU,(1024,237937)]),([7,31,wa,wc,wb,wd,wi,wr,we],[]),([7,31,wa,wc,wb,wd,wr,we],[hi]),([7,31,wa,wc,wb,wd,wq,wv,we],[]),([7,31,wa,wc,wb,wd,wv,we],[hi,h2c,hE]),([7,31,wa,wc,wb,wd,w1S,we],[hf,(1024,333396)]),([7,31,wa,wc,wb,wo,wj,we],[hm,(1024,342244)]),([7,31,wa,wc,wb,wf,wj,we,wg],[]),([7,31,wa,wc,wb,wf,wj,wg],[hh,(1024,246820),(1024,247118)]),([7,31,wa,wc,wb,wf,we,w2o],[(1024,35057),(1024,342241),h2f]),([7,31,wa,wc,wb,wf,wS,wg],[hf]),([7,31,wa,wc,wb,wf,wg,wR],[hf]),([7,31,wa,wc,wb,ws,we,wg],[h2f,(1024,36081),h2d]),([7,31,wa,wc,wb,wj,wW,we],[hs]),([7,31,wa,wc,wb,wj,we,wg],[h1y]),([7,31,wa,wc,wb,wj,wg],[(151,0),(159,0),h1y,(1024,237937),hF,hC,(1024,36081),hf,h1Y,hh,h1o,hU,(1024,245796),h1I,hu,hE]),([7,31,wa,wc,w1o,wl,wd,wf,we],[he]),([7,31,wa,wc,wB,wd,wf,we],[hi,ha,hn]),([7,31,wa,wc,wl,wl,wd,wf,we],[]),([7,31,wa,wc,wl,68607,wd,wf,we],[]),([7,31,wa,wc,wl,wY,wd,wf,we],[he]),([7,31,wa,wc,wl,w1C,wd,wf,we],[]),([7,31,wa,wc,wl,wM,wd,wf,we],[he]),([7,31,wa,wc,wl,wU,wd,wf,we],[]),([7,31,wa,wc,wl,131072,wd,wf,we],[hb,ha]),([7,31,wa,wc,wl,wd,wd,wf,we],[hb]),([7,31,wa,wc,wl,wd,wo,wf,we],[hb,ha,he]),([7,31,wa,wc,wl,wd,w1v,wf,we],[hb]),([7,31,wa,wc,wl,wd,wX,wf,we],[hb,ha]),([7,31,wa,wc,wl,wd,wQ,wf,we],[hb]),([7,31,wa,wc,wl,wd,wJ,wf,we],[he]),([7,31,wa,wc,wl,wd,203750,wf,we],[hb]),([7,31,wa,wc,wl,wd,wu],[h1k,hN]),([7,31,wa,wc,wl,wd,wu,wf,we],[ha]),([7,31,wa,wc,wl,wd,wu,we],[hi,ha,hn,h1k]),([7,31,wa,wc,wl,wd,wf],[hS,hN]),([7,31,wa,wc,wl,wd,wf,wf,we],[]),([7,31,wa,wc,wl,wd,wf,ws,we],[])]
def b115 : List Row := [([7,31,wa,wc,wl,wd,wf,wi,we],[]),([7,31,wa,wc,wl,wd,wf,wq,we],[]),([7,31,wa,wc,wl,wd,wf,w1G,we],[]),([7,31,wa,wc,wl,wd,wf,w2b,we],[]),([7,31,wa,wc,wl,wd,wf,w2f,we],[hb]),([7,31,wa,wc,wl,wd,wf,wV,we],[ha]),([7,31,wa,wc,wl,wd,wf,wW,we],[]),([7,31,wa,wc,wl,wd,wf,979997,we],[hb,he]),([7,31,wa,wc,wl,wd,wf,w1u,we],[hb]),([7,31,wa,wc,wl,wd,wf,w1c,we],[]),([7,31,wa,wc,wl,wd,wf,we],[hi,h1k]),([7,31,wa,wc,wl,wd,wf,we,we],[]),([7,31,wa,wc,wl,wd,wf,we,wS],[ha]),([7,31,wa,wc,wl,wd,wf,we,w1m],[hb]),([7,31,wa,wc,wl,wd,wf,we,w1h],[]),([7,31,wa,wc,wl,wd,wf,we,wO],[]),([7,31,wa,wc,wl,wd,wf,we,wm],[ha]),([7,31,wa,wc,wl,wd,wf,we,w2y],[]),([7,31,wa,wc,wl,wd,wf,we,wg],[hb]),([7,31,wa,wc,wl,wd,wf,we,w1g],[]),([7,31,wa,wc,wl,wd,wf,we,wL],[]),([7,31,wa,wc,wl,wd,wf,we,wR],[ha]),([7,31,wa,wc,wl,wd,wf,we,w1F],[hb]),([7,31,wa,wc,wl,wd,wf,wm],[hi,(157,0),ha,hn,h1k]),([7,31,wa,wc,wl,wd,wf,wg],[hb,hi,(158,0),hS]),([7,31,wa,wc,wl,wd,ws,we],[hi,hO,h1k,hP]),([7,31,wa,wc,wl,wd,wj],[(1024,37447),hm,(1025,233034)]),([7,31,wa,wc,wl,wd,wj,we],[hb,hi,h1k,(1024,609318)]),([7,31,wa,wc,wl,wd,wi,we],[hi,h1k]),([7,31,wa,wc,wl,wd,wq],[hS,hN,hH]),([7,31,wa,wc,wl,wd,wq,we],[hi,hS,hE,hQ,(1024,609318)]),([7,31,wa,wc,wl,wd,wV],[hS,hN]),([7,31,wa,wc,wl,wd,wV,we],[(1024,36423)]),([7,31,wa,wc,wl,wo,wf],[h1J,hK,(1025,37350),(1025,37449)]),([7,31,wa,wc,wl,wo,wf,we],[hx,hi,hK,hm]),([7,31,wa,wc,wl,wf,wW],[hS,hN]),([7,31,wa,wc,wl,wf,wW,we],[hS]),([7,31,wa,wc,wl,wf,we,wg],[hs])]
def t110 : BT := .nd (blockTree b114) [7,31,wa,wc,wl,wd,wf,wj,we] (blockTree b115)
def t111 : BT := .nd t109 [7,31,wa,wc,wb,wd,wj,wm] t110
def b116 : List Row := [([7,31,wa,wc,wd,wf,wj,we,wm],[hb]),([7,31,wa,wc,wd,wf,wj,wm],[hb,hi,(198,0),ht]),([7,31,wa,wc,wd,wf,979997],[hc,(1024,496677),hN]),([7,31,wa,wc,wd,wf,979997,we],[hc,hN]),([7,31,wa,wc,wd,wf,wS,wm],[hb,ht]),([7,31,wa,wc,wd,wf,wm],[hb,ht,hf]),([7,31,wa,wc,wd,wf,wm,1017951],[hb,ht]),([7,31,wa,wc,wd,wf,wm,wR],[(26,0),hb,ht]),([7,31,wa,wc,wd,ws,we,wm],[ha,h1B,(1024,606435),h1K]),([7,31,wa,wc,wd,ws,wm],[hb,hn,h1Z,hC,(1024,246820),h1D]),([7,31,wa,wc,wd,wj,w1u,we],[]),([7,31,wa,wc,wd,wj,we,wm],[h1B]),([7,31,wa,wc,wd,wi,wm],[hb,ht,hf]),([7,31,wa,wc,wd,wq,wm],[hb,ht,hf,hH]),([7,31,wa,wc,wd,wV,wm],[ht,hf]),([7,31,wa,wc,wo,wf,we,wm],[(1024,35058),(1024,342241),(1024,606435)]),([7,31,wa,wc,wf,wW,wm],[ht,hf]),([7,31,wa,wc,wf,wm,wg],[h1Q,hf,h2g,(1025,232020)]),([7,31,wa,wn,wk,wb,wd,wf,we],[]),([7,31,wa,wn,wb,wl,wd,wf,we],[]),([7,31,wa,wn,wb,wd,wf,wj,we],[]),([7,31,wa,wn,wb,wd,wj,we],[hf,(1024,342244)]),([7,31,wa,wn,wb,wf,we,wg],[h1U,h1W]),([7,31,wa,wn,wl,wd,wf,we],[(1024,33254)]),([7,31,wa,wn,wd,wf,we,wm],[hL,h1U]),([7,31,wa,wn,wd,wf,wm],[h1Z,hC,h1L,h1D]),([7,31,wa,wz,wb,wd,wf,we],[hp,hi,ha,hn]),([7,31,wa,wk,wk,wb,wd,wf,we],[he]),([7,31,wa,wk,34815,wb,wd,wf,we],[he]),([7,31,wa,wk,w1a,wb,wd,wf,we],[hc,he]),([7,31,wa,wk,w1R,wb,wd,wf,we],[he]),([7,31,wa,wk,w1W,wb,wd,wf,we],[he]),([7,31,wa,wk,wb,wb,wd,wf,we],[he]),([7,31,wa,wk,wb,w1o,wd,wf,we],[he]),([7,31,wa,wk,wb,wl,wd,wf,we],[ha,he]),([7,31,wa,wk,wb,wY,wd,wf,we],[he]),([7,31,wa,wk,wb,wM,wd,wf,we],[he]),([7,31,wa,wk,wb,wU,wd,wf,we],[he])]
def b117 : List Row := [([7,31,wa,wk,wb,wd,wd,wf,we],[hb,he]),([7,31,wa,wk,wb,wd,wo,wf,we],[ha,he]),([7,31,wa,wk,wb,wd,w1v,wf,we],[hb,he]),([7,31,wa,wk,wb,wd,wX,wf,we],[hb,ha,he]),([7,31,wa,wk,wb,wd,wQ,wf,we],[ha,he]),([7,31,wa,wk,wb,wd,169957,wf,we],[he]),([7,31,wa,wk,wb,wd,wJ,wf,we],[hb,he]),([7,31,wa,wk,wb,wd,wu,wf,we],[ha,he]),([7,31,wa,wk,wb,wd,wu,we],[hi,ha,hn]),([7,31,wa,wk,wb,wd,wf,wf,we],[ha]),([7,31,wa,wk,wb,wd,wf,ws,we],[ha,he]),([7,31,wa,wk,wb,wd,wf,wj,we],[hb,ha]),([7,31,wa,wk,wb,wd,wf,wi,we],[ha,he]),([7,31,wa,wk,wb,wd,wf,wq,we],[ha,he]),([7,31,wa,wk,wb,wd,wf,wv,we],[ha]),([7,31,wa,wk,wb,wd,wf,w1G,we],[ha]),([7,31,wa,wk,wb,wd,wf,w2f,we],[hb,ha,he]),([7,31,wa,wk,wb,wd,wf,wV,we],[ha]),([7,31,wa,wk,wb,wd,wf,wW,we],[ha]),([7,31,wa,wk,wb,wd,wf,w1u,we],[ha,he]),([7,31,wa,wk,wb,wd,wf,w2x,we],[ha]),([7,31,wa,wk,wb,wd,wf,w1c,we],[hb,ha]),([7,31,wa,wk,wb,wd,wf,we],[hi,ha,hn]),([7,31,wa,wk,wb,wd,wf,we,we],[ha]),([7,31,wa,wk,wb,wd,wf,we,wS],[ha]),([7,31,wa,wk,wb,wd,wf,we,w1m],[hb,ha]),([7,31,wa,wk,wb,wd,wf,we,w1h],[ha]),([7,31,wa,wk,wb,wd,wf,we,wO],[ha]),([7,31,wa,wk,wb,wd,wf,we,1017825],[ha]),([7,31,wa,wk,wb,wd,wf,we,wm],[ha]),([7,31,wa,wk,wb,wd,wf,we,wg],[hb,ha]),([7,31,wa,wk,wb,wd,wf,we,w1g],[ha]),([7,31,wa,wk,wb,wd,wf,we,wL],[ha]),([7,31,wa,wk,wb,wd,wf,we,wR],[ha]),([7,31,wa,wk,wb,wd,wf,we,w1F],[hb,ha]),([7,31,wa,wk,wb,wd,wf,wm],[ha,hC]),([7,31,wa,wk,wb,wd,wf,wg],[hb,hi,(150,0),ha,hn,h1j,hU]),([7,31,wa,wk,wb,wd,ws,we],[hx,(61,0),hp,hq,hi,ha,hn,hO,(221,0),hf,(1024,609505),hP])]
def t112 : BT := .nd (blockTree b116) [7,31,wa,wk,wb,131072,wd,wf,we] (blockTree b117)
def b118 : List Row := [([7,31,wa,wk,wb,wd,wi,we],[hi,ha,hn]),([7,31,wa,wk,wb,wd,wq,we],[hi,ha,hn,hE,(1024,609505)]),([7,31,wa,wk,wb,wd,wv,we],[hi,hh,h2c,hE]),([7,31,wa,wk,wb,wd,wV,we],[hh,h1R]),([7,31,wa,wk,wb,wo,wf,we],[hx,hm,(1024,609505)]),([7,31,wa,wk,wb,wf,wW,we],[hb,(1024,342055)]),([7,31,wa,wk,wb,wf,we,wg],[hb,hi,(1024,234545)]),([7,31,wa,wk,wb,wf,wg],[hx,(119,0),hi,(151,0),(1024,234545),h1W,hC,hR,hf,(1024,49377),h1j,hh,(1024,234865),hU,(1024,245793),h2a,h1h]),([7,31,wa,wk,wl,wd,wf],[hS,hm,(1025,229866)]),([7,31,wa,wk,wl,wd,wf,we],[hb,hi,h1k,(1024,37193),(1024,342057)]),([7,31,wa,wk,wd,wf,w1u,we],[hb]),([7,31,wa,wk,wd,wf,we,wm],[hb,hi]),([7,31,wa,wb,wd,wf,wv,we],[h1c]),([7,31,wa,wb,wd,wf,w2x,we],[hf]),([7,31,wa,wb,wd,wj,wq,we],[ha,h1c,(1024,231758),(1024,247118)]),([7,31,wa,wb,wd,wj,wv,we],[hh,h1c]),([7,31,wa,wb,wd,wj,w1c,we],[hh]),([7,31,wa,wb,wd,wA,we],[hf,hk]),([7,31,wa,wl,wd,wf,wq],[hS,hN,hZ]),([7,31,wa,wl,wd,wf,wq,we],[h1c,(1024,37353),(1024,39246),(1024,235854)]),([7,31,wa,wl,wd,wf,w1c],[h2n,hN]),([7,31,wa,wl,wd,wf,w1c,we],[h1k]),([7,31,wa,wM,wd,wq,we],[hf,hk]),([7,31,wa,wd,wf,wq,wm],[hc,hb,ht,hf,hZ]),([7,31,wa,wd,wf,w1c,wm],[hc,ht,hf]),([7,31,wp,ww,wc,wb,wd,wf,we],[]),([7,31,wp,wc,wb,wd,wj,we],[(1024,598418),hf,hm]),([7,31,wp,wc,wb,wf,we,wg],[h1Q,h2d]),([7,31,wp,wc,wl,wd,wf],[h1J,hS,(1025,41550)]),([7,31,wp,wc,wl,wd,wf,we],[h1k,hm,hP]),([7,31,wp,wc,wd,wf,we,wm],[ht,h1K]),([7,31,wp,wc,wd,wf,wm],[ht,hC,h2l]),([7,31,wp,wk,wb,wd,wf,we],[hm,hP]),([7,31,wH,wc,wb,wd,wf,we],[hT,hd,hp,hb,hi,ha,hn]),([7,31,ww,wc,wb,wd,wX,wf,we],[hd,hb,ha,he]),([7,31,ww,wc,wb,wd,wf,wi,we],[hd,hb,ha,he]),([7,31,ww,wc,wb,wd,wf,we,wL],[hd,hb,ha]),([7,31,ww,wc,wb,wd,wf,we,wR],[hd,hb,ha])]
def b119 : List Row := [([7,31,ww,wc,wb,wd,wi],[hm,hu,h2h]),([7,31,ww,wc,wb,wd,wi,we],[hd,hp,hb,hi,ha,hn]),([7,31,w1f,wc,wb,wd,wj],[h2b,hW]),([7,31,w1f,wc,wb,wd,wi],[hf,hu]),([7,31,wc,wk,wb,wd,wf,wi,we],[ha]),([7,31,wc,wk,wb,wd,wi,we],[hi,(149,0),hn,hf,hE]),([7,31,wc,wb,wl,wd,wf,wi,we],[]),([7,31,wc,wb,wl,wd,wi,we],[(157,0),hF,hf,(1024,368881)]),([7,31,wc,wb,wd,w1v,wu,we],[h1l,h1P]),([7,31,wc,wb,wd,wu,wF,we],[h1T,h1S,hA,hV]),([7,31,wc,wb,wd,wu,wj,we],[hY,h1T,h1S,hA,hV]),([7,31,wc,wb,wd,wu,we,wR],[hY]),([7,31,wc,wb,wd,wF,we],[hA,hW]),([7,31,wc,wb,wd,wf,wj,wi,we],[]),([7,31,wc,wb,wd,wf,wi,wr,we],[]),([7,31,wc,wb,wd,wj,wi,we],[hq,(158,0),hn,(1024,231812)]),([7,31,wc,wb,wd,wj,wr,we],[hA,hh]),([7,31,wc,wb,wd,wj,we],[hA,hW]),([7,31,wc,wb,wd,wj,we,w1m],[hA,hh,hs]),([7,31,wc,wb,wd,wj,we,w1h],[hA,hh]),([7,31,wc,wb,wd,wj,we,w2d],[hh,hA]),([7,31,wc,wb,wd,wj,wS],[hm,hA,(1025,233038)]),([7,31,wc,wb,wd,w2e,we],[hf,hA]),([7,31,wc,wb,wd,wy,we],[hf,hk]),([7,31,wc,wb,wd,wi,wr,we],[hq,hf]),([7,31,wc,wb,wd,wi,we],[hf,hk]),([7,31,wc,wb,wd,wi,we,wS],[hf,hm]),([7,31,wc,wb,wd,wi,we,wR],[hf,hk]),([7,31,wc,wb,wd,wi,wS],[hm,hk,h2h]),([7,31,wc,wb,wd,wi,wm],[hk,hf,h2o]),([7,31,wc,wb,wd,wP,we],[hk,hu]),([7,31,wc,wb,wd,754423,we],[hf,hk]),([7,31,wc,wb,wd,w1S,we],[(1024,333396),hA]),([7,31,wc,wb,wo,wj,we],[hW,hA,(1025,233038),h2p]),([7,31,wc,wb,wo,wi,we],[hk,hu,h1D,(1025,331151),h2h]),([7,31,wc,wb,w1v,wX,wf,we],[ht,hf,h1A,(1024,244035),h1P]),([7,31,wc,wb,w1v,wf,we,wg],[ht,hJ,(1024,609507)]),([7,31,wc,wb,wQ,wj,we],[hQ,hA])]
def t113 : BT := .nd (blockTree b118) [7,31,ww,wc,wb,wd,wj] (blockTree b119)
def t114 : BT := .nd t112 [7,31,wa,wk,wb,wd,wj,we] t113
def t115 : BT := .nd t111 [7,31,wa,wc,wd,wu,wm] t114
def b120 : List Row := [([7,31,wc,wb,wf,wj,we,wg],[hG,hJ,h1h,hV]),([7,31,wc,wb,wf,we,w1m,wg],[h1Q,h2d]),([7,31,wc,wb,wf,we,wg,w2v],[h1Q,h2f]),([7,31,wc,wb,wf,we,wg,wR],[hG,hJ,h1t]),([7,31,wc,wb,wj,wW,we],[hA,hW]),([7,31,wc,wb,wj,we,wg],[hV,hh,(1024,333394),h1h,(1025,367188)]),([7,31,wc,wb,wi,wW,we],[hf,hk]),([7,31,wc,wb,wi,we,wg],[hf,hh]),([7,31,wc,wl,wd,wf,wi,we],[(1024,39273)]),([7,31,wc,wl,wd,wf,we,w1m],[hS,hs,hP]),([7,31,wc,wl,wd,wf,we,w1h],[hS]),([7,31,wc,wl,wd,wf,w1m],[(1024,603495),hS,(1025,41550)]),([7,31,wc,wl,wd,wf,w1h],[(1024,603495),hS]),([7,31,wc,wl,wd,wj,we],[ho,(1024,609639)]),([7,31,wc,wM,wd,wj,we],[hE,hA]),([7,31,wc,wM,wd,wi,we],[hf,hk,hH]),([7,31,wc,wd,w1v,wf,we,wm],[ht,h1l,(1024,606435)]),([7,31,wc,wd,wJ,wj,we],[hU,hA]),([7,31,wc,wd,wf,wj,we,wm],[hc,h1S,ht,hG]),([7,31,wc,wd,wf,wi,wm],[hc,ht,hf]),([7,31,wc,wd,wf,we,w1m,wm],[hb,ht,h1K]),([7,31,wc,wd,wf,we,wm,wR],[hG,h1K]),([7,31,wc,wd,wf,w1m,wm],[hc,hn,ht,hC,h2l]),([7,31,wc,wd,wf,w1h,wm],[hc,ht,hf]),([7,31,wc,wd,wj,w1u,we],[(1024,598418),hW]),([7,31,wc,wd,wi,w1u,we],[hf,hk]),([7,31,wc,wd,wi,we,wm],[hf,hh]),([7,31,wc,wd,wi,wm],[hx,hq,ht,hf,(1024,368882),(1025,35060),h1D,hH,(1025,408146)]),([7,31,wn,wb,wd,wj,we],[hA,hW,h2p]),([7,31,wn,wb,wd,wi,we],[hk,hu,(1025,331151)]),([7,31,wk,wb,wd,wf,wi,we],[hb]),([7,31,wk,wb,wd,wf,we,w1m],[hs,h1u,hP]),([7,31,wk,wb,wd,wf,we,w1h],[hb,hh]),([7,31,wk,wb,wd,wj,we],[hb,ho,hW]),([7,31,wb,wM,wd,wj,we],[hF,hA]),([7,31,wb,wM,wd,wi,we],[hF,hf,h1F]),([7,31,wb,wd,wQ,wj,we],[h1A,hA]),([7,31,wb,wd,wj,wq,we],[h1T,(1024,377414),hs,hk]),([7,31,wb,wd,wj,wv,we],[hc,h1T,(1024,377414),hs,h1S,h2q])]
def b121 : List Row := [([7,31,wb,wd,wi,w1c,we],[hf,hk]),([7,1023,wa,wc,wb,wd,ws],[hu,hf]),([7,1023,wa,wn,wb,wd,wf],[(1024,247265),hf]),([7,1023,wc,wb,wd,ws,we],[hf,ho]),([7,1023,wn,wb,wd,wf,we],[hf,ho]),([7,wa,wp,ww,wc,wb,wd,wf,we],[(188,0),h1s,hl]),([7,wa,wp,wc,wk,wb,wd,wf,we],[(80,0),h1s]),([7,wa,wp,wc,wb,wl,wd,wf,we],[]),([7,wa,wp,wc,wb,wd,wf,wj,we],[hr]),([7,wa,wp,wc,wb,wd,wj,we],[(137,0),hh,hy]),([7,wa,wp,wc,wl,wd,wf],[hN,hS,h2r]),([7,wa,wp,wc,wl,wd,wf,we],[(137,0),h1k,(1024,39502)]),([7,wa,wp,wc,wd,wf,wm],[hv,hf,ht]),([7,wa,wp,wk,wb,wd,wf,we],[(137,0),hr,(177,0),hh,hy]),([7,wa,w1f,wc,wb,wd,ws],[hu,hf]),([7,wa,w1f,wn,wb,wd,wf],[hf,(1024,247265)]),([7,wa,wc,wn,wk,wb,wd,wf,we],[hB,hl]),([7,wa,wc,wn,wb,wl,wd,wf,we],[]),([7,wa,wc,wn,wb,wd,wf,wj,we],[hw]),([7,wa,wc,wn,wb,wd,wj,we],[(145,0),h1d,hh,h2m,hQ]),([7,wa,wc,wn,wl,wd,wf,we],[hQ,(1024,609318)]),([7,wa,wc,wn,wd,wf,wm],[h1a,ht,hf,hH]),([7,wa,wc,wb,wl,wd,wo,wf,we],[h1w,h1C,(288,0)]),([7,wa,wc,wb,wl,wd,wf,ws,we],[(288,0)]),([7,wa,wc,wb,wl,wd,ws,we],[(74,0),h1e,(145,0),(157,0),hB,(233,0),hF,hf]),([7,wa,wc,wb,wl,wo,wf],[(1024,231910),hN,h1G,h1V]),([7,wa,wc,wb,wl,wo,wf,we],[(10,0),hN,hF,hR]),([7,wa,wc,wb,wd,w1B,we],[hw,hf,hk]),([7,wa,wc,wb,wd,wf,ws,wj,we],[(288,0)]),([7,wa,wc,wb,wd,ws,wj,we],[(130,0),hv,h1p,(154,0),(198,0),hB,(233,0),(242,0)]),([7,wa,wc,wb,wd,ws,we],[hw,hf,hk]),([7,wa,wc,wb,wd,ws,we,wS],[(26,0),hw,h1P,ho]),([7,wa,wc,wb,wd,ws,we,1024287],[(26,0),hw,h1P,hY]),([7,wa,wc,wb,wd,ws,we,wR],[(26,0),hw,h1P,hY]),([7,wa,wc,wb,wd,ws,wm],[hw,hk,hf,h2o]),([7,wa,wc,wb,wd,ws,wL],[h1P,hf]),([7,wa,wc,wb,wd,wP,we],[hw,(1024,609507),hh]),([7,wa,wc,wb,wd,w1d,we],[hw,hf,hM,hH])]
def t116 : BT := .nd (blockTree b120) [7,31,wb,wd,wj,w1c,we] (blockTree b121)
def b122 : List Row := [([7,wa,wc,wb,wo,wf,wj,we],[h1h,(1024,231758),(1024,231812)]),([7,wa,wc,wb,wo,wf,we,wS],[(26,0),hm,(1024,603363)]),([7,wa,wc,wb,wo,wf,we,wR],[(26,0),hm]),([7,wa,wc,wb,wo,wf,wS],[(1024,496867),hm,h2h]),([7,wa,wc,wb,wo,wf,wR],[hy,hm]),([7,wa,wc,wb,wo,ws,we],[hk,(1024,609507),h1D]),([7,wa,wc,wb,wQ,wj,we],[hh,hs,h1G]),([7,wa,wc,wb,wf,wj,wg],[hJ,hh,(1025,41553)]),([7,wa,wc,wb,wf,wS,wg],[hf,hJ]),([7,wa,wc,wb,wf,wg,wR],[hf,hJ]),([7,wa,wc,wb,ws,wW,we],[hf,hk]),([7,wa,wc,wb,wj,wW,we],[hs,hh]),([7,wa,wc,wb,wj,we,wg],[hh,hf,h1h,(1025,39508)]),([7,wa,wc,wb,wj,wg],[(10,0),hh,(1024,407601),h1G,(1025,39508),(1025,42577),(1025,375185)]),([7,wa,wc,wl,wo,wf],[(10,0),h1J,hK,hN,(1025,229873),(1025,233041),hH,hZ,(1025,366063),h2r]),([7,wa,wc,wl,wo,wf,we],[(10,0),(11,0),(13,0),(87,0),(99,0),(103,0),(107,0),(151,0),(155,0),(195,0),(199,0),hK,(1024,35401),hF,(1024,35142),hR,(1024,38386),(1024,41554),hm,(1024,50662),hy,hs,(1024,496690),hE,(1024,508966),ho,h1h,(1024,607273)]),([7,wa,wn,wk,wb,wd,wf,we],[(58,0),(137,0),(149,0),hr,(177,0),(186,0),hj,h1g,(250,0)]),([7,wa,wn,wb,wl,wd,wf,we],[(157,0),hR,hf]),([7,wa,wn,wb,wd,wu,we],[hf,hM]),([7,wa,wn,wb,wd,wf,wj,we],[hv,(198,0),hf,h1h]),([7,wa,wn,wb,wd,wf,we],[hf,hM]),([7,wa,wn,wb,wd,wf,we,wS],[(26,0),h1U,ho]),([7,wa,wn,wb,wd,wf,we,1016895],[(26,0),hM,ho]),([7,wa,wn,wb,wd,wf,we,wR],[(26,0),h1U]),([7,wa,wn,wb,wd,wf,wm],[hM,hf,h2o]),([7,wa,wn,wb,wd,wf,wL],[hM,hf]),([7,wa,wn,wb,wd,ws,we],[hk,hu,ho]),([7,wa,wn,wb,wd,wj,we],[(6,0),(103,0),(151,0),(159,0),hf,h2m,hF,hC,hR,hh,(1024,232946),hU,h1l,(1024,243011),hy,(1024,509156),ho,h1h]),([7,wa,wn,wb,wd,wi,we],[hf,hM]),([7,wa,wn,wb,wd,wq,we],[hf,hM]),([7,wa,wn,wb,wd,w1d,we],[hM,hf,(1024,247265),(1024,493810),ho,hH]),([7,wa,wn,wb,wd,w1G,we],[hR,hf,h1F]),([7,wa,wn,wb,wd,wV,we],[hf,hM]),([7,wa,wn,wb,wo,wf,we],[(1024,342241),hk,h1D,(1025,331151)]),([7,wa,wn,wb,wf,wW,we],[hf,hM]),([7,wa,wn,wd,wf,w1G,we],[hf,hM,hZ]),([7,wa,wn,wd,wf,w1u,we],[hf,hM]),([7,wa,wn,wd,wf,we,wm],[hf,hh,(1024,509153),h2g])]
def b123 : List Row := [([7,wa,wb,wM,wd,ws,we],[hF,hf,h1F]),([7,wa,wb,wd,wf,w1d,we],[hr,hf,hM,hZ]),([7,wa,wb,wd,wf,w2x,we],[hf,hs]),([7,wa,wb,wd,ws,wq,we],[hr,hf,hk]),([7,wa,wb,wd,ws,w1d,we],[hr,(177,0),hk,hu,h2f,ho,hZ]),([7,wa,wb,wd,ws,w1c,we],[hr,hf,hk]),([7,wp,ww,wc,wb,wd,wf,we],[hi,(142,0),ha,hn,(178,0),hj,h1g,(250,0),hm]),([7,wp,wc,wb,wd,wf,we,wS],[hm]),([7,wp,wc,wb,wd,ws,we],[hk,hP]),([7,wp,wc,wb,wd,wi,we],[hf,hk]),([7,wc,wn,wb,wd,wi,we],[hf,hM,hH]),([7,wc,wb,w1o,wd,wj,we],[(1024,598065),(1024,609319)]),([7,wc,wb,wY,wd,wj,we],[hh,hs,(1025,231815),(1025,360945),(1025,375185)]),([7,wc,wb,wd,wf,we,wS,w1m],[hv,hs]),([7,wc,wb,wd,ws,wj,we],[(177,0),hY,(1024,377412),hs,hk]),([7,wc,wb,wd,ws,w2e,we],[hf,hY]),([7,wc,wb,wd,ws,wi,we],[hr,hf,hk]),([7,wc,wb,wd,ws,wP,we],[hr,(177,0),hk,hu,h2f,hY]),([7,wc,wb,wd,ws,we,w1m],[hv,hk,hP]),([7,wc,wb,wd,ws,we,w1h],[hv,hf,hk]),([7,wc,wb,wd,ws,we,wL],[ho,hf]),([7,wc,wb,wd,ws,we,wR],[hY,hP]),([7,wc,wb,wd,wi,wP,we],[hr,hf,hk]),([7,wc,wb,wd,wi,we,wS],[hf,hs]),([7,wc,wb,wd,wi,we,wR],[hf,hs]),([7,wn,wb,wd,wf,wi,we],[hf,hM]),([7,wn,wb,wd,wf,we,w1h],[hf,hM]),([7,wn,wb,wd,wf,we,wL],[hf,ho]),([8,0,31,wh,wa,wc,wb,wd,wf,we],[hv,h1s,(280,0),h1H]),([8,1,31,wh,wa,wc,wb,wd,wf,we],[]),([8,2,31,wh,wa,wc,wb,wd,wf,we],[]),([8,2,wh,wa,wc,wb,wd,wf,we],[hd,hp,hc,hq,ha,hn,he,hO,hh]),([8,4,31,wh,wa,wc,wb,wd,wf,we],[]),([8,8,31,wh,wa,wc,wb,wd,wf,we],[]),([8,31,31,wh,wa,wc,wb,wd,wf,we],[]),([8,31,wh,1023,wa,wc,wb,wd,wf,we],[hb,he,hz,h1H]),([8,31,wh,w1j,wa,wc,wb,wd,wf,we],[hd,hb,hw,he,hz,h1H]),([8,31,wh,w1l,wa,wc,wb,wd,wf,we],[hd,hb,he,hz])]
def t117 : BT := .nd (blockTree b122) [7,wa,wn,wd,wf,wm] (blockTree b123)
def t118 : BT := .nd t116 [7,wa,wc,wb,wd,w1S,we] t117
def b124 : List Row := [([8,31,wh,8192,wc,wb,wd,wf,we],[hd,hY,hA,ho,(1024,609614),(1024,609646),(1024,609678)]),([8,31,wh,wa,wa,wc,wb,wd,wf,we],[hd,hb,he,hz,h1H]),([8,31,wh,wa,wp,wc,wb,wd,wf,we],[hc,hb,he,hz]),([8,31,wh,wa,w1f,wc,wb,wd,wf],[hb,he,hz,hm,hu,hy]),([8,31,wh,wa,w1f,wc,wb,wd,wf,we],[hb,he,(244,0),hz,h1H]),([8,31,wh,wa,w1t,wc,wb,wd,wf,we],[hc,hb,h1x,he,hz,h1H]),([8,31,wh,wa,wc,wc,wb,wd,wf,we],[hc,he,hz,h1H]),([8,31,wh,wa,wc,wn,wb,wd,wf,we],[hc,hb,he,hz]),([8,31,wh,wa,wc,w1a,wb,wd,wf,we],[hc,hb,he,hz,h1H]),([8,31,wh,wa,wc,w1W,wb,wd,wf,we],[hc,he,hz]),([8,31,wh,wa,wc,wb,wb,wd,wf,we],[hc,he,hz]),([8,31,wh,wa,wc,wb,w1o,wd,wf,we],[hc,he,hz,h1i]),([8,31,wh,wa,wc,wb,wl,wd,wf,we],[hc,h1n,(200,0),he,hz,h1i]),([8,31,wh,wa,wc,wb,wY,wd,wf,we],[hd,hc,he,hz,h1i]),([8,31,wh,wa,wc,wb,wM,wd,wf,we],[hc,he,hz,h1i]),([8,31,wh,wa,wc,wb,wd,wJ,wf,we],[hc,ha,hX,h1f,hz,h1i]),([8,31,wh,wa,wc,wb,wd,wu],[ha,hm,hu]),([8,31,wh,wa,wc,wb,wd,wu,wf,we],[hc,ha,he,(248,0),hz,h1i]),([8,31,wh,wa,wc,wb,wd,wu,we],[hp,hc,hq,hI,h1p,ha,hn,h1d,he,hO,(226,0),(249,0),hl,(305,0),(314,0),hm]),([8,31,wh,wa,wc,wb,wd,wf],[ha,hy,hm]),([8,31,wh,wa,wc,wb,wd,wf,wf,we],[hc,ha,he,h1i]),([8,31,wh,wa,wc,wb,wd,wf,ws,we],[hc,ha,he,hz,h1i]),([8,31,wh,wa,wc,wb,wd,wf,wi,we],[hd,hc,ha,he,hz,h1i]),([8,31,wh,wa,wc,wb,wd,wf,wq,we],[hc,ha,he,hz,h1i]),([8,31,wh,wa,wc,wb,wd,wf,w1G,we],[hc,ha,he,h1i]),([8,31,wh,wa,wc,wb,wd,wf,wV,we],[hc,ha,he,(284,0),h1i]),([8,31,wh,wa,wc,wb,wd,wf,wW,we],[hc,ha,he,h1i]),([8,31,wh,wa,wc,wb,wd,wf,w1c,we],[hc,ha,he,(284,0),h1i]),([8,31,wh,wa,wc,wb,wd,wf,we],[hp,hc,hq,hI,h1p,ha,hn,h1d,he,hO,(226,0),hl,(305,0),(314,0),hm]),([8,31,wh,wa,wc,wb,wd,wf,we,we],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,wS],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,w1h],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,wO],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,wm],[hc,ha,he,hl,h1i]),([8,31,wh,wa,wc,wb,wd,wf,we,w1g],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,wL],[hd,hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,we,wR],[hc,ha,he,hl]),([8,31,wh,wa,wc,wb,wd,wf,wO],[hm,hS,(1024,231910),hu,(1024,511553),(1024,511558)])]
def b125 : List Row := [([8,31,wh,wa,wc,wb,wd,wf,w1g],[(1024,49732),h2n,(1024,232009),h2a,(1024,328270),h1R]),([8,31,wh,wa,wc,wb,wd,ws],[hd,ha,hu,hy,(1025,37449),(1025,496212)]),([8,31,wh,wa,wc,wb,wd,ws,we],[hx,hT,(61,0),hp,(77,0),hc,hq,hI,hi,h1p,ha,hn,h1d,he,hO,(273,0),(277,0),hl,(305,0),hf,hP,hm]),([8,31,wh,wa,wc,wb,wd,wi],[hd,hm,hu,h2r,h2h]),([8,31,wh,wa,wc,wb,wd,wi,we],[hd,hp,h1e,hc,hq,hI,h1p,ha,hn,h1d,(185,0),(189,0),he,hO,(226,0),hl,(305,0),(314,0),hf,hm,hh]),([8,31,wh,wa,wc,wb,wd,wq],[ha,hy,hm,h1G,hH]),([8,31,wh,wa,wc,wb,wd,wq,we],[hp,hc,hq,hI,h1p,ha,hn,h1d,(193,0),he,hO,(226,0),hl,(305,0),(314,0),(1024,505201),hE,hQ]),([8,31,wh,wa,wc,wb,wd,wV],[ha,hy,hm]),([8,31,wh,wa,wc,wb,wd,wV,we],[hc,ha,hl,hf,hh]),([8,31,wh,wa,wc,wb,wo,wf],[hc,ha,he,hu,hy]),([8,31,wh,wa,wc,wb,wo,wf,we],[hx,hT,(61,0),hp,(77,0),hc,hq,hI,hi,ha,hn,h1d,he,hO,(273,0),(277,0),hl,(305,0),hm,hu]),([8,31,wh,wa,wc,wb,wJ,wf],[hy,hC,h1G,h1V]),([8,31,wh,wa,wc,wb,wf,wW],[hy,hm]),([8,31,wh,wa,wc,wb,wf,wW,we],[hc,ha,hm,hs]),([8,31,wh,wa,wc,wb,wf,we,wg],[hp,hc,hq,hI,ha,hn,(285,0),hs]),([8,31,wh,wa,wc,wb,wf,wg],[hx,(5,0),h1m,hp,h1e,(83,0),hq,hI,(107,0),(111,0),(143,0),hn,(183,0),h1z,(231,0),(239,0),hJ,h2e,hF,hC,hR,hf,hm,hh,hU,h1I,hu,h2a,hs,hE,h1h]),([8,31,wh,wa,wn,wb,wd,wf],[ha,hu,hy,(1025,37350),(1025,496212)]),([8,31,wh,wa,wn,wb,wd,wf,we],[hx,hT,(61,0),hp,(77,0),hc,hq,hi,ha,hn,h1d,he,hO,(273,0),(277,0),hf,hu]),([8,31,wh,wa,wb,wd,wf,wq],[hb,hm,hu,h1V,hZ]),([8,31,wh,wa,wb,wd,wf,wq,we],[hb,ha,he,hD,h1c,h1N]),([8,31,wh,wa,wb,wd,wf,w1c],[hb,hy,hm]),([8,31,wh,wa,wb,wd,wf,w1c,we],[hb,ha,hD,hf,hm,hh]),([8,31,wh,wp,wc,wb,wd,wf],[he,hu,hy,h2s]),([8,31,wh,wp,wc,wb,wd,wf,we],[hx,h1O,hf,hm,hu,hP]),([8,31,wh,w1f,wc,wb,wd,wf],[he,hy,(1024,411214),ho]),([8,31,wh,w1f,wc,wb,wd,wf,we],[hl,ho,hm,hu,h1O,hP,hW]),([8,31,wh,wc,w1a,wb,wd,wf],[hy,h1X,h1G,hH,(1025,366063),(1025,393711)]),([8,31,wh,wc,w1a,wb,wd,wf,we],[h1X,h1u,(1024,231750),h1I,hE,hQ,ho,hP,hW]),([8,31,wh,wc,wb,wY,wd,wf,we],[hc,ho,hF,hC,(1024,231783),h2e,(1024,342375),h2m,hY,hA]),([8,31,wh,wc,wb,wd,wu,wf,we],[h1x,he,hY,hA,ho]),([8,31,wh,wc,wb,wd,wu,we],[hx,(14,0),h1e,hq,hI,ha,hn,(178,0),(193,0),(202,0),h1g,hF,hC,hf,hm,hh,h1A,hU,hu,hs,hk,hE,hQ]),([8,31,wh,wc,wb,wd,wf,wi,we],[hd,hp,hb,hi,h1E,ha,hn,(178,0),(182,0),(202,0),hO,hD,(297,0),(306,0),hf,hm,hh,ho]),([8,31,wh,wc,wb,wd,wf,we],[ha,h1g,ho,hy,hs,hk]),([8,31,wh,wc,wb,wd,wf,we,we],[hj,hs,hk,ho,hP,hW]),([8,31,wh,wc,wb,wd,wf,we,wS],[hd,hb,ha,hj,hf,hm,hs,hk,ho,hW]),([8,31,wh,wc,wb,wd,wf,we,w1h],[hd,hb,ha,hj,hm,hf,hh,ho]),([8,31,wh,wc,wb,wd,wf,we,wO],[hj,hE,hQ,ho,hP,hW]),([8,31,wh,wc,wb,wd,wf,we,wm],[hc,hD,hC,h2e,hs,hk,ho,hP,hW])]
def t119 : BT := .nd (blockTree b124) [8,31,wh,wa,wc,wb,wd,wf,wm] (blockTree b125)
def b126 : List Row := [([8,31,wh,wc,wb,wd,wf,wS],[hb,hm,ho,h2t]),([8,31,wh,wc,wb,wd,wf,w1h],[hb,ho,hm]),([8,31,wh,wc,wb,wd,wf,wO],[h1g,ho,hy,(1025,492116),(1025,497236)]),([8,31,wh,wc,wb,wd,ws,we],[hd,hb,ha,hO,h1g,ho,hy,hk]),([8,31,wh,wc,wb,wd,wi,we],[hx,(3,0),(5,0),(14,0),(15,0),(17,0),hp,h1e,(83,0),(87,0),hI,(111,0),hi,(131,0),(139,0),h1E,(143,0),(147,0),hn,(178,0),(179,0),(183,0),(203,0),(207,0),(227,0),hj,h1g,(250,0),(251,0),(255,0),(1024,603185),(1024,603378),hm,hF,hC,hR,hf,hh,h1A,hU,h1l,hu,hs,hk,hE,hQ]),([8,31,wh,wc,wb,wd,wq,we],[h1w,h1g,ho,hy,hs,hk]),([8,31,wh,wc,wb,wd,wV,we],[h1g,ho,hy,hs,hk]),([8,31,wh,wc,wb,wo,wf,we],[ha,he,hO,h1g,ho,hy,hk,h2p]),([8,31,wh,wc,wb,wQ,wf,we],[ha,hQ,ho]),([8,31,wh,wc,wb,wJ,wf,we],[ha,hC,ho,h2i]),([8,31,wh,wc,wb,wf,wW,we],[hb,ho,hy,hs,hk]),([8,31,wh,wc,wb,wf,we,wg],[hx,(14,0),h1e,hq,hi,ha,hn,hF,hC,hR,hf,hh,hU,h2e,hE,hQ,h1O,h1h,(1025,375188),(1025,395860)]),([8,31,wh,wn,wb,wd,wf,we],[ha,hO,ho,hy,hk,h2p]),([8,31,wh,wb,wM,wd,wf,we],[ha,hF,ho,h2i]),([8,31,wh,wb,wd,wf,wq,we],[hb,(233,0),ho,hy,hs,hk,h2q,(1025,341391)]),([8,31,wh,wb,wd,wf,w1c,we],[hb,(233,0),ho,hy,hs,hk]),([8,31,1023,wa,wc,wb,wd,wf],[hf,hu,h2s]),([8,31,1023,wc,wb,wd,wf,we],[hf,ho,h2t]),([8,31,wa,ww,wc,wb,wd,wf],[ha,hm,hu,h2u]),([8,31,wa,ww,wc,wb,wd,wf,we],[hc,hq,ha,hn,he,hO,hf,hm,hy]),([8,31,wa,w1f,wc,wb,wd,wf],[hf,hu]),([8,31,wa,wc,wk,wb,wd,wf,we],[ha,hn,(197,0),he,hO,hf,(1024,49732),hh,h2c,hE]),([8,31,wa,wc,wb,wl,wd,wf],[hu,hN,h1G,h1V]),([8,31,wa,wc,wb,wl,wd,wf,we],[(205,0),hN,hF,hR,h1u,hf]),([8,31,wa,wc,wb,wd,w1v,wf,we],[hf,ht,h1A,h1l,h1U,h1P,(1024,603378)]),([8,31,wa,wc,wb,wd,wu,we],[hf,hk]),([8,31,wa,wc,wb,wd,wf,wj,we],[hi,(254,0),hf,hm,hh,hA,h1h]),([8,31,wa,wc,wb,wd,wf,we],[hf,hk]),([8,31,wa,wc,wb,wd,wf,we,wS],[hk,hf,ho]),([8,31,wa,wc,wb,wd,wf,we,wR],[hk,hf,ho]),([8,31,wa,wc,wb,wd,wf,wS],[hm,hk,h2u]),([8,31,wa,wc,wb,wd,wf,wm],[hk,hf,h2o]),([8,31,wa,wc,wb,wd,wf,wL],[hy,hf,h2s]),([8,31,wa,wc,wb,wd,wf,wR],[hm,hy]),([8,31,wa,wc,wb,wd,ws,we],[hk,hu,ho]),([8,31,wa,wc,wb,wd,wj,we],[hx,hi,(191,0),(199,0),(207,0),(1024,598065),hA,hf,hm,(1024,598418),hF,hC,hR,hh,h1A,hU,h1l,hy,hs,hE,hQ,(1024,511558),ho,h1h,hW]),([8,31,wa,wc,wb,wd,wi,we],[hf,hk]),([8,31,wa,wc,wb,wd,wq,we],[hf,hk,hH])]
def b127 : List Row := [([8,31,wa,wc,wb,wd,wV,we],[hf,hk]),([8,31,wa,wc,wb,wo,wf,we],[hk,hu,ho,h1D]),([8,31,wa,wc,wb,wf,wW,we],[hf,hk]),([8,31,wa,wc,wb,wf,we,wg],[hf,hh,h2g,(1025,232020)]),([8,31,wa,wc,wl,wd,wf],[hx,hi,h1J,hS,hN,h1G,h1V,(1025,37350),(1025,37449),hH,hZ,(1025,366063),h2r]),([8,31,wa,wc,wl,wd,wf,we],[hx,(119,0),hi,(159,0),hn,(199,0),hS,h1u,h2n,hF,hR,hf,(1024,39299),hm,h1A,h1l,hu,hy,hs,hk,hE,hQ,ho,h1h,(1024,607465)]),([8,31,wa,wc,wM,wd,wf,we],[ha,hf,hk,hH]),([8,31,wa,wc,wd,wf,w1G,we],[hf,hk,hZ,h2q]),([8,31,wa,wc,wd,wf,w1u,we],[hb,hf,hk]),([8,31,wa,wc,wd,wf,we,wm],[hb,hf,hh]),([8,31,wa,wc,wd,wf,wm],[hx,hb,hi,ht,hf,h1Z,(1025,35060),h1D,hH,hZ,(1025,375186)]),([8,31,wa,wn,wb,wd,wf,we],[hk,hu,ho]),([8,31,wa,wk,wb,wd,wf,we],[hx,(119,0),hi,(151,0),ha,hn,(191,0),(1024,342055),(1024,49732),h2c,hF,hC,hR,hf,hh,h1A,hU,h1l,h1R,hy,hs,(1024,497042),hE,ho,h1h,(1024,607465)]),([8,31,wa,wb,wM,wd,wf,we],[hF,hf,h1F,(1025,508500)]),([8,31,wa,wb,wd,wf,wq,we],[hf,hk,hZ,h2q]),([8,31,wa,wb,wd,wf,w1c,we],[hf,hk]),([8,31,wp,wc,wb,wd,wf,we],[hk,hu,ho,h2u]),([8,31,wc,wb,wd,w1v,wf,we],[ha,(1024,603378),(1024,247374),hs,hk,(1025,407122)]),([8,31,wc,wb,wd,wX,wf,we],[ha,hf,hk,(1025,35207),(1025,330127),(1025,375186),(1025,398834),(1025,408146)]),([8,31,wc,wb,wd,wf,wj,we],[hA,h2b,hs,hk,hW,h2i]),([8,31,wc,wb,wd,wf,wi,we],[hf,hk]),([8,31,wc,wb,wd,wf,we,w1m],[hk,hu,h2u]),([8,31,wc,wb,wd,wf,we,w1h],[hf,hk]),([8,31,wc,wb,wd,wf,we,wL],[hf,ho,h2t]),([8,31,wc,wb,wd,wf,we,wR],[ho,hy,hs]),([8,31,wc,wb,wd,wj,we],[hx,hi,hn,hA,hW,(1025,367188),h2i,(1025,407122),(1025,497236)]),([8,31,wc,wb,wd,wi,we],[hx,hf,hk,h1F,hH,(1025,408146)]),([8,wa,wp,wc,wb,wd,wf,we],[hf,hk,h2s]),([8,wa,wc,wn,wb,wd,wf,we],[hf,hM,hH]),([8,wa,wc,wb,wd,wf,ws,we],[hB,hf,hk,hZ]),([8,wa,wc,wb,wd,wf,we,wS],[hf,hs,h2t]),([8,wa,wc,wb,wd,wf,we,wR],[hf,hs]),([8,wa,wc,wb,wd,ws,we],[(10,0),h1m,h1e,hq,hw,(185,0),hf,hk,h1F,(1025,232020),hH,hZ]),([8,wa,wn,wb,wd,wf,we],[(6,0),hf,hM,h1F,h2g,hH,hZ,(1025,330127)]),([9,31,wh,wa,wc,wb,wd,wf],[hx,h1m,hT,hp,h1e,hI,h1p,ha,hn,(201,0),(226,0),hm,hu,hy,h1G,h1V,hH,hZ]),([9,31,wh,wa,wc,wb,wd,wf,we],[hx,(3,0),(5,0),h1m,(19,0),(21,0),hp,h1e,(83,0),hc,hq,hI,(107,0),(111,0),hi,h1p,(143,0),ha,hn,(171,0),(179,0),h1d,(183,0),(185,0),(187,0),(191,0),(195,0),he,hO,(226,0),(227,0),(231,0),(259,0),(283,0),hl,(305,0),(314,0),(315,0),(319,0),hf,hm,hh,h2a,ho,hF,hC,hR,h1A,hU,h1l,hy,hs,hk,hE,hQ,h1O,h1h,(1024,607465)]),([9,31,wh,wc,wb,wd,wf,we],[hx,(14,0),hT,h1e,hq,hI,(114,0),(145,0),(153,0),ha,hn,(178,0),hO,(226,0),(227,0),h1g,(251,0),ho,h1O,h2i,(1025,407122)]),([9,31,wa,wc,wb,wd,wf,we],[hx,hf,hk,h1F,hH,hZ])]
def t120 : BT := .nd (blockTree b126) [8,31,wa,wc,wb,wd,w1G,we] (blockTree b127)
def t121 : BT := .nd t119 [8,31,wh,wc,wb,wd,wf,we,w1g] t120
def t122 : BT := .nd t118 [8,31,wh,8192,wa,wc,wb,wd,wf,we] t121
def t123 : BT := .nd t115 [7,31,wc,wb,wJ,wj,we] t122
def t124 : BT := .nd t108 [7,31,wa,wc,wk,wb,wd,wq,we] t123
def t125 : BT := .nd t93 [6,wa,wn,wb,wd,wj,wq,we] t124
def t126 : BT := .nd t62 [6,31,wh,wc,wb,wi,wO,wg] t125
def tab : BT := t126
def pred := bigStep 1048575 302210 pd pm gr tab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb0 : Covered pred (blockTree b0) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1 : Covered pred (blockTree b1) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb2 : Covered pred (blockTree b2) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb3 : Covered pred (blockTree b3) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb4 : Covered pred (blockTree b4) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb5 : Covered pred (blockTree b5) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb6 : Covered pred (blockTree b6) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb7 : Covered pred (blockTree b7) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb8 : Covered pred (blockTree b8) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb9 : Covered pred (blockTree b9) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb10 : Covered pred (blockTree b10) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb11 : Covered pred (blockTree b11) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb12 : Covered pred (blockTree b12) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb13 : Covered pred (blockTree b13) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb14 : Covered pred (blockTree b14) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb15 : Covered pred (blockTree b15) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb16 : Covered pred (blockTree b16) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb17 : Covered pred (blockTree b17) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb18 : Covered pred (blockTree b18) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb19 : Covered pred (blockTree b19) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb20 : Covered pred (blockTree b20) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb21 : Covered pred (blockTree b21) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb22 : Covered pred (blockTree b22) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb23 : Covered pred (blockTree b23) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb24 : Covered pred (blockTree b24) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb25 : Covered pred (blockTree b25) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb26 : Covered pred (blockTree b26) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb27 : Covered pred (blockTree b27) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb28 : Covered pred (blockTree b28) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb29 : Covered pred (blockTree b29) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb30 : Covered pred (blockTree b30) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb31 : Covered pred (blockTree b31) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb32 : Covered pred (blockTree b32) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb33 : Covered pred (blockTree b33) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb34 : Covered pred (blockTree b34) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb35 : Covered pred (blockTree b35) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb36 : Covered pred (blockTree b36) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb37 : Covered pred (blockTree b37) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb38 : Covered pred (blockTree b38) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb39 : Covered pred (blockTree b39) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb40 : Covered pred (blockTree b40) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb41 : Covered pred (blockTree b41) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb42 : Covered pred (blockTree b42) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb43 : Covered pred (blockTree b43) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb44 : Covered pred (blockTree b44) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb45 : Covered pred (blockTree b45) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb46 : Covered pred (blockTree b46) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb47 : Covered pred (blockTree b47) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb48 : Covered pred (blockTree b48) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb49 : Covered pred (blockTree b49) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb50 : Covered pred (blockTree b50) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb51 : Covered pred (blockTree b51) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb52 : Covered pred (blockTree b52) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb53 : Covered pred (blockTree b53) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb54 : Covered pred (blockTree b54) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb55 : Covered pred (blockTree b55) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb56 : Covered pred (blockTree b56) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb57 : Covered pred (blockTree b57) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb58 : Covered pred (blockTree b58) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb59 : Covered pred (blockTree b59) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb60 : Covered pred (blockTree b60) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb61 : Covered pred (blockTree b61) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb62 : Covered pred (blockTree b62) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb63 : Covered pred (blockTree b63) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb64 : Covered pred (blockTree b64) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb65 : Covered pred (blockTree b65) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb66 : Covered pred (blockTree b66) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb67 : Covered pred (blockTree b67) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb68 : Covered pred (blockTree b68) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb69 : Covered pred (blockTree b69) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb70 : Covered pred (blockTree b70) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb71 : Covered pred (blockTree b71) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb72 : Covered pred (blockTree b72) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb73 : Covered pred (blockTree b73) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb74 : Covered pred (blockTree b74) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb75 : Covered pred (blockTree b75) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb76 : Covered pred (blockTree b76) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb77 : Covered pred (blockTree b77) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb78 : Covered pred (blockTree b78) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb79 : Covered pred (blockTree b79) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb80 : Covered pred (blockTree b80) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb81 : Covered pred (blockTree b81) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb82 : Covered pred (blockTree b82) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb83 : Covered pred (blockTree b83) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb84 : Covered pred (blockTree b84) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb85 : Covered pred (blockTree b85) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb86 : Covered pred (blockTree b86) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb87 : Covered pred (blockTree b87) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb88 : Covered pred (blockTree b88) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb89 : Covered pred (blockTree b89) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb90 : Covered pred (blockTree b90) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb91 : Covered pred (blockTree b91) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb92 : Covered pred (blockTree b92) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb93 : Covered pred (blockTree b93) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb94 : Covered pred (blockTree b94) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb95 : Covered pred (blockTree b95) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb96 : Covered pred (blockTree b96) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb97 : Covered pred (blockTree b97) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb98 : Covered pred (blockTree b98) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb99 : Covered pred (blockTree b99) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb100 : Covered pred (blockTree b100) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb101 : Covered pred (blockTree b101) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb102 : Covered pred (blockTree b102) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb103 : Covered pred (blockTree b103) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb104 : Covered pred (blockTree b104) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb105 : Covered pred (blockTree b105) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb106 : Covered pred (blockTree b106) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb107 : Covered pred (blockTree b107) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb108 : Covered pred (blockTree b108) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb109 : Covered pred (blockTree b109) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb110 : Covered pred (blockTree b110) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb111 : Covered pred (blockTree b111) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb112 : Covered pred (blockTree b112) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb113 : Covered pred (blockTree b113) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb114 : Covered pred (blockTree b114) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb115 : Covered pred (blockTree b115) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb116 : Covered pred (blockTree b116) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb117 : Covered pred (blockTree b117) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb118 : Covered pred (blockTree b118) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb119 : Covered pred (blockTree b119) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb120 : Covered pred (blockTree b120) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb121 : Covered pred (blockTree b121) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb122 : Covered pred (blockTree b122) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb123 : Covered pred (blockTree b123) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb124 : Covered pred (blockTree b124) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb125 : Covered pred (blockTree b125) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb126 : Covered pred (blockTree b126) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb127 : Covered pred (blockTree b127) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct0 : Covered pred t0 := coveredNode cb0 cb1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct1 : Covered pred t1 := coveredNode cb2 cb3 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct2 : Covered pred t2 := coveredNode ct0 ct1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct3 : Covered pred t3 := coveredNode cb4 cb5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct4 : Covered pred t4 := coveredNode cb6 cb7 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct5 : Covered pred t5 := coveredNode ct3 ct4 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct6 : Covered pred t6 := coveredNode ct2 ct5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct7 : Covered pred t7 := coveredNode cb8 cb9 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct8 : Covered pred t8 := coveredNode cb10 cb11 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct9 : Covered pred t9 := coveredNode ct7 ct8 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct10 : Covered pred t10 := coveredNode cb12 cb13 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct11 : Covered pred t11 := coveredNode cb14 cb15 (h := [hg,hd,hc,hb,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct12 : Covered pred t12 := coveredNode ct10 ct11 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct13 : Covered pred t13 := coveredNode ct9 ct12 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct14 : Covered pred t14 := coveredNode ct6 ct13 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct15 : Covered pred t15 := coveredNode cb16 cb17 (h := [hd]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct16 : Covered pred t16 := coveredNode cb18 cb19 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct17 : Covered pred t17 := coveredNode ct15 ct16 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct18 : Covered pred t18 := coveredNode cb20 cb21 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct19 : Covered pred t19 := coveredNode cb22 cb23 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct20 : Covered pred t20 := coveredNode ct18 ct19 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct21 : Covered pred t21 := coveredNode ct17 ct20 (h := [hg,hc,hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct22 : Covered pred t22 := coveredNode cb24 cb25 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct23 : Covered pred t23 := coveredNode cb26 cb27 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct24 : Covered pred t24 := coveredNode ct22 ct23 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct25 : Covered pred t25 := coveredNode cb28 cb29 (h := [hd,hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct26 : Covered pred t26 := coveredNode cb30 cb31 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct27 : Covered pred t27 := coveredNode ct25 ct26 (h := [hd,hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct28 : Covered pred t28 := coveredNode ct24 ct27 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct29 : Covered pred t29 := coveredNode ct21 ct28 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct30 : Covered pred t30 := coveredNode ct14 ct29 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct31 : Covered pred t31 := coveredNode cb32 cb33 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct32 : Covered pred t32 := coveredNode cb34 cb35 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct33 : Covered pred t33 := coveredNode ct31 ct32 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct34 : Covered pred t34 := coveredNode cb36 cb37 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct35 : Covered pred t35 := coveredNode cb38 cb39 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct36 : Covered pred t36 := coveredNode ct34 ct35 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct37 : Covered pred t37 := coveredNode ct33 ct36 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct38 : Covered pred t38 := coveredNode cb40 cb41 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct39 : Covered pred t39 := coveredNode cb42 cb43 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct40 : Covered pred t40 := coveredNode ct38 ct39 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct41 : Covered pred t41 := coveredNode cb44 cb45 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct42 : Covered pred t42 := coveredNode cb46 cb47 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct43 : Covered pred t43 := coveredNode ct41 ct42 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct44 : Covered pred t44 := coveredNode ct40 ct43 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct45 : Covered pred t45 := coveredNode ct37 ct44 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct46 : Covered pred t46 := coveredNode cb48 cb49 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct47 : Covered pred t47 := coveredNode cb50 cb51 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct48 : Covered pred t48 := coveredNode ct46 ct47 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct49 : Covered pred t49 := coveredNode cb52 cb53 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct50 : Covered pred t50 := coveredNode cb54 cb55 (h := [hg,hd,hc,hb,ha,he]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct51 : Covered pred t51 := coveredNode ct49 ct50 (h := [hd,hc,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct52 : Covered pred t52 := coveredNode ct48 ct51 (h := [hv,hr]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct53 : Covered pred t53 := coveredNode cb56 cb57 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct54 : Covered pred t54 := coveredNode cb58 cb59 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct55 : Covered pred t55 := coveredNode ct53 ct54 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct56 : Covered pred t56 := coveredNode cb60 cb61 (h := [hc,hb,ha,h1x]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct57 : Covered pred t57 := coveredNode cb62 cb63 (h := [hd,hb,hj]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct58 : Covered pred t58 := coveredNode ct56 ct57 (h := [hd,(76,0)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct59 : Covered pred t59 := coveredNode ct55 ct58 (h := [hd]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct60 : Covered pred t60 := coveredNode ct52 ct59 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct61 : Covered pred t61 := coveredNode ct45 ct60 (h := [h1b]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct62 : Covered pred t62 := coveredNode ct30 ct61 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct63 : Covered pred t63 := coveredNode cb64 cb65 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct64 : Covered pred t64 := coveredNode cb66 cb67 (h := [hT,hp,hi]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct65 : Covered pred t65 := coveredNode ct63 ct64 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct66 : Covered pred t66 := coveredNode cb68 cb69 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct67 : Covered pred t67 := coveredNode cb70 cb71 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct68 : Covered pred t68 := coveredNode ct66 ct67 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct69 : Covered pred t69 := coveredNode ct65 ct68 (h := [hg,hc,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct70 : Covered pred t70 := coveredNode cb72 cb73 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct71 : Covered pred t71 := coveredNode cb74 cb75 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct72 : Covered pred t72 := coveredNode ct70 ct71 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct73 : Covered pred t73 := coveredNode cb76 cb77 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct74 : Covered pred t74 := coveredNode cb78 cb79 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct75 : Covered pred t75 := coveredNode ct73 ct74 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct76 : Covered pred t76 := coveredNode ct72 ct75 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct77 : Covered pred t77 := coveredNode ct69 ct76 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct78 : Covered pred t78 := coveredNode cb80 cb81 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct79 : Covered pred t79 := coveredNode cb82 cb83 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct80 : Covered pred t80 := coveredNode ct78 ct79 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct81 : Covered pred t81 := coveredNode cb84 cb85 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct82 : Covered pred t82 := coveredNode cb86 cb87 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct83 : Covered pred t83 := coveredNode ct81 ct82 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct84 : Covered pred t84 := coveredNode ct80 ct83 (h := [hd,hb,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct85 : Covered pred t85 := coveredNode cb88 cb89 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct86 : Covered pred t86 := coveredNode cb90 cb91 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct87 : Covered pred t87 := coveredNode ct85 ct86 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct88 : Covered pred t88 := coveredNode cb92 cb93 (h := [h1y]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct89 : Covered pred t89 := coveredNode cb94 cb95 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct90 : Covered pred t90 := coveredNode ct88 ct89 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct91 : Covered pred t91 := coveredNode ct87 ct90 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct92 : Covered pred t92 := coveredNode ct84 ct91 (h := [h1u,h1j,(1024,592198)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct93 : Covered pred t93 := coveredNode ct77 ct92 (h := [hb,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct94 : Covered pred t94 := coveredNode cb96 cb97 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct95 : Covered pred t95 := coveredNode cb98 cb99 (h := [ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct96 : Covered pred t96 := coveredNode ct94 ct95 (h := [hJ,hh]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct97 : Covered pred t97 := coveredNode cb100 cb101 (h := [hd]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct98 : Covered pred t98 := coveredNode cb102 cb103 (h := [hd,hl]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct99 : Covered pred t99 := coveredNode ct97 ct98 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct100 : Covered pred t100 := coveredNode ct96 ct99 (h := [h1o,hh]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct101 : Covered pred t101 := coveredNode cb104 cb105 (h := [hc,ha,he,hl]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct102 : Covered pred t102 := coveredNode cb106 cb107 (h := [ha,he,hD]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct103 : Covered pred t103 := coveredNode ct101 ct102 (h := [(284,0)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct104 : Covered pred t104 := coveredNode cb108 cb109 (h := [hm,h2k,hA,(1024,609667)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct105 : Covered pred t105 := coveredNode cb110 cb111 (h := [hc,ha,he]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct106 : Covered pred t106 := coveredNode ct104 ct105 (h := [hQ,ho]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct107 : Covered pred t107 := coveredNode ct103 ct106 (h := [hf,hP,(1024,609667)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct108 : Covered pred t108 := coveredNode ct100 ct107 (h := [hc,ha,he,hl]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct109 : Covered pred t109 := coveredNode cb112 cb113 (h := [hi]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct110 : Covered pred t110 := coveredNode cb114 cb115 (h := [hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct111 : Covered pred t111 := coveredNode ct109 ct110 (h := [hC]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct112 : Covered pred t112 := coveredNode cb116 cb117 (h := [hb,he]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct113 : Covered pred t113 := coveredNode cb118 cb119 (h := [hm,h2b,(1025,233038)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct114 : Covered pred t114 := coveredNode ct112 ct113 (h := [hb,hi,hh,(1024,342599)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct115 : Covered pred t115 := coveredNode ct111 ct114 (h := [hb,h1B,hf]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct116 : Covered pred t116 := coveredNode cb120 cb121 (h := [(1024,609639),hA]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct117 : Covered pred t117 := coveredNode cb122 cb123 (h := [(6,0),h1m,(105,0),hL,h1U,h2g,hH,hZ,(1025,330127)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct118 : Covered pred t118 := coveredNode ct116 ct117 (h := [hf,hs]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct119 : Covered pred t119 := coveredNode cb124 cb125 (h := [h1m,hp,hc,hq,(130,0),h1p,(142,0),(146,0),(154,0),(158,0),ha,hn,h1d,(201,0),(205,0),he,hO,(249,0),(253,0),hl,(305,0),hm,hC,ht,(1024,37266)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct120 : Covered pred t120 := coveredNode cb126 cb127 (h := [hR,hf,h1F,(1025,508500)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct121 : Covered pred t121 := coveredNode ct119 ct120 (h := [hj,ho,hs,hk,h1O,hP,hW]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct122 : Covered pred t122 := coveredNode ct118 ct121 (h := [hd,hb,he,hz,h1H]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct123 : Covered pred t123 := coveredNode ct115 ct122 (h := [hC,hA]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct124 : Covered pred t124 := coveredNode ct108 ct123 (h := [he]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct125 : Covered pred t125 := coveredNode ct93 ct124 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct126 : Covered pred t126 := coveredNode ct62 ct125 (h := [hd]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price : Floor93 := by
  intro g ag s hs
  have non : ∃ x y, g x ≠ g y := by
    refine ⟨pt 8 (l93 1),pt 8 (l93 0),?_⟩
    rw [ag,ag]
    decide
  exact bigLB g (List.ofFn l93) 1048575 302210 xy pd pm gr tab 9 10 rfl
    (by decide +kernel) (encProfile l93 g 302210 (by decide) ag) (by decide +kernel) non
    (by decide +kernel) (by decide +kernel) ct126 (by decide +kernel) s hs
end P93
namespace P39
def xy : List Nat := [31,992,31744,32505856,1082401,2164802,4329604,8659208]
def pd : List (Nat × Nat) := [(1,14553795),(2,3218338),(3,433938),(4,1924426),(5,48230),(6,412912),(7,79035),(8,34974),(9,22156),(10,14725),(11,3585),(12,5571),(13,2082),(14,1746),(15,426),(16,22),(17,200),(18,39),(19,16),(20,11),(21,6),(23,3)]
def pm : List (Nat × Nat) := [(0,9706626),(2,9706626),(3,9706626),(4,9706626),(5,9706626),(6,9706626),(8,9706626),(9,9706626),(13,9706626),(14,9706626),(15,9706626),(16,9706626),(17,9706626),(19,9706626),(21,9706626),(22,9706626),(24,9706626)]
def gr : List (List Nat) := [[5,7,6,8,9,0,2,1,3,4,10,12,11,13,14,15,17,16,18,19,20,22,21,23,24]]
abbrev wa : Nat := 8659208
abbrev wb : Nat := 31744
abbrev wc : Nat := 1082401
abbrev wd : Nat := 2164802
abbrev we : Nat := 4329604
abbrev wf : Nat := 32505856
abbrev wg : Nat := 2165730
abbrev wh : Nat := 1083361
abbrev wi : Nat := 992
abbrev wj : Nat := 32641156
abbrev wk : Nat := 4329631
abbrev wl : Nat := 32573506
abbrev wm : Nat := 1082431
abbrev wn : Nat := 31775
abbrev wo : Nat := 32736
abbrev wp : Nat := 32537600
abbrev wq : Nat := 8659944
abbrev wr : Nat := 3247203
abbrev ws : Nat := 8659231
abbrev wt : Nat := 3248099
abbrev wu : Nat := 24895223
abbrev wv : Nat := 6494406
abbrev ww : Nat := 33522687
abbrev wx : Nat := 32506848
abbrev wy : Nat := 33553439
abbrev wz : Nat := 1083391
abbrev wA : Nat := 8682760
abbrev wB : Nat := 32505887
abbrev wC : Nat := 32574434
abbrev wD : Nat := 32708806
abbrev wE : Nat := 32472030
abbrev wF : Nat := 29224827
abbrev ha : Nat × Nat := (1024,49732)
abbrev hb : Nat × Nat := (1024,247369)
abbrev hc : Nat × Nat := (1024,343630)
abbrev hd : Nat × Nat := (1024,39492)
abbrev he : Nat × Nat := (1024,37449)
abbrev hf : Nat × Nat := (96,0)
abbrev hg : Nat × Nat := (168,0)
abbrev hh : Nat × Nat := (1025,341584)
abbrev hi : Nat × Nat := (1024,35401)
abbrev hj : Nat × Nat := (1025,36433)
abbrev hk : Nat × Nat := (1024,333390)
abbrev hl : Nat × Nat := (128,0)
abbrev hm : Nat × Nat := (1024,39139)
abbrev hn : Nat × Nat := (72,0)
abbrev ho : Nat × Nat := (1024,33430)
abbrev hp : Nat × Nat := (304,0)
abbrev hq : Nat × Nat := (1024,35047)
abbrev hr : Nat × Nat := (1024,367182)
abbrev hs : Nat × Nat := (1025,336463)
abbrev ht : Nat × Nat := (1024,377422)
abbrev hu : Nat × Nat := (1025,328336)
abbrev hv : Nat × Nat := (1025,238162)
abbrev hw : Nat × Nat := (1024,38468)
abbrev hx : Nat × Nat := (1025,396025)
abbrev hy : Nat × Nat := (1025,658169)
abbrev hz : Nat × Nat := (1024,54913)
abbrev hA : Nat × Nat := (1024,382702)
abbrev hB : Nat × Nat := (1024,603472)
abbrev hC : Nat × Nat := (1025,231826)
abbrev hD : Nat × Nat := (1025,37449)
abbrev hE : Nat × Nat := (1025,369231)
abbrev hF : Nat × Nat := (1025,247191)
abbrev hG : Nat × Nat := (1024,235555)
abbrev hH : Nat × Nat := (1024,598258)
abbrev hI : Nat × Nat := (1025,331343)
abbrev hJ : Nat × Nat := (1025,341744)
abbrev hK : Nat × Nat := (1025,232185)
abbrev hL : Nat × Nat := (1025,236176)
abbrev hM : Nat × Nat := (1025,232089)
abbrev hN : Nat × Nat := (1025,251545)
def b0 : List Row := [([6,wb,1049600,wg,wk,wa],[(1024,366158),(1024,33353)]),([6,wb,wc,wg,wk,9707784],[hr,hi]),([6,1080320,wc,wg,wk,wa],[hr,hi]),([7,31,wb,913275,wh,wd,wa],[ha,hb]),([7,31,wb,1049600,wg,we,wa],[(1024,33353),hw]),([7,31,wb,wc,wg,we,9707784],[he,hd]),([7,31,wb,wc,wg,5378180,wa],[he,hd]),([7,31,wb,wc,wg,wq,wj],[(1024,37447),ha]),([7,31,wb,wh,wd,5378180,wa],[ha,hb]),([7,31,wb,wh,wd,wa,wj],[hk,ha]),([7,31,wb,wh,wd,wa,32641183],[(1024,54497),hb]),([7,31,wb,wh,wd,wa,wD],[hq,ha]),([7,31,wb,wh,wd,ws,wj],[hk,hb,hx,hy]),([7,31,wb,wh,wd,wq,wj],[ha,(1024,342598)]),([7,31,wb,wh,wd,wu,wj],[hk,ha]),([7,31,wb,wh,wg,wa,wj],[hc,ha]),([7,31,wb,wh,wr,wa,wj],[hk,ha]),([7,31,wb,wh,wt,wa,wj],[ha,(1024,250913),hh]),([7,31,wb,wh,wv,wa,wj],[hG,ha]),([7,31,wb,wh,wa,31389629,wj],[hb,ha]),([7,31,wb,wh,wa,wl,wj],[hk,ha]),([7,31,wb,wh,wa,wj,wD],[hG,ha]),([7,31,wb,wz,wd,wa,wj],[hm,hb,hy]),([7,31,wb,wd,wt,wa,wj],[hb,(1024,33014),hj]),([7,31,wb,wd,wa,32471070,wj],[hH,ha])]
def b1 : List Row := [([7,31,wo,wc,wd,wq,wj],[(1024,343625),ha]),([7,31,wo,wc,wd,wA,wj],[hb,ha]),([7,31,wo,wc,we,wA,wl],[ha,hb,hI]),([7,31,1080320,wc,wg,we,wa],[he,hd]),([7,31,1080320,wh,wd,we,wa],[ha,hb]),([7,31,wh,wd,wa,wj,ww],[(1024,603462),ha]),([7,1023,wb,wc,wd,wq,wj],[ha,(1024,231463)]),([7,1023,wb,wm,we,wa,wl],[hb,hm]),([7,wb,wn,wh,wd,wa,wj],[ha,hb,hs]),([7,wb,1048575,wc,wg,wk,wa],[hc,hi]),([7,wb,1048576,wc,wg,wk,wa],[hr,hi]),([7,wb,wc,wg,wk,wa,wf],[hc,hi]),([7,wb,wc,wg,wk,wa,wB],[hz,hi]),([7,wb,wc,wg,wk,wa,wp],[hA,hi]),([7,wb,wc,wg,wk,wa,wl],[hd,(1024,55881)]),([7,wb,wc,wg,wk,wa,wC],[(1024,55942),hd]),([7,wb,wc,wg,wk,wa,32776456],[hc,hi,hJ]),([7,wb,wc,wg,wk,wu,wf],[hc,hi]),([7,wb,wc,wg,5412031,wa,wf],[hd,hi,hh]),([7,wb,wc,wg,wa,29224800,wf],[(1024,592935),hi]),([7,wb,wc,wg,wa,wf,32641183],[hd,hi]),([7,wb,wm,wh,wd,wa,wj],[ha,hb]),([7,wb,wm,wz,we,wa,wl],[hb,hm,hh]),([7,wb,wm,wg,we,wa,wl],[hb,hd]),([7,wb,wm,wg,we,wq,wf],[(1024,33351),ha])]
def t0 : BT := .nd (blockTree b0) [7,31,wn,wh,wd,wa,wj] (blockTree b1)
def b2 : List Row := [([7,wb,wm,we,wa,wx,wl],[hb,(1024,33015)]),([7,wb,wm,we,wa,wl,wC],[hb,(1024,38135)]),([7,wb,wm,we,wa,wl,wy],[(1024,328270),ha]),([7,wb,wz,wd,we,ws,wf],[(1024,247361),hm,hy]),([7,wb,wg,wr,wk,wa,wf],[ho,hw]),([7,wb,wg,wt,wk,wa,wf],[ho,hw,(1025,233041)]),([7,wb,wg,wk,wa,wE,wf],[hi,hd]),([7,wn,wo,wc,wd,wa,wj],[hb,ha]),([7,wn,wc,wg,we,wa,wp],[hd,he]),([7,wn,wh,wd,we,wa,wp],[(1024,416324),hb]),([7,wn,wh,wd,we,ws,wf],[hb,(1024,333380),hx]),([7,wc,wg,wk,wa,wf,wp],[hr,hi]),([7,wc,wg,wk,wa,wf,ww],[hB,hi]),([8,31,wi,wb,913275,wc,wd,wa],[hc,ha]),([8,31,wi,wb,1049600,wd,we,wa],[hg,ht,ha]),([8,31,wi,wb,wc,wd,we,9707784],[hg,ht,ha]),([8,31,wi,wb,wc,wd,5378180,wa],[hc,ha]),([8,31,wi,wb,wc,wd,wa,wj],[hc,ha]),([8,31,wi,wb,wc,wd,wa,32641183],[hz,hb]),([8,31,wi,wb,wc,wd,wa,wD],[hc,hq]),([8,31,wi,wb,wc,wd,ws,wj],[hb,hc,hK,hx,hy]),([8,31,wi,wb,wc,wd,wq,wj],[hc,ha]),([8,31,wi,wb,wc,wd,wA,wj],[hn,hb,ha,hs]),([8,31,wi,wb,wc,wd,wu,wj],[hc,ha]),([8,31,wi,wb,wc,wg,wa,wj],[hc,ha])]
def b3 : List Row := [([8,31,wi,wb,wc,wv,wa,wl],[hf,hq,ha,hL]),([8,31,wi,wb,wc,wa,wF,wl],[hf,hc,ha]),([8,31,wi,wb,wc,wa,wl,wj],[hf,hc,ha]),([8,31,wi,wb,wc,wa,wl,wD],[hf,hq,ha]),([8,31,wi,wb,wm,wd,wa,wj],[hb,hc,hM,hy]),([8,31,wi,wb,wm,we,wa,wl],[hf,hl,hg,hc,hb]),([8,31,wi,wb,wd,wr,wa,wj],[hc,ho,hj,hN]),([8,31,wi,wb,wd,wa,wE,wj],[hc,ha]),([8,31,wi,wb,wr,5412005,wa,wf],[(1024,37094),ha]),([8,31,wi,wb,wr,wv,wa,wf],[ho,hq]),([8,31,wi,wn,wc,wd,wa,wj],[hb,hc,(1025,231833),hx]),([8,31,wi,wn,wc,we,wa,wl],[hg,hc,hb,hC]),([8,31,wi,1080320,wc,wd,we,wa],[hf,hg,ht,ha]),([8,31,wi,wc,wd,wa,wj,ww],[hB,ha]),([8,31,1023,wb,wc,wd,wa,wj],[hm,hb,(1025,231833),hM,hK]),([8,31,1023,wb,wc,we,wa,wl],[hg,hm,hb,hC]),([8,31,wb,wo,wc,wd,wa,wj],[hb,ha]),([8,31,wb,wo,wc,we,wa,wl],[(56,0),hf,ha,hb]),([8,31,wb,1048575,wc,wg,we,wa],[he,hd]),([8,31,wb,1048575,wh,wd,we,wa],[ha,hb]),([8,31,wb,1048576,wc,wg,we,wa],[hr,he]),([8,31,wb,1048576,wh,wd,we,wa],[ha,hb]),([8,31,wb,wc,wh,wd,wa,wj],[ht,ha,hh]),([8,31,wb,wc,wh,we,wa,wl],[hn,ha,hb,hh]),([8,31,wb,wc,wd,wg,wa,wj],[hb,hd,hj,hN])]
def t1 : BT := .nd (blockTree b2) [8,31,wi,wb,wc,wr,wa,wj] (blockTree b3)
def t2 : BT := .nd t0 [7,wb,wm,wg,wk,wa,wf] t1
def b4 : List Row := [([8,31,wb,wc,wg,we,wa,wf],[he,hd]),([8,31,wb,wc,wg,we,wa,wB],[he,hz,hu]),([8,31,wb,wc,wg,we,wa,wx],[hl,(1024,252550),ha,(1025,38544)]),([8,31,wb,wc,wg,we,wa,wp],[hA,he]),([8,31,wb,wc,wg,we,wa,wl],[hb,hd]),([8,31,wb,wc,wg,we,wa,wC],[(1024,252550),hd]),([8,31,wb,wc,wg,we,wa,wj],[hl,he,hd]),([8,31,wb,wc,wg,we,wa,32776456],[hc,he,hJ]),([8,31,wb,wc,wg,we,wq,wf],[(1024,37447),ha,(1025,233034)]),([8,31,wb,wc,wg,we,wu,wf],[he,hd]),([8,31,wb,wc,wg,wk,wa,wf],[hc,hi,hD]),([8,31,wb,wc,wg,5412005,wa,wf],[he,hd,(1025,38129),hh]),([8,31,wb,wc,wg,wa,wF,wf],[he,hd]),([8,31,wb,wc,wg,wa,wf,wj],[he,hd,(1025,49398)]),([8,31,wb,wc,wt,we,wa,wf],[hl,he,hd,hh]),([8,31,wb,wc,we,wa,31388701,wf],[hf,(1024,598053),hd]),([8,31,wb,wc,we,wa,wf,wC],[hf,he,hd]),([8,31,wb,wc,we,wa,wx,wl],[(1024,660727),ha,(1025,50423)]),([8,31,wb,wc,we,wa,wl,wC],[hb,hd]),([8,31,wb,wc,we,wa,wl,wy],[ha,hc]),([8,31,wb,wm,wg,we,wa,wf],[hb,hc,hD]),([8,31,wb,wh,wd,we,wa,wf],[ha,hb]),([8,31,wb,wh,wd,we,wa,wB],[hz,hb,(1025,230032),hu]),([8,31,wb,wh,wd,we,wa,wp],[hA,ha]),([8,31,wb,wh,wd,we,wa,wl],[hb,ha,hL])]
def b5 : List Row := [([8,31,wb,wh,wd,we,ws,wf],[hl,hb,hk]),([8,31,wb,wh,wd,we,wq,wf],[hn,ha,(1024,342598),(1025,233034),(1025,662265)]),([8,31,wb,wh,wd,we,wu,wf],[ha,hb]),([8,31,wb,wh,wd,wk,wa,wf],[hg,hb,hk,(1025,230032)]),([8,31,wb,wh,wd,wv,wa,wf],[hb,hq,hj,hL]),([8,31,wb,wh,wd,wa,wF,wf],[ha,hb]),([8,31,wb,wh,wd,wa,wf,wj],[hg,ha,hb]),([8,31,wb,wh,wd,wa,wj],[(2,0),(73,0),(169,0),ha,hb,hk,hj,hs,hh,(1025,407289)]),([8,31,wb,wh,wg,we,wa,wf],[hl,ha,hc]),([8,31,wb,wh,wr,we,wa,wf],[ha,(1024,246817),(1025,33010)]),([8,31,wb,wh,wt,we,wa,wf],[ha,hk,hh]),([8,31,wb,wh,we,wv,wa,wf],[ha,hG,hv]),([8,31,wb,wh,we,wa,31389629,wf],[hb,ha]),([8,31,wb,wh,we,wa,wf,wl],[ha,hb]),([8,31,wb,wz,wd,we,wa,wf],[hm,hb]),([8,31,wb,wd,wt,we,wa,wf],[hb,ho,hj]),([8,31,wb,wd,we,wa,32471070,wf],[ha,hk]),([8,31,wb,wg,wr,we,wa,wf],[ho,hw,hN]),([8,31,wb,wg,wt,we,wa,wf],[ho,hw,hj]),([8,31,wb,wg,we,5412005,wa,wf],[hf,he,hd,hv]),([8,31,wb,wg,we,wa,wE,wf],[he,hd]),([8,31,wn,wc,wg,we,wa,wf],[hc,he,(1025,41550),hu]),([8,31,wn,wh,wd,we,wa,wf],[hb,hk,hu]),([8,31,wo,wc,wd,we,wa,wp],[hn,hl,(1024,382537),ha]),([8,31,wo,wc,wd,we,wq,wf],[hn,ha,(1024,343625),(1025,233038),(1025,367353)])]
def t3 : BT := .nd (blockTree b4) [8,31,wb,wh,wd,we,wa,wj] (blockTree b5)
def b6 : List Row := [([8,31,wc,wg,we,wa,wf,wp],[hr,he,(1025,49526)]),([8,31,wc,wg,we,wa,wf,ww],[hB,he]),([8,31,wh,wd,we,wa,wf,wp],[hk,ha,(1025,49526)]),([8,31,wh,wd,we,wa,wf,ww],[(1024,603462),ha]),([8,1023,wb,wc,wd,we,wa,wB],[(1024,54857),hm]),([8,1023,wb,wc,wd,we,ws,wf],[(240,0),(1024,247364),hm,hK]),([8,1023,wb,wm,wd,we,wa,wf],[hm,hb,hM]),([8,wb,wn,wc,wg,we,wa,wf],[hd,he,hE]),([8,wb,wn,wh,wd,we,wa,wf],[ha,hb,hs]),([8,wb,wc,wm,wg,we,wa,wf],[he,hd,(1025,38129),hh]),([8,wb,wc,wd,wg,wk,wa,wf],[(1024,232009),hd,hj]),([8,wb,wc,wd,wk,wa,wf,wx],[(232,0),(1024,660727),ha,(1025,50423),hF]),([8,wb,wc,wd,wk,wa,wf,wy],[(1024,598243),ha]),([8,wb,wc,wg,wk,wa,wf],[(10,0),(82,0),(105,0),(185,0),(194,0),hi,hc,hd,(1025,233041),hv,hh,hE]),([8,wb,wm,wh,wd,we,wa,wf],[(240,0),ha,hb]),([8,wb,wm,wz,wd,we,wa,wf],[hb,hm,hh]),([8,wb,wm,wd,wg,we,wa,wf],[hb,hd,hj]),([8,wb,wm,wd,we,wa,wf,wx],[hb,ha,hF]),([8,wb,wm,wd,we,wa,wf,wy],[hH,ha]),([8,wn,wo,wc,wd,we,wa,wf],[(240,0),(1024,328265),ha]),([9,31,wi,wb,1048575,wc,wd,we,wa],[hl,(216,0),hc,ha]),([9,31,wi,wb,1048576,wc,wd,we,wa],[hl,(192,0),(216,0),ht,ha]),([9,31,wi,wb,wc,wd,we,wa,wf],[hf,hg,hp,hc,ha]),([9,31,wi,wb,wc,wd,we,wa,wB],[hg,hz,hb,hu]),([9,31,wi,wb,wc,wd,we,wa,wp],[hn,hf,hg,hA,ha])]
def b7 : List Row := [([9,31,wi,wb,wc,wd,we,wa,32776456],[hg,hc,ha,(1025,36601),(1025,238329),hJ,(1025,659193),(1025,664313)]),([9,31,wi,wb,wc,wd,we,ws,wf],[hn,hf,hg,hp,hb,hc,hD]),([9,31,wi,wb,wc,wd,we,wA,wf],[hn,hp,ha,hb,hI,hs,hE,(1025,396879)]),([9,31,wi,wb,wc,wd,we,wu,wf],[hf,hg,hp,hc,ha]),([9,31,wi,wb,wc,wd,wk,wa,wf],[hf,hg,(216,0),(272,0),hp,hb,hc]),([9,31,wi,wb,wc,wd,5412005,wa,wf],[hf,hg,hp,hc,ha,hh]),([9,31,wi,wb,wc,wd,wv,wa,wf],[hf,hc,hq,hj]),([9,31,wi,wb,wc,wd,wa,wF,wf],[hf,hc,ha]),([9,31,wi,wb,wc,wd,wa,wf,wj],[hf,(216,0),(272,0),hc,ha]),([9,31,wi,wb,wc,wd,wa,wj],[(2,0),(18,0),(57,0),(73,0),(82,0),(97,0),(106,0),(217,0),(249,0),ha,hb,hc,hj,(1025,238329),hh]),([9,31,wi,wb,wm,wd,we,wa,wf],[hf,hg,(216,0),hb,hc]),([9,31,wi,wb,wd,wr,we,wa,wf],[hg,hc,ho,hj]),([9,31,wi,wb,wd,we,wa,wE,wf],[hl,(296,0),hc,ha]),([9,31,wi,wn,wc,wd,we,wa,wf],[(216,0),hb,hc,hC,hu]),([9,31,wi,wc,wd,we,wa,wf,wp],[hn,hl,ht,ha,(1025,49526),hF]),([9,31,wi,wc,wd,we,wa,wf,ww],[hn,hl,(240,0),hB,ha]),([9,31,1023,wb,wc,wd,we,wa,wf],[hm,hb,hC]),([9,31,wb,wo,wc,wd,we,wa,wf],[hf,hg,ha,hb]),([9,31,wb,wc,wh,wd,we,wa,wf],[hg,ha,hb,hh]),([9,31,wb,wc,wd,wg,we,wa,wf],[hb,hd,hj]),([9,31,wb,wc,wd,we,wa,wf,wx],[hc,ha,hF,(1025,593641)]),([9,31,wb,wc,wd,we,wa,wf,wy],[hH,ha]),([9,31,wb,wc,wg,we,wa,wf],[(2,0),(129,0),(217,0),he,hc,hd,hj,hD,hv,hh,hE]),([9,31,wb,wh,wd,we,wa,wf],[(2,0),(73,0),(129,0),(217,0),ha,hb,hk,hj,hv,hs,hh,(1025,664313)]),([10,31,wi,wb,wc,wd,we,wa,wf],[(2,0),(18,0),(57,0),(73,0),(82,0),hf,(97,0),(106,0),(138,0),(154,0),hg,(169,0),(193,0),(201,0),(226,0),(273,0),(282,0),hp,(305,0),(314,0),ha,hb,hc,hj,hv,hh])]
def t4 : BT := .nd (blockTree b6) [9,31,wi,wb,wc,wd,we,wa,wl] (blockTree b7)
def t5 : BT := .nd t3 [8,31,wo,wc,wd,we,wA,wf] t4
def t6 : BT := .nd t2 [8,31,wb,wc,wd,wa,wj,wy] t5
def tab : BT := t6
def pred := bigStep 33554431 9706626 pd pm gr tab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb0 : Covered pred (blockTree b0) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1 : Covered pred (blockTree b1) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb2 : Covered pred (blockTree b2) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb3 : Covered pred (blockTree b3) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb4 : Covered pred (blockTree b4) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb5 : Covered pred (blockTree b5) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb6 : Covered pred (blockTree b6) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb7 : Covered pred (blockTree b7) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct0 : Covered pred t0 := coveredNode cb0 cb1 (h := [hk,hb,hx]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct1 : Covered pred t1 := coveredNode cb2 cb3 (h := [hc,ha,hh]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct2 : Covered pred t2 := coveredNode ct0 ct1 (h := [hc,(1024,33353)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct3 : Covered pred t3 := coveredNode cb4 cb5 (h := [hl,ha,hb]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct4 : Covered pred t4 := coveredNode cb6 cb7 (h := [hf,hg,hp,hc,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct5 : Covered pred t5 := coveredNode ct3 ct4 (h := [ha,hb,hI,(1025,396879)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct6 : Covered pred t6 := coveredNode ct2 ct5 (h := [hc,ha]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price : Floor39 := by
  intro g ag s hs
  have non : ∃ x y, g x ≠ g y := by
    refine ⟨pt 8 (l39 1),pt 8 (l39 0),?_⟩
    rw [ag,ag]
    decide
  exact bigLB g (List.ofFn l39) 33554431 9706626 xy pd pm gr tab 10 11 rfl
    (by decide +kernel) (encProfile l39 g 9706626 (by decide) ag) (by decide +kernel) non
    (by decide +kernel) (by decide +kernel) ct6 (by decide +kernel) s hs
end P39
end PEqualNP.Outside.L_meta_70044_aux
theorem PEqualNP.Outside.L_meta_70044 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706626 (5 * i.val + j.val)) C) := by
  rintro ⟨C,fan,_,cost,rep⟩
  exact PEqualNP.Outside.L_meta_70044_aux.joint PEqualNP.Outside.L_meta_70044_aux.P9.price PEqualNP.Outside.L_meta_70044_aux.P93.price PEqualNP.Outside.L_meta_70044_aux.P39.price ⟨C,fan,cost,rep⟩
