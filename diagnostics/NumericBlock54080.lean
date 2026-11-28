import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54080.Lower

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
def urootHint (_ : List Nat) : Nat := 0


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
def sT : BT := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [2,3,6] .lf) [2,3,9] (.nd .lf [2,6,12] .lf)) [2,9,12] (.nd (.nd .lf [3,0,3,6] .lf) [3,0,3,9] .lf)) [3,0,6,12] (.nd (.nd (.nd .lf [3,0,9,12] .lf) [3,3,3,6] (.nd .lf [3,3,3,9] .lf)) [3,3,6] (.nd (.nd .lf [3,3,6,6] .lf) [3,3,6,15] .lf))) [3,3,9] (.nd (.nd (.nd (.nd .lf [3,3,9,9] .lf) [3,3,9,15] (.nd .lf [3,6,6,12] .lf)) [3,6,12] (.nd (.nd .lf [3,6,12,12] .lf) [3,6,12,15] .lf)) [3,9,9,12] (.nd (.nd (.nd .lf [3,9,12] .lf) [3,9,12,12] .lf) [3,9,12,15] (.nd (.nd .lf [4,0,0,3,6] .lf) [4,0,0,3,9] .lf)))) [4,0,0,6,12] (.nd (.nd (.nd (.nd (.nd .lf [4,0,0,9,12] .lf) [4,0,3,3,6] (.nd .lf [4,0,3,3,9] .lf)) [4,0,3,6] (.nd (.nd .lf [4,0,3,6,6] .lf) [4,0,3,6,15] .lf)) [4,0,3,9] (.nd (.nd (.nd .lf [4,0,3,9,9] .lf) [4,0,3,9,15] (.nd .lf [4,0,6,6,12] .lf)) [4,0,6,12] (.nd (.nd .lf [4,0,6,12,12] .lf) [4,0,6,12,15] .lf))) [4,0,9,9,12] (.nd (.nd (.nd (.nd .lf [4,0,9,12] .lf) [4,0,9,12,12] (.nd .lf [4,0,9,12,15] .lf)) [4,3,3,6,15] (.nd (.nd .lf [4,3,3,9,15] .lf) [4,3,6,6,15] .lf)) [4,3,6,15] (.nd (.nd (.nd .lf [4,3,6,15,15] .lf) [4,3,9,9,15] .lf) [4,3,9,15] (.nd (.nd .lf [4,3,9,15,15] .lf) [4,6,6,12,15] .lf))))) [4,6,12,12,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [4,6,12,15] .lf) [4,6,12,15,15] (.nd .lf [4,9,9,12,15] .lf)) [4,9,12,12,15] (.nd (.nd .lf [4,9,12,15] .lf) [4,9,12,15,15] .lf)) [5,0,0,0,3,6] (.nd (.nd (.nd .lf [5,0,0,0,3,9] .lf) [5,0,0,0,6,12] (.nd .lf [5,0,0,0,9,12] .lf)) [5,0,0,3,3,6] (.nd (.nd .lf [5,0,0,3,3,9] .lf) [5,0,0,3,6] .lf))) [5,0,0,3,6,6] (.nd (.nd (.nd (.nd .lf [5,0,0,3,6,15] .lf) [5,0,0,3,9] (.nd .lf [5,0,0,3,9,9] .lf)) [5,0,0,3,9,15] (.nd (.nd .lf [5,0,0,6,6,12] .lf) [5,0,0,6,12] .lf)) [5,0,0,6,12,12] (.nd (.nd (.nd .lf [5,0,0,6,12,15] .lf) [5,0,0,9,9,12] .lf) [5,0,0,9,12] (.nd (.nd .lf [5,0,0,9,12,12] .lf) [5,0,0,9,12,15] .lf)))) [5,0,3,3,6,15] (.nd (.nd (.nd (.nd (.nd .lf [5,0,3,3,9,15] .lf) [5,0,3,6,6,15] (.nd .lf [5,0,3,6,15] .lf)) [5,0,3,6,15,15] (.nd (.nd .lf [5,0,3,9,9,15] .lf) [5,0,3,9,15] .lf)) [5,0,3,9,15,15] (.nd (.nd (.nd .lf [5,0,6,6,12,15] .lf) [5,0,6,12,12,15] .lf) [5,0,6,12,15] (.nd (.nd .lf [5,0,6,12,15,15] .lf) [5,0,9,9,12,15] .lf))) [5,0,9,12,12,15] (.nd (.nd (.nd (.nd .lf [5,0,9,12,15] .lf) [5,0,9,12,15,15] (.nd .lf [5,3,3,6,15,15] .lf)) [5,3,3,9,15,15] (.nd (.nd .lf [5,3,6,6,15,15] .lf) [5,3,6,15,15] .lf)) [5,3,6,15,15,15] (.nd (.nd (.nd .lf [5,3,9,9,15,15] .lf) [5,3,9,15,15] .lf) [5,3,9,15,15,15] (.nd (.nd .lf [5,6,6,12,15,15] .lf) [5,6,12,12,15,15] .lf)))))) [5,6,12,15,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [5,6,12,15,15,15] .lf) [5,9,9,12,15,15] (.nd .lf [5,9,12,12,15,15] .lf)) [5,9,12,15,15] (.nd (.nd .lf [5,9,12,15,15,15] .lf) [6,0,0,0,0,3,6] .lf)) [6,0,0,0,0,3,9] (.nd (.nd (.nd .lf [6,0,0,0,0,6,12] .lf) [6,0,0,0,0,9,12] (.nd .lf [6,0,0,0,3,3,6] .lf)) [6,0,0,0,3,3,9] (.nd (.nd .lf [6,0,0,0,3,6] .lf) [6,0,0,0,3,6,6] .lf))) [6,0,0,0,3,6,15] (.nd (.nd (.nd (.nd .lf [6,0,0,0,3,9] .lf) [6,0,0,0,3,9,9] (.nd .lf [6,0,0,0,3,9,15] .lf)) [6,0,0,0,6,6,12] (.nd (.nd .lf [6,0,0,0,6,12] .lf) [6,0,0,0,6,12,12] .lf)) [6,0,0,0,6,12,15] (.nd (.nd (.nd .lf [6,0,0,0,9,9,12] .lf) [6,0,0,0,9,12] .lf) [6,0,0,0,9,12,12] (.nd (.nd .lf [6,0,0,0,9,12,15] .lf) [6,0,0,3,3,6,15] .lf)))) [6,0,0,3,3,9,15] (.nd (.nd (.nd (.nd (.nd .lf [6,0,0,3,6,6,15] .lf) [6,0,0,3,6,15] (.nd .lf [6,0,0,3,6,15,15] .lf)) [6,0,0,3,9,9,15] (.nd (.nd .lf [6,0,0,3,9,15] .lf) [6,0,0,3,9,15,15] .lf)) [6,0,0,6,6,12,15] (.nd (.nd (.nd .lf [6,0,0,6,12,12,15] .lf) [6,0,0,6,12,15] .lf) [6,0,0,6,12,15,15] (.nd (.nd .lf [6,0,0,9,9,12,15] .lf) [6,0,0,9,12,12,15] .lf))) [6,0,0,9,12,15] (.nd (.nd (.nd (.nd .lf [6,0,0,9,12,15,15] .lf) [6,0,3,3,6,15,15] (.nd .lf [6,0,3,3,9,15,15] .lf)) [6,0,3,6,6,15,15] (.nd (.nd .lf [6,0,3,6,15,15] .lf) [6,0,3,6,15,15,15] .lf)) [6,0,3,9,9,15,15] (.nd (.nd (.nd .lf [6,0,3,9,15,15] .lf) [6,0,3,9,15,15,15] .lf) [6,0,6,6,12,15,15] (.nd (.nd .lf [6,0,6,12,12,15,15] .lf) [6,0,6,12,15,15] .lf))))) [6,0,6,12,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [6,0,9,9,12,15,15] .lf) [6,0,9,12,12,15,15] (.nd .lf [6,0,9,12,15,15] .lf)) [6,0,9,12,15,15,15] (.nd (.nd .lf [6,3,3,6,15,15,15] .lf) [6,3,3,9,15,15,15] .lf)) [6,3,6,6,15,15,15] (.nd (.nd (.nd .lf [6,3,6,15,15,15] .lf) [6,3,6,15,15,15,15] (.nd .lf [6,3,9,9,15,15,15] .lf)) [6,3,9,15,15,15] (.nd (.nd .lf [6,3,9,15,15,15,15] .lf) [6,6,6,12,15,15,15] .lf))) [6,6,12,12,15,15,15] (.nd (.nd (.nd (.nd .lf [6,6,12,15,15,15] .lf) [6,6,12,15,15,15,15] (.nd .lf [6,9,9,12,15,15,15] .lf)) [6,9,12,12,15,15,15] (.nd (.nd .lf [6,9,12,15,15,15] .lf) [6,9,12,15,15,15,15] .lf)) [7,0,0,0,0,0,3,6] (.nd (.nd (.nd .lf [7,0,0,0,0,0,3,9] .lf) [7,0,0,0,0,0,6,12] .lf) [7,0,0,0,0,0,9,12] (.nd (.nd .lf [7,0,0,0,0,3,3,6] .lf) [7,0,0,0,0,3,3,9] .lf)))) [7,0,0,0,0,3,6] (.nd (.nd (.nd (.nd (.nd .lf [7,0,0,0,0,3,6,6] .lf) [7,0,0,0,0,3,6,15] (.nd .lf [7,0,0,0,0,3,9] .lf)) [7,0,0,0,0,3,9,9] (.nd (.nd .lf [7,0,0,0,0,3,9,15] .lf) [7,0,0,0,0,6,6,12] .lf)) [7,0,0,0,0,6,12] (.nd (.nd (.nd .lf [7,0,0,0,0,6,12,12] .lf) [7,0,0,0,0,6,12,15] .lf) [7,0,0,0,0,9,9,12] (.nd (.nd .lf [7,0,0,0,0,9,12] .lf) [7,0,0,0,0,9,12,12] .lf))) [7,0,0,0,0,9,12,15] (.nd (.nd (.nd (.nd .lf [7,0,0,0,3,3,6,15] .lf) [7,0,0,0,3,3,9,15] (.nd .lf [7,0,0,0,3,6,6,15] .lf)) [7,0,0,0,3,6,15] (.nd (.nd .lf [7,0,0,0,3,6,15,15] .lf) [7,0,0,0,3,9,9,15] .lf)) [7,0,0,0,3,9,15] (.nd (.nd (.nd .lf [7,0,0,0,3,9,15,15] .lf) [7,0,0,0,6,6,12,15] .lf) [7,0,0,0,6,12,12,15] (.nd (.nd .lf [7,0,0,0,6,12,15] .lf) [7,0,0,0,6,12,15,15] .lf))))))) [7,0,0,0,9,9,12,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [7,0,0,0,9,12,12,15] .lf) [7,0,0,0,9,12,15] (.nd .lf [7,0,0,0,9,12,15,15] .lf)) [7,0,0,3,3,6,15,15] (.nd (.nd .lf [7,0,0,3,3,9,15,15] .lf) [7,0,0,3,6,6,15,15] .lf)) [7,0,0,3,6,15,15] (.nd (.nd (.nd .lf [7,0,0,3,6,15,15,15] .lf) [7,0,0,3,9,9,15,15] (.nd .lf [7,0,0,3,9,15,15] .lf)) [7,0,0,3,9,15,15,15] (.nd (.nd .lf [7,0,0,6,6,12,15,15] .lf) [7,0,0,6,12,12,15,15] .lf))) [7,0,0,6,12,15,15] (.nd (.nd (.nd (.nd .lf [7,0,0,6,12,15,15,15] .lf) [7,0,0,9,9,12,15,15] (.nd .lf [7,0,0,9,12,12,15,15] .lf)) [7,0,0,9,12,15,15] (.nd (.nd .lf [7,0,0,9,12,15,15,15] .lf) [7,0,3,3,6,15,15,15] .lf)) [7,0,3,3,9,15,15,15] (.nd (.nd (.nd .lf [7,0,3,6,6,15,15,15] .lf) [7,0,3,6,15,15,15] .lf) [7,0,3,6,15,15,15,15] (.nd (.nd .lf [7,0,3,9,9,15,15,15] .lf) [7,0,3,9,15,15,15] .lf)))) [7,0,3,9,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [7,0,6,6,12,15,15,15] .lf) [7,0,6,12,12,15,15,15] (.nd .lf [7,0,6,12,15,15,15] .lf)) [7,0,6,12,15,15,15,15] (.nd (.nd .lf [7,0,9,9,12,15,15,15] .lf) [7,0,9,12,12,15,15,15] .lf)) [7,0,9,12,15,15,15] (.nd (.nd (.nd .lf [7,0,9,12,15,15,15,15] .lf) [7,3,3,6,15,15,15,15] .lf) [7,3,3,9,15,15,15,15] (.nd (.nd .lf [7,3,6,6,15,15,15,15] .lf) [7,3,6,15,15,15,15] .lf))) [7,3,6,15,15,15,15,15] (.nd (.nd (.nd (.nd .lf [7,3,9,9,15,15,15,15] .lf) [7,3,9,15,15,15,15] (.nd .lf [7,3,9,15,15,15,15,15] .lf)) [7,6,6,12,15,15,15,15] (.nd (.nd .lf [7,6,12,12,15,15,15,15] .lf) [7,6,12,15,15,15,15] .lf)) [7,6,12,15,15,15,15,15] (.nd (.nd (.nd .lf [7,9,9,12,15,15,15,15] .lf) [7,9,12,12,15,15,15,15] .lf) [7,9,12,15,15,15,15] (.nd (.nd .lf [7,9,12,15,15,15,15,15] .lf) [8,0,0,0,0,0,0,3,6] .lf))))) [8,0,0,0,0,0,0,3,9] (.nd (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,0,0,6,12] .lf) [8,0,0,0,0,0,0,9,12] (.nd .lf [8,0,0,0,0,0,3,3,6] .lf)) [8,0,0,0,0,0,3,3,9] (.nd (.nd .lf [8,0,0,0,0,0,3,6] .lf) [8,0,0,0,0,0,3,6,6] .lf)) [8,0,0,0,0,0,3,6,15] (.nd (.nd (.nd .lf [8,0,0,0,0,0,3,9] .lf) [8,0,0,0,0,0,3,9,9] (.nd .lf [8,0,0,0,0,0,3,9,15] .lf)) [8,0,0,0,0,0,6,6,12] (.nd (.nd .lf [8,0,0,0,0,0,6,12] .lf) [8,0,0,0,0,0,6,12,12] .lf))) [8,0,0,0,0,0,6,12,15] (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,0,9,9,12] .lf) [8,0,0,0,0,0,9,12] (.nd .lf [8,0,0,0,0,0,9,12,12] .lf)) [8,0,0,0,0,0,9,12,15] (.nd (.nd .lf [8,0,0,0,0,3,3,6,15] .lf) [8,0,0,0,0,3,3,9,15] .lf)) [8,0,0,0,0,3,6,6,15] (.nd (.nd (.nd .lf [8,0,0,0,0,3,6,15] .lf) [8,0,0,0,0,3,6,15,15] .lf) [8,0,0,0,0,3,9,9,15] (.nd (.nd .lf [8,0,0,0,0,3,9,15] .lf) [8,0,0,0,0,3,9,15,15] .lf)))) [8,0,0,0,0,6,6,12,15] (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,6,12,12,15] .lf) [8,0,0,0,0,6,12,15] (.nd .lf [8,0,0,0,0,6,12,15,15] .lf)) [8,0,0,0,0,9,9,12,15] (.nd (.nd .lf [8,0,0,0,0,9,12,12,15] .lf) [8,0,0,0,0,9,12,15] .lf)) [8,0,0,0,0,9,12,15,15] (.nd (.nd (.nd .lf [8,0,0,0,3,3,6,15,15] .lf) [8,0,0,0,3,3,9,15,15] .lf) [8,0,0,0,3,6,6,15,15] (.nd (.nd .lf [8,0,0,0,3,6,15,15] .lf) [8,0,0,0,3,6,15,15,15] .lf))) [8,0,0,0,3,9,9,15,15] (.nd (.nd (.nd (.nd .lf [8,0,0,0,3,9,15,15] .lf) [8,0,0,0,3,9,15,15,15] (.nd .lf [8,0,0,0,6,6,12,15,15] .lf)) [8,0,0,0,6,12,12,15,15] (.nd (.nd .lf [8,0,0,0,6,12,15,15] .lf) [8,0,0,0,6,12,15,15,15] .lf)) [8,0,0,0,9,9,12,15,15] (.nd (.nd (.nd .lf [8,0,0,0,9,12,12,15,15] .lf) [8,0,0,0,9,12,15,15] .lf) [8,0,0,0,9,12,15,15,15] (.nd (.nd .lf [8,0,0,3,3,6,15,15,15] .lf) [8,0,0,3,3,9,15,15,15] .lf)))))) [8,0,0,3,6,6,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,3,6,15,15,15] .lf) [8,0,0,3,6,15,15,15,15] (.nd .lf [8,0,0,3,9,9,15,15,15] .lf)) [8,0,0,3,9,15,15,15] (.nd (.nd .lf [8,0,0,3,9,15,15,15,15] .lf) [8,0,0,6,6,12,15,15,15] .lf)) [8,0,0,6,12,12,15,15,15] (.nd (.nd (.nd .lf [8,0,0,6,12,15,15,15] .lf) [8,0,0,6,12,15,15,15,15] (.nd .lf [8,0,0,9,9,12,15,15,15] .lf)) [8,0,0,9,12,12,15,15,15] (.nd (.nd .lf [8,0,0,9,12,15,15,15] .lf) [8,0,0,9,12,15,15,15,15] .lf))) [8,0,3,3,6,15,15,15,15] (.nd (.nd (.nd (.nd .lf [8,0,3,3,9,15,15,15,15] .lf) [8,0,3,6,6,15,15,15,15] (.nd .lf [8,0,3,6,15,15,15,15] .lf)) [8,0,3,6,15,15,15,15,15] (.nd (.nd .lf [8,0,3,9,9,15,15,15,15] .lf) [8,0,3,9,15,15,15,15] .lf)) [8,0,3,9,15,15,15,15,15] (.nd (.nd (.nd .lf [8,0,6,6,12,15,15,15,15] .lf) [8,0,6,12,12,15,15,15,15] .lf) [8,0,6,12,15,15,15,15] (.nd (.nd .lf [8,0,6,12,15,15,15,15,15] .lf) [8,0,9,9,12,15,15,15,15] .lf)))) [8,0,9,12,12,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [8,0,9,12,15,15,15,15] .lf) [8,0,9,12,15,15,15,15,15] (.nd .lf [8,3,3,6,15,15,15,15,15] .lf)) [8,3,3,9,15,15,15,15,15] (.nd (.nd .lf [8,3,6,6,15,15,15,15,15] .lf) [8,3,6,15,15,15,15,15] .lf)) [8,3,6,15,15,15,15,15,15] (.nd (.nd (.nd .lf [8,3,9,9,15,15,15,15,15] .lf) [8,3,9,15,15,15,15,15] .lf) [8,3,9,15,15,15,15,15,15] (.nd (.nd .lf [8,6,6,12,15,15,15,15,15] .lf) [8,6,12,12,15,15,15,15,15] .lf))) [8,6,12,15,15,15,15,15] (.nd (.nd (.nd (.nd .lf [8,6,12,15,15,15,15,15,15] .lf) [8,9,9,12,15,15,15,15,15] (.nd .lf [8,9,12,12,15,15,15,15,15] .lf)) [8,9,12,15,15,15,15,15] (.nd (.nd .lf [8,9,12,15,15,15,15,15,15] .lf) [9,0,0,0,0,0,0,0,3,6] .lf)) [9,0,0,0,0,0,0,0,3,9] (.nd (.nd (.nd .lf [9,0,0,0,0,0,0,0,6,12] .lf) [9,0,0,0,0,0,0,0,9,12] .lf) [9,0,0,0,0,0,0,3,6] (.nd (.nd .lf [9,0,0,0,0,0,0,3,6,15] .lf) [9,0,0,0,0,0,0,3,9] .lf))))) [9,0,0,0,0,0,0,3,9,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,0,0,0,6,12] .lf) [9,0,0,0,0,0,0,6,12,15] (.nd .lf [9,0,0,0,0,0,0,9,12] .lf)) [9,0,0,0,0,0,0,9,12,15] (.nd (.nd .lf [9,0,0,0,0,0,3,6,15] .lf) [9,0,0,0,0,0,3,6,15,15] .lf)) [9,0,0,0,0,0,3,9,15] (.nd (.nd (.nd .lf [9,0,0,0,0,0,3,9,15,15] .lf) [9,0,0,0,0,0,6,12,15] (.nd .lf [9,0,0,0,0,0,6,12,15,15] .lf)) [9,0,0,0,0,0,9,12,15] (.nd (.nd .lf [9,0,0,0,0,0,9,12,15,15] .lf) [9,0,0,0,0,3,6,15,15] .lf))) [9,0,0,0,0,3,6,15,15,15] (.nd (.nd (.nd (.nd .lf [9,0,0,0,0,3,9,15,15] .lf) [9,0,0,0,0,3,9,15,15,15] (.nd .lf [9,0,0,0,0,6,12,15,15] .lf)) [9,0,0,0,0,6,12,15,15,15] (.nd (.nd .lf [9,0,0,0,0,9,12,15,15] .lf) [9,0,0,0,0,9,12,15,15,15] .lf)) [9,0,0,0,3,6,15,15,15] (.nd (.nd (.nd .lf [9,0,0,0,3,6,15,15,15,15] .lf) [9,0,0,0,3,9,15,15,15] .lf) [9,0,0,0,3,9,15,15,15,15] (.nd (.nd .lf [9,0,0,0,6,12,15,15,15] .lf) [9,0,0,0,6,12,15,15,15,15] .lf)))) [9,0,0,0,9,12,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,9,12,15,15,15,15] .lf) [9,0,0,3,6,15,15,15,15] (.nd .lf [9,0,0,3,6,15,15,15,15,15] .lf)) [9,0,0,3,9,15,15,15,15] (.nd (.nd .lf [9,0,0,3,9,15,15,15,15,15] .lf) [9,0,0,6,12,15,15,15,15] .lf)) [9,0,0,6,12,15,15,15,15,15] (.nd (.nd (.nd .lf [9,0,0,9,12,15,15,15,15] .lf) [9,0,0,9,12,15,15,15,15,15] .lf) [9,0,3,6,15,15,15,15,15] (.nd (.nd .lf [9,0,3,6,15,15,15,15,15,15] .lf) [9,0,3,9,15,15,15,15,15] .lf))) [9,0,3,9,15,15,15,15,15,15] (.nd (.nd (.nd (.nd .lf [9,0,6,12,15,15,15,15,15] .lf) [9,0,6,12,15,15,15,15,15,15] (.nd .lf [9,0,9,12,15,15,15,15,15] .lf)) [9,0,9,12,15,15,15,15,15,15] (.nd (.nd .lf [9,3,6,15,15,15,15,15,15] .lf) [9,3,6,15,15,15,15,15,15,15] .lf)) [9,3,9,15,15,15,15,15,15] (.nd (.nd (.nd .lf [9,3,9,15,15,15,15,15,15,15] .lf) [9,6,12,15,15,15,15,15,15] .lf) [9,6,12,15,15,15,15,15,15,15] (.nd (.nd .lf [9,9,12,15,15,15,15,15,15] .lf) [9,9,12,15,15,15,15,15,15,15] .lf))))))))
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
def sb36 : List (List Nat × List (Nat × Nat)) := [([8,9,9,12,15,15,15,15,15],[]),([8,9,12,12,15,15,15,15,15],[]),([8,9,12,15,15,15,15,15],[]),([8,9,12,15,15,15,15,15,15],[]),([9,0,0,0,0,0,0,0,3,6],[]),([9,0,0,0,0,0,0,0,3,9],[]),([9,0,0,0,0,0,0,0,6,12],[]),([9,0,0,0,0,0,0,0,9,12],[]),([9,0,0,0,0,0,0,3,6],[]),([9,0,0,0,0,0,0,3,6,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc36 : sb36.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb37 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,0,0,3,9],[]),([9,0,0,0,0,0,0,3,9,15],[]),([9,0,0,0,0,0,0,6,12],[]),([9,0,0,0,0,0,0,6,12,15],[]),([9,0,0,0,0,0,0,9,12],[]),([9,0,0,0,0,0,0,9,12,15],[]),([9,0,0,0,0,0,3,6,15],[]),([9,0,0,0,0,0,3,6,15,15],[]),([9,0,0,0,0,0,3,9,15],[]),([9,0,0,0,0,0,3,9,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc37 : sb37.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb38 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,0,6,12,15],[]),([9,0,0,0,0,0,6,12,15,15],[]),([9,0,0,0,0,0,9,12,15],[]),([9,0,0,0,0,0,9,12,15,15],[]),([9,0,0,0,0,3,6,15,15],[]),([9,0,0,0,0,3,6,15,15,15],[]),([9,0,0,0,0,3,9,15,15],[]),([9,0,0,0,0,3,9,15,15,15],[]),([9,0,0,0,0,6,12,15,15],[]),([9,0,0,0,0,6,12,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc38 : sb38.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb39 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,9,12,15,15],[]),([9,0,0,0,0,9,12,15,15,15],[]),([9,0,0,0,3,6,15,15,15],[]),([9,0,0,0,3,6,15,15,15,15],[]),([9,0,0,0,3,9,15,15,15],[]),([9,0,0,0,3,9,15,15,15,15],[]),([9,0,0,0,6,12,15,15,15],[]),([9,0,0,0,6,12,15,15,15,15],[]),([9,0,0,0,9,12,15,15,15],[]),([9,0,0,0,9,12,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc39 : sb39.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb40 : List (List Nat × List (Nat × Nat)) := [([9,0,0,3,6,15,15,15,15],[]),([9,0,0,3,6,15,15,15,15,15],[]),([9,0,0,3,9,15,15,15,15],[]),([9,0,0,3,9,15,15,15,15,15],[]),([9,0,0,6,12,15,15,15,15],[]),([9,0,0,6,12,15,15,15,15,15],[]),([9,0,0,9,12,15,15,15,15],[]),([9,0,0,9,12,15,15,15,15,15],[]),([9,0,3,6,15,15,15,15,15],[]),([9,0,3,6,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc40 : sb40.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb41 : List (List Nat × List (Nat × Nat)) := [([9,0,3,9,15,15,15,15,15],[]),([9,0,3,9,15,15,15,15,15,15],[]),([9,0,6,12,15,15,15,15,15],[]),([9,0,6,12,15,15,15,15,15,15],[]),([9,0,9,12,15,15,15,15,15],[]),([9,0,9,12,15,15,15,15,15,15],[]),([9,3,6,15,15,15,15,15,15],[]),([9,3,6,15,15,15,15,15,15,15],[]),([9,3,9,15,15,15,15,15,15],[]),([9,3,9,15,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc41 : sb41.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb42 : List (List Nat × List (Nat × Nat)) := [([9,6,12,15,15,15,15,15,15],[]),([9,6,12,15,15,15,15,15,15,15],[]),([9,9,12,15,15,15,15,15,15],[]),([9,9,12,15,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc42 : sb42.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srows : sT.toList = ((((((sb0 ++ sb1) ++ (sb2 ++ (sb3 ++ sb4))) ++ ((sb5 ++ sb6) ++ (sb7 ++ (sb8 ++ sb9)))) ++ (((sb10 ++ sb11) ++ (sb12 ++ (sb13 ++ sb14))) ++ ((sb15 ++ (sb16 ++ sb17)) ++ (sb18 ++ (sb19 ++ sb20))))) ++ ((((sb21 ++ sb22) ++ (sb23 ++ (sb24 ++ sb25))) ++ ((sb26 ++ (sb27 ++ sb28)) ++ (sb29 ++ (sb30 ++ sb31)))) ++ (((sb32 ++ sb33) ++ (sb34 ++ (sb35 ++ sb36))) ++ ((sb37 ++ (sb38 ++ sb39)) ++ (sb40 ++ (sb41 ++ sb42))))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sgood : ∀ x, sT.mem x = true → ∃ h, sP x h = true := cover _ _ srows (all_app (all_app (all_app (all_app (all_app sc0 sc1) (all_app sc2 (all_app sc3 sc4))) (all_app (all_app sc5 sc6) (all_app sc7 (all_app sc8 sc9)))) (all_app (all_app (all_app sc10 sc11) (all_app sc12 (all_app sc13 sc14))) (all_app (all_app sc15 (all_app sc16 sc17)) (all_app sc18 (all_app sc19 sc20))))) (all_app (all_app (all_app (all_app sc21 sc22) (all_app sc23 (all_app sc24 sc25))) (all_app (all_app sc26 (all_app sc27 sc28)) (all_app sc29 (all_app sc30 sc31)))) (all_app (all_app (all_app sc32 sc33) (all_app sc34 (all_app sc35 sc36))) (all_app (all_app sc37 (all_app sc38 sc39)) (all_app sc40 (all_app sc41 sc42))))))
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


def pairCode (p : Fin 6 × Fin 6) : Nat := 2 ^ p.1.val ||| 2 ^ p.2.val
def reference (x : Fin 6 → Bool) : Bool :=
  (((x 3) && (x 4)) || (((x 1) && (x 5)) || (((x 2) && (!(x 5))) || ((x 0) && ((x 5) || ((x 4) || ((x 1) || (x 3))))))))
def pairInput (i j : Fin 6) := List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)
theorem codeInputs : ∀ p : Fin 6 × Fin 6, List.ofFn (pt 6 (pairCode p)) = pairInput p.1 p.2 := by
  decide +kernel
theorem graphRow : ∀ i j : Fin 6, reference (pt 6 (pairCode (i,j))) =
    (4311358 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by decide +kernel
def samplePairs : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]
def points := samplePairs.map pairCode
theorem enc_congr_rows {n : Nat} (f g : BFn n) (l : List Nat)
    (h : ∀ v ∈ l, f (pt n v) = g (pt n v)) : encL f l = encL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [encL]
    rw [h a (by simp), ih (fun v hv => h v (by simp [hv]))]
def M_ : ℕ := 2097151

def Y_ : ℕ := 81086

def XS_ : List ℕ := [63, 1986, 30852, 233736, 860688, 1721376]

def PD_ : List (ℕ × ℕ) := [(1, 107233), (2, 95121), (3, 72489), (4, 77685), (5, 13659), (6, 14412), (7, 16071), (8, 7554), (9, 3104), (10, 1265), (11, 153), (12, 173), (13, 183), (14, 58), (15, 60), (16, 31), (17, 14), (18, 6), (19, 2)]

def PM_ : List (ℕ × ℕ) := [(0, 81086), (6, 81086), (8, 81086), (9, 81086), (14, 81086), (15, 81086), (17, 81086), (18, 81086), (19, 81086), (20, 81086)]

def G_ : List (List ℕ) := [[0,1,2,4,3,5,6,7,9,8,10,11,13,12,14,18,16,19,15,17,20]]


abbrev Hints := List (Nat × Nat)
abbrev Row := List Nat × Hints
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wd : Array Nat := #[1721376,860688,1735844,233736,375775,2057776,883348,30852,1986,63,1824040,2064052,1722338,1721407,1236463,866964,260492,2066299,1834412,2095165,862162,6,376799,14468,1028888,7,2097088,375807,102664,235466,374813,5,2082683,375744,1786912,2080767,113036,14527,30911,1735871,32710,376770,244108,16326,1721378,1801380,2058226,506847,1721504,1721380,1736678,1735846,860690,361307,877072,1704992,1721384,65536,1725472,1863415,860720,1197088,65599,233791,900063,861712,1213803,4,860735,39375,8,342676,860696,884694,2094904,1211556,1721392,1720352,1735852,860816,16384,2097151,860692,864784,392159,2057264,376831,104394,96388,1030106,1722367,1047452,1786928,336400,1760751,1754475,1721632,114638,1824746,991760,2047,1721344,229640,2095293,2095421,65544,1590304,67522,2097092,1801396,1087,1949695,1244655,1556479,250120,31876,129420,2057778,262094,1735860,1729568,30854,233480,1236975,131072,1824063,1024,861714,2018,234760,18370,374847,375773,30884,861840,860724,1786920,80004,233752,2057784,1234989,96396,2095677,1791008,30860,31908,1604772,273111,15492,1719460,310239,147456,16447,1026,375759,883350,995856,1008144,1180704,6082,233738,1994,102408,2057780,1720381,14495,4159,161924,15551,1031068,1735840,1823784,2057904,2066240,1801388,1056,67530,15302,233768,4096,1768943,2078781,1220079,860176,1858,374784,1990,860944,1215,1721396,866836,2097084,31878,135168,2082624,2064054,1474,15524,344022,14500,861744,883356,866960,375647,375771,234762,256,1736100,133058,2097120,2096189,2057791,2,375708,69632,32,1152,98568,1721388,1727652,2022,149442,1819944,2061872,1230187,2079743,17408,2064441,114060,2063540,69695,1721400,867988,80063,234954,241928,31108,2080735,2080763,2080825,131135,376798,962,80012,374746,373528,883380,884372,877076,191,14340,1721506,14464,1926704,1031135,883391,506879,507871,2080639,2080704,1068263,860722,69640,14470,65552,504600,852496,375263,260543,233740,233864,128,40911,1721888,1154,882836,359060,113087,1721382,16383,1299752,33099,523231,1735812,2056752,2057744,112652,15494,81862,1834990,2064374,900048,1203364,1014420,2064060,860694,860818,877200,2041392,16388,16416,337874,1834431,506780,16358,59,244104,65560,14476,866972,1195172,866996,8134,16322,71618,196616,14399,1735716,877104,375519,375767,1836659,506824,2097090,319,20480,233728,1236479,861842,31,883344,229384,6335,864792,1725480,6276,881168,916447,196608,371679,758024,102719,2072575,1721826,1301999,2095104,2095167,3,1346,375751,227468,866966,1824042,991768,860698,234888,882708,883220,36,258312,864912,878096,30848,1824008,235983,39423,244159,2058032,506141,245710,137154,1198050,2076671,1786943,147519,16512,1236416,2066303,2070395,2082687,1786936,113068,1058,860700,1795104,261516,1998,861906,233756,30886,1721508,102656,1721386,1824168,1824044,30879,63951,900095,1984115,2049584,233784,878546,131080,30724,135231,1721403,1722210,131328,132096,2031615,2066427,2082811,2096127,2096639,2097096,1795120,311234,1735868,1588388,129164,40898,100298,879252,310208,0,10,130,384,65800,1066016,22660,235916,145540,1735808,2033200,2056240,1721760,4352,31686,392132,2097124,4104,1847031,32767,65792,234248,235519,1028927,2097119,1734820,1197119,1721535,1722342,1787874,2096125,231370,1801404,2010,103690,103882,200704,1834414,67546,24,34,103688,1310124,1932980,2030,16334,375837,310231,102666,376783,862868,6090,12,862928,69652,102696,1725600,860728,860820,864788,1928912,899613,1803560,1807656,30892,39360,524288,374809,375616,1080484,1425407,1554493,1555455,1555839,2026,103370,234442,2095805,4287,867007,1984,4224,1994487,131104,168200,392191,393183,655360,1572863,2086779,2097023,2097135,2097147,2097149,901087,2096317,496475,1722346,18402,231242,20543,114062,114126,1410,860726,81870,342036,38,376774,1408,234792,30876,1031128,96412,113024,1573920,113038,1731748,884404,1834156,375135,375755,96404,15814,866452,311263,375965,376795,1735854,310223,44,375748,258,1282,374941,2247,1725476,1733664,2096160,868880,14724,2063412,862935,38925,162948,196656,227460,309277,992016,1600676,991792,992784,1486847,1556416,1556447,1556459,233772,766216,10372,391325,17414,30862,377691,2097122,2031552,40,61,132,1280,2088959,251850,671744,1720383,1721391,1721405,1722304,1722306,1722336,1722016,1761263,22466,1212457,1725503,17471,2096064,862034,1758504,1824032,113052,868020,15526,114626,114670,867990,861746,244124,260508,2097126,112908,860732,113055,113614,243980,1834376,15488,234890,260494,866324,27,29,834,960,375776,375645,1188,1218,375325,17440,102668,102680,102792,110856,119048,132128,251144,1824056,2079711,328208,899996,1867511,375769,2062388,2062900,2064016,1322743,260236,260488,6086,14274,235976,1721394,161932,507850,12351,868310,47,264,768,4100,12288,897816,102687,233759,367583,168239,250152,1235439,96644,147840,148480,221184,361343,362459,1734692,774408,1721634,1721640,1722144,1787168,2082656,1726434,18374,2095933,2095133,2095549,1243309,1048542,16575,862166,862170,862194,866258,993234,1861685,9,80028,114092,80020,358548,598032,245132,310215,523164,342708,14502,14492,342684,112780,113028,113032,261548,15490,15519,1719456,40910,598016,376778,1735862,376797,376802,507842,899101,31910,1729584,1186980,1711268,1719332,372674,7622,6272,6287,14336,14365,15296,15327,15359,16351,1791028,2049072,759048,1301960,39308,47567,98312,335888,532480,555140,1998583,162980,200712,200756,227508,244127,306143,309727,310271,374797,374815,374845,375007,375069,375232,375247,375261,375295,375643,375679,375746,375752,375757,467472,861876,995864,995892,997008,1928884,376768,505885,506816,1755115,233788,260524,295771,2017147,374805,370717,38858,40399,233930,104386,362434,371648,161983,15,450,991,1023,2015,37128,39887,81920,1729696,250124,250248,135176,135204,135424,136320,147468,147488,161956,360473,361280,492379,667648,686212,1564671,1736703,2095999,2097115,2064063,1720320,1721663,2081849,1214443,1232367,1236335,1236431,1236455,1236459,1236461,1245167,2031599,2065275,252300,2000763,1863671,2029629,2086973,2095149,2095161,2088896,2096960,861138,1197103,1197538,1234216,1725728,1822760,1823016,1824000,1824552,1832232,862160,862207,883604,235338,235458,114654,868022,245164,344030,245128,245134,343700,112684,1060004,1064100,1191076,1195168,243852,244110,244140,1916596,1834428,103818,867984,376806,233866,241944,1030,14372,14478,14508,15334,67783,104844,104904,1834028,375840,862736,862740,862864,862934,866832,1912528,262739,102700,103816,540672,916380,295755,471568,473748,998036,375780,901979,1228271,2017131,1853043,4034,4038,8130,40386,368578,2111,2239,6207,273088,2053,2180,2240,2303,4039,6148,24576,6598,35279,38912,38975,39119,39247,39367,39371,39373,39391,39407,40959,81928,104911,170447,221196,235789,236031,237519,244686,302047,363487,366621,367071,367455,367552,367567,367579,1729572,367615,368607,404183,498655,506120,506175,506335,506719,506831,506843,506845,507903,1030941,1031167,1032159,1051879,1089007,1215983,1218605,1219055,1219951,1220032,1220047,1220075,1220095,1220591,1285615,2015231,2068479,2070589,2071039,2072447,2072512,2072527,2072571,2078720,2078749,2078777,2078783,2079037,2079680,2079737,2080255,2080576,2080605,2080635,2080706,2080712,2080751,2080765,1234223,1758511,34763,96662,361291,361305,1736356,2065243,2082667,2082681,885595,1101295,1235311,1236427,1769455,2000747,1301932,393158,1822781,1823037,98246,1734717,2095129,2095997,96447,2095936,32718,1320,16386,16392,16516,16546,16640,18431,20484,20520,20608,21760,28672,65810,250175,1045272,1196064,1197056,1824767,2094911,2095098,2096095,860946,860952,861072,861968,865040,1105391,1236207,233754,234376,31110,31116,31620,32132,162180,1542011,2065787,2066267,2066283,2066297,132106,133066,133090,169418,169930,198594,235470,235482,235498,243658,657346,759754,1067045,1300781,1570877,1343,65855,196671,132159]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hd : Array (Nat × Nat) := #[(1024,164207),(1024,374945),(1024,337327),(1024,336271),(112,0),(1024,65711),(1024,334191),(1024,347657),(1024,533842),(144,0),(204,0),(184,0),(1024,337263),(152,0),(104,0),(1024,345610),(1024,336239),(156,0),(240,0),(1024,164079),(1024,532820),(114,0),(185,0),(10,0),(14,0),(1024,440650),(1024,163919),(136,0),(96,0),(196,0),(252,0),(1024,164271),(128,0),(1024,407881),(145,0),(193,0),(1024,164239),(241,0),(1024,66063),(1025,164207),(1024,336404),(192,0),(80,0),(1024,337426),(1024,334255),(1024,334223),(232,0),(206,0),(1025,164271),(1025,334191),(1024,544073),(1024,65871),(106,0),(158,0),(18,0),(1024,98482),(1024,375111),(260,0),(1024,235855),(137,0),(26,0),(82,0),(1024,542026),(22,0),(1024,98642),(1024,33135),(1024,66066),(1024,39279),(154,0),(1024,32943),(296,0),(201,0),(1024,243873),(244,0),(1024,33199),(1024,66068),(202,0),(148,0),(1024,32873),(1024,98735),(1024,33161),(1024,80033),(1024,33289),(168,0),(1024,98671),(72,0),(197,0),(1024,342537),(153,0),(1024,131407),(105,0),(1024,131247),(177,0),(6,0),(1024,375114),(1024,333903),(203,0),(1025,337426),(233,0),(207,0),(176,0),(146,0),(56,0),(216,0),(98,0),(254,0),(205,0),(1025,337327),(1024,39343),(250,0),(1024,334063),(1025,336404),(1024,98633),(316,0),(1024,98639),(1024,375113),(157,0),(74,0),(1024,336975),(159,0),(1024,98479),(1025,164239),(188,0),(116,0),(149,0),(1024,238930),(1024,33167),(249,0),(1024,440481),(198,0),(155,0),(1024,342538),(262,0),(135,0),(143,0),(258,0),(189,0),(1024,39311),(113,0),(1024,335951),(1025,98482),(1024,98537),(169,0),(304,0),(1024,131439),(1025,32873),(308,0),(1025,178517),(30,0),(15,0),(139,0),(253,0),(1024,334354),(1025,336271),(200,0),(17,0),(131,0),(194,0),(1024,39247),(138,0),(1024,238927),(1024,178241),(1024,532815),(257,0),(1024,131252),(1024,131410),(1024,65874),(23,0),(224,0),(228,0),(1024,65650),(1025,65711),(129,0),(11,0),(151,0),(1024,407713),(175,0),(183,0),(1024,336402),(245,0),(259,0),(1024,33007),(1024,533871),(1024,336111),(1024,32935),(103,0),(111,0),(1025,235855),(1024,237908),(1024,164370),(147,0),(191,0),(118,0),(236,0),(1024,39442),(1024,337135),(187,0),(1024,401743),(305,0),(180,0),(1024,33290),(1024,131412),(1024,334356),(1024,238921),(1024,131471),(1024,65684),(181,0),(21,0),(171,0),(179,0),(199,0),(13,0),(99,0),(1025,444948),(1024,374913),(1024,106863),(19,0),(107,0),(288,0),(1024,342247),(297,0),(272,0),(1024,98345),(1024,440647),(1025,409109),(217,0),(225,0),(263,0),(141,0),(1024,131401),(1024,33298),(1024,131311),(27,0),(195,0),(242,0),(134,0),(1024,32847),(58,0),(1024,39233),(1024,65865),(130,0),(1025,235849),(186,0),(246,0),(318,0),(150,0),(97,0),(1024,249353),(1024,336399),(1024,237903),(173,0),(1024,32906),(284,0),(1024,543058),(1024,342409),(1024,184841),(1024,184842),(261,0),(140,0),(133,0),(1024,106927),(119,0),(1024,131474),(1024,131314),(115,0),(1024,374817),(1024,80199),(1024,32839),(1025,334255),(1024,164242),(1024,539978),(1024,348681),(248,0),(1024,131402),(314,0),(1024,374881),(1024,540015),(1024,532847),(1024,380233),(1024,65866),(1024,336303),(2,0),(1024,235695),(1025,337429),(1024,533839),(255,0),(102,0),(117,0),(1024,247306),(1024,33159),(1024,42351),(1024,336244),(1024,164367),(1024,98543),(1024,33170),(1024,538953),(1024,80202),(1024,39314),(1024,32946),(1024,33095),(174,0),(1024,33191),(237,0),(1024,163954),(1024,163988),(1025,334223),(1025,345620),(108,0),(109,0),(172,0),(1024,237898),(1024,33287),(1025,164367),(1024,378186),(190,0),(1024,178697),(1024,178698),(142,0),(1024,163887),(1024,65903),(1024,345609),(1024,32999),(1024,235887),(1025,401936),(1024,348682),(1024,164361),(221,0),(1025,409106),(1024,345185),(73,0),(251,0),(1024,327919),(1024,238095),(1025,343570),(1024,538785),(1024,533679),(1024,178305),(1024,42415),(1024,106895),(1024,32937),(1024,532513),(1024,407879),(1025,33287),(132,0),(1024,244233),(1024,539823),(1024,541871),(1024,380033),(1024,33194),(1024,345607),(1024,98546),(1024,181345),(1024,334226),(1024,374823),(1024,539988),(1025,181589),(1025,336239),(1025,32935),(1025,32839),(1025,32880),(1025,33095),(229,0),(1025,32999),(1024,98834),(110,0),(1024,530799),(1024,337266),(1024,239122),(1024,65876),(7,0),(1024,33129),(1024,243745),(1024,39241),(1024,335983),(1024,52745),(1024,47265),(1024,163951),(1024,33109),(1024,163893),(280,0),(1024,347658),(1024,347265),(120,0),(124,0),(1025,39241),(1024,337295),(1024,342145),(1024,98386),(1025,336405),(1025,114066),(1024,66057),(1024,39137),(1024,435535),(1025,131252),(1024,183817),(1025,337263),(84,0),(1024,32850),(1024,39151),(1024,65679),(1024,131602),(1024,345217),(1024,347503),(1024,41327),(1024,236050),(1024,236052),(1024,238100),(1024,32914),(1024,32948),(1024,39154),(1024,345322),(1024,335919),(1024,336943),(1024,113994),(1024,80201),(1024,41300),(1024,337039),(1024,41359),(1024,42383),(1024,163983),(1024,183649),(1024,114031),(1024,32903),(1024,178407),(1025,98441),(1024,342081),(1024,410785),(1024,541857),(300,0),(276,0),(292,0),(1024,131399),(1024,244234),(1024,131503),(1025,107024),(1024,360623),(1024,235850),(1024,347655),(1024,164359),(1024,184839),(1025,98479),(1025,140819),(1025,164242),(1024,65714),(1025,343442),(1024,444754),(1024,347529),(1024,539892),(1024,533746),(1024,533833),(1024,401748),(1025,150036),(1024,32882),(1025,336303),(1024,32880),(1024,440359),(1024,149842),(1024,532661),(1024,32871),(1024,114004),(1024,181770),(1024,178209),(1024,342055),(1025,342389),(1025,32903),(1024,164213),(1024,334197),(1025,33191),(317,0),(1024,164372),(1024,543087),(1025,337428),(1025,131247),(1024,342442),(1025,33159),(9,0),(75,0),(79,0),(1025,32871),(76,0),(1024,98383),(1024,41391),(1025,106730),(1024,533743),(1024,336106),(1024,337129),(1024,32911),(1024,98644),(1024,33108),(1024,33103),(1024,32852),(1024,33001),(1024,347369),(1024,345167),(1024,347215),(1024,39242),(1024,533583),(1024,50698),(1024,80393),(1024,53583),(1024,42322),(1024,42319),(1024,98836),(1024,184359),(1024,181601),(1024,348193),(1024,106735),(1024,164362),(1024,345455),(1024,337330),(220,0),(1025,33289),(1025,106634),(1025,164370),(1024,98450),(1024,543049),(1025,370095),(1024,337025),(1024,98634),(1024,533537),(1024,337423),(1024,342535),(1024,237665),(1024,336274),(1024,445778),(1024,337298),(1024,131156),(1024,235634),(1024,131306),(1024,532724),(1024,335969),(1024,409108),(1024,444946),(1024,98740),(1024,65716),(1024,336276),(1024,409103),(1024,39250),(1025,113842),(1024,131114),(1024,39253),(1024,401441),(1024,408916),(1024,164084),(1025,107026),(1024,407591),(1024,116233),(1024,183818),(1024,238767),(1024,66058),(1024,149839),(1024,131250),(1024,337010),(1024,533685),(1024,39093),(1024,98484),(1024,542895),(86,0),(1024,178514),(1024,532660),(1024,533682),(1024,32916),(1024,115873),(1024,98480),(1024,113999),(1024,183631),(322,0),(1025,32937),(1025,244053),(182,0),(278,0),(286,0),(294,0),(222,0),(223,0),(231,0),(239,0),(1024,178529),(1024,342375),(1024,366927),(170,0),(1025,39242),(238,0),(1025,114194),(101,0),(1025,237903),(1025,238927),(88,0),(92,0),(100,0),(1025,183637),(1025,32906)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def headers : Array Nat := #[262,517,277,4359,263,772,4358,8455,12551,292,518,261,516,1027,8454,278,276,532,771,293,16647,773,1792,4613,4373,4614,4868,4374,4389,4360,8709,8469,16646,12550,5124,2048,1028,4869,531,8456,1282,4388,8710,1026,8470,12566,5123,20743,264,8964,547,533,12805,307,1283,787,16901,548,291,12565,6144,4628,1536,5379,8214,12806,5888,12552,8965,16661,8485,4629,308,13061,16662,294,1538,9984,10240,9219,12310,9220,16648,13316,24839,16902,515,8724,519,20757,4644,788,4884,13060,14336,4404,4390,5378,17156,8484,8725,20742,17412,20744,17157,12581,28935,770,4883,33031,802,1281,4643,16406,20758,18432,562,20998,786,8453,22,774,279,4612,1042,12820,9475,5634,12821,24840,546,21,563,803,16677,14080,21253,13315,17411,4615,1537,9474,16421,4870,12580,8500,323,13571,275,16916,18176,1043,21508,4419,16900,20997,21252,21763,16917,2304,28936,16676,9730,17155,28934,24853,4375,20503,4867,5889,24838,16422,17667,4403,8979,8708,37,12549,309,8486,4627,5633,322,8468,4659,4118,530,20502,8740,4133,12804,17666,549,5125,20518,20773,4899,16645,10496,12311,6400,9221,25093,260,8213,564,17922,13826,1539,8963,4357,8980,12596,13570,22528,306,5138,16660,22018,25348,25604,804,37127,45320,4372,8739,8755,20772,29189,22273,4658,12325,8229,17172,12564,8723,1794,24614,12611,1284,26624,41222,33032,65799,5632,5122,4117,1058,9235,12835,16407,29700,13076,33030,40982,30720,24599,8711,8499,21507,37381,45318,49415,1280,4387,9728,4418,4898,21268,5139,13059,4645,5380,534,1029,8215,28695,24869,45319,33540,41223,53511,29444,29445,41224,69895,290,1025,1057,817,5154,20788,8515,12836,12309,17410,9985,28694,12582,33796,25859,25349,24854,37128,8995,1793,9218,6145,5890,4119,9731,20803,16932,8501,32791,28965,24899,16707,33285,25124,29190,24868,28949,37126,49414,21043,22272,514,5377,36,9234,5394,24598,1298,13314,17921,8230,24884,5155,12326,13317,13331,5635,8726,32806,33541,34560,25109,25603,21028,32790,16722,41988,49416,57862,28950,57607,4371,8978,1297,9729,4913,5169,818,20517,17920,26368,20741,17171,16691,13075,13825,16931,21013,2049,12822,8471,28710,9476,16692,4420,25094,30464,36887,24613,36886,34816,33286,61702,26114,21762,29954,13091,41253,37157,65800,67584,53766,78087,62468,4626,4882,4642,801,1041,561,17426,4132,16420,8467,8994,8228,337,1313,338,12819,52,24837,25092,20996,21251,17170,4914,5395,8741,21029,16918,20789,21509,25858,4885,8966,17413,12851,1299,40998,819,5140,4405,324,4900,12595,37141,41477,29699,16706,38146,21012,29459,8514,20818,13586,22784,28980,33046,61703,33061,61733,65829,61958,53541,53526,73991,33045,58117,34306,38147,57622,98567,259,769,545,4897,8483,35,8212,8707,577,9505,13824,12324,20756,16405,16915,578,13330,40997,30208,10241,13827,789,21014,9506,12341,14081,12837,12597,1314,16437,13602,8996,9986,17427,20547,4434,12610,8756,32805,14592,49429,21523,8516,1044,25108,13077,40983,12567,81957,37636,43008,24628,61463,9236,65558,69894,53765,33556,29204,29188,17186,33300,16947,29205,29443,33795,9490,21298,17441,41732,46338,29220,49669,17682,17187,25139,41733,41747,22017,62722,28754,25138,28709,25155,46084,21793,45124,38656,37892,45829,25410,29955,46083,55552,66308,24885,41238,30976,49445,61704,57608,54021,90375,102663,49670,57606,37382,49700,54275,66053,66114,30210,62467,46593,16977,69940,65814,49505,49490,67328,1024,289,4866,4611,5121,785,4417,20,321,5376,5393,12308,4147,5153,51,9250,5409,1553,353,8244,61716,41236,16675,41476,8770,53509,12340,13074,49173,9265,9009,69893,49668,50688,16930,22016,12850,13569,9473,69668,8754,8513,17681,8738,17665,8753,24629,14337,1809,9489,1569,22529,14082,5410,9251,38,25379,37652,9746,339,12852,13062,53286,57382,81942,82182,17443,12612,45093,25364,49190,20999,4134,65813,45828,13092,28693,20532,77846,4630,37637,45573,24883,28964,102662,33284,21058,32835,1059,17442,87808,13346,45333,82692,12355,25122,9761,17937,9745,90149,41492,94245,34051,45108,20501,28963,4674,37396,29458,16721,17201,21073,58161,25409,8769,29489,12625,30209,33825,28948,16435,25107,21761,21522,18177,18688,26625,21569,26880,21329,38402,33301,26129,18433,26370,37698,45349,21538,37891,30466,12626,32836,37397,34066,36931,21059,17923,62723,118822,106759,65573,4915,16708,24900,28981,37173,28966,24870,20774,33062,53512,25110,24855,45334,70915,30211,73781,69955,71680,34307,61493,65859,61763,29715,33091,33076,25860,33316,82184,35072,107269,119557,122903,73992,114951,70150,115461,102693,79872,37142,54020,37171,45619,33571,16436,50180,66054,61972,106804,65798,61717,45827,46098,24898,37186,29490,25378,66099,33330,25123,53510,61718,41237,38401,30465,20833,74291,46339,51200,33315,42752,58881,29219,29234,37651,34049,58672,57697,24929,57682,24914,57667,82243,49475,65844,57652,57877,94471,41507,66563]

def code (x : Nat) : Nat × Nat :=
  if x % 64 < 32 then (x%32, x >>> 6) else
  if (x >>> 6) % 64 < 32 then (x%32 + 32*((x >>> 6)%32), x >>> 12)
  else (x%32 + 32*((x >>> 6)%32) + 1024*((x >>> 12)%32), x >>> 18)

def readCodes : Nat → Nat → List Nat × Nat
  | 0, x => ([],x)
  | k+1, x =>
    let a := code x
    let b := readCodes k a.2
    (a.1 :: b.1,b.2)

def unpackRows : Nat → List Nat → Nat → List Row
  | 0, _, _ => []
  | fuel+1, prev, w =>
    let c := code w
    let v := headers[c.1]?.getD 0
    let d := readCodes (v / 256 % 16) c.2
    let h := readCodes (v / 4096) d.2
    let key := prev.take (v % 16) ++ d.1.map (fun j => wd[j]?.getD 0) ++ prev.drop (prev.length - (v / 16 % 16))
    (key,h.1.map (fun j => hd[j]?.getD (0,0))) :: unpackRows fuel key h.2

def unpackChunk (n : Nat) (ws : List Nat) : List Row :=
  unpackRows n [] (ws.foldr (fun a b => a ||| (b <<< 76)) 0)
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b0 : List Row := [unpackChunk 24 [0xb4a9c68c79091b44ad,0x4a9cb42e2a71a33b52d,0xb5ba0a9c794ed43b438,0x90c5a0ed81b47c4a9c3,0xc7992b821f107e3b66e,0x24edcb1e4246d0aec89,0xe23223e06413917a1f2,0xeb1a423e42f23e2bc23,0xd82b07cc2d879c4a480,0x40b61e523e0b6016942,0x1e51ab0ed06],unpackChunk 24 [0x40b60ed4e42092bb227,0x9395ba82d96984d0b1e,0xd0ea0af42d81b46d42d,0x5a71610eb104d04e84,0x801293a90eb0ed102d8,0x13414ea970eb06d102d,0x60b51ab0bc0b70b63ab,0x6e1621340eb0621f40b,0xfc3ad0c06ac89430b60,0x31a50eb07c0c2d85708,0x10d3983ac1d0],unpackChunk 24 [0xb84d0542d1c92bb227,0x46accfc6ac2f03842d9,0xac4bc6ac1887c42d82d,0x21f10790eb2c7901a03,0xf11b617a386983a4cc0,0xd04a43ace1a62263301,0xe1a62e526d1f317a007,0xeb2d20b606d609803ac,0x7c42e03ac5b814310,0xf39bacb94e1a612d330,0x320b717a3821a61624a,0x3b440b64],unpackChunk 24 [0xd1342c38479092bb227,0x2d820740b6073042d9,0x261134072134304d0b5,0x6ac2050b43ac988b0b6,0x82050b83ac0182d81cc,0x843acb4939c3ac0182d,0x5dc4d025a90b6016a03,0xc2d921e80b606d042d8,0x2c1b42d81b460b6008c,0x12134],unpackChunk 24 [0x817a2c9b838492bb227,0x430eb087c4eb03ad24e,0xa5bb03ad6745e83b41a,0x1c86acc1e85aa0eb2c1,0x441f40eb013a5bb43ac,0x23e2d20b6601a45e81b,0x3492c01b42e560eb1f1,0xee23f2733ad2e52731a,0xeb4ea0d70eb2c19080,0xa17a3060640eb0434e6,0xc190817c23f184d0f06,0x2fc07e5c823f2],unpackChunk 24 [0x50c2d8b705a082bb227,0x16ac2d805a507e0eb4e,0xacea040b6086d42d8ea,0x3b431e90eb086d47983,0x6f1344ec134013ac2d8,0x6d1ab0980b65ac1342,0xb482d82ec4d001690b6,0x81f9723f0675ad703ac,0x1684e64b11f413400eb,0xc0eb2701683b70b5043,0x4810e10eb07205],unpackChunk 24 [0x10b62c1a431682bb227,0x46ac9846ac1c86ac1cc,0xb62a8134081d02d93b,0x21ab1e813430f0b62d4,0x86acc182d804e90b607,0xa43ac2601f81ac8fc1c,0x623e1f107e1d2c80607,0xe117a0843ae07e23f1e,0xe841f417a60d805e810,0x2e5617a601a45],unpackChunk 8 [0x923f0869831e62bb227,0x48f8143117a0182601e,0x9491b40a31f4184d038,0x2586c420479127010c6,0x2b5c2d]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : List Row := [unpackChunk 24 [0x18005a72090a60a31f4,0x4a4824ebc3bc3b4430,0xc69482a90ef06d10c0,0x6b2d26d20812fd481,0x4323f246dcaa0204327,0xcd2cdc13424ec0ee1c0,0x63020419082710ef710,0xcb48448640f06a06600,0xbd0d031220810c1ac1a,0x20479120431a51f2243,0x80fe0f60ad2d2585a0,0x10d6b922250d74819],unpackChunk 24 [0x198c181903f890a307e,0x571713906b1903c1a8,0x641d20431a7481f033,0x9c81e8018c081064485,0xb0614121903c1a8198,0xac2b442284818419844,0x62cf06a306064205bc1,0x848810c89d20740d748,0x6b2c19081b806b5cbf,0x431a7232],unpackChunk 24 [0x482041908c890a307e,0xaf01ac2b52105d0b11,0x3c1a920829c34801819,0xf30b10c0a7401986400,0x2f06b2c190843506b00,0x1a406b2d21120810644,0x20419120641c1985717,0xf06a4820a70d200630,0x3cc2c43029d00661900,0xb484480],unpackChunk 24 [0x6302041905e090a307e,0xcb48448640f06a06600,0xac0e93079c1e57201a,0x1302d4b0bc70c009ccc,0x81887d4c1a84363053b,0x481e56bc19802282744,0x49cb07c0cc2cb15c134,0xcf2c6a0b0d005c1a548,0x4e52],unpackChunk 24 [0xe1d21831a52090a307e,0x4b33f2c2f0190c0b523,0x621b530b2c51e4302d,0x4404e902fc2bd304bcb,0x81884437482f0413048,0x3010641314850640f34,0xd84af4c086d41e523c3,0x3a3090829c3a45a0440,0x2109cd21100f71],unpackChunk 24 [0x5d021b51b62090a307e,0x8c0ac0c4a522429c898,0x409bd0229407d50004a,0xc06d2c188b08b6105ac,0xaa00c0bb405a50002e4,0x2f47cd22d230528c0,0x21282c22c14090a71e0,0xb516e1b],unpackChunk 24 [0x44000a81f32090a307e,0x47806402d49d4780f41,0xd42e12140318402d46a,0x26f3044079caf4c006,0x429c4b45d10e1016940,0x1100ac13a3095b01e02,0xe419898d02754003cc,0x321621740829c6e5211,0x94],unpackChunk 7 [0x6b500829dc2090a307e,0x8f920ed10c25bb8781,0x1440204c016a]].flatten
def t0 : BT := .nd (blockTree b0) [4,2,15551,233736,860688,1735844] (blockTree b1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : List Row := [unpackChunk 24 [0x1b8b14223e2090a307e,0xb107a0816ef49240b2c,0x7018c0814ee48018c5,0xb48c1ba18c0ae050e92,0xb3481e06302b815b248,0x485f4b0712c018c0815,0x22c02343022c00a7064,0x8a905a940],unpackChunk 24 [0x13021770642090a307e,0xcb1322cd88b0ab2c990,0xae2c1ccb08b16a2c6e,0x2c90081d0c06d2c3dcb,0x49d007c40bfd00a840,0x4049900a1402bd04ef4,0x3cc0b3],unpackChunk 24 [0x9d4c08f0642090a307e,0xaa90008ccc081d8c00,0xea2d0ecb07d2c4f863,0x82c1c4b06c2c02c1dcb,0x702c5f4b0ac2c6e8b07,0x2c188b08b0f82c1e8b0,0xc80b12f],unpackChunk 24 [0xb301b460642090a307e,0xcc1f7407d901a940013,0x994c13d404f100838,0xc3500103902c288c08b,0x6d40b2c506730b2c508,0x8143c489b904902900,0x1ccb],unpackChunk 24 [0x4ed000643c2090a307e,0x12006303dcb0814e448,0x3019cb0812fd48b493c,0x2cb14230b00c08b006,0xe40664f107a23507a49,0x18c2cb0813164044031,0x2c03022c0],unpackChunk 24 [0x2cb1421e42090a307e,0xd20e14820569924b449,0x2cf0f4066005f8d8d22,0x2632be486d4eb01982,0x1013a4018500ed78348,0x6f018c0ab3cc5906d01,0x22762dbccb6f22dbc4b,0x6d104a9],unpackChunk 24 [0x1e83b4412a2090a307e,0x7e4f24864003dbd1274,0xc9208b07018c08b0701,0xb19000f3022c1c46a89,0x6a4822c5a8b17d2c1c4,0x2c1b0b00b0772c1f4f0,0x1c0b1ba2c1e0b071],unpackChunk 7 [0x22c1e8f06a2090a307e,0xafcc06d2c4bcb0622c,0x9d500]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : List Row := [unpackChunk 24 [0x34001e806a2090a307e,0x8b07d2c4f8630aa9023,0x712c1b0b00b0772c3a,0xb17d2c2b0b1ba2c1e0b,0x8b43d2c3e0b07a2c1c0,0x6d2cc80b12f2c188b0,0x4ecc],unpackChunk 24 [0x64001a906a2090a307e,0x640afdbd41987dd01f,0xddbd819864eb06613b4,0xb116a9208b0063022c9,0x8b0063022c01e831640,0x1e52c3b4430795e4120,0x44ec48240041bdcd88c,0x3b4],unpackChunk 24 [0x6d122c43212090a307e,0x85e5206d107d5243e11,0xb4b43f0fb06d61e48b4,0x1e91801e848c1e92402,0x61486d41e86ac1e88ac,0x7a46107a2d2301b580,0x407a486b0199be1013a,0x1b48a444868ceb4c12,0x1b42e4c16e2d84],unpackChunk 24 [0x2301b42ec42090a307e,0x6e305fcb0aa06d30b3b,0x986c82b4b1b212b2c51,0x3cd00ad2d0fc3ec2b49,0xa33ad30998b1a32d241,0x6907a2d2301b586d21,0x8a02b4b483ec1b58592,0x2d8ecd206f482b42d8,0x79c4d170782e53a80],unpackChunk 24 [0x6302041905e890a307e,0xcb48448640f06a06600,0xbc1074802285c5841a,0x2066001129482108a12,0xc348018c08106448446,0x4019864003c1a920829,0x62d2301b411123d00a7,0x204190c881ac3b400b,0x640f06a0660063],unpackChunk 24 [0xf4000a740c8890a307e,0x818841d20795cea43d8,0x2d80102e120840794,0x507a04313412006b06d,0x6a0660063020419121a,0xd06f01acb48448640f0,0x2081064486941e810c4,0x120810643b406b2d211,0x18c08106413f06b2d21,0x3c1a920829c3480],unpackChunk 24 [0x1980181a84fc90a307e,0x7806b2d21123d00a740,0x5c3d803cc08b1bb0502,0xb48926d0e91741f4079,0x28045c1214a3018980e,0xdc198eac1e8004ea921,0x485214a301881305dc2,0x800ff1ad48550c30284,0x2c1a434f406b06251d4,0x13b4b07204c],unpackChunk 7 [0x18c0810d6d490a307e,0x8b701e8c045884d01ac,0x1b9e0d24810e1481c]].flatten
def t1 : BT := .nd (blockTree b2) [4,63,1986,244108,866996,1721376] (blockTree b3)
def t2 : BT := .nd t0 [4,63,1986,112652,883348,1735844] t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : List Row := [unpackChunk 24 [0x1ccb3010c4d090a307e,0x1d0c2612c388b0722c,0x30b2c550c30284c08b0,0x22cc18c0722c7a1030f,0x510348005c23f06b07,0x732c22cc2c1b0b0013,0x3fcc28b],unpackChunk 24 [0x3a5000f0c8fc90a307e,0x41ac1c810d6d81ac641,0xa01e89c01e810c1ac69,0x22cc04c06941d0c1981,0x204346306b1681b707,0x40204327906b19000f3,0x189c9208b16a18c1aa,0x980794810c4c41ac1ac,0x181294810e90660],unpackChunk 24 [0x1980047cc1ac90a307e,0x811b948112d066602e0,0x401402f5c06616207a0,0x20419122cb14230640f,0xf448136306619000f30,0x7a0812ab4803cc0810,0x52c2ac10d20fa07a0e6,0x22c5a8b13],unpackChunk 24 [0xe2c1cc10c1ac90a307e,0xd00b2402074301b4b0a,0xbd0127401f100a84099,0x190c0b34049900a1402,0x76407a103d0085f8c01,0xf06a48218c008ccc0,0x22c018c08b],unpackChunk 24 [0x506b2d2101ac90a307e,0x5c27006b0ae2c20433b,0x4022773019cb0c1e820,0x3a45d001f10791c1ac6,0x261741f11b606624698,0xa92241a8588ee491a62,0x4320b748eac1e8510e,0x520b52c2f04302d5e30,0xdc3841990b81e80050b,0x3202c1881305],unpackChunk 24 [0xb49014a0e11c90a307e,0x41a448520bc0690d22c,0x661ea07a5901ad07a1,0x2d4b0bc58c06e2ced9d,0x8c601a419818841f448,0xb95924902cb12b2c52,0x403d4a301b85acc062,0xc3cc3d852960f906b2e,0x690],unpackChunk 24 [0x1b8b15e743cc90a307e,0x419964050690c6801ac,0x1790c4c41ac4401846b,0x7901a01ac106931e414,0x352d6dcb27604348204,0xd86304d41d8c087a0c1,0x1ac2b4b4961681352c9,0x5048af81e80044b4d90,0x983841e44896e06dc20,0x107d01],unpackChunk 8 [0x1982601a41e490a307e,0x746c426d0e93310b958,0xac1adb5161746c10691,0x18c081064480604a43,0x0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : List Row := [unpackChunk 24 [0x6480181a83ac90a307e,0x6d60448261e481b5813,0x480047cc5c01acb48c0,0xe04448205e485b813b7,0x81adb0869831b61f516,0xa920829c3480181909e,0x63d00a74019864003c1,0x7a042dc19982601290f,0x1f30f651d0661900e10,0x4066602e09803d81431,0x606],unpackChunk 24 [0x1b4b0810c98090a307e,0x43d9007a19000f06a48,0x1900e10b8122044b50c,0x6066601a419841f4066,0x45d1b109b44b4cc42e5,0x1b906b6d4585d1b041a,0x5883d9e365122081069,0x6b06e08c516066789b4,0x9810e10660829c2ddc0,0x1900469819869829c1],unpackChunk 24 [0x948e2c21a67090a31f4,0x82074301cc159208106,0x1b710ea8488158ee03d,0xc0640b71223ab1b76f9,0x8f4029c3d019864003c,0x9864003c1a920829c34,0x5100817923d00a7401,0x2cb06e2c508c19],unpackChunk 24 [0x1e820448c2dc90a307e,0x8c06d04c177101988ac,0x901ac2043848f81acb4,0xc081308d100029c3841,0xc508c2c03022c64003c,0x2fd06b0061a649240b2,0xb2730e12353320814e8,0x810e11e406b2730060f,0xc41404199d07a0],unpackChunk 24 [0x12c1c820479090a307e,0x8c401e820434e706b26,0x43d03841ad20814801,0x508c1900810d2006302,0x83ec2041fc5a1240b2c,0xd1006619000f301a81e,0x3022c64003cc081308,0x508c2c],unpackChunk 24 [0xc1682c24038490a307e,0x680fb0060fb0fb08122,0x5b948b484483ec205e1,0x32c9b8b48b282052081,0x904801922d231206731,0x3ba2cb1520922d20120,0x1ad20814820434e806b,0x41a49ec7d4d881406f4,0xadb0010692be1f56c20,0x2041a43981],unpackChunk 24 [0x1982041a43e890a307e,0x6048d8810f60c1ad458,0x792511941981b4b0813,0xc094301c81466482ad4,0xcb08b0ab041a5206e08,0x402074301b4b0ae2c1c,0xf4049d007c402a100b2,0x49900ff4028500a],unpackChunk 7 [0xa4020b30690c90a307e,0x7e1007641b6fa1e01a,0x22c5a863]].flatten
def t3 : BT := .nd (blockTree b4) [4,63,67522,244108,866964,1721376] (blockTree b5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : List Row := [unpackChunk 24 [0xc4022e10690c90a307e,0x43dcc2cb1632c508c13,0xe82050d124902c19cc1,0x1467496ec13b9496e81,0x900811f1496f01e81cc,0x311a0b07305648b08c1,0xb8900899cc0732c2074,0x10c1022540],unpackChunk 24 [0x3fd0089a160c90a307e,0xc6301b5430c8d02a840,0xf508c0732c213b301c,0x3d4b141ccc0ad1a31b2,0x82b468c6c82b4e2c3dc,0x42d926fb07a0815bd4,0x2132056f92081d0c073,0xa91920ab5bf309d8651,0x190081d1616006b2760],unpackChunk 24 [0xb0f71425858090a307e,0x820ff0611ad06b0ad38,0x4f50f651e2e30f6101e,0x9481b54136741acaa04,0x230660a941e07a09417,0xb4b49616806d5044941,0xb406dc0181a49c81ac2,0xcc2cb14230d40b00c08,0x6c196480187c521419,0x4ecc],unpackChunk 24 [0x1ac013b593d890a307e,0x7a001a4488b481a4184,0xc8ee9240b2c528248d0,0x5d08881c88a0888c58c,0x43bd216417a22226148,0xa8198018c081064207e,0x306b06b2d21121903c1,0x681f23330690c488204,0x301c810c1943f83bc31,0x20430651390ef19030f,0x0],unpackChunk 24 [0x64003c30651390a307e,0xc1952183165205bc3bc,0x3c33010640664862cf0,0xb06512204306816506b,0xb706617112206807a06,0xef7170ee2fe3b806b1,0x6a0b07c0cc15c5c80ee,0x641d21a507a0431a748,0xa8198018c0810644850,0x2c44121903c1],unpackChunk 24 [0xb0ad2d21080ee0a31f4,0x8c05c5c1ac10d712006,0xe22c1c8b30b06c0434,0xc003fcc30284c001d0c,0x4322706b19030f30550,0x13406b0810c5c41ac00,0xb06b0010c8fc1acc043,0xd23010641c1ac204306,0x2d3a843049100f50610,0x141a4c0f5],unpackChunk 24 [0x206a30f0c70ee0a31f4,0x84401846b4198510581,0x1030f906b06e2de7419,0x6b1100610c6803d85,0x1cc10610c1ac11035e,0x101e81cc11244820ff3,0x5041a41983fd0081d0c,0x651b80ef0fb3061101f,0x430652320ef0720430,0x20431681f519000f302,0x2c19db0c1ac2d4],unpackChunk 7 [0x1e810c69c817c0a307e,0x742c441208106448694,0xdcc0431fa06b0ad4841,0x5c6]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : List Row := [unpackChunk 24 [0x6dc204317117c0a307e,0x8306b06e7831c1ac1ac,0x91206e08c094301c817,0x840207430407a073044,0xc194af03bc10690662a,0x430651a40ef19000f0,0x1e8106a06619000f302,0xf3020430651780ef40,0x3020419059880ef1900,0x20a70d2006],unpackChunk 24 [0x64003c1a859880a307e,0x6b2d21123d00a740198,0x1bb2d007a00106a2ac0,0x1ac03cc3202c22c3e0b,0xd2001363482045889f0,0xc063022c1c05f8c0810,0xe48007e2735c1ac22c1,0x50004a8c0bc2c2b0307,0x7d],unpackChunk 24 [0x840022907e5c80a307e,0x5a50002e4c0622c22d,0x1e648528c0aa00c0bb4,0x81e90660bb405a50018,0xa506506b041f89d03d9,0x302601e5213107a0431,0xf302043a520bb400169,0x2ed01691b606619000],unpackChunk 24 [0xf3020489819480a307e,0x47cc199812906619000,0xe52044b419980b80660,0x29cc0bd701982046,0x63022c03cc081308d1,0x9122cb14230b00c08b0,0x500c19000f3022c0041,0x0],unpackChunk 24 [0x22c0043d019480a307e,0x9000f30204399200f30,0xd219000f302043e921,0xb1bb2c4d4b0ab2c9901,0x6d2c2b8b0732c22c9f4,0xf100a8402c90081d0c0,0x2bd0127401],unpackChunk 24 [0x14022680c19480a307e,0x20b33003ba3049900a,0x17e411910013dcc2ad4,0xa2c1f4f3022c1c46a8c,0xc1c4b06c2c02c1dcb0e,0x2c1c0b17d2c2b0b0782,0x2ae2c1e8b1fb],unpackChunk 24 [0x12c3e0f0c19480a307e,0x4bcb0622c3dcb08b5e,0x3022c9dd02754002bf3,0x44003663020763001e8,0x4b13e18c2e5408cd02e,0x6c2c02c1dcb0ea2c1f,0x782c1c4b],unpackChunk 7 [0xd2c2b060c19480a307e,0xae2c1e8b1fb2c1c0b17,0x3e0b2]].flatten
def t4 : BT := .nd (blockTree b6) [4,1215,14468,233736,860688,1736678] (blockTree b7)
def t5 : BT := .nd t3 [4,63,233736,376770,991760,1735844] t4
def t6 : BT := .nd t2 [4,63,15492,233736,860688,1721378] t5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : List Row := [unpackChunk 24 [0x22c5a860c19480a307e,0x4ecc12f2c188b0f72c,0x801987dd01f6406a500,0x198640f22d0661903c5,0x8640f3240661903c4a8,0x40f22e0661903c5c819,0xf1210661903dbf01986,0x0],unpackChunk 24 [0x19801848419480a307e,0x8640f6fd0661903c7ac,0xd4c08b3c1a81989c81e,0x64eb4822c6401d90009,0x681a51f54902ca11200,0x705a01ac1981e8e0431,0x22c204c5902c40d2081,0xf302d521b207],unpackChunk 24 [0x22c01e80c5a080a307e,0x16ac1f8706b08b00630,0x26f30bf043001b530bf,0x6d47981990e10169400,0x6b607a41985a5026f40,0xf0c0772d0ec10640660,0x20434822c12fd066001,0x352d790b5e32c9d8b5e,0x1],unpackChunk 24 [0x7301dcf0c19880a307e,0xca6d200f1724822c027,0x6b08407e27306b4902,0x19811f306601812907e,0xd2006302041912110e4,0x2c4403dc4e8c0ed4690,0xf06a482104a920ed,0x6d2c4d81e8260d9d219,0x18781982107d520],unpackChunk 24 [0x1982601841f880a307e,0x20b9301b4b61022910,0x2d2305fcb0aa08c0bb4,0x43a8002d9607a0986d2,0xd20060641e606b2fc13,0x6619000f06a4820a70,0xb0bb40260448f4029d0,0xe91f32e60181e912906,0x602e07a43d9b3811],unpackChunk 24 [0x9100044b47a480a3229,0x810d21061e0101908a0,0x6a06619000f301b4b0,0xb0676dc06b401e8640f,0xc8a03ec19c110bf47d4,0x6b4819c123506b0fb6,0xc0672776d22c19c48c3,0xd6d00f60b607a2c19c,0x6648d6c3d8b2c50673,0x1240a067],unpackChunk 24 [0xf30204306517a0a307e,0x6b041f9716133419000,0x6619000f3020430650,0x204407e06b401e8106a,0x1e80041a8194c883bc,0x63020431651200ef4,0x619000f30204306506b,0xc1acf0c19810640660f,0x11006b2c19cc0671840,0x6dc20431651bc0ef346,0x194],unpackChunk 8 [0x73019c61031bc0a307e,0xef4819c110ed03bcb06,0x94123481cc17830e40,0x204306b1660ef06e08c,0x5e50c488]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : List Row := [unpackChunk 24 [0xf30204306513f0a307e,0xef401e8106a06619000,0x19000f3020430653bb0,0x82ac335401e8106a066,0xc9e12d430655e633327,0xa022c1c010c1ac9f03b,0x1ac1ac2d4c0431685ca,0x1983ac1f84880601f8,0xef51d0660b707a045c,0x10c8fc1acc043134065,0x4631b700],unpackChunk 24 [0xb0710432790650a307e,0x66601e41ac3d8018c08,0xbd701988981e810e90,0x21403064003cc08b050,0x8aac1e83d01e8004191,0x7d043483e81e83981e,0x62c1c4b06c2c02c1dcb,0x1e0b23],unpackChunk 24 [0xb07004306b0650a307e,0x732c22cab8b07a2c7ec,0x9d00b240007430188b0,0x9a100af401f100a8409,0x8b3d02ad402cd00a140,0x4822c6401d9000afcc0,0xf06a],unpackChunk 24 [0x200606a06b0650a307e,0x81e800433b506b14a11,0xac22c3270122401e81a,0x1ac00a1301dc10c1a01,0x83d864003cc0810c3ac,0xac10c9803d8640f0c9e,0x19864003cc0810b7701,0xf407a0640b712204384,0x64003cc0810d20],unpackChunk 24 [0xa00106a0b70650a307e,0xc384488384190489007,0x690c1ad007a06a07a0,0x10c5a04d0aa0018c081,0x3f2a80b50721b20b530,0xac5a0cd42d400431682,0x6c81a8c0431c7d422c1,0x8b0010c1a01ac1a81c8,0xec1c81105a1b7433320,0x20561686c2041a45a03,0x8230230c0010660fb07,0x1c],unpackChunk 24 [0x3bd50720431680a34b6,0x4306606b01807e1c1ac,0x4307e06b001f0c0770,0x62703350010c7a41ac2,0xc1e819c110306b08b06,0x84198010eb81f870ef6,0x6107d01998360066043,0xe60f60b958199806906,0x43848d4198cd069831,0x40eb07e0ef07f0e1122,0xeb85e81105c03d8260,0xd8031220440b70f60],unpackChunk 24 [0x1982041a4307e0a307e,0xc9807a43bc474489458,0x72067042d830ef0010,0x1810810642093687d6,0x6b34b48414608f06a44,0x9480ee0690c1c820430,0x1ac1943f060803c10c1,0x10d716f246d05d410c,0x7d0060420419083418,0xe0602d211a18270f06a,0x1c08670004313406],unpackChunk 7 [0xe70204306b246d1f0a2,0x205670d06014a58706,0x182d560690b50690c3c,0x81d010b5073]].flatten
def t7 : BT := .nd (blockTree b8) [4,4159,233736,376770,860688,1735844] (blockTree b9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : List Row := [unpackChunk 24 [0xa74b1850960c91b47d6,0x40196401b82d42042d9,0xc735c0435c3b86e02d,0xc22a0b508110306e144,0xf05c0c194822b0b517,0xe10817830e40681820,0x90a312c70004306b065,0x8f06a44018108106420,0x810c1ac1b8b4841460,0x194822b0b50690c3c1c,0x6b0651b818200f05c0c,0x1c0430],unpackChunk 24 [0x3c1c0810c1ac955f0a2,0x10c1ac1943842d560c,0xb32285c8242992ddc0,0x10b3084228682f041c5,0x6207d0b306000112907,0x880181081064142cc44,0x50b30607039820a70c3,0xe60a7404d460803c1a8,0x81c0e63c2942cc181c0,0x2cc1801b41101c42cc1,0x6b342d03b400fb2d204,0x5c812d0690c1c820430,0x10c194d0b306000107e,0x60803c108],unpackChunk 24 [0x500106a06520299f136,0x1c0b5405842cc181c0b,0x60081101f82bc2cc18,0x5d4004306b0650680b3,0xbc2600b508158324da4,0x8f06a4401810642093,0x2cc181c0e60a7404d46,0xcd82cc181c0e63c294,0xb3060702d4106a0652,0xf2e70b3060702d50161,0x45062107141e572093a,0xb400fb0040b8142101e,0x816c3213e04b02d01,0x92a92601230c84f926,0x608f06a4401810642],unpackChunk 24 [0x306b34b4842092a97d6,0x1a010d7205bc1a0204,0x41941d420000431a72,0x16dc34529b1cd18200f,0x5d2c614204608307508,0x803f0019b40d0810b61,0x6f05d820440cd0435c4,0xb71750010c1ac1941a0,0xd080f00600435c4e491,0x181081064141804],unpackChunk 24 [0x27003c1a88246ddf0a2,0x204306b06e2d210518,0x203b83842d41a430f07,0x2043165201a018010d7,0xc170204306506e00604,0xd1041901981dc60803,0x34b0670419c610334f,0x4306b0650e134611,0x24ec05d5c06606b1e67,0x20560c1b818010d70fe,0x4b985d5e0c3903b82d4,0x810641418010c4d082,0x2d2105],unpackChunk 24 [0x70204306b24b99f0a2,0x43165203b82d41a430f,0x9c10671840cd701945b,0x2d420560c94331752c1,0x4b484141908251a8980,0xc44b02d520670442038,0x80811033400435c5e09,0xc10c50e624005c5c806,0x7718200f042000001d,0x52841443c307d041907,0xe607508111c34],unpackChunk 24 [0x946b24205e0c82717d6,0x5b15d2c614205119810,0x12440184401b962420,0xb0f40010c1ad70682d2,0x9244b10d031c3b8706,0x8f06a4401810810642,0x1c8204306b34b484146,0x604190822f0ee0690c,0x1823c1a910],unpackChunk 7 [0x1ac1b8b484208bc97d6,0x2b06a0690c3c0e0810c,0x9081ae0ee06a58336a2,0xe06a0829c3071006041,0x0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : List Row := [unpackChunk 24 [0xb700606a206b897d6,0x8414e06a3df381a829d,0x690c1c8204306b34b4,0x836b0ee06a58346c22b,0xb71823c1a9100604190,0xa0e06a3df381a829d00,0x90d3ec3b820560d3e81,0x83410d716f1f206806,0x1823c1a910060420419,0x50800010c4d0d2d2105,0x6b07],unpackChunk 24 [0x159c3452961c7c897d6,0x5d2c614204608307508,0xf81a0019640d0810b61,0x31a7141f03045717203,0x810810641450641c504,0x11014608e3c1a81f401,0xd0435c480d752101f4b,0x8030006c04314c05c5c,0xe2001c],unpackChunk 24 [0x2841001d035c3f897d6,0xc89cd18230f04550130,0x13406e0810c5c4d0010,0xd38204306b06e38c043,0x10f51240c53010641c,0x30f5c5069043d402251,0xd06e01e751144160144,0xcd0440cc94d1440c3e4,0xf42074044241cc11240,0x6a041a41],unpackChunk 24 [0x1a113061100fe25f0a2,0xc1dc01810810c7f04e4,0x6c0000411440c505c5,0x23c2003fc1280080300,0x4e23f16d04322707718,0x8431400419051447073,0x4e812c00f5005001f01,0xf500490214],unpackChunk 24 [0x14007c1031c4e497d6,0x4215b0414fc04b003d4,0x6041aa6003bd056081a,0x11ad4428021498c110f,0x8185110206141110206,0x3440810610c494d1092,0x204470d1021418431a0,0x0],unpackChunk 24 [0x1cc00810610c4e497d6,0x4b0050812c66020ff04,0x1050730049090811ac1,0xb4467c20ff041cc0081,0x41a4205b15d2c614204,0x85006e06a581a41a81a,0x2c030b4440e32c0181,0xd07a48006635],unpackChunk 24 [0x5bc1a000435dbf897d6,0x803c01a800308171720,0xd70641d16c10c695a1,0x10d712034a18441a34f,0x41743441a0906b5c1c8,0x341ac1d410c717134c0,0x9041d0405e0941790c7,0xcbf83f040c3e41dc106,0x1240818431],unpackChunk 7 [0x3b81a011031cbf897d6,0x431a7206e01a0c0435c,0x101f4b1101420419050,0x3010c7e8d752]].flatten
def t8 : BT := .nd (blockTree b10) [5,63,256,1986,244108,866964,1721376] (blockTree b11)
def t9 : BT := .nd t7 [5,2,63,233736,376799,883348,1735844] t8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : List Row := [unpackChunk 24 [0x5c4d0720435c6e097d6,0x9e0c734e06b16d0810c,0x81094041c81783341b,0x1f42074041cc110506e,0x10d723206806a041a4,0x1418431cd1650750800,0xe0c1c8204470d2c0102,0x41cc11241418494fd25,0x8aa010730020441],unpackChunk 24 [0x12d108610323225f0ad,0x4205b1419c274b18508,0x4800662c041206a581a,0x74ff0680435c84fe068,0x811033451031cd0010d,0x8431cd0010d746d0680,0xd14a10500ef41102141,0xa08110d1090810610c,0xdc608f0800435caf01a,0x29c31c1],unpackChunk 24 [0xf04b0051031caf097d6,0x42fc23060820440cd00,0x682cb0bf00c0061103,0x1a0b484142041908435,0x124820443420440d0bc,0xd10017171a40682d20,0x2000001f410451010bd,0x47a9118200f04500],unpackChunk 24 [0xd40900106a5c69097d6,0xa70d100106414511c1c,0x40818425200857810,0x50a00403c158215b04b,0x4440500106a1441ea44,0xf4307708111c34a1111,0x4141849520241791102,0xab04],unpackChunk 24 [0x20460820440c69097d6,0x41a960690816c52c014,0x81107a81b82ac28011,0x110d2c0300181401d4e,0xc5e01a0b48049200a08,0x1dc10c50e624005c5,0x190707718200f042000,0x52841443c307d04],unpackChunk 24 [0x3981d42044705e097d6,0x4660424184946e0c1c8,0x5890816c574b1850814,0x1a0b48049100611006e,0xc1a9100604204190820,0xc694390d2d21051823,0xf06a440181081064141,0x180b846f34b48414608,0x0],unpackChunk 24 [0x1810810641732097d6,0xc1a852c91020a70c2f4,0xecb2440a7403f460803,0x79c1b8b48414b2443c1,0xf8007acabc1c8900141,0x2500692e7240041a850,0x189086243e06246ec6,0xe80772c91003c1d0932,0x9810d7a4d2ac0750505,0x5887e81c8200c],unpackChunk 8 [0xd8c507005c1fa2097d6,0x42007ec007004314004,0x2005f820700af0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : List Row := [unpackChunk 24 [0x7a81dc21831fa2097d6,0xfc349f01d5bfc1d410d,0x1ba008d800c907105c1,0x1aa081c40002c81080,0x1c401821f80803c108,0x6272142005a8017d0,0x1a548492410c695706e,0x244c4],unpackChunk 24 [0x4a810ac0c1e572097d6,0x80080602229087d4200,0x42ec21690800b90418,0x9002f43a5a14a042a80,0x2a17704a0608004206,0x14005808608f09409c0,0x136c440601f85],unpackChunk 24 [0x2169080606d972097d6,0x81f4608f081226442ec,0x4411f34581294440cef,0x50801b924112d4580b8,0x5c141e0132714004588,0x2340800a7044086002f,0x3a8007d041177088a82,0x7700],unpackChunk 24 [0x1001b000017172097d6,0x7a001c000ac001e0007,0x1d01062002003e000,0x20af081f020a8082c82,0x1d810803c20b308284,0x53810038c10801820],unpackChunk 24 [0x53412c01407172097d6,0x4004ee0514a04b00208,0x2549093bf2548c95222,0x3c10800642549493b1,0xf424005498514004608,0xec50435271403c10800,0x49],unpackChunk 24 [0xa0e644004aad72097d6,0x803c108000007704122,0xac00800421770fa4460,0x2f040c51823c2014045,0x7d004f8036d0410b500,0x135001dc00ab0099000,0x0],unpackChunk 24 [0x71001b010d72097d6,0xc01ba00ca00078008d8,0xe80326007ec00700079,0x6ec03e000ab80470001,0xc008016a009f4047100,0xbc01280018800ae001c,0x4],unpackChunk 7 [0x16b001b410d72097d6,0x8108006c000074051c8,0x2c]].flatten
def t10 : BT := .nd (blockTree b12) [5,63,1986,14340,233736,883348,1721504] (blockTree b13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : List Row := [unpackChunk 24 [0x2670420b20d72097d6,0x802e2042001e000a808,0x22504200d001f022ff0,0x290100f841080127080,0x10800700000af042b0,0x2860800a108f882009a,0xff04e],unpackChunk 24 [0x1260801a80d72097d6,0xee8106250100c8c108,0xf8c108007a002cc20,0x4464613dc22e808ab42,0x8607d3c1106a9817e08,0xc4006c000001dc0103a,0x102b06078001],unpackChunk 24 [0x417d3c35c825f0a2,0x620020040f8181e8007,0xdc22750802bf044bc00,0x77076051cc21e8089,0x69089f82007e0108000,0x2e408ac0236608ba422,0x2e5088cc2],unpackChunk 24 [0x4f860402aa0d72097d6,0x77003a8007d00,0xf400ac001e00071001b,0x800f8001e80070005,0x86a42004ec112f00188,0x21fd0ea047dc21f60,0xf900],unpackChunk 24 [0x43d8001d058172097d6,0x911823c20b222d44608,0x32407d18210f602904a,0x210f601f05c9118210f,0x2114608f082bc8b9118,0x4460843d80028411441,0xf06a44608f1eb],unpackChunk 24 [0x760423c1a972097d6,0x528106260414200608,0x35d581a4529b15208b0,0x8006c00324005c227,0x8afc210f600074041cc,0x24107927407713b0860,0xbd0d106425c],unpackChunk 24 [0x780000432742097d6,0x7508f0800a8042b8008,0xa81a4107f446a421822,0xc801c890b54038c2d41,0x8108170594d5af0750d,0x810c50f42410644401,0x5c1a73420060803c1,0x200],unpackChunk 7 [0xe50431a72097d6,0xf60007c0419c008034,0x1]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : List Row := [unpackChunk 24 [0x181089dc31a72097d6,0x5c841d400435ae34200,0x91118200f04205c0653,0xf042043143d09041,0x8200f06a14200018108,0x3460803c10810d1d0d1,0x20c9705c41c820435eb,0x18],unpackChunk 24 [0xc881d420435ec2097d6,0x5c134353d01d57b41d5,0x15604b0051031420000,0x803000000ad0412c0,0xa104e48638a181c8,0x80006042007a0210f6,0x10c8fcd],unpackChunk 24 [0x6941b820435b62097d6,0xa6d82840c1f4d0431c,0x1ed51ac282d982966,0x1c89e41d45a01d42000,0xc1a851823c20c9701ac,0xc01d420435ee3460803,0x6041902c01c88dc1d49,0x18210f06a07d00],unpackChunk 24 [0x436e34b4840b02097d6,0x4190ba81c81a8900106,0x46d41e4707710f0c1f,0x5a42009bc11021e72bd,0x810690a70e907d43808,0x4498c200f044082b04e,0x21b51b6458723444273,0x690a722607d169089bc,0x604a513c20],unpackChunk 24 [0x5882dc0047cc72097d6,0x5f810b5781069110c8,0xf040440861029dc07d0,0x43b11420003c10b5002,0x450f800005c90558214,0x5c98008023e24005c9,0x6c4506e005001182014,0x4ee24005],unpackChunk 24 [0xe85070053b872097d6,0x56cc5078056c851ba05,0x840029c191a0710000,0x7d041177088a82234,0x6c000001dc00ea010ec,0xac006e80078001c400,0x2002003e0007a001c00,0x6],unpackChunk 24 [0x1d013200419072097d6,0x7c08bfc20a8082c8200,0x8f082cc20a1082bc20,0x4f420038c1080182076,0x20853412c000214e04,0x2c048214a04b0],unpackChunk 7 [0x94e4240050f072097d6,0x50800011e414200bf4,0x3c3d]].flatten
def t11 : BT := .nd (blockTree b14) [5,63,1986,14500,233736,866996,1721376] (blockTree b15)
def t12 : BT := .nd t10 [5,63,1986,14468,233736,860692,1721380] t11
def t13 : BT := .nd t9 [5,63,1152,14468,233736,860688,1722338] t12
def t14 : BT := .nd t6 [4,1986,14527,233736,883348,1729584] t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : List Row := [unpackChunk 24 [0xa14400f0e61c825f0a2,0xbc78314400f5c2d440f,0x123047940475002d400,0x2d400bc061048ac20b5,0x3f017bc01020bc13a04,0x475002d405f0003b403,0xed810b5002f1b047940,0x1b8014],unpackChunk 24 [0x2f160417270c72097d6,0xe3009d805e20410b500,0x728044d405b70179005,0x1e803ba09ca82729080,0xc108000ef4108043d00,0x6004f7042b11d8101ca,0x5f8272c084464],unpackChunk 24 [0x101c05f831c825f0a2,0x71184006a97102189f4,0x7d3d710218416a1840,0x61001840771840ea184,0x6101e06101c46101b0,0xe86101c06105f46102b,0x4086103e06106ec6101,0x2bf5c412f18406218,0x1],unpackChunk 24 [0x7604009d431c825f0a2,0x2184007a1710218427,0x135009d86044d41d811,0x2801062263042d4f941,0xc581a72d0010b5002f0,0x88412a14422d0691003,0x1a443d8011d810bc001,0x8b81a4417206910c90,0x610857848451],unpackChunk 24 [0xb04b0051048472097d6,0x511428011003d758215,0x6a04436144081846b,0xd145107a852c02e3245,0x6f682d400bc1010b579,0xf93c91107ac1a4400f3,0xd182106a89c81f46085,0x408610f06a07],unpackChunk 24 [0x182001d81a872097d6,0x10b5790145114a0508,0x10c8450b500cfc00bc1,0x514a1791418841f5145,0x8106e00516b04189878,0xac914a12315208b0052,0x1845329085b001ab248,0x528106260],unpackChunk 24 [0x22c012b2818472097d6,0x86b11529085284e8548,0x528490532a0858c02,0x1041888a4414b8020f5,0x4bc01280018980455f,0xbc00bb081882e4106d0,0x2a818815f2085238044,0x512804],unpackChunk 8 [0xf98112b1281072097d6,0xc21be085009a8f9c114,0x2822eb085a]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : List Row := [unpackChunk 24 [0x12b0058ca1072097d6,0x43d4b8012c01bf005b0,0x2d2045b0ca4116332a0,0xb00a0852eb0418986c5,0x4189858514a06915208,0x282d8575261d2c614a0,0x62fc003ec7f4a06f145,0x879c780199807817706,0x19],unpackChunk 24 [0xf090010640f92097d6,0x4a10510afd810f0c1f5,0x6444b00422813006e1,0xb116c1f2c40a70c2dc1,0x8904bb11109d5810f60,0xfb14a04b062044681a,0xb004079437341982f00,0x106432b3419818800f,0x7d041904941dcf0d10,0xfa01d452841443c3],unpackChunk 24 [0x13c20029dc0662097d6,0x1006042001909048f9,0xf8200ee811350431450,0x518200f06a14200f085,0x29c31ec06e4822ca10,0x905144703ccd10f6040,0x184106e005783140041,0x7c10114],unpackChunk 24 [0xb04b0051030f32097d6,0x511428011003d758215,0x7728444c8494091048,0x30a51313440818431a0,0x9e60e1790c1f4471104,0x18a1861a80040818423,0x58205b04500a43e],unpackChunk 24 [0x1bc2042d831312097d6,0x41901a0d063014a8104,0x8f044d410c50060420,0x934b4841460803c1a85,0x1210c01cb8c0829c323,0x342fd031035048030b0,0xd3e9357cc1d42050477,0x205014af8900112],unpackChunk 24 [0x4b510180b80a52097d6,0xab041082f4314af8904,0x4b9c5006042047ac50,0xd3403c10801bb050142,0xd7d01dc8c01d420502e,0x77006041088a8252b0,0x41581290790773c332c,0x83dc4e8314018108106,0x8412a1440],unpackChunk 24 [0x518200f06a0792097d6,0x42107d4506d002604d8,0x18088a4444184961e4,0x2a82042ec2082e4106d,0xd624261b14b48117f00,0x661e71e0066361003e,0xe0813b7140047cc3a4d,0x7d2c2102f5a102d45b8,0xb05e0],unpackChunk 7 [0x92c2041843a4825f0a2,0x8b2440b516e0602c406,0x2c660b5182c2d420a87,0x602]].flatten
def t15 : BT := .nd (blockTree b16) [5,63,1986,30852,375775,1824040,2057778] (blockTree b17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b18 : List Row := [unpackChunk 24 [0x205b68b0840e92097d6,0xc1983dc00fb2d60692c,0x80273168066242b05d,0x436c07760407e077066,0xa70c2f40181906d8d04,0xf460803c1a852c91020,0xb2443c1ecb2440a7403,0x442260ec0bb08260414,0xa4d1033be0772c660b0,0x4069341701f40602e04,0x10d134660d06],unpackChunk 24 [0x620020431292097d6,0x16021823c2014041b4,0x10c40918200f06a1450,0x9044b47cc1dcaa40018,0xf60a40512c018110c0c,0x14608d0640b80f023e1,0x4082b04e83],unpackChunk 24 [0x308400f0c2e0825f0a2,0x41880604d91104a9126,0x1110612587910041f51,0x106d001880080602229,0x4a042a80042ec2002e4,0xf98441bc95890186c51,0xb0b41e7003ec18c0047,0x2330b43b],unpackChunk 24 [0x4a000013b712d2097d6,0x692c1781f4b0040bd68,0xa062c218b101a4b0610,0x82c00a85cb245b8e2c4,0x16022c6a582c660b51,0xbc92d60692c005b6850,0xb06300132d082801441,0x84c04a92e04c02b000f,0x40010e4ef06d],unpackChunk 24 [0x6e41dc20445f52097d6,0x4184905e442f49114ac,0x816c52c01420460842,0xe441a9e5f61620ec589,0x1b8014204b19850205,0x244249fc908112314b0,0x191c342b812a0327356,0x204],unpackChunk 24 [0x1f460803c191c2097d6,0x20a70da3c21029c3d0,0xa7401f460803c1a851,0x609b082102f4510f604,0x8b2407c60810840a745,0x442108d0524b181887d,0xa2418491ab248ac905e,0x13],unpackChunk 24 [0x6b050f7044e9c2097d6,0x88a84141cc012424204,0x80132002ac1045dc20,0x906d183dc00ae001cc0,0x7c082a020b208207404,0x1260828420af0849c20,0x7608f082cc2],unpackChunk 7 [0xc0838c208611c2097d6,0x48206708b00508113]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19 : List Row := [unpackChunk 24 [0xb0050810866dc2097d6,0x852c014204608205614,0x86044c8106f142042d,0x508110ee0d0ab0a0045,0xc93bf07552307552207,0xc41d54901d4472f0726,0xe0b707211cc01c9624e,0x323e072114941c9],unpackChunk 24 [0xa00604205023e2097d6,0x8012330200145108179,0x501401810810d0e8d4,0x190190d482045006042,0x97442048d5a00604204,0xd050060420438454401,0x6042043f05006042043,0x13724204684500],unpackChunk 24 [0x59d10061370642097d6,0x8d181000a70da08004,0x108018200f0420411,0x2041fda4822c014204b,0x8500604205d14018144,0x9d00b718200f042041a,0x3d7081048d02101a82,0x10],unpackChunk 24 [0x420001900642097d6,0xd108122c68b0050812c,0x3001810810f61510065,0x4301882e86b000040a7,0x810753048c108000423,0x18b0003cb4440694421,0x80000],unpackChunk 24 [0xb0010a210190825f07e,0x5b6848d208b01d1425c,0x1814420566801814420,0xf6800062d10810b4680,0x8123a6800062d108106,0x1810813ea1400062d10,0x844019cc450815f7140,0x15f],unpackChunk 24 [0x20490815b90642097d6,0xc108018200f05408290,0x98082802094b01007f,0x52d0019c00023820bb,0x8012330208d04b017e4,0x720019c00],unpackChunk 24 [0xe01200a0810642097d6,0xc1ec61a72a118984026,0x50069ccb860ef0069,0x2c4068017f01301100b,0x829051232d205206704,0x87fc218644f4142401,0xa9],unpackChunk 7 [0x3ec052c18190825f0a2,0xb12c3edcc980000a02c,0x6020002]].flatten
def t16 : BT := .nd (blockTree b18) [5,63,1986,102664,375807,860688,1735844] (blockTree b19)
def t17 : BT := .nd t15 [5,63,1986,65544,375775,1735844,2057776] t16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : List Row := [unpackChunk 24 [0x33820028860642097d6,0x8028008030034000012,0xbc01a707b1869ca8464,0x4402c01401a732e183,0xb2d20022c2c406804c,0x8e3000a23],unpackChunk 24 [0x208b0050800642097d6,0xc52cb0054821448c509,0x65c20434f035240b2,0x1142b401970814050ad,0x51101a420432fd35208,0xd4d4801230014516c1a,0x2050142b401970810c8,0x0],unpackChunk 24 [0x50ad006408d4825f0a2,0x814090810d3c4d48204,0xa420431e43520811401,0x123001451581a51101,0x1814090810c384d48,0x7208111498d4800813,0x30f40ec2d100679e363,0xc2044151108d01f443c,0xf2],unpackChunk 24 [0x661100f103d0825f0a2,0xc614205d2c05d108644,0x561510065c205b15d2,0x19708106f1510065c2,0x9100f3020a004f05144,0xdc608f06a0fc0770a01,0x6841d4b48414b10f402,0x20060803c337034],unpackChunk 24 [0xe10d881404dc825f0a2,0x841440c59c3c0b1003d,0x34a0441440d1e01dc52,0x20426042b23411035fa,0x692c2041849ec1b82a8,0xdc21034793450812c40,0xe2d2045fc205810eb01,0xd74b0972c20445fb06,0x1018111e8d0840d7f,0x4184af81b852810aa,0x2c40692c],unpackChunk 24 [0x7f41b850042be2097d6,0x7208110aacd0ad0040d,0x4222a11106125e0e60,0x205b15d2c6142051198,0xc4441849783e81c9624,0x14204b4467d4081085d,0x1fc335624205b15d2c6,0x189c850ed10],unpackChunk 24 [0x60420003c1a832097d6,0xee07d440197f9a08000,0xa8d881401c5119844f2,0x408610f604006a97101,0x97fc573341100f22c68,0x6d002051ec506d0021,0x9141b40367242058805,0x40081136143b4008146,0x1b],unpackChunk 8 [0x218106d504d832097d6,0x4506d00205884506d00,0xfc1d4c06a06d1820519,0x2]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : List Row := [unpackChunk 24 [0x117944218acc32097d6,0x4b001b8014204609408,0x813eb143dc00816221,0x2b80073002002ac1785,0xa8082c82081d0106d00,0xaf0849c2225081f020,0xa1085ec2],unpackChunk 24 [0x206a08499e0c825f0a2,0x4207609117e602cc250,0x838c2442a58446609a,0xc005002d42044f0247c,0x9d2c67491e5381b8016,0x62315208b06705d2621,0x502123258909081],unpackChunk 24 [0x20510861230c825f0a2,0x42051b8574b181b8014,0x5d11984602589896252,0x9258a0908162715d2c2,0x4b185081446608ac962,0x50217b27f442058a857,0xd24b38bbc0142051198,0x1],unpackChunk 24 [0xfb05146bc9fc32097d6,0xc5073013f4962b24204,0x4466049820af082046a,0x162c15d2c616c005081,0x4574b097446606d4908,0xae001cc00800ab0418,0x2a020b2082074041b40,0x0],unpackChunk 24 [0x49c2081f018432097d6,0x849820ff0828420af08,0x47e02076086a820b30,0xc08b8420e3082005a86,0x43dc12c016300508113,0x242058b454822c19c11,0xaf4946b],unpackChunk 24 [0x8b8536104af432097d6,0xc6086043dc046124205,0xec008162f14b081443d,0x10a4083dc008113a156,0xc12c01420510f718218,0x20a82a015d2c6143d,0x5081442b864421970ae,0x12b00],unpackChunk 24 [0x17492c22a00c825f0ad,0x85749266384ac0142b8,0x82046b05073002054b,0x30050814466049c20b2,0x41cc008112415d2c616,0xcc64421970730020740,0x305d2c60f5005081441,0xf500507],unpackChunk 7 [0xd1a30731240c825f0a2,0x5173561cd02098c0415,0x4d400ab00fb410]].flatten
def t18 : BT := .nd (blockTree b20) [5,63,1986,233736,371679,864784,1735844] (blockTree b21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : List Row := [unpackChunk 24 [0xae001cc11032097d6,0x116e001b40361011a0,0x2670820b2041cc0081d,0xbfc208b8810ae002a02,0x90c0212708894207c08,0xbc10f70a4053bc23e10,0x3e2089a02082],unpackChunk 24 [0x20ff0820a11032097d6,0xc263108aa02126086a0,0x3e30820b3041b5404c8,0x12776113d82e808ab42,0x821f8081d822d11e87d,0xc0236608ba42269089f,0x112336112e460a],unpackChunk 24 [0xa61108b9440c825f0a2,0x86451f46442ac65d12a,0x86445a86450f46444c,0x10f71910ae191073191,0x41cc644213b5d106d19,0x1f65d10ae191086a574,0xb8420e308b447ddf442,0x18c8213c091fc247e08],unpackChunk 24 [0x86340826331032097d6,0x58051265604f4245cd9,0x603c0274b1850ab041b,0xd24ecce1fd13205d47d,0x4b37105d243b4078501,0x7490ed382f0204523b0,0x37200f900635007f40,0x32f009a8],unpackChunk 24 [0x23c00dcc21032097d6,0x63003d4014023d002d4,0x52f186fc016c004ac01,0x4c4e7491e539d53019d,0x499867468c674b19d25,0x19d24b383d40141cc17,0xd2c612b0050ae05d1a3,0x1],unpackChunk 24 [0x1749982b840c825f0a2,0xaf0819c27492ce143dc,0xb417490ed0bc785d021,0x3d01883b43ddd2c6141,0xc90814fc149b822d204,0x1cc00800ab05b15cd,0x20b2082074041b400ae,0x49c207c082a0],unpackChunk 24 [0x20a10820af6c32097d6,0x912776113d80b308498,0x44f020e30911980760,0x874b185008f4204523b,0x81a4204ed854827419d,0x46081a49636241a919,0x204ee452c0142],unpackChunk 7 [0x19c50f704ee432097d6,0x1cc00800ab05614205,0x1a81b460ae0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b23 : List Row := [unpackChunk 24 [0x20a80820b25832097d6,0x820a1082bc2127081f0,0x2d11e87d13d80b30849,0x113c0838c2446601d82,0x9806709d2c614023c08,0x1420511980810b615d4,0x4d410b415d2c6],unpackChunk 24 [0x769108f0b40c825f0a2,0x510862f0681a84c8163,0x885132058e05449bc1a,0x713200fb4106f14218a,0x814421911321974423d,0xc8122015d3b3187f44c,0x65c4c812211510865c4,0x3c0f14fb47f8115108,0xd86c9ce0b0ab0a01850,0x24019d0f1181889],unpackChunk 24 [0xb5c9089d860c825f0a2,0x253204073905d0f10a,0xc1844fbd84a00913ee6,0x14a261284244fc5844f,0x42ac2805443c584a309,0x301d82fc2ac3ec92c61,0xd0ac301d9ce86c83b40,0x81d82fc20fb3103500e,0x120bf301d98e46c],unpackChunk 24 [0x1198081d041602097d6,0xb2108b4d7492ce14205,0xa8d74b1850814466020,0xb3850814466020a4104,0x2406e0ed2c1b4031d24,0x601f041720774421843,0x711290d74b185081446,0xd74b18508144660212,0x14210cc],unpackChunk 24 [0xd7492c2118e8825f0ad,0xcf401f460803c1a81fc,0x82bc422e34b48414ef,0x412135d2c6142051198,0x5d2c614205119808284,0x1420511980849842e33,0x1f460803c1a9d35d2c6,0x8144660251e14cb0f40,0x6e0050],unpackChunk 24 [0x211174b09e74825f0a2,0x51086107ac1b83b4031,0x606127235d2c61420,0x60803c1a81a8d3402a9,0xcbc514466113cbb81f4,0x3c43060843d007d1823,0x219100618b442191006,0x288b44],unpackChunk 24 [0xb0171e0101a8825f07e,0x1100f6da74b18508174,0xd0c4466113d607d4466,0xf0fb4401862d10063c2,0xd14401862d100660f06,0x48ce0878021690983,0xc00d000],unpackChunk 7 [0x200a00200f06a2097d6,0x1300180006301101]].flatten
def t19 : BT := .nd (blockTree b22) [5,63,1986,233736,376799,860690,1735844] (blockTree b23)
def t20 : BT := .nd t18 [5,63,1986,233736,375775,860688,1735844] t19
def t21 : BT := .nd t17 [5,63,1986,113036,883348,1047452,1721376] t20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24 : List Row := [unpackChunk 24 [0x508b0b100f06a2097d6,0x280b0a9087fc200618,0x85a426020002b12c00,0x48d10f160e0828820bb,0x9200a00200c00d00000,0x69c1ec61a773b1],unpackChunk 24 [0x100b00500606a2097d6,0xb101a01300180006301,0xf234781000288c08b0,0xd2c6142051198081d84,0x6114cc2bc50842e735,0x179401c9153416d2d10,0xe0050812c0051086789,0x6],unpackChunk 24 [0x48c574b09e40825f0a2,0xab25122b06946024018,0x849440186d5a441c061,0xb0050813422c0042001,0x45f4600646114506704,0x1ac6910ac180184e854,0x1006124691071191006,0x7d19113e18469106c19,0x110],unpackChunk 24 [0x19107718440825f0a2,0x41e06441c46441b0644,0x441e86441c06446e864,0xd19112f191062191086,0x98446a5844013b5d106,0x820e304b447ddf447d,0x10864402655c4f4213c,0xb3811e02cb0a205],unpackChunk 24 [0x134274b00440825f0a2,0xcb2c01419c174b18508,0x1910066da4822ca042f,0x574b18508174b017442,0x17442191581a40181a4,0x182d9a74b18508174b0,0xa889449bc1a4bc09440,0x0],unpackChunk 24 [0x6443a8606f40825f0a2,0x6944018881a44219100,0x13e5d11fe181f512210,0x60fbc24403ee5dd0f1,0x914a26128423f10913f,0x775d1086443c584a30,0x201d1e1185d4005d063,0x9d1ee19d1ed1888c022,0x1d0631],unpackChunk 24 [0x69d06308640825f0a2,0x3d15d2c614205d2c00a,0xf83edd009941f43bc21,0x3ed8007803ec1d82fc4,0xcb0ef043b4b0760bf00,0xef041d82fc20fb1e52,0xb113d81b920bf30b005,0x3b06e0ed013b1244013,0x1f710c845b91007d846,0x198043e5b448b00c2d1,0x2d2101d4d618f0],unpackChunk 8 [0xa0853092d201e2097d6,0x6e0e2043e8b181b8014,0xfa4980fa2c60]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : List Row := [unpackChunk 24 [0x214d24b4800612097d6,0x1c83f0cdd208b00528,0xbc90b425d581a5b2441,0x29450fa2c61422b4141,0x8106d018143e8b18509,0x481123062081b400620,0x3e8d0690fa001a4e24b,0x0],unpackChunk 24 [0x14a0852d23042097d6,0xc1f43e92603e8b186fc,0x141c890fa4980fa2819,0x224a243e8b49714a06d,0x400fc1f626108a26e61,0x6e0b101a005fc04c04,0xa2c614a0850fa2d201b,0xfa4980f],unpackChunk 24 [0x60f00fc2d26c825f1f4,0x980fa2c614a0850fa01,0x1f50fc0ad07b3380fa4,0xd318f4b16e2c1b40612,0xbb07a002e4198c401b4,0x5cb3b207d16822407a0,0x2305b8039232e002892,0x920ad0662c03b248cb8,0xb4c6120bf005a03941e,0x17f2c2a81],unpackChunk 24 [0xb12b2c516e00825f07e,0xd3cc780b43f30998b2c,0x3ad30998b1a32d24028,0x21a33ad30b481b121a3,0x661b25c1e08a0b481c5,0xe8d07a5cb486e85a172,0x73742285c3808a01c01,0x82fc21680ba07a301e9,0x18486c982],unpackChunk 24 [0xa0685cb482fc825f1f4,0x5c5cd0710000431fc17,0x2c810800710032400,0x307d0419070771823c2,0x7208111c3452841443c,0x246b0906125e24fac30,0xd2c61420511980b2084,0x205b15],unpackChunk 24 [0x4401b820560c5e897d6,0x571610682d201244018,0x1082f4345c240041e,0x11823c2002a01080078,0xc9d01c90241a89041fd,0xd1041911108a070770,0x4141a8904bb113c20a7,0x528106204],unpackChunk 24 [0xd0660bc00716125f1f4,0x41980228174081101e4,0x34101188ce400440b83,0x8f91102f4307708111c,0x42b802a024184978905,0x182082a010ae0020441,0x1c9624205b14b005081,0x8110d006050075101fc,0xa0],unpackChunk 7 [0xd0014920811058497d6,0x10d73220682d201206,0x641c1c90241a890]].flatten
def t22 : BT := .nd (blockTree b24) [5,63,1986,374813,1834412,2064052] (blockTree b25)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : List Row := [unpackChunk 24 [0x1401d420440cc8897d6,0x470770435cea43f0018,0xe45a019818800fb101e,0xd040002e0ef01982001,0x4005c5c4801a020440c,0x8f08007c04200d0032,0xd0641c1c810c69c1dc6,0x30f33452841443c307,0x7208111c344c41d411,0x783],unpackChunk 24 [0x21090810610c48097d6,0xc574b185081446601f0,0x184401b82d895890816,0x10d71bc0682d2012440,0x4fac307211c07208000,0x127084246b0906125e2,0x205b15d2c6142051198,0x0],unpackChunk 24 [0x80b62420560c6f097d6,0x435cfc81a028cb48016,0x3420440cd14a1073400,0xd0811033b4068282044,0x680a32d2005a1208110,0xdc0074041b010d70e40,0x1d420431713410c89c1,0x8205e2541790c1dc1ac,0x74044241cc1124141b,0x431dcf01a01069442,0x1cf45d8],unpackChunk 24 [0x30720810c1ac5cc97d6,0x3f0680c1acdd43b81a4,0x44005c5cd07a0434a61,0x2cc108007a001082f43,0x72409041a911823c200,0x6a44f0829c34419070,0x307208111c345284141,0xb324163f4440bd444cc,0x2],unpackChunk 24 [0x906124205e0c4fc97d6,0xc52c0142046082cc210,0x3401811100725890816,0x50682d2012480282044,0xc1a020440cd0010d753,0x680811033400435cee,0x35d7983b800502782af,0x572780f473e1761c1d4,0x1c1d],unpackChunk 24 [0x3e001bb0431c9e097d6,0x7240904dbd100f04200,0x440cd5d4d83d030660,0x2181c010c1ac7e81a02,0x860710432791fc06838,0x6e04306b07700604e0,0x70e1006041a82041a43,0x10c8fc1b8e3010c4d1,0xac1dc9e41d518c1d4e0,0xbd711043a51601e41],unpackChunk 24 [0xf04200005c06b5c97d6,0x900106414500118200,0xe81a4398938aac1a43d,0x77001f410c5383,0x78008d80071001b0,0xd0106200e08607a001c,0x267082c82001],unpackChunk 7 [0x1f02002a0306b5c97d6,0x803c20b30828420af08,0x0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27 : List Row := [unpackChunk 24 [0xa14200018306b5c97d6,0xced4d14a10518200f06,0xdc10c488d2700750010,0x1e41dc00a1041a01d41,0x41dd4751042dd1603ac,0x325c0eb072045c03a,0xd1400460803c1062002,0x3c227a0750010c5c0],unpackChunk 24 [0x9801dc018327a5c97d6,0x800420bd0b7701dc10c,0x438451400460803c10,0x20ad0b72b50f026d240,0x42003243d090640b707,0x107f68500118200f0,0xd4c028004540906a251,0x4384190],unpackChunk 24 [0x906a2400430e15c97d6,0x4b0028570ea05d0cd40,0x41b015850692411f44,0x84c051d345394140074,0x960c1c8004306b22706,0xf43b50750c1ac9d03b,0x62700751a717606b165,0xc9001701ac1941a0e08,0x60803c10800],unpackChunk 24 [0x30720810c1ac5c497d6,0xe12c1a81a434f433a58,0xac4d03d040010c75b50,0x21843010c706e382181,0x6e38218004306834407,0x38178c2c218b0017430,0x6691072191101a4b44c,0x80300045441c8644c05,0x810800a407d303dc1c,0xa407d1ac072],unpackChunk 24 [0x34840010c723f25f0a2,0x2901f4cecb44038110,0xe45d800431d18c1a0d0,0xa5c4086105a86071009,0x510810610cd1821001a,0xd41ac1ac3d048cd0800,0x10cba8d102c05b48dc1,0x89043a51601e4707700,0x2f5c4458],unpackChunk 24 [0xf04200005c1c1ac97d6,0x900106414500118200,0xe81a4398910aac1a43d,0x77001f410c5103,0x78008d80071001b0,0x880102189f4007a001c,0xb2080074041],unpackChunk 24 [0x2a020099c31c1ac97d6,0x82cc20a1082bc207c08,0x1d811021843d817e0,0x51821003c1a9a080182,0x300750010c3e4d14a10,0x6607212507532b0751,0x18200f04200325c],unpackChunk 7 [0x1a0d0010c3cc1ac97d6,0x10c4a4d0790750810c,0x424204370d0b80750]].flatten
def t23 : BT := .nd (blockTree b26) [5,63,14468,16326,233736,877072,1721376] (blockTree b27)
def t24 : BT := .nd t22 [5,63,1998,30852,244108,860688,1721376] t23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : List Row := [unpackChunk 24 [0x3f01c8205c06b25f07e,0x750010cdc0d1a10750c,0x441fc1a420430cd1670,0x518200f04406a069749,0x8400f5c4401a4204bc4,0x45e0694421810753060,0x50974466113d8444069,0x44205b69d2c674],unpackChunk 24 [0x715108158306b25f0a2,0x6f069442042d1a0014a,0x19c00023826014510,0x70020048cc0823410e7,0xc075119200a001c8006,0x75319d06019d1ef1818,0x2c40680],unpackChunk 24 [0x64448c200f0c1ac97d6,0x4018f101a9239012300,0x403c0640f41100618b4,0x4c01d410c73b50fc444,0x440c3c040861c9c03d0,0xc038448c005145b0694,0x1a4306e384d410c1a02,0x1ac1a89ac8a81a8204,0x6412a],unpackChunk 24 [0x60cd1350431c48897d6,0x681c38418c019034205,0x59114412114e1350430,0x484294d0012ec66034a,0x366134004373f34550,0x249ec90010e93643455,0x8072409001537142003,0x106c0432303502435b,0xe41c99889045811001d,0x41f4443841],unpackChunk 24 [0x95910180690791c97d6,0x6907d2c426d0e90ec0b,0x903ac1dcb51607d2c10,0x189813614e3c307d041,0x4528106260414061e14,0x14005e144a013b71703,0xa0069831b60af128044,0x773c20a70c9e81dcb06,0x2de26d1620ec0432600,0x2ddc341b8004b51607d,0x438513c20029c],unpackChunk 24 [0x1a801a60a770725f0a2,0x41069441a866011a644,0x3b8077001d0106c0561,0x1c8eac1d443aa072056,0x6a44f0829c3441902dc,0x118201404201e2410,0x122b2400448c506e005,0x528106204117711],unpackChunk 24 [0xe0720012f00b71c97d6,0x401810800640750e123,0xad0010e123506e1400,0x3d03841c902434e7072,0x7f68500100604200324,0x18108040906a2510010,0xe069440048b1a140040,0x48028004545],unpackChunk 7 [0xe4820530010e11c97d6,0x43981d4b00106927b06,0x8030772d4581f43e81d,0x4d]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29 : List Row := [unpackChunk 24 [0xd8050625119431c97d6,0xb6681f547850f800005,0xa450519912cc18b0143,0x6c000001dc007d041,0x8607a001c00078001c4,0xd01062001a82181a85a,0xd001f020a8082c82001,0xaf04],unpackChunk 24 [0x82c00a10690c725f0a2,0x8206a1aa602cc22c3fd,0x38c10801821f8081d,0x2b172c000214e04b842,0x4b0091425cb00d08914,0x50d050fd08a0850670,0x53804ee455ba240],unpackChunk 24 [0x6f052360519c31c97d6,0x56146080047c4506c05,0x187ec0328008d8006c0,0x2181b00001d0106a073,0x889422e2080267041a8,0x5012cc8d82c3fd82680,0x5001004ec106c181062,0xf5009141b170f],unpackChunk 24 [0xd1490b53160c725f0a2,0x106c042d853400015b,0x5bf5050ea056f85001d,0x7458580d145d8107d,0x1e1213491405c1a8660,0x1ad3455013028441405,0x2504d9d3442400ff061,0x41a8219e240505e4506,0x625041541234400a90,0x14a585],unpackChunk 24 [0xc331245d4051d1c97d6,0x405c0181a50342d42b4,0x72281a41841dcd0891,0xc581c81d0cdcd240069,0xf906828590198388a44,0xc1c96701c800432300,0x3181a82181b00589069,0xc206a198001d0106a07,0x140044e],unpackChunk 24 [0xee0010b60c3e497d6,0x43b960d2a43b81a4313,0x5833250683400690c49,0x10720e10640660ee001,0x6042041a433502430e,0xf30680815833760680,0x479a11d0c1dc55030a5,0x855010a11112cc18b01,0x30114c05614b0010696,0x6803841b8b14c752063,0x2c00ff0610c],unpackChunk 24 [0xd2c00ff1031a025f0a2,0x800452d60692c106907,0xa0d405006b52063007b,0x2e8b31430111d0c4c41,0x9c0720810c8c01a01a0,0x82844441a947830ec5,0x5081182589041a51126,0x414aa302042d8574b18,0x1760510812211],unpackChunk 7 [0x4d4b083c410c1a097d6,0xc02b608106300200000,0x88]].flatten
def t25 : BT := .nd (blockTree b28) [5,63,30852,233736,311234,860688,1786912] (blockTree b29)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30 : List Row := [unpackChunk 24 [0x18c01ee0810c1a097d6,0x418c20420f118507624,0x630010f11910065903,0x3ac1e41a1348023906b,0x430720440b707709810,0xe90fc11d072516441a,0x431290eb068044170,0x7208111c358102e01dc,0x5e141b40136251ec30,0x109061242],unpackChunk 24 [0x219706d0440c3ac97d6,0x890816c574b18508144,0x6d01849100611006e5,0x82d201206d06230230c,0x8110334004412d17006,0xb84a0c08c305b800520,0x3460820440c9e81a05,0xf40432601290fc00611,0xc840b70b80ee0b82600,0x145910690c1],unpackChunk 24 [0x6e41a00504742e097d6,0x754833650f408110d94,0xb71620fc08c0523010,0x90cc9c3f0c05607705e,0x444440bd0b7703f0106,0x24205b14b0050811820,0x1581dc426d072741d56,0xb72b50e107208130250,0xb960cfcc3b888820440,0x40f40b70ee0610d98c3,0x0],unpackChunk 24 [0xe0cd006103d02dc97d6,0xc52c014204608424205,0xd42b4407f0f05890816,0x630208005e340181401,0x9301200a08110d1a01f,0x410c3841903f023014,0x2044680181081405006,0x18b44],unpackChunk 24 [0x10490061038419097d6,0x12006312009d07d8200,0x680060660810664c61,0x20446801810814030e1,0x44401b920048c005144,0x8004125100618b4420,0x2081101b8018c23f1f6,0x41c83ed],unpackChunk 24 [0x3f01a120810e125f07e,0xb00ee3321760810690c,0xc83b81a431a10ee5831,0x10ef081406f41a160cb,0x760010690c59c1a0019,0x660859010fa06b5391,0xf0041a430c3f02b54,0x82b41a41fc3c01a9616,0x4415479d07758fd01c,0x1069444982082841132,0x14204609624],unpackChunk 24 [0x2d8574b09674325f0a2,0x83b40304c8106f14204,0x34018106a081069401b,0x1d520ef0811420560f6,0xcb16404c0ad086041a4,0xc87d01d42044664347b,0x25d1516783b01a45e41,0x6906107708e505741b8,0x12406e2c01420460810,0x2041a4406e0ad073056,0x2b4],unpackChunk 7 [0x70ad07305610325f0a2,0xad041a5b0ec0ad081d1,0xa41a41ddb3014660ec0,0x3772510b6069041]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31 : List Row := [unpackChunk 24 [0x4e890812a20690c97d6,0x586c060590238260145,0xec7d82e823023426c1c,0xa181c806c19c66c2181,0x5118391219d0fd18390,0x12ac01b101a01d4c67,0x13b40378],unpackChunk 24 [0x60710b10810690c97d6,0x23576c19c60e46c200,0x508014e401ec7d839,0x2e85083ecb00508d14b,0xc1cc05c20b905634b2c,0x8c05b07319b081b176,0x388007200391b07309e,0xc6801cc3dca8c026100,0x72067041e],unpackChunk 24 [0x6b1b08007458325f0a2,0x811944540a4441ec680,0xa919a4c00fa6cb3850,0x508c141c8204c082b42,0xfa2c6141c82143e8b18,0xad38988b07406e1410,0x207208108c042d8d0fa,0xef08c08590c0730ad05,0xf1194077082b41d121,0x2acbccc],unpackChunk 24 [0x9181b8c0ab50325f07e,0x12381e859104420f10a,0x664c3b4048b2c50859,0xcb43b40741fc7d42fc2,0xc3d8d402003fc6b41ac,0x6800aa13d43d8c50b8,0x1d520ef00614019641d,0xd12330208051e34c50,0x40230c06d0144930941,0x1b4188c0ba],unpackChunk 24 [0x4b01e82302a5d25f07e,0xf0661904cf101a81ac,0x1401960f6401a0607a0,0x2e40181a4184d0ef006,0x648c00658d6cd181ed,0x2cc1e54130bf0120059,0x1ad32d2101acfd4b12e,0xf64c1b40481b400b960,0x481e90fc01222d20ad0,0x39cb],unpackChunk 24 [0x2341ac3a0b48025f07e,0xc194822f175306dd32d,0x651b818200f05c0810,0x306520da85d5c04306b,0xc1946e060803c170204,0x7e881f92617010c1a,0x7000324005c5cd070,0x70771823c2002bc108,0x3452841443c307d0419,0x8111c],unpackChunk 24 [0x93ec24205e0c81f97d6,0x46602bc2109061246ac,0x5890816c574b1850814,0x1a0b48049100611006e,0xee1c1ac3d0004306b5c,0xc19481ae12c0690c70,0x6041a82dc60803c1081,0xc1943b9c0e64038dc0e,0x8127f0c82a412c0c1a,0x3980041a8194836b2e8,0x70],unpackChunk 7 [0x398005006520dadf0ad,0x31cd0d70ee1f226070,0xee17c1760811033451,0x3c10c1948]].flatten
def t26 : BT := .nd (blockTree b30) [5,63,233736,376770,393158,860688,1735844] (blockTree b31)
def t27 : BT := .nd t25 [5,63,32710,233736,860688,1735844,2080735] t26
def t28 : BT := .nd t24 [5,63,16326,102664,860688,1721376,1735844] t27
def t29 : BT := .nd t21 [5,63,1986,244108,866964,1721376,2097088] t28
def t30 : BT := .nd t14 [5,63,1986,30852,196616,900048,1721376] t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32 : List Row := [unpackChunk 24 [0x5d4004306b0651f27d6,0x480e170c0435c3b83f8,0xe118200f05c0810c19,0x1ac194384e3010c1957,0x6e10c0431c1b9c0010c,0xee1392e97000430680,0x306e1021418431cd717,0xe10b5101a42d4204184,0x1c194798e0010c19570,0x16c306814d6c31c1a04,0x10d7203b85bc5d4234,0x66069241957208ac18,0xe341945b4d1c5943c09,0x28610306606],unpackChunk 24 [0xba4110306806616f7d6,0x411031c1a1c1c3b8bf8,0x10314005c5c80ee12c3,0x104e286080300001045,0x410c4d01dc608f0800a,0x7831400419051447073,0x7c10114184106e005,0x58215b04b005006a0],unpackChunk 24 [0x3d7142d831c80ee7d6,0x1140910485114280110,0x1030f334110312534a1,0x208111c341103131345,0x9f0a108424184978307,0x816c574b1850812d11,0xb440184402bc2d89589,0xc71200684800662c030,0x440],unpackChunk 24 [0x70af0010c1ad70ee7d6,0xf00010c1a0d10e3010c,0xb0005144c04468b7430,0x431c5c41a02901f46,0x451030681c1a01ac5d8,0x34550106e00c0430a53,0x51e68511d0cd30111c,0x2c1b0106168b3062c,0x2c1b0112468b003fd73,0x1c803002c4069],unpackChunk 24 [0x1d170e20440c70ee7d6,0x12c00ff5cc0a104b00,0x6e14114c0513065c55,0x15852c0041a5a3016c5,0x18cc04506f242d8930,0x35006c403d403004ea3,0x198d406b41e85005812,0x11030f90e106e2cc74,0xb0],unpackChunk 24 [0x30681400c3e43b9f07e,0x418431a00e13011030f,0xacd40500c2c40692c00,0x11030680680010d7801,0x8204c0440777430f408,0x30d401b10073001481c,0xff07a08007448180c,0x481b817530019006b35,0xc5f08c92e9c0810c19,0x63800430655c3842d44,0x670816c30e11070651e,0x1b0],unpackChunk 24 [0x73420000435c817c7d6,0xc3c0204470d2c01440c,0x61246ac93ec241a9e0,0x614204b4467c4982109,0x680b625624205b15d2c,0x842852005d0284b0101,0xc07200424b3017831c3,0x8110306806806e30],unpackChunk 8 [0x1783b0204474317c7d6,0xc0052072081101d5b30,0x1d1207230c06c401c,0x2]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b33 : List Row := [unpackChunk 24 [0xe08c4823140c5f1f07e,0xf40010c19571a412c06,0x98e0655c5e0ba470650,0x10c1948204b041c1947,0xc5943901a060803c108,0x420430653401810810,0x344106406607718200f,0xc4142d420448c306e3c,0x1760010c77610682c19,0x3068601f8746f0fc762,0x18200f04204306517],unpackChunk 24 [0xa00106a06517321f136,0x1b381a901610e46ce06,0x3c10810c194de41a039,0x46ce06a041a84d46080,0x83b8391b381a901610e,0x1717341e800d29859,0x3042001e800420bd0d1,0x6a041a81f4608f0800b,0xd10641c1c81a900690,0x14a105041a913c20a7],unpackChunk 24 [0x30c1c820447059887d6,0x4acc9059951102f5113,0x46082cc210906125e2,0x340d5890816c52c0142,0x4434018108110500113,0x3f60682d20124802820,0xd8c1a020440cd0010d7,0x40ab0abc3b800431d],unpackChunk 24 [0x43800430652af21f0a2,0xf8006ec01c1d572ac0f,0xd5024136f4403c10800,0xb0681404bb0c1d42941,0x838420440cd0010d753,0xb8e086381c010c9f07e,0x25c9f03d0e0010c1941,0x7d00407018324588707,0x40862],unpackChunk 24 [0xe182005f831c9f087d6,0x2330200145108178306,0x18e0710430651fc0e11,0x80790655c3f00181382,0x82f5c07d2262410e945,0x1400460803c10800423,0xe0e60690f4240041905,0xc6381f410da383e81a4,0x381d],unpackChunk 24 [0xc18e0010c195721f0a2,0x7018e07818e07118e06,0x2ae18e07a18e1fb18e0,0xe001d1738188638218e,0xe07c60e0a860e0b260,0x60e0a160e26860e0af6,0x604200f08e2ad60e0b3,0x200608007],unpackChunk 24 [0xa18200f06a0655c87d6,0x4e0010c5a01b9b14a11,0x1807e1cd0770431383,0x7c5ce07704306606e,0x83a45b9807e07907738,0xc935c07e0f02c9041f,0x21823c2014041880080,0x772a900060430500160,0x3c20431e60],unpackChunk 7 [0x7a43b001831e65c87d6,0xa407f34535b0cd3810c,0xa8e0430652271b80180,0x390e06a06a130389d08,0x0]].flatten
def t31 : BT := .nd (blockTree b32) [5,1215,233736,861842,1721376,1735844] (blockTree b33)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34 : List Row := [unpackChunk 24 [0x3c10810c19459487d6,0xc6e001810816c334608,0x981b8e0863810c19469,0xd0440cd38218e0010c1,0x1a819c63416c506700,0x803c10810c1941941a,0xd1710751010d1d03b06,0x800c9701ac1c8413416,0x60803c10],unpackChunk 24 [0x3c10810c8dc19487d6,0xf5c40810c2c01b8608,0x16d1010cdb83b060840,0x10e94580791c1dc4333,0x80042102f5c07d22624,0x419051400460803c10,0x3e81a440e60690f4240,0x6101dc6101f410da10,0x40],unpackChunk 24 [0x6101b010c706521f0a2,0xc6101c06101e06101c4,0xa8610ab86101e86107e,0x745c4062184086105,0x1f18102a18102c9810,0x102858109a18102bd81,0x8106a9810ab58102cd8,0x182001d811021843d],unpackChunk 24 [0xf06a6821831c19487d6,0xf906e24528468608400,0x945b4413016d1000430,0x60803c10810c198d104,0x6d3760751010c7b03b0,0x800c9701a01c840f31,0xf0420430793460803c1,0xec1823c31b607718200,0x40431290],unpackChunk 24 [0x21000430b806521f0a2,0xc10810c50f424191c07,0x401a44041a81f460803,0x62c000f2c2044144,0xf3048c20011823c144,0xa81a440430640ec1900,0x44018110c110069101],unpackChunk 24 [0x40f000106406521f07e,0xd2a944018110c1030f,0xa82dc60803c10810c3f,0x31a134b1100e32c4041,0xc78440010cdc01b8204,0xcd1031670f02c4404d,0x2041fda18200f042043,0xf04205d1460803c144,0x10106a07d1820],unpackChunk 24 [0x1102041a8306521f0a2,0xf5d10812ee6860803c,0x11006904bc514466110,0x10f644608400f5c4086,0x604184944218107530,0x8644018f2d108111a0,0xa22d10864401862d1],unpackChunk 7 [0xb0171e010306521f07e,0x816da74b19d24509e74,0x44661100f5d10]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b35 : List Row := [unpackChunk 24 [0x661100f58306521f0a2,0xcb442042d1a04ddd144,0x41bda4401862d10063,0x54401862d10063cb442,0x8e042ec2005a4109804,0x3410ec012001c800020,0x48cc082],unpackChunk 24 [0x670020810c19487d6,0x18c075119200a001c8,0x1a01d4c67418061a20,0x23d44460803c29050b1,0xc6094f023f708f3d118,0x5a426020000a02],unpackChunk 24 [0x338200780f0c19487d6,0x19c008030034000012,0x4402c014027507b18a0,0xa0130018001a20018c0,0x8624018fdc508b0b101,0x2a421ff0],unpackChunk 24 [0xb0000a018306521f07e,0x828820bb09808000ac4,0xd0000048d10f160e0,0x9d41ec628006700200c,0x688006301100b00500,0x4c00600],unpackChunk 24 [0xb0b101a0060c19487d6,0x9208e30781000288c08,0x2d100618b44018f101a,0x78064003cc74914078e,0x4078e2d1184403b1838,0xa04d06e1800e0fb7491,0x31c5a0384e0863810c5,0xb4440c784408610004],unpackChunk 24 [0x12d108158316821f0ad,0x82c01a02907d86b0005,0xcd1c4e03d04d410c19,0x61c1a018c019034205b,0xa535b14a6da13504306,0xcc1dc290cc1101807e0,0x534106407e0ec101f89,0x4082b04e810bc4690c,0x12a4498c23803d70bc0,0x5141880136258367444,0x41f],unpackChunk 24 [0x106124061e07e1c87d6,0xb904188008060222911,0x1452810aa0010bb0800,0x11fe61106f25624061b,0xeec2d0bf000fb06300,0x3c20029c31e6348cc2d,0xe0431e90ec0bb098111,0x34110efcd14d6dc34],unpackChunk 7 [0x48c334d05b3bf1c87d6,0x4d04d07c6c506e00534,0x1419c12c01]].flatten
def t32 : BT := .nd (blockTree b34) [5,1986,14527,233736,376799,860688,1735844] (blockTree b35)
def t33 : BT := .nd t31 [5,1986,14476,14527,260492,860688,1721376] t32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36 : List Row := [unpackChunk 24 [0x4172345342d831c87d6,0x8d6c1dc535b40d341f0,0xa0390004407e1300e12,0x506800604205b0ccac1,0xe806805b44d07c10312,0x2ed06606800113307f3,0x10816dc340050142043,0x41fc9048d41901dc018,0xa404523a4010b431b2,0x506e4400ef00a840040,0xcb0005023],unpackChunk 24 [0x30770016c3d019887d6,0x50060420448c53c1fc,0x19113e19712708207c1,0xf04205b14b0a2051077,0x4509774b01708018200,0x3001810810b615d2c62,0x108122014f0b43014aa,0x3c42085d8114018],unpackChunk 24 [0x13504306621f07e,0x4017500ad820418c008,0xf0a41418c02220078,0x1d910630110013f73d1,0x5d0f113e5c032d18508,0x888928183ee0805320,0x2003c423f108fc023ef,0x0],unpackChunk 24 [0x418c1dc60c19887d6,0x750069cbd060ef00de8,0xec20818c02220078401,0x6105c81b81d82fc4f83,0x9b40d0630060f235100,0x1003c461491405c01,0x50ef0050ef004f45063,0x7e079068692008e41ac,0x6c1101f83a4aa826040,0x1a02d0007e2733310e4,0x40b80770010c4a41f8,0x6],unpackChunk 24 [0x92c004412d07e21f0a2,0x8908111c06e04043933,0x78506d004d893670c1c,0x250106d004241849081,0xc574b18508160244660,0x2c3dc0302d560690816,0x20ed0bc303dc2b0c0ed,0x66440184401b82004a9,0x180750],unpackChunk 24 [0x19848c2018101f887d6,0x1008d30180b06d2c060,0x6d06230bd4b06208c3,0x8901e82ec1e82002e52,0x682d2305fcb0aa08048,0x18440d1820811031e60,0x4a43842ec1e82018480,0x2e07a4798e0010c7a4,0x23416dc0681],unpackChunk 24 [0x1adb0670816dc21f0a2,0x606608106668610190,0x3341760816c31f00680,0xb006443bc20502f6068,0x41d4306b1a705066622,0x5c2e8208d0448cd1a20,0xc74b0676c406e6c19c2,0xc25c23416cd1901a23c,0x683912181c819c16c19,0x70970e408d5db067006,0x2c19c015b06],unpackChunk 8 [0x709a2c014235b0c87d6,0x42d8d1f53372c038506,0x1a208149b06709708d0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b37 : List Row := [unpackChunk 24 [0x70e548688018321f07e,0x2fc2066683b4048b06,0x6a06b0980a4101fc1a,0x1181e803c198641a3c4,0x9a0bf0126cd0066d00e,0x312b0201806b2d2103d,0x300488b483943d9a06d,0x8b48d06b0ec2d207a4f,0x430655c5e85d4c1b76,0x71612611070651e6380,0x1c1943d0195],unpackChunk 24 [0xe06b001101f871617d6,0x430655c4805d4200107,0x34110334e06616d3800,0x1948a840010c71650e1,0x5e0c1c8d04470706810,0x182341f0106a0671842,0xe0b625624d05b145341,0x811030660681031250e,0x5c23411030684401970,0xb0670120060666c19c2,0x0],unpackChunk 24 [0x6f0b9cd00640481f07e,0x6606806a0671811031c,0x973411030fc0811030,0xc2c19c048018199b067,0xd1093411330c73f212,0x4819c004ed03bca3411,0x5941a0c3410d70e412c,0x7506b0650f40010c1a0,0x6b1760661710f40680,0x506e34106c05e0c7068,0x4d069141b800405048c,0x17830f90681],unpackChunk 24 [0x30e10017833250e47d6,0x7206704435b08c0448c,0xac1ccc05208d041a4d0,0x1ac1945cc4b0c346401,0x3f16626137933c0010c,0xc1ad70680811033571,0x79431c3b8706b0f4001,0x4306b06537526006925,0x8470650f40655c4fc98,0xef470650f40655ceec9,0xc9801ac9f0ef49e0ab0,0x70219c0c1a5c06b0655],unpackChunk 24 [0xc18200f0c1ac19577d6,0x720b7701c9c0430eb0e,0xf83d01f81ac3d030b70,0xc701ac19489cba43ac1,0xe617117606533c16533,0x7506b06b0f41072791,0x1a5c1c1c840b016d237,0x771821003d71021840c,0x790750680750430660,0x1c075],unpackChunk 24 [0x9000044701ac195f07e,0x7f0690c1d430fc0722a,0x2ee069101a81a5d2510,0x18110c1100692f1251,0x618b44018f2d108644,0x44005b69d1405ce2d10,0x11006042d0c456069],unpackChunk 24 [0x660106f0c1ac195f1f4,0x4000012338260145100,0x2800720019c00803003,0x6880747bc606301d446,0xc2c4068075319d06018,0x39019000f3022],unpackChunk 7 [0x79800430682370657d6,0xb70720b7701c8e0eb1c,0x680ee06a0690c3c030,0x589743]].flatten
def t34 : BT := .nd (blockTree b36) [5,1986,233736,866964,1721376,2082624] (blockTree b37)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b38 : List Row := [unpackChunk 24 [0x18c04400430680657d6,0x864133cc1ef0440c1ac,0xe803c199308c1ef0014,0x4306623706b12c181,0x41fc30660ee07e1c3d0,0x630110011410b431b2,0x230004198688110306b,0x1a001901221380ef68,0x661e22a80630810c1a,0x306612212c0a5004ec3,0x64418c204],unpackChunk 24 [0xb9c0183c8198489f07e,0x441700776040eb07e1c,0x440b70770403ae3390,0x1c9459106924d803072,0x41c85341a5b0c1a0474,0x4ab00c3410b6342d81a,0x6141dc110306806612c,0x77043c421760510010b,0x4420818c02b60010630,0x63001003c46140076],unpackChunk 24 [0x8001d83c81a0199f07e,0x13d303bc00501bd06,0xc4650d0ef0010f60c1a,0x3ac1f84b02a46072003,0x45c048806019820440c,0x80482e5812251d1220,0x312c006406f4bd83bd3,0x82d81a43d023410696c,0x51d33316404489a0814,0x93685418d32d200cd0c,0xc03ca0840d300171720,0x63],unpackChunk 24 [0x70010641c824da15063,0x4470190528454d3c30a,0x19b1130614de0c1e420,0x64c205b55e2c314228a,0xc1ad713728018440189,0x690c71251c1ac49010,0x70651782430655c8262,0x640605c3f891b42ea34,0xfdc0811030621440c70,0x6e01fc18011031c5bc1,0x5c5c80767020440c],unpackChunk 24 [0x18000435c8246d1507c,0x1d0a06008306006c0c,0x600432270bc18f3cf0,0x406534f0c29c1907079,0xc2e82044701902cc528,0xcc370491c70185c71e0,0xa701cc3702044065701,0x5e2c314228a19b081d0,0x1100b171671c0816c19,0x29c006],unpackChunk 24 [0xf0602d2008246d150a2,0x30620600010d70e407,0x80004306b5c1fdc0811,0xc706b1a47160c2e81,0xc2e96701e48c0712406,0x87701b0371671c0690,0x194500a18f001d0a11c,0x9c5830f91a4700042d8,0x586cdd0b50815840c3f,0x5b03d42d45ecb0b5001,0x85d42d42b410b7581d4,0x1749c0011031c3b858,0x5d42d420010c2bc2a85,0x0],unpackChunk 24 [0x2d420010c5f06d150ad,0x600010c195720588284,0x907dcd0601c19478890,0x28c5a423010cd7831c3,0x1c430600010c7f0824,0xc180370005c5c19018,0xf002c8a060083060071,0xc30a70419070bb18f3c,0x11c0640b314a10194d3,0xc71c06171c7830ba081,0x2866c2c8f70471c1a],unpackChunk 7 [0xb0c50840c82428d5063,0x189c59c70205b06578,0x17a07f2d20052801844,0x600010d7]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39 : List Row := [unpackChunk 24 [0x10c1ad72428d507c,0x431c690180706b17806,0x2418030655c84bc701a,0x82552ea3418070651e2,0xc1fdc0811030620605c,0x1c1ac5e0180004306b5,0x90a63be7160c71a4060,0xc4f9c4c39c2cc1e5720,0x4f0e70b30600e60bd0,0x63cf3c00a8282101e04,0x6a1260e70b3041fc390,0x9901260e70b30600e60,0xc0c9d01e439c2cc1803,0xe7108a070b],unpackChunk 24 [0xe0010641c8242995063,0xc39c2cc18039829c313,0x1260e70b304bb0390f3,0x40a40e70b30600e606a,0x78528a0e70b306204,0x81101e42c4bac1982f,0x1982cc02280fd0e70b3,0xe70b3001102e02c42d0,0x6404016c0604621b90,0xc0e6102f4322c08111c,0x614c1781cc39c2cc181,0xae2039dc0e62a00e90,0xa0ae1020445439dc0e6,0xb10508a18f082a0],unpackChunk 24 [0x64c205b0c8242995063,0x902630e70b3101fc5f1,0xe0018a0e70b30607039,0x70b306070398a081104,0xe70b306070399206f0e,0x142d02cdc06d0010bd0,0x19000435c5841d8b480,0x4306b5c1d820440c,0x1f70690c71251c1ac49,0x72701c19449030655c8,0x107e1290e70b3101f8,0x2093691690b40b37020,0xc0811030620600010d7,0x4ef12f5c0015831c1fd,0x803981a849818035c82,0x30600e64049839c2cc1,0xe70b],unpackChunk 24 [0x60010641c824ef15063,0x620e70b30600e606a12,0x81c0e64098dc0811030,0x86674be0062839c2cc1,0x172093af2ea0432ed1c,0x9818807840791c2ec18,0x2d01982001e41c4bac1,0x81103062040002e05bc,0xc8253e4cf53e12fdc0,0x933d0011230c7202b1e,0x820440c19035c81b72a,0x4c005c5c8242b0b98cf,0x19070bb18f00f282103,0x4],unpackChunk 24 [0x53403c31c824aa5507c,0xc30a808111c06414a11,0x816d578b0c508a2866,0xb5c4dca006110062593,0x5bc2b0706b12404306,0x435c39080ac0440c72,0x30655c1fc20440c1900,0xc70651a46c307924004,0x1020c30a86dc1c494d0,0x42d9514028018a],unpackChunk 24 [0xc74205b10320aa5507c,0x2b160750a02c005b0b,0xf891b71690011031c48,0x31c4e48b42cc10d7203,0x17201d818046c180184,0x830603430600dc0017,0x70bc18f3cf001f0a060,0xc29c19070790600431a,0x1030f306214a11534f0,0xe0c2e82044701901801,0x7c3dc11c70185c71],unpackChunk 24 [0xa2821840c8246dd507c,0x9c70205b06578b0c508,0x48014a700184402c5c5,0x18818000435c4801fcb,0x10c1ad707f7020440c,0x1c690180706b1780600,0x31c4e47ddc343701a43,0x818011031c80ee0ff10,0xc490600010c19572058,0xf341103064241801984,0x194990d0010c716507,0xc1e4d0447070763418,0x40670c44de],unpackChunk 7 [0xf341f040c7206dd5063,0x164dc3416c194534a18,0x10306607f7040c49469,0x1c081]].flatten
def t35 : BT := .nd (blockTree b38) [6,4,63,1990,233736,375775,860688,1735844] (blockTree b39)
def t36 : BT := .nd t34 [5,14527,32710,233736,392159,860688] t35
def t37 : BT := .nd t33 [5,1986,30852,233736,375807,1735871,2064052] t36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b40 : List Row := [unpackChunk 24 [0x2642341103206dd5063,0xd2c19c01401912c19c,0x7011031c480aacd0064,0x18011031c3f893b0169,0x830620600010d7201fc,0x560c707f70471c0817,0xc1133417831c80ac700,0x8c04334005e0c70e40a,0x600010d72092e61690,0xc7830ba11c079060083,0xcf70471c1ac71c06171,0x2866c49],unpackChunk 24 [0xb0c50840c824b995063,0x8069c59c70205b06578,0x7020440c6f01fc28cb4,0xf1019c33411031c80ac,0x440c4ddc08110306607,0x9c01401912c19c264d0,0xc0811032094331692c1,0x18000435c8252b45a5,0x7020440c18852841c19,0x2cc181c0e6282044138,0x133411330c7202b039c,0x620b300113307f0621,0x40c8251a85a5c28d044,0x1c0e648204413870204,0x39c2cc18],unpackChunk 24 [0x80a32d2008251a950a2,0x953d2714819c004806,0x2710811030640010d72,0x11030640010d7209271,0x433400440c71780ac08,0x431d72058818000800,0x517d2800c110314d240,0xc29470767818037910d,0x790e60a811c0790010,0x3004077044551ad3783,0xa00664408],unpackChunk 24 [0xb5450040c7209c55063,0x818c005506f4d64c005,0x80043981b82bc52806,0x1041101d433418003e0,0xa02c200110188180000,0xdc14418007910d60750,0xc082335041800080041,0x60004ac200668180204,0x803850],unpackChunk 24 [0x201a06000e0c8271556,0xb16801901632c00af14,0xc1a1114a00d0f612b0,0x8252b89c418024c2001,0xc3b020440c19000435c,0x717209249c4cb82b410,0x2ec63c03ca0840d3001,0x4a11534f0c29c10641c,0x85378307908111c0641,0x508a2866c44c1],unpackChunk 24 [0xb55e2c210320925507c,0x52801844018964c205,0x1240010c1ad70762d20,0x8bc7dc1a431c494706b,0x5c5c191b0700c31fa20,0x29b0836c1c036c37000,0x10641c2ec63cf3c00af,0x390528406534f0c29c,0xadc39e0c2e820447019,0x38185c386],unpackChunk 24 [0xf3820440c822f25507c,0x6578b0c508a2866c2bc,0x18440188e59c38205b0,0x10c1ad707f2d2005280,0x431c691b1c1ac5e1b00,0x626c35c836a262381a,0xe0015831c1fce081103,0x440c189b0d7212bc988,0x9000435c81f90ac3820,0x1717206b82b020440c1,0x8404f6c1a82f430e400,0x3ca0],unpackChunk 8 [0x39001835c81ae255063,0x5b06a40299b06a041a8,0x6c1a829c30e40641c1e,0xa1156c1a8106a0e43cf,0x14]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b41 : List Row := [unpackChunk 24 [0xa0840bd0c81ae2550be,0x89fc2981781cc390e06,0x1422863c44c1853381a,0xa1102655930816d52c4,0x8a081102cc018a6ce06,0xdc5a0e06a488168381a,0x60ae2d201a402b80182,0x4706b1240010c1ad707,0xd7211b09881a431c49,0x60c707f3820440c189b,0xc19035c853e1f738005,0x20440],unpackChunk 24 [0x19000435c82a4255063,0x10d720dac3fc20440c,0xa900a66c1a81a8299b0,0x1a81a829819070796c1,0x6a406d0e0811030626c,0xae480181c4018a6ce0,0xbac00432301d9a02b10,0x8cf820440c1917214fc,0x1c1d81843213ec7dd3e,0x35c3f87c87dc0041a43,0x820440c19051031c190,0xc6e01d811031c5bc1d,0xd3001717201d82044],unpackChunk 24 [0xf2820435c81f2255063,0xc30a70419070bb18f00,0xa0204470190528454d3,0xb55e2c314228a19b0c2,0x372801844018964c205,0xd820440c19010d70e41,0x49560c1e4004306b5c1,0xc30a859c1c49431c1ac,0x14028018a1020],unpackChunk 24 [0xf0010b60c71f2255063,0xc00560bc74205610307,0x219a41a1607507b0b02,0x2b020440c19001010d7,0x811030640010d7219a8,0x10354005c5c80fe0ac0,0x92836c20cc11b001645,0xc4d02f063cf3c00a128,0x419151447070646c10,0x14184a06e105783540],unpackChunk 24 [0x407c1031c80fe255063,0x8d00f6563c56ca2c414,0x73413104841cc50a02,0x3cc1901103125064284,0x830ba08111c0641440c,0xb0284f38470e06170e7,0xb06578b0c508a48a181,0x80184402cce59c38205,0x30b01748a3],unpackChunk 24 [0x4801d8b480203f89556,0xc004306b5c1fc11031c,0x680623493010c70b16,0x11019527430ba6c0043,0xac541d02c00041cca30,0x6b1390010c71710760,0x29419051030681c1d9b,0x1c064154281b843010c,0x51e0651447430643011,0x4065041841cd2303480,0x7210c11211c481b0112,0x0],unpackChunk 24 [0x90e20440c70fe255063,0x9915428c0a1292001d1,0x5b541b8528530a28c1,0xc056552380041a4290c,0xc02255c18cc05506f4c,0x580506c083d4004aa,0x40c3e41fc1b8031d445,0x10cc941b8500148004,0xfce3011030f307f2ab0,0x7431243820440c1a01],unpackChunk 7 [0x22823011030fe255063,0xc041b02073001141c8,0xc00640d0800741418]].flatten
def t38 : BT := .nd (blockTree b40) [6,63,256,1986,102664,375775,860688,1735844] (blockTree b41)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b42 : List Row := [unpackChunk 24 [0xf1418431c8139255063,0x8e11c38204184306210,0x5c990d2400431c7f03f,0x41e748a0070440c5349,0x433e91c1fcd102b1507,0x3400001440a50a83400,0x20610c2e9200111c062,0x4a1d21021cc11206c0d,0x4866d2003fd91b11123],unpackChunk 24 [0xf1400610c7139255063,0x6c0d20011240650f834,0x11206c0d20011019520,0xff65234a1d21021cc,0xf834f14029228606c48,0x48e0690a648005b0650,0x206f7122a27123960a6,0x7c0418c41ee00155,0xd0],unpackChunk 24 [0xf50050031c4e49556,0xac043d400aa141b172c,0x6b452c00f500d0850,0xf35f0f2140402dcd085,0x4a01a3422803850f232,0x3400010c494d3490661,0x29923800418431a00fe,0x41d4334d08500148e10,0x0],unpackChunk 24 [0x10623410750c4e49556,0x1607d0a034f2c200106,0xd41f42c0d3cb001102f,0xc5c1800073000051581,0x42081c41073005d4206,0x7d3420800ff141cc03,0x68d0803912cd60b006,0x44504b00198508],unpackChunk 24 [0x504b00508d0c4e49556,0x4e0a84c188019022e44,0x435c390816f0ac4c93,0x91030a713a0691d717c,0x646c00d60a413f0b007,0xc29c4701cc10c29470,0x81043c184f25e6c9179,0xd63c16ca1440791831a,0x18c1281bcf0b63],unpackChunk 24 [0xb0440c4c4816f25507c,0xe20600413820440c189,0x1c4801d8c4060001900,0x57430790681c4901103,0x3145d3001d1730111,0xf44c00430f906e0ba0,0xe0ac34017506c1872fe,0x51031c19000435c80e,0x3011031c1d820440c19,0xb0836c00435c81b80ff,0x4470190b1051031c191,0x20],unpackChunk 24 [0x438205e0c81b82550ae,0x8f38470e06170e1ab70,0x78b0c508a48a181b049,0x401c4e59c38205b065,0xc1fc2852001f4c0a12c,0x3010721044d23017831,0x490e08110306807f06e,0x8a102a0b301782f1d0c,0x141c8c041cc00450720,0x80074],unpackChunk 7 [0xe08c1423140c6e09556,0x7f3820440c82320ff06,0x874847120010610c70,0x5001484]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b43 : List Row := [unpackChunk 24 [0x1d433453431c8c89556,0x7d0b02c200110188004,0x200114b0670d60750,0x2847ed808d041b02073,0x4b181a402a844284c60,0x6708b00198508068e2,0x40c18811031c84fe0ac,0xc74ff0ff17c33e38204,0x800433450014800440,0x6c00435c84b00ff],unpackChunk 24 [0x1cc51031c84b0255063,0x440b33820440c188a10,0x1d1b43fc5a0e06a2820,0x30614c4cd36c005d903,0x8a00110190d08500111,0x3420800433419852806,0x72bc0ac06628200106e,0x5002fc00463c00440c,0xa45dc606908004334b0,0x2a13006408b85dc2881,0x5dc],unpackChunk 24 [0x2a130028902bc2553bf,0xce081103210d43fc5dc,0x71168381a92081102c,0x10d0bc1a02842b8b480,0xc81a40ff48200134200,0x621440c70646c00435,0x50010c75c1d8e081103,0xf800e0553800040440c,0x10004a1030a51cd3820,0x4cc3079044702ec0005,0x5e073102f41cc],unpackChunk 24 [0x30015200c71a4255063,0x4408400407d04454185,0x6d50f800f14e28018a1,0xd0a005506f4ce59c001,0x7d0418c0285d8f00407,0x8adc214d04b0000850,0x1b001107a8188c],unpackChunk 24 [0x641401ea1c6909556,0x8004406414501700111,0xd43341ec206614a01a2,0x3c238110190e080041,0xab042ac1f4114e083e0,0xdc208d0418000800400,0x2ac1f45400181f4c08a,0x6000200e140382ac538,0x0],unpackChunk 24 [0x22b708234e0c6909556,0xbe080143c09003ed130,0x44504b001985185d000,0xe050072389080047a8d,0x41b8200e14140000617,0x38d07b01200198a0800,0x81780ac07b01200a080,0xc3f820440c19000435c,0x3490010c75],unpackChunk 24 [0xd2800c11035c5e09556,0x470767818037910d517,0xe60a811c0790010c29,0x1dc11150614d1b83079,0x4500a2801991020c010,0x8c005506f4d64c005b5,0x43981b81985280681,0x41101d433418000ab08,0x10],unpackChunk 7 [0x18818010750c5e09556,0x910d60750a02c200110,0x80041dc14418007]].flatten
def t39 : BT := .nd (blockTree b42) [6,63,1154,30852,233736,1721376,2064052] (blockTree b43)
def t40 : BT := .nd t38 [6,63,1026,1986,14468,233736,860688,1721376] t39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b44 : List Row := [unpackChunk 24 [0x13360823410c5e09556,0x4180017708019a06008,0x6614201a06000200e1,0x31770a84c01901632c0,0xd720fe02b1114a00d1a,0x2080ac0811030640010,0x63c03ca0840d3001717,0x1534f0c29c10641c2ec,0x7830ba08111c06414a1,0x614ce],unpackChunk 24 [0xa19b081103208255063,0x964c205b55e2c314228,0x762d20052801844018,0x60811030640010d717a,0x811030640010d716107,0x1030640010d766b0760,0x30640010d7120076081,0x170e40761bc13208110,0xec63c03ca0840d30017,0x34f0c29c10641c2],unpackChunk 24 [0x19052841c3908255063,0xba08111c0640440c4c4,0x1130614ce79c385e430,0x205b55e2c314228a19b,0x4a0061100620b64d64c,0x7650760a30a12d2001c,0xd9c4e497661390010c7,0x43073601e4746f13725,0x1320010c77680760840,0xb4a6173178769],unpackChunk 24 [0x1e810d2985cc825507c,0x2f4313e0017170642c,0x282101e8404f06e2c91,0x4041a84f863cf3c00b3,0x41b8b244404981b8b24,0x2c91029c313e0641c1e,0xe2c910106a13e3cf06e,0x7c08111c06414a11506,0x244102f44f8b244cc31,0x185379304acc1cc1b8b,0xb33c44c],unpackChunk 24 [0x22821840c5cc8255063,0xd00b15930816d52c414,0x244081103a0b240044c,0x42820440e6006281b8b,0x506e2c9112501b8b24,0x8890010d756007f2d20,0x10d73790761020440c1,0xd716607608110306400,0x3f907f0811030640010,0x61020440c18890010d7,0x811030640010d737507,0x1030640010d713f0760,0x90010c776a07f081],unpackChunk 24 [0x82400431d79c825507c,0x470bf76b0a82572af17,0x289083243e03246ec32,0x701b8910136f12000f,0x500a50792430660ba2d,0x8894e04030790ccb01e,0x20010c75e80762450c1,0x9e04c8976c1392ac13,0x1020440c18895d5845e,0x7e85e090010c75e907f,0x95c],unpackChunk 24 [0x90010cbdc7e88255063,0xcd241c0724370588707,0x3c017e28d2421c927d0,0x17830b12410c1982f06,0xd5281c03046ac128408,0xc060840700015400529,0x75ea076545e4230a541,0x571fc1e227c1320010c,0x1cd247131349ac2fcd2,0x349071],unpackChunk 7 [0x916a0431c7f082550ae,0xc63cd006a9934908734,0x653500c2e810c1a02e,0x4081061]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b45 : List Row := [unpackChunk 24 [0x1c43046b031fc209556,0x8407100154004ddd528,0x181545e4234a541c460,0x90dc0017175c1d8d100,0xc89c6cc63c03ca2420c,0x1650bf349d02fcd2410,0xc701941e4d2469c4c49,0x63c03ca2420c90d],unpackChunk 24 [0x83400434745c825507c,0x6b0793491341311710a,0xec63c03ca2420c34dc0,0x3065702c01e410c8dc2,0xf64d0833400cd07704,0x4326b0bc18f0763cd0,0x70bf1380a8349b02fcd,0xbf1220a8347882fcd2f,0x34db82fcd2a50],unpackChunk 24 [0x13400433335c825507c,0x73601e470bb3492ea13,0x4f3490bd7039010e90,0x19151402863c03ca084,0xa63490e60a60f44c004,0x34907d0430a43490fa0,0x906c1cd2401cd241dc7,0x73490781cd241c4734,0x34908734907a1cd241c,0xd241887],unpackChunk 24 [0xd2400740c75c82550ae,0xd242a01b0d242c81b0,0xb0d242bc1b0d241f01b,0xf6cd242cc1b0d242841,0x421063c007628d08334,0x2840a418f3403c1a819,0xd2400430f90b10692c5,0x44c4932b0bf344c02fc,0xc90dc701981e4d2449,0x63c03ca242],unpackChunk 24 [0x83400431ec5c825507c,0x680793490f31313760a,0xec63c03ca2420c34dc0,0x1e42e82942a010cdec2,0x142818840840d313a70,0x60404500a60f18f3cf0,0x11010430e90bb170004,0x0],unpackChunk 24 [0x34800440e95c825507c,0xc1f85f07ac5e4290107,0xa03ac2a0df02a1d2750,0x10c4a46cc63cf3c6d82,0x1c701e4d242e04c4d24,0xf44c19130b74ca2b57,0x404f34e0bd0c3903f13,0x7f0651402863c03ca08,0xa0010],unpackChunk 24 [0x1a9c00175c5c8255063,0x42c001040bd04d41c34,0x210010110106307b5,0x814028e00010600010f,0x4042d015930016d50f,0x14cfa93004041bc10],unpackChunk 7 [0x43c00a405c5c8255063,0x40a00115626c63cf3d,0x0]].flatten
def t41 : BT := .nd (blockTree b44) [6,63,1986,14464,233736,375744,883348,1721376] (blockTree b45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b46 : List Row := [unpackChunk 24 [0x40f800e05c5c8255063,0x41ec328408430434400,0x8044441441693fa0c5a,0x11400800b111a113101,0x6306214004e0860803c,0xcc2a1d2b50bf7400435,0xf],unpackChunk 24 [0x40400430b75c8255063,0x8298d0c1902e8004104,0x101343ed00a6343ec1a,0x13430f40ba1702800c1,0x30fc0791702800c110,0x34106a0e418f00f2821,0x2fc333207948d402992,0xbf3370a81f00a834fec,0xd3380],unpackChunk 24 [0x2a000431b05c8255063,0xcd0010cdc0188210684,0x9c2e923500a6344dc2f,0x2a0ac82a0ff02a0d0c5,0x44545f4a00304404398,0x1010010c3e819018044,0x60644c4545f522801c1,0x3ca0840c2a000432a],unpackChunk 24 [0xa70060c35c8255063,0x8d12a0a6348b5c34116,0x281fdc345c9c29591c2,0x122e0a718f00f28a083,0x5334485c3f44cdf5334,0x4df829c63c03ca0847,0xa3420cd06a70d1eb70a,0x63c03c],unpackChunk 24 [0x328004bb835c825507c,0x4d08335070d0f270bc5,0x4ca048b029c63cd00f6,0x5041884004044d810f6,0x47d4194a0832800c107,0x614ca22b70a79c2800,0x2b42b07004076044e97,0xa00304490128],unpackChunk 24 [0xa06c0449035c825507c,0x3281dc3281f4304404,0x780ca0710ca06c0ca0,0xa1021ca07a0ca0700ca,0xb200a00307400a0620c,0x7c00a0030a800a0030,0x70a100a0030af00a003,0x48a00],unpackChunk 24 [0x2800c2cc40d7209556,0x800c1d802820ca0033c,0x38d92820ca0031802,0xb00510e0078000a200a,0x4a78b0de140643c000f,0xf8078b0de069081b053,0x14a282],unpackChunk 7 [0x21ca0016c35c825507c,0x850192866ca00f64a10,0x2840872800560657]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b47 : List Row := [unpackChunk 24 [0x64a0065835c825507c,0x42d01280042d8195e14,0xa1021ca003281dc30,0x64e00a0031802800cf,0x8ff9c28004ff4195e14,0xa88076041bd7288a5c2,0xf00a0832800ca442b43,0xa0031802800c],unpackChunk 24 [0x880194e06f0d7209556,0x76048e9728885c28004,0x41ccad133ff4ca0030,0x5a4f0b93c037f282118,0x612243c2ecf0041fe00,0xa400ce1018c1ed507d0,0xbe1b12c3c780f0a23c1,0xe3c1a4],unpackChunk 24 [0xa14408e0435c8255063,0xcae0f0f03c3ecf00a9c,0x11507718a4206ca0f16,0xd29e0600c18c47910c0,0x6c1001151790e53c00a,0x101c04344078101c440,0x3040e0],unpackChunk 24 [0xa102e800435c8255063,0x2f840721019c408407,0x103884783f432840621,0x10c5b447878c3339112,0x8be8378ce8378be4379,0x1ef0c18c41ed1078447,0x7818031a211e],unpackChunk 24 [0x378bec00435c825507c,0x84792c4379084378cec,0xde2ba0de4c32b9102a,0x6c8333c11e0e80de0e7,0xa311a11088478cf4378,0x1b110e80433e103b042,0xb11109444241108c4],unpackChunk 24 [0x119506c0435c82550a2,0x4a0f4543a01e0185507,0x8c29507018a10210c3,0x4067102115086541e86,0xc18c47910d210a101c8,0x382c446847930de0600,0x5001d1714a295074062,0x1],unpackChunk 24 [0x87d5002c835c82550a2,0x2901cd507c6150e80a,0x5c500a60f1066c43db5,0x43d40a75428585400af,0xde4c31402828001066c,0x3f76c43cf0a75400b35,0x31028061066c453c6c4,0x1693d83c400],unpackChunk 7 [0xe3c01e03c35c8255063,0x210c10d100103e0]].flatten
def t42 : BT := .nd (blockTree b46) [6,63,1986,14468,233736,376799,866964,1721376] (blockTree b47)
def t43 : BT := .nd t41 [6,63,1986,14468,102664,860688,1028888,1721376] t42
def t44 : BT := .nd t40 [6,63,1858,233736,860688,1721376,2082683] t43
def t45 : BT := .nd t37 [6,32,1986,30911,233736,375775,883348,1721376] t44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b48 : List Row := [unpackChunk 24 [0x9101ec03c35c82550be,0x1e44310b0c41431a116,0xc446844c47818030631,0x6195063100076042002,0x1028000a93c7fcf00,0xa23c2ecf60f0042b10,0x283c5b38f],unpackChunk 24 [0x43440040060d7209556,0x6845a41ec728408430,0x601018c47910cb1051,0xe0a0042002c446844c4,0x2002881381f4114028,0x1d800fb5c200e0878],unpackChunk 24 [0x7076003c035c82550a2,0x4050150474507f0be01,0x2800c600a0033c406a1,0x200f5de06914006a380,0x861100bc07639818206,0xe5de06914006a3802,0x914a001941ece105076,0x81ec03850b60e51e80a,0x431c89c3f819852806,0xd243e44c4d240],unpackChunk 24 [0xd2800c1103227209556,0x44c02a091c9d05e1517,0x1c5944945c001011031,0x606400628d08334371c,0x430680bb00628204306,0x18a08110194d4030ba0,0x40f80800552800c5e06,0xc71a71f80fc0065c19c,0xd2410],unpackChunk 24 [0xd2420431c69c82550ae,0xc12840872800c110314,0x5400572840872800c16,0x10c1ac1941d95179084,0xd93420cd0dc70707900,0x17c0430680bb18f3403,0x406535c40298d701a83,0x800c600a0033c028204,0x2],unpackChunk 24 [0x28020010c1948255063,0x9f0fc22300f7888c5b0,0x2410c747422d0fc2231,0x30d37071711255eb132,0x640430660bb00628d08,0x732840c2e820430680,0x31d7b01d81c840f8001,0xcd244d09917b44c8004,0x2122801c110314d2421,0x158148a102],unpackChunk 24 [0x22800560c4d082550ae,0x1ed500107448a10221,0x760ac07b542c02102b,0x370706b1250010c7279,0x82ec63cd00f64d0830d,0x732820440c18810c19,0x61f72601e407b0f1001,0x252371320010c75ee07,0x244d410c19419070b01,0x4c4514a11534900f06a,0x73140602e038810c,0x1f001cc5044b44d419],unpackChunk 8 [0x2e82044702c08255063,0x763c411c10185c11e0c,0x1e2c314228a19b0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b49 : List Row := [unpackChunk 24 [0xd1020560c2c0825507c,0xca003042a02c461100b,0x740807818c30136879,0xb07f2d20050136800a2,0x2f4411c10204184326,0x440c9b01fc04da0064,0x1d83b9a1801900bd102,0x1a006401c420440c4e0,0x1047040817832f707f0,0x71e20760136801900bd,0x2f440811030621440c,0xc7521076683b800064,0x10c4c4552a04a044],unpackChunk 24 [0x1c420440c4888255063,0x4a1072a507601300640,0xcc411c2c2044cc30621,0xdb81fc1b8b24a081102,0x6e0011100621020440c,0xa84e4408110333307f0,0x10641c713728019910b,0x642c528406524f0c29c,0x9493c30a70010640660,0x18840c3cc2ecb14a101,0x41901a019090440c4c4,0xe4514a11524f0c29c00,0x1200a008],unpackChunk 24 [0xa10004376d1c8255063,0x812ec66c0bb002cca07,0x542111dc2a0d0ddb82e,0x87700a80ddbc1e40050,0xc2f000af281c047710a,0xe93e90794133410d7c,0x70653420cd0dc349edc,0x30ddc81e504cd00153,0xd002a19341e],unpackChunk 24 [0x11000437731c8255063,0x40437740bb002c8a07,0x601e42942ec0074281b,0x399327b4dc4c10e9073,0x4a1773c2f430730fa4c,0xb04004077103a8407d0,0x102b04341e03071101,0x1e8407],unpackChunk 24 [0x41bb0430a51c8255063,0x8f001d0a062102103e0,0x3c2bcf07c3cd0a86c2c,0x3045801ccf3c2ccf0a1,0x933304c5c9312a4c8b5,0xcc00051048536624c8b,0x7ad304dbc1],unpackChunk 24 [0x30010f20a51c8255063,0x419801335c21104cb9d,0x5200198a0171442840,0x2a0004377506430228d,0x4005054210bb42a1dd8,0x282d44005dca10366d1,0x10d9842ec0002d44001,0x510],unpackChunk 24 [0x2a000433641c8255063,0xdddc1e40050542108c0,0x1413c3ec8a835f40bc0,0xa00106407906228032c,0x403d910f0ac13a0d513,0x136073104a81cc98cf2,0x8781cc0107d55062118,0x21183c8a440730614d,0x2e4a0621],unpackChunk 7 [0xa002ec40791c8255063,0xd64c061b54528a0aa00,0x7f9807306f4]].flatten
def t46 : BT := .nd (blockTree b48) [6,63,1986,16384,233736,375807,860688,1735844] (blockTree b49)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b50 : List Row := [unpackChunk 24 [0x2d079c00791c82550ad,0xc3a41908cc2d06b0bac,0xbd06535c1281c004ed,0xc48185c4817829d2004,0x81a4d704a144820d211,0x19b4946d27000a806a4,0xc48005b0651402983d2,0x4f0a0041cd206f71259,0xc04c02b007818c028cb,0x9cc5bc6d84c02e0998c,0x4000],unpackChunk 24 [0x2ec060407e1c8255063,0x440a70c6d87a4110db0,0xbb3d8101ccf3d20693,0xe0bc4866d20442260bc,0x42c430b42807841033b,0x15866e0b73490010c4a,0x8102e02ec005de01f40,0x841b90a8481104b42f1,0xa748e01e5f61620b10,0x4652345ac74820d205e,0x500a4866d201],unpackChunk 24 [0x506e01e1621c8255063,0x8471227f71200112306,0x3e5041cd22f071259c4,0x12a2541e012a0327064,0x440a70c390191c07900,0xbd07334106a0a73cf3,0x706f3d63c06ca1020c4,0x66c405b1000c41029d,0x42340730635440b01],unpackChunk 24 [0x810005595c1c8255063,0x41ab4c8ad30017950f,0xac104e93001061541c,0x44915071100046b15,0x4a1773c022a11506c10,0xb04004077103a8407d0,0x1c040ac101e04071101,0x0],unpackChunk 24 [0x8101e8111c1c8255063,0xc0074281a418830840f,0x6c2bcf07c3c2a0f0b23,0x1d8f0043c00b33d20a1,0xf14e2800e32821063c,0x28b101a426c534a2c40,0x14a],unpackChunk 24 [0xa0840016dc1c8255063,0x8a08400159514028018,0x6f540042d951402801,0x500a006282100103a81,0x8f041cc885300122054,0xcb4a08400407d0a02,0xef00a1fe3d098f],unpackChunk 24 [0xf0418c005c1c8255063,0x641400a054280607300,0x8c2a14882a000443b80,0x8114901e5b4cefc2a14,0x41e5e0b70795933b10a,0xc8f82e845250790dde,0x230417048a7829904cd,0x790fb41c34004343a06,0x288d5c0640640],unpackChunk 7 [0x30010e10641c8255063,0xcd0dc1374cd0fc703d1,0x18a3420]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b51 : List Row := [unpackChunk 24 [0xa00107f0641c825507c,0xfb41c343ec1a8299d4c,0x6514028018a0fb0830,0xc11010f64ca00122c,0x10b90bb18184a08328,0xf8781a45001a8e0001,0x10b404a59c28005b065,0x3a04a003041bc12800c,0x12],unpackChunk 24 [0xa00123a0641c825507c,0x466d43c290f0533ea4c,0x60f0040a001152c6c2b,0xc10d100103e0e3c2ecf,0xc31692a10d210a10210,0x105a4cb830ef105a41e,0x5],unpackChunk 24 [0x31110010641c8255063,0x464840fc0860b111a11,0x800b90bb0060742761,0x7000434f006414004e,0x790fb41c0c8d41e43ed,0xc3841e43ed07034f10,0x60790010411010fb41c,0x3d01e5278d8c2e8452,0x841],unpackChunk 24 [0x92801840f41c825507c,0x6f4d64c005b541a4501,0x90f0c3f02ec28010730,0x80bb14a11548d041a83,0xc1901a4a04406510333,0x3400433700620440d49,0x377a06428056614d083,0xa6042b20bb0040ea04,0x41849ec188528a0aa0,0x347906414029211c480,0x10],unpackChunk 24 [0x2e8000177b1c82550a2,0xc1853783981e5210aac,0x8300407704a22a101c,0x30016d514028a006644,0x6300a0a0041cc1bd359,0x48185c48005e0fa0620,0x21021d205b485dc40a7,0x8606c48051948d16b1d,0x1402922],unpackChunk 24 [0xc48005b0fa1c825507c,0xa0a0041cd206f71259,0xc1902d400418c41750,0x3bd282f0407f5403c3,0x7300f75514412154f3c,0x4cd53770d36f70177c0,0xc77e4c005df550842ec,0x83341a9c349c9c353c9,0xd0],unpackChunk 24 [0x63c03c1a831c8255063,0x5377f4cbb93057f81cc,0x5e801ccd10f40390bc,0xf0c2b40197fc194c804,0x15062100051ed50ad12,0xa553418833674c00588,0x30a20060ad0bc0c0051,0x6d0c18841020c113607,0x18942840],unpackChunk 7 [0x2100184d831c8255063,0x5195506210005885506,0x17a154e0620c00]].flatten
def t47 : BT := .nd (blockTree b50) [6,63,1986,30852,113036,233736,1721376,2057776] (blockTree b51)
def t48 : BT := .nd t46 [6,63,1986,30852,65536,1028888,1721376,2080767] t47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b52 : List Row := [unpackChunk 24 [0x810005e8831c8255063,0x59bc47a44c005e8d50f,0x17a6543e040017a55,0x555ea040017a7557844,0x5ea551020c3e0400156,0xf810005ea950f81000,0xd07a0c2b400b32b3065,0xad07a1ca0ad00606a0a,0x6fc414028a0],unpackChunk 24 [0x4141e8acc31c8255063,0x72104083001179546fc,0x281b841402863c050a4,0xfad50ac10005889514d,0x77101f4179507110004,0x101e04071101b040040,0x408327d101e84070],unpackChunk 24 [0xb0c18817831c8255063,0xc2a0f0b23c007428d16,0xb05ecf0af3c894f07c3,0x2cca1020d43d2382841,0x9b2693c1d8f285f9b00,0xe33ca002a592820ca1,0x40690b501914e291f0f,0x14],unpackChunk 24 [0xb0c1b807831c8255063,0x1906e10534a78988378,0x6e101a450990690b53,0x6c85282d4014a29e2c3,0xd36244c00588d506e3c,0xa2866c050a1020c48,0x36254c0051b9506e105,0x1899],unpackChunk 24 [0x66c00518031c8255063,0xd8a536284c162707328,0x14028a00664408322b4,0x43c5ec9fc1cc0058a95,0xef101a45019284181b1,0x10004fb150691438192,0x3f55326100058ad5070,0x70100046ad51fb10005,0x0],unpackChunk 24 [0xa102046ac31c825507c,0x700ca006641c04002bc,0xa45070645b0414028a0,0x5070100058b1516c101,0x7d0418552866c0046d5,0x101c4406c100101dc40,0x3105a8307a101c04078,0xd0620c408],unpackChunk 24 [0xf001d018431c8255063,0xaf28d101f0f0a83c2c8,0xb33d20ff6d20a16c00,0x418f1f83c1d8f106a9b,0xf14e28b84f0038ca08,0x2c434f069142b192c40,0xb101a45099],unpackChunk 8 [0xf1419c18431c8255063,0xd1ad300162d543f4f28,0x162e5479c42bd4]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b53 : List Row := [unpackChunk 24 [0xd17d0518431c825507c,0x162f54a17d0c018a0a,0xb0300113a542b54e030,0xa0ad103dc71020c2b42,0xa282b03006282b0290,0x2a0a81534f0ac3c50,0x40781ca100181a81e04,0x1906912b0c1a4501928,0x52e541a44ac3069141e,0x1],unpackChunk 24 [0x5236054b831c8255063,0xb2284083071100046b1,0x281c432801990711000,0x4069141c5916310500a,0x20c1b040011245458c,0x641b04001d0a101cc31,0x3d4414028a06c0ca006,0xf5101a4506c64],unpackChunk 24 [0x12806301031c8255063,0xc42640c1f4413e10db4,0x101b040040771040ab0,0xa10ca04078108d84071,0x26107ec40701079c41b,0x3e010ab84470101e843,0x11c44106ec3],unpackChunk 24 [0xa0c9f411031c8255063,0x2b83101cc31020c416,0xb4312f10d1280c18841,0x74291c84345ac3101,0x711000b228408306c10,0xe040a83c02672840830,0xc3cbfcf00b88a1020c1,0x7],unpackChunk 24 [0x20cd07c1031c8255063,0x4a1020c49cf00894a10,0x1000af282b0290a00f8,0xb3e23c0268284083070,0x5234e28848408748285,0x48499b486a1b4800ff6,0x189429200c8d9484087,0x408307a1000b328],unpackChunk 24 [0xd3c03e31031c8255063,0x8728400710f18ba0f2a,0x1f8284083001d8a2840,0x66d22e96c9a4f27e3c0,0x3306c28b91b2b03ca36,0x2842aa06c28b95b2842,0x40ea1ca07d0ca13e199,0xa06c0ca003281dc328],unpackChunk 24 [0x3281c461031c825507c,0x8417d1ca102b07281e0,0x103e07281e83281c032,0x9284bc32818832820ca,0xa1f66ca1a96ca004ed,0x84a0840e33d2287dc1b,0x413c3d247f6d1f8f00b,0x6260a28995b004f4a08,0x0],unpackChunk 7 [0xd3c52241031c8255063,0x4be0a1e000b10288f07,0x38f1]].flatten
def t49 : BT := .nd (blockTree b52) [6,63,1986,30852,233736,375755,860688,1721376] (blockTree b53)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54 : List Row := [unpackChunk 24 [0x3c52a71031c8255063,0x440691fd0ea64ae0f0f,0x190e53c5109a81dca1,0x93e41c1a47f430690bc,0xc1a49a830693720de06,0xd4323c10dcc406932f0,0x3d4414406923d0c1a42,0x6fc416c104ac416310],unpackChunk 24 [0xc65e2c01031c825507c,0x69141c590f5101a4506,0xb1912b1050782858c40,0x9141c192c434f069142,0xc407a3c50e0285b0406,0xc1a426c1a450f8646f,0xe282fc02c41419ca78b,0x4c018c2f0e0623c50b],unpackChunk 24 [0xa2c414a1031c8255063,0x2d402c406949b143f4,0x53f1533d106c852931,0x101dc407d05b54d100,0x1c04078101c4406c10,0x1d0a06210408307a1,0xa83c2c8f],unpackChunk 24 [0xf3c007c6c31c8255063,0x843c1b02ccf48285b0a,0xe328a0832866c1d8f2,0x1a48f4064394f14e280,0xc1a426c534a78b0c510,0x38004ed8290528a78b0,0x1a5300163655238c1d2,0x18a1020c],unpackChunk 24 [0xd3c5001a431c8255063,0x67542b42b030013b954,0xdc407d056541c440014,0x4078101c4406c100101,0x8e0620c408307a101c0,0x7c3c2a0f0b23c00742,0xf06c0b33d20a16c2bcf,0xa10],unpackChunk 24 [0x66c00765831c8255063,0xa14e2800e328a08328,0x9b14d29e2c314423c0,0x42d9514a29e2c3069,0xaa04500a2801991020c,0x7328400710f0b45c14,0x8dc1943e047ac4c17ab,0x10e0ea05],unpackChunk 24 [0x4c005eb431c8255063,0xc17ae0732801990842f,0x49bd507011ec137af4,0x30040ea058e152866c0,0xc17b107300628210a89,0x7110005ec950ad0ac0,0xd041bd506c10005ecd5,0xad43b0c1f4436],unpackChunk 7 [0xd0ea041bc31c825507c,0x101dc40ad104c870a,0x78101c4406c1]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b55 : List Row := [unpackChunk 24 [0x4070041bc31c8255063,0x818840840ad0f80c1e8,0x7c3c2a0f0b23c00742,0x43c60b33d20a16c2bcf,0xca0ea1990763ca1001c,0xf1fd0ea28a0832800,0x2100102b43a81220065,0xa00664],unpackChunk 24 [0x1940054e831c8255063,0x990840040ad0ea04884,0x7b5041cc17b40732801,0xd10db47f8a4383c5a4f,0xdedcf01ed8a08400407,0xc4417613e29ee4f7b83,0xeecf01ee8a06307d283,0x1ef4f7bc3d],unpackChunk 24 [0x1a407be0431c825507c,0x440841763df80f7bf3c,0xb8f7e33df88f01f84a1,0xfc4f3f03cfbcf4a03cf,0x3c4f4a33d288f4a13c,0x1ee1088842b60772821,0x151351818c4],unpackChunk 24 [0x21001350431c8255063,0xe611f9447e400a06310,0x7ea11fa447e811f9c47,0x47ed11fb042b611fac4,0x447f011fbc417511fb8,0xcc41e111fc8452a11fc,0x7f411f],unpackChunk 24 [0x611fd400431c8255063,0xf811fdc42231088847f,0x7fa107b847f9107b447,0x3107b81c4a06c3c18c4,0x818c4222070281e0f06,0x10ad822818c42f407a2,0x88c4222107844175],unpackChunk 24 [0xe107b420431c8255063,0x2801d150623c18c41e,0xa002802c9506300a0,0x506300a002802a15063,0x418c028cb4f002801f1,0xbc1cc98cf1003c29019,0xa00a15418c0282802,0xc047651506300a4263c,0x5d4028f94f10f6],unpackChunk 24 [0xd04a1003ba0c7209556,0x760650fd10a10d1003b,0xaa10500a60f0ad0064,0x18c02800a00b354528a,0x44006a9e30454017e5c,0x3f76c400f3c19443435,0x31028061066c453c6c4,0x1186c400],unpackChunk 7 [0xb1001693c31c825507c,0xd510280439b10781,0x10c0c43431]].flatten
def t50 : BT := .nd (blockTree b54) [6,63,1986,30852,233736,506847,860688,1721392] (blockTree b55)
def t51 : BT := .nd t49 [6,63,1986,30852,233736,375775,1236463,2064052] t50
def t52 : BT := .nd t48 [6,63,1986,30852,233736,363487,860688,1733664] t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b56 : List Row := [unpackChunk 24 [0xb2042803c31c825507c,0xc42c31050c6845a4407,0x4c31018031018c31110,0x154408e102c4311a0c4,0x83c4f0a0076073011cc,0x105d4437a00a0630772,0x7b801f85423c18c4223,0x48880269547b4027e54,0x78402e95],unpackChunk 24 [0x517500cc431c8255063,0xe518194684bd002b006,0x101f428191098db1003,0x66c400cb591020c4003,0x99783c44f991fe3c442,0xe9281b28fb9b0fa014c,0xa3f16ca3f06ca3ef6c3,0xf16d28cf29289b4a13c,0xe806418c1dca2820ca0,0x684d],unpackChunk 24 [0x3103bc01831c825507c,0x2210784417510684bd0,0x63107b841ed1088c42,0x98d506e10500f95508f,0xe30a054534a1b310500,0x1003ce3c1a4507d6400,0x142f8a2c408f14d28b],unpackChunk 24 [0x1cc52828031c8255063,0xc3bc013d55099300cb4,0xec200780107f0bf13e5,0x607f0bf0170b50ad05f,0x82f0607f7fc181fd8e4,0xbca0ed00cfc05ef0028,0x1d400b5002897c06143,0xd082882f02b171e501,0xbc3010b50],unpackChunk 24 [0x2fc25c2d4c0c7209556,0x5801906aca0bf5c1fc,0xa45019284181b000741,0x92866c00b2108b41901,0xa4104a81901a4501,0x8805c1a45019284181b,0x43240b10a20bc182881,0x6c07c105c82eca10018,0x693300bf14028a1060,0x2bc422e06428407f0bb,0x2106206914064a19b00,0x120028441],unpackChunk 24 [0xa1001841211c82550ae,0x853412c00020f814028,0x43614f84d6001ad44c0,0xa14b00b8c91400401a8,0x8a19b01479d0641401e,0xf005c5284541b841402,0x1841eb0620b5002882,0x76041a4501928],unpackChunk 24 [0x1c43c406a1c82550a2,0x800c10b90bb18184a10,0x3c1d1e06914006a3802,0xb90bb181ec1895100,0xc0101d840f2141d8e60,0x6310007604500a2866,0x11f867044017605e19c,0x2807d269671449f959d,0x3314b21450010732e95,0x6914010b9c1880],unpackChunk 8 [0x64a0067901c825507c,0x19006061541b8406914,0xca00610194d3c1a450,0x282]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b57 : List Row := [unpackChunk 24 [0xe28013d1101c8255063,0x9b14d29e2c306901b14,0x6c06914a65e2c30690,0x64a0066c1941a43ed2,0x4501928019606506914,0xc460a7280181bc1941a,0x51400a055e063019283,0x1fc2fc00740ef004f5,0x33f184c050bc383c83e,0x3216850b51850ef285,0x514],unpackChunk 24 [0x22770181361c82550ad,0xe23c1b8414a01e0640a,0x610790e517d14a3150,0xb4c4101e43945f4d4c0,0xb407306f4c2d1379671,0x14a2801790620185402,0x50a949b0a92c3013393,0x31314a35],unpackChunk 24 [0x4e8b14a0841c82550ae,0x4a062542a526c2a4b0c,0x49b0e23c1e43f5b2931,0x2a840794430e517913a,0x9f0b62c60b111a11310,0x945f452806c1902d964,0x4842f039479c0581e43,0x60a20620186805f144,0x12f002884a],unpackChunk 24 [0x188d041b40607209556,0xbb0e30a2002e41f4c08,0x8901c4512f18ab050,0x8148e01f41c42880062,0x4a0039a28056814199,0x14023814cb8016b002d,0x50b7066282b41f57c89,0x1a0662980661a22eb0e,0x660aa0625c1d8a0bf0,0x6041984ac6066144a17,0x14026a3e70453e],unpackChunk 24 [0x8066146f801c82550a2,0x980661a22eb7c1985ad,0xaf163181983d460662,0x6fc006616c181984ac6,0xcca970660f52e05cb00,0x48106616c3295c2bc58,0x1983d4606614a06c68b,0x81985281c5a0662e060,0xe01c42bcca980af1631,0x5066604ace066605281,0x4ac014a34],unpackChunk 24 [0x1c1a4822ca347209556,0x8ca5806616c18198528,0x3090b0605283801c419,0x3e41d85282e854822c0,0x8307911c0790010c294,0x44541b041244c18537,0x42840730c408306c100,0xa284edb284181b0007,0x50],unpackChunk 24 [0x64c005b0c3e48255063,0x852806818c005506f4d,0xba0010c2944c01d819,0x1001888a07a81b84079,0x429c4cc3079044702ec,0x70185305e07306e102f,0x44541b81e0306e2a0,0xa82840ae0c408307810,0x5b54500a1a93c63c00,0x0],unpackChunk 7 [0xf4c00560c4c08255063,0xc18818c028280107306,0x881b900bf06e001101f,0x2ca001101]].flatten
def t53 : BT := .nd (blockTree b56) [6,63,1986,30852,260492,375775,991760,1721376] (blockTree b57)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b58 : List Row := [unpackChunk 24 [0x606614a004c082550a2,0x794371eb0011034a907,0xccac1d811030bb0400,0x2944944dca006642044,0x614de0c1e44701e410c,0x2840833440011153440,0xa287d9b284181b0007c,0x5506f4d64c005b54500,0x6614a01a063107b400],unpackChunk 24 [0x44c005e0cc948255063,0x440621131330cfa0494,0x981d8198528068b2800,0xc0640014150810c2941,0x410c1902f0018a08111,0x791702800c11014133,0x179535c06a0c5f040f4,0x628204185528019908,0xa0033c00811150],unpackChunk 24 [0x32801840c198825507c,0xc306914265e2c064a08,0x5654a00664205b55e2,0x19908106f54a006642,0x3d7063107b4205528,0xa283c5b0a0181cc3f,0x1881fc2fc05c18c41ed,0x80141a4501928018440,0x127f0c7b01d9208b2],unpackChunk 24 [0xa1020440c7b0825507c,0x2b860e328017b14018,0xf30760811033760764,0x4702f000051000430a5,0x5238c1d239e0c5f1204,0x1cc11211c4800418419,0x200285948d38a212102,0x92287dc1b12284181b5,0x59c48005b0650f81402,0x1206f712],unpackChunk 24 [0x41e10010c3cc8255063,0x412c014004007c0418c,0xa8500485a06e00c0853,0x10693050aa404c1d242,0xc198528068a00e14532,0x4847120010610c6801f,0x40c4c44a8890d605001,0x704800c1bc29c2f1504,0xe0ba18e3063401],unpackChunk 24 [0x607f2810c4c482550ad,0x8240519f502006a0117,0xa506807614004e090f,0x439e0c5f04701e42043,0xc314228a19b1130614c,0x5506f4d64c205b55e2,0xa006110062063107842,0x420440cdec1d8b48014,0x1d432393],unpackChunk 24 [0x3e020440c8e48255063,0x801740019c008004b10,0x142fc204284c6023414,0xc0860be306b06080050,0x7b19200a08015200114,0x800dff42bcb0122c40,0x60aa30347716e3310a1,0xb806404332c0a513706,0x430],unpackChunk 7 [0x80010c59c2948255063,0x1d5708140306447a0a,0x1440f80811150af0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b59 : List Row := [unpackChunk 24 [0x2a8c7c23430a5209556,0x40181401882f8204198,0x4510188218b10200a2,0x200198a080682001006,0x800c8c04a5128107b01,0x60ccb0d3310660aa0,0xb0010c4a41e41d82001,0x6908111c0626040b80b,0x8179506d104d830790,0x1853],unpackChunk 24 [0xd1020440c1e48255063,0xc508a60f2866c250a06,0xdc05ce59c0816d578b0,0x2004a9a0a20ac602883,0x7507d28018440188288,0xf43e02018101908d180,0xd5c180006d002880601,0xa206209e0a23180a208,0x800b9681b418812350,0xa2],unpackChunk 24 [0xab02002ec1e482550a2,0xaa080682889dc89038c,0x762d204ab05fc60660,0x20440c190004412d0e9,0xa40440620b400107568,0xac2c01b8b001b01b820,0xe0610ab2c0042dd62c7,0xcb08d5c18002c40b516,0xd02ac4a020740ab2cc7,0x80bd0b516e1285c5d82,0xcb5038c2acb0b50800a,0xa2601a42d0b1838c2a,0x1985080682ace069],unpackChunk 24 [0xe0b42c2003a482550a2,0x7d0fa27508110307e0f,0xb0110337c1370a20180,0x40c3ac4dc2ac004db03,0xc11700f00a201807d04,0x6418f0440c6d84dc2a,0x3c02ec9080605006110,0xcef83c0b181a4b04898,0x2400430b81290fe0b40,0x50742ec2800c110314d,0x44702e069018c2e07ad,0x5e5418841360c1e41a,0x0],unpackChunk 24 [0xd0010610c2e0825507c,0x8406d0c18841020c44c,0x6d51402983ca19b0142,0x18c005506f4ce59c001,0x831302660c4c02b0078,0x402f010c0004a85f86d,0x1000380058105bca184,0xd3830003810c03e006,0x40008e06d00c3830],unpackChunk 24 [0x3001880602e082550ad,0x83001fca06140006d38,0xf70400620f70c00aa3,0x917e0400aa0f71e500a,0x50002ec6e4106d0000b,0x14a01a0402241772780,0x312d0760610c2a83dc3,0x291900104416f00110,0x33864058b1eb17b06e0,0x1842009001841080062,0x6106c00930184200934,0x80200b1280613002c20,0x200538c00b105b81],unpackChunk 24 [0x7006cc0044b482550a2,0x4e810050f70401280f,0x2901c41080062002a,0x201413a1b6186b02185,0x4c0018861b9041b0006,0xa89e013000621a93e10,0x16f040385dc10c0607,0x2d0b00185691b164214,0x6e3e2004b437fe33f1,0x40c6e44dc2ac20015f5,0x84c02d0007552b07104,0x101101d451300b40807,0xe0b43063400b40015c2,0x5d82d06f8],unpackChunk 7 [0x65c18010751b9209556,0x82bc50170b43980b400,0x1792c2001101882d0b1,0x16]].flatten
def t54 : BT := .nd (blockTree b58) [6,63,1986,39375,233736,1721376,1735844] (blockTree b59)
def t55 : BT := .nd t53 [6,63,1986,30860,860688,1721376,1786912] t54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b60 : List Row := [unpackChunk 24 [0x10600120011b9209556,0x7f1be081d02acc60234,0xe020066818001760ab0,0x606614201a0ab381a47,0xb400107536506e0b42c,0x7831621370ab08005a0,0x61792cc6cb001782f01,0x4184332713730200145,0xa874ad42fc471c1250,0x18a0f40a80b7],unpackChunk 24 [0x2a020440fc708255063,0x430b30011059c190684,0x3c1101ccb101a82102f,0xa5930816d52c4142286,0x44404c5d0a874407f0b,0x80b080102f4188018a2,0x20c1101d45002582e82,0xdb4c204410190004174,0xb44d64],unpackChunk 24 [0xa702041bc4708255063,0x550015f85495f77093e,0x5626c63d43c290f0810,0xf2c06ce3d83c280f0ad,0xc19c32c20d617930f34,0xb8448706e10a1c1c842,0x5a4fe870a916907b1c1,0x5102a4],unpackChunk 24 [0x110b2c204470825507c,0x829018000b111a11311,0x3820f3582801b8b0801,0xb0018850972c4142015,0x82f161792c20016c188,0x60000051585e4b0015,0xa17607f28278c082341,0xe25008019],unpackChunk 24 [0xb0019850807082550a2,0x44e43e820440d58c1fc,0x802dc4c8fcc4c83e8ad,0x628140306413700144d,0x10600a1020440a400,0x65d2103e0200a1017,0x618a2440811100b31ab,0x80643e912410e900404,0x1280f40620b01a10],unpackChunk 24 [0x3cc00064019082550ad,0x1a9d4401c5f0604468,0x2160750f4443c4b4420,0x7e57183dd1001b91112,0x3e0478c3cd60f400184,0x10200117c2761a02ec2,0x8945e85e5708d851012,0x795c018d881fd21941c,0xc3d01fc3cd01f917a1,0xc041d51280199102044,0x750b02c20197460440b,0x16a001075185c42f960,0x2f83cd60750f4440],unpackChunk 24 [0x4e8c080043d082550a2,0x5e0c3f01d8131000018,0xe33ca19b1130614c20,0xc5930816d578b0c508a,0x2cca006641b8411017,0xb8b252201b8b24a0811,0x10610ccc81d8b480141,0x47c04c843fb13911308,0x10ce04e444de0ccdc49,0x1b0132],unpackChunk 7 [0x14c205e0c6848255063,0xc508a13c3ca19b11306,0x78b0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b61 : List Row := [unpackChunk 24 [0x5f020560c6848255063,0xc92820440b306e10440,0x2d200506e2c948806e2,0x4673139081103672076,0x19d44e59d04c8cd04c8,0x11033700762f21321,0x107541a104dc4e44083,0x4606106e1020440a424,0x1d70815ca0030a00b10,0x70170060782c02c40ef,0x5c218b103bc70a007],unpackChunk 24 [0x213d78b190137209556,0xc04da009941d03b02a8,0xd02381002801dc2881e,0x2a8509e303c83e0b001,0x4205a0810f614b003b0,0x6e4da00b0061352ca8,0x70170060785c2050676,0x81e17081419dc1b9307,0x40bd81b82801dc65c01,0x1b800775c0181d17081,0x805c0181e17081415a8,0x317081415ac2bc2802b,0x2bcc0770a001700613b,0xc0181d0cc97081406f4,0x5e0c59c4dc00a05],unpackChunk 24 [0x30010610c59c8255063,0x5b0e33ca00664408311,0xcd64c005b54500a2899,0x11100b10ef00a0a0041,0x1b82b4408806e0ad00,0x440621a12c3bc00429,0x4e41d8198528068b280,0x326781321130010610d,0x5fa34a0011450014781,0x20440cff01d80043],unpackChunk 24 [0x716a0800d59882550a2,0x180711422811032b213,0x660aa080681dc28820,0xb3580ab2c200127b0af,0x800d1e42bc198508068,0x6411033ac1371650a20,0xf080141dc201869e2c2,0x4b080057ec1b8b48117,0xa30800d7f02bcb0801,0x1d8f8d705056c16e165,0x1817e1402800440d1e8,0xca001f430053810c00,0x18430aa0f7],unpackChunk 24 [0x200188004af882552ed,0xc608014e08024d06104,0x642005dc10050f7006c,0xe2ad0780c60035fd163,0xc3984dc2ac20012ab06,0xb40015c1101d450440,0x50a02c2001101881800,0x8022a07106001111607,0x5c1dc14418000ab0a20,0x808d0418004800ab080,0xab31],unpackChunk 24 [0x1fc6f820439882550ad,0x1f808019a060002ac,0x1a060002ac200e6818,0x30fa0760b42c6066142,0x1101880041d4508110,0x1771531160750a02c20,0xd0418000020ad051080,0x8e24b181a4051130208,0xb0019850806],unpackChunk 24 [0x49420440ca988255063,0x8a2866c44c18537830c,0xba5930816d578b0c50,0x4a84c4422d0bf104160,0xc41720bf755902fdd10,0x85c75e07f0ba112902f,0xb0c508a2866dd11c741,0x41a960a674205b06578,0x16a0ed0177],unpackChunk 7 [0x810204422e0c825507c,0xc41210bf3f40a837d0a,0x614c479d0ba10b8c2f]].flatten
def t56 : BT := .nd (blockTree b60) [6,63,1986,135168,233736,375807,860688,1735844] (blockTree b61)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b62 : List Row := [unpackChunk 24 [0x228a08611d0c825507c,0x82e964c205b55e2c314,0x6a0bf107ac2fdd10df,0x30fd1862800c3f4f184,0xc1ec419b10f0429ca00,0x883f46ac67c3f46ad73,0xa11e402e84081103c81,0x4018a10204184194018,0xfd2443c18440811019,0xa244008],unpackChunk 24 [0x20ca0061100c825507c,0x6578b0c508a78b01928,0x560a428019910205b0,0x5281bdc280199101a82,0x6a0ef081a8408280106,0x581884a845c03c79040,0x3c5b1028060a70fd1ab,0xc00740631040ef01928,0x108b01883f46ac1fc2f,0x3d8190a740181a9d081,0x64062000058f0508110,0x20011360],unpackChunk 24 [0x606d0011360c8255063,0x7906d0622818840a208,0xa874204467906207d1,0x2b000017ff14b00167a,0x81d4506c00004182014,0x5d0830418417420c17,0x29d08728619d083044,0x40782a4b1c2a4509938,0x1],unpackChunk 24 [0xb04a2c40750c82550a2,0x4105d08305605d08305,0x71001b000000e5002b,0x1c00340335001e00,0x18860ba00c00cd800e,0x2fb0018002611be188d,0x7404cec0],unpackChunk 24 [0x2a02002c81d43209556,0x828420af0849c207c08,0x760800b304c5011260,0x18000b4286300340182,0xe08288213c0800e304,0xc02003ec106000c00d0,0x3],unpackChunk 24 [0x5d000be001d43209556,0x412c00af14622632f18,0xb860af14c5c28cb1853,0xd081115b4188b002bc1,0x4204456e0620a32c05d,0x2c0045e42f1d1f50bf7,0x607d0a00ba3cb31b34f,0xa629d1230a675e782e9,0x9dc29d06a583a4a7440,0x292],unpackChunk 24 [0x328204bc1e0c825507c,0x706cd3cb01b38f60107,0xd41f42c02e8f2cc6cb0,0xe0720cb0670cb083581,0x920c1b8388306e28306,0xde1b20de4c37910c1b,0x20140650b111a11e427,0x581d4280b31b2c],unpackChunk 7 [0xe2d108019e0c82550be,0x750f4443c4b44c06c06,0x2c306e10508054e0960,0xa9]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b63 : List Row := [unpackChunk 24 [0xb0c1b8231e0c8255063,0x81b8e121062142782a4,0x884842d9d2c18448418,0xd0b02cc6cb0800448c1,0x432c0048ac2f1607507,0x7d0b02c223164b0608,0x1c1b2c0046ac2f16075,0x41841e560750a030f2c,0xdd30694ca6dc2847018,0x38f6010732a24cd],unpackChunk 24 [0xb2c20010610c825507c,0x85e42e8f30f34f2c1c5,0x28307210b0670cb0835,0xe44306e483783f4306e,0x44378106c446847930d,0x670c1b8b080182902c,0x3cd60f40b006e08d64b,0x508054e08],unpackChunk 24 [0xd54b0800610c8255063,0xb62c60621425cb10508,0x2c3dc32c200113a0620,0x92c3dc70a92c20ac06a,0x81d43a03dc18160860a,0xc5b2c20011ac0620b65,0x4902f160750a034f2c1,0xcb081b192c1cc32c004,0xd41cce581d4238b0730,0x97466dd081104062581,0x2a4509],unpackChunk 24 [0x40a92c21040c825507c,0x6a29d181b0a74205b0a,0xa4782a4b1de0a91420,0x206a29d181b0a742056,0xb60a4782a4b1de0a914,0x74606c282d1c29d0810,0xd065782a4b1de14264a,0x8167b5ca3fe70a0813f,0x288a5c282050a01941d,0x329d442b44c8106f0e8,0x4b0c508a29d181b0a08,0x2a],unpackChunk 24 [0xc2820488040c825507c,0x1c24ffdc288e9c28885,0x4ad01940059f55259f,0xdfcf60107325295c242,0x4890f0bb3c7f8f0b93c,0x26406c2c20cb0ab07d6,0x1d42e01ec2ac1801b8b,0xf08288a06e00338458,0xe3cb2f86c4b],unpackChunk 24 [0xb3c22a70440c8255063,0x1b299f9b2b83c3c0f0f,0x95b2c2b5b2c1ddb2908,0xb0832c8ec33a100a2c3,0x4b06d0cb0ae0cb0730c,0x81c592c1cc32c206c6,0xb08d28b0ae0cb0786cb,0x30f2c381b2c1c1],unpackChunk 24 [0xa6c20ba0440c8255063,0x6e2cdc41b0b56f6cb07,0x2c1cc72c20d60750a00,0x32c19c306e2c2b8706e,0xbe119fc4072101b86bc,0x2c1b4706e0620c5d040,0x3884783f4306e28306e,0x4426111e26e0c1b920c,0x1e1e30cce],unpackChunk 7 [0x10c5b420440c8255063,0x8be8378ce8378be4379,0x1e0600c18c47]].flatten
def t57 : BT := .nd (blockTree b62) [6,63,1986,233736,374813,1722338,1735844,2057776] (blockTree b63)
def t58 : BT := .nd t56 [6,63,1986,233736,235466,375775,860688,1735844] t57
def t59 : BT := .nd t55 [6,63,1986,98568,860688,1721376,1735844] t58
def t60 : BT := .nd t52 [6,63,1986,30852,233736,866964,1721376,1735844] t59
def t61 : BT := .nd t45 [6,63,1986,14468,233736,866964,1721376,1824040] t60
def t62 : BT := .nd t30 [5,962,1986,14527,233736,883348,1721376] t61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b64 : List Row := [unpackChunk 24 [0x9102a820440c8255063,0xde0e70de2ba0de4c32b,0x1b20ccf046a011e0e80,0x442211e33d0de4270de,0x3e103b042a311a105fc,0x378106c443a011a8443,0x109444241108c4],unpackChunk 24 [0x3382c420440c8255063,0x43f03d42b8181607507,0x641b920c1c819ca581d,0x1887ac1f45ecb06d062,0x19418002cb499581d4,0xc829d60750a02c2001d,0xa80a7581d4280b002,0x1f029d60750f50b02c,0x2c01270a7581d4280b0,0xd19b502901cd60750a0,0x2a4b2c71422983d],unpackChunk 24 [0x2c2002bc40c825507c,0x4280b0028429d60750a,0x750a02c01260a7581d,0x92cb1c508a7465029d6,0xa02c2002cc195e4c30a,0xec1b8b4403c48160750,0x11008d960750f4445,0x81d4280b08007606506,0xb1d447fc1b111860a75,0x12b16d10a06dd442a41,0x4586d],unpackChunk 24 [0xb4420bb1840c825507c,0xa14400f065139b44289,0x20b4419c706e2d10800,0xb06e442341a81b91112,0xc3cd60750f4445ed131,0x441c832d10671cb4421,0x406e44448806e444288,0xb4451c2a45a4b441ed,0x4530de4511c2a4b44b2,0x34574818510b10d1683,0x18000f],unpackChunk 24 [0xb1c50828040c8255063,0x4280b0800e30650a92c,0x750a02c013c0a7581d,0xe0ab042a4b0c5098556,0x4b0c510e083cc20a25c,0xc1f076083ed7060002a,0x2a4b0c5080542881d83,0x423550a949b0a90676c,0xa92c31423150a92c31],unpackChunk 24 [0xc245083e040c825507c,0xc3245067642a4b0c909,0xf860a92c3141c8a0a92,0x528a0a207f174381fc2,0x42a4b0cb152642a4b0c,0xa91a724b2069c507b6,0x5a46cc314412106214e,0xaa111102a492c706e10,0x6844c40],unpackChunk 24 [0x1842c450840c8255063,0xa251d24b1c4842d9d2c,0xa5d2498880a91697496,0xa0dd17f0dd4c37510c2,0xb61fa2c19de742c4375,0x5b6c1882d9d5d207b0,0xa742d8298a7560a6742,0xa06f70a3fd70a0b470,0xe56ce3d8041cca2207,0xb0832c8ec064b],unpackChunk 8 [0x30f08d05b0c8255063,0x842c19c32c20d60750a,0x1b920c1b8a0c1c]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b65 : List Row := [unpackChunk 24 [0xa11e4c205b0c825507c,0xc1b8b4420060a90b111,0x54e083cd60750f4445e,0x1062142782a4b0c5080,0x690621210b674b06112,0x1e407b0b034f2c20010,0xc29d0b60a6756582e96,0x5c281bdc28ff9c282d1,0x2c2b5b38f6010732888,0xb0833a100a],unpackChunk 24 [0x30f08d0560c8255063,0xc19c32c20d607507b0b,0xa921c1b81a8a1c1c842,0xa11e06a4c77910c1b81,0x8b4401848025010b111,0x54e0960750f4443c41b,0x1062142782a4b0c5080,0xb60621210b674b06112,0x15607507b0b02c20010,0x8106f0b40640014aa],unpackChunk 24 [0x9ec5060042d03209556,0x50a050000ea041041bd,0x642c0042d001970600,0xb1320ea06a08280106f,0x6e0030b6581d42c02a4,0xa9060002a45a41ec70,0x50f4445ec1b8b442006,0x485700694b3243cd607,0x7d5c03ed04fb4db411,0x60ab3a25c18000760ab,0xab041d8bcd807],unpackChunk 24 [0x518c00d0ab043209556,0xc1004d41060077048d4,0x92d02164082b4209a8,0x1a000ae001cc00020e5,0x18f4016e001b4036101,0x824001fc18231818220,0x1cc0081b01060001],unpackChunk 24 [0x1c4106006c043209556,0xc0088d812fb00180008,0x760ae181d820785c1c,0x6468181d823285c1800,0xc1d82b86076086e9707,0x8400b41e7601d824b55,0x1cc63424b608233504d,0x2070041b400ae006dc,0x600],unpackChunk 24 [0x7ec133b070043209556,0x183a3082326041cc008,0xd95c98076571601d838,0x7601d8dd180766a4601,0x92dc2336095cc20762b,0xb8007300c092e424b80,0x1d90a5808e90106d002,0x82e810760ae18],unpackChunk 24 [0xf09706007a043209556,0x7f12838288188607f0b,0x7f57438288bd460a20,0x7f1be18288e9460b2,0xc02fb00180057501a94,0x1285c180006d06204ce,0x53a5081b4bd4107616e,0x6c041800073002001d0,0x98823570730020],unpackChunk 7 [0xb2442301d03209556,0xd1302342081c4106000,0x99]].flatten
def t63 : BT := .nd (blockTree b64) [6,63,1986,233736,375807,860688,1735844,2066299] (blockTree b65)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b66 : List Row := [unpackChunk 24 [0x18000ae002a03209556,0x4c0823410ae00207804,0x60001f092ff2402e24,0x744c08022544c082341,0x10c1130234207108012,0xf70029054ef24f8490,0x800af142b02],unpackChunk 24 [0x2341060002bc3209556,0x4f889009a1130207008,0x1af0020e0046bc017b1,0x23410600000a1442301,0xa844988d6000ff44c08,0xa8c601c023421262401,0xc8c96312402a8441],unpackChunk 24 [0x2ac10ab07d503209556,0x8380106d001082b4100,0xb42881882782e823020,0x2002002cc506d06204b,0x9707a08c08234106001,0x24ab490803e3141fca0,0xa0600110098cf0692e8,0x440048dc0191cd],unpackChunk 24 [0x1d85060011cc3209556,0xf844c08234106000200,0x30226924027e44d0801,0x74802b024d98900ba51,0x330690802e4141fca09,0xf466902aa0692e52502,0x3c42a50002ad7402ac1,0x750f4443c41b8b44200,0x101320ea5d60],unpackChunk 24 [0xd5d0083a860c82550a2,0x41801dc1404c980c047,0xd0f405d00e56020ad0,0xe190073190086405a86,0x6d1901af1900f71900a,0x37218f90cb864121900,0x1800575008dccbc6237,0x206c5c1fd08462fb00,0x401cc64],unpackChunk 24 [0x8610081c460c82550a2,0xc64020ac5d00ae19007,0x5d00f7190085f57403d,0x90081c1741219008d,0x80302412e98408c580e,0xfc2fc25c1e82082e814,0x1fca184bc02ac062181,0x60001fc388607f0fd18,0x0],unpackChunk 24 [0x4bc206d062183209556,0xa969007319008013b68,0x801f66900ae1900801,0x945302a512c7dc1a50,0x82ac281a00e04e07d06,0x9cc60d0820038c507f3,0x47e44cccd6002e1448,0x9011fd1227311f01f4,0x22731808d052004f],unpackChunk 7 [0x9633242018c83209556,0x1869026506913d258d0,0x8006098516506d0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b67 : List Row := [unpackChunk 24 [0x3ec0382ac1f43209556,0x4b001985182f800f000,0x2f324e0ab3a214180e0,0xc00d00e090002882ada,0xbe0010f00800fb04500,0x48640200289a2c01400,0x302402357060010],unpackChunk 24 [0x1fc2fc20a20c82550a2,0xe0145d890806a614a00,0xb110806a71418004401,0xaa095682400609d1304,0xab25aa896a924182825,0x132044c83a8e15ab096,0x3942082b41060077040,0x2b8007300008],unpackChunk 24 [0x6d003dc0383209556,0x81c4107300206c04180,0xb02092d410ae001e020,0x38020700823410f7002,0x810ba08c088c422b708,0xec506d0620418000620,0x2341060002003],unpackChunk 24 [0xf0442303ec3209556,0x8d0418002c007f0bf18,0xf44c83a9a01ab513020,0xa2c047d1493b3181987,0x4010ecc60661fd004c9,0x181982a88f020ad0711,0xc148ec3941c4b001985,0x460660ec23d09e0660e,0x7828cdc4007d2c00661,0x1fc2fc25c1983b0523b,0x0],unpackChunk 24 [0x4bb002f82003209556,0x460a20bc181829005d0,0xa8f906635007f40243b,0x626a00288dc866ae005,0x41982a8dcc184288cbc,0x982d460660aa23c3859,0x60661460660ec23d381,0x84ac60af163181983d4,0x52f386fc006616c1819,0x1650a1],unpackChunk 24 [0x60a15300800c82550a2,0xc02c00a3254c4e24794,0xd46066141cd72660068,0x50ae5c68c024b181983,0xc99802c006612b18198,0x419c224b1819850f75,0x1d85d02fd72c02ef1af,0x172c5d010600be05100,0x243b42f],unpackChunk 24 [0x506d0510bc003209556,0x8106212a5c3b45c4b00,0x4300182a17126e08b4,0x5081b1a6af141442d41,0x41cd72c00660f518198,0xc5a1a3001983d460661,0xa2c00af163182bc5081,0xc006612b181985081e1,0x1984ac6066142b972,0x266],unpackChunk 7 [0x60661420ac0c82550a2,0x7d24b1819850f75c92c,0x174002f8234524217d0]].flatten
def t64 : BT := .nd (blockTree b66) [6,63,1986,233736,1105391,1721376,1735844] (blockTree b67)
def t65 : BT := .nd t63 [6,63,1986,233736,860696,1721376,1735844] t64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b68 : List Row := [unpackChunk 24 [0x704b0058c2343209556,0x4207069208b0670450f,0xe068b001985b060661,0xf5cb002c8bbc6066142,0xc61a8088c41f42c051a,0x2f82305252e81a492,0x616c181985185d004bb,0xd726200b001981b8606,0xa12c19],unpackChunk 24 [0x5082e852d2303209556,0x765c2fc23632c006e00,0x142f810762c620f1b80,0xe250181a42001d0580d,0x88b4d24b18198508068,0x8068e250181a42002c,0x90800a412a34b002bc5,0xc606614201a38940606,0xc81c9008018c901b892,0x1f05],unpackChunk 24 [0xe250080185c882550a2,0xd2901b8b00198508068,0x68e250181a428c20049,0x200cc01b8b002bc5080,0x7f24b08063a06e06614,0x41200668a00611007f0,0x1a42002bc8b8d2d2005,0x4b00198508068e25018,0x4060695090800a11213,0x6614201a389],unpackChunk 24 [0xe44504b080121209556,0x695090a10801262e306,0x2c006614201a3894060,0x18441d07f080387a8d,0x511094105501d5128,0x4624c0828c23570600,0x89c38c1a42002a45282,0x4c39112c2489c4f01a4,0xfb4],unpackChunk 24 [0x614231a2d201d209556,0x87ac1b8b001981b8606,0x14200e148dc51900801,0x85cf101a8d90b005080,0x42e001640fd17c0750b,0x186948d89e560750f44,0x3d11005a83f47e41d57,0x6d5cf4e12790f3581d4,0x12217a1b91791b41b31,0x62792ee2630fd17c0f7,0xf90f717a1795c64e223,0xf2349e43ccbb900fd1,0xe25008019a440080076,0xe6b034b00198508068,0x804450062e73420],unpackChunk 24 [0xc001880194cc82552ed,0x101a404c4005344e304,0xf60bf29d22c1312844,0x12c014004c39807524a,0x610e2304583d0019e07,0x2cd0c2f83cd60f40060,0x66de7400c1746104071,0xc128659e29d00707828,0x7401c17460b478a7401,0x1c129d076181bc1e0a,0x5d076188e81d0a74],unpackChunk 24 [0xa740188e844082550ae,0xdb440619001075185c4,0x44ab1139b44289b442e,0xb4401c2f83cd60750f4,0x6e2d108844c0cb44d1c,0x44306e4521c1b912870,0xd1910b10d16834530d1,0x81d43d11085a8130604,0x600f31ab28e0be0f35,0xe0010a21710f30515d2,0x3ccc00e0b],unpackChunk 8 [0x1941d823844082550a2,0x49141b02a4b0c914200,0x740be1210b6743c42a,0x674b0600be121062142,0xc0be0752660be1210b]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b69 : List Row := [unpackChunk 24 [0x4441ec01964082552ee,0xc5f800b40690160750f,0xf44400e5001075181b,0x3130008e81a43cd6075,0x13e183f42801dc04b,0x801310006e01f4bbcc4,0x2e83c4594c400076001,0x7707b0160750f444,0x310003941ec60ad60c4,0x131000006104c4003e2,0x10001c4184c40006c06,0xe8180c40007f0780603,0x131000d061310001fc6,0x1fc380180c40007006,0x18c40007f3740603100,0xc],unpackChunk 24 [0x18400ba0064082550a2,0x61310002061310001e8,0x40006206130007f0bf0,0x6d061310004bc184c,0xc181001239000a38c40,0xc00aa3801210b67418,0x1310001b06950005fce,0x1e0bbc1310001c4694,0x6e06e8bbc1310006e,0xc40008184030d5c1310,0x1c0695001239000a38,0xf7006ac3803dc13100,0x8c5c00f0374],unpackChunk 24 [0x4e83c123064082550a2,0x1a91b904c400004ec,0x681e0c4061f61b904c4,0x7dc5f8630b3821401ff,0x693020038da04c06200,0x26513a304f41a4c13c0,0x868c400081841310000,0x3e0713000bb0e300b01,0x4e0ab07d1500000a21,0x21ea0ab24038990508e,0x9000d3900003814000a,0x40008e00c1],unpackChunk 24 [0x1fc2fc00a24082550ad,0x900123901ab00a06100,0xec03853002ce3e50053,0x208d04180030b182006,0x90800fb144c0509730,0x30c60c35830b000683c,0xc2c6305185d000be081,0x970bf1a530b18506704,0x5806e01d],unpackChunk 24 [0xc49830b2804082550a2,0xb18c14235a0be306b0,0x3050be30b0f71419c13,0x616330284b381b80142,0x98ecf8c131000013b4f,0x1f732133f078310187d,0x480280381d4d040062,0xd208b002bc5280681ec,0x1848606660a08e102b,0x1a12c314a08006407b],unpackChunk 24 [0xe1a12d208010825507c,0x8207106327a1280fa12,0x1280fa2c1849e829052,0x18c9e84a03e920a527a,0x3560b493902bd114a68,0xfc12613612513c13b1,0x201a08038ad0d16e1f5,0x508039294d2c006614,0x88188201806e2c01420,0xd062049dcce4606d002,0xb11712d2041b4b44006,0x8e0e0ab07d3410c06,0x1ec03b2],unpackChunk 24 [0xe0ab35200e264209556,0x81ec028004ec82008e0,0xec6412190282002881b,0xa2a11710f34120f7101,0x60ac908023838d04012,0x6b2001ec04802820050,0x2067057e403fa014b40,0xa08d141801ec12d205,0x120],unpackChunk 7 [0xa08c141ec234e209556,0x800fb341ec04800e200,0x1200a0]].flatten
def t66 : BT := .nd (blockTree b68) [6,63,1986,260492,375807,883348,1721376] (blockTree b69)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b70 : List Row := [unpackChunk 24 [0x20003520800f0209556,0x5200a0be0853093492d,0xfc006614a5d200a1740,0x225208a06745208b006,0x4f9852d2045281b4507,0x146f8914226a3e74511,0x180044504b48a],unpackChunk 24 [0x82d248544b280209556,0xc0440607d89842289b9,0x985282341b9a005fc04,0x5f9114a1428d260b001,0x4a08c06e0a30fc60b48,0xe25cb001981b860661,0x52850a14982c006606e,0x85882843f182d217e44,0x440c53490010c75c5e],unpackChunk 24 [0xd2800440d717a25507c,0x7911c0790a51c491517,0x106b130614de4cfac30,0xa1020c1c44001115071,0x16d514028a19b002c8,0x1a063001541bd35930,0x40620010750cd0af14a,0x51581d4280b08004],unpackChunk 24 [0x1c410600010c5e89556,0x400b244e90230234208,0x2bc508068e250181a,0x12ad04c4000064058cb,0x700040440c50431d716,0x177101e41e429471241,0x30c1e4111c0bb040228,0x93058f81cc40bd07313,0x18537],unpackChunk 24 [0x40012a00c7161255063,0xa084078100044541e0,0x4c005b54500a18f002a,0x18c028280107306f4d6,0x19100a8001101fc190,0x1a0ab06200168a0011,0xe00110313007606614a,0x42e08b82ac200107906,0x101901d430720420000,0x3e02001],unpackChunk 24 [0xae0020010c5849556,0x823410ae00207804180,0x406069002a1142908c0,0x1fcd2c006614201a389,0x613a31016d08004,0x48006628200106e04c4,0x80011031cc882b01ec0,0x3a31016d0800433500a,0x4c4000061],unpackChunk 24 [0xb040001e473a9255229,0x201620800433411030b,0xc110314d2400431d71,0xc0790a51c491517d280,0x4454d10185378307911,0x19b001f0a1020cd1000,0x2d935930016d514028a,0x4a001c418c005506f4c,0x661a21],unpackChunk 7 [0x2001103125120255063,0x750c1c84c41d430f307,0x581d4280b0800440620,0x51]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b71 : List Row := [unpackChunk 24 [0xc44c0823410c4809556,0x42001c4e250181a4007,0x1801901632c00660ec1,0x30440c71bc2ad078310,0x620a30010750c1b8408,0x7d581d4280b0800440,0x28c20715c19c00a3001,0x2707d3a408c0828cd60,0x381a500a31838c28c01,0xb182bc3b050800710a3,0x28c],unpackChunk 24 [0x30011330c73f2255063,0x8528007128004406411,0x10af0800433419868,0x433b40e1066129282,0xac0a348200106e0a308,0x680a80010c1ad70e40,0x7171076300055743079,0x790c713706b1320010c,0xb01124541b8029e4d41,0x5041a41cc00742844c1,0xa35031310ec1030f912,0x811030680760],unpackChunk 24 [0x2f020447430e4255063,0x5a07208a102a0b30178,0xd1a1b706c606dc1cc00,0xc682e82314449882001,0xa308051d06e06606e08,0xfc5cc2b0630019006e0,0x1d820440c19000435c4,0x251c1ac490004306b5c,0xc1ad73751f70690c71,0x40c55c4fcf90706b124,0x294712417000404],unpackChunk 24 [0x1e4004470713f255063,0x58fc1cc40bd0731330c,0x85300179507a10acd30,0xf002cca08407a1044c1,0x6f4d64c005b54500a18,0xf21418c02828010730,0xa280044064110079001,0x41d4306e06614a01,0x2d],unpackChunk 24 [0x3e0200110313f255063,0x2341060002ac0041f4,0xad5d980ab07a602acc6,0x2ac2002cda0ab2825c2,0x80682ace0691f8181a4,0x1401b82d0b1819850,0x106e04c40000613a302,0x42b01ec04800ab28200,0x8004306e0011031d4d,0x1b800440c73bb0ac0b4,0xc9e0abc2b02ac20010c,0x431],unpackChunk 24 [0x10c2947278255063,0xc00440c75360ac14436,0xe83fc2ac28820010c2b,0x91fc4e56c00431c1ac7,0x6210e0690c727035b27,0xc9b0651396c306b5d72,0x2fc8dc2a01ac4c85c44,0xcd6c30a6707079342c0,0x982f063cd00f64d6c21,0x80790a80680a86c10c1,0x4405c0a],unpackChunk 24 [0x5c00044701ad7255063,0xca07f7030a80c3f01e4,0x4d41c2f14cd06a71d4,0xcf00a3821ca003044,0x5e14064e00a00318028,0x42d0129670a0016c19,0x2800c1d8106f5ca003],unpackChunk 7 [0xe3c06010c1ad7255063,0x820cc10d100101d05e4,0x3]].flatten
def t67 : BT := .nd (blockTree b70) [6,63,2018,233736,860688,1721376,2082683] (blockTree b71)
def t68 : BT := .nd t66 [6,63,1986,1244655,1721376,1735844,1824040] t67
def t69 : BT := .nd t65 [6,63,1986,233736,1721407,1735844,2057776] t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b72 : List Row := [unpackChunk 24 [0x10ca0010c1ad7255063,0xde0600de1ef0c18c479,0xd0e081802c446847930,0x638218200f047901ec1,0xeb1c3f818c004312207,0x790b7701e496c00430,0x40564dd0c1a049430b7,0x790760631110015410b,0xc11030eb3400430eb0,0x280],unpackChunk 24 [0x30740010c3ad72550ad,0x70004044042ddc12406,0x1030b73400514c11051,0x14c1103e8d1702800c1,0x41bc100159d0c1d8005,0xa92c1ec006a0140550,0x39c04c01ef044157286,0xe0860933c10e800],unpackChunk 24 [0x2d053000560d7255063,0x13007bc004506f25304,0x3d14c2041fc3a060e70,0x31c1ac1943fce246240,0x7a0a0030440c534004,0x1251c1ac5c4bac88c5b,0x5f418431c9e47dd60c7,0x10c706b06b0ac34454,0x1c4e490b01392371320,0x9],unpackChunk 24 [0x90010c198706b25507c,0x1702a01e42a01a02a0,0xa80c3f01e45c001011,0x14cd06a71d4ca07f703,0x800c110129e70d41c2f,0x38a1001c43c62840872,0x50193802800cab82ec6,0x78],unpackChunk 24 [0xc28005b0c706b25507c,0x41bd72800c10b404a59,0xe4e3d8041cca0030760,0x2104083304344004545,0x87bc306311e44328407,0xb111a11e4c37818037,0x400f783f01895102060,0x54],unpackChunk 24 [0x40bb0060c706b2550ad,0x4a0030440c198d38226,0x2d10800440c3f85b05f,0x440581d43d110b817b,0x340750a408004388180,0xb570939818004403353,0x4885e86e45e46d06cc5,0x3847dc980bbccd83dc,0xa431c8b53006404882c,0xe1ec3010c3cc4a4e041,0x829400431a01290aa0f,0x41041d43068342e43c,0x2bc3b0207678e0630c2,0x4da006401c4e08608],unpackChunk 24 [0xaf1e30810c2c09556,0x690c726b0ff01a4c019,0xf20a50c6807e4e0010,0x626c1760810c1a0d0b9,0x51540c71e21b513817,0xb9a4c01900681290640,0x2068682e431d2a0ce83,0x41cc0056541d840c712,0x1088c02818c1dca1760,0x604e17501406508f063,0x51005d8119306310007,0x3310947],unpackChunk 8 [0x66000760f21c4889556,0x901634400760cd3824c,0x5770ac0a80b90f24c01,0xa0ac007e011ee0010c7,0x1ed0010c742]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b73 : List Row := [unpackChunk 24 [0x2f420430682a52550a2,0xb004bd000431d2f02b0,0x2703810690c71caac02,0x1a430661a410e5830f9,0x31a00af58337612538,0xd83c8f98d7c3c829450,0xc59c0790010c8c01a01,0xa1641dc11151147830b,0x3820d64c10690734800,0x14c0042d9514028018a,0xc1dca0f13c5d8107322,0x18],unpackChunk 24 [0x42b60010c1a07255063,0x9b063107b841ed1088c,0x2800f1195001d81cce0,0x3c9a0a51401216818c0,0x760a52d201a0af001d8,0x90fa449000430a56600,0xa0a0503143ac294490d,0xc1993280684b8004538,0x9010cd901d800d9b41d,0x1443440f8002],unpackChunk 24 [0x61b30010cd907255063,0xa50107300174323007,0x7907614051506e10c0,0x1e41102dc2ec06040eb,0x3711d0795160730690c,0xe5c0eb1240441700e91,0x1795062104d9347b0c1,0x418843820c44c185300,0x16d514028a0066],unpackChunk 24 [0xf4c00560c3ac7255063,0x6238c0181418c005506,0x14a01a0430099832350,0x31700761ac0af33b0af,0x85d84a0e30004500110,0x440c9e81d810802660,0xaf0b4280041c463c0,0x82dc5881d90142d0613,0x9c1d8b3000560620017,0x2f42ddc1370010690cc,0x4028018a08404407310,0x1],unpackChunk 24 [0x64c005b0b7707255063,0x56742ec280107306f4d,0xa501582ec426d0790,0x50fa001102dcad41fcc,0x418436631255833f312,0x113783079103d02dc49,0x30016d514028018a084,0x7f0bc0a0041cc1bd359,0x1d5e0e3402a1d0440],unpackChunk 24 [0x190c001782dc7255063,0x114a00c01310a00110,0xe106407617608a38c0,0x5f4a0030440504c0043,0xe1076001453044143f0,0x1702800c11010014030,0x3d07a0a0032af04441a,0x321320690c3f0494abc,0x5831b01253],unpackChunk 24 [0x10ef0010c6f47255063,0x3d783bc0050064004f4,0xf459010fa0774c2a801,0x2d4014f9cbc0b0ad503,0x10690c307612e1414c,0x6907f0ba1161600ba0,0xd605006b4558fd01e5d,0x4051e7419001ea44cdc,0x7306e0028590ea0445,0xa006281a820d64c1069,0x10b654500],unpackChunk 7 [0x50ea041bdd0c7255063,0xc3bc42cde8064042605,0x4b20640b5004c02f005,0x37a001]].flatten
def t70 : BT := .nd (blockTree b72) [6,63,18402,30852,233736,877104,1721376] (blockTree b73)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b74 : List Row := [unpackChunk 24 [0x15400560f60c7255063,0x41e400441f40640ef00,0xb8064a516782f01a45e,0x10690610bb00e515781,0xd3c500a006281a820c,0x105741b03056124143e,0xd06c0560657400c1069,0xef00590105d00307401,0x1a933d714e5151],unpackChunk 24 [0x4b850530b51031c9556,0x1a42a1d0010696c188,0x893060b133774ca0b67,0x590f38f60107353a4ca,0x42cd0cb003581f4280,0x9c706e2c1a82202e843,0x3783f4306e2832c1a81,0x6847930de44],unpackChunk 24 [0x41b10010690c7255063,0x81a821cc34a0b1112ac,0x952ac41b1101b8a0c1b,0xa1961e407b07d06a083,0x403812cd0c558019e5c,0xe4158190d083e053405,0x430406e2c1b0006a002,0x41b0184a8c40e2101c8,0xc34a581d41f],unpackChunk 24 [0x406a08c0560c725507c,0x1d01d01a81c82646c8,0xa7502901cd607507d0,0x60a44c42c501906a194,0x4c01530029d06a002a4,0x300042d8190906e1591,0x2a83f85d41b02b410bd,0x405ca001a8218016404,0xbc007f060b8607f060b,0x733e8002b41d02f47,0x81945005d81d940bb0a,0x1a800f11],unpackChunk 24 [0xd04500c0a05031c9556,0xf688d4314e3002f307,0x182c45d40076141a930,0x314591f281a800f10a9,0x44b850530b50ad14e25,0x6130bf0053421401641,0x3a000e7002d420a20bc,0x8057800fd4014212e00,0xe9],unpackChunk 24 [0x11e50934750031c9556,0x414c2d4d14fd4012e2c,0x1414c2d4c14e98012e1,0x71300bc01d07f12912e,0x9424c00284484d16533,0x1b14c50050401ac0051,0x1b933460a84c00ff1ad,0x1410190c101f4051e74,0x62182e8001444c0130,0x2ed],unpackChunk 24 [0x3dc1a823147472550a2,0xa9682bc014a78100188,0x30012c1453181453000,0x1d83c81dc59530b501a,0x44b855c50b50100ec00,0x8800b9602bd314a10d1,0x1dc289306201a0a2001,0x82b41b83a0a045ac038,0xa41985ac00f00664c52,0x60e81819839c6066281,0x7514a341dd22532c106,0xc0],unpackChunk 7 [0x77400c15840c3e49556,0xe90ad043f5607507d4e,0x5830680662ad1a90a03,0x18c41ed001541]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b75 : List Row := [unpackChunk 24 [0xa168501d0c3cc9556,0x710051802540e30fe30,0x5040143dc100188c1,0x3062003fc31a02ae4c5,0xc2e40185bd324d382a1,0x1145d817431311b84,0x1a570810c4dc1a03853,0xc1d81dd35c0181d1740,0x102e980f206908111d0,0xb080056062442055756,0x77045581d42e01ec3c4,0x18c2015082b410600],unpackChunk 24 [0x28450630810c1a09556,0x8006a3140b712624200,0xa4908051d3400a21427,0x30b90f20a81844058c2,0xb90f24cce02e43c8039,0x614c2e43c800610a80,0x2e43c820614c2e43c8d,0x3a4c2e523930b928e4c,0x681770a80f24c00a21,0xc0660a522a4c2003239,0x1807d0811030eb0790a,0xe580f02ed51d0f02350,0x3a43842893080682882,0x176080045c0],unpackChunk 24 [0xb0e40805010e92550ad,0xa41290ab6d30800710a,0xac2b02acfa839020140,0x10c0607a800440c2e03,0xc20011018810750c1dc,0x1b400014560750a02,0x8d418825cc082341060,0x2006681b418813a500,0x1632c00af14201a3894,0x4b45c13a01310000190,0x7a22a08004334108004,0xb42],unpackChunk 24 [0xb408018327a2550ad,0xb82e604c4000064058d,0x1eb16501817704051d0,0xe043013005f81002e58,0x4e81001ec050112d2a,0x140a4163042002e930,0x640182f36504ce0607b,0x651b91b80a80b90f24c,0xb85d82001685d810753,0x20010ec0b44c0041d41,0x450010750cd941a02ac,0xbb0440c2ddc2ad0800,0x4345d80041f43e00044,0x30b70ac0010724c204,0x1d45e420011],unpackChunk 24 [0xa1760800430b72550a2,0xc8a889cce4c05d0fc2a,0xc400e30c6c03f089ccd,0x1746844b400fd006406,0x3c0cbc83f089cce4230,0xa87b01406f44dcaa801,0x3c02043d833530065c2,0x6e4da000181d02f5074,0x693006782f42043d900,0x9c81dc00060b74c2045,0x439838530fd006406f4,0x42b272060082ad30800,0x1d43e81a0598fac0050,0x5dc1c820440774c004,0x201404d0],unpackChunk 24 [0x94c20ad043e89556,0x53060044b800e80039c,0x6c616d01407230908d4,0x82c2066142003b0e075,0x7732d358080046b4306,0x74d3891ea0750014f50,0x40ba0bd08179a301075,0x86841ec2654041cdd58,0x39020015818],unpackChunk 24 [0x7907b42056743255136,0xc5d84c83a81682f01d4,0xb405c20ad045d801325,0x70ba08c082231045941,0xa041b418810a206209,0x3144449890800a11418,0x2281282042301480185,0xe444f090a20800e369,0x1423052d2005003ed13],unpackChunk 7 [0x534b001b8231d0c9556,0xe7000082b4145304407,0x3a000]].flatten
def t71 : BT := .nd (blockTree b74) [6,63,31876,233736,235466,375775,860688,1721376] (blockTree b75)
def t72 : BT := .nd t70 [6,63,30852,233736,260492,376770,860688,1721376] t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b76 : List Row := [unpackChunk 24 [0x10600933010750c9556,0x4b082bc5001f4e24019,0xb4c056787e020016643,0x1841fd3081143e03902,0x620b034f0e4080041a4,0x58407f4c20450bc0fc0,0x1142b41c82642b42301,0x60041fc3a060e701308,0x44e243cc3ec2182dd30,0xad2d8142],unpackChunk 24 [0x106907f4c205b0c9556,0x750a407b6c5edb08d00,0x750a408d0744400bc0,0x91b41b32f10bd4e90bc,0xae0f712207b22522817,0xc8265b30005622d1fb0,0x40bc0a41a008c0746c1,0xd3004f41ec6801c8207,0xb05002ad10ab07d041d,0x2b41c53060077142304,0x13001c82042a83f8230,0x6909c01b2003a000e70,0x1101b080164],unpackChunk 24 [0x2f4f8823459010c9556,0x1a43e93186b45a81ec,0x818300050e524cb92d,0x183118289ad066b3081,0xc06b601ad405790028c,0x578015e800e80039c04,0xe09307304e980060c80,0x601ef047bd1041b420a,0x0],unpackChunk 24 [0xe70130600010c9556,0x71441cc24c206c143a0,0x2424b6442b820782420,0x1c053a6003a000e700d,0xba143a003090e025308,0x6008288188207d4c20,0x1d42001d01dc1b41891,0x2a01d42c8],unpackChunk 24 [0x49c1d5308007c0c9556,0x530800af3423140a434,0x8c614344981d42841d,0xe140382ac5382ac1f45,0xb30723094c20ad14230,0xcc5b4b901d41d81d400,0x15ec61b12e5075408,0xc64000694c20ad1532f,0x19012e19b0e8185dc39,0x1773f5],unpackChunk 24 [0x24039134801832550ad,0xca091309402341f4180,0xf41dc4f01d420038c1d,0x20ec00e0ab077382ac1,0xc00090ad381c900800a,0x453060044b800e80039,0x3c01d400fb07230908d,0x6615806623c082b43b0,0xbe0800772c20],unpackChunk 24 [0x63736131740800c9556,0x580660b5601988f1806,0x660e81819839c60661,0x853009352f041984b86,0x860e80039c02c238795,0xb54522532c19c5384b,0xb09314234d12e445151,0x81b9f0660aa142305b8,0x284b601982a],unpackChunk 8 [0xf33a0fd18441d255229,0xfd185dc598bc802e816,0x16f1ab00a0f70121800,0x3f4622c1eb003f400a2,0x230050d00]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b77 : List Row := [unpackChunk 24 [0x3ed3001c82014749556,0x3a00a840186c42f4230,0x4c002e930065332673,0x5bc2a03f46103d90272,0x2885bd34864c3f4018,0xcc3ed3006104a530fd0,0x9186c40046809982f83,0xc5f1357c17717c0000b,0xf0012c17717c4d2f45d,0x1301ee193002b41c45,0xc031831000d07b31000,0x481ed000a7cc400081e,0x2e43c931e31a54000e4,0x4c4004c6942a0],unpackChunk 24 [0x70a84c39c01902552ed,0x413000ba0e81a51a317,0x1b11a30a84c2e95e869,0x20a91eb4c5f000a91ff,0x50013002888b8fb130a,0x60c142003b0200e0770,0xa080383f02f8c33b30b,0x6614a0801b807b09208,0x485d1114a0774892c20,0x435c81f922f1695cb,0xc81627020440c188180,0x651e22418000430655,0x655c836a4ea341807,0xd0601c194788906],unpackChunk 24 [0xd2400431d7207e550ae,0xc491517d2800c110314,0xb1378307911c0790a51,0x3001061541c041ab4cf,0x9b002bca1020c1c0411,0xbd35930016d514028a1,0xd06614a01a063001541,0xb0800440620010750c],unpackChunk 24 [0x6075081103207e550ad,0x81c0208d04180000145,0x406069002bd13023a30,0x1632c006614201a389,0xc20010c1a0131000019,0x9000430655c81ae2714,0x9fc31c82a433d1c1944,0x47b01c8017b44a34114,0xe00823411af0010cd0,0x6bc0],unpackChunk 24 [0x216908017b0c82a4556,0xc82624800440c70ee1f,0x2ea3470651782430655,0x40c70640605c80ee0fe,0x31c1fdc08110306214,0x10c195720589c3011,0xef8d0601c1947889060,0x29927018431c3b84e4,0xc2bcd082a8501749c1,0x3fc2d4d605d42d42001,0x496850052cd0016c31c,0x16f1693490800430fc3,0x720d9818011031c80ee,0x34110306424198],unpackChunk 24 [0xf140183066205bd5127,0xa50430680663e512b0b,0x7070ee2fe4eb33c33b0,0x3b89a0d0010c7068175,0xc110314d2400431d720,0x1240ac07b5479d22801,0x4702f02a80185102947,0x5238c1d239e0c5f1204,0x1cc11211c4800418419,0x200285948d38a212102,0xc1943e0500a48a181b1,0x120016],unpackChunk 24 [0xc4800560c7203b9507c,0x418c0055481bdc482d9,0x2a850171a808007c0,0xe002a8c6053412c006e,0x38dd242a8500485a06,0x1c43f8a00e6850aa4,0x40010c494d0661e614a,0x4d0aa1405d21030f31a,0x101881d430720010c4c,0x1607507b0b02c2001],unpackChunk 7 [0x10600020010c80ee556,0x81a542400a144c08234,0xb1]].flatten
def t73 : BT := .nd (blockTree b76) [6,63,235466,862162,1721376,1722338,2066299] (blockTree b77)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b78 : List Row := [unpackChunk 24 [0x60aa142003203b950ad,0x6408b82a911572c006,0xd410c71200fc0400620,0x2a83f87b0c0431c2c06,0x400520011030681c3fc,0x140041b8004474307f1,0x11018879c994005e071,0xac0750b807d0f12cc00,0xa83f85d4b06c0010e20,0x3880072002a83f8c382,0x4d38bcc5d41881b05c4,0x7f28c785d4c3571752,0x7417e0760e22970fe,0xfe3000a10710a84c188,0xaa0],unpackChunk 24 [0x3062003fc31c3b953bf,0x9300501c5324d382a1,0xf7040062305c401460,0x1a450fe300181c41005,0x87982a853000710fe38,0x14c16f4c014226506e1,0x18800430f92ae0aa1e7,0xfe3000430f312d0a84c,0x4c18800431a02ae0aa0,0x430680684c934e0a8,0x83f8c00116e7430f408,0x1c82042a83f91382a,0xc081103205f06e05a53,0x1],unpackChunk 24 [0x2d420010c5f08c950ad,0x7c1696820010c1a0284,0x5d21021d20011031c81,0x1d4306e0a12c60aa140,0xb02c200110188284004,0x2840041f5607507b0,0xe8c20a1070602341072,0xa1004981f42841a8c7c,0x84e0690a12c60e35090,0x12c60660aa142001c42,0x83f8284c0010c71b50a,0xa4284188c171072002a,0x8],unpackChunk 24 [0x30f408004306817c556,0x82042a8998c00116e74,0xa42842e82305f93001c,0x30fc6850031c6904b08,0x810c5e0984e07508004,0x10c19572081690600,0x31c4802b0d1c1945e09,0x10c19570e40ff34110,0x340043064241982fc90,0x1944e4d0010c716507f,0x4d06155c1230c71a434,0x1990811030660761131,0x280],unpackChunk 24 [0x808d0418430e4215063,0x81cc00452c19c26440a,0x27b0a12c19c00bd06c0,0x2b000a33401900af27c,0x440c19000435c5985cc,0x9449000430655c1d820,0x19449019573792eb1c1,0x1011031571663e41c,0x7911c0790a51c4905c,0x1665073102f41cc4cc3,0x1e842b34c],unpackChunk 24 [0x14c005e0c7166215063,0xc00b3282101e8411306,0xbd35930016d51402863,0x3c8506300a0a0041cc1,0x8a001101904401e4004,0x10750c1b819852806,0x107d0f80800440640b4,0x8d0418004800ab00],unpackChunk 24 [0x80ab08c0431662150a2,0x82aca0974be082ac1e9,0xa47e060690ab0800b36,0x42c606614201a0ab381,0x87bca18c08005006e0b,0x80041b81310000184e,0x73f60ac07b012002aca,0x2ac20010c1b800440c,0xb0bac00431cab0abc2b,0x753b0ac1443600a51ca,0xc28820010c2bc00440c,0x6c00431c9f07e83fc2a],unpackChunk 7 [0xd28005e0c727c21507c,0x431c1947f0588c11517,0x1396c19575cd98d6c00,0x6c1944e5b165]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b79 : List Row := [unpackChunk 24 [0xb0010c8dc195721507c,0xc299c1c1e4d6c2c04c5,0x18f3403d935b08735b0,0xf6c1a02fdb0430660bc,0x101101702a1b0790b,0xfc29830a80c3f01e45c,0x634e06a0a639d70a381,0x445cd3900a628e2ee0a,0xa3821ca3801ce0],unpackChunk 24 [0x2800cf1030655c8556,0xc291e14064e00a00318,0xb45ca3960a628e0016,0xe076041bde28e007381,0xe39b3980429ca3801c,0x38d0ce00307b074382c,0xe2833819c33820ce303,0xe1a20ce0630de3911c],unpackChunk 24 [0xe0600010c19572150ae,0xe0b10ce68378e4c778,0xf047901ec1d0e0818,0x18c0043138076382182,0x869096c004307e1c3f8,0x42d1739b70e07f0c19,0x1d8e0630ce44004194e,0x440c1f8d0010c1f81e4,0xe07d41d03a0bb0a0030,0x1d8005168111c3418c2,0x8688111a00290107f0c,0x1a001a],unpackChunk 24 [0x268f043b011035c8556,0xb414b34005b06238218,0x6a1a2001681bc96810,0x62403d1682043b00680,0x400431c1945943fce24,0x6506526211b0c71a43,0x1103071341ac4e4d0c7,0x6222316c2ec2800c73c,0xb02643472371781cf0,0x247139349],unpackChunk 24 [0x90010c198706521507c,0x2a090790bf241a02fc,0xc3f01e45c001011017,0x611d70a101fc29830a8,0xa62842ee0a634406a0a,0x1c40445c406170d1100,0x400710f18a1021ca100,0xa0032ae0b914606128,0x1e14064e0],unpackChunk 24 [0xa10005b0c70652150ae,0x1c4042d1728458298,0x284007101d8106f78a1,0x25440b010e6c46010a7,0x20c430310d0c400306,0xde1111c42831019c31,0x77840601c41a20c4063,0x818040b10c46837844c,0x151003de0fc0625440],unpackChunk 24 [0x2e450060c7065215127,0xcf0440c1a02bce08990,0xa473c1885b04b8a0031,0x910020824404406a0c4,0x6212a101f43d573e628,0x1011100bd0722160fc0,0x3d573e6289100205989,0x81c960fc06212a101f4,0xa41b8b442001102cc59,0x1c81f960750f4442e09,0xcf0755cf36106001100,0xf960750f444016a2141,0x23c2dc1d5718d841c81,0x67581d43d11005a8816,0xf41d4290200113c07e2,0x24ec060011001ac1a04,0x7a1b91791b41b316d5c,0x2141cf06b0680f71221,0x5e85e5700f4ed07207e,0x81f885073c1ac1a03dc,0x1c],unpackChunk 7 [0xa1795c01830652154ee,0x588f0b706b1f80f717,0x6901380b022b07e2672,0xd064001cc5601f872f0,0xa8146101d010750c198,0xe0630c204116f0]].flatten
def t74 : BT := .nd (blockTree b78) [6,1986,14468,14527,16326,233736,860688,1721376] (blockTree b79)
def t75 : BT := .nd t73 [6,1087,1986,233736,1236463,1721376,1735844] t74
def t76 : BT := .nd t72 [6,63,233736,361307,860688,1721407,2095165] t75
def t77 : BT := .nd t69 [6,63,14468,16326,233736,860688,1721376,1736678] t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b80 : List Row := [unpackChunk 24 [0x31401830660b0215127,0x800a207408006310191,0x900183c9a08e0419136,0x10cd4c539f4da4038c1,0xaf0644c50060fd16d08,0x6626c12d0136801900,0x31c4e01a03b82fc0190,0x85d810730016d507610,0x3c18c417500a0630772,0x5d81193063100076042,0x1d83c9100],unpackChunk 24 [0x4680183c871382150ad,0x901634400760cd38206,0x2f70680bb0f80b16801,0x1913140181d02043066,0x690488800431d5f42b0,0x13e0810c19878838402,0x2a41ec1903b85006074,0x10c74bf0ac064144f8,0x12212d07300ba571e10,0x181d0fb8fb42043066,0x420430662a50e13d314,0xb02b01913140181d02f,0xaac02b004bd000431d0,0xed0661253816c332b1c,0x941101902f5b701e432,0x2ec50a50010740bb142,0x0],unpackChunk 24 [0xe0011230c198721507c,0x4e001f19381dc110194,0x16c1943e050a53c18,0x606514028018a3820ce,0x760429ce22070e0010b,0x64e06307764e0f16ce1,0x3387843385d4338ad80,0xc1d0e09b3818c338888,0x8c00760650f81429403,0x7818c02800f1195381,0x3e02942fc],unpackChunk 24 [0xf001d83c81987215127,0x5260294b28069f0640a,0x1a0010c1f82941d829,0xa40432ed07606668a,0xa407314d286cc434028,0x1f8018101f81e41d800,0x9cc7ac1b8b04407e0e9,0x69044701f88b41001f8,0x62104d9334d9c30ba0,0xe08311334185c001795,0x2866c050a06210],unpackChunk 24 [0x2806040c1f87215063,0x5506f4dc59c0016d514,0xf0e0c4c02b007818c00,0x6d831300ac1710c4c02,0x2a17e1b60c4c02f05c4,0xe00160416f0430001,0xe0c000e04300f801840,0x90002381b4030e0c034,0x28184300bd4e0c00623,0x1885c43002a8e0c007f,0x1e500a0f704300],unpackChunk 24 [0xe0400aa601f87215229,0x2ec6e4106d0000b917,0x710402241772780500,0x18430aa0f70c2bc5280,0xc7981d86b02bc5285bc,0xd02280041c463c00440,0x1817e1500b4184c02,0xc9e014000bb1b9048e0,0x4406434b34005b701f,0x60016c31f007600145a,0x13d043bc00432f607,0xb0013d0740ef0014019,0x42cd0011230c1fdf683,0x6e30d642e8],unpackChunk 24 [0x3e0535b0610c7215063,0xc1a868815de35b102f0,0x1cb34005b06206a68f5,0xe06a08730d28b06a067,0x67081a86c4406e28306,0x34054b34018194b06a0,0xb340042d81884845f45,0x6a6803da06a1a200168,0x14d0e5071223001d850,0x20bc61a0bf0051a20ec,0x2a938055c2d420a],unpackChunk 8 [0x6e34007c1721c8556,0x407f0763ef1400a433,0xb40aa002901c406029,0xd0aa0f70af0b414a783,0xf207768500484d0b433,0x760]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b81 : List Row := [unpackChunk 24 [0x10a26818806072150a2,0x4bac3941b810c04ac17,0xac00f0066281a4199a1,0x2bc3b06066281a4198b,0x1d4528d07748968b04,0x8007b00107e1302673,0x80e134007c0c4941a01,0x1982b0bd0a00107f3e,0x8c41e100154005b0c1a,0x5402947ac0183239341,0x5e2af1411100640af08,0x5c204313706e2af1400,0x4402f41902805006074,0x480598504],unpackChunk 24 [0x55c0050137066215136,0x4e5c218b103bc77c598,0x60281a5c0181d059851,0x614501e16614e7df13d,0x10bd7c50010f607116,0x1415a84a9f4da2a10,0x615756b2f11660b2157,0xf11661c55c6f4bc4216,0x101fc30767c815756c2,0x80810f2071280199081,0x6cc1908140181d0fc1,0xb50ef0010a924405b4,0xb101881b840631c1b84,0x7400c517818e74205],unpackChunk 24 [0x57460b41030662150ad,0x9e74018290195108154,0x4406510028991512b11,0x1b8b08005b0b114b191,0x3b26833e581d42e05ec,0x690612681560750061,0x642f0152cc4c050b4,0x6007704506420557013,0x8c20150f612b08395e0,0x706912b08007c685c01,0xac4668b0029052f512,0xd03c41ec4ac513e7c50,0x4ac50777c5583],unpackChunk 24 [0x31400e5183066215127,0x631852c6142fc05c3d8,0xc45002ec1f452cc5c50,0x2881c44ada002884f81,0x7216368b19a07f0bf00,0xfc1b83d88a850bf0061,0x2163233186b06280181,0xcee45bc3e050640060f,0xe02c4611016306d1559,0x50f70bb0f800e682ec3,0xbb0f80b1680184e9914,0xbf306682ec3e000610,0xb06428e682ec3e02061,0x5a006a44e9a0bb48e0b,0x3d82ec2c],unpackChunk 24 [0x70bf002a50066215229,0xc1c44802ec57c4f46e4,0xc5a002884e9f145002e,0x201a15200e68ac03e02,0x61141b83dc5086b0515,0xa43d88b89a03d8b0f71,0xa21b10b113e0bf002,0x1a1400c3cc1a0516128,0x32390fc0010c4c43f,0x1f81e42b01982948a82,0x8201806e0184420440c,0x38200107e0e91b50a26,0x2adb6820010af0b40e4,0x7a800440c2e01f82b0,0x80062044b4f8c10c06,0x750c1c81],unpackChunk 24 [0xb2c200110307e21507c,0x145607506227d0f517,0x4c082341060001b400,0x4141b418812f5001882,0x89165601a50181a4201,0x1901632c00af14201a3,0x445c42018481310000,0xc2d020010c79838410c,0x4000064058d00b41838,0xf04301a0180b82ae04c,0x42002e8112d4e],unpackChunk 24 [0x2c5a0064018332154f0,0x41d46e43849e02ec3e0,0xb82ac20010ec0b46800,0x31f0068001072044703,0x520010ccd01a020038c,0x502f61372aa08013c1,0x6662f26801970ec1ec,0xe416d001404a9f4c505,0x182dda0817c59850,0x82ac20010e61b80a0,0x7f0c2b020010fa0fc06,0xa050ae0011420a40440,0x394145a044075342002,0xec00008],unpackChunk 7 [0x8c09a3410750c8556,0x82bc5001f4e24019106,0xb0]].flatten
def t78 : BT := .nd (blockTree b80) [6,1986,30852,375775,1824040,2057776,2097088] (blockTree b81)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b82 : List Row := [unpackChunk 24 [0x3e023416c1843215063,0xad08d05b101fda08114,0x81143902b419c206a0,0xb0860b76818010ec01a,0xc2b4b6050913890f30f,0x67081a9b08d0016c1f,0x20780bc1a008d78391b,0x756800a407b6c68019c,0x2ad10ab07d041dd60,0x3941c420ad441801dd1,0x6c19c25c3b04a4234],unpackChunk 24 [0xec01a0839410c8556,0xb7192b02005378006c4,0x138000a1060d060a26,0xe09a073043b006806b8,0x601a2046891041b420a,0x68206c143b006818010,0x2b82078242071441cc2,0x8d44],unpackChunk 24 [0x90e025a081c010c8556,0xec00c252e494b8252dc,0xa2062081f5a082e850,0x7407706d062441802,0x7c0750a80750b207508,0xa10750af0751270750,0xb3072314072126075,0x460f040aa85b41d81d4,0x4039],unpackChunk 24 [0x2610685a801832150a2,0x4b5d06925c4ac3b0640,0x25008d07d681801145b,0xc0750800e307728244c,0x82ac1dce0ab07d07713,0x94e072402002883b003,0x23516818010ec000243,0xec0f0075003ec1c8c24,0x23d081f4198523b0e50,0x66],unpackChunk 24 [0x20666850839432150a2,0x66148ec1f4dc400722c,0x6623d605d020be0910,0xa5315c2bc3b06066158,0x8968b067143b002c239,0x303b028cb60508d0774,0x384b081981b98066142,0x1d06833f080602901fc,0x310000194d0d95a0805,0x9982f83cc3ec4413c41,0x4680],unpackChunk 24 [0x5e006800e5190215136,0x341ecc400004c0c40,0x29f31000207b00c60c4,0x2c5a16d1a540049f400,0xa504c400686942ec3e0,0x888b83d84ac2c5a0ec1,0x3b0200e07705001a002,0x85b4516f30b60c14200,0xe0fc0be31a2c5bc50,0x5282006e01ec2482282,0x74445281dd224b08198,0x172d21],unpackChunk 24 [0x5853c9a08004317a556,0x10c1a0108000107e1c,0x440c19871201696820,0xd001101881843072380,0x6718005107507d0a02c,0x18934007c14c34106a0,0x1a06883b05340071389,0x10c1984b4d0010c494,0xa82fc0184e83d84ac20,0x4a4234004312d0f60c8,0x756806c19c25d1003b0,0x671828cd0010c71bc1,0x2f508004306612d06a,0x36],unpackChunk 7 [0xc26908d0010c6f150ad,0xcfc85d5a01b0670970e,0x844a4a3571293400431,0x31c3904b06884a40047,0x34178]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b83 : List Row := [unpackChunk 24 [0xe3000448c31c391507c,0xf63f10a03410610bb06,0x340041a4188d0440bb2,0x72b136117506c044d4b,0x438860ec12935f3001b,0xc4d88988d001d03884a,0x32b13622620ff1614ca,0x3b053802f630d501c5,0xa44a428c284c3460bd0,0x2a8688530d071129381,0x7f2f60ec1ac1a206e18,0x2242b21b73400430f91,0x1a01982b0c945d8c013,0xa118c0060c4a400440c,0x1c00a916f06d0],unpackChunk 24 [0xf00f006741983915229,0x242b21b73400431a017,0x27b0720670010c4b532,0x1383b04a4230d07127c,0xf20a308d506c43b04a5,0xb800440c713f1662713,0x20010c3842ac20010c1,0xf200141d3f64f30ab4c,0xada08004313f1751662,0x10c706b0655c9a02,0x2e29c00770110368d06,0x440c1b888c5b03a1c1,0x1ac1a02d40041f42d53,0xc11030fc00145a0440c,0xc706b0651750010724,0x1895104b8a1001c4044,0x3f0],unpackChunk 24 [0x2e170440c1ac19553e7,0x110b80059085073c1d4,0xb574f407207e581d43d,0x4885e86e45e46d06cc5,0x81f885073c1ac1a03dc,0xc829411030681c6d41c,0x2e43c82940041d02e43,0x80041f41a930440c1b8,0x9411030661c1acbcc1a,0x3e02940041d02ec3e02,0xba00051681103342ec,0xec1290810c1a04e02c,0x1970aa0fe0661224f5,0xc29411030680661b54c,0x7c1902940041d04805b,0x67df001d970807018c3,0x431290640a539f06468,0xdd30817c1904f878c00,0x64140182],unpackChunk 24 [0x516d0010c1a02c15127,0xe226c2af68205f0640a,0x6d13e0a50430680661,0x2fc018306806612d06c,0x411031c4884e04b01b4,0x4c66000760418c40010,0x30681c2b110010cd382,0xcd7c3b000767818c004,0x88bcd3001d851750010,0xfcc294e0010c1983e47,0xbf0646860c1a0198f94,0x630010c19871221690,0x335f4c2a8e001d81e0e,0x662676800761488c004,0x4f60680a80a54c01830,0x1a0198a953dc3b8542a,0x7c1902948e410c],unpackChunk 24 [0x71690010c74bc42c556,0x8069c0630010c1a0198,0x440c3ac1f82b029452,0x45c0cfc10c0607a80,0x40605dc1014747ac108,0x4c017e0400b9607ac59,0x30010c6f4bd81a010c0,0x810691030684c7b100e,0x1780e4340041a5b07f6,0x10726800450e40b6069,0xfe4e031e57934014590,0xec1292b930d0710aa0,0xf27212e1516930b500d,0x41a0fd0cfc00b90a407,0x68c0147],unpackChunk 24 [0xabc199a4c52801d50a2,0x29570010c4dc1a0198,0xc831f97da5d01307c19,0x29410b411a0640a5603,0x5a0a50b1185c5100154,0x42d01f4185a0a50018,0xcf0cec2941dc10fd0a5,0x5f001d84e829418c05c,0x941b09f85dc4801a029,0x610c2c4295a186e42,0x84ada0a508184368294,0xa52ce0a57c538368a3,0xe004ec4e82c5a283dda,0xa5682886e432f73f527,0xa47a9a3c6747ac30b10,0x2c44f82fc2],unpackChunk 24 [0x2c5a006401a019952ed,0xea1c2fc2a45dc3d84ac,0x94214017e0b10a568e1,0x295a001401835267642,0xc7e531bd1371e6082c4,0xf5074bd1f2f80a50f60,0xa0bd0f6407e5f166142,0x6f49c9f1530010717d,0x6860f60cb9931660014,0x406e682c42a46106c48,0x9a5000a9186c452c019,0x68057c16f68b18d8c51,0x54cb01a51a4bd1770b1,0x46c430b113e6878c694,0x19d07f2e61da002882a,0x68841d4f8200],unpackChunk 7 [0x76880060f6401995229,0xb16930061630b168e17,0xe458451401eb0bb0f80,0x2c4295a16d0060c1a13,0x2e43c936801902670c,0x20010c3ac1f84b02a]].flatten
def t79 : BT := .nd (blockTree b82) [6,2047,30852,233736,374813,860688,1721407,1722338] (blockTree b83)
def t80 : BT := .nd t78 [6,1986,233736,374813,860688,1735844,2097088] t79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b84 : List Row := [unpackChunk 24 [0x3ac4b1308004307e556,0x431b01f012c6820010c,0x33426126a7431e60800,0x43e84b1d0c3d032f2,0x43f023017432e769308,0x43d020440ee4c0041d,0x10ec0000750e50750ad,0x41c93060443a026839c,0x16d002a46272301d423,0xb385d9069308006e694,0xb24198508022],unpackChunk 24 [0x3e800fd680190755229,0x4c018d9530fd0f641,0xc75c824da191a604c4,0x901d0440d513a069001,0x29471ad12e0a42b007,0xac1842ade0c68047068,0x2e01e40184acd09d102,0xc2ad60ab0016c3e4500,0x750c19018c0043e41b,0x4b869d20800441a1001,0x60100041cc1941bc],unpackChunk 24 [0x1d8200e0c824da19063,0x820010c80ac4c20010c,0x11031c3f891b43e86,0x10c2c42a8501912f060,0x10c716f13317570200,0x10c6e03f931750600,0x30010c75c83e90a1702,0xc180110306513a0690b,0x1f006016b0790600019,0x47068029471ad12e0a4,0x180184380181e0c8bc,0x12f06006c7418049038,0x206706006c741800044,0x791859800740b834180,0x1400b80],unpackChunk 24 [0x16c31c8246d191a8,0xc1801bc38018160e006,0x14a0029018018c0044b,0x11030f92300660b3,0x800441a9701d430ba06,0x941bc4b83a1c16749c0,0x1803701cc37000429c1,0x41a9c0730dc081b1970,0x1d01cdc31b1b77023,0x406614200194e4d019c,0x6704c40070019013c2c,0x430b30600440c70e43,0x6dc285c080],unpackChunk 24 [0x77015840c7246d1907c,0xc4b950e8713ede70006,0xccbe5c0ad04bd41941b,0x54c20010c1fc6a42801,0xc18dc0010c70ee17f0b,0x8c20010c39080ff0a84,0x41ba0b56820010c1fc2,0x242b21b770d0010c70e,0xc75c82428d3f0c1132,0x110306513a0690b3001,0x6016b0790600019c180,0x8029471ad12e0a41f00,0x184380181e0c8bc4706,0x60071741806b0380180,0x6007174180004412f0,0xb20b8341802067],unpackChunk 24 [0x90061031c82428d91a8,0x180005b12f1400b807,0x12f06006f0e00605838,0x2cc52800a4060063001,0x6a5c0010750c1882bc,0x12e0e87059d27020011,0xc0600dc0010a706506f,0x7370c6dc35b70207165,0x800653934067000b20,0xc40000640388b102bc5,0x620600440c717a36704,0x4c20010c1fdc0800430,0xb5],unpackChunk 24 [0x2d5a0800432028d907c,0x818000440c7209549cc,0x2090a62f67020010c18,0x1c011035400431d7,0x4da029471ad12e2392b,0xb32280a51bd0e7101e,0x30cda4111c3ea04012e,0xeb1bd0e70b30600e613,0xf439c2cc18039840bd3,0xa809a81842ac1788c46,0x3981e028c6f4180398,0x78070001103e46f418,0x2e060fa002a02e02070,0x16c3e4500],unpackChunk 8 [0xb0015831c824299913f,0xc180398280136a06f0a,0x7f1a9063002e06f439,0xe640dac6f439c0044,0x8004436c1bd0e70b306,0xe81bd0e70b30600e62,0x3f60ab0e7060062001]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b85 : List Row := [unpackChunk 24 [0x440c4c0824299913f,0xab0e7060080041e4398,0xb30600010b81bb0b40,0x42320750c1e4108012e,0x107312e23923308004,0xb84081e0a060102b840,0x67000a807330f08d282,0xcb10198508006539340,0xb40e7060080041fc2c,0xc0e70b30607039902b1,0x80046f01310000181e0,0x660e70b306070398a0,0x40e70b306070399206f,0xb3060703981ed],unpackChunk 24 [0x440c716124299913f,0xc20010c1d820010c190,0xb306000107e1c836d4,0x200107f0c1fc108012e,0x4da49cda080041905a8,0x430620600011031c82,0x11031c824ef09cdc080,0xc2cc180399036b06000,0x2b17020010c1886f439,0x1e0c0e70b3060703990,0xc82599d3f4131000018,0xe472093af4fe0430a51,0x30620600440cdb81001,0x750c8253e05a5c08004,0x4f92f608005522b0010,0x6dcaa53fc005e0c7209,0x690c75c824fb040c720,0xe40745e0110306513a0,0x1],unpackChunk 24 [0x29000435c824aa590be,0x4317211c1c6f47e84b8,0x1400b807900612b3427,0x6f0ab582ac005b0f9,0xfa12e1fa48200110323,0x9081ec00107306506f1,0x16c40c707f0011031c3,0xc1941bd53ed780745e0,0xcc11031c80fe246dc9c,0x34c18000431c4e43f82,0xb30010c75c83e906034,0x9c180110306513a0690,0x41f006016b079060001,0x29471ad12e0a],unpackChunk 24 [0xf00111c1c8246dd913f,0x5d0600610e006078322,0x80d74180004412f0603,0x6001f02e0d0600819c1,0x16c4bc5002e01e4616,0x801bc38018160e00600,0xa0029018018c0044bc1,0x11031252300661a214,0x17c0018030f317c0600,0x2702001106a40701d43,0xa706506f12e0e87059d,0x6dc08d65c0600dc0010,0x70c],unpackChunk 24 [0xc08007c0c8246dd9063,0x660ec14200290e4d019,0xe0c40670019013c2c40,0x18818011031c480d9c1,0x5308004307f7020010c,0x1623400431c4e42b02d,0x83ec0018000431c80ee,0x610c2e890601030661c,0xa069d23400441a13f70,0xa1019c300107306f543,0x930bb19c34007c54c34,0x941fc6883b053400a43,0x4306613370d0010c4,0x3d84adc08],unpackChunk 24 [0x2fc0183066206dd92ee,0x10c3f81c03d8322a14,0x670994440ec12908d0,0x431c4803fc2d5a0cb,0xfb933400431c2b1c34,0x1750600010c70fe24ec,0x40e00607831c82b22ab,0x1c31b7020010c188180,0x2ad30d28d0010c7202b,0x72092e62730010c70e4,0x4d0600819c18000440c,0x106a428dc0010750c2c,0xf12e0e87059d2702001,0x672028dc0010e406506,0x70207106a3643f827f0,0xa370d06c0a3],unpackChunk 24 [0x77023010c824b99907c,0x100a31829828c01270a,0xaf0ec1420029028ce7,0xc0800431bc0fe0a32c3,0xa30b54c20010c3f828d,0x9c30a33400431c80ff0,0xbd5c080043066133101,0x43b09a4d0010c7e0d80,0x4332680b56832c19c26,0x2b5480d95c080043209,0xc1803980044cc31c825,0x36c060103806f439c2c,0xd0e70b30600e6280044,0xc18819868852800a41b,0xe62820011fb7020010,0x3fc1984a439c2cc181c,0x590fd104a4d0010c720,0x4a4a3],unpackChunk 7 [0x280041fc7212b590ae,0x6884a4d0011b32f406,0xa37020010c8251a89a,0x2cc181c0e64820011bc,0x31c8254f4bd828c39c,0xa61ad0800430620011,0x6b4d98e]].flatten
def t81 : BT := .nd (blockTree b84) [7,8,63,1986,30852,1721376,1824040,2057776] (blockTree b85)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b86 : List Row := [unpackChunk 24 [0x36820010c8249c5907c,0x800431c5e05fc8ac180,0xc5a44004312a0830b16,0xa0010c70b0206e820c2,0x910010c4e08e9f0644d,0x4398712a3677c19136,0x10440c1c420680b1680,0x81941bc29d5003a9a0b,0x77042a43c517590616,0x20c2c5a0f10f612b680,0x808368cd4808368020,0xd84ada102501b01b5a3,0xe6840601c3681f0a203,0x860b9687014782c5a28,0xc5a381ec1c03d830b16,0x43984a9908501e0c2,0x81a02c5a44],unpackChunk 24 [0x1691001103209c590be,0x1dc11fc682c4281906,0xb420da003a43d84ada0,0xc06d68c06d08368cd41,0x141cf6960625c21fd06,0x281b43d84ada0a94542,0x1c20c2c5a0f10720da,0xc1ac1a02d971fe69d06,0xc5a44a781c81f885073,0x2c5a18585a1c0502dc2,0x2dc30b168e1300f60c,0x20005d0c712d641ac50,0x4b420c2c5a4c004389a,0xd100112a68844005d0c,0x1c8252b8bd820c2c5a4,0xd0a3080043062001103,0x731ee2fa002b410c713,0x1a90a00],unpackChunk 24 [0x4f93080043252b990ae,0x428cd0010c7206b828c,0x4cd0010c71ae4c3b04a,0x82493e82fa0ec1290a3,0x440d513a0690010c75c,0x1fa12e0a42b307901d0,0xe0c68047068029471ad,0x84acd09d102ac1842ad,0x16c3e45002e01e401,0x18c0043e41bc2ad60ab,0x41d4306406614a00194,0x12e1fa4820011068400,0x107306506f1fa],unpackChunk 24 [0xd281800043209259063,0x934000060e40a131b08,0x40388b1019850800653,0x308004307604c406006,0x439000431d7208bd485,0x19db0440c1944e81a,0xd0bc0a413f6c5ac1e5b,0xde0c8bc47068029471a,0x844bdb07075b1ab0e06,0x76c1c1d6c40e06c0041,0x46166002bc2e0d6c206,0x1e],unpackChunk 24 [0xf1401031c822f25913f,0x6f0e06d60e06c005b12,0x2800a46c18c0044bdb0,0xe0010750c1881983905,0x743859d2382001106a4,0xce0010a706506f0bc0,0xc6ce0706ce08d64e060,0x653934067000af07338,0x640388b1019850800,0x1a9308004307f04c400,0x626c00440c720da89d0,0xc7212bc9d0e0800430,0x6c0044],unpackChunk 24 [0xc3820010c84af25907c,0x430640011031c81f91e,0x10c75c81ae1ec0800,0x1c02c82c02b811030a9,0xb20b00ae0bc0bd1ed00,0xbc47068029471ad0f00,0x2f4bdc391b06a1330cf,0xc5cc1788c45a1b06a10,0xc040ab0610ab6c1a89f,0xb0f91400b80060b8081,0x12f706f0ab582ac005,0xd018c00b81686c1a828,0xe46c1a8004440a],unpackChunk 24 [0xb0011331c81ae2591b6,0x800442b40c2c82c02b9,0xc02b82f459cbedb06a2,0x2c02b80044f81842c82,0x428500b20ae4880c2c8,0x2b30e006d0c2c82c0a3,0x7947bcbd0c06d1e51ef,0x940e91e50b2005ec390,0x142c82b861260c4b46f,0xa003a030b00ae383a43,0xec0b10660b20b00ae14,0x750c2c47bc2c0a0011,0x70800442320b20ae001,0x200b20b00ae0bc0bd16,0xc06bc70b20b00ae0011,0xa0f00b20ae060203c02,0xc3c0381b0b20b008d06,0x12d1be08c06a0f01af0],unpackChunk 7 [0x208017b0c81ae25907c,0x860a61c4b46f940e90b,0xe80b00ae382982c82b,0xb1c1982c82c02b85080,0x81a82001406f02c82b8,0xc0b20ae0e43]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b87 : List Row := [unpackChunk 24 [0x1a8a0800481ae2591ff,0x6f0660b20b00ae1686c,0xb40b20ae1686c1a920,0x2c82c02b85a1b06a07b,0x471330c2c82b9128284,0x2801280c2c02b8a0140,0x316c2b40c4b46f85a13,0xa9502c02b8390201404,0xb09d0ad04b46f930800,0xa0010e86c00440c7211,0x800430e62a00c4b42b8,0x214f87b02dc4b42b8e0,0xae280043a000440c7,0x2b820010c2cc30b20b,0x440c720a907b02c82c,0x10c18830ae280042900,0x440c720dac9d02b8200,0xe80e46c1a903f06c00,0xe4880c2c82c02b8a001,0xae3820010c39900b20a,0xe4381a902b10b20b00,0x104c000181e0c0b20ae,0x13],unpackChunk 24 [0x430a51c866825913f,0x85002d440c7214fcfc4,0x800430e61a80b00ae0,0x84fa1af1a80b20b00ae,0xa41230b72a10010750c,0x213ec7b048c2dc20010,0x70fe1f25220010610c7,0x81a431d72148c4bc40c,0x1230b726b0440c2a44e,0x71ae0bc0a41a207901d,0x9d0c5c847071bd1230b,0xcc5002e01e40184acd0,0xb582ac005b0f92fc648,0xc8c0bf0214006a06f0a,0xbc6b82f088120800440,0x48c2dc1941],unpackChunk 24 [0x2dc20010c81f22590ae,0x7f0011031c3906c048c,0x3f2780749ac15840c70,0x7219a43fc1941bc2f15,0x6a3f1524001c010440c,0xc75c80fe3f31031c86,0x36c110306513a0690e4,0x4fdb1ed12f0796c00a,0xc029471ad127582f029,0x470db8206c0aa008141,0x6712f25b7833ef12f04,0xbdb00106136f12f24c0,0x20a3301c04bdb105cc4,0x4bc4e892828c4bcd6c],unpackChunk 24 [0xa11031c80fe2591a8,0x400b812f07918be04bc,0xcc4bdb0016cdbd92751,0xf12f6c1bc5cc4bdb585,0x6001f0285b06300112,0xb01b88082a85001a8c4,0xb08535930b0c2dc8e01,0x85004841941b840aa31,0x902142a900e909d702a,0x614a0029030fe280382,0x101800431250b30661e,0x140644bdb1030f33f43,0x6380041d430b10aa],unpackChunk 24 [0xe0800440c80fe2591a6,0x6506f582f01d0e22048,0x8d64e0600ce0010a70,0xc1d47000a107338c6ce,0x660aa14200290e4d219,0x4038820aa44506a2c40,0x31c480ad410018ce006,0xc0431c2c05b0c40604,0x681c9d81cc2a83f87b,0x2945001a84bdb001103,0x190a600111d0c8c01e8,0xe479c994005e0a90850,0x507416748c00110684f,0x81b00043a049c1bc29d,0xaa0fe1754],unpackChunk 24 [0x3f8c0010c70fe2590ae,0xc1b01843884072102a8,0x6a17530d64bcc5d418,0x407f0e22990fe07c28c,0xa10a40a84c18c007407,0x1a540a60aa0fe3000,0x14e040063301840143,0x9c0b9143f8c0060a904,0xc7982a853000a40fe3,0x714c7824c314f26506e,0xc18c00430f91290aa1e,0xf8e3000430f31330a84,0x83820010c1a01fc2a83,0x874317],unpackChunk 24 [0x3f823000430fe2590ae,0xc1c82282a83f911c2a8,0x610c7204e4fd41a930,0x1a84bdb105cc4bdb001,0x879c890d06d0879c500,0xdce341b0e0800430620,0x30731400431c2c04f46,0x9f0644c526b2777c191,0xa7541d018431d4941e,0x2a0111e48d7449c1952,0x5206f0a7541d000ed4c,0xd02a09d5235d4c49c19,0x30690070a84c18c0041,0x130693474d206906c21,0x134840884c79c994c2],unpackChunk 7 [0x1f0a0010c71392590be,0xc1b0185307c0fd1d348,0x30d6530693470a84c18,0x4d22874d2102213]].flatten
def t82 : BT := .nd (blockTree b86) [7,63,256,1986,260492,883348,1721376] (blockTree b87)
def t83 : BT := .nd t81 [7,59,63,1986,30852,233736,375775,860688,1721376] t82
def t84 : BT := .nd t80 [6,65599,233736,235466,860688,1721376,1735844] t83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b88 : List Row := [unpackChunk 24 [0x18c00ff0c7139259127,0xc0181e130693470a84c,0x1530693540700a84c18,0x5533430a84c039e0b9,0xc8918341ec560280534,0x4c18ce0010c6804a8cb,0x4307f4c1a4e3480a8,0x7d5c20e54c944724234,0xa130624418560620ba0,0xfe960ba07d5c2346a82,0x440c70e4205bc7b06b4,0x1031d49800c70b00bc0,0x1e011241630e20a413f,0x5ac4bdb0019c2f83cc,0x930731018d20c4060,0x242e83],unpackChunk 24 [0x1f0a0431c816f2591b6,0x1b4c006a1917630600,0x6d310180182a901805,0x18820aa14006a40600e,0x820010c189b0010c4c4,0xc71201333101804543,0x5031c390fd8c406001,0x930430681cfd901828c,0x30601d0c9e068c5dc1e,0x3202a83f8c0010a4176,0x11031c80ee27431001,0xc19020aa14006a12f0,0xa0fe3000431c4cc2001,0x11031c81b83f52ab0a,0x6a12f35b0828c4bdb0,0x30b130284b1c20aa140,0xa1380041d4],unpackChunk 24 [0xe0800440c81b82591a6,0x6506f582f01d0e22048,0x2a20720c284e0010e40,0x1b4284e07006c382359,0x28401260a70a110e30,0xa139c0a14860a61d47,0x284b0c1982a850800a4,0xaa0fe0a13000431c4cc,0x2290a1063301841c840,0xd0c5e0e08004306807f,0x82282a8998c0011b321,0x841882301d01a930c1c,0x9380043208c8aac8a42,0x400630010c712],unpackChunk 24 [0x1a4d0010c72322590ae,0xba07d5cfdc048408800,0x213f86e8b0670d60620,0x30b33101828400010c7,0x45f0fe028c284e08004,0x18c00431d3fc6d428,0xb06a1330c7212c0fcc1,0xae085003d5b10380391,0xa8a00110dc070aa0b00,0x5c852801282fb1696c1,0x10c3981987982c02b8,0x80049ac2c02b873820,0x3f82c02b871686c1a8a,0xaa0ae3000431c4cc198,0x501e02b8a3190e21070,0xa00174188a8cda07000,0x87982b83f8c0011e900,0xa84c00431d1b46d45c,0x34ca1c34cd1c3],unpackChunk 24 [0x30fd0010c746d25907c,0x818430010b70a84ca39,0x182b800431c8060d86e,0x90c2a132bc3f9402c07,0x82e48b01c030a84c60b,0xd46e88b01c030a84c28,0xa10ae1ce080043210,0xc5a1b06a4820011bc0b,0x1031c81a42740a10ae1,0x30b1081b05001a9b001,0xc70b013d3931ce08004,0x382a9f064001cc50010,0x10440c70af064001cc5,0x4e38184023300e0b800,0x7d041d018410002000,0x7043002c030001c10c0,0xc000],unpackChunk 24 [0x300d0010c71a42590ae,0x6c00c1c1b01b402b720,0x3801430c02874000870,0x900701478100538100a,0x7d07422c0700430060b,0xc01e70c000704300e0,0x2b71c300d1c30001c1,0xc028740008700c0c1b4,0xd0100538100a3801430,0x3003c01ec10c0003ec1,0x4],unpackChunk 24 [0x3002f800c71a4259127,0xea0bd06c07a14506104,0x6d00e07b041b400011,0xe0a50f9050001404d41,0x610ca0010710f905000,0x843280381c41001ece0,0x200e04307f04007b381,0x430110615070bd1e71c,0x1ec0430110610803850,0x430b30011031c8178,0x473ca8418081cf0ee08,0x9130731400431c2c04f,0xf0644da4400431387c1,0x2a130010e61c4a8da5,0xea4c2a01103071081a,0xd64185306506f0a7540,0xf145],unpackChunk 8 [0x3001dc10c71782590be,0x80830a84c3c468c5dd,0x4ccd940834cd2020d30,0x31774c409406c06d0ee,0x131018070d307c2881a]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b89 : List Row := [unpackChunk 24 [0x31c04e10c71782590ad,0xa30c2a13182e401d47d,0x1407830a84ce07b0701,0x80a84d10010e612a642,0x28190614c40cdc4206,0x8c5dd3001dc11fc4c2a,0x20d3341b420d3003a46,0xc21fd06c06d4ccd81b4,0xa515085073c3b960625,0x1c834ca06d1a31774c2,0x937418070830a84c3c4,0x2141cf06b0680b65c7f,0x10b70a84d129e07207e,0xc61610075038d31c04e,0xc2a13384c068c30a84,0x1906b1400b7],unpackChunk 24 [0x30011031c83f825913f,0xc71330a11cf0800430b,0x14781b01b4284c0010,0xa0690431d7208527007,0x81e407473c11030a413,0x1c6b473c6b82f029068,0x2adb78322f11c1a00a5,0x40184acd09d102ac184,0xab0016c3e45002e01e,0x2a418c0043e41bc2ad6,0x430b106b17206614a00,0x4820011068473c0041d,0x1cf06506f1ae0bc220],unpackChunk 24 [0x71cf0800432082590ae,0xc73c28c23428473c180,0xdd0183a470140a738c6,0x7066142002a4f39c3c2,0x1900e23c2dcb1cf0b,0xc411031c5e8dc813100,0x31c5846c073c20010c2,0xb01cf0800430b100110,0xc44814a000440c766b1,0x28c6f07b873c20010c2,0x690010c75c3909d873c,0xe407473c11030a413a0,0xd1cf128582f02907b41,0x47068029471a],unpackChunk 24 [0x45e431c39082591a8,0x440ab0610ab6de0e06c,0x1400b807900612b3427,0xb0b60ab582ac005b0f9,0x801280630010f906f0a,0xcc1ac5c819868879852,0x9e028c285b0010c4c42,0x441a11cf0a30a10750c,0x6f128582f08d120800,0xf0a30a100113e1cf065,0xc28c2342d473c18071c,0xba6c284e301b073c6d,0x28462351c28c050390e,0x3c2dd00028c],unpackChunk 24 [0x284200e0c39082590be,0x83b02a850801283c28c,0xb70a30a12d43c2dc19,0xf0af04c40000640388f,0xc901812b0610410c746,0x1b0242a9d24a743588c,0x1c011035400431d7173,0x68029471ad5972b000,0xe81b8b2441330cda447,0x6e81b8b244102f4fac6,0x7a0a31ba24404accbdc,0x842ac005e0f91ba2440,0x207007a070102ac1],unpackChunk 24 [0xb31031c5cc825913f,0xc005b0f91400b8183e8,0x10280136a06f0ab582a,0x20a4063002e06e81b89,0xc910440da4190b0010f,0x24428004436c1ba06e2,0xc06614a002906e81b8b,0x8c82d00041d430621a,0xac00429d65c8cc20011,0x2acc6c234a060112102,0xc1942aca0990ab07a6c,0x7e06702ac2002c],unpackChunk 24 [0x2ac200e0c5cc825907c,0xb42c322606614200290,0x1cc06e2440800500e60,0x604c4000060781ef24a,0x880ab06e2c42820010e,0xd81b8b101ec806e2c44,0x10c2c490011031d580a,0x440c73791b00b410200,0x986c02ac20010c18800,0xb0800430620011031c5,0xb12400440c73f92b60a,0x1cdd46c02ac40800430,0x2b81a0a001128001103,0x820010c3982ac2c82c0,0x1c4fc6c02ac2c82c02b,0xf0ab0800430b3001103,0xf20010c29472af1b01c,0xb65893],unpackChunk 7 [0x91400431cabc82591a8,0xc2cc90011031d584ad8,0x1fa2760ab0a21020010,0x39491a207924005e0c7,0xc71fc27624c74058290,0x3490010610]].flatten
def t85 : BT := .nd (blockTree b88) [7,63,1858,30852,233736,860688,1824040] (blockTree b89)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b90 : List Row := [unpackChunk 24 [0x93400431c7f082591a6,0x44e8b0010c75d727634,0xac1e490019c90440c19,0xb1c194fe84a160e5245,0x490019c90440c1944e8,0x8d61fa12e0e524be41e,0x2904e8b1c1acfe82d81,0xe52f907901d1cf0440c,0x5291cf0b60631ae0bc0,0x11030a413a0692c70b0,0x43946881e4d0019c134,0x1cbe8d0637400630a43,0x92c1989e41a4b0010c7,0xc1e49e41a4b06827906,0x104465c1720692],unpackChunk 24 [0xac000447075c825913f,0x6a0c5c830fc1a0002d8,0xa8d25d17307934907f2,0xa349409a84e8d241a89,0x490028c13490440a113,0x34f0c1e4d2420a30793,0x10b90bb194079340067,0x4012b04e0c1e4074ab8,0xa81e4d24005b52a0f11,0xd2410b406a079349589,0xc106f0b50793490028c,0xdc1e4d2400a304d241f,0xd25804a],unpackChunk 24 [0xd2403810c75c82591a6,0xb606358290d0e5249e8,0x9cd24d0673490019c00,0x92819cd242067349301,0x418c19c3c4d2510a334,0x4c28c3c4d2418028cd2,0x2c419cd25a0670f1349,0xd60a4343949083a8d24,0xaa0a43403c1a82d818,0x188039b264002e42ec6,0x41e490019c90440c198,0xc42d818d612e0e5247b,0xd07901d1cf0440c1a02,0x641cf0b60630bc0e51e,0x11030790],unpackChunk 24 [0x90011030795c82591a8,0xa706326c0e513f1ed07,0xcc00700440dc0640ff0,0x41d804407407206360a,0x2560fec1c81943a8021,0xe607250706816e1261,0xdacda82801dc11030fc,0xa0077063607b41e4074,0x7480440c306217d22d0,0x1fc2901c8860acc1e40,0x8dcc1e5e0019c878110,0x941bc3a8a063541d01d,0x83c1a4111d0a9072201,0xb6543a01d8ae01e4074,0x4406a0a920f0650ea0,0xb0790693400a3201a4d,0xc2e0d541d03a01d9852,0xa9072201943a82d818,0x8069341110],unpackChunk 24 [0x93400444035c82593fc,0x41d03a01d9852c07906,0x650ea0b6063582e0d5,0xa78075e044101941c88,0x7978006717807905b06,0x78006726b07905606a0,0x670797810b406a079,0x79781fc106f0a107978,0x9d56011fd0797800670,0xa01d5180c85073c1bc2,0xa7549e8a01d07e1ce1c,0x9c1c81f81941bc3a8a0,0x228c75228d06748a001,0x8a34a0a30a648a1020b,0x3c4a4419c29],unpackChunk 24 [0xa0600011035c82591a6,0x5d29a743c4a4c19c3c4,0x2361230b7307344282c,0x1bc3a8a0a7128595102,0x1c8a60a201c81f8194,0x201e440601c10791112,0x750e0b111a108501e53,0xb42141cf06f60f16a50,0x7207e06506f0ea2800,0x420588f0b706f60616a,0x7e26706506f0ea2800b,0xac01c1f883c1ace0600,0xb0e9137785003d41c81,0xb906b07e06f0b007e06,0x941bc3a8a0a754005b2,0x29c2f15589ec1c81f81,0x6506f0ea28],unpackChunk 24 [0x7558042d035c82592ba,0xa75400ed2141cf06f0a,0x901c81f81941bc3a8a0,0x706f541d01d98041bc7,0x41bc3a8a541d800ea50,0xf4543a1804aec1c819,0x1ed507f383c88b9406f,0x3c544ec4d5852d1c1ac,0xe016e17e1261361251,0x207e2141cf06b0680e3,0x6b06806f0ac54006f07,0x680e90ed0ac54d0b40,0xa1380e90ed54c06f06b,0x43b41bc2b151020ed1a,0xe807c283b41ac1a03a,0x2d01c81a03a43d15074,0x19c3a44dde0ed54444,0xb40e95418c71327818,0x3b43a44dde0ed544060,0x140e9137783b550744c,0xa550b11c3a43b556882,0x513c544ec4d58094b83,0xe30e016e17e12613612,0x7207e2141cf06b0680,0x7014781a01c84d4a061,0x680e312612560f3fd50,0x3fd07207e2141cf06b0,0x706b1f80e3126125606,0x7e26720588f0b],unpackChunk 7 [0x83c1a003835c8259136,0x652b607e06b140781c8,0x1030a90690010c19871,0x5ac1e4d0019c1178341,0x31c1943f818d60a434,0x13411]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b91 : List Row := [unpackChunk 24 [0x43400431c19482591ff,0x713740018d61fa12e0a,0x22f26b0440c3a01a071,0xf582905ac1e407412a4,0xcf0440c706b1332a422,0xb82f0290be41e407411,0xe0a51c2c0dd073c0586,0x44f8190007315807913,0x44704a1f001cc5043a,0x688007012016f041cc5,0x490e61a37c190007314,0x1cc50fa1a37c00731,0x5e12f041d4355f064,0x73141103d490610e024,0x242067240744805bc10,0x701200760cd],unpackChunk 24 [0x2c461031c2c082590f3,0xc539407901d16f042a0,0x5b12f1400b816f041c,0xf0f2042d0a2560e0240,0x4901d12016f041cc506,0xadf064001cc507d043d,0x90637400770c9005d84,0x7575f064001cc5001bc,0xb01bc90637492237491,0x4c1c547c1900073141,0x64001cc507806f7c190,0x7a51f06400507051f0,0x906374211f001cc5],unpackChunk 24 [0x50620431c2c082591b6,0xc5001d03d5f064001cc,0x9004c2c83c9f064001c,0x4001cc50a80f223a7c1,0x6d182fc1cc1f03c9f06,0x64001cc50af0f206c0,0x3c9f064013142843c9f,0x1f0766df001cc5242cc,0xd42bc3b02a822018c1c,0x4063070064013680182,0x4190007314e07d0b508,0xd81b019004da002882d,0x4064001cc5382a9f005,0x819000731400fb0b508,0x2d41900073143c02a,0x51d0e8064001cc50be,0x760f20737c190014],unpackChunk 24 [0x40060f21c2c0825907c,0x404da19012006439b06,0x141ec0382a404da381b,0x2881cc514a002a40073,0x64001cc50010c3e44e0,0x7c1900073144c098df0,0x1901b01b460731252fb,0x4c50060b50810c198,0x7c19001410c3cc7a419,0x4e07dc98020430680b1,0x1f064001cc50010c2e0,0xf1f013684440043984e,0xd1ab0644da0001900c6,0x800441a91010750a70f,0x501941bd65441674840,0x70429c4805bc2a02c51,0x4da441bc408064007,0x1018037c19],unpackChunk 24 [0xb1023410c2c0825907c,0xbb0800760a444228431,0xbb080182a5f4430b90,0xe5419004da4542630b9,0x8006506401369150200,0x18006408dcb1028850,0xe2362792ee2630fd17c,0x64001cc50431c18373f,0xf52418431c9acac9f0,0x901d12016f041e85044,0x91ee75f06401314688,0xe01a8211f0640130715,0xa0640136860aa7da007,0x430661e906401314e0a,0x7c191327f0],unpackChunk 24 [0xf1020010c9ac825907c,0x408d65f06401369106,0x731570010c7060e09b,0x50440c726c13d7c1900,0xa2240746fcad41e01cc,0x247b5d06c06d0731461,0x2101b01b464c1ccd06f,0x46183c81b05009f81a8,0x73146382a81b43b9a1,0x1b460730431251e906d,0x60b50810c1981901b0,0x8004306206d0ee1850,0xe06c06d0ee01a441bc4,0x700450440c71380f,0x1018c1c088c1c0014ac,0x2],unpackChunk 24 [0xf001d831c4e0825907c,0xc190014e06c01a181b1,0x1cbdcad806911c20010,0x1073141103d49001783,0x1cc51a2240744805bc,0x507050922275f0640,0xa7d3009a41a8211f064,0x7314e0aa0640136860a,0x8801410c1a06cc19000,0x401369106f1020010c1,0xc7060e44f4408c65f06,0x83a2777c19004c50010,0x5f49901b01b41cc5181,0xb20ae017060ec9f0015,0x440c71e213d0640730,0x12016f041cc5],unpackChunk 7 [0x90011031c78882591a6,0x5d7c1905001cc6884bc,0xeca94007314c06f2478,0x5001cdb281bc1e820cf,0xa9419001470140f57c]].flatten
def t86 : BT := .nd (blockTree b90) [7,63,1986,14527,30852,233736,375775,860688,1721376] (blockTree b91)
def t87 : BT := .nd t85 [7,63,1986,14464,30852,233736,860688,1721376] t86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b92 : List Row := [unpackChunk 24 [0xe0001831c78882590f3,0x1a07a002a42a8191a0e,0xa1064140073382a819,0x430f30e6085073140,0x20430680b17c190014,0x441bc40010c2f07dc98,0x31d2a04f5f06401a0ee,0x212bc7c190507a00004,0x6f0420c1cc50010c75,0x152fc7b820c0141cc0,0xc73c11031c4885b01cc,0x1cc73c5ac0070041c,0xc08706307025b175067,0x81b4190701406a3323f,0x181b473316cf0737c1d,0x30b13c0073381b4f013,0x1cf08004],unpackChunk 24 [0x73d10010c48882590f3,0xc73c00431d5dc5b004c,0x1ee001cc73d0a89f404,0x30c72a552f1cf00183c,0xc50440f51ba06e74413,0x5c7b4901d12016f041c,0xc10bd019df064001cc5,0x970837c0073141e9436,0x4da182a9f06400ac01a,0x64001cc5382a81900,0xe81ba06e2c428004437,0x2a5f07314007b0010,0x500c2c41cc51ac14a,0x8004195f147bca21f14,0x7c19004da441bd21040,0x149001406cc2aca099],unpackChunk 24 [0xb10a08004a9482590f3,0x10c7060f49b02881b8,0x60f89f1f0640131570,0xb07b81b01b41cc5197,0x1cc55c183f27c0055d,0x1cd7061809f1f0640,0x31cf5d2f09dc1902b87,0xc2c491031cdb8ac8007,0xed026d3829901020010,0x50f904ff50016001406,0xc18613fe0f905000e0a,0xccac9f064001cc50431,0x61020010c18891031cc,0xc2ccd2400440c72ea27,0xc000613b3101020010,0x430a51c737207004c,0x4184380978322f11c1a,0x909d2440e02],unpackChunk 24 [0x1e401840c71c82591a8,0x838090016c4bc5002e0,0x6300112f241bc38095,0xa07a0af14b14a003a09,0x302fc3490011030f92f,0x3491253ff24cacbf0d1,0x8bc47068030a50661bd,0x491038090610e025e0c,0x1400b807900612b2427,0xf0e02560e024005b12f,0x418dd247b40044bc906,0x2],unpackChunk 24 [0x52c52800661c82590f3,0x400440c7b08c01e82bc,0xbc2c82c050ca0010e83,0xd243cd4c000440cdd87,0x44e050aa085002844bc,0x1ad31007a0090010c4c,0xb78336811c1a00a5068,0x2b2427440ab0610ab35,0x5b0f91400b80790061,0x10010f906f0ab582ac0,0xc1e852801280630701e,0x110337b1ef083142b,0x3066c3239079],unpackChunk 24 [0x2f8c0032391c82590ad,0x10c2959b07bcc0021c,0x632754940434773750,0x700e06e070141c0c070,0xe92fa2fd13800c201b0,0x63348cd23400a40433,0x7f0d1b306734574d35d,0xed1720010c2942947bc,0x7917232c1722301722,0x2ac31722b21720fc172,0x1fc],unpackChunk 24 [0xd0017430a51c82591a8,0x9910184d40380bb02ac,0x388001c01f8104707e0,0x5070041ac2008641ac1,0xd9041381a4004fa84bc,0x166482905981a40044a,0x1f810a01c3e86166494,0x41c0e0fa35816648074,0x70341c000700630031,0xc],unpackChunk 7 [0x800430a51c825913f,0x701fc07b74d29d0be07,0x6e0701fc1b37450]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b93 : List Row := [unpackChunk 24 [0xd4400430a51c825913f,0xb1070681c13070342a9,0x9404c0cdb457413430,0x3e8db857410a2063128,0xa438d15d04184a1c2f8,0x50284db457420030990,0x2140181a85070047080,0x6b080201f8264280184,0x138e080619141c010],unpackChunk 24 [0x803830a51c82590ae,0x2343080007640082c0,0xaf0882fd002a81acc5,0x288a201840082f88080,0x740010be39908d38200,0xc050630070f90590500,0xa001065640080061141,0x9f9904280107b0c2ac,0x841ac5c8307a0af14a0,0x207b0610c19851c7801,0x630010cbb42c5900,0x18c00432300e6141c,0x50701cf],unpackChunk 24 [0x6c0032301c82592ee,0xccb02f0ab46fcbf45c8,0x793750be00c0b00010,0x20701360c6808c0111c,0xc4e8184380005e0f906,0x502e01881c0909d102a,0x5002e180fa079185980,0x6f0ab6d60e00016c3e4,0xc02b000a10630010f90,0x1d06d831300b03300c4,0x70016047810c0004a8,0x18400],unpackChunk 24 [0x10c00180791c8259127,0xc20317d00d2030001c,0x88723440008813806d0,0xaa1c3001f0a203001,0xe500a3810c00620610c,0xb40002e41d01002a8e1,0x1ec1c014000bb0a5041,0xaf14a00290ad8100890,0xaf14a7818430aa3830,0x111e0011030e91ef1ac,0x6c1670a6002904ac004,0x420018c4b990019522,0x80069348080069008],unpackChunk 24 [0x1a4c0010e91c82590f3,0xcc002d120941aa06c00,0x8014708048d704a01b,0xe04201c128060006cc3,0x800637000a813b04014,0x1828021850029029010,0x9041b000630140781b6,0x1807b07004c0018c60b,0xe9908501e04039f0430,0x2942a4ff800440c1f8b,0x440cdf108010c5f4660,0xb00ae0c2c8a0011280,0x97cffc00b20180740af,0x81a0004db04d402a00b,0x3061883f401d47c10,0x10807],unpackChunk 24 [0x50011030eb1c825913f,0x11701350431380180a,0xfa1031b61bd0421aa0,0x60680b4083280043a06,0x18074143402d0612,0xd41c014000bb0a5048e,0x3182e41080063048984,0x40cef83f41c0130006,0x9000731410d9b88b010,0x80b93491030b83f47c1,0xc112d42107106704301,0x1b917c1390f90420018,0x8042068004b82d00075,0x17831621ef30006808,0xa648c0670019523ed0,0x1a4c501080063001078,0x6c06d00],unpackChunk 24 [0x418433271c825913f,0xc5c9e2b537611c706f4,0xd0883f05c83d05c82d,0x207004423148d3840bd,0x16c3e45002e00182e0,0xa004adc1bc2ad60ab0,0x9745c9e04407f36e48d,0xb4001102f5e06935027,0xf164184006507b5400,0x700411040650420c0,0x7805b64],unpackChunk 7 [0x664005b11c1c825913f,0x1c01042d19001c0105,0x1c01041bd90]].flatten
def t88 : BT := .nd (blockTree b92) [7,63,1986,30852,39375,233736,860688,1721376,2064052] (blockTree b93)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b94 : List Row := [unpackChunk 24 [0x2e0004111c1c82590ad,0x860fa503e82903e8004,0xe8a01d0428037558859,0x9061001947e8e0fa603,0x82067301c1235d48075,0x7b0a30a634a0670a64,0x21fc48fe828c4c87f12,0x81c13070441c1215d13,0x13430b10706],unpackChunk 24 [0xf2a030111c1c82590be,0xbe0f3041944a0206f04,0x591470720418582940,0x1bc1c0004606104750e,0x4e0610610be00506500,0x28418410800146400,0x16c3a010990b0642005,0x19560a664184006500,0x14001041bde002d1c0,0x70010a005e641840065,0xc00080420c00f164000,0xb01b4030808300d2020,0x20c007c294310002201,0x0],unpackChunk 24 [0xe08014005c1c82590ae,0x401c051e04014e04028,0xe07b07004c0c0182e,0x40d58c8c1908501e043,0xcddc2a4ad4bf02a4004,0xf4f00005e3c104478fc,0x80010447840c2dc6,0x6437804206d004b993c,0x19c1341101a8d4030,0x2901840063345ac1e4d,0x4d0fb002c810fb04440,0xa818c6803ec7b41e41a,0x7e41bd80441aa0f3003,0x5011c],unpackChunk 24 [0xa2800440641c82591b6,0x849585310f306506f0e,0xf31d01f9003dc5b849,0x10440743440c3d0de14,0xc0141941bc00b40f900,0x1bd0f90424002ec643c,0x1c040ab0610ab7830fc,0xb80e30fa07900612b08,0xab582ac005b0f91400,0xb80a63428012b706f,0xa606934004440ad018c,0xa6481a4d2800443700,0x10ccc87bc1985280065,0x34fecbf040ab00106],unpackChunk 24 [0xd0011031f01c825913f,0x80042a440ab7833371b,0x1e51ef301b030b20b02,0x500284d001103338230,0x8334a0010a4081dc280,0xf4c4028000010d49c39,0x8081c0684ddc40c6c06,0x5bc107314110313713,0x901cc50181ed3407448,0x551808348d0ef0677c1,0x77000182d41901cc500,0xa85f5f13d06c0640a00,0x21400b5064073140382,0x500005d0e806b07314,0x801dc19180f21a37c19,0x5f42],unpackChunk 24 [0x10411101371c82590f3,0xa20a63400671200a00b,0x343bc19df0a00770181,0x9d82801dc01546020d2,0x3d6c2801dc0600182d4,0x2842801dc0381b5f1,0x10f60a90a0077085,0xda0122a10011287c1dc,0xd86f1f07314007b51f4,0x68df0644c50180010d9,0x980d9dc9fdf4c069840,0x198408d41b01b41cc51,0x80cbd89941b02801dc5,0xd5a89fc0698403a4015,0x1a30640730b20ae0180,0x5ac9fc2802c82b80610,0x101a3064142001cd80d,0x6031bd2bd0770828006,0x64001cc7],unpackChunk 24 [0x6000501bd1c82590f3,0xddcd1031673780a01c,0xc038298328004194ff,0x2420041dc00035660bd,0x601e05002e011032b,0xe40c00771484210430,0x38818430aa3830a2280,0x693480420018c0049ec,0x14e006cc30801470800,0x600347913c64201f040,0x4356c5322ad0780c1dc,0x6101a306414817d0180,0x20018caac5841dc87c0,0x4111e1030e61bd04],unpackChunk 7 [0xf5400440e61c82591f0,0x81e1107007264006506,0xdc1120041ac1a00008a,0x8042068003c4c001a01,0x81a00348081a0000]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b95 : List Row := [unpackChunk 24 [0x81020010e61c82590f3,0xc1a00101f06f9430006,0x40601c20051c300a1,0x1005387c41c801be061,0x4c0680060b900701478,0x14078106800e07b0700,0x313900f00142b0bd642,0x1e1030fa1bd00f3a70e,0x65481bd5002d000411,0x63005dc1d124dd640,0x41b01b46482b4113e04,0x800690080420018c3c,0x1b40069314080069348,0xc012102501b0],unpackChunk 24 [0xc16b0010fa1c82590be,0x801470c007c28801207,0x4014e04016716b0610,0x60b9041b00063014078,0x1e04039f07004c0018c,0x9000440ca987bd90850,0x8cc2d028030b4280042,0xab0610ab0017830c7bc,0xb807900612b081c040,0xf0ab582ac005b0f9140,0x2e0bfcbf828012b706,0x693400441601a90630],unpackChunk 24 [0xd001108b431c82591a6,0xdd9e069344a8fc01a4,0xfc8bc1a4d1722797959,0x40e0781a41845cde781,0x1e40184ade10206778,0x585cde0016c4bc5002e,0x778880381e06f0e078e,0x63004aca44adc28012f,0xa464221300bc00284a0,0xdf45c81a4d001108b86,0x443f42321a8085001a8,0x14006a069344849e400,0x10180050d82902a82],unpackChunk 24 [0x934005e7431c82591a6,0x2b1027440ab0610ab06,0x5b0f91400b80790061,0x72210ab06f0ab582ac0,0x418c00b84488828012b,0x4bb01d1e00110df868,0x5063541d000ea0e1001,0xa90a648506720184006,0x6a0e80693400441eb1,0x1a4d0028c8041a4d044,0xb83550740e8614cc1e4,0xa92018400650b60630,0x934006716f0480440f2,0x7a0b206420007616b06,0xa623044e3],unpackChunk 24 [0x18c0043c831c82591a6,0x81d8a2080760870a634,0xb480667c00760a10613,0x190800e06d201900181,0x26064200076059c04f8,0x8630e906d2000765671,0x8001d99c44988001d81,0x64001cc1d94a0498190,0x9819000730764b21260,0xe40da01908001d8b9c4,0x5cc1a4d06117306935,0x12b0693440828c1a4d1,0x5b36f1400b8079006,0xc5cc1a4d39626a06934,0x342b4280136a069341b,0x644d0ad383bc0534491,0xa],unpackChunk 24 [0xd0630014031c82591a6,0x85c9e001108b0684298,0xa75401c0041136783d,0x29029d50741a7062070,0x2067780741101101d4,0x30310d0c0100041a9e1,0x60a1101803002d0a1c4,0xa1300381b02e42ec000,0x95e3002c70800af1400,0x650a754006f001055,0xd51670a6483e019c184,0x441f51a10610019429,0x780],unpackChunk 24 [0x1d00045e431c82590f3,0x298c75235d0650a754,0x17378005e786842e81c,0xe0019c1044641e5e123,0xa70e007978e589a81e5,0x48c41e5e2f01730794,0x1bc29d5074220383e98,0xa631d48d75201d00194,0x7429921020a30ba0700,0x20670a634a0670a6072,0x3c53743c5174298d0e],unpackChunk 7 [0x21b20017831c82591a6,0x1d3440b1070681c03c5,0x486c9d48408c2210a63]].flatten
def t89 : BT := .nd (blockTree b94) [7,63,1986,30852,229640,860688,1721376,1722338] (blockTree b95)
def t90 : BT := .nd t88 [7,63,1986,30852,102664,375775,524288,860688,1721376] t89
def t91 : BT := .nd t87 [7,63,1986,17408,30852,233736,878096,1721376] t90
def t92 : BT := .nd t84 [7,63,1026,30852,233736,860688,1824040] t91
def t93 : BT := .nd t77 [6,1986,16384,30911,233736,877072,1735844] t92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b96 : List Row := [unpackChunk 24 [0x18582817831c82590ae,0x1d04006506f540503d4,0x941bc3a8a0062fd0a63,0x381a8298a3019c0141,0x6e07048530012f06c00,0xa41b880801e70e91540,0x507400112326d06c003,0xde0a631d001941bc29d,0x9d5074003a88c41048a,0xd2310a3061001941bc2,0x3a800411ab7829920a,0x9d9061001941bc29d50,0x1bc29d52340a6481c01,0x41841848c9906100194,0x6c3801e407410446400,0x690ab079],unpackChunk 24 [0x4ddc18431c825913f,0x67383e98048c4a882ac,0x75201d6418419429d51,0x40828c2e81c0c07048d,0x4a0674840670670a648,0xc51743c4d0fd0670a63,0x1b1070681c03c53743,0xa610206730d0b80b107,0x3071b10700a634a0670,0x50a71285951020ed1cf,0xbe0f306],unpackChunk 24 [0x160a0418431c82590ae,0x42f850650ea0060f506,0x3e4184039948d7418,0xe0990a064d6d927514d,0x650a75400b4001044e9,0x9920ad0ac0a36418400,0xf0a71f50ad1f05508c2,0x1046b1e64184006506,0x84006506f0a75400ea0,0x7548d02992071067641,0x4491e64184006506f0a,0x6506f0a75400ed0010,0x299206c06764184bcc0,0x42a0006506f0a7549e8,0x9de01d0411040656418,0x115e188784081],unpackChunk 24 [0x77801841031c82591a8,0x591a713214012b64138,0xe5e0019c1e016d907e0,0x80791870797840828c1,0x5907838707978006707,0x786469c3c44c850088,0x307978006704159907e,0x462070541c1e5e1020a,0x4e1c1e5e0019c5041e,0x91a70f11321402211bf,0x5e0019c1042d9907e05,0x410b4641e],unpackChunk 24 [0x1dc10b41031c82591a8,0xc1e440819c1e40741e4,0x4e1c1e5e0019c17861,0x48191a70f114012b0be,0x83801e4004ff44bc1f8,0xbc1a81e48a43801e4ff,0xa743e83a839c107f041,0x20a307978006707978,0x67045079786501e5e1,0x214012b641387079780,0x7804881907e6411a713,0x9c10488590797800670,0x1e5e001],unpackChunk 24 [0x1fc123a1031c82590ae,0x730693ff0e007901d04,0x602e00041381a4d2b41,0x2e43e8037f0b8102740,0x660bb0fa2807411fe0c,0x9c2f1507d0ed0a62241,0x7381c19061001941bc2,0x2c0fa0a20fa0a648006,0xc0409d383e922f81661,0x3ec3e802a70b8141],unpackChunk 24 [0xa003c011031c825913f,0x770b40794201662b80f,0x9c2f83cc1941bc29d50,0xb0ad503c51742992001,0xe551201d1bf2b507826,0x9920019c4805bc11780,0x184006506f0a7548d02,0x670a6481b019d201d64,0xa6481e019c29920710,0x381d0a6481c019d235d,0x7a0670ba070301c0298,0x670a64840828c29920,0x72070484067],unpackChunk 8 [0x70be0011031c825913f,0x4298d2819c299206206,0x3520670e20700f10fd7,0x3c478dd3390700a6]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b97 : List Row := [unpackChunk 24 [0x3c510011031c82591a8,0xfa743c4ce9d0f12f974,0x743c4181d2818dd0f12,0xd2b90700aa0700f14b1,0xf10e7743c4ae9d0f14d,0xc819ccf01c03c43a1d0,0x881c03c4cf5d0f1486,0x700ec0702a3070681c1,0x701b10703a007033e0,0x423],unpackChunk 24 [0x4240011031c825913f,0xd506c0ed0b107042507,0xa990610a8001941bc29,0x184006506f0a7541c43,0xc29c2d950e80781be64,0x7004d0d9061001941b,0x298d2819c29840819cc,0x4006506f0a7541c03a8,0x842c82c03c038146418,0x10ba0c409d0473cc201,0x4006506f0a7541e83a8,0xa71285951022386418,0x40819c2f83cc106506f,0xa3101c9d48406706748,0xa63444828c298d10a0,0xf11130670f1111067],unpackChunk 24 [0xd11a0811031c82591a8,0xc9b15074062238102c5,0x519061001941bc29c18,0x348d1419c1c8106160a,0x9848804a903887043f4,0x2011018070418c3041c,0xa001074388b810610aa,0x41842a0006506f5400e,0x941bd5002d00042c8e6,0xea0010a8399061001,0xe64184006506f543a0,0x6506f5400b4181e01f,0x418be140a4231641846,0x191a7485004ad80fa78,0x1f81e],unpackChunk 24 [0x40010af1031c82590ad,0xce64184006506f5400b,0x84e22f05ae4e0b2045e,0x65481bd5002d00042,0x778400622104750e64,0x4dd0794850088470428,0x33816451cdbc73070f1,0x4006506f5400b40010b,0x16006f54460f1f10726,0x3a8a544003b485011cf,0x1d81841c82f81941bc,0x1941bd5003a817c48,0x1c00041bc606007265f,0x8a107fd090a10018884,0x2840a051e2840a94247,0x45],unpackChunk 24 [0x40028061031c82591a6,0x8a10006704a10ac4828,0xa2166282ec598a6059,0x506f0ea289e8a38598a,0xd22800670610be00506,0x48a0828ca31d48a3419,0x1ec484298a34a0a30a6,0x50a313236e1fc48a10,0x6713248a10b0b248a1,0x2c5d29a74a4dd0f1291,0xbe3c507830814134728,0xb90bb06506f0ea2821,0x5072298281bc2f83cc1,0x4],unpackChunk 24 [0x1f841461031c82590f3,0xa9061041f842c812014,0x85904e0a006a0700470,0x107e0591a7132485008,0x41bc00b436b0010e306,0x140603e5906117d0019,0x104200e07d0b5059233,0x140700be0010a206006,0x8411c4b0e0613058400,0x61042000519001381,0x421cf04c1c204d1c507,0x6b0051c10722870f30,0x1841001fc0500043ece,0x0],unpackChunk 24 [0xe0010f01031c8259127,0x4184106b001fc006f07,0x166303e8d0fa140003e,0x7c0be06f1322dd482,0x41ecbe05282e0184108,0x641ac2003a459c5a41a,0xd1fc0691b306706915d,0x701320692c19c1a41b9,0xc1a0704c1c02a81c110,0xb303a44dde2c2d02c41,0x41ac22a614d0b50be06,0x36f1c1b8707e31b6],unpackChunk 7 [0x30691421031c82591f0,0xde2c1bc1ad90e926e06,0x42f81842f81ac3a44d,0x90f164201814a0b5640,0xc1806fc706e381f8109,0x1f8c0be06f2]].flatten
def t94 : BT := .nd (blockTree b96) [7,63,1986,30852,233736,375775,860688,1721376,2066240] (blockTree b97)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b98 : List Row := [unpackChunk 24 [0x5e010566c31c82590ae,0x79782d85cc1e5e0019c,0xe007901d078042d190,0x1e01fc106f06a0793fd,0x79788805cc1e5e0019c,0x48394be0e0fa6012310,0x1001941bc29d52340a6,0xa3301c1235d48075906,0x74298d2819c29921020,0x1070681c03c53743c51,0x285951021be1cf3070b,0xbe0f306506f0a71],unpackChunk 24 [0x18582816c31c82590be,0x6506f0ea28018a801c8,0x617c0381b41842f800,0x3c5906b1820e91400f5,0x40041a49b41f81e0264,0x48d7400650a71ae0bc5,0x9782d85cde0015961a1,0x83801e40741042d1907,0x9c107f041bc1a81e4ff,0x1079788845cc1e5e001,0x20482b4598e0fa60123,0x1d001941bc29c2f152,0x64840828cc07048d752,0x298d38a0a30a],unpackChunk 24 [0x3c510015831c82591a8,0xb1070681c03c4e4c19c,0x582f151020ed0a83430,0x201828806506f0a7128,0xea28626e1c001406a07,0x6c00e06c00506506f0,0x626d06b0020e91400b5,0x1941bc29c2f150010b,0xd5e01d04106f0b40650,0x6640283304344014,0xc19821400a1300381b0,0xc09ec2d000014280a47,0xd20184006506f541d0b,0xa631],unpackChunk 24 [0x3a0004a8831c82591ff,0x8d0672018400650b654,0x1d04106f06f0650a64,0x1e5e0019c1e0122065e,0x9907978006704122164,0x200041381e40741048e,0x10ad0028c10ad0760a0,0x807410761fe1d80fa29,0x1f50ad543a86f8e0fa2,0xa364184006506f0a7,0x120ad07b0b20a6482b4,0x1941bd5001bc4c87f,0xc07048d75201d061],unpackChunk 24 [0x2080041bc31c82591a6,0x41ec2c8298d2819c299,0x482b450671321fc482b,0x1c1a0700f14dd0f145d,0xb404a90e30804d0c2c4,0x6f0f3041941bd65420,0x107e14707204184e60a,0x7000106f1818011d438,0x506506f0ea2800ea0,0x108001464004e061061,0x28002881ac500284184,0x61001941bd50012201,0xc001941bc2f152211a3,0x640731404b31a3008e9,0x1902801dc0182a9f0],unpackChunk 24 [0x1d80055c031c82590f3,0xea201900181b4190800,0x1fe3818c00b81fe6013,0x300186406d015007001,0x80420c036d06006407,0xaa310004f81b420c00,0x60aa06c06d181fc1865,0xc1f43941902001fc186,0xc007f07d5010830059,0xc2f35020c007c3a2502,0x1fc2ac1bc1b01b4007,0x140c007c23820c4001,0x30708300d2020c007f,0x7c287300101fc2501b0,0x830052000],unpackChunk 24 [0x1fc06ba0431c82590be,0xc3c82001fce881b4200,0x2f30aa1c1b40081fdae,0x842640aa06d00707f,0x760aa3100040ab0aa40,0x6101af01847001ed51,0x3e47083001fc006f0ef,0x7f0080402383818c038,0x943a81ed50f10f20c00,0x18c1c0c40007706d001,0xc3001f0a1cc10c40d1c,0x6a30a11018035418,0x406c06d182b41b5f064,0x408306c06d19335],unpackChunk 7 [0xa00a0ad0431c825907c,0xc00e506d012d1b00590,0x40408806c06d00c2020,0x300a1cc]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b99 : List Row := [unpackChunk 24 [0x20c00000431c82590be,0x712020c006c2018c1c0,0x785020c02362020c00,0x20c007c3285020c007c,0x7c4b55020c007c1ba50,0x3352020c01e72020c00,0x300d2020c04b62020c0,0x1c080630701ee07008,0xc988083007ec80830,0xc0e006f08300e8c8083,0x1f15c41bc30b008007,0x8007c57206f0c4b420,0x406f08007c6a42030b0,0x30b008007c37],unpackChunk 24 [0x1f0adc00431c82590f3,0x2c82c00573501b4008,0x4b71c1b01b40336206a,0x921f064012e081a80b2,0x6c06d00c2001a80b24b,0xe9080630702220700,0xc06d001f10a5406c06d,0x83001f01e94002e8306,0xf0ab94083001f11c140,0x502001f12f88083001,0x1f1af41bc20c007c3e,0x6d001f15d940c2c020,0x471210002106ed406c,0x416a50c40027d2020c,0x3100040943100],unpackChunk 24 [0x40630800431c825913f,0x100040ae50c400101cd,0xbf510002c82c06bd43,0x20c007c4e250200407c,0xc007c1285020c006220,0xf15d01bc5f402f51c20,0x1383a52030b0002c81,0x6d5020c007c12f501b4,0x9c740010f9883100040,0x1bc300407c1be51000f,0x1afd421406d001f1af8,0xc007c16b20806d001f,0xc2eb201903c01f1b808,0x880c007c4e320190007,0x790a92f40670c007c2],unpackChunk 24 [0x80632800431c825913f,0xc007c32a203001f0b80,0x7c0fd1c3001f14a480,0x1f1b8480c007c329200,0xc706d001f038881a800,0xc007c6e220007c0619,0xad877818d112b400487,0x370ed541d05d43a8054,0x887001cd51e12085001,0x51ed1c3b552231c0548,0x700150631c0547b8701,0xc41c1a0701324dd0630,0x2],unpackChunk 24 [0x701a9400431c825907c,0xbec70040601c0115d4,0x1c007c4211c033b0c01,0x18691c0061a030c00aa,0xc04720c0061a8306d18,0x420c006c06040017f1,0xc2020c0348083001b08,0xd431000409406c06d00,0x203001f0a20c400101c,0x20c00710600c007c2e0,0x20c0348083001c4804,0x6c06d00c2],unpackChunk 24 [0x3a40710431c82590be,0xa20c400102501b01b4,0x600c007c32a203001f,0x1670780e50420c0236,0x48083001fc1e140420c,0xa5406c06d00c2020c03,0x1fc206f06c06d001f10,0x101fc2b81bcc40010,0x1c20051c3001f0a20c4,0x20c01673280e508012b,0x600420c01671ba0e504,0x1c0d0a10420c01e70,0xc2030b20b0003814083,0x94083001e8806c06d00,0x830018883100040],unpackChunk 24 [0x70c028d0431c82590ae,0x2a8740048706d00388,0x70201083001c018030,0x200c5020c03a32020c0,0x883100040943702b82a,0x803001f0ca480c007c2,0x300c981801083007ec1,0x1fc25000f00e038108,0x5713820051c02833001,0x3743908c05723800f0,0x7a301a83c005733800f,0x620c01021c1b000],unpackChunk 7 [0x20c028c0431c825907c,0x283004082e81a83c1,0xfc1e880420059c1e818,0x8007c4be202001]].flatten
def t95 : BT := .nd (blockTree b98) [7,63,1986,30852,233736,860688,1721376] (blockTree b99)
def t96 : BT := .nd t94 [7,63,1986,30852,233736,375807,375807,860688,1721376] t95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b100 : List Row := [unpackChunk 24 [0x1fc207a0431c82590be,0xc7080147001f0a1cc00,0x420059d1c01802006f,0xf8018010801672ae060,0x4e0f001af4e0420059c,0x234004062082841011c,0x7c0fd1c2ac007c288,0xd50630c2ac007c0e220,0x1388e002a830040601,0x50c00620c100188e061,0x8700406d1c03a50c02f,0x10059c4a0184007c2],unpackChunk 24 [0x3c005740431c82590ad,0x6f818410059c4bc184,0x4016716b0611f10720,0x14704028e0f00138ce,0xb80e00b0c01b30c2bc,0x381014a4e04032a3810,0xb88e23101b84e040329,0x740780400aa38101,0x1b080830002010830,0xc06d00c2020c0348083,0xc007c28831000409406,0x801470],unpackChunk 24 [0xf5001d031c82590ae,0x4028e0420c006c06008,0xc81e01003d4e04014e0,0x12020c00080420c0002,0x4030808300d2020c007,0xf0a20c400102501b01b,0x801631c20051c3001,0x4e04028e0420c007106,0x99c1e010058ce0401,0x80420c00a80a50420c0,0xd2020c00782020c000,0x1b01b403080830],unpackChunk 24 [0x102002a031c82590f3,0xc20051c3001f0a20c40,0x420c007806008012b1,0x1004ace04014e04028e,0xff0a50420c000b881e0,0xe020c607c0a50420c02,0xc2020c6348083180201,0x8831018409406c06d18,0xe0634e0861470c607c2,0x1e01e0614e07818a381,0x6d18c201e020c600894,0x7808318012707806c0,0x310184094],unpackChunk 24 [0x20c600f8431c8259136,0x60b00c6701f0a501e0,0x7c0001d82902a4c801e,0x73710c4c02b000a1073,0x42c8181b01b8708614,0x1300ac0600c60aa1c63,0x79c2185342846d83371,0x82806b06281b04c0c6c,0xaf0781b6182a8e1b61,0x348083000201083000,0x6d00c2020c00702020c,0x7c28831000409406c0,0x2005b070801470c0],unpackChunk 24 [0x3001c02bc31c8259136,0x6c38100538100a38108,0x9410830002680780401,0xb217b7c108300f882,0xcc1c01e50f00b20e050,0xe00600b20051c7948b,0x5382c8028e047943c00,0x186b782c802ef38100,0xb5f002c8186c7c022f0,0x2948bc06b97c00b2061,0x800690080420018c284,0x6938c06f0800693480,0xc29431210220c841b00,0x48e07],unpackChunk 24 [0x20050028431c82590ae,0x3fc1e0100e16728180,0xe02001a4d2010800630,0x60a50be08c063006a01,0x7831210220108006312,0x86e7c106c0018c03230,0x1db8df0074e17c01c1,0x10a039401f07650480,0xb0007d06022f1c00080,0x3a8e0c1b001c05010c1,0x1b01b46002b428401c,0xc4b41b000e05001c28,0x7001887002e83007307,0x20051c],unpackChunk 8 [0xe006cc05031c825907c,0xc1e0e0070713801c1b0,0x75380610070ac3801,0x20051ca94730d06a372,0x0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b101 : List Row := [unpackChunk 24 [0xf00e05031c82590ad,0x1e8e00a0c0102301a8,0x1c066f0611c00f83870,0x188e0a20041420a1424,0x15f9e0af005281a8100,0x1875a07c01d5fdf0070,0xb30783021406e40a4,0x48081a0000804206800,0x206a81b00308081a003,0xc001a04094081a0007a,0xc20051c1a00101f0a50,0x81a0007a0600801bf1,0x7c41c80281841],unpackChunk 24 [0xe040142cc31c82590ad,0x81a0000f8c1e01006fc,0xa504206800ab429410,0x2c8186f7c1081a002e8,0x551183d4d801d685f00,0x3cc0681600038c49849,0x601d84801c88502f87,0x1f0f17c0073381b547c,0x348081a1f008120081a,0x2d06a81b1f308081a1f,0xa20c7c2e42ec1a0408,0x5418c809f1470687c1f,0xf007e01e0481f28e7c0,0x206815f354120081a1,0x946fc206806c009f81e,0x1b0c1c48020687c9a42,0x6a8],unpackChunk 24 [0x206300ba431c8259127,0x3660b97c73317c480,0x837cac02941c01301a,0x17c28037c407c294120,0x650700430002e407806,0xb90eb0700430042331,0x42aa0b907004c0c02e5,0x440a0181e0130300,0x6c0be005544001bc1c,0x394c40013e06d0042b1,0xc0140501c01303001f4,0x6506f0ea283c43c8c0,0xf07004c0c0103a85a80,0x7706d30300510006,0x941b41b45182b41b4c4,0x407004c0c017b303003,0x30300501],unpackChunk 24 [0x5001b001831c82590f3,0x7850c0c00bb07150c0c,0xc01440ac06f3030050,0xd50dccc0c0105f41bcc,0x1430300507050c0c500,0xc0108c42d0314c0038,0xc1430044ba06f302e45,0x940050ba1c1b4518c20,0x143103e01bcc0c0141e,0x8310002e42ec206f300,0x300506250c001f02fc,0x1f0a50c0c0144bd43,0x190501e07c0fd06f0c5,0xd049400506d07c0e250,0x2c81427c4154002e42e,0xc004],unpackChunk 24 [0x40018c01831c825907c,0xc2a882640b90bb00181,0xe52b940017f208e057,0x7106007004c0c006c,0x7004c0c00780e504c0c,0xf439413030040ac0e50,0x614030d0b504c0c0105,0x40288310002e42501b4,0x94c0042c80021052031,0x3801841c01303001c03,0x8c442310e50700f000,0x8c444ba06022c0700,0x500a202ec008c06a070,0xc7276374231145506ac,0x7004c001e81808c442,0x2e42ec2d0007c2820f5,0x0],unpackChunk 24 [0x400621831c8259127,0xa06107004012f06107,0x2c80af15f1480700610,0xc0c0004ec4ecae82d00,0x7004c0c01a90b907004,0xfc2901e0c0c61f60a50,0x507418c2c706c085007,0x631f70a5070002c806e,0x700070a907b07004c0,0x1f0e07d0a0128147307,0xc05190010b006104200,0x800e91400f5042001f,0x307807e042643c5906b,0x480830002010830000e,0x2205944e0c1c20c03,0x310],unpackChunk 24 [0x5c8a0038c31c82590be,0x2e107808014700288,0xe020c1dc5f4d5010830,0x247c7c1e020c6011f81,0xc1d05947944e0c2000b,0x75a27c106b063011f,0x5c82201085c8013c0a5,0x20085c9f004f41e0c00,0xa907004c0c02650b91,0x20051c01650a2062018,0xc390c3c214d64c00b1c,0x1c215f0bb0e908600df,0x7400500890194c00b,0x2884f839010c000187,0x100],unpackChunk 7 [0x381f41f431c82590ae,0x402f306c0c03a206c0c,0x43002c10002ac1b01b,0x30001c3008e07]].flatten
def t97 : BT := .nd (blockTree b100) [7,63,1986,30852,233736,862162,1721504] (blockTree b101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b102 : List Row := [unpackChunk 24 [0x700c381f431c825907c,0x420c014800a0caec008,0x610c0007043003ec18,0x1a8aec30002010c00f0,0x2f818421430c00be00,0xe6ba06564214e0430,0x606d01aec29803a2700,0x9b49903a41b402f30a,0x1d2f41ed0002ac29900,0x8070043002882941c00,0xc2036803480c584000,0x32240ac0009406d1610],unpackChunk 24 [0xc0bf0028831c82590ae,0x6100520316100a20007,0xc0184028184c00b1c21,0x2941c010c001a981e01,0x1a9c1ec4801a007c5d8,0x1c100e6bc7810680,0x50c1b403071c012c7c3,0xb2061c5f040015a1e00,0x2f806504301aa01ec00,0x601aa41d02182802140,0xc1ec10c06aa07b0780c,0x7810c06ac07b04301aa,0x30001c1008e0e],unpackChunk 24 [0x10c00ea3831c8259127,0x41b10001dc1b030001c,0xb00c00e506c06d182b,0x70c006c1c30001c10c0,0x12d470c00781c3001c4,0xc070c03470c00ac1c30,0xadc70c2c000e0203001,0xc1caf03008c4806d00,0x203001e87002e8306d0,0x21c3003e0740026d1bb,0xc04e21d000],unpackChunk 24 [0x30018803831c82590ae,0x400e21c00fd0c300a1c,0x1b30c20051d00121c1b,0x31cc00b1c006c06e1c0,0x61002a830018037c006,0x43001c418410c006c0,0x3002b018410c0078061,0xd00021c1b4030d06a04,0x1c018420051c300a1,0x948c4e0f000380e043,0x231901],unpackChunk 24 [0x51c028c3831c825907c,0xc00f806104007a38200,0xc001470ab00a081a810,0xa38100188e0404e2384,0xaa3820028020051c100,0xc028021402a70650800,0x70430000fb074084,0x21c1b403070c03470c,0xa3820051c300a1d00,0x7b0eb1c0015ec1d01,0x10c00f],unpackChunk 24 [0x3000003c031c82590ae,0x8706d00c1c300d1c,0x4028e0801470c02874,0x2b80650430006ad074,0x81a4d1fd003a82a4214,0x82e07f418420a21470,0x19851cc26a001dc1959,0x6a41b08f000ad0a908,0xf400e512806b0851c4e,0x850c217d1647c1a48,0x430c00be0000a46420a,0xa81a4506c0a130b0c21,0x83d43082],unpackChunk 24 [0x1a450710031c82590ae,0x2b0c2141e190858c308,0x6a081a4d142b028421,0x1a8c2c30850c3002f8d,0x1a8216c0c2069141c0,0xf00b22ef1c2c021438,0xe301a86a023452310a1,0xc51c1b404bb1c1b400b,0x6b2c313806e0c2a81a,0x1b830850ba644e09883,0xc22261ac141e82841b0,0xaf069143e028421bf0,0x2],unpackChunk 7 [0x2f820031c82590ae,0xc2bc20691484001741d,0x2c3082bc506706a30b0,0x580016707f602fc590c,0x83c]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b103 : List Row := [unpackChunk 24 [0x10c00be0031c8259127,0xbb06108300520300a1c,0x6a043005d018410c04,0x2e180bc1fd082885062,0x6a2a713807a144c018c,0xfd06a30b0c20a214a0,0xc2c3081a5206c082885,0xf901819082e07f4184,0x4301ab81841077182e,0xa0610be06b0b8372061,0xb832f0600be06b0b826,0x6c3730e52a707e06b0,0xc23c0e52ad1bf1721a9,0x2d43946fc21721a906,0x801b130c1b01e850b86,0x214e120164082e08f41,0x64],unpackChunk 24 [0x1b04b850031c82590ae,0x86c83081b02a8cf0808,0x163399083d4e08cf430,0xe64216c399084ace642,0xbf381b0706e3821cbbc,0x187262382f8c2ce6421,0x20f5399082e0506c074,0x63399082e0507107464,0x84ace642141e1e6421,0x2e02c02345342b02919,0xc1acc06c08d3429d908,0x13806e0c79],unpackChunk 24 [0x79c50ba3431c82590ae,0x6764c2c3081a4206c08,0x828020fd6c229b0850,0x40be30b38706c06e399,0x4216c399082e0507007,0x83c0bbce64214381e6,0xe0c2a81ac1a4508c0a9,0x85281a8c0a12c72b806,0x141e81e03c01b83082a,0x2a59086fce648986b02,0x2d0b1c21ac0a214a08,0x8014e040282f9e3],unpackChunk 24 [0x30000741601c8259136,0x30041859401d47c108,0x1d010c0381ec1c013,0x2c88b43899082e05,0x30060b900751f0420c,0x1d010c0381ec1c013,0x2904a83899082e05,0xc010616500751f0437c,0x7404300e07b07004c0,0x5018720716420b8140,0x130300418c9108401c,0x78083181f05c84d41c,0x1e0c0c61060b918751f,0x1908501e0780c6381ec,0x181fc3999082e0cc04c,0x3182d04280],unpackChunk 24 [0x184628607f1c82590ad,0xe0a4086077140602a4,0x2800a923318280318a0,0x2bc8b838820c2885,0x30060b900751f0420c,0x1d010c0381ec1c013,0x1c050df41c59082e05,0x6a0e7c1c001a8181ec,0xf509c24262fc1400780,0x3f41c001a8006061cc2,0xc05029410018c284484,0x70043004182e412380,0x815814007804300e07b,0x4106d000387a82f4223,0xd4af40008001504741c,0x7004f18184d],unpackChunk 24 [0x1e013ce11d1c82590ad,0x6d00020106c06d00050,0x6d37737600d06f06c0,0x61021c1b01b4030806c,0xb3781b400e21c300a1c,0x3c1d9f00f2e87c03c00,0x14f30807000f181edf,0x46002a41e1014300a50,0x1651380e30a5070041b,0x1f5e006a050180a4042,0xc1c003c00a207400f38,0x1c03ce7c106d004b01e,0xfb0740c028706d00c,0x106d00],unpackChunk 24 [0x500f003c1d1c82590ad,0x8e13806e0c1ac530006,0xf02881ac5281a803c2f,0x1ec19c1303000187ac4,0x81ac2e05001d010c038,0xbc1998001d83c94dc1f,0x52141cf06b0687c1902,0xe07b16f3210c19060a,0x881f81ac501e16f0c19,0x70bd0f905000039ac03,0xc61100e26420b81402e,0xea296003b4ab80041b,0xe0600be0f326406506f,0x42141fc006f0f964004,0xe90630691402a00f30,0x1e01081f82c19428005,0x5431000020131000018,0x3b863073106803],unpackChunk 7 [0xc4000801901c82590be,0x364004881ab0c190a20,0x4000e30b9007002a5e2,0x88e1f13d0a50f9042,0x6b145f450180a912]].flatten
def t98 : BT := .nd (blockTree b102) [7,63,1986,30852,233736,1721376,1760301] (blockTree b103)
def t99 : BT := .nd t97 [7,63,1986,30852,233736,1197088,1236463,1721407] t98
def t100 : BT := .nd t96 [7,63,1986,30852,233736,860688,1725472,1726434] t99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b104 : List Row := [unpackChunk 24 [0x1400381f501c8259136,0xa207b400140203e4,0x382943e47004b01ec14,0x348400140203e41400,0xf20f800250518c1d014,0x2100121c50c190a2100,0x80f9001ac2c00141ac5,0xf00a50f90500000fb07,0x14d140002a41c014000,0xa08d302a8214d341b42,0x45082d4506c06e1c50a,0xf20f82c80f20f8081a,0xa0b50f9050002f8180c,0xfb481b46b0506b06914,0x20690],unpackChunk 24 [0x9082e050101c8259127,0xbe06b2c1841b0706e39,0xe237864214d0740eb0,0x1ec142907a1800a90f6,0x762803840e60f93c638,0x84108307b201a000610,0x100107b060043072281,0xff1f31f214a004a1906,0xe51af1b80764250830,0x217f1a41711b11701b0,0x613ca8020c1e819851b,0x1e04300038ad02f590,0x1e400a00e601899085,0x48d04e01e85f4500188,0xe418020c2885282846d,0x8e0e07d0712b604300c,0xab0ca001a830030610c,0xa20710400a0001ec30,0x1843280],unpackChunk 24 [0x2e01ec00a21c8259136,0x81c47004b038c1c0100,0xca0000650610c02383,0xa001ec30ca359001ec3,0xc306d0e20c3f8328c06,0x7b1d04830ca099001e,0x16907b20184328e004,0x8f06d0e2382ac31470c,0x6b2381001ece0f34123,0xe0403fa381014b4e040,0xc007b29e0610ca35],unpackChunk 24 [0x18432800fb1c82590ad,0x4a0000640610c3c038c,0xac5c8798c0e91a235c1,0x4e0389b26517206e1c1,0x2882bc4e8b14a083a0,0x650610ca0be7923cb1,0xd06c06629c06614a062,0x6b0660e206c0660790f,0x762be1ac13a45206d0,0x7801ac5c81e82bc50e5,0xc6ec5842bc1e49441bc,0x6606b1724c80660aa0,0x10c5801d8b060066683,0x8d426310581d920a532,0xaf146882d83941d852,0x6b17207a],unpackChunk 24 [0x3941d8528c1c82592fe,0xc213007a0af147982d8,0x440c3e42bc7806b02b,0x6506f0a75400ed001,0x80420c012e641842a0,0xd2020c006c2020c00,0x102501b01b40308083,0x7c28831000407350c40,0x28e0420c006c0600c00,0x47c1083000074078040,0x41c013030041859401d,0x381ec1c01303004ec2e,0x913012a6421407810c0,0x4110307104201600107,0x83004b990610002000,0x1],unpackChunk 24 [0x30000010c4c082590be,0x20c0348083001e0808,0x31000409406c06d00c2,0x51c300a1cc400102b94,0xa381083001e0180200,0xc0002a01e010053810,0x13030060b900751f042,0xc1c01303006a42e41c0,0x13c6421407810c0381e,0xd0e304206401600107f,0x43e4109001640a8403d,0xec1801843062280042f,0x434a912a042001881,0x37900f744c0108300],unpackChunk 24 [0x20c00010d0dc8259136,0xea181e011031250af04,0x64184606506f0a75400,0x8083180201e020c612e,0x9406c06d18c2020c634,0x34e0c607c2883101840,0x7c07807818a381e06,0x62a218751f07808318,0xd82941c01e0c0c2ec61,0x1e0318e07b078303187,0x8004332512a64214078,0xa81b01b463080780831,0xa1c1e020c60010cfa04,0x10fd320078182c0318,0xc1a01986c018430620,0x44],unpackChunk 8 [0x8001404dc19882591b6,0x4d7044035387c598501,0x9920800441a90754c1a,0x506f0a7128584b8bfc2,0x1bc60600be0f307806,0xea284a00236070001e,0x1842f81008a8506506f,0xc406080042a4]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b105 : List Row := [unpackChunk 24 [0xa0600010c198825907c,0xb50a131b31018234285,0x1879060b40ab07c2820,0x6f07004c0c2fc5000,0xc0c500d50c0c2fc014,0xec600206f06d00614c5,0x300518407c282d0c402,0x8184c1802c808614520,0x7002a41d01c000612,0x430bf6800a2165070,0x42002a5018200e0a407,0xf8c0a030b0c28820691,0x2a107000f006742f42,0xc500e16504c402fda01,0x82e05004ec3e41402f,0x4b411031ec0af378645,0x2c0],unpackChunk 24 [0xd0b00010c7b082590ad,0x800f01ef0b00e006f12,0xe53000b20b010206f0,0xa381083c07bc00e0,0x17b07412d0b014e0b,0x30018294012d51f0420,0x1c04b42c1b941ec4c41,0xb012d140784b42c0e7c,0x7b382c04b4a0010710,0xd0010c18740af0b042a,0x888800b0061d4888012,0x1030f30af12d0b0061d,0x1bc29c2f15003b40041,0xc10018c79c012706548,0x301bc0069347001a401,0x4840881230b7001a4e,0x0],unpackChunk 24 [0x1f0a0010c3cc82590f3,0x6004006338c06001238,0x8c00a10740403859ca0,0x11c2dc0063502e41001,0x41c010b90018c418594,0xe7c1c010018c7dc29,0x6804a42dc5605001d01,0x693470400630010c,0x7b541d180010c4c4af,0x2c04b418773790ac063,0xa11cf0750c1a09c0a8c,0x128582f0bfd20800441,0x448011cf06506f0a7,0x8d0a14c73c18080073c,0xf500438c06d0a31cf0,0x502a400ab1ce07c282,0xb74000b91868c01c408,0xdd132bc3c550f0],unpackChunk 24 [0x70800a90c1a0825907c,0xcf142002a403ce0a60b,0x1901bb0b73cb1c2dc2b,0x337b0fe04c4060ee000,0xf1e82391321cf08004,0xab0800430a507f2c42,0x20800786410a007e443,0xd10610661431e020f0a,0x440c2e01e46c19001a,0x10750c2ec10c0601ec0,0x6c07422048200110684,0x100041cc1941bc18d62,0x8d28180406d],unpackChunk 24 [0x22823010c1e48259063,0xc201406506d06228188,0x3931650a260299019c1,0xbbcb0c2bc28850800a4,0x8061a04c40000640388,0xe91290430110611b50,0x20010c190108000112d,0x200ab1ad06e0a404994,0x441806d562c1888f973,0x20010c1f83f81080062,0x82c02b8df07b82b4adc,0xd06d84e473c3ac9902c,0x64038900b4182982,0x411030b80af04c40],unpackChunk 24 [0x1d000440c2e08259427,0x4006506f0a706326c54,0xc00080420c012e6418,0x1b01b4030808300d202,0x20c006220c40010250,0xc007c29431000406d5,0x100a381083001881802,0x82e410c1b0001407806,0x4201807b07004c0c01,0x389908501e04300e07b,0xc60181b904c40000640,0x830010c4b4bc01c419,0x4e411641960a4044d41,0xe11390f918006223e5d,0x12d1d47c4b42c035691,0x261041d431b922d],unpackChunk 24 [0x4f020010c6e48259063,0x821c6d541d65c0041d4,0xd541d60625d0a02d01b,0x107359723310370dd06,0x610112038962c41b400,0x583dc49849570859190,0x25c200113c00144e507,0xb00420c04418141d606,0xd4317c0011031670fc1,0x59c2001108c82801dc1,0xc0043902801dc1bd65c,0x17d0a0077060202801d,0x1dcc06c0a016a08d06a,0x82889a4998a082d4af8,0x4d00a0077080182a45d,0xe3],unpackChunk 7 [0x1dc200e0c3f082590ae,0xa0077066142002a4280,0x8005d0b10a00772c70,0x7706e2c440ac4f077,0x4b01310000184ecc0a,0x6606e2c910a080044e]].flatten
def t101 : BT := .nd (blockTree b104) [7,63,1986,30911,233736,860688,1721376,1834412] (blockTree b105)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b106 : List Row := [unpackChunk 24 [0x407b080043f082591f0,0xccc83f8aa0afc1b8b24,0x16a341b07f41dc20010,0x771000433fb2b51fd,0xae33727d0771f01390a,0xb46f8c06d0a00b20b00,0x1dc40010cce0ad4af84,0x43f873c2806c07b8280,0x2320a00770010750c68,0x7706f597167080044,0x6a4840a00770010e40a,0xf81dcc06c0a016a08d0,0xc4c2801dc7e0018480a,0x42002a42801dce0a613,0xa00772c70a00772261,0x44098cf07708005d0b1,0x820010e6302801dc1b8,0x6606e2c42],unpackChunk 24 [0xb1120800468482590be,0xafc1b8b101ec1bc1b8,0xf41dc20010d9c83f8aa,0x41390a0077119cc7b87,0xb20b00ae67427d07733,0xb81dc28046751ee0a00,0x59c4dc5b073c280bc87,0x901267c1cc522d0010c,0x183d420500c191f0136,0x20010651ab0644da000,0xdf064002801dd106f10,0x7c2801dc05c0181407e,0x1b8b1170802fd17c276,0xa007706e441bc3c83e0,0x1aa5070625c20607c00,0xf12c23626317c017006,0x1bc05000411031670a,0x201083004b990610,0x20c0348083],unpackChunk 24 [0xb80c0010c59c82590be,0xca20c400102501b0598,0x400a0080147002890a,0xc04c0c0182e401c051e,0x650b90420c00e30a512,0x4300e07b07004c0c02,0x62e0001744f1908501e,0x8109001640a8413c216,0x3c83e01b84083a8de,0x610c188a0010bd310,0xd4e44a8108006207b06,0x37b22d3540420c00010,0x808318004367812a083,0x8882c04b4187822207,0x3fc07f00f7438c1011e,0x7f49dce0a61fd080043,0x0],unpackChunk 24 [0x72020010cac882590ae,0xfe0772028850800a907,0x2901dc80800433ac0,0x10d1e888c1dc82c2,0x20c598015437c0420c,0xe1642001ec3859002c,0x10602080800430e607f,0x42016001404f01c8826,0x726404400440b31f10,0xb06800022a1350010a0,0xe930006807704994106,0x81a00341b420680000,0x25c21fd1aa06c00c06d,0x1a11206d485073d606,0x6d072068006f81b4c0,0x1f8200506d0720c190a,0x42068003c4],unpackChunk 24 [0x6044004398825907c,0x7e2141cf06b0685cc84,0x57c1c80446f9e0720,0x1a001858401c0502dc1,0x400b7041a00384c0130,0x8803c0050ac5b9906b1,0x20010c3e81fc03ce9c8,0x84c320f58189753a20,0xca981fc10800624418,0x80010750c307f202001,0xc806f5c69c2001108c8,0x6a0722018072000429,0xc2001829cc3c816a08d,0x839],unpackChunk 24 [0x80a21420030c82590ae,0x481020011600b120b0c,0x211104a86d08108b44c,0x28c44a41b4204172131,0xc8dd00107507f0b320,0x60bfc1b9d0800441a92,0x80e206f1210b675607d,0x1106020816a44004480,0xaa205a9108d0a10722,0x700613e0a10ae441a8c,0xa9205a8e0a62000b407,0x772c7201dc28850800,0xd131204080048b82c48,0xc6d08104844c481a837,0x1075742c480a110b8,0x6e0800441a120f],unpackChunk 24 [0x3d5808111d0c8259322,0x439083c3881bc2d84a0,0x8d0b520f0601c83c00,0x5029c431b20f3330a3,0x483ce0a620f4060e91c,0x20f2c720f0a2142002a,0x40a30a144200137e0b3,0x40f21312028841eb1b,0x41d500b30642004482,0x1789106044422200100,0x43d585d0a41b8408022,0xbc2d84a1606212a101f,0x106f1818480be043881,0xfd001bc3a8a5c00ed00,0x94081e80041942f810,0x50df403042d420c004,0x1c8800406],unpackChunk 7 [0x830408d0500c82590be,0x2c004c041420b510c6c,0x1f1050b405800b313b4,0xf303f4000804c00607b,0xc0fd06407700d06]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b107 : List Row := [unpackChunk 24 [0xc2000801900c82590be,0xb94870610fd001f0a50,0x3042d437d0801055000,0x2a5e061040281843f40,0xe0a40400a27c037e00,0x206b02142002a480020,0x3983842f8c0b020c2c7,0x61aa20c191080048b0,0x10f60b104c1405910,0x9e82fd16790bf123002,0xe9740041d41d41881b9,0x295b83a428c8aca56d0,0x1bc48570441e40a12a1,0x4206706e2801c85073c,0xbc4842d9d06323406e7,0x3881b81],unpackChunk 24 [0x1e510440750c82590ae,0x90a0298a0010b406504,0x2691ce6d46010a72612,0xd0cb0032141cf581d57,0x6e4421c48c2dcb3082c,0x2881230b70721c19c40,0x707206e48707222606e,0x1c81f9e44181401e44,0x34a8c2c446842147932,0x85073d0b8c8c28c1d57,0x7d5cc16a0a306e44220,0x6e44220285607507b0,0x7207e4418020a10a1],unpackChunk 24 [0x85c18010750c82592ba,0xc051e2141cf0ea0750b,0xdc006f581d5718de941,0x39e06e4421c81623c2,0xc2a4b142003a021083c,0x14a8c1ac2a4b1c1ac2b,0x1f883c2dc1ac8984857,0xc1ac4842d972c7f4780,0x80055b42cc1f883c2d,0xa0a1455b84c428c1b91,0x41f49e81b8b30005e42,0x4430e206f0ac58b0754,0xc58b075441f4230c8c0,0x44ec5b5742b0e206f0a,0x884984d81ec4944f01f,0x52290e30e0583dc1d44,0xac58b1672cd00106137,0x3428590614470e206f0,0xb16d5d4ec3881bc2b02,0xf712212613612513c13,0x8473c6b50bc38c38160,0x706e740044110a8850b,0x3884842d9d06316],unpackChunk 24 [0xad014411040c825907c,0x418cbfc1b8a7420016c,0x881bc3a8a0a71210b67,0xd0800562b41780511c3,0x42d9d0630bc42306e29,0x4470e206f0ea2829c48,0x1b8a080042d06a41e01,0x6f0ea2829c48418c9e8,0x106f1a90510c10e20,0x3a8a12107623406e282,0x11a10510cda83881bc,0x750fc0f522006e0806,0x59c1b80394f140e206f,0x770a11c3881d41ec1fc,0x2c200012f0be0f30510,0x1d512342cc1662cd166,0x8b0819c3881bc2b162c,0x6e2c19c19c1b],unpackChunk 24 [0xb0720800440c82591a8,0xc6e8b4819c6e8b2819c,0x744c8b4c19c4c8b4419,0x86418404482c2c5d2da,0x5108d0f507207e44180,0x2a00510c3881bc2b01d,0x2dc3881bc2b01d5108c,0x6d5c242c0473d12048c,0x12212613612513c13b1,0x85073c38c38160f7075,0xb406f0ac58b075081bc,0xe90ed0ac58b0750670,0x2dc3a43b560750720b4,0x81f43d41f17288e448c,0xe206e581d43f01884a,0xd0f507c5d22390720e9,0x81b960750fc06212a07,0xb56075443b41c83a438,0x31be0be0f30e9137783,0x3a44dde0ed581d41f5,0xc480e90ed581d5a5085,0x106144a06a0e9581d42,0x0],unpackChunk 24 [0x30c00510440c82590ad,0x42e172be04a0601c106,0x5070947885073c3a81d,0x50f444200653d04744e,0x540e90e206e06f58b07,0x1255c23240610be0114,0x38d62c3dc1d43d11126,0x41d5106120588f0b704,0x6104201150200e5400,0xe864005106120f08e,0xa92d406b1f30a958508,0x7e4450a106b1f31730,0x5c45c0189714242d080,0xc2dc1ac2886c84842d8,0x745c45c172ca901f883,0xe20f0b706b1b21210b6,0x16c7ec109944507407,0xe206f0ac58b0754420,0xb16d5c242c641840448,0x7512212613612513c13,0xb885073c38c38160f70,0x2b162c1d5107b001590,0x3881bc],unpackChunk 24 [0xc9064400560c825907c,0xc4944f01f44ec5b5708,0x583dc1d44884984d81e,0x30110010b41b30e30e0,0xc6d11080050a0188044,0x80184044722d0a2441b,0x1dc408004ffc2cc0042,0xe20a0077119f06d0280,0x2b40b10420c000167d0,0x2e88112944c48102001,0x8d0a122e50180751804,0x37f06a301b141ad16a0,0xc2e20b9705a8037f0a7,0xc2ac1f48908913002ed,0x3d60620ba07f1b80765,0x241d801c1d8e0c8],unpackChunk 7 [0xb242001f410c82590ae,0x1083003c420c04480a,0x382ad506e2420099029,0x83d60620ba0765c9a40,0x740200288290]].flatten
def t102 : BT := .nd (blockTree b106) [7,63,1986,233736,260492,883348,1721376,1722338] (blockTree b107)
def t103 : BT := .nd t101 [7,63,1986,131072,860688,1721376,1735844,1834412] t102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b108 : List Row := [unpackChunk 24 [0xd24200be010c82590be,0x6a1c1ac18071ce7071a,0xa9c29cc3c71ad08d0,0x82b84c70f07070fb707,0x7e0650420c000187907,0x2090777114207110806,0x1a81ac1a01807310011,0x6045900a6cc3cc41134,0x1cf06b0680b65c7f9d0,0xe8400ad0a907207e214,0x1120b2421c1b01ccb80,0xba07d5c20e506c06d0,0x16062],unpackChunk 24 [0x1a93082b410c82590ae,0x48b4b23b003943a02a4,0x1640020d120b2421df1,0x195a1085073d60625c2,0x180708301120908000,0x1752c9081b02841ac1a,0x106a08301120b241cc7,0x780a108301120b24207,0x2c907f0ae20b241fc20,0x908300cd41b420c0448,0x680601c20c044824235,0x1120b24207006a06b0,0x2c0b241fc20e00f5083,0x2c8],unpackChunk 24 [0xf1af0e00010c82590be,0x430020f04540f00b007,0x8c0a106c06d00cd81b,0x706c06d0112048c2dc9,0x432420ba646a84e0180,0x1120898b081e81a804,0x10e50a12c256f06a083,0x8dc42841e020c1cc63a,0x1888ec18028c1b8b0,0x85073d60625c2164045,0xc2b8706e2c1cc72c20c,0xc01b86bc82c19c306e2,0x9fc41230b70721c2c82,0x5d040be11],unpackChunk 24 [0x1b818820010c82590be,0x8a1c1b8b06d1c2ac288,0x8870a20a90fd1c2881b,0x926e0c1b920c48c2883,0x478c83391048c98430a,0xa945431016d1c8502a,0xce833100a92f920c400,0x806310c0a92fa1c2a4,0xa94b11c1ac1a02a418,0x40a30a12b9502a840a2,0x42a4ae942140a94c821,0x1c85060a90e75085028,0x80a90e8],unpackChunk 24 [0x285a8020010c825907c,0x509c30a91b20c633c0c,0x17f1108840a933d0c2a,0xe0c00ec0c28ca8c3684,0x3a00c28da84316a33,0x11090442310de041b11,0x60625c1cc5902c44425,0xf507f5c2b87c485073d,0x9c1a885073d606223f0,0xf381b920c48c2dc1c81,0xb012d1a],unpackChunk 24 [0xb06d0620010c825907c,0x81f5706d16408301120,0x3e60a1581884a82e88f,0x1c9000f9c1b41c90011,0xa06d072068006f81b4,0xf590720680601c1c830,0xb49906d003881b00443,0xc06b10600724004482c,0xe8e0400626af0610420,0x318187b0604302bc061,0x108300187c06007808,0x110600420c0061f418,0x701d0601c00630c1083,0x472a100cec722b00bec,0x2610108],unpackChunk 24 [0x3002a910010c82590be,0x81b0074180be41a88b8,0x5c7f8074be81b0074ce,0x207e2141cf06b0680b6,0xc8ac2a4bec774180307,0x842a508472a10a933b1,0x40b111a108502a53209,0xc28c28560625c206c22,0x3d60625c1cc59085073,0x10a90420c0441808507,0x625caf89fc28c908d07,0xc04418085073c9fd60,0x21b80765c207853e042,0x8a9085073c5a82d1606,0x23f0f507f1b80765c2b,0x20c04418085073d6062,0x48c2dcc06c08d35504,0x6c06d0112],unpackChunk 7 [0xc8420ba3410c8259063,0xc85073c6b45a828d65c,0xc9427f2c19c70a32c21,0x1b8a0c48c2dcd9428c1,0xa90fd0c]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b109 : List Row := [unpackChunk 24 [0xa94423410c82590f3,0x9a1085028c2a5350c40,0x242301c04a03011281a,0x18972be3702b82a20a1,0x603a04311f72602a258,0xd970838089010830110,0x120f0f0581882e86e01,0xf044e3a14320f01af06,0xb090ba6c908c3019400,0x21c28560620ba07d5ca,0x81c870a12c19c70a12c,0xe21c2881b8a1ca881b,0x94470a106e4870a206e,0x4285a0c2a41a931c00a,0xe81f57082e86a8044a6,0x1fb0ae582],unpackChunk 24 [0x1080441e810c8259127,0x10cc2e81f57062086a8,0xd0d42885281a86d50d,0x65c7f8074181106a011,0x7207e2141cf06b0680b,0x382e81f5706d0620740,0x5283901c801be7c1011,0x1c8180e0400a00af00,0x1d08e81002a91781a,0x4418085073d60625c2,0x818970800b22370420c,0x420c04418085073c05,0xf581883d570800a8237,0x8e810830110602141c,0x8085073d60625c2001f,0x20049c8dc1e020c6441,0x99485073cd9160625c,0x410d860a65072625029],unpackChunk 24 [0x6b420180a40c82590ae,0xc2ac50800651ad39c50,0x1e807e0864450a12cb0,0x60625c2002bc8e86d86,0xe20420c04418085073d,0x38ad072a00b208017b0,0x1f570800a113c002c91,0x108006244180758188,0x1d606207d5c2004984f,0x1940e60074404e1071,0x70b26029940b740008,0x74471c93000e41ce7,0x2ac71471c1c8350708e,0x502a531c72cb1c],unpackChunk 24 [0x804450140c82590ae,0xc2341d141c180e0070a,0x1f75818973029540a31,0x85073d60625c00b342f,0x1d88e81081a0044180,0x8081623c2dd60625c20,0x1860e6120081a1f441,0x85287fc68c589001d08,0xdd000a742a48d458901,0x2ec3a5406e602985882,0xd001d0a2126162001b8,0xf0074400382982d,0x290c4004400770a9043,0xa1303011201b8908000,0x2002419c7001b8908d0,0x2dc1b8908c0b5303011,0x3c],unpackChunk 24 [0x1b4644c0060c82590ae,0xb70162c1d41897087c4,0xb0671cb08320588f0,0x1b81f0a20f0b7401c88,0x692c907b51006e4870c,0x50c2cb1c20af2c520f1,0x72058904c8310002a51,0xa104006206706140068,0x6801120184307f48a0,0xb07512a07f5d2225267,0xa10600611a51fe0d000,0xf8c7d11428413000622,0xd0e507e3000a92c2a81,0x4c0c044180130314616,0x30300be418007418070,0x1],unpackChunk 24 [0xdc02fa0060c8259136,0xb706b1f85c180a8c131,0x8d37b07e26720588f0,0x23c2dc1dc28d62c1d57,0xa1581d4189730594816,0x12116707f5ca0889000,0x148a785881842dc00b4,0x800a907106101138306,0xe31bb00744e1620b70,0x10605070a2581897080,0x9708013c13c0420c5f5,0x19473980ba5075818,0x108044506a2c40a2142,0x819401083ce0ab07d07,0xc00b00c04470ab0803,0xb07126d080389901881,0xc00f00a20fd20f00e0a,0x10],unpackChunk 24 [0x83c00800a20c8259127,0xc2004b01c410c044184,0x70200e3819070113941,0x9b43c02983ed33662a7,0x400770a42772b870aec,0x34a0c04470800154004,0x44712308c6430111c2,0x830671021083c2381b4,0x109b45d030be1048c1c,0x1210a],unpackChunk 7 [0x5a41ec200e0c82590ae,0xc74004472c40ab1433c,0x2c446842074]].flatten
def t104 : BT := .nd (blockTree b108) [7,63,1986,233736,860688,1721407,1735844,1834412] (blockTree b109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b110 : List Row := [unpackChunk 24 [0x6b44500e0c82590ae,0x680f1001803043002c0,0x16a0a308d13b07220f0,0x101129e0a131820f1ad,0x585c2003ec1c420057c,0x5c2003c04f010c04418,0x2f010c04418482bb3d8,0xc1ac506c06b26a001dc,0x44564b105080001902b,0x564b103b0508d06506b,0xc2dc2a8508c0a906b44,0x1230b72c70b706e0c48,0xaa06b44506a],unpackChunk 24 [0x4e1106e3000c825907c,0x420a60af245083e0290,0xaf24506706a2c40af2,0x48c2dc2bc50720a12c4,0x600b72620c48c2dcb1c,0x5c5d018083c1fd70be0,0x40a206614a06a20f07f,0xc284b106b0b15206a2c,0x1a724b20f0a21a7141e,0x83c2dc288189714590f,0x661691b31c19850c780,0xaf24b1c2dc1981b870,0x660aa0c2bc1ac9448],unpackChunk 24 [0x20664c50800c82590be,0x42dc1b8180199a0c816,0x3c2dd72c180c90588af,0x988716925a88724b0c8,0x81624c706b4430b724,0x2bd0b726206168417f1,0x70771fa5cb0671aa162,0xa70430110be07420f0b,0x1fe0765cb481d0214a0,0x1ec2f81ac4a91372074,0x8cbc1ec2f81ac4a89a8,0x80e641ac57c1f81ac4a,0xf1c4e1106e781f81ac1,0x625c508d2370be06b2d,0x20f0b70770a20ec0],unpackChunk 24 [0x30a35cb08d0c82592ee,0x6ed909115e20f0b732,0xec2882a81884a971423,0xe23b2b80625c1b81808,0xc6006401fc88c28572c,0xb43f40754fc1301901d,0x52bd5c20140bd04c401,0x81c4106c06d01106037,0xe07100f44e20f0801,0xf142002f403d13883c2,0x641012920f2ce23b20,0x16441a88b158013000,0x183f400f62a104c077,0x7512207b5c6110c0131,0xec5b57015841e010f70,0x4882e04984d84944f04,0xe00ac58b0f70750f444,0xe060fd17c0400e306f0,0x60bb07b040598183f41,0x7b050002d8288294101,0x5000e0],unpackChunk 24 [0x1882e970064082593e7,0x6225700a8c6003dc488,0x1f1183f45f000750a40,0x5f006848429018895cd,0x210a40625cc164183f4,0x750625c22a4183b801,0xa2252141cf18013d58b,0xc1b46ac190b0f507f5c,0x7f5d22a43a237e0fd0,0x3185f1000b07512a0f5,0x13102640110e523626,0x31019a06004c4004c18,0x200e13c180002885bc1,0x5001106123c1230185c,0x8c206212a5c508023a0,0xc1c48cc5cb0e523c1c4,0x2a441859084a8507b23,0x12a0e13172c5c5906b1,0x18448c2ac1fd728200e,0x7d5c1ec39448c1fd748,0xa0344a0741ae06212a0,0xa08037c04007b7c1841,0x230b70af0660a407614,0x1e01],unpackChunk 24 [0x2dc1d8b282008259127,0x230b70630764829448c,0x1720af0ea61114a13c1,0x4f04ec4d582d256206b,0x4a0858c5f84984d8494,0x17a1ba1e01ac0af4381,0x8e9f0640130010c70b0,0xd5003a800411031c2bc,0x4b99061001941bc29,0x3001c48083000201083,0x6c06d00c2020c034808,0x409406c06d00e9080,0x710600c007c288310,0xb207804028e0420c,0x757e7c01d47c10830,0x381ec1c013030060b9,0x6421407810c],unpackChunk 24 [0x189708004317a2592ba,0x420c04418085073c058,0xcc50010c70b01611ba0,0x10800791c7e5f064001,0x418400080010440c1c4,0x2020c00080420c012e6,0x30808300d2020c0078,0x1b01b40429201b01b4,0x801470c02873100022,0xe04028e0420c0078060,0xc10830000a807804014,0x60b900757f7c01d47,0x7810c0381ec1c01303,0x64214],unpackChunk 7 [0x4000041fc7161259136,0x4078c03dd0e304206,0x610ca0010710f90424,0x10c4c04a8108007b061,0xbd0800432230420c000,0x2141cf0]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b111 : List Row := [unpackChunk 24 [0x20c00010c7322259136,0x50c43e410900101e304,0xc048158c10830031cea,0x70af06c06d182fc1cc2,0xc29d5003a860780440c,0x83184b99061181941b,0x808318d2020c6008078,0xc406102501b01b4630,0x28e07818d383181f0a2,0x1e020c6001f01e01e06,0x860a51875a07c61d47c,0x781e0318e07b0783031,0x318004312512a642140,0x8189708004337c07808,0x780831910602141cf5,0x1e020c60010c71bc17f,0x0],unpackChunk 24 [0x31020010c71bc2591b6,0x73d60625d590c4060a,0x1800431cfc85fcc9485,0x1e060a00c6287078083,0xe41ae3a30610c0043f4,0x7c19000730010c71220,0xe71d0c6b440c1a07565,0xcf1a7105c8298c748a5,0x6c0010a904750e0781,0x1b01b460a13140830a1,0xc2841b01801b460e21c,0x6c06d18c342848a420,0x1d01e060ae28c06a,0xba0c730300751f0420c,0x0],unpackChunk 24 [0x850140c70e42590be,0x81b42846300182a48d4,0xa900712c7c01c00a97,0x53000a906d18284c00e,0xa013806e0c7982a81ac,0xb4ddc0014744f01b070,0xf39f00f19f041b01,0x6816c0420c00430f92f,0xc448c2dc00a30800430,0x6300047a483c28dd0cd,0x1b464481230b70aa26,0x1230b70a3072082841b,0x90a106208c0740a34c3,0xec00744e5070140b722,0xc18800440c713f1731,0xb4c20010c1fc2ac2001,0xa],unpackChunk 24 [0x62f200141d3f92590ad,0x1cc50c70b013f56616,0x2000411031c2bdf0,0x8042068004b81c99,0x308081a00348081a0,0xd88081a0007a206a81b,0x73000680881aa06c015,0x1e818020051c1a0028,0x4014e04028e0420680,0x2068002cc29401c051e,0x1a00182e401d685f04,0x1e041a00381ec1c013,0x1e300f001741c59085,0x19c109001],unpackChunk 24 [0x206828004713f259127,0xcaf0108007b0611b507,0x806d485073c2f420010,0x31d4d45fc1081a00441,0x3bb37d04206800004,0x6b068014d8df41081a,0x335b0440c706b5c5881,0xd13f6cae01e4d6c00a,0xc8dc2d818c6b82f029,0x85073c1bc29c1d18044,0x41bc3a8a0a7074003b4,0x13b135610941c81f819,0xe17e12613612513c074,0x141cf06b0680e30e016,0x440c1a0713d07207e2,0x10f51600b90f20a51a5,0xb31600b90f20a51a500,0x38004480110e4c11030,0x5e3c80447430af004,0x7207e453001102ccf20,0xa82b01d42e01f572ac0,0x80b613d07d5c0050c83,0xc706b37e07207e06b06,0x1cf07a06f0a75580440,0x1bc3a8a0a75400ed214,0x1c81f8194],unpackChunk 24 [0x4d580010c706b259567,0x7e12613612513c544ec,0x3c1ac1a130e30e016e1,0x4882c05881c81f88507,0xdb00106a0736c11031c,0xa83f87b0221b063741c,0x307339b4c66c0076282,0x470b90f20a50800430b,0xb10440c1a0716c4ce4,0x44da0010b512016f07a,0x1d992420db06375f06,0x68e06d0644da181b5f0,0x731410c3ac8b01913,0x1530010fa0e67c190,0x7314e2817431387c19,0x4805bc11530440e87c0,0x487c19136878c0043a0,0x7c1900153500073385d],unpackChunk 24 [0x50e70010c70b02590f3,0x9f0640050e851f0644c,0x6860e97c00760a74c22,0x616c064005383a41900,0x5f0644c294004306806,0xe43c829420010c1a04f,0x47c191369150cd4cd02,0x602ef33607b07460216,0xa81a9308004307f1f72,0x5dc9ac6bdf06401a442,0x81a074334da6c00431d,0x54c00430e67c19136,0x431d0a89b06bdf064,0xa507a0681ca941cc56c,0x1930010c3981b01b5a0,0x10c1a01984f41b01b45,0xd981b01b5307a0a500,0x681a071e20731c4884e,0xbdcafc01530010c2c53,0xc1a071e21ae7c190500,0x7a0b90f213e0810],unpackChunk 7 [0x140c1a071e22591ff,0x83c87dca94191368c98,0x74322c0ee064682e531,0x4c0043a1f140073481,0x400431d2a0db5f06414,0x1225681bb4da17507a5,0x1d83c868cf001cdd0c7,0x640fe07334]].flatten
def t105 : BT := .nd (blockTree b110) [7,63,1994,233736,860688,1721376,2066299] (blockTree b111)
def t106 : BT := .nd t104 [7,63,1986,233736,1236463,1721376,1824040,2066299] t105
def t107 : BT := .nd t103 [7,63,1986,233736,860688,1234989,1721376,1735844] t106
def t108 : BT := .nd t100 [7,63,1986,30852,260492,1047452,1721376,2057776] t107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b112 : List Row := [unpackChunk 24 [0x50630010c71222590be,0x1d1f0640734c8001cd,0xa95601d95a541c1d005,0x1c883c1a130b97c1cc2,0x81a02a05802e53182e4,0x4bc2a516207306b1407,0x1a072a50640730010c7,0x817431bc7c191a4c2f4,0x10e87c00731ef14e2,0x433332ab7c1900153,0x4c0010c3cc732506a08,0x2230b90f20730aa0fe1,0x19c2a130633800431a0,0x930b90f20a5069342d0,0x4d80010c4dc1a04f41e,0xf0774d840499f064077,0x130760f20e911d0c6f5,0xb90f20a54c1d449819,0x741e89ac29415840a9,0xd10010f907a042d1978,0x1600b90f20a51a5081b],unpackChunk 24 [0x70475040c1a07259127,0x141604c2e42a0606006,0xd01590d018530b91600,0x47130a506506f0a7581,0x868c5dd30770448130b,0xd41b01b42941e82b42a,0x5802e43c82946942003,0xa54c1801bd30740631c,0x1a508d0f50b90f20730,0x32820a11600b90f2175,0x93063002844ec2e4295,0x67007501ec19c2a01e,0x506b00520a9451c4314,0x1a01e82e5f001d84ec,0xc2a05802e53182e448,0x2e4d06f0c58130b9014,0xc58130b90940c581368,0x9f3852034c2e4a205d,0x1604ce2c8],unpackChunk 24 [0x18532860c1a072590ad,0x220c2a05813002884ec,0xa90eb0671c012c0a53,0x2004a03c8294694200e,0xc81f90af0f20a506b14,0x18051d13c0f20a506b2,0x1ec03c67c19c106c06d,0x6700f381ec107a182a4,0x7c68c5dc2a131901350,0x81f90f24ce0a54c70a9,0xeb647e43c8214013b0a,0x1bb1600af1a528037f0,0x2bc01c050337b0af133,0x811430040015010c294,0x64008007b6410a04c02,0x807b0011030eb0791b0,0x4301],unpackChunk 24 [0xf040014741e472590ad,0x740400b9602dc594061,0x45c03a44a410c04c00,0x1e010165010fd042000,0x140a40e204200189300,0x1404db078413381960,0x4003a800411030eb0af,0x2e64184006506f0a707,0xd2020c00080420c01,0x220c400382500303083,0x1f0a5003a50c20c006,0x28e0420c00620600830,0xb07004c0c000613b040,0x1908501e04300e07],unpackChunk 24 [0x20c00010c5c07259136,0x18294108027a37904,0x7811030b770dc81c013,0x10801e7640007001044,0x404c00a1501501101c4,0x5005010710010a06418,0x2dc2bc1083013001e00,0xe764006f0080010440c,0xe4c001743f04cc10801,0x516626a281bc5945990,0x4c00174cdc1fc5d8216,0xe884c0043061f84a459,0x17828010440c6c02bd0,0xa01e626600a2000a000,0x280014e0400],unpackChunk 24 [0xb0070140c6c072590ad,0xe30a50700a000607,0x39f0a01d689f0459428,0x1402f42802140782800,0x1ec0041c43e400a000,0xf400010c187f0af00aa,0xbc888860a0062808887,0xa00731bd1371e200280,0x99f00521d0c9e1341c0,0x30010e87c191a4c3d84,0x1700141d1387c190501,0x7da4d70f6409e1f4da0,0x6f42bdf0770130010a9,0x30628478530a000140,0x43062885b8800e7c80,0x1fd00e7c7f40],unpackChunk 24 [0xc20000174ac87259136,0xe10080c18a31e137c12,0xdc021d0e30083a70e61,0x2068013001e00514042,0xc88884c004342b0af04,0xb3008743e8784800e9,0x3f4004281900b4c0044,0x805010bd040062005dc,0xb4600b4c00ad1280405,0x9341b42009003a41b01,0xaa06c06d009302a8200,0xb8b16b06d3002c1a820,0x1080141b0300a06c001,0xc18839c18010800620f,0x42001883a018020a84],unpackChunk 8 [0x1884b80043e87259127,0x410057c101316b78100,0x1878c106c001880504d,0x70403838c1c01300062,0x5d2a60af6421400b,0x2]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b113 : List Row := [unpackChunk 24 [0x2a130011ad0c72590ad,0x400011ea07126a4cd1c,0x8d32016e60b704039f0,0x1b83c9d2650a001b9c3,0x56102908017783a4020,0x201041bc1a9e01d2010,0xb00884d01412b2010a0,0xca50280930736c06e07,0x38e0702011818410095,0x4a01f43d4005623b048,0xc004106f788003881bc,0xf4e2010a005e201b801,0x1080583a81800201],unpackChunk 24 [0x1b800ea05d0c72590be,0x280806c182b41b4200,0xc030308af002312002,0x2830859400622000ba,0x80201b0e0120c00fd0c,0x328380201e0e0080713,0xe90c341a88002b0e008,0x4380e00807038028300,0x2319231008c4e00e8,0x8001e8e0050c0283],unpackChunk 24 [0xe2003e005d0c72590ad,0x40062380282641003e0,0xc00fd0c028304028e0,0xaa0c01430120c00e2,0x1f0080b27c020007478,0x7cb8c020b881ec0202a,0x2842e40202bdf18807c,0x4700c0140650420162c,0x20ba1f008002cde0801,0x1c0020607b7c80767c0,0x0],unpackChunk 24 [0xd14030019d0c72590be,0x700400b00fd1402880f,0xa40421650000e30780,0x1d0800e07d782005018,0x320039f07020000288,0x3ede0400a000a0c03,0x14c002908003c1f040,0x88002f8e0a006e0c20a,0x418a40710a2085281a,0x60e32000629438c0200,0x7c0080629c38c62018a,0x10a40640734b20f21,0x2130060f6071064013],unpackChunk 24 [0x1a930010750c72590ae,0x8005606504111e0bc00,0x4c0041946e9d3019c7b,0x18c1f40041a41844e00,0x42a41b8d743881b82d8,0x411040bc6418534c00,0x9d5d3000561a10786dc,0x8106f7010b47014c304,0xa150112c394042e417,0x1b46fcad41e130ad,0xe85190614c39c864184,0x301b014cd65900b07c0,0xe0f3041a820aa1bf2b5,0xb],unpackChunk 24 [0x106e4ca0440c72590f3,0xa80e7380042801c8106,0x7850291e0010e83930,0xe3819c7501a86501e14,0x6a0a9181d140533811c,0xbe005453003d42a140,0xe13e0700010750f1061,0x3e640042c0184108000,0x42644b9906b0801401,0x5a9906100005b1fc07e,0x3c07d13b16d5c0041a5,0xb160f71221261361251,0x8513147ec2b838c3802,0xe90ed0ac58b07d343a8,0x581d41f4c001584e130,0xb40bf007b931c00ed,0x710010a0061001bc4c4,0xa00000418a80],unpackChunk 24 [0x90000418a90c72590ad,0x18aa7d4002e410b71a,0xf1083013001f42a540,0x303014004b1e0420c0,0x13015ede0400a00050c,0x1a9062b1f500062adf5,0xd0a9310013001dc2a40,0x804d41a90a00733000a,0x6d0ee4c39d406c06d1,0x1b01b4600b0e806f06c,0xb51a90a00731ee1b250,0x81b01b01b462fa4cd0,0x4224001b8a06c1ee06a,0xbe144f560a407d5c016,0xa94c72cd0d343b1],unpackChunk 7 [0xf13012d010c72590ae,0xc0003a420c00e50e901,0x90e82020d30e72020,0x1c41b420c04c1b02842,0x8300]].flatten
def t109 : BT := .nd (blockTree b112) [7,63,30852,233736,234760,860688,1721376,1722338] (blockTree b113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b114 : List Row := [unpackChunk 24 [0x7b934b60010c72590f3,0xc39c808300d06d08300,0x24e987080243a080834,0x3802a820c04c1c02853,0x4284ae4c0a10c4b4200,0xe9406c06d013201b01b,0x90e8201b01b4284be4a,0x42a83f8be4cf0806d00,0xa820c007a06d0130ba6,0x78c20f531000c9c9f42,0x93505802e43c84f8694,0x1774c1a839d4310001a,0x20a13002c1a83a141a3,0x1b406be06c08301306,0x6e16b06d06d01afc1b,0x3001b8a06d0c0],unpackChunk 24 [0x1b839ca0010c72590be,0x84b88001b8b0e82034c,0xe206c0130fd643001b,0x306040006e481b4006d,0x1cd306306a0420c06b,0x1ad0180006a06006c0,0x18030130aa06a041ac3,0xc06b5060078083195e4,0x600420c06b60600420,0x30a84c39c1801083013,0x818010800620e806008,0x895e018420a84c1895e,0x80a84c188e981841001,0x1c4294108301306c07,0x801083001e029410830,0x6c06d00c344],unpackChunk 24 [0x6a4c23410c72590f3,0x700a50c006e281b4c40,0xe4003c0381f0420c00,0xb0f006e281b0006a08c,0xab00a08390108007a07,0xe404016b7c100189f0,0x30e7381002802bc014a,0x81004b8e0400e8382a1,0x500501d01c410130aa7,0x2c81c41083013001e00,0xc007801457e7c050050,0x5000140a80710420c04,0x1083013001e14015fdf,0x0],unpackChunk 24 [0xf19401407c0c72590ad,0x78083193001e0651681,0xc03030140140a40710,0x2e5e04614e006cc3185,0xc5002900504b1f01400,0x502bc1c46d861e80864,0x38c1083013001e00500,0x800620a116100ad05ec,0x767c05000b3501c410,0xc2019c0501a860a51d4,0xc7505f05005505f0500,0x48dc006a14394006a2,0x501a801ff074067],unpackChunk 24 [0x40140038d40c72590ad,0x400a00050c02cc0180a,0xc000704300e07d0740,0xbe1f0671c006a0a20a5,0x50c700c1c01ce7c01c,0xedf00700a9de0400a00,0xad0a90070f07c01c3,0x6c50c0029c1b01b464c,0x3819d40078c18405050,0x50ae8e0144ce0142b9,0x504b8e0140e738],unpackChunk 24 [0x5005a10b30c72590ad,0x76071042068013001e0,0x687d3001e1f5003310,0x307004300b905844802,0x478c1c010c006a2331e,0xa9182f41c0130300b9,0xa2c717c7c51d3501a80,0x1f067014002e41d1306,0x12c07b4d44bd7d3515f,0x7b864c00ad0e8067014,0x42a8c0c014012606d14,0xa81b4518c06d3031403,0x6e282a8c4000bb082,0x41c00201a968c180314,0xa8b06d1427c1a93142d,0x81600b94c78c394c001,0x30a],unpackChunk 24 [0x13030130060c72592a6,0x68c30a84c39c3941c0,0x7004c001883a03941c,0x3941c010c006a12e0e5,0x81d01c030a84c1a8fd4,0xa91ff0bd0700610132,0x74c2882a42dc1c13500,0x838c1c41c14193001d0,0x420c04c00780140168,0x31400a4005002e58062,0x42c47000382e41c4201,0xd410c00b00c04c0381f,0x4b01c41c010c0002884,0x1301e0070fb7c01c038,0x2b4e0b301412e3805,0xd06c0c0002981b46013,0x300],unpackChunk 7 [0x1b404cc00e0c72590ae,0xa338300a06c400081b0,0xc00b00804c506a2005,0x30a84c39c1841]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b115 : List Row := [unpackChunk 24 [0x10c012e00e0c7259127,0xfb0fd08015f0404ca78,0xf010c00f01300430000,0xc1381ee06c23c002b47,0x8235c0800bf06b08506,0x13806e06c1a906b3029,0xc2db0af0891421201a9,0xa214a0e4043002f81ec,0xfc5c86a41b0dcc29420,0xf085c86a41b08f02e46,0x5f06c144a970b50a51b,0xa46c87081b04b876421,0x6420e83990839ce086,0x6c144a9712e06],unpackChunk 24 [0x406c4c1b800c72590ad,0xaf64214d0b70be30b7d,0xb8020e7c020019d07f0,0x19c020e07b008190745,0x8dd85001f57300506ec,0x182f4106c06d0130601,0x84c1841c003c1ec0,0x4ce3c007b00e07107,0x20e7d3200183d900af2,0xe16104c4004c0183893,0x4212a1400fd0f905000,0x1edf0610ca00e16e6,0x20af141d1814a00e801,0x17430f912d1e006b17,0xb410830130010e20080,0x20005d0c4c04],unpackChunk 24 [0x85000140431302590ad,0x434a91b50420c04c007,0x1881253a12e30080017,0x61af0780831930010e2,0x600a51a508004306806,0x4c61650670070140741,0x87431f90c2fc2a0581a,0x4c4064c20010b307000,0xa460fd067014006502f,0x2fc5013007901c13502,0x140431ec12d07004c0c,0x982c10f5301e12d0b00,0xd2010162c005d0c3ccc,0xc1a06bc10018930010b,0x328406d0f00b08005d0,0x5802e5300607823c0f2,0xc5dd3440077042cc2a0,0x132068c7f820039068,0x3694c181106a23c162],unpackChunk 24 [0x707d0805030682592a6,0xbb0eb0074418541f700,0x1623224c2e41d420061,0x68c30a80b94d10e53a5,0x83dc4882e97006410d4,0xc3ac1e42b03ace943b,0x106420595d0c7882001,0x430b80eb17f4c200,0x625c20010c88c10830,0x81b50420c0441808516,0xc00438810800017430b,0x1404356912d0420c04,0x431b00fc0ff12d0b0,0x41885d887431e20a008,0xc59c6c0c981dd30800,0x10c4a81082805980001,0xa044e20aa0998280200,0x8020010cbc86843fc00,0x74c200106221d0c5e02,0xa80a00800432f21b507,0x82],unpackChunk 24 [0x59800017431672592a6,0xc00780145010b720108,0x174347812d0420c04,0x2110013a70e612d008,0xe20145011e100874888,0x42b12d0420680134400,0xc0083a73a14c8440043,0x82f55ad30800430fa0a,0xfc10800ba442941ec2e,0x20010642020017430c3,0x6a0ad08005d07f1334c,0xbc5a83ed3080042c481,0x141d1334c844005b982,0x3f4000607820c00200,0x440713c8041d42dc13,0x2014042c4805138f202,0x850],unpackChunk 24 [0x59480806017432590ae,0x238044320280c00390,0x20288a2080a00721cf2,0x31cf1a107b1c8483176,0xe0080a0011299202a5,0xb0f16a202341e0f2018,0xaf82e87b570bd30a884,0x607104044a78dfce80,0x80381c4021138f2020,0x28850800bd20044e3c8,0x10f6403f883cb3883c,0xb94c0184ec8f0ca020,0xa4c20010e60a80fd160,0x30016806],unpackChunk 24 [0xe001a80194403259127,0x743a24c1a82a460fd43,0x80041d47e013004c00,0xd07b1a00bd17b0e40fb,0x5b0fb0800441f80b613,0x802f420b9641840441b,0x1fc00517c2d84f41ec6,0x714c2015502002e5804,0xbd50044e1d40800b90,0x188051138751508012c,0x4400771fc51308038,0x1ee2e03a1002b47f0c4,0x1b40441b5b38206c06c,0xf207b0ba0bd082e41b0,0xc0441b4e0000ba1281,0x3823429c2],unpackChunk 7 [0x20c04d13400432590be,0x1106d23c16238230480,0x3276c256f0e406c06d0,0x29c1e020c1cc63a10b9,0x6c19db6c208]].flatten
def t110 : BT := .nd (blockTree b114) [7,63,30852,233736,1236463,1721376,2095421] (blockTree b115)
def t111 : BT := .nd t109 [7,63,30852,233736,860688,1721376,1721384,2095165] t110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b116 : List Row := [unpackChunk 24 [0x80e44ca0800432590be,0x42a85a0391206c0a216,0xec2e82f45ecc4000fa4,0x12ba1c3e930c4a07c81,0x7186843e839c813e1a,0x9c71a11b20c6843e83a,0x716a0b111a10c9c6850,0xee1281f207b0ba0bd0e,0x7b0ba07f0bd0e80e50,0x1c83005a1344a0e8128,0x83003c400ad06044390,0x600830a84c39c18010,0xd4c1809f810800ba0e8,0x7e06b0681281f20fc0b,0x1f207b0bd08d42f0720,0x2f4c2a11ad16a0a3128,0x82dc2844a07c81ec2e8,0x1d4080502904a410112,0x329],unpackChunk 24 [0x30144405029032590ad,0xef1d0fd407508019422,0x80381c40503e910610,0x4a130800bd00744e507,0x800a91888c05117c750,0x441843bc2dd31621f50,0xba0bd4c2006ed351d,0x813030110a5001edb1a,0x4301107b507080385b,0x7802882e82f450802f0,0x67641ad1142dc2f4b60,0xb038400fd0bd00641d2,0x14c3f47b570bd0f6415,0x48a02e82f530064350e,0x207e48bc9cc60039489,0x20010c18818000440c7,0xe50b56820010c80ff70,0x731400431c2c081f91,0x10440c70af7c1900],unpackChunk 24 [0x75400440c7207e591ff,0xc012e64184006506f0a,0x8300d2020c00080420,0x408300e8c8083001c08,0x1000409406c06d18031,0xc00700600c007c2883,0x30000af07804028e042,0x4c0c0182e401d47c108,0x8501e04300e07b0700,0xf1960625c20010d0d99,0xc4b410830110602141c,0x130010e20080017431,0x4720a906b89a01083,0xae0800430622b30ae28,0xb20b068a0011c81af0,0x2c82c020010c7e03],unpackChunk 24 [0x200d0010c720a9190ae,0xc00f10802b30ae0e050,0x17b0740ae00a38108ac,0x7b0bc801be51f042000,0xc80ee0fe56d0420010c,0x882a8501912f0601031,0xc0010c71337020010c1,0x850031c81620aa0fe70,0xdc2d420010c8b420aa6,0x92af0aa0fe3000431d0,0xa84c18dc0010c70ee13,0xddc0e43a24c1a5c3480,0xd0010c71624c890ac86,0xc9a02a130620b04c968,0xe000600010c7203b85b,0x3d84ac2fc5241987210,0xe531019a20d0010c190,0x131400431c2c080ee1,0x1f064],unpackChunk 24 [0xd0010440c7203b990ad,0xc195206f0a70bc5400e,0x690070400631e70049,0x481a4e314001a4d1c0,0x48e07c29401210220,0x1672818010018ce3018,0xb040063002841d0100e,0x400631829410018d407,0xa4560501e04039f0700,0x32230400630010c3cc4,0x61581882e81f5708004,0x430681c6d410018910,0x58b7432f40a84c18c0,0x188907d5cc00123704,0x400624c184513d5829,0x17020010c817c1b8268,0xa10b56820010c81620a,0x0],unpackChunk 24 [0x630010c7205f19127,0x7d5cfdc00a148409404,0x1c8062b4bcd60620ba0,0x71a42f34600ae00a043,0x4300e13004301a0010c,0x830a84c10c71784390,0x5b820c2a13440043336,0xa13a61cf08004320fe1,0xb01b4284c0010c73a30,0x10c8215bc01c0502dc1,0x400431c48058873c200,0xc71380e41ae2201ff3,0x40c19872b21cf005001,0x4b848807fc18432bd24,0x1a748437648d74e9d18,0x28c1b00042a412201ff,0xec1290a3342d03b04a4,0x8428c1b01808807fc00,0x4a4070c342d4b84ac4d,0x46212970a503b0],unpackChunk 24 [0x7fcd0140c70e42191b6,0x28c61a3003b04a428c,0xa428ce1262201ff1290,0x6883b053400e8220004,0x4e9c8903b04b918cca8,0x420c00010c3e44a838,0xc27b0a108004306626c,0x4c0c5000186a8c40627,0xb09a4234004316c0700,0xec129441bc9f09ec3,0xc284b067082d48807fc,0x341e073c285a209f09e,0x5cc7b0b846dc28c2d42,0x800430620011031c598,0xb82ada08004307f0ab0,0x731400431c2c05986,0x400080010440c70af7c,0x201081a0012e0726,0xc00c20206800d202068,0x2068001e881aa06],unpackChunk 8 [0x4be0010c71662190be,0x287300068088081a0,0x68001e818020051c1a,0x14e1f107200a061042,0x1c051e04]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b117 : List Row := [unpackChunk 24 [0x1a000060c71662192a6,0x1e041a00381ec1c0130,0x1e300f001741c590850,0x8280042f43e41090010,0x8108007b0611b507206,0x1bb1f10420000500c4a,0x1806d485073c2f42001,0x431cfd85fc1081a0044,0x9003dd1300420680000,0x106b0680031d4ed0c4b,0xa335b0440c70655c588,0x90d13f6cae01e4d6c00,0x40d0e82d818c6b82f02,0xcf06f0a70bc07439804,0xa70bc0743802382141,0x5c01c81f81941bc3a8a,0xc4944f01d0e13b13561,0x8c3805b85f84984d81e,0x1c81f885073c1ac1a03,0x50a56c11030661c4f4,0xe050a56c0043d42ec3e,0x4439a0440c2cc2ec3,0x7e4440cdc4010e00112,0x720],unpackChunk 24 [0x807d5da0440d72192ba,0x570015712141cf0750b,0xc81f885073c1ac1a01f,0x65446011031c1950ec1,0x2382141cf141bc29d,0xf81941bc3a8a0a75951,0xc54413b135615c81c81,0x6e17e06212613612513,0x5073c1ac1a050e30e01,0x31c4e02c05881c81f88,0x637456c0041a856c110,0x76283b04a47b0221b0,0x20010c2cc539b6866c0,0xc4f5a3911c2ec3e0294,0x805bc2a052411030661,0x19df0644c5240043d44,0x4007606a2420c96c18c,0x14e06d0644da181b5f2,0x731410c1f88b01913,0xc10736811030e67c190,0x4c5105b40044a04805b,0x1f064],unpackChunk 24 [0xe2230010c70b02190be,0xec51f064001cda50014,0x760a768229f0644da0,0x3383a419004c60e97c0,0x10c1a01989b0190007,0x40343c7c19051cf13e0,0x44a1f4cbe01c8814d,0x540bb0f80a506b06808,0xec1d1808895f0644da4,0x1c81f885073c1ac1a01,0xcf06b068685600190f4,0x4307f07007207e2141,0xf064013442a81a9a080,0xc19130000431c9ad0f9,0xa50810c198726c1af7,0xe0bf0bb0060b50bb0f8,0x41cc66800430e606d0e,0x8450060c198af01b01b,0x21383a30702ba502fc5,0x7f0c743f1cf1410c712,0x341d83c868c1c880050,0x1ac1a0200126d204a45,0xbb0f814294],unpackChunk 24 [0x50630010c71382190be,0xec558001d90b5a10015,0xc885073c1a1f682ec50,0x1a11902ec2c5a185941,0x4bdc6bc506b140781c0,0x9872a54c56c00431d5f,0xa0010c399f0644c5241,0xd2fc7886bdf064001cd,0x661d18050736c00431,0x10c399f06413e0ee149,0x1995cdf064001cda00,0x465326144f8d0010c1a,0x90661c4890e02fdf064,0xc73da0010c39851cf4c,0x10c742c2a5162001c,0x44c50bd0661ca941905,0x64001cda0010c399f06,0xbc50ca0011d0b04b5f0,0x531006a6820010cba86,0xc49471af04c0c000613,0x984a42ec3e01e8d0010,0x4dc8b04cc21400c2941,0x101a37c19028056010c,0x7c281a2736],unpackChunk 24 [0x4407f0c19872191a8,0x262019050760f212638,0x103a02ec3e029450751,0xe380067144f85e0e05b,0x9100112f14e042d01a9,0xf826833e1429420b43,0x682ec2c41bc60e50bb,0x4185a2680bb28006f07,0x38005b4611331591418,0x513e06506f0a70bc074,0xc113e14e0b40a664184,0x383943c83d84ac5381d,0x814294200bf44f820c5,0xa53920b40f612b0bb0f,0xd0e063501c84ac2ec50,0x3e0294506006f141ec1,0xbb0f8142302848e82ec,0xf06a82ec29452820a10,0x9b41c4322a142fce001,0xc2fd198513038500290,0x7113007e383c41a],unpackChunk 24 [0xf3800760c19872192fe,0x7e07b0701200680bb15,0xbb0b168616506c14e2,0x3d83682ec0501c03d83,0xc2501b43b82fc2ecc50,0xda0bb2940f612b682e,0x40f62377c538506f072,0x81c8a06107e0f668e2d,0xac1c1a1c00a90780706,0x1c032b00b1682882e43,0x4ac3e02945080383a0,0xf80a506b069142004a,0x50610f80a506b2c80af,0x33141b01b81844cc508,0x743884cc9a01acb0611,0x2c5a405841c1a3ce006,0xc3e02c5a385943d84ac,0xac2e05001e01c03e44a,0x4cc50ca00e0bd643e01,0xc5842bc513f14a004f0,0x4c],unpackChunk 24 [0x281a0010c2947219063,0x81e46c19002001ed904,0xf410c0601ec00440c1f,0x1f83a4af010c0680602,0x8004388108058b24004,0x440c1f82bc10800626,0x18c9e81d03a00238001,0x4b99061001941bc29c,0xc03480830002010830,0xe09406c06d00c202,0x8300bd4808300188831,0x18818020c007c2940,0x1407806100a381083,0x7004c0c0182e410c1b0,0x4300e07b04201807b0],unpackChunk 7 [0xa6421400c1f872190ad,0xae16e07106718001813,0x431e62f21be1d40c18,0x4cc1c01300182941080,0x10a064184068004470,0x0]].flatten
def t112 : BT := .nd (blockTree b116) [7,1986,4159,30852,233736,864784,1721376] (blockTree b117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b118 : List Row := [unpackChunk 24 [0x9a8a0010c7c072190f3,0xc00038c1e01dc6889a4,0xfe07708501e0519c1d,0xa41c0771400432f6137,0x1f06407301a0010c399,0xc18af1297c2800406d,0x43984a8b8c1dc2140,0x1883e8bc41081a0068,0xc2d0a0012a61f80420,0x45c8307f2330b41e8,0xa4002901101fc7bc834,0x2a01d05a820780010,0x833d1400a40a9051a00,0xf20b30e1130642c023a,0xa81d44c4190801a0010,0x10440610bc01e0bf001,0x6e35d17806e0016c290,0x0],unpackChunk 24 [0x101a0010610c72190be,0x16c6a41044102f1906,0x70168307827506e74d0,0x1120041bdc042d1c056,0x6100006d12016f04394,0xa1a35964185a0ec2190,0x106a082a811cf301b42,0x1c81061281b42f83cc,0x69479a0b10ec3800428,0x610be01100613e047,0x4108000e13e0010750b,0x8014013e640042c018,0x7e042644b9906b],unpackChunk 24 [0x507d34005b0c72191f0,0x61005e1a5000ac58b07,0x131002d02fc0582fd90,0xd047f0004280184006f,0x200420c00f108300007,0xb460ad0e93100000771,0x1dc52cd003943a01b01,0x83b1417808301a50590,0x77145e06c541780836,0x2a81b01b4068c0a1164,0x300a06c31017806a08,0x83683b080830000048,0x7106d08301a06c0a1,0x4d0f5083001e01b420c,0x211a4ea43b04a428cae,0x8301a],unpackChunk 24 [0x28ca8cd0010c72190f3,0x2851a8e8034c3b04a4,0xc02003802a820c0681c,0x1b401a80b24b706d0c2,0x2c92e41b5f064012e0,0xb0806c06d00c06d006a,0x1b40682e9906c06d683,0x2b06a16a0f2083001e8,0xe050a516d08bf4c4002,0x1a9a503d84ac2ec3,0xa10f612b681a83b1431,0x9066e006c08301a0620,0x4e306c06418bac1b01,0x590da0ec1c300a06c0c,0x6c06d003881b00683f,0x10012],unpackChunk 24 [0x20c04ac0010c7219136,0x81801b0015a06306a04,0xa8106b0c06b7060001a,0x624e00610c0682a81,0x1a0600420c06b806004,0x830b1683b018010830,0x1c4294108301a06c078,0x1083001e0294108300,0xa820aa06c06d00c3448,0x1c0294300a06c310001,0x39000f00e07c108300,0x1e81ec029b001a823,0x627c2ac02820e4042,0xc014a0e40f00138df04,0x2b],unpackChunk 24 [0xc38101a2810c72190ad,0x4d4101a0aa782c5a0e,0xc00b21610420c0001d,0xc1610420c00a8161042,0x85002906cc1e020c607,0xc0002bc4d59187a021,0x28458400b217b0e3042,0xb30076e30e304200188,0xa0080141b001cc0141,0xa002cc389a1c3b0e007,0x81a1f07616104206801,0x4c0c006a2aa1e31200,0xe9305e03003946278,0x8c06c30300d06d30300,0x6d1],unpackChunk 24 [0xb96820060c72190f3,0xc1a8506d0c0281b0c40,0x16d16a30006a2c1b427,0xa0600700f60c2ec2c5a,0x830b1683b0180130301,0x2a42dc184068a783d,0x81b30420c00e3161007,0x3000381f46cc200501,0x430000a20fd043002c,0x300394e2651c012c0e3,0x300d06c0c0002985e0,0x6c400081b01b40301b,0x10c00b0080141b0300a,0x30b1683b0184],unpackChunk 7 [0x57c101a28e0c72190ad,0x4c010c0003ec3f4200,0x248f400e51e9043003c,0x19087a0215b17d7c2]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b119 : List Row := [unpackChunk 24 [0x29826853400c721907c,0x84804e01b9b0aa06b30,0xbe07b30b6c2bc22450,0xd07b0828852839010c0,0x4216d141d0480212a23,0x799083b0e64268e1331,0x2dc2f8c2df06c1da06e,0x602901fc4a9908534,0x1a014744a8146b0770,0xe0e300f1838c106c06d,0x84c0131000640bd003c,0xb99084a85003f414003,0x4007b7c1843280385,0x7207a0af0746052803a,0x1e006b1],unpackChunk 24 [0x20c06800430f9219136,0x86b8005006613032704,0xc7e43e51b0212b0b16,0x20c068004388108007f,0x8c941e020c612537d04,0x1cf13e1420010c1a019,0xb0b16840062240f612b,0x4a883ac1c03d830ee0b,0x700c9f82c44f82fc2a,0xd0e11330851400780eb,0xcbe01c8500140313713,0x6868506246d5d5d1f4,0x1fc316c37a0f9072507,0x86a8c46e0b406e08004,0x404e01c01302fc50001,0x2d03d83e08141b82001,0x3b072142941b840b548,0xd01c03d82ec2c5a0061,0x3dc6104e83842145001,0x6f2c3d001640700b114,0x1dc10b30705058450,0x4ada0801200f612b691,0x8181106a31019a203d8,0xbf1400060a423a3676,0x71070043],unpackChunk 24 [0xa0b60061830662192a6,0xea0b60a937a0700c2c5,0x700f60c3b82fc2c5a0,0x90702b90b16960bb0b9,0x750700c2c5a0b60a20b,0x24016a0706850f70625,0x12cc164070505845075,0x85901c03b82fc584512,0xc41c142b0682ecb0750,0x416114484b07512a287,0xc8dc5143941c0ae8ae5,0x1418972ca901c0584d8,0xe2b920f06b2ba0f60bf,0x830bb0b169116a07007,0x941303140683941c03d,0x2a44e83bc1c0185a286,0x5a0a21ea0ef0701c500,0x905842445001c41c058,0x5d81c0f68506200674d,0x83dc4881887d83d5741,0x5c5004e83e5a14e1ea6,0xa0010c7b04b4384506b,0xc1001883ccfe44b42c1,0x73c20010c1a0e8],unpackChunk 24 [0x608004307e079219063,0xc2e01f85fda08004307,0x8004337c0420c00010,0x581884a8bb07d83d57,0x10c2e05fc108301106,0xc7c03f03fc108301a0,0x6820010c1fc1dc2001,0x7b0000431671f03260a,0x770800431290420773,0xf0773341a15772bf269,0xccd04b4281a08004307,0xc59c5fcafc1dc20010,0x4398cd8108301a001,0x10ca990dc1081a0044,0x7f0fe2033f83aa2020,0x200290ea0eac2002901,0x9027d20f7499080fb68,0xe013000060fd20c001a,0xd2690e40fb080041d47,0x2141cf07b1a00b],unpackChunk 24 [0xb0fb6820011032190ae,0x2f422a2641840441b5,0xb400517c85073c1ec68,0x71fc1ce0bf502018048,0x3b003947a4c40044007,0xb5b38206c7c5e08b5b2,0xb0ba0bd08a8820c6441,0x41b4e0000ba2141cf07,0x1106d3823429c20c04,0x1b448c2dce08c120083,0x1b08dc44801b01b4044,0x45002e88ec2948ac39,0x1c81b1b0676db0820a7,0x9b0a20e4281b048c2dc,0xe44],unpackChunk 24 [0xfa6910800432190f3,0xbd2692140fa4c1b4c40,0x8c36842141cf07b0ba0,0x43aa33e0c00ec0ce98a,0x7f42c4422b3780c6c4,0x2141cf681ec2e82f43b,0x443901c8301a44a0a9,0x1801083003c400ad06,0xf5a06037b0830b1683b,0x1f885073c1ac1a03f02,0x828c1ec2f42355e01c8,0xbd30a8485073c6b45a,0xa0b70a107b0ba2a91ed,0xd17d41c201416e04044,0x1a00ba0bd0801918801,0xd2ef20588f0b7001edb,0x9113b0706852250ba16,0x7004c0c06],unpackChunk 24 [0x1ec83da0803832190ad,0xba0bd14200e8010c044,0xf4b0a51e020f0b70a20,0x9641ad1142dc83c2dc2,0x48a02e8aa42f4019057,0xc00431c5e90e460089,0x4630420c016157a042,0xc8a82fce0010c198712,0x6207d5cd0010d0d820,0xa06047046f23a32a3ac,0xc19870e41e507808319,0xd01b01b460a138c0010,0x4306826c007380501,0x48807fc3b04a400a334,0xcc88000ec0a32dd0ca9,0x34d432a3ac24c340042,0x8285a302d400ec1290a,0x2c1f5730d43d06c06d1,0x1c47ece902b87b04f56,0xa31ff340504f028c285,0x98c9c01da383bcea400,0x20c60a50040010c1a01,0x4206800713f16657b04,0x21d0c733a0],unpackChunk 7 [0x80140140431c59990ad,0xcfd8ba01081a004c007,0xc713f2af0080017431,0x80b016904206801a001,0x71e20600010c712213,0x15c4c00430b1681801a]].flatten
def t113 : BT := .nd (blockTree b118) [7,1986,30852,233736,1721376,1721376,2057776,2097088] (blockTree b119)
def t114 : BT := .nd t112 [7,1986,30852,102664,860688,1721376,2097088] t113
def t115 : BT := .nd t111 [7,63,233736,860688,1721376,1735844,1736678,2095165] t114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b120 : List Row := [unpackChunk 24 [0xc6800431c4882c190ae,0xc00430680661c6b81cd,0x14e4c00430e67c191a6,0x44da0010c1a04cdf064,0x1f0640130010cad5f06,0xe87180010c1a019919,0x41cf06b06813e0a516c,0xc726c57c06707207e21,0x95c46506c06d0bf0a56,0x4e15f419c73ceb44f82,0x684da0a51ec5581c488,0x46607207e2141cf06b0,0x706b0680b10a5681a07,0x1a13e6c19871e257e06,0x3ae0a513e4650bf7c19,0x74bf57f3af0eb139067,0x533819871225a007a68,0xa968419c1ac1a02a029,0x30680661d18c3b85390,0x1bc19da0a50b170110,0x95a7119d906168295c0,0x295c001bc19c20c2c42,0x84ada0a570206f08368,0xc01c8368295c281bc3d,0xa1dc01413b067061682,0xf60c2c5a182943ac19d,0x0],unpackChunk 24 [0x7002a430680661d9127,0xc30b10a568e0b90eb68,0x133642941ac5001e04c,0x6135070688006743129,0x80044e019da202d410f,0x1640f612b0bb0f81530,0x19c20c2c44f9a0b51e3,0x41c40502d4050290388,0x183f419da502d46504d,0x2c5a4c01aa6940b50a9,0x421400b70700f60c2ec,0xc8695a0800430681ae1,0x5682d45b45905802e43,0xda0140710670830b10a,0xc2a05802e531878c01,0x10830000430eb07e17f,0x130010e204201d0c7e4,0x1a0010c3ac5fc10830,0x10c6c07c05fc1083,0x89a89bdd0cbd01089a8,0x12d26f2018b03a1091c,0xa06800431b0],unpackChunk 24 [0xba6930010fa1d9136,0xb500800174a98aa8108,0xef00eac0502901fc31,0x4745b8021a0016e70af,0x29b00c0010bc20104,0x1a29e6880ec3802028,0x52003838c0200182dc1,0x11e86418404c00442b,0x12c0e3500002e4116e0,0xc06d1804c00ad1e9014,0x6d11cc20c00e52fb06,0x303a420c0343a420c00,0xc4000e6084981b01b40,0x420c012e0c00e4283a4,0x0],unpackChunk 24 [0x2c5a0ec4c00431d9136,0x420c2a136839c1e020c,0x4ca0b7042002e83a029,0x41f95060140a416e040,0x2dc01ce0e30140e619,0x5039800a918bc805130,0x38de41303013004d53,0x83e568990850078410c,0xd0bdc9f9c0010c1a019,0xc1a019968c19c20d1,0x819c20b10a5696101a9,0xe419cbdc4f8294110d8,0x9f84f8294004d883ac4,0x4295a445a83ac4e44cc,0xa5061286944cc20c2c,0xc99a07d014430139067,0x57196903bc3ac19c2fc,0x1b90eb0bf683dc1881f,0x538f844e43ac713e0a9,0x4013a13913327e13e0a,0x7432670eb13306b4751,0x1c08685006],unpackChunk 24 [0x1a80043d900c19992ba,0xa5067082c4295a0bc38,0x8c0048b83e44cc29485,0x700650d904cceb44f87,0x42a465a60ef06715a0f,0xd8c3bc1c1a505b82f,0x1a169c1c1a148942e93,0x391333ae0a516d0010c,0x3c86820017432e80eb1,0x92394c20015a800845f,0x830111611e413f1f62a,0x1c2c0824da0298e9010,0x70b17c1900073140043,0xc784290026f0010440c,0x16b6418410069849058,0x30e604300e06d0420c0,0x10c716c0420c044004,0x10c7206b810830130,0x70fe246d16a4108301a,0x11a02a130ff0600010c,0xcdf064001cc50b30b02,0x6fc00418011031c2,0xa61241631e10a41f006,0x830018068990610011,0x1],unpackChunk 24 [0x10c72091b40a65aa,0xc006006c0b208300180,0x302c820c0060342c820,0xd0600839c1b01b40060,0xc3001804d0a0b231000,0x80a201083001801b01b,0x10830000740b5061001,0x13030060f2007501b0,0x85001a810c0381b41c,0x20c00600010c3e44e19,0x6c0e87180800432e004,0x71106f2141cf0650631,0x10c70e413d0420c0,0x871d0c73280420c006,0x1ae0420c07130011280,0x4f410830000431c3908,0xd6ac108301c6800431c,0x4c2cc00431c2c082428,0x440c70b323a7c1900,0x42907c018001bf00106,0x6418410069849058c78],unpackChunk 24 [0x10c72090a30a61b6,0x830018000b20420c006,0x342c820c00600710b20,0x1b40060302c820c0060,0xb231000d0600839c1b0,0x801c41bc3001804d0a0,0x506100180a201083001,0x7501b010830000b20b,0x381b41c013030060f20,0x10d1a59085001a810c0,0x19418c5b03a1c60200,0x420c071106f2141cf0,0x20c00600010c717a13d,0x112800871d0c732804,0x431c81ba0420c07130,0x720954794108301c680,0xa65ac0420c00600010c,0xfdf064001cc50b02090,0x10801e10e70b30791c9,0x10440c290],unpackChunk 8 [0x440c72090a60a65ad,0xc016b641841007848e4,0x780a30830000a30420,0x3028c20c03428c20c0,0x819cc4000828c1b01b4,0xc02]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b121 : List Row := [unpackChunk 24 [0x1e010c72090a60a60f3,0x8506f06100a1c108300,0x2a02d590039c18039,0x183c801d406c0420c0,0x6a04300e06d07004c0c,0xb300107f23b6421400,0x6748d410819001e10e7,0x9032900f0e70b30600e,0x900078439c2cc18039,0x30600e6280048ec3e41,0x81ec3a818430e712e0b,0xe6042004b82cc18039,0x10c6f01083000043130,0x115085073c5b08e4200,0x431c5845b010830,0x12bb0087431c9c01083,0x2d540039c2cdc0e650,0x7f0c7206bc10830130,0x20c0680043a01080001,0x600010c72093691e504,0xcc180399d27b0420c00,0xde403c39c2],unpackChunk 24 [0xc0017431c93690a60f3,0x31c824ef11a8b8c021,0x600e640ca410830018,0xa0f90424001e10e70b3,0x420c00600c72093af46,0x780440c72092a93ee0,0x32a61e10a4008f0b946,0x6b6418460781a612416,0xfe246dd6b81e020c61,0x2cc2c084683101800b3,0xc70b306c06d0bf07318,0x60006fc60780600440,0x61a61241631e10a41f0,0x20c60601a2641841e0,0x342c820c6060002c81e,0x1b46060302c820c6060,0xb231018d0600839c1b0,0x18180d203181804d0a0,0x1f02d41846060288078,0xaa187501b01e020c600,0xe0318e06d0783031860,0x19085001a81],unpackChunk 24 [0x431252091b70a61b6,0x800432e007808318180,0x1cf06506316c0e87180,0x4f41e020c671106f214,0x780831818000431c480,0x112818871d0c73280,0x1987216bc1e020c6713,0x8322a142fc90600010c,0xa183400432e00710670,0xf2141cf07a06316c543,0x4ec07941e020c671a06,0x780831818000431c82,0x506c06d182fc180c0e7,0xc60600010c72092e61e,0x1828cd060084841e020,0x506316c0e871846b310,0x94ad1e53252141cf06,0x8c1e020c60600010c72,0x18460601fa0c6060282,0x82cc1803980056c0c80,0x53d1e53a30610c39c4b,0x20420c9c060010c7209,0x715b13b004327018e0f,0x670420da1810c72092,0xb9810836864400431bc,0x7b541d180010c7210ec,0xc419c2fda0e00ac0630,0x19c20c2c5a784443b41,0x1c4],unpackChunk 24 [0xd5d10010c82710a646c,0xda0b61220a40620ba07,0x431c8252b87942f,0x31930010c713d0420c6,0xc70b0209256c8b9c108,0xc70b17c19000730010,0x61e10a4008f00078044,0x41841e061a61241632a,0x831800a30420c616b6,0x1b463028c20c600d0b2,0x82c8c40600d0839c1b0,0x8460601a70c60601342,0xc0c6182a801c0501a81,0x4214006a04318e06d04,0x8c88c5b1808004346d6,0x10831915085073c1941,0x43a0021c0017431c4cc,0xc0822f5b30420c64c00,0x19000731439000431c2,0x6fc005b0440c70b37c,0x9849058c7882904fdb0,0x641841006],unpackChunk 24 [0xb0010c7208bc90a61b6,0xb208301b002c8108301,0xc06c1c02c820c06cd0,0x39c1b01b4601b3039c2,0x1b134282c8c40035b08,0x2880420c06c1c01bc30,0x10830000af0b506101b,0x13030060f2007501b0,0x85001a810c0381b41c,0x1ec1d0e6020010d1a59,0x9106f2141cf1819418c,0x38005d0c71330420c03,0xa0420c0393001128008,0x420c06c00431c836a1b,0xe4afc108301b4af3a20,0xe0b0206b96d01083187,0x64003c01cc50b20b00a,0xc84c400411031c2cdf0,0xb20b00ae1e20bd007,0x1904],unpackChunk 24 [0x10c7206b890a60f3,0xb20b00ae0039c4c4108,0x8c20b20b000d0b20800,0xd1be304842003c03802,0xae082c81b01b400f012,0xb00ae00a0b23000b20,0x2b802fb6c1a851600b2,0x880420f0003814082c0,0x1686c1a850b40610402,0xd04200017b0a1131640,0x41300183c8106c01406,0xa1131040381b41c04c,0x1a8005d128131642140,0xe46c1a905b500f0e46c,0xc43e44c410801e21680,0x1edb06a0bd280051b89,0x84c4306d07a145a02f0,0x1680bc0e46c1a81ec6f,0x10c7b02cc4c41080,0xc1ec2f420010c4e0108,0xfe131042011504c483,0x20005d0c7],unpackChunk 24 [0xe0140431c6b890a61ff,0x2d44c41007885a0390,0x1c846c1ba1310420130,0x4f8afc4c410806c0043,0x410862a42bf13104201,0xa44c410806cdace884c,0x2007885a0391b06a40c,0xc31c853f5b60f913104,0x1c81f21ae1310400ff6,0x29001bf2e80016c1103,0x46984bc49058cba4788,0x400ff6c5aca908bc00,0x44c5003902c080fe46f,0xe10016c11031c2cdf06,0x1630e21e20a413f6c02,0xb16b0404761a612f124,0xa3008c1b0028c1003fd,0x23025b3039c02306cd0,0x484012f35b082c8012f,0xc93140c012f25b13428,0x8410091e8281bc1003f,0x40aa0400ff002842841,0x47003fd],unpackChunk 7 [0xf0060c7203f890a60f3,0x284100e06c0700400f,0x10c3cc3982141d850,0xe6020010c9ac1003fdb,0x5406506306207b541d0,0x430681d1c010018ce4,0x1c419c2a01e930ff6c0,0x0]].flatten
def t116 : BT := .nd (blockTree b120) [8,8,63,1986,30852,233736,860688,1721376,2057776] (blockTree b121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b122 : List Row := [unpackChunk 24 [0x83000431c3f890a6427,0x650ac06306907b541d1,0x1ae0400633935050ed0,0x20400ff6c00431c8139,0x10c75b70132306cd0b,0xe00ac06307b541d180,0x907b541d183489819d3,0xc5901dc50ed0ac06306,0x2c00431c390816f5b84,0xb07646b3101828c2840,0x270ff582f02903944fd,0x2bf0400ff0ee5b91801,0xf35b0839c1003fdb1b8,0x7b541d0e616e800a112,0x1c84b01ba0650630620,0xb284844c410c06c0043,0x418401fa0c2c02b8701,0xb82f01a80056ec3bc4e,0xe0ef1391310610c5a06,0x410c06c00431c81a41a,0xc00431cca010c0381b,0x1c419c6001ec2f4ab01,0x785bc07106718038294,0x420c3b8025b0431c81,0x3b8010e44004326b071,0x180010c74712ea0420c,0xb930e00ac06307b541d,0x1c419c3],unpackChunk 24 [0x44400431c5e090a6322,0xd6f41c419c20c2a1378,0xb61220a40620ba07d5,0xb0010c720fe0c943b93,0x50b020846f0420c025,0x6c11031c2cc73df0640,0x58cba478829002e1001,0xa26418411cf00698490,0x3c20c00039c108301b1,0xb302c873c20c03439c7,0x1018034216006c06d01,0x9c70c06c4d0a0e71cf3,0x1b000140b50ef061006,0x6d07004c0c0183c810c,0xe16421400a104300e0,0x407b0743980800431fb,0x420c039106f0650631e,0xc025b0010c717a26c0,0x9f01083009161277042,0xe45be0780831896c480,0xc70e61cf7c19000b00,0x1e0005b044],unpackChunk 24 [0x440c70e42090a6472,0x849058c9b8388788290,0x1b1a26418473c60069,0x48473c20c00039c1083,0x1b3039c73c20c28c034,0xbc06c2e819c1b01b460,0x73cc4060a30a100d089,0x870c2b8025b13428580,0x140b50ef477061007e,0xd04c0c0182a810c1b00,0xe16421400a104300e06,0x7b0743980800432e00,0xf1fb0ae0650630fc062,0xb01735bf0420c039106,0x1c2c5f001cc50010c70,0x1003897004840041103,0x28c1081a0016b07264,0x8c206800d0a3081a000,0x8001e828c6a81b00302,0x3000680828c206],unpackChunk 24 [0xa0010c71732090a61a6,0x2006e891050e706800,0x1c8a201081a0007a5,0x1a99001b8910506f1f1,0x42068002cc2a801c050,0x6d07004c0680060f20,0x4a19085001a8106800e,0x1032a00f06e24400174,0x23b0670424000e22c91,0x507206806e58910a001,0x8006e58b24407b0ed1b,0x1f10420000500c39810,0x52141cf0625c200123b,0xd5804f41081a004541b,0xe49f41081a002400431,0x1a0616627d04206800d,0x41081a0024fe49dc108,0x43f2e400f06e244748d,0x4fc9dc4c410800c7375,0x1081a0024],unpackChunk 24 [0x90010c75612090a61b6,0x440c75d780106b06800,0x650e20a43439490760,0xcac85011cf124163173,0x6526e0e20a434394900,0x1a61242210791631730,0x6bc6e01d97841c81f81,0x46c45c06c0290d0e524,0xb61e906317f1a4585c,0x73c1ac1a001e31741b2,0x580440d1cc1c81f8850,0xbc1701b0541d06bc4d,0xf0e00a717f1a41711b1,0x151af1356005e20e306,0x9c5fc6905c46c45c06c,0x19520e306f0ea283802,0xc85073c78c4905d049c,0x944f1507413b1356178,0x18c5b85f84984d81ec4,0xc2c02c179038c3802b0,0x2c48979452c4e0ffcb1,0x4013681a475e61cf073,0x64013141a41991d1f06,0x3df06401a4c1a179df0,0x87c1900073141e4dac7,0x64002801dc1cc50fc5e,0x1cc50d1d05f5f22d0,0x1cc1e4907f5e907221f,0xdf14025d5ea07221f00,0x201904e81fc3c97ac83,0xf0644da004e905ec072,0x39490760442e207221,0x2140473c49058c38829,0x20a40e52405ed17b16b,0x1cc51a61240791630e,0x731496015ee07207e0,0x190007314e5ef22e500,0x1c1ac],unpackChunk 24 [0x60010c70b02090a632c,0xc1ac1a0058290394907,0x9c5ec5ac1c81f885073,0xd0e706b068073149003,0x493039c1ac1a01cc524,0xa0d2420b21aa1380731,0x3141a09134284841ac1,0x4da0f135116007207,0x5829039490630e77c19,0x851f0640050f14c5800,0x822267c1900073682c8,0x1cf06b068582903941d,0xb06807229407207e214,0x5ad41c90140b517b16,0x6b0687c2901d81d97c,0x1d8647507207e2141cf,0x7207e2141cf06b06800,0x16b07220f06800e2e30,0x32e007e06b14006a17b,0xc19418c189511808004,0xdc1895118447cc85073,0x207e2141cf06b068004,0x10c726b5f117b16b07,0x6801a5829039490760,0xb16b07207e2141cf06b,0xc1a01e8ec4524d12117,0xa400430661c9b17c81a,0x65f306c06d0ee006141,0xc1a0600558290394907,0xec5ac1c81f885073c1a,0x5584b82901d84e17d05,0x141cf06b0680bf23a00,0x16b07207e2],unpackChunk 24 [0x60010c72f72090a65f5,0x6b06801358290394907,0x17b16b07207e2141cf0,0x6a84e0ec8507a24c121,0x839000430681c7897d8,0xd97dc67c191a07a004e,0x3fd60bc0a40e5244fc1,0x11e05ec5ac6001e849c,0x90394913f6c1d84897e,0xe06b068013073582f02,0x162572a55f917b07207,0xf885018473c1ac30640,0x1c81a092839c5ec5ac1,0x5ec5ac30721fa07314,0x6106806e589100050d,0x30090010c736e470139,0x4300e26e071067041ac,0xc73335fa0710673b30,0xa5fb0710670420c0241,0x3d0710670420c03492e,0x710670012411031c71,0x416326e0e20e52402e1,0x4be5906107a0051a612,0x2401210710670420c02,0xa14024d12108307a005,0x6d07a14624c12108307,0x28580c4002420b206c0,0x7e81c81e85068009134,0xc90140b507106706100,0x4c0c0182a819c01],unpackChunk 7 [0x30003831c72090a61b6,0xd906b1400a107106704,0xc03490010c3e49ac3a,0x300d1303a5071067042,0x8d244957f01c419c108,0x661bc0710670780831,0xcac1c419c0141241103,0xc5cc194388784394900,0x41e88a801469849058,0x19061]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b123 : List Row := [unpackChunk 24 [0x10c19872090a6476,0x4d1210830bf07a00524,0x18524c16008307a1402,0x60090839c1b01b4007a,0x46349060134288f0c40,0xc818059c1c81e800681,0x1c90140b5071067001,0x13030bf68018b8c19c,0x670430bf14038b8c1c,0xb16b64506b1400f5071,0x82c003400431ec1fb0e,0xfcd243cce941c419c10,0x40c1a07ec1c419c1003,0x2b07106707800135b04,0x9058c5cc19478839403,0x1e073c2a05181e86984,0x83181e8035b37364184,0x141e80007c81c419c10,0x6141e80347c873c20c6,0x7a14635b3058073c20c,0x31000624216006c06d0,0x3181e896c4d0a23c1cf,0x419c00611671c7f9314,0x6c18034050a803bc1c,0x3183b803463a6067043,0xc1e93182a49b83ac130,0x3ac10],unpackChunk 24 [0xe0c1a072090a6322,0xf532b071067043181e8,0x1fb0e10eb641e821400,0x10830731406c004337b,0x676410636010c2948e8,0x4791706001f30e10710,0xa142001f8106317f171,0x7a0631458083c1ac607,0x6418c7e9908047c47b4,0x70e10eb06b080060042,0x400411030790b164214,0xff06547d0e513f00b8,0x5ad90610401a6124163,0x428c20c00028c108300,0xc81b01b403028c20c03,0x20c00620a3310009082,0xc00625020c0134282c8,0x502d400612870420,0x1c013030060f204306c,0x10c0381b41080601b4],unpackChunk 24 [0x21400c1e472090a60ae,0xe907106718001807864,0x90113e0420c00430e91,0x31eb609a41164181942,0x4307e27f1390f918006,0x8037c2fb0420c6749d,0xb22c0ef007501b44c41,0x6d86d0108300d0430e,0x42e07004c0060aa0420,0x10670420c03490430b8,0xe70010440dc0b107,0x13b04200acd90400656,0x3a7071067078058044,0x19520e317f17117060,0x60c8140781c607a1410,0x30fc0b3071067180063,0x1958009bc4b0004110,0x1a2641841002801dc49,0x2801dc00e712c0420c0,0x830a007700d0e708300,0x6c06d002801dcc0e70],unpackChunk 24 [0x20010c3f072090a63a4,0x4d0a0b2310002801dc,0xdc20029923451600830,0x234506f06100a1c2801,0x84b001c0502844b1901,0xaa07012c04c0c0189b,0xc04300e0aa0420c00e3,0x4005d2b964214006a12,0x40ca84b013c206d0123,0xd0f912c04240006548d,0x610d206306934a00126,0x804818c1a4d07b0ed0,0x20c00010ccc84e04b01,0xfd083001dcd0e712c04,0xc1dc63400433fb1fb1,0x3077187c0ac44b01e02,0x3104200cdcbec4b0108,0x2803c04b46f8c1601,0x34004333813806c06d,0xf01235d23512c04280,0xa000d0c6c09fc3844b,0xc0420680068498c1083,0x12],unpackChunk 24 [0x20010c68472090a63a4,0xc4dd7f4c002801dc1a0,0xcc1c9f0644da0000500,0xb0725070680018cd60d,0x818cd1a061047717b16,0xf84b01c941c1a000654,0x19c108322d00d0c59d7,0xe06d04200ff06d01c4,0x830010cac88b0ad810,0x80800a648d147c84b01,0xe112c01948d2200c1dc,0xc3982cc385908006d0,0x60018d56119c1080001,0x42068004443a89c43e4,0x430fa0b32710f90,0x7180063541d183fb042,0xc108006339306f2e406,0xc2c410800010ca982c,0x1004918004840041103,0x20000a304200acc864,0xc06720207700d0b22,0x6c],unpackChunk 24 [0x800430c72090a63fc,0x439c18401342828c830,0x84100a2080802ff2fe1,0x10e16402ff2fe141bc1,0x4c0060aa0ef0070140a,0x8500284100e06c0700,0x548d380045808ec3859,0x6548d388b49ec108006,0x95228d384a8ea010800,0x195234e17227b042001,0x1e381101fc3a01e0218,0x65541d01d80478001e,0x7186f02984903a44dde,0x8195228e2b821907807,0x771922801210420771,0x808607701228d160202,0x77182b8299228e308f0,0x98a10226f06c0a00f00,0x42858083060b4077002,0xfd0e706118298a34e13,0x2b7149bc184028e1340,0x3a880770860a6230491,0x6104648a34e28],unpackChunk 24 [0x714107f0c72090a61f0,0x70140b50e10194912b,0x4c0771860aa0ef3680,0x7085003d4107718e06d,0x80048b88ec3844b1907,0x34df468c108006548d3,0x65344844981001952,0x106306934111d12804,0x173069543a01d804790,0x864f0401bc0a6124137,0x120039c108006534688,0x770029923458083c20,0x7c8f06c00d302c883c2,0xa12120f31018048408,0xe20b22018400a6344d,0x69d1222146fc83c0134,0xa201f883c1ac201228,0x840651222141bc18410,0x60aa04706c000502d43,0x2d4100e06c07004c00,0x385906b0850],unpackChunk 7 [0xa00137e0c72090a61ff,0xeb27b0420a007700194,0xc8ea4106b00195234e1,0x5063341d0e0e8076603,0x45ec1f941c1ac190006,0x106306934e04440ae,0x40e80766005ff071067,0x730650630690b835507,0x401481bc0a61241371,0x106704200194d38ae19,0x214801234012107]].flatten
def t117 : BT := .nd (blockTree b122) [8,63,1986,30852,30911,233736,860688,1721376] (blockTree b123)
def t118 : BT := .nd t116 [8,63,1024,30852,233736,235466,860688,1721376] t117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b124 : List Row := [unpackChunk 24 [0xe3000500c72090a6620,0x84841b01b4507a19234,0x134287c883000a63440,0x212107a0050720a634e,0x451bf0721a500298d39,0x202002988c12291342b,0x7c419c184100e283a85,0xe164044d0ad143a81c4,0x8c19c700d0140f50670,0x7040382a81300181b4a,0x3b0e16421400a107106,0x4214006528e00122c2,0x70420c607a00d0f632a,0x285951180753aa07106,0x3c60049c1941bca0a71,0x88400a6284082c88507,0xb0541d06bc4d5800179,0x17f1a41711b10bc1701,0x49c19438c1bca0e00a7,0x6fc1181e850078c5d0,0xa606506f2829d50743,0x418588801f42321bc,0x46c45c06c151af13560,0x4838c38029c5fc6905c,0x40771401e3174127065,0x47c88501e073c607a16,0x1f42321270654829d53,0x3a5e0ff558044111e86,0x7c88501e073c1e8504,0x1bc0a60e9137783fd50,0x58c3a43fd56016ceac1,0x140781cf07a044901e4,0xa44dde0ff5402e12e52,0x6f02984908841e458c3,0xc789507460158cb41e0,0xe05044901e458c3a43f,0xba01],unpackChunk 24 [0x50015840c72090a6472,0x791630e9137783fc789,0xd0cb411bc0a61242210,0x40791630e90ff558042,0xd5006fc8501e073c112,0x1242210791630e9783f,0x1fd8041bcb8811bc0a6,0x85044901e43a5e541d0,0x79507f006fd40781c1e,0xc0a61242210790e9137,0xa70bc541d180489411b,0x1c1c419c1e0106f0e00,0x29c2d950e8006fc0058,0x87501006f02984901bc,0xa70bc541f0023c0013,0x56188c18411c01bc06f,0x5c46c45c06c151af13,0xe306f2838029c5fc69,0xa1410078c5d049c1952,0xd5009bc8501e073c607,0x49049c195206f2829,0x7065481bca0a754d23c,0x829d5306fc61f423212,0x1cf007d08c8195206f2,0x1bca0a712859510232b,0x321bc0a612412706548,0xd03a04d182989001f42,0xf2829c2d818c2e0d541,0x418401f41bc0a606506,0x23206506f0a7544451e,0x1846ec58401f43b40f1,0x6506f0a7541d1347864,0x610401f43b40f12320,0x1941bc29d5688f08519,0x49bd9061078187d08c8,0x401f406506f0a7542c,0x706f0a7558347cd9061,0x73c607a16407714112,0xbc541d1830b908501e,0xa0050449c195206f0a7,0x441af13560262507807,0xa069161711b11701b05,0x54838c1bc38029c5fc4,0x1e073c11e317412706,0xd03a01f04d58291ec85,0x206f2829c18c2e0d541,0x72501e0707a14100185,0x0],unpackChunk 24 [0x91110440c72090a61f0,0x41e4e4d407106700107,0xa80042c47001e1a1c00,0xb406704706f558505,0x6f6060e50ef50100728,0xc45c1800cb81e010e30,0x49019520e306f0ea285,0x602140781cf1810078c,0xed07106707804e0,0x50189880783c607a141,0x43a44dde4a047f47e60,0xf881cf06b07a159088f,0x1f990e306f0ea60af81,0xc4d580016d89c3843ac,0x1a41711b11701b0546b,0x54838c1bca0e00a717f,0xcf181e801e317412706,0x1af1356166282140781,0x5c46c42f05c06c15074,0xe306f2838029c5fc690,0x461401e31741270650,0x1941bca0a75580b43ac,0x41bcdec85073c60049c,0xe0106f0bc541d01d980,0x6bc1d98011f01c419c1,0xa41711b11701b0541d0,0x1e30654838c1bca17f1,0xf235501e07181e85040,0x8ad08d44b0108300d3f,0x6560112004200194d3,0x748d1605004800a3040,0x8c16050ed45f4590007,0x1212e222e1aa1380123,0x3b62345000a6102],unpackChunk 24 [0x42806010c72090a6476,0x828d4061002981a4e13,0x84100e281bd4061002a,0x52720610400aa509c81,0x43c8107718194037f0b,0xec3c8b88106b068002e,0x8901b41c419c1001942,0x6707f601f4a90100194,0x9c6002b018c1ed50741,0xa30430059ce501c41,0xd516707f610a43001fc,0xe85001942b018c1a41e,0x70430040a20f220f181,0x4be03c810c012c06d06,0x4300e06d043164181a,0x3009c0d0b21c30000a3,0xad1020e706d00c0671c,0x9c70c0134282c874000,0x5203bc1840288080141,0x4200],unpackChunk 24 [0xa9c10c72090a60be,0xf006d043003ec1b410c,0xf204300ae01b410c00,0x5601dceb4108300a420,0xc6003b41942b018c1a5,0x310004c844439c85073,0x1a41ed50746000ad47d,0x21185003b41942b018c,0x3ab06c06d1801323931,0x5482b018c1a556000e5,0xb22141cf181e800ed06,0x541d1800894608301a0,0x10671800e00ac06307b,0x2b018c1a5560023907,0x6901d2141cf181e850,0x28c73c1a4c0a306935d,0xa61342828c2981a4408,0x83161004c844458030,0x3214083004c931211bb,0x6955806c1f308319a0a,0xe85003b419520ac0630,0x955807123d2141cf181,0xa1003b419520ac06306,0xe0cb8850dcc73c607a4,0x1a43d150e81e807c601,0xc607a1400ed0654818c,0x85073],unpackChunk 24 [0x560d0010c72090a632c,0x1dc5003b42b018c1a5,0x6935d2141cf181e859,0x1a42e819c73c1a4c0a3,0xc2c800a60691020b24c,0x1342828cec400691019,0xc4c84d03f428c30a6,0x211bb08368013211116,0x1a0b2214083004c931,0x18c1a55601c08f420c6,0xd28861400ed065482b0,0x7c603807cc85128c73,0x60ed0654818c1ed51e8,0x18308e483c1e800f014,0xb419520ac06307b541d,0x2e819d231d181e85003,0xc60a60691021210bf48,0x6d3b2182981c839c73,0x2c870c2984d0a0b206c,0x45804e01b42984d0388,0x6c06d161183b84c844,0x28c1b01b401323930e7,0x74602e88981b01b4668,0xec2b83b42b018c1ed50,0x13147],unpackChunk 24 [0x807a0010c72090a632c,0x3b41952063547a01f1,0x6021f32141cf181e850,0x19520ac0630fc062544,0x840819c85073c6003b4,0x101c848404840670a34,0x2984134282c873cc406,0x110e74029844828c1a0,0x4c844c7c8c4001321,0xc4060046839c850c406,0x81c81bc10018c406750,0x9c10c00be201e020c64,0x2e01ec7ad507460188e,0x7a1400ed065482b018c,0xd03a07a01f18288f460,0x1e80141c831920b8541,0xc184307c2828d41c1a0,0x610c4c84d01f03f439,0x28c184313407c0e20b2,0x81f0512106106807c48,0x101f111f20830790a94,0x2c81c86ec5841a00132,0x7c4c58018420c1f02a8,0xf1a0b2503004c8298e0,0xc6701],unpackChunk 7 [0x80fd0010c72090a6629,0xf0137782b01d07a01f1,0x7a3b5164142b819000,0x807c60388cb940611c3,0x81e851aa001b520e81e,0xf41f885018473c1ac31,0xc0b8062543a01f18488,0xa51c7f83181c804120a,0x1e31be0420c03395141,0x3b419c1083181e8078e,0x41c410830bf140105b4,0x710670420c0784443b]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b125 : List Row := [unpackChunk 24 [0x42f90010c72090a61ff,0x1e33a0b40710420c078,0xa0078be82d019c10830,0xb1356018d1ec19c1081,0x85f84984d84944f1513,0x6b068008f438c3805b,0x806023d07207e2141cf,0x137783b43f0189511,0xbc1c81f885073c1ac1a,0x2a87cc106b0c0792c41,0x81e85083008b950e860,0x38ae41bc85190611cf1,0x108301e3930b40420c0,0xc3b4108301e38ae82d0,0xd01c410830ee01e3839,0xcf0804201e063383a02,0x101e0631b25010018c,0x8301089404301e33d5,0x600a8c1bc108319a501,0xc10836860ec0b40420c,0x50108326f18cf81bc19,0x20c61b1501e020c63a0,0x109140420c0423501e0,0x10830],unpackChunk 24 [0x4250010c72090a60f3,0x8941083002c540420c,0x802b018c1ed5074601b,0x4601c48941c419c6003,0xc6003802b018c1ed507,0x16707f601e11f81c419,0x2b018c3d01ed50740e8,0x7460c34eac1c419c600,0xc01dc50ed065481ed50,0x8088f4607a008c45903,0xed065482b03f0189511,0xb885073c61640770a30,0x8541d03a07a01f1828e,0x607a164141c830120b,0xed5074601c089541c1a,0x1c419c6003802b018c1,0x2b01ed507f60380a8c,0xd1808c32d071067003c,0x2b018c3f01881ed5101,0x7c60a226002843b4194,0x720f0182e01ed50e80,0x707f601e87c48b81e85,0x710671800ac07b07416,0x881d07a01f1828232d0,0x6d4ed940611c00b4181,0x2b01ed5074601887c4,0xfd8287f41c419c60038,0x80ef071067061003a01,0xc0061783f540c006128,0x1c922030018438880,0x1d03a059c1fd814cb83,0x7e18885d1f24a407b54,0x79106f08307a0050720,0x610aa201c419c1840,0xef06101e4d40c],unpackChunk 24 [0x671a2810c72090a60be,0xc18400e8602a87f4184,0x1d09f83843bc1c419,0xf071067180063541d18,0x67180063541d180b23a,0x541d03a180a837a0710,0x807c165071067180063,0x290bd41c46063541d1,0x9061062e30431859005,0x40019580f20710437c5,0x810c9c06382a8117d16,0xc0a9818c9f5560500b8,0x83c1ac607a1fb07e084,0x83841c52959195609a4,0x180063541d18002bc9f,0x3541d1817b3af071067,0x284a881c419c00b206,0x5039019cc0018d50746,0x418e9801db901b07014,0x41b419c130306c00884,0xe00065603c819c01c2a,0x4b01b001c2e41b011c4,0x1560ab010c0381b4700,0x3bc19c70],unpackChunk 24 [0x1c00140c72090a60f3,0x6f83bd40073540ef50,0x3b71c01460650635583,0x72940ef5060071020b4,0x260ef00707b203bd400,0x30ba43a818d50746052,0x707406e06f1c1ac0142,0x67007784441bd406c00,0x1da1c10c1b0079306f0,0xb31e40ef1c0281840,0x85941c419c60018d560,0x2f506c7c38c18d5601d,0x41ff2e3043004dc4186,0xa962a07004316400884,0x4c0c60ee008844dc40,0x2ec1b419c10019580aa,0x43004dc2882a8100194,0x71067043004dce26e0,0x8008e060038c18d817b,0x485073c6001bc18c1a5,0xdc0683a418c1a58348e,0x3b82141cf181],unpackChunk 24 [0x360c0060c72090a6322,0x88d860ee003a4195206,0x1cf180065481bc18d80,0xf0b81e807c60a239214,0x941c0072068183a5206,0x1a1169063069101ec6f,0x9f55118148e41c01300,0x883c1ac206c7c9b818c,0x18c9f551182c8981f,0x79106f07e20f06b18c,0x1c0130301306f04c0c,0xc81fd828394130319a5,0xf1c06000a913b0ef001,0x380018d80e31650eb0e,0x47f0403980e40710671,0xb13807a17d142018140,0x419c600e07d07823406,0x7c83c607a140002d01c,0xf0671c012c0a51800a2,0xa9c2a810c038e1200e,0xa810c00fb06d3b00430,0x2b80aa3b3043003c02,0x1c419c6003c4ad810c],unpackChunk 24 [0x500000e0c72090a61f0,0x1dc500d0ed20f181e8,0x7a14031420f181e89c,0x10c00be2083c6002506,0x7a0050720c607c283b4,0x148d81005a41ec80680,0x1ac1e80142192981d98,0x1c419c10c0441bc83c,0xb12010c66880430132,0x19c184007f2839410c0,0x419c2001d98145901c4,0x1d98003ec6a83841c,0x76603c0594cac19c6,0x426050002b922c07018,0x998351d481cf06b07a1,0x62073c1ac1e81dc508a,0x6b07a1422e906360c3a,0xe851c1b1806e0b423b0,0xe063069605091fc8ec1,0xcc60b0b42073c1ac226,0x1fd80be16a2073c1a,0x207f60528c8c1c419c6,0xa9c706b07a14],unpackChunk 24 [0x8141ec00c72090a61b6,0x6b09817b0e16421a70b,0xcd46420b81480e10eb0,0x20b806e519085a42e06,0x41ad1219082e0b2191c,0x859093219082a870eb6,0x1b07601b85a9909a1c3,0x6b3182c3943843acc90,0x6b09814d1e40e10eb0,0x51d2370e10eb16b4a7,0x4edc38419c600381560,0xb90e13c00635581859,0xb1400780673c007660e,0x18006410988ec384f06,0x38c38018c1881ec1d,0x5001e06001d98382946,0xa00e13c0e106b0b860,0x601ec8944e41a0307f6,0x60038c3a86b82e15074,0xb807614a018ac1c419c,0x1711b11701b00e51af1,0x947123b3241e917f1a4,0x18c1ed50746000430f,0x1c419c6003802b],unpackChunk 7 [0x5c00431302090a62a6,0x41d1812562c07106718,0xb41c460e00ac06307b5,0x307a14600d6c1a01998,0x4e7100d2801c419c108,0xf90670420bf1400653,0xc06216c6020013b0071,0xcf183b419520ac0630f,0x420c2fda0110ea2141,0x38c18c3f1800627e067,0x1c0ee0600]].flatten
def t119 : BT := .nd (blockTree b124) [8,63,1986,30852,233736,860688,1721376,2066299,2082683] (blockTree b125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b126 : List Row := [unpackChunk 24 [0x46000430f32090a646c,0x67003802b018c1ed507,0x81e8606540306862e0,0x808004ec0a8c9c411fe,0x630fc06207b54407439,0x446f8ee47f800650ac0,0x5b01c41083183b8010e,0x6b0420c00010c2e01e4,0x881ec7ac1d180800432,0x10830115019418c2e01,0xeb541d180010c2e1284,0x1800e00ac0630b807b1,0x20c01670fc433071067,0xd41c18970800430e604,0x1a116c12c0420c0441b,0x59c88d41c1897080043,0x85b01c419c60170010c,0x62f3ba0420110010c39,0x70800430c4cc6001897,0x107f32f0420112141d,0xf4441881f41a985c20,0x4b141c1dc2b83896075,0x420771962d106a443b4,0x9040f561708005d6300,0xf20f0e2583d03f01887,0x60501bc04201611106,0x18c4100194388406a0,0x212a101f41a83d585c2,0x941c60038960f40fc06,0x1c4108058406a443a],unpackChunk 24 [0x38d70064032090a6136,0x44ec5b57041d58c8600,0x884984d81ec4944f01f,0x22e40e30e0583dc1d44,0xe206e581d43d110b85c,0x5c46332141cf0e90ed0,0x812613612513c13b16d,0x162c3dc1d43d111220b,0xf4aa838838c1bc3802b,0x5442e17447cc85073c8,0x73c60401370ac58b07,0xf44ec5b5708c908501e,0x4884984d81ec4944f01,0xd12a30e30e0583dc1d4,0xea0751220b807b07d5,0xd0f55c2018049ac1e01,0x9120389607523f0ba07,0x23e0765c200e46e0405,0x83c5cc3882d962ec0ba,0x622570773ac04301120,0x5073c6005cc4f560a40,0x50a4062257080011848,0x895d12362141cf0e207,0x8885073c6005cc29018,0x4f41d429018895c234b,0xc85073c5901dc388484,0x17313d0a406225744e9,0x1f485073c6685901dc0,0x429018890ba07d5c231,0x448983884844f562c1d,0x4f562c2901882e81f57,0xc5b5708c9060ee005cc,0xe86e42e85e46d01f46c,0x81b21e9583dc4881885,0xcf12113d58b0625c223,0xf562c18970672392141,0x85073c5901dc7cc7a84,0x960620ba07d5c1c88d8,0x90ee47f87cc7a83881b,0x8fc4a81f43d41f1728b,0xa75071f30e206e58188,0x12a07d0f507c5d22e42,0x7f87cc3881b9606223f,0x141c],unpackChunk 24 [0x25d10800432090a632c,0x730a91ea13d58b0a406,0x5d32362141cf1801f31,0x7a960622740ba07d06a,0x7d97688d87cc5cc2a4,0x2141cf1f31ea581892a,0x4a81f43d41fd744a2e2,0x541c1a000720c61732c,0x1220a40620ba07d5cc8,0x40420c075106f1800b6,0xb42e60420c00a92f90b,0xb42ea0420c00a933a0,0x8f4ee81081a000a92fa,0x47a84842d9d13d5c180,0x2141cf06b068005cc2a,0x3002a41a930b407207e,0xc00b150108319a50108,0xf46cc5b570606340420,0x1885e86e42e85e46d01,0x86c82d87a43dc488290,0x1b407d1b316d5c23528,0x60f712217a1b90ba179,0x57318d4ca4c946c87a5,0xe42e85e46d01f46cc5b,0x21e9583dc4881885e86,0x2d83d41d9744a1e41b,0x625c20140e20ef0610,0xa0ef1c00b65d10e51d6,0x7506217a1795c200643,0x5d11641b212158b0f70,0x3851801210b60f7062,0x625c508013c18044e08,0x2a71711700],unpackChunk 24 [0x5c172c20032090a6127,0x83841ac25d1141e05c4,0xe46d06cc5b57006418d,0x3dc4881885e86e42e85,0x7b541d180431c5e98dc,0x710671800e00ac0630,0x106718007b0bd161638,0x6307b541d1812063907,0x1c3918e81c460e00ac0,0x32bd0710420d318d068,0xc0013b004200194d74,0xae0ed065482b018d56,0x35061a90a00730a11fb,0xc791560050790108301,0x1c4fc5cd0f83bcdc801,0x87431c9c01081a00043,0x5a0390e06a5012bb00,0x1af042068013002d405,0xf63b00838005d0c73f9,0x7106718007b0bd0c713,0x904fdb0761220b04a30,0x41cf06b0684c1cc2f02,0x81a0763c17b07207e21,0xa01e930bc0e513f6c1d,0x1c41c81f885073c1ac1,0x7a17b16b3c839d0caf4,0xed07b541d0e6130014,0x5ac1c81f81ac1a00137,0x839400430681c788ec4,0x3af0eb1390711bb4c1e,0x5ed307a06354712263d,0x431cccd2901c52a92a4,0x19cba8108300e4c00],unpackChunk 24 [0xb0010c1a071c90a61f0,0xe7432bd0710830a84d,0xe4c0049b41c419c02,0x10c1a0198ec819c1083,0x419c20c2fc2a1a4db00,0x6700810e71d0d0f01c,0x30bf1403930012b9071,0x4005d0c1a0ec819c108,0x71067042181e800653,0x69420a84c194d1103a8,0x42a01e81d01106a81c4,0x7a074003a83ac4e41c,0x43200eb1390711331bb,0x3a83ac4e41c5307a07,0x1390711331bb07a0740,0x6ed3681e81d0d1be0eb,0x9808eb83ac4e41c45ac,0x9530650ac06307b0743,0x4e41c44cc850ca073c6,0xa51bb07a074283b43ac,0x3910ed1391330710721,0x8e08b09c41c420c2a13,0xe40710670420c60044c,0xe41c41843b8a06032b2,0x7183f15074600508904,0x63558185943ac3bca8c,0x7a0a90a50eb0ee0e30,0x1c5307a385943ac4e47,0x7a085001e03ac4e48b0,0x430eb07916c0eb06b0,0x1083000],unpackChunk 24 [0x17430791c90a60be,0x6c0420c04c0043a0108,0x1315002c401404337c2,0x1881d180430eb4620ef,0x41c419c6003802b018c,0xe010830a0006c03f0a9,0xb11404aec804201d0c9,0x83013003d44b00501b8,0x5d0cce04cc4b010,0x28018970c6c18f83848,0xc00430fa13307106700,0x18006207d5d0a010804,0x504200005d0c3133067,0xa10ef5004ac4ab5012f,0x1741fd1b410804c00,0xb04226f183881b9d244,0x3bc050b0fb4ad5012b,0xc41081dc658b45300a8,0x828df83a4020005d742,0x42003881b8911032a00,0x670080f61260710670,0xf07d0f5617044224071,0x82800b407106704806,0xe104f0],unpackChunk 24 [0x3ec05017431c90a61f0,0x6a183c8850100388,0x3881b9826e0710672,0xe06d2000b906c0e1201,0x1f43d585cc84384800,0x3c0200503841c419c02,0x112c3c026f20d0b40e1,0x81881f43d585cc2260e,0x81bcb88807a0050a01,0xc61728898384f00806a,0x1e8014606207d0f507,0xfb5a350f0080e22085,0x2a562c407b0ea00806e,0x384f08020506f04200,0xa81c419c021e06a442d,0x568804201e06e5844c3,0x459c1fd85ca63f0080b,0x841c419c6001881f43d,0x42720e1640141809c83,0xc020e0a50e100800607,0xac3848085001d01c419,0x2a130e22440010f6409,0x711a508],unpackChunk 7 [0x61130014031c90a61ff,0x10f61bb067042001b9,0x32f0eb07121307a07d0,0xb075442e01f574c0044,0x781850401370ed0ac58,0xb01d44882e01f571fe0,0x9601138067078043a82,0xc00a12725010038800b,0xf43d57002e489010164,0x272071067200501]].flatten
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b127 : List Row := [unpackChunk 24 [0x301300e0431c90a60be,0xa4062241f570ad3ac04,0x2e8185005cc7a84f560,0x7a8290188907d5c0329,0x8907d5cd3ad185005cc,0xdc5005cc7a84f429018,0x406207d5cc3ad185901,0xee1401731ea13d58b0a,0xd02e81f41a9708ecc60,0x5cc7a84f562c2901889,0x81f43d41fd729980600,0x720c61730e206e2c4a,0x307a07d1e316a068005,0x41a9344c8c3ac4e41c5,0xf571fe0710670420c07,0x6002d84f44882901881,0x82d0108301d4c1bc19c,0x9c3a8b9c1083002a4ae,0x80b42ea0420c00a9743,0xb206f042002a5d0620e,0xc66942e80400a90621,0x39c7c41083002c54042,0xb613d1220a406207d5c,0x7f5c3a07c419c3b930,0x71800b61220a406207d,0x2d83d41d974ca1e406,0xf570140a423a0670610,0x6510c83bc1c52b94181,0xef0140e327407d06a5c,0x6700707d0765ce3af0,0x2d81f574c027e0ef071,0x3bc19d400484],unpackChunk 24 [0xa5c00a91831c90a62fe,0x4ec3bd40ee1b207d06,0xe1301800f70625d30,0xc9c1ac25c5003f419c6,0xc1c41e930010c1a0198,0xc1a0c9c3ac4e419c5a,0x8b09c41c46ec3b91001,0xbd08005d0c5fc3ac4e4,0x1ed5c2f51164207b570,0xd4c20014a50e10080b6,0x280ba3bd3bc3bb2f10b,0x1a41f216e17e07b2252,0x8542e82f5166117f128,0xe50711801281f20fc22,0x18000431c81f922f1,0x71a0010c7206e81083,0x431c81f94a60420c,0x3802b018c1ed50746,0x200a906b929c1c419c6,0x806800431c81af13104,0xae0010c720a90abc10,0x1803b83f929c4c401be,0x1a0010c7206b81003fc,0x431c80ee6620400637,0x3802b018c1ed5074600,0x800431c83f866306700,0x7086642e70420c039c6,0x10c19870e43b10420c0,0x2f0670420c500906000,0xa45b150e87183400433,0x71428c7ec2b82b018c1,0x108319c681bc016407],unpackChunk 24 [0x431c5985cc80a60f3,0x1a0010c716c04206800,0x10c71663260420680,0x80b04a30710671800bd,0x1a142f02904fdb07613,0xac1c81f885073c1ac1a,0x5244fdb0760661d9945,0x73c1ac1a1a1560bc0e,0x10ccbc19c1c81f885,0x1ac1a0007b541d0e61a,0x12905ec1c81f885073c,0x1439496c00430661c9b,0x35471384660670bf161,0xc72ea3b106716b68506,0xc4b98108300439a0010,0x169b0010c19871cc941,0xe6800431bc0670830b,0xc1a01999981c410830,0x3b82fc2c5a35b060001,0x9c07f0d2801c419c20c,0xc019c1082fc50019523,0x168194d39c40ea01c41,0x45074381104ec19c20b,0x845481d0e003a819c2c,0x506307438c804cc19c5,0x450690743800ea06768,0x481d0e306f84cc19c58,0x8f44cc19c3b82fc5845,0x520ac06307b07439808,0x672141cf0bf143b419,0x216115207438a0ed133,0xc2c5a3910ed13306707,0xe683b41c03e419c20,0x168a0610710670420c5,0x6706],unpackChunk 24 [0x43805030661c80a62fe,0xd8182e43bc19c768507,0x9da14e0a50706838c18,0x3841ac5605001e01c01,0x7a00471a0010c1a0ec8,0x7e07916c0710420c60,0xa0010c3981083000043,0x180010c1f9284108301,0xb018c2e07d45b01d03a,0x3f11801c419c6003802,0xc3984b01083077007c0,0xc7c04a4108301a0010,0x10ca985b04b00077001,0x420031ee3be04201a00,0x6e0b500290107f1fb0,0x56802a0045901dc00e2,0x1611d2630421962d10b,0x42016102d503a50420,0x1d510b807d5c44a8071,0x781cf181e81002b162c,0xe05b01f43d571fe2140,0x11fc071078041d44882,0xaa04300e0e904058060,0x58b0a4062241f570e53,0x72e52141cf181e8013d,0x7a00290188907d5c047,0x241f57352a485073c60,0xa27026f68013d0a4062,0x85073c607],unpackChunk 24 [0x55da3000431c80a6667,0x3d58b0a40621f607d0f,0x7d06a5c24a9181e801,0x13d58b0a40622740ba,0xf507f5ca3b32141cf18,0x7a001c8318b12a07d0,0x207d06a16d16a507068,0x1d06a69132306768506,0xb54c9b81c419c10830,0x607d0f55c7f8108301d,0x940711801220a40621f,0x831802a30b40420c66,0xb981083183b01bcb9c1,0x41bcef8108318cf81bc,0x2c542e5078083186c,0x607d0f55c3b07c41083,0x81c42fda1220a40621f,0xbc1c418400765da286a,0x30ef1c007d5c050dfc3,0xe1301800f70625c61e,0xac1ac25c500dfc1c460,0xc0010c1a0198df83843,0x711330670bf1418d511,0x685584a840b54036680,0x16818910011bb0f9067,0x970063630700f906716,0x10d1901c03dc1885e,0xc2a91ed3bb2f10bd682,0x7e07b2252280ba3bd3b,0x17f1a416e1],unpackChunk 24 [0xd0bd6910010c80a6669,0xc6003f08a150ba2a91e,0x6000430680661d9a819,0xac06306216c543a1c,0xd9ac1c44cc19c2fda0e,0xe106721a143d42d5d0,0xa141883d42d530011bb,0x83d5a0010c1a0db419d,0x74366c0eb1390714c1e,0x9b43841c40207b570bd,0x48a150ba1ed0bd4c005,0xc1a01999b86003f039,0x19c2901882e81f57001,0xc8246d16919bc1c44cc,0x12e0a40e51f00600761,0x1c419c6005d049c3fd6,0x3947c01801d828d9c0,0x1801741270ff584b829,0x12e2390a6671071067,0x600761b74aa07106718,0x9c3fd612e0a40e51f00,0x3941d894aa071185d04,0x741270ff587e84b8290,0xfdb07622f6720711801,0x41270ff582f02903944,0xbd1ae67307106718017,0xfe4ab0710671800bc0,0xf582f02903944fdb076,0x76212ac19c01741270f,0x9c3fc6b82f02904fdb0,0x1d83919d019c6005d04,0xc3fc4a160bc0a413f6c,0xcc9f12bc4c46005d049,0x2c19d41c419c60165c5,0xa40e5244fc6bc6e01d8,0x9161711b10bc1701b00,0x78c5d049c3fc6c87a46,0x82f0394913f0761d9d8,0x6771801741270ff1285,0x2f04b8394913f076066,0x801741270ff0b606358,0xfdb0760684a806716b1,0x2d818d60bc0a4343944,0x1c45ec6005d049c3fc,0xf09b03944fc1d81e59e,0x6005d049c3fc29c18c2,0x1c419c],unpackChunk 24 [0x80010c3f072095a41f0,0x180c98c1c419c60018d,0x76601fcea81c419c60,0x5481bc3a8a063541d0e,0x1d3a907112c13118006,0x1ae0b83550740e80766,0x90671800650ea0b6063,0xd541d0e0e80766103a,0x1943a82d818c2f02e,0x50741af135601112886,0xc6905c46c42f05c06c1,0xed038c1bc38029c5f,0xc1701b0541d06bc4d58,0xe00a717f1a41711b10b,0x1270654838c1bc3a8a0,0x3a186016791e3124174,0xed06506f0f407b541d0,0x60e3b30710671802aa0,0x7d49f41ec7ad507407f,0x10ac1c419c6004dc194,0xec4944f1507413b1356,0x2b018c5b85f84984d81,0x4ec4d5800eb838c380,0x12613607b12513c541d,0xf0e00ac06306916e17e,0x7413b13560d3b40e306,0xf84984d81ec4944f150,0x38c3802b018c1a45b85,0x44b05ac8f43a4aa83b4,0x541d04ec4d58319e8ca,0xe17e12613607b12513c,0x419520e30e00ac06316,0x91f05ec8f43a4aa83b,0x4944f15101d04ec4d58,0x83f05f81884984d81ec,0x654838c3802b018c5b,0x560a3b423d0e92aa0ed,0x150740e81e807c13b13,0xb85f84984d81ec4944f,0x54838c1bc18c3d02e05,0x440746111f323d0e906,0xe00ac0630fc06207b5,0x84c7cc6003a44dde0ed,0x2b018c7901ed507439,0x671800e9137783b438,0x1ec88c5b1507461a2e4,0x46003a43b43802b018c,0x9c1fc4ec4d58291f81c,0x4984d81ec4944f03a05,0x55600506a838c5b85f8,0x958182e438c18c5b849,0x5001e0e0838c18c4984,0x800434a517f17117060,0xe85e46d01f46cc5b570,0x9583dc4881885e86e42,0x1b21e],unpackChunk 7 [0x5b574400432095a44ac,0x86e42e85e46d01f46cc,0xd87a43dc4882901885e,0x46000430681cdf86c82,0x43802b018c1884d9507,0xf43d44ed85dd0d9ec1c,0x1cc38c3dc4984944f01,0x46d01f46cc5b574c005,0xdc4882901885e86e45e,0x7212986c82d87a44f43,0x6c074383a180010c198,0x670e00ac06313607b1,0x3d46cc5b5768004367c,0x85e86e45e46d07d81f4,0xb06c87a43dc48829018,0xb1356000431c824da52,0x84d81ec4944f1507413,0x8c3802b018c5b85f849,0x3]].flatten
def t120 : BT := .nd (blockTree b126) [8,63,30852,233736,860688,1234989,1721376] (blockTree b127)
def t121 : BT := .nd t119 [8,63,1986,31108,233736,860688,1721376] t120
def t122 : BT := .nd t118 [8,63,1986,30852,233736,260492,860688,1721376,1721407] t121
def t123 : BT := .nd t115 [7,16384,18370,30852,30911,233736,860688,1721376] t122
def t124 : BT := .nd t108 [7,63,18370,30852,233736,860688,1721376,1735844] t123
def t125 : BT := .nd t93 [7,63,1986,30852,233736,374813,860688,1735844] t124
def t126 : BT := .nd t62 [6,63,1986,233736,375775,860688,1735844,2088959] t125
def mT : BT := t126
def mP := bigStep M_ Y_ PD_ PM_ G_ mT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleBlock : Covered mP (blockTree b48) := coveredBlock _ (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_54080.Lower

theorem PEqualNP.Outside.L_meta_54080 : True := True.intro
