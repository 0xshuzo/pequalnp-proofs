import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54750.Lower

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
  (!(((x 0) && (x 1)) || (((x 2) && ((x 0) || (x 1))) || (((x 5) && (!((x 0) || (x 1)))) || ((x 4) && ((x 3) || ((x 0) || (x 1))))))))
def pairInput (i j : Fin 6) := List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)
theorem codeInputs : ∀ p : Fin 6 × Fin 6, List.ofFn (pt 6 (pairCode p)) = pairInput p.1 p.2 := by
  decide +kernel
theorem graphRow : ∀ i j : Fin 6, reference (pt 6 (pairCode (i,j))) =
    (270650025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by decide +kernel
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

def Y_ : ℕ := 310633

def XS_ : List ℕ := [63, 1986, 30852, 233736, 860688, 1721376]

def PD_ : List (ℕ × ℕ) := [(1, 451549), (2, 365107), (3, 10948), (4, 63167), (5, 39042), (6, 12188), (7, 13331), (8, 6612), (9, 3895), (10, 1094), (11, 510), (12, 290), (13, 76), (14, 123), (15, 32), (16, 13), (17, 11), (19, 1), (20, 1)]

def PM_ : List (ℕ × ℕ) := [(1, 310633), (2, 310633), (4, 310633), (7, 310633), (9, 310633), (14, 310633), (16, 310633), (17, 310633), (19, 310633), (20, 310633)]

def G_ : List (List ℕ) := [[6,1,7,8,9,10,0,2,3,4,5,11,12,13,14,15,16,17,18,19,20]]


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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawWords : Array Nat := #[0,2,4,6,8,10,12,16,18,20,24,31,32,34,36,40,47,48,55,59,61,63,128,132,134,191,264,319,396,528,575,660,662,703,1024,1056,1087,1188,1215,1320,1343,1387,1519,1535,1584,1599,1730,1783,1791,1858,1913,1915,1919,1986,1990,1994,1998,2002,2006,2010,2018,2022,2026,2034,2039,2045,2047,4096,4100,4104,4159,4224,4228,4287,6082,6086,6090,6143,6276,8192,8196,8208,8255,8324,10178,10239,10372,12288,14468,16384,16388,16416,16447,16516,16518,17440,17471,18370,18374,18402,18431,18564,20480,22466,22660,24576,26756,30724,30852,30854,30860,30862,30868,30870,30876,30884,30892,30911,31108,31116,31364,31380,31876,31908,31935,32710,32767,39375,65536,65538,65540,65544,65552,65556,65568,65599,65668,65792,65800,65810,65855,66048,66064,66066,66111,66176,66196,66198,66592,66623,67266,67451,67522,67526,67530,67538,67542,67554,67583,69632,69640,69652,69695,70272,70292,71618,71679,73728,73740,73744,73791,74256,75714,81920,83906,88196,96388,96396,96404,96447,96900,96916,98246,98303,98568,102408,102664,102687,102719,104394,104447,113036,129420,131072,131080,131104,131135,132096,132128,132159,133058,133066,133090,133119,135168,137154,147456,149442,161924,161932,168200,169455,169930,186764,194956,196608,196616,196656,196671,198192,198594,200704,221184,227460,229384,229640,229691,229695,231291,231370,233472,233480,233533,233535,233728,233736,233738,233740,233742,233752,233754,233756,233759,233768,233770,233772,233775,233784,233787,233789,233791,233864,233868,233919,234248,234264,234303,234376,234760,234792,234815,235387,235458,235466,235470,235482,235498,235519,235983,241928,241932,241944,241983,243658,244108,250120,250124,250152,250175,251850,252300,258312,260108,260236,260364,260492,260494,260508,260524,260543,262094,262143,262739,270864,272405,273044,273111,273151,274431,277140,293524,293591,302047,309727,309983,310239,310271,311295,328208,336400,342676,359060,361307,367583,371679,374784,374813,374845,374847,375263,375519,375647,375744,375775,375807,376768,376799,376831,392159,506847,524288,524304,524320,524351,525344,525375,526274,526290,526306,526335,532480,540672,542658,555140,555156,589824,589840,589864,589887,590352,590354,591144,591167,591810,591826,591871,598016,606208,608194,610304,620676,655360,657346,686212,758024,758040,758056,758079,759754,766216,774408,784780,786960,794640,795152,795191,795199,796407,796415,796671,813716,817300,817812,852496,853883,860176,860688,860690,860692,860694,860696,860698,860720,860735,860816,860820,860822,860863,861712,861744,861759,862075,862162,862166,862207,862868,864784,864788,864912,866964,877072,877076,877204,877206,879252,881168,882836,883220,883348,883350,883356,883391,884694,884735,900063,991760,991792,995856,1008144,1014420,1028888,1028927,1030106,1030143,1047452,1049699,1068263,1105391,1197088,1213803,1217899,1220079,1232367,1234944,1234989,1236331,1236335,1236461,1236463,1236479,1243268,1244655,1279339,1283435,1299752,1300744,1300781,1301999,1302015,1310191,1339127,1505341,1507327,1542011,1570877,1572863,1590304,1704992,1720320,1720322,1720352,1720381,1720383,1720452,1721344,1721376,1721378,1721380,1721384,1721388,1721392,1721396,1721400,1721405,1721407,1721504,1721508,1721632,1721640,1721888,1721904,1722016,1722235,1722306,1722338,1722367,1725472,1725476,1725480,1729568,1729572,1729584,1733664,1734788,1735844,1735871,1754475,1760751,1768943,1785856,1785888,1785919,1786384,1786912,1786916,1786920,1786928,1786932,1786943,1787168,1787176,1787424,1787440,1787552,1787842,1787874,1787903,1791008,1795104,1795116,1795120,1801380,1803560,1807656,1819944,1820011,1822720,1822760,1822984,1823016,1823039,1823784,1824040,1824042,1824044,1824056,1824063,1824107,1824746,1824767,1826287,1832232,1834412,1834431,1835057,1836659,1836671,1847031,1855223,1861168,1861632,1861685,1861695,1862391,1862903,1863287,1863360,1863413,1863415,1863423,1863671,1863679,1865860,1865909,1867511,1867519,1900543,1910387,1927696,1928951,1935227,1964093,1966079,1984115,1992240,1993781,1994487,1994495,1998583,2000763,2023423,2027519,2029568,2029613,2029629,2029700,2031087,2031103,2031359,2031615,2056720,2057776,2057791,2064052,2064384,2064441,2065787,2066043,2066297,2066299,2066303,2070395,2074491,2078587,2078781,2080767,2082683,2086779,2088959,2090875,2091069,2093055,2094904,2095104,2095106,2095133,2095149,2095157,2095161,2095165,2095167,2095236,2095238,2095293,2095368,2095421,2095632,2095677,2095764,2096095,2096127,2096189,2096639,2096895,2097019,2097023,2097084,2097088,2097096,2097149,2097151]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawHints : Array (Nat × Nat) := #[(2,0),(3,0),(5,0),(6,0),(10,0),(14,0),(18,0),(22,0),(26,0),(48,0),(52,0),(56,0),(57,0),(61,0),(72,0),(73,0),(76,0),(81,0),(82,0),(83,0),(85,0),(86,0),(87,0),(96,0),(97,0),(100,0),(104,0),(105,0),(106,0),(107,0),(109,0),(110,0),(111,0),(114,0),(116,0),(128,0),(129,0),(136,0),(137,0),(138,0),(139,0),(140,0),(141,0),(142,0),(143,0),(144,0),(145,0),(146,0),(149,0),(150,0),(151,0),(152,0),(154,0),(168,0),(169,0),(178,0),(179,0),(180,0),(181,0),(182,0),(183,0),(185,0),(186,0),(189,0),(190,0),(192,0),(193,0),(197,0),(216,0),(217,0),(226,0),(227,0),(228,0),(229,0),(230,0),(231,0),(234,0),(239,0),(244,0),(253,0),(260,0),(272,0),(280,0),(284,0),(316,0),(1024,1231),(1024,1234),(1024,1237),(1024,1298),(1024,1359),(1024,1361),(1024,1362),(1024,1364),(1024,1365),(1024,1379),(1024,1391),(1024,1425),(1024,1457),(1024,1617),(1024,2242),(1024,2261),(1024,2408),(1024,2415),(1024,2417),(1024,2447),(1024,2449),(1024,2450),(1024,2466),(1024,2469),(1024,2474),(1024,2481),(1024,2484),(1024,2641),(1024,4309),(1024,4434),(1024,4463),(1024,4495),(1024,4527),(1024,4593),(1024,4689),(1024,14530),(1024,14658),(1024,14760),(1024,14762),(1024,16578),(1024,16962),(1024,16965),(1024,17602),(1024,17608),(1024,17610),(1024,17666),(1024,17672),(1024,17730),(1024,17768),(1024,17777),(1024,17800),(1024,17809),(1024,17832),(1024,17994),(1024,18001),(1024,20674),(1024,20680),(1024,20682),(1024,20738),(1024,20744),(1024,20802),(1024,20840),(1024,20881),(1024,21066),(1024,99331),(1024,99506),(1024,99666),(1024,99669),(1024,99695),(1024,99697),(1024,99759),(1024,99761),(1024,99921),(1024,100783),(1024,100785),(1024,100945),(1024,102993),(1024,105905),(1024,114882),(1024,115107),(1024,115906),(1024,115912),(1024,115914),(1024,115970),(1024,116034),(1024,116067),(1024,116072),(1024,116099),(1024,116113),(1024,116131),(1024,116136),(1024,116293),(1024,116298),(1024,164867),(1024,164869),(1024,164885),(1024,165074),(1024,165077),(1024,165138),(1024,165205),(1024,165219),(1024,165231),(1024,165233),(1024,165263),(1024,165265),(1024,165295),(1024,165297),(1024,165300),(1024,165362),(1024,165457),(1024,165460),(1024,165893),(1024,165903),(1024,166002),(1024,166162),(1024,166255),(1024,166290),(1024,166319),(1024,166321),(1024,166324),(1024,166481),(1024,168050),(1024,168210),(1024,168296),(1024,168303),(1024,168367),(1024,168529),(1024,168530),(1024,168532),(1024,178370),(1024,178531),(1024,178563),(1024,178594),(1024,178595),(1024,178597),(1024,178600),(1024,178602),(1024,178757),(1024,180418),(1024,180482),(1024,180579),(1024,180805),(1024,181442),(1024,181448),(1024,181450),(1024,181506),(1024,181570),(1024,181602),(1024,181603),(1024,181605),(1024,181608),(1024,181617),(1024,181634),(1024,181635),(1024,181640),(1024,181669),(1024,181672),(1024,181674),(1024,181826),(1024,181829),(1024,181834),(1024,181841),(1024,183490),(1024,183651),(1024,183715),(1024,183877),(1024,184514),(1024,184520),(1024,184522),(1024,184578),(1024,184642),(1024,184658),(1024,184674),(1024,184675),(1024,184680),(1024,184707),(1024,184712),(1024,184721),(1024,184739),(1024,184741),(1024,184744),(1024,184898),(1024,184901),(1024,184906),(1024,197653),(1024,197807),(1024,197810),(1024,197813),(1024,204209),(1024,206417),(1024,211106),(1024,213416),(1024,213570),(1024,213578),(1024,214019),(1024,214021),(1024,214114),(1024,214115),(1024,214178),(1024,214371),(1024,214385),(1024,214417),(1024,214435),(1024,214597),(1024,214609),(1024,217090),(1024,217091),(1024,217093),(1024,217187),(1024,217250),(1024,217489),(1024,217681),(1024,263346),(1024,263761),(1024,269743),(1024,269745),(1024,271953),(1024,278952),(1024,279554),(1024,279555),(1024,279557),(1024,279714),(1024,279907),(1024,279953),(1024,328707),(1024,328709),(1024,328725),(1024,328818),(1024,329071),(1024,329073),(1024,329105),(1024,329137),(1024,329202),(1024,329297),(1024,332136),(1024,334853),(1024,335055),(1024,335215),(1024,335250),(1024,335441),(1024,337263),(1024,337327),(1024,337489),(1024,337492),(1024,342018),(1024,342376),(1024,342408),(1024,342440),(1024,342442),(1024,344066),(1024,345090),(1024,345093),(1024,345186),(1024,345250),(1024,345443),(1024,345448),(1024,345457),(1024,345480),(1024,345489),(1024,345674),(1024,345681),(1024,347138),(1024,347496),(1024,347560),(1024,348162),(1024,348163),(1024,348165),(1024,348258),(1024,348322),(1024,348514),(1024,348515),(1024,348520),(1024,348561),(1024,348579),(1024,348741),(1024,348746),(1024,361475),(1024,361650),(1024,361653),(1024,362674),(1024,362677),(1024,367637),(1024,367794),(1024,367797),(1024,367954),(1024,367957),(1024,374786),(1024,374946),(1024,374947),(1024,374978),(1024,375106),(1024,376834),(1024,376930),(1024,377026),(1024,377090),(1024,394418),(1024,395442),(1024,400722),(1024,400753),(1024,400977),(1024,407557),(1024,407921),(1024,408145),(1024,409602),(1024,409603),(1024,409698),(1024,409699),(1024,409762),(1024,409794),(1024,409858),(1024,409922),(1024,410627),(1024,427011),(1024,427013),(1024,427183),(1024,428037),(1024,428207),(1024,430255),(1024,433157),(1024,433354),(1024,440325),(1024,440485),(1024,442370),(1024,442371),(1024,442466),(1024,442467),(1024,442562),(1024,442568),(1024,442632),(1024,445443),(1024,594101),(1024,599381),(1024,606210),(1024,606370),(1024,606402),(1024,606530),(1024,606607),(1025,1123),(1025,1125),(1025,1219),(1025,1221),(1025,1224),(1025,1226),(1025,1231),(1025,1233),(1025,1234),(1025,1236),(1025,1365),(1025,1379),(1025,1507),(1025,2149),(1025,2213),(1025,2469),(1025,99666),(1025,99715),(1025,99717),(1025,100517),(1025,100751),(1025,100753),(1025,100773),(1025,100785),(1025,102993),(1025,102996),(1025,108113),(1025,165138),(1025,165202),(1025,165205),(1025,166255),(1025,166261),(1025,166287),(1025,166290),(1025,166293),(1025,166319),(1025,166325),(1025,166485),(1025,168367),(1025,168532),(1025,168533),(1025,171375),(1025,173652),(1025,178517),(1025,180820),(1025,180821),(1025,181589),(1025,183637),(1025,197896),(1025,197992),(1025,204106),(1025,204202),(1025,269642),(1025,269713),(1025,269738),(1025,269745),(1025,271953),(1025,335215),(1025,335221),(1025,335250),(1025,335253),(1025,335285),(1025,337492),(1025,337493),(1025,344660),(1025,344661),(1025,362888),(1025,362895),(1025,368015),(1025,395688),(1025,395695),(1025,397905),(1025,397908),(1025,400815),(1025,403025),(1025,403028),(1025,407985),(1025,410098),(1025,410196),(1025,430673),(1025,435793),(1025,442964)]

def limbs64 : List Nat → Nat
  | [] => 0
  | a::xs => a ||| (limbs64 xs <<< 64)
def rowWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => rawWords[z % 1024]! :: rowWords n (z >>> 10)
def rowHints : Nat → Nat → Hints
  | 0, _ => []
  | n+1, z => rawHints[z % 512]! :: rowHints n (z >>> 9)
def rowsPacked : Nat → Nat → List Row
  | 0, _ => []
  | n+1, z =>
    let k := (z >>> 4) % 16
    let h := (z >>> 8) % 256
    let p := z >>> 16
    let q := p >>> (10*k)
    ((z%16 :: rowWords k p), rowHints h q) :: rowsPacked n (q >>> (9*h))
def b0 : List Row := rowsPacked 23 (limbs64 [0x800ce01108200033,0x68c42003376c9310,0x3376c9e24c00ce0e,0x401120e68c9e00,0x420040112011081f,0x88420040111db248,0xb2789200401120e6,0x20e6889e0040111d,0x19a010d429054051,0x333b64c0520a80a2,0x448006c0d4150044,0x44689330d41500,0x1500447f5a20d415,0xd41500447fda20d4,0x72601500449fa010,0x1a22601500446894,0x761a226015004475,0x44831a2260150044,0x449f9db2601500,0x949d868815])
def b1 : List Row := rowsPacked 22 (limbs64 [0x4476c8f108170044,0x4476c8e1081800,0x20004476c811081f,0xac32004476c80108,0x33ac3300447bd823,0xc8f1b04200447bd8,0x7bd5e1b04200447b,0x44839831b0420044,0x447bc8e1b44200,0x4200447bd5d1b442,0x420144839821b4,0x8840088867bda32,0x64f0840288f7b444,0xeb1080111d8edb4,0x674eb1080111ef63,0xdb6310b1080111ef,0xd4e8805a310808d1,0xfe01699a51080912,0x39832786c0044741,0x839822786d00448])
def t0 : BT := .nd (blockTree b0) [4,63,883348,1785919,2095165] (blockTree b1)
def b2 : List Row := rowsPacked 22 (limbs64 [0x349d5ff688870044,0x44b53a1db68c9e02,0xd07f76da66949e02,0x12787bd823ac0111,0x156777bd833ac01,0x5576c8e10817004,0x155db2004207c010,0x557bd823ac330040,0x55ef2386c1080100,0x57bd5d1b04200401,0x60e6086c10801005,0x7bda220042004055,0xd113c2100202aa86,0xeb108010055763b6,0xac420040155ef62c,0xb1080100557bd9c3,0x8420040915db62d0,0x10055b63a60168,0x401560e6089e1b,0x102457bda23ac7e,0x156d8e976da2278,0x2559ddef608eb004,0xb220d688350540c0,0x71])
def b3 : List Row := rowsPacked 22 (limbs64 [0xee688870d40c0255,0xa20d412024571b21,0x9804809169ee3805,0x150155a7b8ddb688,0x122b5a011083507c,0xb496b4021a83e0a8,0x3b64c0840f82a02a,0x1b03508c1501553c,0x1a8460a81aab120a,0x355642e9c700b44,0xd38ddb6889808c15,0x106a1202a04aac85,0x202a04aa8471c02d,0x2aa8471bb6d11301,0x654b30f06a1282a0,0xdb200350a4150355,0x1502a02aa673305d,0x15015539c023606a,0xaa9cddb2606c0a8,0x4cced91c1a8660a8,0x805820d433054055,0xc11301982a02aa66,0x70cc150055333b6,0x8350540955ee609,0x540555c2df804791,0x4aad676c92108350,0x71c145a8841a82a0,0xe9])
def t1 : BT := .nd (blockTree b2) [5,32,63,67522,883348,1787874] (blockTree b3)
def t2 : BT := .nd t0 [4,32767,233736,883350,1722367] t1
def b4 : List Row := rowsPacked 23 (limbs64 [0x162c420d4150255,0x420d41502556d35a,0x15025574b8e01688,0x55529603688420d4,0xe04688420d415025,0x8420d415025574b8,0x415025542a120668,0x555529608688420d,0x8e0a688420d41502,0x88420d415015574b,0x106a0a812a9fe0e6,0xa802aba5c700b6e2,0xa00aaa391c3606a0,0x802aba8470d81a82,0xaac12663606a0a,0x2abfac10d81a82a,0xaaffb043606a0a8,0x2acf9008d81a82a0,0xab2c4343606a0a80,0x2cb10f0d81a82a00,0xe6fc023c86a0a812,0x65a8fc1a82a00ab4,0xb443f06a0a80aabb,0x200350540555c700,0x1a82a02aa0e68947,0x150155073a8d1100,0x219d8688800d4])
def b5 : List Row := rowsPacked 22 (limbs64 [0xee688860d4150155,0x8c4386a0a812ab8d,0x6a0a80aab8c2ed12,0x540155d8eb344438,0x501559dddb238350,0x22b59db278920d41,0x496b3b64906a0a81,0xb6d11281a82a04ab,0x2a1a82a04aaba71b,0x2a04aae3423b6d11,0xae971bb65a93c1a8,0x344a193c1a82a04a,0x93c1a82a04aae96b,0x82a04aada6b3b6c5,0xaae971bb6d113c1a,0x23c8d113c1a82a04,0x113c1a82a04aa854,0xa82a04aa863fbded,0x4aae971c02d113c1,0x4240cd113c1a82a0,0xd113c1a82a02aa85,0x9e0d41502553fc1c,0x150245749fddb6dc,0x1569ee3828b50d4,0x5562d473ac35054,0x155d9608eb0d4150,0x7518b3ac350540])
def t3 : BT := .nd (blockTree b4) [5,63,1986,65536,1721376,2095764] (blockTree b5)
def b6 : List Row := rowsPacked 22 (limbs64 [0xd68052b0d4150245,0x314b035054091692,0x2c0d4150245a737d,0x3505409169cdf805,0x150245a7b8da24bc,0x9165ee3689300d4,0x5a4b59994c435054,0xee3689310d415024,0xdb74c43505409169,0x9320d4150245a7b8,0x8350540914b74f68,0x4150245a4b5a014d,0x405569ee3805370d,0xaae37b9a256c3505,0x2bb6d12be1a82a02,0xb689600d41501555,0x4b186a0a812aa09d,0xa0a8122ba5c6edb4,0xa048b4e6fc02be06,0x2ad39bf00afc1a82,0x8b3bc02c106a0a80,0x25ad00b161a82a04,0xb44ca06a0a80aad,0x2650350540555c70,0x81a82a02aaa580da,0x52c10d132])
def b7 : List Row := rowsPacked 22 (limbs64 [0xe38059e0d4150245,0xa76883505405569e,0x441a82a02aae3805,0xd4150245b64a0edb,0x5409161ee37f9a20,0x155a7b8e01688350,0xdb26f805a20d4150,0x71c04d106a0a8122,0x1b441a82a048b4f,0xd106a0a8122d3d4b,0x1a82a048b4f71c08,0xa8122d3dc702b44,0x48b2f52c10d106a,0x2d3dc7053441a82a,0x474c02d186a0a812,0x2d334a1a82a06ab5,0x505409162ee94040,0x50245aebee016b43,0x9169ee3805b70d41,0xa7a96036dc350540,0xe3811b70d4150245,0x17103505409169e,0xc50d4150245a737e,0x3505409169cdf805,0x150245a4b5a017e8,0x292d685e010d4])
def t4 : BT := .nd (blockTree b6) [5,63,1986,866964,1786912] (blockTree b7)
def t5 : BT := .nd t3 [5,63,1986,277140,310239] t4
def t6 : BT := .nd t2 [5,63,1986,2047,310239,883348] t5
def b8 : List Row := rowsPacked 23 (limbs64 [0xe3805a20e4150245,0x16883a05409169e,0x980f015015571d3e,0x780a8122d55db688,0x2a02aa5ba7c02d10,0x2553fbb64c0f2210,0x38e016887d108150,0x50c9810815015575,0x4c0840a80aab8da2,0x420540555acedb16,0x2a02aae376da2260,0x155423c8d1130210,0xb8dee68898108150,0xf7b444c0840a80aa,0xa2260420540954fe,0x420540955d2e3805,0x555d2e3835a2260,0xae376db726042054,0xbb65a9362102a02a,0x6889b10815015571,0x520840a802ab8ddb,0xb82102a00aaedb24,0x38840a802abb6d11,0x22102a02aaf73168,0x815025571bb6d12c,0x5574b8e016899210,0x8e07689921081502,0x74b])
def b9 : List Row := rowsPacked 22 (limbs64 [0xd76da2108150055,0x49db688420540556,0xb442102a02aa5b9,0x21081501555d41b0,0x20a812296e75805a,0xa00ab4f71c02d10c,0x802ab04a39303602,0xaaea3044c0d80a,0x2abb0c11303602a,0xab063044c0d80a8,0x2acf8ed9303602a0,0xab2c3da758d80a80,0xaca4ec3043602a00,0xb3abfec10d80a802,0xbb6d113c3e82a04a,0x1d63e82a00aaea3f,0x4c0fc0a80aabdad1,0x7e0540155c6edb44,0xf81500557b9a241c,0x540555ee689221,0xa02aa869d5d86888,0x55764eaeb3444382,0x59db278982481501,0xb3b64c1240a8122b,0x1496])
def t7 : BT := .nd (blockTree b8) [5,63,2047,883348,884694,1786912] (blockTree b9)
def b10 : List Row := rowsPacked 22 (limbs64 [0xdb6089825c150155,0x444e9300a812a999,0x300a812aae9c6edb,0x12aba5c6ed96a4f1,0x5c6d12864f1300a8,0xb164f1300a812aba,0x1300a812ab69aced,0x812aba5c6edb444f,0x1508f23444f1300a,0x73444f1300a812aa,0xf1300a812aba5c6f,0xa812aba5c700b444,0xba5c706b444f1300,0x73444f1300a80aa,0xb7278980540954ff,0x980540915d2e376d,0x150155a7b8ddb2d4,0x122b8ddb688b7260,0xb4f71b44989300a8,0x5aca1a6c4c02a048,0x3b69b1300a8122d2,0xa6e4c02a048b496b,0x9300a8122d3dc6a1,0x2a048b4f71bb69b,0x8122d25accca864c,0x8b4f71b44a19300a,0x3dc6dba864c02a04,0x5])
def b11 : List Row := rowsPacked 22 (limbs64 [0xe368946260150245,0xdb6089805401561e,0x6d8226015005594d,0xb62c980540916777,0x4260150155a4b59d,0xa8122b8ddb6899,0xa048b496b3b6cc93,0xaad3dc6edb3c4c02,0xc6edb4ed11300a80,0x8dd6688980540915,0x69a226015024587b,0x88980540914b74f7,0x60150155a7b8ddb6,0xa802adb25076da22,0xa048b37bb6d11300,0x22d3dc6eeb444c02,0x4f52bbcd11300a81,0xc6f03444c02a048b,0xc2d11300a8122d3d,0x444c02a048b4f71b,0x300a8122d3dc6f2b,0x2a048b2f71bced11,0x122d3dc6f4b444c0,0xb4f71bd6d11300a8,0xdc700b444c02a048,0x53])
def t8 : BT := .nd (blockTree b10) [5,63,67522,375807,883348] (blockTree b11)
def t9 : BT := .nd t7 [5,63,67266,883348,1721376] t8
def b12 : List Row := rowsPacked 23 (limbs64 [0xe3825a2260150245,0xb6889805409169e,0xa3260150245a7b8e,0x980540d56a8e976d,0x2c5dd28076da6694,0xd7dbb6d69300a812,0x6edb6e4c02a048b5,0x2db9300a8122d3dc,0x64c02a048b4f71c0,0x20a8122d25acfd3b,0xa048b4f71bb6d113,0x2ab8d3301b444d02,0xc6edb444f1360a81,0xb65a9360a8122ba5,0x864d82a048b4f71b,0x360a8122d3dc6d12,0x2a048b4f71bb6d11,0x122d3dc7023444d8,0xb4f71bb6db9360a8,0xe9eedb444e02a048,0xbb6d113a0a8122b8,0x16c4f02a04aa5ba7,0x2a04aaea71bb6d1,0xaae971bb6d13244f,0x1bb6d33444f02a04,0xdb444f02a02aaeb7,0x22781501555d41ae,0x16e5276da])
def b13 : List Row := rowsPacked 22 (limbs64 [0xdb68994294150155,0x44c914c0a80aab8d,0x88ae0540915c6edb,0x70150245a7b8ddb6,0x540156bafb76dad3,0x500557dded608eb0,0x40156777b5823ac1,0x2459ddee6090705,0x15c65b9d5a24c415,0x7b8da25854305409,0xb949a250c150245a,0x1689500540915c65,0x2558150245a7b8e0,0x105409569ee3805a,0x915d2e376da258d6,0xa7b8ddb689610540,0xe3805a2584150245,0xdb6dd6105409169e,0xa2588150245a7b8d,0x6605409169ee376d,0x150245a7b8ddb689,0x9169ee3805a2598,0x57196ddb735a2054,0xee3949d668815024,0xe5176da205409161,0x7196])
def t10 : BT := .nd (blockTree b12) [5,63,67583,883348,1721376,2095165] (blockTree b13)
def b14 : List Row := rowsPacked 22 (limbs64 [0xe39d5fe688150245,0x52805a205409161e,0x16881502457196e,0xa20540915c65b9d6,0x1502457196e7b805,0x9154a5b9d603688,0x57196e75811a2054,0x6589d60768815024,0xe75825a20540915c,0x9db6dc1502457196,0x5b70540915c65b94,0x81700557196e7580,0x5c0155ef60ceb10,0x18005576d8342c42,0x600155ef608eb108,0x9024576d8242c420,0x9169ee376da22601,0xa7b8ddb688980780,0xdb608eb108200155,0x6758841000aab65,0x88980840915b2edb,0x60240245a7b8ddb6,0xc809561ee376da22,0x4c25f76d823ac420,0x76d833ac420cc095,0xdc66])
def b15 : List Row := rowsPacked 22 (limbs64 [0xef60ceb174420055,0xbd823ac5e1080155,0xf60c801b04201557,0x4408d821002aa2de,0x91e36084048af7b0,0xd821012adb1d2ed,0x12aba5c6ed93648,0xa5ecedb064f0d821,0x1a76758d821002ab,0x6a39d63608400aac,0xb04758d821002ab0,0xc19d63608400aaea,0x6758d821002aba8,0x29d63608400aaf7b,0x6758d821002abdec,0x9d63608400aaf7b4,0x760d821002abdedf,0xf43608400aaf7b06,0x58d821002abdec19,0x63608400aaf7b068,0x8d821002ac3cf7b0,0x3608400ab12bdec1,0xd82101a2c70f7b06,0x2d8d974c02c18])
def t11 : BT := .nd (blockTree b14) [5,2045,30852,233736,860688,1722367] (blockTree b15)
def t12 : BT := .nd t10 [5,63,883348,1721376,2029629] t11
def t13 : BT := .nd t9 [5,63,67522,883348,1787168] t12
def t14 : BT := .nd t6 [5,63,1990,883348,1786912] t13
def b16 : List Row := rowsPacked 23 (limbs64 [0x3649891b0420255,0x801b4420155551fe,0xda210122a2def608,0x8404ab6a743b6470,0xae87b3b6c113c368,0xb049d9d63688400a,0xc128e758da21002a,0xa8c11d63688400aa,0x7b04758da21002ab,0xec19d63688400aaf,0xb46758da21002abd,0xe01d63688400aaf7,0x4760da21002abde,0x11f43688400aaf7b,0x4858da21002abdec,0xb043688400aaf7b0,0xc10da21002ac3cf7,0x43688400ab12bde,0x10da2101a2c70f7b,0x80156d4db74402c,0x202557bd823ac711,0x741fddb2387d1d44,0x16087d1d4420255,0x981d4420155741fe,0xfc21002ab8ddb688,0xedb46758])
def b17 : List Row := rowsPacked 22 (limbs64 [0xdb699a5200420255,0xa2204420245741fd,0x871080956d8e976d,0x955d2e376da2260,0x2e376da264887108,0xda6688871080955d,0x8871080555d6e376,0x88402aaba7b9db68,0x2552b4eaedb4443,0x49fddb6899228842,0xf68d823ac4201557,0x6c11d621002aa4de,0xb047588400ab3c3b,0xc19d621002acc0f7,0x67588402aaf7b44,0xac42005549bded1b,0xb10801567776d833,0xc420245985ef60ce,0x80d571ed976d8c3a,0xb27876d93634eb10,0x46ca1d62101aab8d,0x5c02456ca4ddaedb,0x1569ee376da2260,0x557bd833ac7e1b0,0x916757fd8221c6c0,0xa7b8ddb26c901b00])
def t15 : BT := .nd (blockTree b16) [5,2047,65536,883350,1721376] (blockTree b17)
def b18 : List Row := rowsPacked 22 (limbs64 [0xdb649892786c0255,0x823ac6c0055749fd,0x8eb1b001566f755,0x23ac6c00557b5d86,0xceb1b00556707bd8,0x8d800aa937bd9460,0x36002acdeea30675,0xda00ab37bdec19d6,0x681a2bdec11d63f0,0x6d4db743b6c113c3,0x7bd94608eb1b4055,0xea304758da00aa93,0xdec11d636802acde,0x113c3e8ea04ab37b,0xc0ea04aae83fbb6c,0x4aae971bb6d113c4,0x3fbb6c116c4f0ea0,0xec344758ea00aae8,0x444f13043812acea,0x30438122ba5c6edb,0xe048b4f71b44a19,0x122d3dc6edb444c1,0xb4f71c02d1130438,0xdc6edb6e4c10e048,0xbb6d1136438122d3,0x14f71])
def b19 : List Row := rowsPacked 22 (limbs64 [0xdb68992278870255,0xa227887025574b8d,0x87015575b8ddb699,0xaaae9ee76da2278,0x4b73abb6d113c438,0x96e756894321c091,0x76da254087024571,0x6895621c09169ee3,0x688870245a7b8ddb,0x21c09161ee39d5d6,0x2457196e5276da2,0x15c65b9d5db68887,0x196e7b76da221c09,0xb9d6016888702457,0x576db721c0915c65,0xb6889002457196e7,0x23ac0155c65b9d5d,0xceb00559e26f76d8,0x5700916779bddb60,0x245a7b8ddb68961,0x15c65b9d5db6895c,0x796e87949db68809,0xba1e75805a202458,0x20d415000095a1e5,0x5000095a9ee3805a,0x29ee376da22601])
def t16 : BT := .nd (blockTree b18) [5,65599,67542,883348,1721376] (blockTree b19)
def t17 : BT := .nd t15 [5,30852,67583,860690,1721376] t16
def b20 : List Row := rowsPacked 23 (limbs64 [0xdb68898054010356,0xb80200cdc3aa3a5,0x200ccf7b0475884,0x4ccedb04858840b8,0xedb04758840f8020,0x21066008133369b2,0xcc6e333b6c11d6,0xcf7b04758ba21002,0xb04400d82100202c,0x1b042004095916f7,0x4099ad8e976c8e,0x4bd9db6089e1b042,0xb3ac6c1080101667,0x82100200cd736093,0x200ccc128e758d,0xccea304758d821,0xcf7b04758d821002,0xb06758d82100200c,0x758d82100202ccf7,0x42004019b08f7b44,0x40199ef700eb1b0,0x199ef608ec1b0420,0xef608fa1b0420040,0x90b1b0420040199,0x21b0420040199ef6,0x42004019a1e7bd8,0x4019a257bd821b,0xd5a387bd821b042,0x6e9805821b042004,0x5b1b])
def b21 : List Row := rowsPacked 22 (limbs64 [0xa23ac7e108010066,0x888010801025676d,0x8010166b63a5db6,0xcc937bda2608eb1,0x3bbb6c11d6210020,0xdec11d62100200cd,0x59d62100204ad30b,0x100206cd916d3b6c,0x24ddcedb44ca1d62,0x3ac7e1b00100666d,0x9e1b00103567bd82,0x2cd6c6dba5db608,0x6f7b28c11d636002,0x1823ac6c00405992,0x8d80080335a66f75,0x80b34def7b0475,0x6b4cef37bb6c11d6,0xe016883505402025,0x898054020256a7b8,0x4020656a7b8ddb68,0x170702ddb688870d,0x108030066a7b8c46,0x402567bd823ac6c,0x6a7b8e0168835054,0xddb6889805404025,0x8870d4040456a7b8,0x95a9ee311839db68,0xe3805a20d41501c0,0xa22601501c095a9e,0x29ee376d])
def t18 : BT := .nd (blockTree b20) [6,2,2047,30854,233736,860688,1722367] (blockTree b21)
def b22 : List Row := rowsPacked 22 (limbs64 [0x823ac6c108080066,0x88350540902567bd,0x54090256a7b8e016,0x656a7b8ddb688980,0x2ddb688870d4090,0xb0066a7b8c461707,0x66609473ac6c0d40,0xb9823ac6c1080b00,0x21b0350540c03667,0x601b338da2c88358,0x643dcd11001a82a0,0xd415030119a3ae3,0xc6c8aa85ddb68898,0x5a20d4150301159,0xc0366e696e9e0f8,0x2c8835822606c054,0x63e82a0601b338da,0xd59f6e3683dcd11d,0x4f76da2260150300,0x3606a0601b3734b7,0x59c6d1643dcc110e,0xb76da221c350301d,0xb748b74f11838180,0x700b043606a09012,0x44006a0901ab53dc,0x20256a7b8c1cedb4,0xaebeddb678eb0d41,0xdb6097c0d4120256,0x7e0d412025671e61,0x12025671e61db609,0x6aebee3876d9e0d4,0xe3e76da20d412025,0xaebe])
def b23 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4140066,0x8eb1b0140066761,0x50541504669d5d86,0xb8d095576da22603,0x688350541504568d,0x4115b871b2dd5201,0xb75476da22601505,0x3505c150166e1c6c,0x2a04ccd676c8e108,0xdad00b042106a0b8,0x91c1a82e0a812b36,0x82e0a8133525aced,0xccdb6b3b6c113c1a,0x128e7586a0b82a00,0x47586a0b82a00ccc,0x6a0b82a04acea30,0x82a02cd496b402c1,0x99acedb044c0840b,0xe609071081705401,0x89e260170540999e,0xc1502566db59db60,0x66a4b59db6089805,0x46c108350741502,0xd41d0540959c2df8,0x54059a9cdf8046c0,0x1fddb2606c1081d0,0x400841a83e0a81b3,0x540958f8d611bb6,0x9a92d676c800d41f,0xb648eb1081f05401,0x1d])
def t19 : BT := .nd (blockTree b22) [6,55,30852,67522,860688,1721376] (blockTree b23)
def t20 : BT := .nd t18 [6,16,1986,65599,883348,1721376] t19
def t21 : BT := .nd t17 [6,2,63,1986,883348,1786912] t20
def b24 : List Row := rowsPacked 23 (limbs64 [0x821b03508c150466,0x36668b2174e3805,0x29661e1b03508c15,0xa8460a8233519acd,0x174e30bbb6d11001,0x1d61a8460a813332,0x82a08cccb623ccc1,0xe9acedb167586a11,0xd81182a08cce3642,0x1642e9c6edb044c0,0xc758d81182a02ccd,0xc230540599672cbd,0x81332c9f87b9823a,0x1c02c10d81a8480a,0x6a1202a06cc847,0x2664238c2eedb444,0x76d822606c090150,0xd4250540d9908e3,0xcd40653125976ceb,0xf3b6c106a1282a04,0xa84e0a81b33dd970,0x93c9b694b30f0d81,0x7b9821b027054059,0x1a8520a81332d61e,0x6cc6e333b6c11d6,0x6ed9003606a1502a,0x50cc1503663b1cc4,0x1b8cc1776d822003,0xc11c21a8660a8133,0x1982a02cc6e333b6,0x998dcc12867586a,0x9db5fceb0d433054,0xc350cc1502663819,0x40998dc6676d823a,0x5de4608eb0d43305,0x370])
def b25 : List Row := rowsPacked 22 (limbs64 [0x823ac350cc150166,0x6a1982a04cc6e7bd,0x1331b8ccedb80758,0xbb6c11f41a8660a8,0x86a1982a02cc661a,0x540599c6edb0482,0x3199db6090b0d433,0xcedb041a8660a823,0xa80b34f1a4bf6b43,0x33470edb041a8660,0x8241ceb0cc150066,0x8eb0cc15016676d,0x982a04ccbf7b9db6,0x16cab3abb6c11d61,0x470902106a0a8133,0x1a82a04ccd86b3b6,0x33a5c6a191c36084,0x6470d82106a0a813,0x41a82a04cce971bb,0xb321508f211c3608,0xde470d82106a0a80,0xb0420d41502663fb,0x541199d2e38288e1,0xb61db2906c108350,0x835054119a96ee71,0x7874b8ddb2d46c10,0x6c10835054099af5,0x15026674b8d824c4,0x2e376d5d1b0420d4,0x46c108350540599d,0x6a0a81331fdef57,0xe971c02c10d821])
def t22 : BT := .nd (blockTree b24) [6,63,1915,1986,233736,860688,1722235] (blockTree b25)
def b26 : List Row := rowsPacked 22 (limbs64 [0x821b0420d4150266,0x350540999d2e3811,0x642a12066086c108,0x1821b0420d415026,0x835054099954a582,0x6674b8e0a6086c10,0x39821b0420d41501,0x60841a82a06cc7f8,0x26674b8c2f00b443,0x805c01b0420d4150,0x108350540d99d2e3,0xcce96238e0a76c6c,0xa3b6360841a82a04,0x106a0a82333a5c72,0x4f8e311bb6400f22,0x9002106a0a81b33a,0x40d99d2e30bb44a1,0x5ddb62c801083505,0x841a82a06ccda6b0,0x674b8c2eedb44400,0x1a2200420d415036,0xa0a8133215081779,0x7f0bbded11002106,0x44400841a82a06cc,0x15036674b8c2f00b,0x61776db7200420d4,0x62106a0a81b33a5c,0xd99d2e30bbb6d110,0xdb68884108350540,0x1a82a0acce97185d,0xa85c1cedb4443884,0x835054099aa94f1,0x2666db59db608881,0x76da2228420d4150,0x1d2e3])
def b27 : List Row := rowsPacked 22 (limbs64 [0xa2238420d4150366,0xa81333a5c61776d,0x971cc2ed91c2106a,0x44f0841a82a02cce,0x8350541198f8edb4,0xd86b08ddb608a410,0xb0108350540999ee,0x15046674b8e01608,0x61776da235c420d4,0x20d41503668138df,0x409c6fb76da23844,0xa19d62106a0a8133,0x1a82a06cce36d316,0x1b69acedb1675884,0xb3ac420d41503667,0xa81b31e952177918,0x6b3ccc59d62106a0,0x108350540599c6db,0xa81b3295ef62ceb,0x37dbb6ce1d62106a,0xb10835054059a0ee,0xa0a81b3295ef670e,0xe37dbb6cf1d62106,0xeb108350540d9a04,0x6cd0271bee01688,0xcedb7a758841a82a,0x20d415036671b69a,0x3c5cc3576d8b3e84,0xc11f82106a0a80b3,0x420d41503666dbcc,0x338db6d676d8b3f0,0x6c5a162106a0a80b,0x4420d415036671bb,0x3a5c61776da256])
def t23 : BT := .nd (blockTree b26) [6,63,1986,2047,66064,96916,1721376] (blockTree b27)
def t24 : BT := .nd t22 [6,63,1986,2047,30852,860688,1786920] t23
def b28 : List Row := rowsPacked 22 (limbs64 [0x1608420d4150266,0x350541599d2e3986,0xa5fb5a1e76d8b108,0x106a0a81334f1b4c,0x4ccda6b470edb162,0x1c3b6cf0841a82a0,0x2106a0a8333409f7,0x2176e31ac02edb44,0x841a82a04cd3a74b,0x133409f71f3b6d10,0xcaeedb442106a0a8,0x841a82a12ace971,0x7189c481800402d1,0x4150366e1ba59154,0xe0e39661e688420d,0xf02106a0a81332f9,0x2a04acd76b4b30f3,0xd4f71c02d10861a8,0xc1ed10861a82a08a,0xa0a812b7c7dd4f71,0x33525aced91c2406,0xb6d11d62686a0a81,0x9e1a82a04ad02463,0x2a00cd4f71c02d10,0x4acc128e758b01a8,0x6b304988b01a82a0,0xc10b01a82a04ad49,0x1a82a06ad496b402,0x5a9ee307402d10b2,0x3805821a03505409,0x1a035054095a9ee,0x5054095a9ee3805c,0x29ee3805821a83])
def b29 : List Row := rowsPacked 22 (limbs64 [0xab1f86c0d4150166,0xd81a82a02cce376c,0x540599c700b043f0,0x5d8251c801b0350,0xc11003606a0a80b3,0x6c0d41501660bba8,0x2a02cc8b76182200,0x82f3e3b6400d81a8,0x608861b035054059,0x3606a0a813338dee,0x2cce311b04a310e,0xceb304438d81a82a,0x88e1b0350540999e,0x415025674b8ddb27,0x56a7b8d432386c0d,0x8ddb2386c0d41502,0x386c0d4150166a7b,0xa82a04ad6c9bddb2,0x4cd4f71c14470d81,0xedb044a0d81a82a0,0x3606a0a81332e9c6,0x2cce3423b6c112a,0x2c12864f0d81a82a,0x89e1b0350540999d,0x415026674b8ddb60,0xa84791822786c0d,0x89e1b0350540999,0xd4150266459fdef6,0x9d2e3805822786c0,0x6089e1b035054099,0x42a1206])
def t25 : BT := .nd (blockTree b28) [6,63,1986,30852,32767,66064,1721376] (blockTree b29)
def b30 : List Row := rowsPacked 22 (limbs64 [0xa22786c0d4150366,0xa81333a5c60e76d,0x93fbb6e013c3606a,0x6520d81a82a04ace,0x81a82a02cd4f71bb,0x40599c6edb04530d,0x8ddb688a61b03505,0xd9563606a0a812b3,0x606a0a812b53dc6e,0xa803353dc6ed96a3,0x33304a39743606a0,0x4a31783606a0a80,0x197c3606a0a80b33,0xc0d415016671b04a,0xa00cce376d822f86,0xaced9d6698d81a82,0x1bb66d8d81a82a04,0x30d81a82a00ccd17,0x81a82a00ccea3047,0x82a00ccec304738d,0xcca3a6a758d81a,0xcc127a758d81a82a,0x28e758d81a82a00c,0x758d81a82a00ccc1,0xd81a82a00ccd128e,0xa82a00cce028e758,0xa00ccea304758d81,0xec304758d81a82])
def b31 : List Row := rowsPacked 22 (limbs64 [0xa23ac6c0d4150066,0xac6c0d4150166751,0xa82a00cc0e761a23,0xa00ccea380758d81,0xccec380758d81a82,0xc3a8758d81a82a02,0xb1b0350540198472,0x35054019a4276ce,0x54019a5876ceb1b,0x199ee620f31b035,0x98251cfa1b035054,0x608fa1b035054019,0xfa1b0350540199d4,0xb0350540199d8608,0x50540199ed608fa1,0x40199db63d031b03,0x998251d0b1b03505,0x46090b1b03505401,0x50b1b0350540599d,0x6a0a812b3dddb6a,0x812b539be98a4a36,0x39bf00a4a3606a0a,0x12543606a0a80335,0xc3606a0a812b3b6c,0xa0a812b1d72ac125,0x2b53dc6c125e3606,0xc6c12603606a0a81,0x4bd])
def t26 : BT := .nd (blockTree b30) [6,63,1986,30852,233736,860690,1722367] (blockTree b31)
def t27 : BT := .nd t25 [6,63,1986,30852,67583,860688,1787903] t26
def t28 : BT := .nd t24 [6,63,1986,2047,860688,883348,1786912] t27
def t29 : BT := .nd t21 [6,63,1056,1986,30852,66064,1721376] t28
def t30 : BT := .nd t14 [5,2047,30852,860735,862162,1786912] t29
def b32 : List Row := rowsPacked 23 (limbs64 [0xa24c46c0d4150256,0x6c0d4150256a7b8d,0x150256a7b8dc04c4,0x62dd3d824c86c0d4,0xe014d46c0d415025,0xc6c0d4150066a7b8,0xd41500668798251,0x1501668e18251c6c,0xce37b98256c6c0d4,0xbb6ae8d81a82a04a,0x8d81a82a02cd4f71,0x5405994aedb04af,0x3209db609601b035,0x6c12c63606a0a813,0x81a82a04ace971bb,0xa00cd4e6fc02bb0d,0xccedb04bc8d81a82,0xdb04bd0d81a82a00,0x4bd8d81a82a00cce,0x8d81a82a04acedb0,0x82a02cd4f71c02bf,0x99c700b28c10d81a,0x3651821b03505405,0x43606a0a80b32960,0x415006652c10ca30,0x6676dc76086c0d,0x6869d46086c0d415,0x9d46086c0d415006,0x6086c0d415006687,0x8e1d4])
def b33 : List Row := rowsPacked 22 (limbs64 [0xd86086c0d4150066,0x86c0d4150066871,0xc0d4150066879d86,0x41500668e1d86086,0x66861db6086c0d,0x6869db6086c0d415,0x1db6086c0d415026,0x35054095b316c94,0x4095a1ee37f9821b,0x9ee3805821b03505,0x5821b035054059a,0x606a0a812b5b26f8,0xa812b53dc7013043,0x53d4b01b043606a0,0x23043606a0a812b,0x3606a0a812b53dc7,0xa812b4bd4b04304,0xb53dc7053043606a,0xb083043606a0a812,0x43606a0a812b1d72,0xa0a812b1d72b08b0,0x2b1bb31093043606,0xd300b063606a0a81,0x83606a0a812b551,0x6a0a81b338e9f00b,0xe940c02c9312360,0x9891b0350540d9a3,0xa04ad18552060364,0x4f71c02cb0d81a82,0x1])
def t31 : BT := .nd (blockTree b32) [6,63,1986,30852,860688,1720383,1823016] (blockTree b33)
def b34 : List Row := rowsPacked 22 (limbs64 [0x16686c0d4150256,0x6c0d4150256a7b8e,0x150256a7b8e01688,0x6a7a96036886c0d4,0xe046886c0d415025,0x46c0d4150256a7b8,0x4150256aebee016a,0x56a7b8e016dc6c0d,0x8e017006c0d41502,0x6c0d4150256a7b,0xd4150256a7a96037,0x256a7b8e047006c0,0x9d6107006c0d4150,0x70c6c0d415025671,0xd4150256a7b8e01,0x356a737e017246c,0x7b8e0a76c6c0d415,0xd8d81a82a04adb98,0xa82a04ad4f71ca8e,0x4ad4f71c02fd8d81,0x6fc4d008d81a82a0,0x758da1a82a00cd4e,0xda1a82a04acf7b04,0x2a04ad5474c02c10,0xce3a7bb6468e01a8,0xc02c10e01a82a04a,0x8e61a82a00cce3a7,0x1a82a00ccf731075,0xf7344758e6])
def b35 : List Row := rowsPacked 22 (limbs64 [0x821f4750d4150366,0xa82b345dd280805,0x90bbb6d11303a86a,0xd41503668db8d095,0x6368476da2294750,0x1d63a86a0a803362,0x3a86a0a80b3344a3,0x1501661abacd11d6,0xd897b9a241c750d4,0x3dcd10ea1a82a04c,0x86a0a82ab295850f,0x1b2dd601900b443a,0x801e435054095b87,0x35054019a9ee376c,0x540199db63ceb1ec,0x199db688eb1ec350,0xdb609031ec350540,0x88eb1f0350540199,0x1f8350540999db6,0x501667185ddb6888,0xe376da227c7e0d41,0x4580fc1a82a00cc,0x58fc1a82a00ccedb,0xc1a82a00ccd12867,0x82a02ccedb44758f,0x982ef2344758fc1a,0xf688eb1f83505401,0xceb1f8350540199e,0x1f8350540599db6d,0xd5db688fa])
def t32 : BT := .nd (blockTree b34) [6,63,1986,30884,233768,860688,1722338] (blockTree b35)
def t33 : BT := .nd t31 [6,63,1986,30852,864784,1791008] t32
def b36 : List Row := rowsPacked 23 (limbs64 [0xa24747e0d4150066,0x847e0d415016676d,0xa82a00cc3576da24,0xa04ccedb44918fc1,0x850f3b6d10fc1a82,0x443f06a0a80b34f9,0xd41502567dc70edb,0x256a7b8e1e6887f0,0xb5a1e7e07f0d4150,0x8787f0d4150256a4,0xd41503666b27a28,0xa5c60e76da227880,0x12624006a0a81ab3,0xd4150356a7b8c1cd,0xd496b039434d8800,0x3b69b1001a82a06a,0x350540d5a92d607,0xab53dc60e50d3720,0x1ceda6e4006a0a81,0x800d4150356a7b8c,0x6ad496b0399950c,0x307344a19001a82a,0x3200350540d5a9ee,0xa822b53dc60e6dd4,0x8481cd12884006a0,0x1001a82a04ac5ba7,0x82a04ad4f71bb6be,0xcd4f71bb6bf1001a,0xbbb6c11001a82a02,0xb200350540d581d3,0xa8133525ac0e76d8,0x73b6d13284006a0,0xe3])
def b37 : List Row := rowsPacked 22 (limbs64 [0xdb678800d4150356,0x1a82a04cd4f71839,0xb38c1cedb4ed1100,0xceb3444006a0a81a,0xd415035687b8c1,0x6cd4f71839db6888,0x37bb6d11001a82a0,0xd4150356b638c1d,0xad4f71839dd68880,0x73bcd11001a82a06,0x350540d5a9ea50,0x1ab53dc60e781a22,0xc1cf0b444006a0a8,0x8800d4150356a7b8,0xa06ad4f7183a0168,0xe9073b6d19001a82,0xa520035054119aa8,0x5a2ee940039db699,0xe76dad200350540d,0x6a0a81ab575f60,0x356a7b8c1cedb6e4,0x83a016dc800d4150,0x1001a82a04ad4f71,0x82a04ad4f71bb6e2,0xad4f71bb6e29001a,0x73f4ed9001a82a06,0x435054115a92d60,0x6e1d51d20e76da22,0x9db688820d415035,0x61a82a06ad4f7183,0x99a9ee307344a190,0xdb6899420c350540,0x71839])
def t34 : BT := .nd (blockTree b36) [6,63,1986,65536,866964,1721376] (blockTree b37)
def b38 : List Row := rowsPacked 22 (limbs64 [0x3688830d4150456,0x540d5b7f4f7183a,0x3dc60e76db720c35,0x12864206a0a81ab5,0xd4150356a7b8c1cd,0xd4f71839db688840,0x408d11081a82a06a,0x350540d5a9ee307,0xab53dc60e76db721,0x1cedb444286a0a81,0x860d4150456a7b8c,0x98b74f09039db688,0xb6889821c3505415,0x2b353e36847485dd,0x3b6d113c4386a0a8,0x50556aa53c6a1707,0x7031a250c870d41,0x86a0a82b316ea817,0x8e90bbb6d132443,0x870d4150666a7c6d,0xa3b0461776da6688,0x1c35054195a3684a,0xb2dd501c0c76da22,0x221c35054119b871,0xaab54a938dee76da,0x76da221c35054119,0x4155aa8b5423b275,0x9e0c791a221c3505,0x1a82a0cadc34316e,0xd63612063dcd110e,0xe1a82a0cadc374a,0xd96ea80e06402d11,0x110e1a82a0aadc38,0x6e1d50b74f0640cd,0x1db6dc870d415065,0x256e1c6cb7540703,0xb59db608880d4150,0xa4])
def b39 : List Row := rowsPacked 22 (limbs64 [0xdb6888a0d4150256,0x8b0d4150356a7b8d,0x6cdc3aa399db688,0x8edb44c91181a82a,0xc0d41504568da12a,0xb871b2dd51db6888,0x76cb5238350540d5,0x6a0a81ab53dc60e,0x56a7b8c1cedb4447,0x8e6176c8e0d41502,0x88900d4150656a7b,0x1c6cb75407031db6,0x22c09e0d4150266e,0x50540999d2e376d8,0x813eddb688eb2783,0xa26089e0d4150366,0xa81b33a5c61776d,0xe71cc2edb044f06a,0x2278350542159d26,0x1557609c300076da,0xf0d4150266e1b8d9,0x959c60e76da26509,0xe3805a227c350540,0x9228835054119a9e,0x5a36e94205ddb689,0x676d822903505409,0x229835054099a92d,0x503567185ddb6898,0x71839db688ad0d41,0xc115e1a82a04ad4f,0x1a82a04ad4f71bb6,0x4ad4f71bb6e015e,0xf71b04989601a82a,0x14])
def t35 : BT := .nd (blockTree b38) [6,63,1986,65800,862207,883348,1721376] (blockTree b39)
def t36 : BT := .nd t34 [6,63,1986,65544,883348,1721376] t35
def t37 : BT := .nd t33 [6,63,1986,32767,235519,883348,1721376] t36
def b40 : List Row := rowsPacked 23 (limbs64 [0x1608b00d4150256,0xb00d4150256a7b8e,0x150256a7b8e01688,0x6a7b8e01700b00d4,0xddb70cb00d415025,0x8b20d4150256a7b8,0x415025671d3e0460,0x56a7b8ddb688b80d,0x7e1e608bf0d41502,0x88c10d41502566b2,0xd4150166aebee016,0x4acf776d8242cd00,0x7dc02c11a01a82a0,0xa19ae1a82a04ad5d,0x1a82a04ad5d7db44,0x4ad5d7dbb6d11ae,0xd7dc02d11ae1a82a,0x6d69ae1a82a06ad5,0x5054095abafb073b,0x95abafb76db735c3,0xfb76da2360350540,0xa236435054095aba,0x35054195abae376d,0x1976ba0c76da2368,0x7c35054095b87267,0x54095abafb805823,0xabafb76da2380350,0x6894338435054095,0x38435054095abafb,0x54095abafb76da2,0x2bafb76db738435])
def b41 : List Row := rowsPacked 22 (limbs64 [0xdb688e30d4150256,0xe40d4150166aeb99,0x2a04ac6e76d823ac,0xce3373b6c11c81a8,0xbb6c11cc1a82a00c,0x829d61a82a02cd3b,0x350540d98dcedb04,0x36d359db62d0b3ac,0x4989d61a82a04ace,0x61a82a02cd5d7db4,0x40958f13bb04a19d,0x92d662d433ac3505,0x51433ac35054059a,0x586a0a812b3eda26,0xa80b3575f6cf2867,0xa8b44c92887586a0,0x8251ceb0d4150066,0x1ceb0d4150066689,0xb0d4150066985825,0x415006676d82600e,0x6676d91608eb0d,0x6751a2608eb0d415,0x1a2608eb0d415016,0x1d61a82a00cc9376,0x1a82a02ccedb84c1,0x19846fbba8c11d6,0xa61751823ac35054,0x751823ac35054059,0x8e77])
def t38 : BT := .nd (blockTree b40) [6,63,1986,229691,883348,1721376] (blockTree b41)
def b42 : List Row := rowsPacked 22 (limbs64 [0xdb608eb0d4150066,0x8eb0d41500667dd,0xb0d41500668f1db6,0x41500669dddb608e,0x1669f9db608eb0d,0xe9dde4608eb0d415,0xec11d61a82a00cc0,0x1d61a82a02cd3bbd,0x540999c6f7344c4,0x9b99d6689893ac35,0x462ceb0d41501664,0x61a82a04acd676d9,0xa04cd496b3b6c59d,0xad37bb6c59d61a82,0x167586a0a812b645,0x6a0a80b3525acf33,0x16671bb6d131e758,0x76da2640eb0d4150,0xca1d61a82a02cce6,0x350540999f6edb44,0x644245e4689943ac,0xda2650eb0d415026,0xc350540999268c7b,0x56719b9db6dd943a,0x59db654eb0d41502,0x70eb0d4150256a4b,0xd4150256aebeddb6,0x66aebeddb678eb0,0x76dbb688eb0d4150])
def b43 : List Row := rowsPacked 22 (limbs64 [0x1688eb0d4150256,0xeb0d4150256aebee,0x150256aebee03688,0x6aebee04688eb0d4,0xe016c8eb0d415025,0xceb0d4150256aebe,0x4150256aebee016d,0x56aebeddb6e0eb0d,0x59db6f4eb0d41502,0xeb0d4150066a4b,0xa0d41501669dddb7,0xa04ac239dddb608f,0x49733b6c59f41a82,0x44c91f41a82a08cd,0x4cc894420aacf23,0xaedb44ca1f41a82a,0xc7d06a0a812b222b,0xa0a812b575ccedb3,0x2b575cd00b447d06,0xcd023447d06a0a81,0x47e06a0a812b575,0x6a0a812b439acf33,0x12b525acedb167e0,0xcdcedb048286a0a8,0xb048586a0a80b338,0xd41502566b4eeed,0x366a7b8ddb62d0b,0x376da26510b0d415,0xe86a0a812b3dddce,0x575f700b448])
def t39 : BT := .nd (blockTree b42) [6,63,1986,233736,883348,1721376,2064384] (blockTree b43)
def t40 : BT := .nd t38 [6,63,1986,233736,860688,1720383,2066299] t39
def b44 : List Row := rowsPacked 22 (limbs64 [0x59879240d4150256,0x270d41503564f35a,0x6adcea4b59db609,0x96b3b6caa501a82a,0x24a0350540d5b9d4,0xa812b73a9ef0965a,0x525ad2cbf09406a0,0x2cc509406a0a812b,0x9606a0a812b439ad,0xa812b38f30edb04,0xb53dc6edb449686a,0x6d13049886a0a812,0x49886a0a812b53dc,0xa0a822353dc730b0,0x551c612003449886,0xedb449886a0a81ab,0xd4150356e753dc6,0xadcea7b8e0168931,0xb4b30f2701a82a04,0xca861a82a06ad496,0x54095a9ee30bb44a,0x9c7986097c50c350,0x6097e50c35054095,0x50c350540959c798,0x540959c66e71582,0x5abafb8e19e50c35,0x3805a250c3505409,0x250c35054095a9ee,0x5054095abafb8f9a,0x29ee395da250c3])
def b45 : List Row := rowsPacked 22 (limbs64 [0x1689550d4150356,0x1a82a04ad4f7183a,0x6ad4f71c02c12ae,0x3073b6d12b21a82a,0x2564350540d5a9ee,0xa81ab53dc60e805a,0xb8c1cedb6eac86a0,0x6895a0d4150356a7,0x82a08ad4f71839db,0x9e12073b6d12b61a,0x44ae06a0a832b16e,0xe365baa03818edb,0xdb44b286a0a81ab7,0xd4150356a7b8c1ce,0xd4f7183a01689650,0xc02c12d01a82a04a,0x2f81a82a04ad4f71,0x82a04ace3cc3b6c1,0xad4f71bb6cf2f81a,0x1bb6e02f81a82a04,0xdaf81a82a04ad4f7,0xa82a04ad4f784b2e,0x4ace3a7bb6c12fa1,0xcc3b6c12fc1a82a0,0xd12fc1a82a04ace3,0x1a82a04ad4f71bb6,0x4ad4f71bb6e02fc,0xf71caeedafc1a82a,0x2edafc1a82a04ad4,0xe1a82a04ad4f784b,0x14f71cc300af])
def t41 : BT := .nd (blockTree b44) [6,63,1986,524288,883348,1786912] (blockTree b45)
def b46 : List Row := rowsPacked 22 (limbs64 [0x3689820d4150256,0x820d4150256a7a96,0x150256a7b8e04689,0x6a7b8e016dd820d4,0x9db711820d415025,0x5820d4150256719b,0x4150366719b9db71,0xa4bf9de1e76d820d,0xb6c106a0a81ab4f1,0x150166e7358dd11b,0xce39de3876d820d4,0xc78edb041a82a04a,0x3041a82a06ad4f71,0x4095b9cd665c3cf3,0x9ee3936016083505,0x860160835054095a,0x835054095a9ee39,0x54095a9ee398e016,0xa9ee399201608350,0x9a20160835054095,0x60835054095a92d6,0x54095a9ea598603,0x5a9ee39860460835,0xe986106083505409,0xe608350540959c66,0x50540d993e6891e1,0x5fa961e7b9a26243,0xd13121a82a0aace6,0x56e1c6cb75406402,0x3203689890d41505,0x70e325baa0])
def b47 : List Row := rowsPacked 22 (limbs64 [0x3876d8b0d4150256,0x940d4150366a4b5a,0x32fd5ae3879db689,0xedb44ca06a0a813,0xa1a82a06acd63e47,0xd5b9d496b43cedb2,0xe3879db678350540,0xcf06a0a812b73a9e,0xa812b575f71c3b6,0xb575f71cbb6cf06a,0x71f3b6cf06a0a812,0x6cf06a0a812b575f,0xa0a812b53dc7253b,0x2b53dc700b44d106,0x1900b4ad106a0a83,0x812b70e36e92dd3c,0x75f700b5cd106a0a,0xb64d106a0a812b5,0x106a0a812b575f70,0xa812b53dc700b6ed,0x53dc700b80d106a0,0xedb88d106a0a812b,0xd106a0a812b53dc6,0xa81ab53dc6edb9c,0x753dc700bb6d106a,0x376da20d4150356e,0xa82a04adcea7b8e0,0xcad4f71c08edb441,0x640cedb441a82a0,0xa04adc37396e9e1f,0x4f71c28edb441a82,0x1])
def t42 : BT := .nd (blockTree b46) [6,63,1986,860820,1721376,1824040] (blockTree b47)
def t43 : BT := .nd t41 [6,63,1986,860688,883348,1786912] t42
def t44 : BT := .nd t40 [6,63,1986,260492,1008144,1824040] t43
def t45 : BT := .nd t37 [6,63,1986,96388,852496,1721376] t44
def b48 : List Row := rowsPacked 23 (limbs64 [0x3d76da20d4150256,0xa20d4150256a8c0a,0x150256aebee3e76d,0x6aebee3f76da20d4,0xe4076da20d415025,0xda20d4150256aebe,0x4150456a7b8e4c76,0xf423a65276da20d,0xdb68835054095b87,0x35054095a9ee3955,0x95a9ee3959db688,0xee395ddb68835054,0x5e468835054195a9,0xb873a74b9cb74f80,0x805f8688350540d5,0x6a0a82a373a9ee9,0xe770ea8e300402d1,0x1805a20d4150356,0x1a82a0eadcea7b8e,0x6e9e1f0640d00b44,0x350540d5b86e9739,0xb73a9ee984e01688,0x70f402d106a0a812,0x2d106a0a81ab53dc,0x50256aebec531c40,0xa7b8e57805a20d41,0x59805a20d4150356,0x1a82a06adcea7bc2,0x5b9d4f71cb700b44,0x3986016883505409,0x168835054155a9ee,0xdc3aa43d08e99d60,0x40101b441a82a0c8,0x73b87545281])
def b49 : List Row := rowsPacked 22 (limbs64 [0x84819a20d4150346,0xd106a0a812b70ea8,0xa812b53de12cc1e,0xb53de12cc3cd106a,0xd2d43cd106a0a812,0x4d106a0a812b53d5,0xa0a812b53dcd2cc4,0x2b27a112cc3cd906,0xc6edb88db86a0a81,0xb6db86a0a812b53d,0x6a0a812b53dc700b,0x12b575f71f3b6db8,0xdc72bbb6db86a0a8,0x402db86a0a822353,0xa0a81ab70ea8e300,0xe753de12cc3cdb86,0x3876db80d4150256,0xc00d4150256aebee,0x150256719b9db711,0x6719b9db715c00d4,0xe61805c00d415025,0x5c30d4150256a7b8,0x4150356719c1db71,0xce373c25976dc50d,0xb700bb61a82a06ad,0x350540d5b9d496b4,0xb73a92d6966017e0,0xd2cc3cfc06a0a812,0x70086a0a81ab525a,0xe7525ad2cc2])
def t46 : BT := .nd (blockTree b48) [6,63,1986,883348,1786928] (blockTree b49)
def b50 : List Row := rowsPacked 22 (limbs64 [0xc896e010d4150446,0xd4150256e735a92,0x256a4b5a5987a13,0xb27a598a21e0d415,0xb3ac420d81503666,0xa812b38db6d676d8,0x38e9f00b043606c0,0xedb444006c0a81ab,0xd8150256a7b8c1c,0x256a4b59db628eb,0x4b59db62ceb0d815,0xb2346c0e4150256a,0xc0e415025671d3dd,0x5025671d3ddb2386,0x71d3e016086c0e41,0xdb688800e4150356,0x1d02a06ad4f71839,0x99c74f073b6d1100,0xb608981b03c05405,0xe360780a8033565d,0x780a812b3dcc120,0x80b316e9f00b0436,0xdbb6d11d63e8780a,0xb688800f01503567,0xe02a04ccbaa7839d,0x3eea2edb44c91d61,0x470fa360840a81b3,0x54099af0eb71bb6,0x5b8e016087d1b042,0xb2386c1081502667,0x1d2e376c9])
def b51 : List Row := rowsPacked 22 (limbs64 [0xdb2386c108150166,0xd82102a02cc5b9d5,0x540599c6c12864c0,0x38ddb608981b0420,0xc1130360840a80b3,0x6c108150166423c8,0x2a02cce37b982260,0x8fef7b044c0d8210,0x608981b042054099,0x10815026674b8e01,0x99d2e3835822606c,0xb688981b04205405,0x360840a80b338dd,0x815026671bb6e013,0xf2e376d8226c6c10,0x8a51b0420540599,0x60840a813338ddb6,0xcd893fbb6d114a3,0xedb046e0d82102a0,0x4758d82102a00cc,0x58d82102a04ccf6b,0xa8033409dcf73067,0x333dec19d6360840,0xdcc11d8360840a80,0xe20e360840a80333,0xe360840a80333049,0x840a80b33dcc120,0x668e3dcd120e36,0x7b9c041c6c10815])
def t47 : BT := .nd (blockTree b50) [6,63,2047,30852,66064,1721376,1722338] (blockTree b51)
def t48 : BT := .nd t46 [6,63,1986,1786912,1824040,2064052] t47
def b52 : List Row := rowsPacked 23 (limbs64 [0x926086c108150266,0x420540d99d2e3805,0x97185e07649821b0,0x6c10d82102a00cce,0xd82102a02cd06bb,0x540198b7293b6c1,0x59a317b9821b042,0xa0d805821b042054,0xb04360840a80b32e,0x1081501662dceb00,0x4cc9b966248786c,0xcf7304758da2102a,0x6368840a8033409d,0x8840a81b33dec11d,0xd4e30bbb6d11003e,0x8898200420540999,0x815026674b8ddb6,0x9d2e376da2648801,0x699a220042054099,0x10815036675b8ddb,0x5576ba7b9db68880,0xdb44400840a80b35,0x91081502662dceae,0x599d2e376da26488,0xdb608b0260420540,0xd64c0840a813338d,0x2a04cce37dbb6d11,0xc2eedb44c1130210,0xb044c0840a80b338,0x10815085671cc2ed,0xc6240c001db68898,0x54059b874f74b21,0x1fddb6899227c42])
def b53 : List Row := rowsPacked 22 (limbs64 [0x8b41ceb108150166,0xd62102a02ccda76d,0x540d99c6d1324a19,0x359db6498b3ac420,0x9d62102a06cce36d,0x6671b71acedb26c5,0xb9db62ceb1081502,0xac4205409997eba7,0x2662d9667576d8b3,0x76da2648eb108150,0x3ac420540999c68c,0x16644aa5e468992,0x27b9a2648eb10815,0x4c91d62102a02cd3,0xc420540d994af7b4,0xe3461b9db6dd923a,0x78d11d62102a04cc,0x840a803316caeedb,0xa81b33f0f7344758,0x733b6d13247d0840,0x41c42054099aa889,0x668fc79ee68982,0x6985ee6090710815,0xda26490710815016,0x2162102a02cd5176,0x540d99c6edb44c9,0x7b8e1e76da264842,0x13242102a04ccbe5,0xa812b451191c3b6d,0x53dc6edb444c0860,0xedb44528860a822b,0x1f4dc38e9e])
def t49 : BT := .nd (blockTree b52) [6,63,2047,71618,860688,883348,1721376] (blockTree b53)
def b54 : List Row := rowsPacked 22 (limbs64 [0xdb6889813c150256,0x98160150256a7b8d,0x150256a4b598250c,0x6a4b59db60898160,0xddb6889816415025,0x86c184150256a7b8,0x4150356a7b8e0160,0x4f71839db6888018,0xb6c11303402a04ad,0x303402a04ad4f71b,0x2a04ad4f71bb6e01,0xd4f71bb6c1130350,0xb044f0fa3602a04c,0x8d80a80333acfeed,0xa80b33dac11d63e,0x671bb6c11303f0d8,0x98241c7e1b015006,0x4887e1b01500667b,0x801b01501667b982,0x2a02cc8b9d5d8608,0x9ed3abacc110e360,0x278982386c054099,0x1b015025674b8ddb,0x256a7b8ddb2608e,0x1d3ddb26c8e1b015,0x576c8e1b01502567,0x61b01502567196e7,0x50266a7b8ddb6089,0xe376d82274981b01,0x174])
def b55 : List Row := rowsPacked 22 (limbs64 [0x82278981b0150266,0x6c0540999d2e376d,0x642a11e46089e260,0x982278981b015026,0x6c0540999d2e37b,0x6674b8e016089e26,0x3582278981b01502,0x606c0540599d2e38,0xa81331fe0e6089e2,0x71bb6d113c4c0d80,0x4f1303602a04cce9,0xa80b33a5c6edb80,0x671bb6c116e4c0d8,0xd824c4981b015025,0x4981b0150256a7b8,0x150256a7b8d434d,0x56a7b8ddb4d4981b,0x8d8250c981b01502,0xc981b0150256a7b,0xb0150256a7b8da25,0x256a7b8dc050c981,0xd3d82510981b0150,0x518981b01502562d,0x1b015025687b8d82,0x166a7b8ddb5fc98,0x376d94608981b015,0xcc11303602a04ace,0x3602a04ad0f71ba,0xa04ac5ba7bb4c113,0x4f71bb6c11303602,0x1])
def t50 : BT := .nd (blockTree b54) [6,63,30852,67522,67583,375775,860688] (blockTree b55)
def t51 : BT := .nd t49 [6,63,6082,233736,883348,1725472] t50
def t52 : BT := .nd t48 [6,63,2047,30852,591810,860688,1721376] t51
def b56 : List Row := rowsPacked 23 (limbs64 [0xdb608981b0150066,0x8981b01502569bd,0xb0150256a7b8ddd6,0x256a7a95de608981,0xb8de0608981b0150,0x608981b0150256a7,0x1b0150256a7b8de5,0x25697b8de760898,0x7b8de9608981b015,0x3608981b0150256a,0x81b01502563ae55f,0x50256a7b8e016089,0x97b8e07608981b01,0x9608981b0150256,0x981b0150256a7b8e,0x150256aa3a5db60c,0x671d3ddb610981b0,0xd92624981b015036,0x80a812b461d28176,0x2b53dc6edb144c0d,0xc6edb2c4c0d80a81,0x344c0d80a812b53d,0xd80a812b53dc6edb,0x12b53dc6edb444c0,0xdc700b444c0d80a8,0xb524c0d80a812b53,0xd80a812b575f6ed,0x812b53dc6edb6e4c,0x3dc6edb804c0d80a,0xb804c0d80a812b5,0x53dc70])
def b57 : List Row := rowsPacked 22 (limbs64 [0xfb76c981b0150256,0x991b0150256a7b8d,0x15025671d3ddb608,0x64cb8e036089a1b0,0xd926249a1b015036,0x80a81b3461d28176,0xe971bb6c113c4d8d,0x4326c6c0540959f2,0x6c0540959c74f609,0x959c74f76d8226c,0x74f8118226c6c054,0xd8926c6c0540959c,0xc6c054095a9ef976,0x40959c74f76da226,0x9ee376dc026c6c05,0x6d822746c054095a,0x786c0540998b74f7,0x26675b8ddb608b62,0x76d926089e1b0150,0x2786c0540599d2e3,0xa80b32ea0d76d82,0x62dca4edb044f0d8,0x5db6089e1b015016,0x1583602a04ac5b9d,0x2a04ad4f71c20c1,0xad4f71bb6c115c36,0xdbb6d49b83602a04,0x11ce3602a00cd5d7,0x63602a00cd3abb0c,0xc128e839d])
def t53 : BT := .nd (blockTree b56) [6,63,30852,67522,1244655,1721376] (blockTree b57)
def b58 : List Row := rowsPacked 22 (limbs64 [0x8241ceb1b0150066,0xf4eb1b0150066761,0xb1b01500669d5824,0x1500669d582514e,0x1669d58251ceb1b,0x77b592608eb1b015,0x8c11d63602a00cd2,0x1d63602a00ccf6ba,0x3602a00cd3aba8c1,0x2a00cd3abb0c11d6,0xcd3dbb0c11d6360,0x40bb0c11d63602a0,0xdac11d63602a00cd,0x11d63602a00cd37b,0x63602a02cd3abdac,0x4019990f7324c41d,0x9a75761a23ac6c05,0x5761c03ac6c05401,0x1823e86c054019a7,0x41c6c054099a7576,0x668f38dee65182,0x69d5d8609071b015,0xdee609071b015006,0x609311b01502569b,0x1b01502567196e75,0x256a7b8d8258543,0x196e52609431b015,0x7])
def b59 : List Row := rowsPacked 22 (limbs64 [0x8258d611b0150266,0x6c0540959d2e376d,0x95a9ee376d82584,0xee3805825846c054,0xda25846c054095a9,0x46c054095a9ee376,0x4095a9ee376dc058,0xc74f76d825886c05,0x25926086c0540959,0x86c0540958b74f8,0x540959c65b76dcd6,0xa1ee3949d66086c0,0x86dd86086c054019,0xd86086c054019a75,0x86c054019a75871,0xc054019a75879d86,0x4095a758e1d86086,0xc65b945db6086c05,0x49db6086c0540959,0x86c0540959c65b9,0x54095a1ee39d5fe6,0x9c65b94a016086c0,0x9d6016086c054095,0x6086c0540959c65b,0x540959c65b9ee01,0x594a5b9d6036086c,0xb9d6046086c05409,0x76086c0540959c65,0x1c6589d60])
def t54 : BT := .nd (blockTree b58) [6,63,30852,526274,860688,1786912] (blockTree b59)
def t55 : BT := .nd t53 [6,63,30852,233736,235466,860688,1720320] t54
def b60 : List Row := rowsPacked 22 (limbs64 [0x75841821b0150256,0xa21b01502562de56,0x1502567196e5276d,0x67196e75805a21b0,0xe5276dc01b015025,0x5c01b01502567196,0x41502567196e7580,0x56aa3a5db608981b,0x3ddb608981c01502,0xac7d1cc15016671d,0xa82a06ccd07b9823,0xba500edb044c0fa3,0x2d8981d41503668b,0x822b45dd28076d82,0x6eb0edb444c0ea0a,0xd63a82a00cdc38d9,0xc02a04ad3abacd11,0x2cd4f71bb6c11303,0xf7344758fc3e82a0,0xa22607d054115a64,0x256e1c3d08f476d,0xdd75eb688eb1f415,0xb629071f41502567,0x71f41503567dd31d,0x6ad1071bedee6890,0x7dbdcd12443e82a0,0x6887d054115a20e3,0x6687b9984e3879ee,0x6da241ceb1f81501,0x11d63f02a02cc9a7,0x184f73b6d])
def b61 : List Row := rowsPacked 22 (limbs64 [0xa227898200150266,0x800540959d2e376d,0x95a9ee368943260,0xee376da226080054,0x5a226080054095a9,0x80054095a9ee380,0x4095a9ee376db726,0xc65b9d5a250c8005,0x6da2540800540959,0x5880054095a9ee37,0x54095a9ee376da25,0xa1ee39d5d6688800,0x949db68880054095,0x688800540959c65b,0x540959c65b9d5db,0x59c65b9eddb68880,0xb9d6016888005409,0xb6dc800540959c65,0x30540d59c65b9d5d,0x69e9ee376da22688,0x3abb6d11060a812b,0x4d9080a812b38cb7,0xa812b53dc6edb44,0xb38cb73abb6d1108,0x8edb444c10e0a822,0x382a08adc38d96ea,0xe9ee9b8ceaedb444,0xb444c1120a812b70,0x1120a812b53dc6ed,0x38cb73abb6d1])
def t56 : BT := .nd (blockTree b60) [6,63,32767,233736,883348,1721376,2095165] (blockTree b61)
def b62 : List Row := rowsPacked 22 (limbs64 [0x7576da2234150256,0x982441503567196e,0x8ad4f7182ddb688,0x474bb6d11304c02a,0xf1300a813370e1e8,0x6cce971bb6c11604,0xedb447593c4c02a0,0x2601503668138df6,0xa5c61776da26089e,0xdb044f1300a81333,0xc02a10ace971cc2e,0xc4818003b6d113c4,0xa812b70dd2c8aa38,0x53dc6edb444f9300,0xc1286581300a812b,0x581300a812b53dc6,0xa812b53dc6edb04,0xb53dc700b0458130,0x6edb44581300a812,0x581300a812b53dc,0xa812b53dc6edb8,0x2b53dc6edb045a13,0xe8edb445b1300a82,0x4c02a04adc387a11,0x4ad5d7dbb6d1182,0xd7dbb6c11a04c02a,0x4a19d64c02a04ad5,0x64c02a04ad5d7db4,0xa04ad5d7dbb6d11d,0x5d7dc02d11d64c02,0xb6db9d64c02a04ad,0x15d7db])
def b63 : List Row := rowsPacked 22 (limbs64 [0xdb68907260150256,0x1d260150256a8c09,0x150256aebeddb689,0x6a7b8da260943260,0xe616094326015025,0x943260150346a7b8,0xa81ab551c60068,0xe753dc6edb44a193,0xdb6894a260150356,0x4c02a06ad4f71839,0x5a9ee3073b6d12aa,0x376d8255c9805409,0xb5fc98054095a9ee,0x8054095a9ee3985d,0x95a9ee376da26089,0xe3805a2608980540,0xb760898054095a9e,0x98054095a9ee376d,0x95a9ee3935db608,0xee3985db60898054,0xddb60898054095a9,0x898054095a9ee398,0x4095a9ee3991db60,0x92d69a1db6089805,0x860160898054095a,0x2498054155a9ee39,0x38d96ea80c76da26,0x6d13244c02a08adc,0xa812b70e1e8474bb,0x53dc6edb44d11300])
def t57 : BT := .nd (blockTree b62) [6,63,67522,233791,883348,1721376] (blockTree b63)
def t58 : BT := .nd t56 [6,63,66048,67522,883348,1721376] t57
def t59 : BT := .nd t55 [6,63,30852,860688,1787424,2095165] t58
def t60 : BT := .nd t52 [6,63,30852,67522,860688,1721376,2029568] t59
def t61 : BT := .nd t45 [6,63,1986,883348,1721376,1819944] t60
def t62 : BT := .nd t30 [6,63,1986,30852,310239,860688] t61
def b64 : List Row := rowsPacked 23 (limbs64 [0xdb699a2260150556,0x812b70ea90f4238d,0x75f6edb5cd11300a,0xdb64d11300a812b5,0x11300a812b575f6e,0xa812b53dc6edb6ed,0x53dc6edb80d11300,0x3b6d11300a82a3,0x150356e770ea8e3,0xcea7b8ddb76da226,0xc8edb444c02a0ead,0x86e97396e9e1f063,0xb9db688980540d5b,0x300a81ab70dc7557,0x6e753dd2fc3b6d11,0xe0176da226015035,0x44c02a0aadce71d3,0xd521ee771c1aedb4,0x76da2260150256e1,0x26015025671d5e1e,0x556aebee3876da2,0x23a65276da226015,0x300a812b70ea90f4,0x1ab53dc72bbb6d11,0xde12cbb6d11300a8,0xda2260150356e753,0xa04adcea7b8e5b76,0x4f71cc2edb444c02,0xeaedb444c02a0aad,0x656e1d521e8474c,0xa0328776da226015,0x150346e1c6dd25ba,0x370ea884791a2260,0xd71bdcd11300a81a,0x3871])
def b65 : List Row := rowsPacked 22 (limbs64 [0xe3835a2260150446,0x260150446e1c6dd2,0x56e1d51c60076db7,0x8e6176dc02601502,0xe1db260150356a7b,0x2a088dcea4b5a597,0xe6b525912dbb64c0,0x6d11d64d02a04adc,0x44d82a04ad5d7dbb,0xa04ace3a7bb6c116,0x5d7dbb6d11d64d82,0xb6d11f44d82a04ad,0x44d82a04ad5d733,0x2a04ad4f71bb6d13,0xce3a7cc2edb044d8,0xc00edb444d82a0a8,0x3054095b97c3aa38,0xd58b74f76da2648a,0xe376da2648a50540,0xc11600a812b43d08,0xa812b38cb7293b6,0xb38cb73ac02c1160,0x8edb24839680a812,0x4839a40a812b3eeb,0xe0a81ab176baedb4,0xea3eebaedb446e1a,0x7576da235c150256,0xdf3701502567d976,0x150256aebeddb608,0x2ed75db688eb370])
def t63 : BT := .nd (blockTree b64) [6,63,67522,883348,1786912] (blockTree b65)
def b66 : List Row := rowsPacked 22 (limbs64 [0x7576da2384150256,0xeb3941502567d976,0x1500662ed75db688,0x2569dddb609073ac,0xd25db62d073ac150,0x651073ac1501662c,0x7582a04acfb76da2,0x4ac5daebb6cf20e,0xdaec02d120e7582a,0x2d120e7582a04ac5,0x67582a04cc5daec1,0x2b3edc6edb44c921,0xf6edb44b09d60a81,0x44c11d60a80b3575,0xac15006649ceaec3,0x501669d661761823,0xbf9ddee76d823ac1,0xeaedb047582a00cc,0x13127582a04cd3bc,0xa812b24dcd3abacd,0x358b33abb6c59d60,0xd1328c91d60a80b3,0x923ac1500667dbdc,0xac1502569bddb689,0x1662ed75eb689923,0x9d5db689943ac150,0xedb3c7582a04ac5d,0x7582a04acfb2ecea,0xfb2eca4edb44])
def b67 : List Row := rowsPacked 22 (limbs64 [0xa2649073e8150266,0x10540959f6e676d,0x958bb5d76da2649,0x7516899250d07054,0x994649070540599f,0x20e0a812b3eddb68,0x81ab3eea2edb44c9,0xee3cf7344c920e0a,0xdd9241c150256e1b,0x1c1502567dd45db6,0x256a8bee3876d9e4,0xa5ddb6f1a241c150,0x76da241c1502567d,0x42c150256a8bee43,0x256a7b8ddb68992,0x7b8ddb6896156415,0x576da2564150256a,0x85841502567196e7,0x50256a7b8ddb6096,0xa7b8ddb689825841,0x6176d82584150256,0xa2584150446a7b8e,0x256e1d51c60076d,0x1d5e1e76da258415,0x576d825f01502567,0x25f81502567196e7,0x502567196e7576d8,0x7196e5276da26081,0x75805a2608150256,0x7196e])
def t64 : BT := .nd (blockTree b66) [6,63,233736,883348,1786912,2095165] (blockTree b67)
def t65 : BT := .nd t63 [6,63,229640,231370,883348,1721376] t64
def b68 : List Row := rowsPacked 23 (limbs64 [0x61949db608150256,0x16081502567196e,0x1502567196e75986,0x6a8b8e2476da2648,0x63176da264815025,0x9a26481502564bd4,0x815025671cd21e7b,0x562ebee758e1db67,0x6e75805db6881503,0xb6d102a04adce719,0x2a0a8c5d7dceb1f3,0x3b8ba4b7293b6d10,0x776da2054095b9dc,0x20541518b6e39d65,0xb87717496e75805a,0xcb30f3440a812b73,0x3f00a812b16de13a,0x812b358b33acb30f,0x78b33acb31443c0a,0xdb06758840b812b2,0x58840b81b363db2e,0x9c6d93c3b6c93127,0x76d823ac42060095,0x108360640d9b24db,0xace36db59db608eb,0xb3b6c11d61b03204,0x11303603204ad496,0xe83204ad4f71bb6c,0x4acfba6bb6c120e3,0x71bb6c11303603c0,0xd11d63e84204ad4f,0xfbaebb6])
def b69 : List Row := rowsPacked 22 (limbs64 [0x823ac6c108230366,0x11823330966b2771,0x85d3b6c19d636084,0x6884118233409d2c,0x5d0d15d3b6c11d63,0x304758d811803340,0x4c0d812012b3dcf2,0x2081b343dc6edb04,0xf2f3b6c11d636084,0xb1b0421080998c45,0x2026677429db60ce,0xb76d823ac6d1084,0xeb1b46c1080999db,0x420266cbe11ef608,0x6e376d82260751b0,0xceb1f86c108099b3,0x420356813a5db60,0x6c6cba5db60c801b,0x24c49003608404cd,0xd82101ab3a4feedb,0x6b636dd2edb04408,0xd92624831b042026,0xc6c1080999d27f76,0x6674b8ddb6089821,0x6d92608871b04202,0x1c6c1080599d2e37,0x100b32e9ee76d822,0x2dceaedb04438d82,0x823b0eb1b0420166,0xd63608406cc9f7bd,0x67736604edb06859,0x98350ceb1b042035,0x16d7742])
def t66 : BT := .nd (blockTree b68) [6,703,233736,862162,883348,1721376] (blockTree b69)
def b70 : List Row := rowsPacked 22 (limbs64 [0x83608eb1b0420066,0x8eb1b04200667bd,0xb1b04200669d5d86,0x4200669c1db608e,0x166a05e4608eb1b,0xfa25ef608eb1b042,0x8c19d63608404cc5,0x82101ab3ba14edb2,0xb6bba14edb06758d,0xdb60ceb1b0420266,0x6c1080d99dd0a7bd,0xfbec0a6f76d833ac,0x8c19d63608406ad8,0xc1080d5adaee85bb,0x5b90e94791833ac6,0xf7b06758d821012b,0x758d82101ab6693e,0x366b83be14edb0a,0xc76d92624eb1b042,0x58d8210133409c68,0x2cc9253bc8c93127,0xf7b24c49d6360840,0x893ac6c10809994a,0x42036681a31db699,0x65776dbc624eb1b0,0x6758d82101ab188b,0x20266b6bba04edb4,0x8c76da6694eb1b04,0xbf3ac6c1080d5a04,0x21012b5b5dd0a76d,0x5b616ee304760d8])
def b71 : List Row := rowsPacked 22 (limbs64 [0xe4608fa1b0420066,0x8fa1b04200669d5,0xa1b0420356879ee6,0x4cd6f793b9db60cf,0xedb24c49f4360840,0x858d821012b3adca,0x2102335f5dcedb06,0xe71bb6c9312858d8,0xe8d821012b571f2e,0x101ab40b34edb068,0xb09e90f3b8c10d82,0x791821b0420166f2,0x3608408ac9d8921e,0x96d8ee79c3cedb06,0xc3b6c18d821012b7,0x48d82101b35b6151,0x984f371c3cedb24c,0x76d926246c108119,0x8099a2b02461f638,0xa1db608eb1f86d10,0x8801b442035680b,0x8406cd6a6dba1db6,0xe02edb04859d6368,0xceb1b442035676b6,0x404cd6b76c2d8250,0x16edb28c11d63688,0x4758da2101ab3b6,0x420266b5bb616edb,0xb0b7bddb608eb1b4,0xd823ac6d1080d99d,0x406ad92be4066f76,0xee85bb8c11d63688,0x2da])
def t67 : BT := .nd (blockTree b70) [6,2047,30852,233738,860690,1721376] (blockTree b71)
def t68 : BT := .nd t66 [6,2047,30852,233736,375775,860735,862162] t67
def t69 : BT := .nd t65 [6,63,860688,1283435,1721376,2095165] t68
def b72 : List Row := rowsPacked 23 (limbs64 [0xef608eb1b4420256,0xeb1b4420356cca71,0x4ad6d7742ddb60c,0x4813b6d11d636884,0x6d19d63688406ad8,0xd1080d5ad6ed80bb,0x5addb0b76dc03ac6,0xedb04760da2101ab,0x1b4420356b6bb616,0xad6f793b5db608fa,0x6bb6c12163688404,0x123a3688404ad7c7,0x688404ad02cd3b6c,0x8ad01ccbb6c123c3,0x7a43cedb04368840,0xda21012b796d4ed,0x12b5ae171c3b6c1,0x7616edb04758de21,0xdb04758e22101ab2,0xd4420466b5bb618e,0xdd07f76d822007d1,0xc7d1d4420166cde5,0x88404cd01609433a,0x518edb04758fa3a,0x11d63e8ea2101334,0xa88402cc92463c8c,0x9994af7b04758fa3,0xdb688eb1f4751080,0x7d1d442026681231,0x99a028c76dc03ac,0x1db608fa1f475108,0xc7d1d442026675b9,0x1dae376d8242])
def b73 : List Row := rowsPacked 22 (limbs64 [0x824847d1d4420266,0x751080d99d0e676d,0x8692961e76d821f4,0x6c10fa3a88404cce,0xa2100b3405191c3b,0x664ebb6c1244758e,0x6da6608eb1d44202,0xac75108059a028c7,0x100b315e5d76d823,0x463b6d1324758ea2,0xa2648fa3ac420166,0x3a7588404ad0276d,0x8404ad024fbb6c1a,0xd014e3b6c123c758,0xbb6d1b047588406a,0x8eb108099ad6ed80,0x5680a31db699a560,0x66076d823ac4203,0x67588408ad6b76c,0xb5b5dcd9813b6d13,0x4edb46c19d62101a,0x33ac420356b6bba0,0x6cd6d7740a6176d8,0xedb44c9312758840,0x3ac4204668138d18,0x8d186b985db64989,0x89893ac420266813,0x8099a06fb76da66,0x95e7576da2624eb1,0x688eb1284602562d,0x3ac460256aebeddb,0x7da5ddb68907])
def t70 : BT := .nd (blockTree b72) [6,2047,30911,32710,260492,860688,1721376] (blockTree b73)
def b74 : List Row := rowsPacked 22 (limbs64 [0xdb608981b05c0256,0x981d46c0266a7b8d,0x199d2e376d82278,0xa75761823ac751b0,0x6089e260871b0099,0x21c6c025674b8ddb,0x256a7b8d8250c98,0x7b8ddb6089821c6c,0x16089821c6c0256a,0x821c6c0256a7b8e0,0xc0256a7b8ddb6889,0xa7b8ddb7009821c6,0xdb6089b21c6c0256,0x9e21c6c026671d3d,0x599d2e376d92608,0x9ee76d82278871b0,0xb044f10e3600b32e,0x21c6c02562dceaed,0x2567196e7560943,0x7b8ddb6095021c6c,0x57598221c6c0256a,0x221c6c025687b8e7,0xc02567196e5276d8,0x7196e7576d8221c6,0x7b76d8221c6c0256,0x8221c6c02567196e,0x6c02567196e75805,0x67196e7576da221c,0xe7576dc021c6c025,0x7196])
def b75 : List Row := rowsPacked 22 (limbs64 [0xdb649822406c0256,0x822406c02562dd3d,0x6c02567196e7576d,0x6a7b8ddb608ac2a8,0x9db60d0b3ac6c025,0x50b3ac6c0266bec0,0x59a04e376d9262,0x4e7576189608eb1b,0xaba8c11d63600332,0xc11d636003350f3,0x1d63600b350f3abb,0x256b4ce137bb6c1,0x15b66f76d833ac6c,0xb649893ac6c02668,0xa1b0099b1b6d9bdd,0x8038ddb6498941cf,0xdb6498942c6c0256,0x615706c0256a7b8d,0x6c0256a7b8ddb609,0x67196e7576d82570,0xe87949db6086c025,0x6016086c02568796,0xc6d02568796e879d,0x56be405db6090b3a,0xae6f76d823ac6d02,0x90b3ac6f025680d,0xf475016680a59db6,0x2cd0176d8242ceb1,0x37bb6c11d63e8ea0,0x2d7])
def t71 : BT := .nd (blockTree b74) [6,30852,66111,235466,862162,1721376] (blockTree b75)
def t72 : BT := .nd t70 [6,4287,233736,235466,883348,1721376] t71
def b76 : List Row := rowsPacked 22 (limbs64 [0x7576da221c800256,0xdb6888002567196e,0x8702568796e879d5,0x6a7b8ddb608b0260,0xddb688eb26087025,0x982260870256aebe,0x870256a7b8ddb68,0x46a7b8e6176d8226,0xc60076da22608705,0x5810e04adcee1d51,0x4ace32dceaedb04,0xb4bbb6d120e7590e,0xaedb447590e04acf,0x4c110e04acfb2ece,0xe04ace32dceaedb4,0xe32dceb30bb6c110,0x13abb6d110e0e8c,0x56e9f0ee2e92d814,0x5ddb689073ac9002,0xd5db608eb00667da,0x2624fa0256a1e779,0x2672eb9a7576da,0xe3805821b0350540,0x800d4150000d9e9e,0x4cf4f71869db688,0x6edb044c0d80a800,0x81a82a00813bd3dc,0xb3a3d18f7b04758d,0x2c10d81a82a0081,0x15004119f875474c,0x474869db688800d4,0x3875])
def b77 : List Row := rowsPacked 22 (limbs64 [0xeb1b042054010077,0xb0150040d9def608,0xfc3aa3a5db608981,0xb04758840b80204c,0x460082bbe49b6ed,0x2174edb04758d821,0x4200409de04e968b,0xd0b76d823ac6c108,0xc7e1b04200409ddd,0x40d9e04e976d823a,0xa5db608801b04200,0xd82100206ef6c6db,0xcdb813b6c1216758,0xceb1b0420040d9dd,0x204ef6d7742d8250,0xb6ca304758d82100,0xd82100206ceee85b,0x7b6bba16edb04758,0xd823ac6c10801027,0x80103777742def76,0x7e6f76d823ac6c10,0xd82100206cf7d816,0x7b6bba16ee304758,0x1823ac6c10801036,0x4008133db90e9479,0x9a4fbdec11d63608,0x6758d82100206cf,0x10367b6bba16edb,0xd0276da23ac6c108,0x6360840081b3db5d,0xd9edaee85bb6e01d,0xdb608ec1b0420040,0x2100206cf6d7742d,0x7bc9dcedb047d0d8,0x242c6c108010267b,0x2faee76d8])
def t73 : BT := .nd (blockTree b76) [7,2,63,2047,30852,233736,860688,1722338] (blockTree b77)
def b78 : List Row := rowsPacked 22 (limbs64 [0xdb6086c108010467,0x267f2db1dcf4879,0xb8e1db6086c10801,0xb1b4420040d9edb0,0x6cf6d7742ddb608e,0xedb048e9d6210020,0x108010367eb4093e,0xb5dd0276da2608eb,0xdb04758840081b3d,0x4099edaee814c2e,0xc09db6090b3ac6c0,0x608eb1b0010367be,0x133f5e056d9bddb,0x7c02c10d81a82a01,0x6a0a80404cee3a,0x10133d3dc6edb444,0x6b3b6c51d61a82a0,0x4c0d80a80404cf49,0x101b3b8e9eedb04,0x611bb6c11d61a832,0x71b0350081d9e92d,0x446170702ddb6088,0xa1a80408cee3a78d,0x6d88c16edb047d0e,0x758d82100606cee4,0x267b83be16edb04,0x3805821b03505404,0xd415010099e9ee,0x4026771d3ddb6888,0xe376d822606c0540,0x871b035010119e9e,0x9e9ee31a85ddb608,0xb608eb1b0420140d,0x600a04cfc04ec2dd,0x4092cedb04859d63])
def b79 : List Row := rowsPacked 22 (limbs64 [0x821b035054070267,0x1501c099dc74f805,0x7a7b8ddb688800d4,0xd822606c05407026,0x3501c1d9dc74f76,0x170702ddb608871b,0x1006cf4f718d446,0xba18edb04758d821,0x35054090267b6b,0x24119e9ee376da22,0x82ddb688eb1d4350,0xc35024159ebafb1a,0x350702ddb689893a,0x1a82a05813bc41f6,0xbbf9f6c128c758d8,0x4758d81a82a05813,0xa0580bbbf9f6f730,0x4c1286758d82106,0xac6c1083502c05de,0xa81606cf0276d823,0x976bac1288758d81,0x1b0350540c0477a8,0x42e368b21ee60880,0x606c0d41503015de,0x368b22b22376d822,0x63606a0a81808eee,0xbedeee36b3049e1d,0x758d81a82a0602bb,0xe8fb7bb8dacc128c,0xac6c0d41503015de,0xb71b4590ba759823,0x63606a0a81808eef,0xbedc6d1643dcc11d,0x758d81a82a06013b,0x601bbb4566f7310,0x2f7344758d81a82a,0x50540c03777db8da,0x71b21ee700eb1b03,0xfb])
def t74 : BT := .nd (blockTree b78) [7,16,63,1986,30852,66048,1721376] (blockTree b79)
def t75 : BT := .nd t73 [7,2,2047,30852,260492,860688,1721376] t74
def t76 : BT := .nd t72 [6,65536,65599,67522,883348,1721376] t75
def t77 : BT := .nd t69 [6,2047,30854,233736,860688,1721407] t76
def b80 : List Row := rowsPacked 23 (limbs64 [0xfa1b0350540c0377,0x8eee668b21ee608,0xcc120e3606a0a818,0x6023bbedc6d1643d,0xf3dcc10d81a82a0,0x81806eef771b5985,0xb448f73043606a0a,0xd4150300dddeee36,0xda2c88e1ee6086c0,0xd81a82a0602b3be,0xe6f18b74f07c02c1,0xeb1cc350540c0277,0xc0477642c9ee608,0xddb688eb1f435054,0x5030119df6e36885,0xa783ddb688800d41,0xd41503011df9a5b,0xedc6c87b9a2608eb,0xac350540c037793b,0xefb71b46617b9823,0x3247586a0a8180ce,0x7db8d915111bb6d1,0x360780a81806ef27,0xdd84b3593dcc11d6,0x23ac6c108150300d,0x601bbb0966b27b98,0xf7304758fa3602a0,0x540c04677db8da0,0x18b74f76d822606c,0xac6c0540c0477e6f,0xefb71b21ee649823,0x8eb1b01503011de4,0x7db8da2c89d5d660,0x823ac6c0540c0477,0x9dc6d1642da757b9,0xb608871b03503021,0x62dd3c6a170602dd,0xb1b0350300ddfa5c,0xbed9cc67b9823e8e,0xc11d63606a06023b,0xef1087b459143bdc,0x120e3606a0a81a0a,0x8e3edc6d1643dcc])
def b81 : List Row := rowsPacked 22 (limbs64 [0xeb1b0420d40d0477,0xdea6d16458ddb608,0x23ac6c108350340d,0x68233b4591337b98,0xb3bb6c11d6360840,0x82a07023bf439eba,0x21f6f7304758d81a,0x6a0a81e08eee368b,0x2a07dbdcc11d6360,0x81a82a07823bb8d4,0x50a81c70f3dcc10d,0x360841a82006eec2,0xde04e3463b6c11d6,0x3ac6c108350400d,0x80133c09c68c76dc,0x733b6c11f43606a0,0x7d0d81a82004cf5d,0x8823bd75ccedb80,0x6f7304758d81a82a,0x702404cee368b21f,0xd75f6edb04758d81,0xedb043605c090133,0x1a82406ef5d7dc70,0x67dbb6c11d636080,0xc1003504809de055,0x9de04fb8e1db6086,0x823ac6c108350480,0x3504805dead0b76d,0xf0b8e1db6086c108,0xb04758d41a82404c,0x6a090133d75f6ed,0xcf5d7dc70edb0435,0xdb04400d81a82406,0xd4120267a7b8c2ee,0xebafb609433ac6c0,0x608eb1b035048099,0xaebeddb])
def t78 : BT := .nd (blockTree b80) [7,34,63,1986,30852,860688,1722338,1824040] (blockTree b81)
def b82 : List Row := rowsPacked 22 (limbs64 [0xc03ac6c0d4120267,0x35048099ebafb76d,0x7aeb99db608fa1b0,0xd8241c6c0d412026,0x35048099df75676,0x677de75db6091d1b,0xe18250c6c0d41202,0xb035048099ebafb8,0x367a7b8ddb609761,0x879db6086c0d4120,0x6a090133f3a9ee3,0xcf5d7dc70edb0436,0xcbb6c10d81a82404,0x606a090133d75f71,0x4cf5d7dc74edb043,0x1f3b6c10d81a8240,0x3606a090133d75f7,0x4cf4f71c94edb04,0x71c3b6d10d81a824,0x3606a090133d75f,0x404cf5d7dc70edb8,0x58edb048e9d61a82,0x47586a090133bee,0x2404cf5d7dbb6d13,0x5f730bb6c11d61a8,0xb048e86a090133d7,0x82404cf5d7dc70ed,0x75f71c3b6d13041a,0xc3b6c106a090133d,0x602404cf5d7dcc31,0x976baedb04839d63,0xedb04758d8090133,0xfb2ecea])
def b83 : List Row := rowsPacked 22 (limbs64 [0x3876d821b0120267,0x1504c19dcbafb9d6,0x26376d823ac350c4,0x4c09de226e32c4cf,0x76d823ac6c108350,0x1083504c0dde04fb,0x91863985db608eb,0x58d81a82a0a013bc,0xa013bb8df6eb3047,0xf7304758d81a82a0,0x3602a0a01bbb8df6,0x1979f73abacc11d6,0x23ac6c0541403777,0x8eee35cada757b98,0xc11303606a0a82a0,0x813bc6dc684acbb6,0x128c758d81a82a0a,0xa82a0a813bbedccc,0xbedcceb304758d81,0x838d81a82a0a813b,0xa81bbb8df6f7304,0x70f3dcc10d81a82a,0x505415046773309c,0xc6cb754805821b03,0x1f435054150577e1,0x4cfb73245db688eb,0x1a82a0a8233e12,0xbf0e365baa3b6d11,0x4c91d61a82a0a82b,0xe4cfb73246a2edb4,0x608981b015054119,0x409df871b2dd51db,0xd5d6608eb1b01505,0x8c1705415ddf6e69,0x174d676d823ac350,0xa0b82a06eee368b2,0xd611bb6c11002106,0x420d41705409ddb6,0x1c6db609433ac])
def t79 : BT := .nd (blockTree b82) [7,55,30852,235466,860688,1721376,1863415] (blockTree b83)
def t80 : BT := .nd t78 [7,55,1986,30852,233736,883348,1721376] t79
def b84 : List Row := rowsPacked 23 (limbs64 [0xeb1083505c150377,0x6ee7b5488de4608,0xcc11d62106a0b82a,0x705405ddc6db6b3c,0xa57bd823ac420d41,0xd62106a0b82a08ee,0xbb8db6d605bb6c59,0x758841a82e0a81b,0x5037771b6dacedb8,0xdb608fa1083505c1,0xb82a06eef273111,0xb6b3b6c11f82106a,0x20d41705405ddc6d,0xa0ceee376d8242c4,0x3cedb042106a0b82,0xef3c6db4996bf6b4,0xdb042106a0b82a04,0xb82a06cedb6b470e,0xb582eedb044006a0,0x3ac3505c150377a4,0xcee36db59db6090b,0x12867586a0b82a04,0xa82e0a80bbd25acc,0x99dacedb28c11d61,0xdb608eb0d4170540,0x3505c150277a4b59,0x7c935a6f76d823ac,0x9823ac3505c15026,0x4170540d9e92d679,0x496b02ddb62ceb0d,0x807586a0b82a04cf,0x2e0a8133d25acedb,0xf49733b6c11f41a8,0xb047e06a0b82a04c,0x82e0a8133d25aced,0xcf4f71bb6c12161a,0xf3b6c106a0b82a06,0xe7525ad0])
def b85 : List Row := rowsPacked 22 (limbs64 [0xeb1083605c150377,0x4cee36db59db608,0x2edb047586c0b82a,0x62102e0a80bbb5a9,0x40dddb6edb04839d,0x6d92608eb1081705,0x2e0a813bb8dbad67,0xd74f73b6c11d6210,0x1d62102e0a813baf,0x813396cb33abb6c1,0x4bb6c120e7582e0a,0x11d60b82a04ce59a,0xa81b3b58b33abb6c,0x6b3b6c11d61a8380,0xd41d05411df7c9f,0xf1c63576c801b042,0xb035074150267749,0x5411de9ee376c801,0x76d823ac420d41f0,0xc15026771a8dac35,0x92d676d823ac3507,0x6c0d42305415de,0x1642e9c62376d822,0x63606a1182a0aeed,0xbedeee36b304a19d,0x1b03508c150577ae,0xa2c85d3eddb608eb,0xd81a8460a813bb8d,0x13bd3d22f2304758,0xb1e758d81a8460a8,0x8460a823bd15a2ed,0xe9f6edb44758d81a,0x6a1182a08eee368a,0xba7dbb6e01d6360,0x81a8460a82bbb8d9,0x6b3486b2cbb6758d,0xd42305411de8ce3,0x2174e676d823e86c,0x68b])
def t81 : BT := .nd (blockTree b84) [7,63,132,1986,860688,1721376,1863415] (blockTree b85)
def b86 : List Row := rowsPacked 22 (limbs64 [0xb1b03508c150477,0xdda2c85d38ddb609,0xb6086c0d42305411,0x477a7bddace3879d,0x76d821b03508c150,0x409dda2c85d3ee38,0x6d823ac7b0d42305,0xd42305411de84c87,0x174fb76da2608eb0,0xc3508c15057771b2,0xe3640d5f876d823a,0x1a8460a823bd09ee,0x8ae9f730bb6c11d6,0x60781182a08eee36,0xe8b425d3b6c11d63,0x8d8210460a80bbd3,0x5411dd84f730475,0x776d8241ceb1b023,0x8c1501777db3d8e9,0xad9ee76d823ac6c0,0xc11d6360460a823b,0xee5c2d965f73abb6,0x11003606a1202a06,0x540ddd08e311bb6c,0x609433ac6c0d4240,0x8480a81bbdddf6e6,0xedccedb04758d81a,0xb03509015027748b,0x4775488de4608eb1,0x638eb1b035090150,0x411de8b36733eddb,0x6da23ac6c0d42405,0x15037748bedcc177,0x9db700eb1b035090,0xa1202a06ee917db9,0xe6223b6c11f43606,0x6c0d42405411deba,0xf3edcd4f76d82408,0x41b0350901502779,0x42399db6090])
def b87 : List Row := rowsPacked 22 (limbs64 [0x821b035090150577,0xf9cce36953e1e76d,0x10d81a8480a813bc,0xa823ba45f71c3b6c,0xedb04758f41a8480,0x2a08ef429ab99f6,0x1bb6d13047586a12,0x480a81bba45f6e61,0xdcd30bb6c11d61a8,0xc6c09015027748be,0x777da5ddb609073a,0x6d823ac6c0901503,0x2a0aeefb73176757,0xbb6c11d63606a128,0x5066771b4590ba7d,0xc876d823ac350941,0x40ddf9b75a0b598a,0x6d823ac6c0d42605,0x4e0a82bba45ccfb7,0x5f6edb04758d81a8,0x705415ddc6a15027,0x35879db6086c0d42,0x2a06eea150275c6,0xdbb6c11d63606a14,0xd42805415ddcc917,0x96b4f879db6086c0,0xa1502a04ef3e71b4,0xe37dbb6c11d63606,0xd63606a1502a04ee,0x2a04eee37dbb6e01,0xbb6c11d63606a158,0x6a1582a04eee37d,0xeee37dbb6e01d636,0x11d63606a1602a0a,0x771b2174fb68bb6c,0x8eb1b0350b415037,0xa08ee917db99db60,0xb6c11d63606a1782,0xa813bd4604e67db,0x71c3b6c10d81a85e,0x409f])
def t82 : BT := .nd (blockTree b86) [7,63,1087,1986,30852,235466,860688,1721376] (blockTree b87)
def t83 : BT := .nd t81 [7,63,1056,1986,30852,234792,860688,1721376] t82
def t84 : BT := .nd t80 [7,63,132,1986,2047,233736,860688,1721376] t83
def b88 : List Row := rowsPacked 23 (limbs64 [0x821b0350c0150277,0x150277813ee3876d,0x9db608eb108350cc,0x350cc1502773719,0x6771a31db608eb1b,0x6d823ac350cc150a,0xb4d83e1b08430007,0x3305409df86d6691,0x6fb985db608eb0d4,0xc6c0d43405409ddc,0x40dddc6fb76d823a,0x85db608eb0d43405,0x6a0a833bb8cc6fb9,0xdf6edb4475886210,0xa81bbe2709828138,0xedb04758902106a0,0xd415027771b6dac,0x738ddb6090b12042,0xb14c420d41503777,0x4eee36f359db608e,0xa19d62c0841a82a0,0x1a82a06eee36f304,0x76b3b6c11d62c084,0xd108350540dddc6d,0xc21c6fb76d823ac5,0x758ba2106a0a80bb,0x350540ddd4af7b04,0x6fb76d823ac68108,0x2106a0a81bbc09c,0x8138df6edb80758d,0xeb1a8420d4150377,0x4ef0271beddb608,0xedb04350841a82a,0x41a82a06ef027dc7,0xe311b04a19003608,0x6c108350540dddd2,0xbba5c62376d82200,0x4400d82106a0a81b,0x5027742a1046f230,0xef608801b0420d41,0x3f88d])
def b89 : List Row := rowsPacked 22 (limbs64 [0x801b0420d4150477,0xddd2e31185ddb688,0x2006c108350540d,0xa81bbba5c62376dc,0xedb04418d82106a0,0xd415047774b8c46,0x188ddb608841b042,0x83505415ddf2e97,0x460e76d8221c6c1,0x41a82a04ef54a791,0xe971bb6c11143608,0x1c360841a82a06ee,0x9ddf0e37bbb6759,0xd0b2386c10835054,0x83505415dddce376,0xc62376d822386c10,0x1a82a14cf5c74be5,0x206000ed91c36084,0xdd2c8aa38c6e361,0xf0d82106a0a80bbf,0x50540ddcf8edb044,0x2376d8227c6c1083,0x2106a0a82bbba5c6,0x4b8c46edb444f8d8,0x83505419df13847,0x730e376d822c06c1,0x505405df399bcbba,0xf4609432e86c1083,0x74360841a82a04ee,0x2a08eee971bb6c11,0xbb6c11ae360841a8,0xa0a81bbc09c6fb11,0xf6edb04708d82106,0x420d41504778138d,0x2773eddb608e61b0,0xc108350540ddead0,0xc09dcfb76d8239c6,0x758d82106a0a813b,0xa81bbb8df4a1a6a,0xeeda6a758d82106a,0x7c38de])
def t85 : BT := .nd (blockTree b88) [7,63,1986,2047,30852,65536,860688,1786912] (blockTree b89)
def b90 : List Row := rowsPacked 22 (limbs64 [0xeb1b0420d4150377,0x4ef7671c2d824f0,0x4a19d6360841a82a,0x41a82a08eee385b0,0xe381344a19d63608,0x2106a0a813be2708,0xbb8e16e0286758d8,0x8758d82106a0a813,0xa0a803bd3ed0c128,0xeec128e758d82106,0xf9d6360841a82a06,0x5409de04e37dbb6b,0x751823ac6c108350,0x1083505411dd1844,0x8df644759823ac6c,0xb0420d4150377813,0xf0271beddb608eb1,0x1d6360841a82a08e,0xbbd5a04ee7fbb8c1,0x4758d82106a0a81,0x15037781b8df6eeb,0x5de608eb1b0420d4,0x41a82a06eeaa4ca9,0xe37dbc0c11d63608,0x6c108350540dde04,0xba495223791823ac,0x4758d82106a0a81b,0x5047785b8df6f330,0xe8608eb1b0420d41,0x540ddd58aa4ca95,0xb7a9823ac6c10835,0x106a0a80bbc09c6f,0xddd4af7b04758d82,0x823ac6c108350540,0xa82bbc09c6fb805,0x8edb06758d82106a,0x5411dec9567742c8,0x76d843ac6c108350,0x81b8db4fb])
def b91 : List Row := rowsPacked 22 (limbs64 [0xeb1b0420d4150377,0xaef0271beddb668,0x6d11d6360841a82a,0x577c4e1204e37dbb,0x688eb1b0420d4150,0xbbe2f08925488de4,0x44758d82106a0a81,0x150277c4e114af7b,0xddb6a4eb1b0420d4,0x420d4150577813e,0x271beddb6dceb1b,0x2106a0a81bbe2709,0x138df6edb80758d8,0xb1b0420d41503778,0x2ee925488de4700e,0xe01d6360841a82a0,0x420d415037752bde,0x271beddb70ceb1b0,0x6360841a82a06ef0,0x1ddf0e37bbf6ed9d,0x823b06c108350541,0x3778138dfc4476d,0xb608ed1b0420d415,0xa82a06ef0371bedd,0x7dbb6c11de360841,0x108350540dde04e3,0xa584e376d823cc6c,0xd0d82106a0a813bb,0xa81bbbadccc12867,0xedb047d0d82106a0,0xd415067775b9888,0x1839e4608fa1b042,0x15027742a12ba441,0x9ee608fa1b0420d4,0x420d41501777739,0x82bba09ef608fa1b,0xdb447d0d82106a0a,0xddf158475b9888e,0xdc03e86c10835054,0x3adcc4476])
def t86 : BT := .nd (blockTree b90) [7,63,1986,2047,30852,233736,860820,1721376] (blockTree b91)
def t87 : BT := .nd t85 [7,63,1986,2047,30852,233736,374784,860688] t86
def b92 : List Row := rowsPacked 22 (limbs64 [0xff1b0420d4150377,0x8ef0271beddb608,0x6c1206360841a82a,0xa813bcf9d2c271bb,0xc1286858d82106a0,0x2106a0a813bbb9c6,0xbbb9c6edb04858d8,0x4858d82106a0a813,0xa0a80bba1d08f230,0xfef7b04858d82106,0x2c6c1083505411dc,0x7c4e11dce376da24,0x10b1b0420d415027,0x41503777738ddb70,0xeddb609131b0420d,0x841a82a0aef0271b,0x4e37dbb6d123a360,0x20d4150577bd5e20,0x74b8ddb609281b04,0x6a0a813be934596,0xa5c70f304a18d821,0x18d82106a0a80bbb,0x50540dde171c304a,0x2376d825646c1083,0x2106a0a81bbba5c6,0x138df6edb04b60d8,0x61b0420d41507778,0x22ce93f38ddb6097,0x41a82a08efa3d0e6,0x7771bb6e4b043608,0x2106a0a83bbc49d2,0x138c8900bb6c10d8,0x1505779f3a5a4c86,0xe1e76d821b0420d4,0xa813bcf9d2d26138,0x113b6c10d82106a0,0x2106a0a813bbadcd,0xbbb9c712bb6c10d8,0x6c10d82106a0a82b,0x3316477409c7183b])
def b93 : List Row := rowsPacked 22 (limbs64 [0x821b0420d4150277,0x150277813ee3876d,0xe3976d821b0420d4,0x420d4150277813e,0x77813ee3b76d821b,0x6d821b0420d41502,0xd4150277813ee3e7,0xb8e4a76d821b0420,0x1b0420d415027774,0x37774b8e5776d82,0xe791821b0420d415,0xa82a04ef3e55d3e1,0x42444f2304360841,0x360841a82a04ee85,0x2ee9248c70f2304,0xcf7b04360841a82a,0x420d415017752c3,0x80bb9fe257bd821b,0xc3dec10d82106a0a,0xc108350542d9d191,0xc6c240c002016086,0xfc374b499154718d,0x304360841a82a0ae,0xa3b09e8d371cb30f,0xa21b0420d4150677,0x127ce96138e1e76d,0xb0420d4150477c4e,0x384813ee3876da21,0x6c1083505409df1,0x411ddd2e376dc970,0x79db7006c1083505,0x1502779f3a584e38,0xe3876dc01b0420d4,0x420d4150477813e,0xe969b8e59879db1b,0x6c10835054199e8e,0x59be9e6909259878,0xb4420d4150577f2e,0xcee85911db608eb1,0x592a])
def t88 : BT := .nd (blockTree b92) [7,63,1986,2047,30852,860688,1721376,1861685] (blockTree b93)
def b94 : List Row := rowsPacked 22 (limbs64 [0xeb1d4420d4150677,0x2b1363a7d75db688,0xe4420d4150577c5e,0x4e3523eddb608eb1,0xc2106a0a803bcba0,0x82a06eeedb44758f,0xbbb6c1160400841a,0x83505411ddd2e30,0xdf61776da23ac801,0x420d41504778138,0xe31185ddb6898220,0x80108350540dddd2,0x3ba5c617985db608,0x6d11002106a0a863,0xe36120703017003b,0x23bf0dd2c8aa38c6,0xb44c113e2106a0a8,0xa06eee97188c2eed,0xb6c11d6580841a82,0x3505409de04e37db,0x4fb76d823acd0108,0x8e1108350540dde0,0x3bc09c6fb985db60,0x47e1d62106a0a81,0x6a0a823bb6dacedb,0xc6ad1304a19d6210,0x41a82a04ef0271be,0xe3814c2c12867588,0xae758841a82a06ee,0xdde04e37dbb6c12,0x5db5fceb10835054,0xa0a823bc09c6fb98,0x46edb16c11d62106,0x1a82a08eee36db58,0xb11bb6d130475884,0x106a0a823bc09c6f,0x88c2ef2344c11d62,0x8841a82a04ee9254,0xeea511bded130475,0xbb04758841a82a0a,0x8138cdcfb11bb6d])
def b95 : List Row := rowsPacked 22 (limbs64 [0x823ac420d4150377,0x6ef0271bee6176d,0x6edb04758841a82a,0x50540dde04e37dcc,0xfb991db608eb1083,0x2106a0a81bbc09c6,0x1b5dad343b6c11d6,0x23ac420d41501777,0xa0a81bbb5a7776d8,0xad423b6c11d62106,0x420d415037771b6d,0x25485e61791823ac,0x4758841a82a02ee9,0x415077752cc2f7b0,0x39db689893ac420d,0xcf64a7d7488230b8,0xdb16758841a82a16,0xb0dc6c240e06000e,0x150177e1b69954c6,0xddb689943ac420d4,0x1d62106a0a81bba8,0x778138df6edb80d1,0x6da23ac420d41505,0xbbedc6ba810d5f87,0x6d11d62106a0a833,0xdc6be5ec21f72cbb,0x1d62106a0a81bbce,0x778138df730bb6d1,0x6dc03ac420d41503,0x2a08ef0271bee617,0x4b2fc3b6758841a8,0xa0a823bd01c6d762,0x46edb44c11f42106,0x1a82a06eeeb73110,0x61acc2edb047d084,0xb108350540dddd6e,0xbb9c62376da26090,0xc12162106a0a81bb,0x577771b9c730bb6,0xe76da2608420d415,0x4f1d2bf7185e1])
def t89 : BT := .nd (blockTree b94) [7,63,1986,2047,233736,860688,1721376,1721508] (blockTree b95)
def t90 : BT := .nd t88 [7,63,1986,2047,30868,233736,860688,1721376] t89
def t91 : BT := .nd t87 [7,63,1986,2047,30852,233868,860688,1721376] t90
def t92 : BT := .nd t84 [7,63,1791,1986,30852,233736,860688,1721376] t91
def t93 : BT := .nd t77 [7,32,63,1986,30852,233768,860688,1722338] t92
def b96 : List Row := rowsPacked 23 (limbs64 [0xdb608420d4150477,0xde88d766b5a1e7e1,0xe76d821083505415,0xf3e74b4984e39861,0x3b6c10841a82a04e,0x82a04cf027dcc31c,0x3dc700b04360861a,0x11002186a0a81b3d,0x54199e9ee30bbb6d,0x85ddb6889f10c350,0x50467fa7c3db4f71,0xfb689433ac430d41,0xd4150567f87b6ba,0xb6bafb76da23ac43,0x861a82a08cff3f87,0x3aebec1cf8344758,0xe758861a82a0acff,0xfe7f0f6d75f6edb6,0x688fa10c35054119,0x4159fe7f0aeb99db,0x8e1e76da210c3505,0xa82b3fc3dbcea7b,0xd7dc70edb442186a,0xd4150567f9fc3db5,0x6bafb76da23ac440,0x81a82a08cff3f87b,0xe3d75ccedb447d08,0x7588a1a82a0acff0,0xe7f0f6d75f6edb44,0x88eb118350541d9f,0x1e26a3262ed91db6,0x58901a82a06efede,0xdc6db6b3b6c12167,0x608eb12035054099,0xd4150267a4b59db,0x9e92e676d823e848,0xb6090b1203505409,0xd0d4150377a7b8dd,0x71beddb608eb1b04,0x7589c1a82a04cf02,0x525acedb04])
def b97 : List Row := rowsPacked 22 (limbs64 [0xa22004f0d4150367,0xa82b3d3dc61776d,0xf71bb6c11602786a,0xd4150177f9773794,0xb59db651823ac530,0xc11d62986a0a8133,0x1a82a06ef496b3b6,0x37dbb6c11d6360aa,0xb15835054099e04e,0x50467a4b59db608e,0xd676d824a0560d41,0xd4150467e771692,0x1692d6879db60856,0xac570d4150267e77,0x540d9ebafb76da23,0x5d8250c80160350,0xb01a82a06cf496b,0x67a4b582eedb0440,0x9432e8580d41503,0x6a0a8133f0e92d66,0xf496b3b6c11742c0,0xa6a758b01a82a06c,0x4150267e1d25aca1,0x92d676d353ac580d,0xceb16035054099e,0xd4150267a4b59825,0xe92d6665433ac580,0x50ceb16035054099,0xd4150267aebeda2,0x9e92d6701433ac58,0x2510eb160350540d,0xa82a04cf512cd258,0xd25acedb04758b01,0xcc9d62c06a0a8133,0x1496b3b6])
def t94 : BT := .nd (blockTree b96) [7,63,1986,8192,30852,860688,1786912] (blockTree b97)
def b98 : List Row := rowsPacked 22 (limbs64 [0xc03ac580d4150267,0x35054099e92d676d,0x7a4b998250cfa160,0xd823e8580d415026,0x35054099e92e676,0x676b6698250d1216,0x6d82448580d41502,0x6035054099e92d67,0x2677de698250d1d1,0x76d82474580d4150,0x16035054099ebafb,0x267a4b5a1e60943,0x68e18250c580d415,0x2160350540d9e92d,0x4cfcea4b5a1e76d8,0x1c3b6c10b01a82a0,0x2c86a0a81b3d25ad,0x9e9ee307402c10d8,0xb688801643505411,0x5411de9ee30b839d,0x7b9823ac6c16c350,0x41502677db8da4c8,0xbafb76d823ac5d0d,0xac6c17c3505415de,0x36932182fb76d823,0x6360c01a82a06eee,0xddd22fb733b6c11d,0x823ac6c190350540,0xa8133c09c6fb76d,0xd7dbb6c11d63286a,0x4758cc1a82a0acf5,0xfe7f0f6d75f6edb4,0x76da219835054119,0x40d9fe1eda7b8e1e,0x5ddb608801a03505,0x14f718])
def b99 : List Row := rowsPacked 22 (limbs64 [0x433ac680d4150267,0x35054099ebafb609,0x7aebedc050ceb1a0,0xd823ac680d415026,0x35054099ebafb76,0x67aebeddb688eb1a,0x6dc03ac680d41502,0xa035054099ebafb7,0x267aebeddb70ceb1,0x7eddb3ac680d4150,0x1a035054099eb4f7,0x267aeb99db608fa,0x676dc03e8680d415,0x81a035054099ebae,0x50267aebeddb6091,0xfb76dc0460680d41,0x821a035054099eba,0x150367a7b8ddb725,0xee3879db608680d4,0x43406a0a8133f3a9,0xa04cf5d7dc70edb0,0xc6edb92e00d01a82,0x803406a0a8133d3d,0x2a04cf4f71c3cedb,0x5f71c3b6e00d01a8,0x1003506a0a81b3d7,0x4099e9ee30bbb6c1,0xed8250ceb1a83505,0xac6a0d4150267aeb,0x54099ebafb76d823,0xbeddb678eb1a8350,0x3ac6a0d4150267ae,0x2bafb76dc0])
def t95 : BT := .nd (blockTree b98) [7,63,1986,22660,65536,1236463,1721376] (blockTree b99)
def t96 : BT := .nd t94 [7,63,1986,14468,233736,883348,1721376] t95
def b100 : List Row := rowsPacked 23 (limbs64 [0x824746a0d4150267,0x35054099df79a76d,0x7aebee38609431a8,0xd825d86a0d415026,0x835054119e9ee376,0xc5a7b8e1e76d821a,0x821a835054099f9d,0x150267aebee3876d,0xafb8e5db6086a0d4,0xd821a835054099eb,0x4150267aebee3e76,0x9ee3929db6086a0d,0x6d9e1a835054099e,0xd4150267aebee387,0xebafb8e1db7006a0,0x688eb1ac35054099,0xd4150267aebeddb,0xde9ee3805821b06c,0x23ac731b03505411,0x6777db45919a7b98,0x608981d46c0d4150,0x8db8d099cac88ddb,0xeb1d46c0d4150277,0x1503777db9982518,0x1d6608eb1d46c0d4,0x81a82a08eefb7311,0xe37dbdcc120e3a8d,0x3606a0a823bc722e,0x338d850f3dcc10ea,0xa8d81a82a0acf307,0x71b2dd601900b043,0xc7b1b03505411df8,0x7db45919a76d823a,0xeb1f06c0d4150277,0x1503777db99db608,0xddb608801f86c0d4,0x81a82a04ef987188,0xfb71b04a19d63f0d])
def b101 : List Row := rowsPacked 22 (limbs64 [0xeb1f86c0d4150277,0x1501775488de4608,0x5ef608eb1f86c0d4,0x8fc3606a0a813ba9,0x813bbedc6edb4475,0xdb80758fc3606a0a,0x606a0a813bbedc6e,0xb9888edb047d0fc3,0x858fc3606a0a80bb,0x3505405ddc6edb04,0xf9a76d824747e1b0,0x2423f0d81a82a04e,0x82a02eee6223b6c1,0x1bb6c12463f0d81a,0x21f86c0d41504777,0xe7cd26138e1e76d8,0x6087e1b03505405d,0x1a82a04cefb8e1db,0x3d3dc70f3043f8d8,0xced8fe3606a0a81b,0x5054115f9d4f71c3,0x37e9cd38787f1b03,0x2006c0d4150377e7,0xcee97185ddb6089e,0x1262400d81a82a06,0xd4150367a7b8c2ec,0xdc61750d352006c0,0x9003606a0a81b3d3,0x40d9e9ee30bbb69a,0x5d8250c801b03505,0xd81a82a06cf4f718,0x7a7b8c2ed1286400,0x1432006c0d415036,0xa0a8233d3dc61770,0x1c0bb04a21003606,0x16e9e])
def t97 : BT := .nd (blockTree b100) [7,63,1986,30852,32767,233736,860688,1721376] (blockTree b101)
def b102 : List Row := rowsPacked 22 (limbs64 [0x7f2006c0d4150367,0xa813bd3dc61776d,0xeedb28c11003606a,0x3606a0a81b3b8c2,0xd9e1ee30bbacc110,0xdb608801b0350540,0x1a82a06ef4f7185d,0x30bcdeedb04400d8,0x1b0350540d9ed8e,0x6cf4f7185ddd6088,0xef304400d81a82a0,0xd4150367a7a942e,0x3dc617781822006c,0x11003606a0a8233d,0x1b3fc8eb950bbe6c,0xc02c11003606a0a8,0x350540d9e9ee30b,0x547485ddb60c801b,0x8400d81a82a06cf,0x15047771d3c2eedb,0xddb649892006c0d4,0x50540d9e30e94085,0x7185ddb658801b03,0x400d81a82a06cf4f,0x367a7b8c2eedb34,0x776da22006c0d415,0x606a0a81b3d3dc61,0xe9ee30bc02d11003,0x6a4801b0350540d9,0x82a06cf5d7d85ddb,0x8c2eedb6e400d81a,0x6c0d4150367a7b,0x1b3d3dc61776dc02,0xc02e01003606a0a8,0x350540d9e9ee30b,0x4f7185ddb70c801b,0x1])
def b103 : List Row := rowsPacked 22 (limbs64 [0xdb2006c0d4150367,0xa8233d3dc6177ed,0x90bbb6c11023606a,0x606a0a81b3f0ea8e,0xdc74f0bbb6c11043,0x50c831b0350540d9,0x82a04ef4f7185d82,0xbbb6ca304418d81a,0x18d81a82a06cee30,0x567a7b8c2eedb044,0x80d8220c6c0d4150,0xa08efbfdd53dc617,0xb6c9312418d81a82,0xa81b3c61d2810bb,0xf0bbb6d11063606a,0x31b0350540d9dc74,0x6cf4f7185ddb7008,0xc1286420d81a82a0,0xd415036771d3c2e,0x8e9e1776d822106c,0x11083606a0a81b3b,0x54099dc74f0bc08c,0xbe5db624841b0350,0x2106c0d4150367a7,0x81b3b8e9e1776da2,0xbbb6e01083606a0a,0xb035054119e9ee30,0x74f0e05ddb608861,0x871b03505415dcb,0x8da11d22376d8226,0x438d81a82a0aef4f,0x3c88230bbb6c113c,0x1c6c0d4150567aa5,0xbaa08c2e0c609432,0x4438d81a82a0cee5,0xa11d23511bb6c930,0x8d81a82a0ccf4f8d,0x5baa05c18edb0443,0x70e36])
def t98 : BT := .nd (blockTree b102) [7,63,1986,30852,65536,1301999,1721376] (blockTree b103)
def t99 : BT := .nd t97 [7,63,1986,30852,65536,795152,1721376] t98
def t100 : BT := .nd t96 [7,63,1986,26756,233791,860688,1721376] t99
def b104 : List Row := rowsPacked 23 (limbs64 [0x8221c6c0d4150477,0x9ea8b5423da7576d,0x4608871b03505415,0x333f0d165ba7831e,0x3dcc110e3606a0a8,0xccfc374ad6361c06,0xb04438d81a82a0,0xb3f0e365baa05c19,0xcc110e3606a0a82,0x867e1d50b74f064,0xc76da221c6c0d415,0x1c6cb7580b8481c0,0x21c6c0d4150667e,0x71b2dd502e0c76dc,0x88a1b03505405df8,0x82a04cee376d9460,0x3dc6edb04450d81a,0x11163606a0a81b3d,0x5411df86e6aa3b6c,0x76d926088c1b0350,0x41504678da12a823,0xb75476d822306c0d,0x6c0d4150377e1c6c,0x871bdddb42ceb238,0x6470d81a82a04cef,0xa0a8133d69eeed9d,0x5a733b67d11c3606,0x16470d81a82a04cf,0x6a0a81b3d3dc6eda,0xee30bbb6c111c360,0xc8e1b035054195e9,0xf95c3aa38c300076,0x608901b0350541d9,0xae46cb7540b831db,0x4f0d81a82a06efc3,0x9e04e37dbb6c11d6,0xb6089e1b0350542d,0x97b38c6e2407801d,0x2a04cfc3cc349915,0xdc6c12864f8d81a8,0x93e3606a0a8133d3,0x14f71b44a1])
def b105 : List Row := rowsPacked 22 (limbs64 [0x8227c6c0d4150467,0x467f57a69ee383d,0x376d9627c6c0d415,0xd4150267edeee9ee,0xe9ee376da227c6c0,0x6889f1b035054119,0x4099fdfeca7b8e0f,0x8ddb6dc9f1b03505,0x7c6c0d4150267a7b,0x54099e9ee376dc02,0xb8ddb608a01b0350,0x2806c0d4150267a7,0x54099dc74f76da2,0x1d3ddb608a11b035,0x22846c0d41502677,0x5054159dc74f76da,0xa7831db608a21b03,0x6a0a8333f0e365b,0x9e12063b6d114436,0x1a82a08cfc38d96e,0xeb8f30c1286538d8,0x38d81a82a08cfddd,0xfdddeb8f30edb045,0x304538d81a82a06c,0x4150267a7b8c2f08,0x9ee376da229c6c0d,0xa71b035054119e,0xd9fbbbd71e61db7,0xddb608a81b035054,0x81a82a08cfbda7b8,0xdeb8f30edb04548d,0x550d81a82a08cfdd,0xcfc3dee62a8edb04,0xdb04568d81a82a06,0xd4150267a7b8c2ee,0x29ee3609432c06c0])
def t101 : BT := .nd (blockTree b104) [7,63,1986,30852,69632,860688,1721376] (blockTree b105)
def b106 : List Row := rowsPacked 22 (limbs64 [0x822c06c0d4150267,0x35054099e9ee3805,0x7a7b8ddb688b01b0,0xdc02c06c0d415026,0x35054099e9ee376,0x6771e69db608b11b,0x6d822c86c0d41502,0xb0350540d9dc74f7,0xfc3a7e61db608b31,0xb045c0d81a82a04c,0x6a0a8133d3dc6ed,0xcf4f71bb6c117236,0x1a6a5d0d81a82a06,0xd4150267e1d3dc6a,0xe9ee376d352e86c0,0x50cba1b035054099,0xd4150367a7b8d82,0xe9ee3689432e86c,0x19743606a0a8133f,0xa82a06cf4f71b80a,0xd3c38c12885d0d81,0x2e86c0d41502672d,0x54119e9ee376d82,0x7b8e1e608ba1b035,0xb035054099fd5e9a,0x267a7b8ddb688ba1,0x76dc02e86c0d4150,0x1b035054099e9ee3,0x267a7b998250cbb,0x676d822ec6c0d415,0xc1b035054099e9ee,0x504672dd3d8250cb,0x4f76d822f06c0d41,0xe1c6cb7])
def b107 : List Row := rowsPacked 22 (limbs64 [0x822fc6c0d4150367,0xa8133f229ee376d,0x3cd304a19803606a,0x4600d81a82a04cee,0xa0a813bb8f34edb0,0xc6edb04859823606,0x823606a0a8133bdd,0x2a0aef5d7dc02c11,0xbdcc11d6618d81a8,0x505779438da2c87d,0xdb6090730c6c0d41,0x81bbca1c6d1643ed,0xdb04839883606a0a,0xd4150577933eea2e,0xbeddb608eb3186c0,0xa0a81bbb8da2c85b,0xf6edb047598e3606,0x6c0d415037773245,0x271beddb608eb32c,0x66b8d81a82a04cf0,0xa0a8133d75f6c128,0x5d7dbb6c11ae3606,0x46b8d81a82a04cf,0x6a0a8133d75f700b,0xf5d7dbb6d11ae360,0xb526b8d81a82a06c,0x4150267aebec2eed,0xbafb76dc035c6c0d,0x8d81b035054099e,0xd4150267aebeddb6,0xdc75d76d823646c0,0x608da1b035054199,0xe1c99c65dae831db,0x823746c0d4150267,0x35054099ebafb76d,0xaebeddb688dd1b0])
def t102 : BT := .nd (blockTree b106) [7,63,1986,30852,113036,375775,860688] (blockTree b107)
def t103 : BT := .nd t101 [7,63,1986,30852,96388,860688,1721376] t102
def b108 : List Row := rowsPacked 22 (limbs64 [0x8237c6c0d4150267,0x35054099ebafb76d,0x7aebeddb608e01b0,0x9433846c0d415026,0x35054099ebafb60,0x67aebeddb5fce11b,0x6d823846c0d41502,0xb035054099ebafb7,0x267aebeddb688e11,0x76dc03846c0d4150,0x1b035054099ebafb,0x267aeb99db608e2,0x676d8238c6c0d415,0x61b035054099ebae,0x50477aebeddb608e,0x6f76d823986c0d41,0x54099efd7db6bee,0xebed8250ce71b035,0x239c6c0d4150367a,0xa8133c41dcfb7598,0x7dbb6c11ce3606a0,0x738d81a82a04cf5d,0xa8133d75f6edb44,0xd7dbb6e01ce3606a,0x4740d81a82a04cf5,0xa0a8133d91dcedb0,0x5d773b6c11d23606,0xe6758d81a82a06ef,0xdddc6fb4fbdcc11,0x9463e8eb1b035054,0xa0a813bb99f63560,0xf6eb3047d1d63606,0xd63606a0a823bb99,0x34bbed3eedb04819,0xe])
def b109 : List Row := rowsPacked 22 (limbs64 [0xb3ac6c0d4150377,0x6ef0271bed8250d,0x6c1216758d81a82a,0x505415de04e37dbb,0xfb76da242ceb1b03,0x82a04ef89c2409c6,0x5bb6e0216758d81a,0x58d81a82a04eee38,0x4cee37dbb6c12467,0xc1262758d81a82a0,0x3606a0a8133d75f6,0x4cf5a7bbb69a1d6,0xea1a6a758d81a82a,0x63606a0a81b3d69e,0x99ea25cad2889a9d,0xdb4d4eb1b0350540,0x6c0d4150367ad3dd,0x3f0eb4f750d363ac,0x69b1d63606a0a81b,0x5054099f955a7bbb,0xad3dd434dceb1b03,0x373ac6c0d4150267,0x35054099eb4f776d,0x73ae55824e4eb1b0,0x93a3ac6c0d415036,0xa0a8233fcdf78c60,0x57913049f1d63606,0x3606a0a8133dda32,0x4cf5d7db049f9d6,0x6c1280758d81a82a,0x63606a0a8133cbdf,0xa04ef5d7db04a09d,0x4a3a86758d81a82,0xd81a82a04cefb14b,0x575f6bfa86758])
def t104 : BT := .nd (blockTree b108) [7,63,1986,30852,233736,234815,860688,1721376] (blockTree b109)
def b110 : List Row := rowsPacked 22 (limbs64 [0x433ac6c0d4150177,0x6a0a813bbed94609,0x5f737b04a19d6360,0x9d63606a0a8133db,0x82a04cf6481306a1,0xeebac2286758d81a,0x19d63606a0a81bbb,0x267a8409cac9312a,0x659433ac6c0d4150,0x1b035054099ebafb,0x267aebed9950ceb,0xb669433ac6c0d415,0xb1b035054099ebaf,0x50267aebeda250ce,0xfb6a5433ac6c0d41,0xeb1b035054099eba,0x150267aebedb750c,0xafb701433ac6c0d4,0xceb1b035054099eb,0x4150267aebedc350,0xb4f77ed433ac6c0d,0x10eb1b03505409de,0x5409debafb609465,0x60947510eb1b0350,0x1b0350540d9eba29,0xef512ed7582510eb,0x1288758d81a82a04,0xa82a04ef5da8b24c,0x4bceac1288758d81,0x758d81a82a08cf5d,0xcf512ed7424d1288,0x288758d81a82a06,0xd4150567a8976bae,0x3000609473ac6c0,0x19a4f87])
def b111 : List Row := rowsPacked 22 (limbs64 [0x4c3ac6c0d4150477,0xddf6e368b21ee609,0x2538eb1b03505415,0xee368b2174fb76d8,0x29e758d81a82a06e,0x40ddd22fb733b6c1,0x6d8254ceb1b03505,0x6a0a8133c09c6fb7,0xf5d7dbb6bf9d6360,0x304758d81a82a06e,0x40ddd90fb68bdcc4,0x5989608eb1b03505,0x6a0a81bbbedcc447,0xda2edb1ec11d6360,0xc6c0d4150277643e,0x777db99db641823a,0x51823ac6c0d41501,0x606a0a813bbeddb6,0xa442ef2328c11d63,0xc11d63606a0a80bb,0x3505405dd18f7b28,0xefb76da7608eb1b0,0xb04758d81a82a02e,0xd41500777dbb6d8,0x1d9ddb6ed823ac6c,0x1d4608eb1b035054,0xf9a4f8dc6c1c0c00,0x304758d81a82a02e,0xd41501777dbb6ea,0x38d66f751823ac6c,0xcc11d63606a0a81b,0x505409de20e67dba,0xe6761d6608eb1b03,0xeb1b0350540dddf6,0x3ca5f635a1dd6608,0xec11d63606a0a823,0x435045f463a])
def t105 : BT := .nd (blockTree b110) [7,63,1986,30852,233736,376831,860688,1721376] (blockTree b111)
def t106 : BT := .nd t104 [7,63,1986,30852,233736,375775,860688] t105
def t107 : BT := .nd t103 [7,63,1986,30852,221184,860688,1721376] t106
def t108 : BT := .nd t100 [7,63,1986,30852,65599,860688,1721376,1722338] t107
def b112 : List Row := rowsPacked 23 (limbs64 [0x823ac6c0d4150377,0x2eee648beddb761,0xaec304758d81a82a,0xc6c0d4150267464e,0x405debafb76d823a,0xc1db608eb1b03505,0x58d81a82a02ef6d8,0x502777dcb8edb047,0x6f76d823ac6c0d41,0x6c0d4150277b6bee,0x77da5e7176d823ac,0xd823ac6c0d415017,0x6a0a82bbbee7776,0x7d2f3d3b6c11d636,0x3505405dedb297da,0xefb9f1db608eb1b0,0xb04758d81a82a02e,0xd41502677dcfeed,0x9ebafb775823ac6c,0xe608eb1b03505409,0xc0d4150267aea95d,0x99ebaa577d823ac6,0xe0608eb1b0350540,0x6c0d4150267aebed,0x99ebafb785823ac,0x5e2608eb1b035054,0xc6c0d4150267aea9,0x40ddd196478d823a,0xbde4608eb1b03505,0x6a0a80bbdb922179,0xd233b3c8c11d6360,0x608eb1b03505405d,0x1a82a02ee91a01e4,0x7b2502f2304758d8,0x9823ac6c0d415026,0x2bafb79])
def b113 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4150267,0x3505405debafb7a9,0xe8c9bdef608eb1b0,0x304758d81a82a06c,0x4150367f9bef18f8,0xbafb7c5823ac6c0d,0xd63606a0a81b3fce,0x99fe6a5c1be4c11,0x5f3608eb1b035054,0xc6c0d41502673ae5,0x4099ceb957d1823a,0x59f5608eb1b03505,0xac6c0d41502677de,0x54099cd58c7d9823,0xbee01608eb1b0350,0x3ac6c0d4150267ae,0x54099ebafb80d82,0xebee04608eb1b035,0x23ac6c0d4150267a,0x5054099ebafb83d8,0x7de5610608eb1b03,0x833ac6c0d4150267,0x35054099ec90276d,0x7b2409dc60ceb1b0,0x1833ac6c0d415046,0x50267b955ac80c79,0x5d76d843ac6c0d41,0xeb1b035054099df7,0x1502677dd75dd610,0x90776d853ac6c0d4,0x8eb1b035054099ec,0x4150377aebedde61,0x75db649883ac6c0d,0x151645])
def t109 : BT := .nd (blockTree b112) [7,63,1986,30852,233736,860688,1721640] (blockTree b113)
def b114 : List Row := rowsPacked 22 (limbs64 [0x893ac6c0d4150477,0xdec9509129de4649,0x6624eb1b03505411,0x5779241dca8e76da,0x6f1893ac6c0d4150,0x33b951c77391c5db,0xb6c59d63606a0a81,0xd81a82a02ef5d7db,0x2777dbb6d1328758,0x701943ac6c0d4150,0xd41502673bbeddb,0x9ebafb76d963ac6c,0x658eb1b0350540d,0xa82a04cff3aebedf,0xbeebaedb2e758d81,0xcc9d63606a0a8133,0x1a82a04cf5d7dbb6,0x3d75f6edb34758d8,0x6cd9d63606a0a813,0x81a82a04cefbaebb,0x33d75f6edb3c758d,0xb6cf9d63606a0a81,0xd81a82a04cf5d7db,0xbbbeebaedb42758,0xb4ed11d63606a0a8,0x1b0350540d9df6ed,0xcf10733edd6688eb,0xdb44758d81a82a04,0x606a0a823bd75f6e,0x5b5f737bb6d11d63,0x8d81a82a04cf89c2,0x8133d75f6eeb4475,0x2bbcd11d63606a0a,0x58d81a82a04cf5d5,0x575f6f03447])
def b115 : List Row := rowsPacked 22 (limbs64 [0xa23ac6c0d4150367,0xa8133fcebafb7c1,0xd7dc02d11d63606a,0x4758d81a82a04cf5,0xa0a8133d75f707b4,0x64813b6d19d63606,0x4a758d81a82a06ef,0x99e4902473b6d33,0xddb6a4eb1b035054,0xc6c0d4150467aebe,0xf57a6bafb879a93a,0xab3ac6c0d4150267,0x35054099ebafb76d,0x7aebeddb6b0eb1b0,0xdad3ac6c0d415026,0x350540d9ebafb76,0xb3aebee016b8eb1b,0x6a758d81a82a04cf,0x6a0a8133d75f6edb,0xf5d7dbb6db9d6360,0xb72758d81a82a04c,0x6a0a8133d75f6ed,0xcf5d7dbb6dd1d636,0xdb7c758d81a82a04,0x606a0a8133d75f6e,0x6cf64813b6df9d63,0xeb380758d81a82a0,0xd415026788399f6,0xdebafb76dc03ac6c,0xb700eb1b03505409,0x5054099edafb9bdd,0xaebeddd700eb1b03,0xc03ac6c0d4150267,0x2baa5779])
def t110 : BT := .nd (blockTree b114) [7,63,1986,30852,233736,883348,1721396] (blockTree b115)
def t111 : BT := .nd t109 [7,63,1986,30852,233736,860735,862162,1721376] t110
def b116 : List Row := rowsPacked 23 (limbs64 [0xc03ac6c0d4150267,0x35054099cd58c7c1,0x77d9d5f3700eb1b0,0x5c03ac6c0d415026,0x35054099ebafb80,0x67aebeddb70ceb1b,0xe9db3ac6c0d41503,0x6a0a8133f2ab4f77,0xf5a7bbf6ed9d6360,0x3b6758d81a82a04c,0x6a0a82bbd69eefe,0xcda52cbdcf21d636,0x35054099e7ee669a,0x7b03f98250cec1b0,0xd823b06c0d415026,0x35054099ec0fe76,0x67b2409dc608ec1b,0x91823b06c0d41504,0x1502674c246c00c7,0x90276d833b06c0d4,0x8ec1b035054099ec,0x4150267b03f9db68,0xc0fe76dc03b06c0d,0xced1b035054099e,0xd4150267aebed825,0xebafb76d823b46c0,0x608ed1b035054099,0xd41502677dd75dd,0x9df75d76d843b46c,0xb688ed1b03505409,0xc0d4150267aebedd,0x99ebafb76dc03b46,0xdb608ee1b0350540,0x6c0d4150267b03f9,0x2bafb609433bc])
def b117 : List Row := rowsPacked 22 (limbs64 [0x823bc6c0d4150267,0x35054099df75d781,0x7aebeddb688ef1b0,0xdc03bc6c0d415026,0x35054099ebafb76,0x67b03f9db608f01b,0x6d823c46c0d41502,0xb035054099ebafb7,0x267aebeddb688f11,0x609433c86c0d4150,0x1b035054099ebafe,0x277aebf9db608f2,0xb609073cc6c0d415,0xc0d415026771d75d,0x99ebae3609433cc6,0xdb608f31b0350540,0x6c0d4150467aeb8d,0x7b9984e37b9823cc,0x83cc6c0d41503678,0xa8133d44bb5d76d8,0x71bb6d11e63606a0,0x798d81a82a04cf5d,0xa8133d75c6edb80,0x733b6c11e83606a,0x47a8d81a82a04cf6,0xa0a8133d75dcedb0,0x5d733b6c11ec3606,0x807b0d81a82a04cf,0x6a0a8133d75ccedb,0xf5d71bb6c11ee360,0xb047c0d81a82a04c,0x6a0a8133d75cced,0x164773b6c11f236])
def t112 : BT := .nd (blockTree b116) [7,63,1986,30852,233752,860688,1721376] (blockTree b117)
def b118 : List Row := rowsPacked 22 (limbs64 [0x73e86c0d4150277,0x15027773409db609,0x5e4609073e86c0d4,0x86c0d4150477b02a,0x867342ddb689073e,0xfa1b03505409df15,0x9ddcd0276dc041c,0x18242cfa1b035054,0x3505409dd095d79,0xfce676d82488fa1b,0xd4fa1b035054099d,0xd4150267ad399434,0xeb4e676d353e86c0,0x508fa1b035054159,0x33a11045dae83182,0x4a19f43606a0a81,0xd81a82a04cf5d733,0x133d75ccd12867d0,0x380a19f43606a0a8,0xd81a82a06cf5d73,0x67a7976bac12887d,0x9463e86c0d41502,0xb035054099e52e66,0x577aeb99db5fcfa1,0x649823e86c0d4150,0x3ba29035dab0d5e4,0x28c11f43606a0a81,0x6a0a80bbd7488edb,0xec0edb60c11f4360,0x608fa1b035054099,0xd415036794b99d6,0x3cbb5d769823e86c,0x11f43606a0a8133d,0xa82a02ef5d733b6c,0x81462edb047d0d81])
def b119 : List Row := rowsPacked 22 (limbs64 [0x823e86c0d4150267,0x35054099ec2ee771,0x7aeb99dd608fa1b0,0x9823e86c0d415026,0x35054099ebaa877,0x67aeb99e0608fa1b,0x91823e86c0d41504,0x15037742176ba0c7,0xa75791823e86c0d4,0x81a82a04cf644220,0x33d75ccf2b047d0d,0xcec11f43606a0a81,0xd81a82a04cf2f773,0x13bd75ccf4b047d0,0x3dcc11f43606a0a8,0x6a0a81b3bb9c70f,0xe6e6c1be0c11f436,0x8fa1b035054099f,0xd4150267aeb99f36,0xebae6805823e86c0,0x608fa1b035054099,0xd4150267aeb9a04,0x9ec8ee76d833e86c,0xb610fa1b0350540d,0xa82a04cf5d73039d,0xb46baedb107d0d81,0xc49f43606a0a823b,0xcf2477559caedb24,0xdb147d0d81a82a04,0x606a0a8133d75cce,0x4cf5d733b6cb1f43,0xedb2e7d0d81a82a0,0x3606a0a8133d75cc,0x15d733b6cd1f4])
def t113 : BT := .nd (blockTree b118) [7,63,1986,30852,233791,860688,1721376,2095104] (blockTree b119)
def t114 : BT := .nd t112 [7,63,1986,30852,233791,235466,375775,860688] t113
def t115 : BT := .nd t111 [7,63,1986,30852,233736,1236463,1721392] t114
def b120 : List Row := rowsPacked 23 (limbs64 [0xa23e86c0d4150667,0x85dae8481c0c791,0xa4fa1b035054119d,0x99f87262ed75db6,0x9db6a8fa1b035054,0x86c0d415026768b9,0x4099ebae676db73e,0x99db700fa1b03505,0xe86c0d4150467aeb,0x742176ba0c791c03,0xdc33e86c0d415026,0x35054099ebae676,0x67ad399fb76cfa1b,0x6d823f06c0d41502,0xb035054099ebafb7,0x267aeb99db608fd1,0x76d823fc6c0d4150,0x1b035054099ebafb,0x267aeb99db60900,0x376d8240c6c0d415,0x41b035054099e9ee,0x50277a7b99db6090,0xdb6091d42c6c0d41,0x6c0d415026771bed,0xdde9ee36094342c,0xd946090b1b035054,0xa0a813bbdddce376,0x4edb5cc12163606,0x163606a0a8133b8e,0x2a06ef4f71bb6c12,0xc70edb04858d81a8,0x3505409dddcfb71,0xfafb9bddb6090b1b,0x890b1b035054099e,0xd4150267a7b8ddb6,0x29ee376dc042c6c0])
def b121 : List Row := rowsPacked 22 (limbs64 [0x824306c0d4150267,0x35054099ebafb76d,0x7aebed8250d0d1b0,0xd824346c0d415026,0x35054099ebafb76,0x67aebedf36090d1b,0x6da24346c0d41502,0xb035054099ebafb7,0x267aebeddb7010d1,0x76d824386c0d4150,0x1b035054099df79a,0x267aebeddb6090f,0x676d824406c0d415,0x21b035054099ebae,0x502677de698250d1,0xfb76d824486c0d41,0x131b035054099eba,0x150267aebed8250d,0xafb76d8244c6c0d4,0x9131b035054099eb,0x4150267aebeddb66,0xbafb76da244c6c0d,0x1131b035054099e,0xd4150267aebeddb7,0xebafb76d824506c0,0x609151b035054099,0xd4150267aeb8ddb,0x9ebae676d824586c,0xb609181b03505409,0xc0d4150267aebedd,0x99ebafb76dc04606,0xdb609191b0350540,0xaebed])
def t116 : BT := .nd (blockTree b120) [7,63,1986,30852,235519,1721376,2057776] (blockTree b121)
def b122 : List Row := rowsPacked 22 (limbs64 [0x8246c6c0d4150267,0x35054099df79a76d,0x7aebeddb6091c1b0,0xd354746c0d415036,0xa0a8133f0def9a50,0xf7cd3b69aa3a3606,0x868e8d81a82a04ce,0x6a0a8133bef34c12,0xf5d7db44a1a3a360,0x2868e8d81a82a04c,0x6a0a8133bef34e0,0xcf5dcd304a223a36,0xdafe8e8d81a82a04,0x606a0a8133d75f6e,0x4cefbcd3acc123a3,0xedb048e8d81a82a0,0x3606a0a81b3bef34,0x9feafbaebbac123a,0xe6091d1b03505409,0xc0d415026752e75d,0x99ebaa577d824746,0xe06091d1b0350540,0x6c0d41502677de69,0x99ebafb7cd82474,0xe016091d1b035054,0x46c0d4150267aebe,0x4099df79a8418247,0x69db60d1d1b03505,0x746c0d4150267816,0x54099df79d76d844,0xe1ddb6591d1b0350,0x4746c0d41502677d,0x1f79a76d9a])
def b123 : List Row := rowsPacked 22 (limbs64 [0xa94746c0d4150267,0x35054099df79a76d,0x77de69db6b11d1b0,0xdb74746c0d415026,0x35054099ebafb76,0x677de69db7011d1b,0x6dc34746c0d41502,0xb035054099ebafb7,0x2677be69fb76d1d1,0x76d824786c0d4150,0x1b035054099dfd9a,0x2677de69db6091f,0x976d824806c0d415,0x11b035054099ebae,0x50267aeb998250d2,0xe676d824846c0d41,0x211b035054099eba,0x150267cc575e4609,0xae676da24846c0d4,0x1211b035054099eb,0x4150267aeb99db70,0x9ee376d8248c6c0d,0x9241b035054099e,0xd4150367a7b8ddb6,0xa9ee376d824946c0,0x24c3606a0a8133f3,0x82a04cf5171bb6c1,0x3dc6c1286940d81a,0x12503606a0a81b3d,0x54159f9d4f71bb6c,0xd3de4609281b0350,0xa0a8133f0f48a92d,0x4f71c94c12503606,0x1])
def t117 : BT := .nd (blockTree b122) [7,63,1986,30852,260492,883348,1721376] (blockTree b123)
def t118 : BT := .nd t116 [7,63,1986,30852,260108,860688,1721376] t117
def b124 : List Row := rowsPacked 22 (limbs64 [0xa24a06c0d4150267,0x35054099e9ee376d,0x7a7b8ddb701281b0,0x5db4a06c0d415036,0xa0a81b3f3a9ee396,0x4e6fcb30f2503606,0x281b035054115f9d,0x467e765a9ce2965,0xf76d824a46c0d415,0xd4150267e1cc8b74,0xe9ee376d824b46c0,0x609311b035054115,0x4150467aa38c3800,0x9ee376d824c46c0d,0x6c0d4150467e7722,0x77229ee3805824c4,0x34d46c0d4150267e,0x5054099e9ee38794,0xad3de3850d351b03,0xdb4d46c0d4150367,0xa8133f3a9ee3879,0xa7bc70eda6a3606a,0x49e0d81a82a0acf5,0xe5f0f73309c70f30,0x565431b0350540d9,0x82a04cf4f7188d82,0x75f6c12d8a18d81a,0xb2863606a0a8133d,0xa82a04cf4f71b04b,0xd3dc6e4b04a18d81,0xc12863606a0a8133,0x1a82a04cf4f71c02,0x3d3dc70f304a18d8,0x4c12863606a0a813,0x14f7344])
def b125 : List Row := rowsPacked 22 (limbs64 [0x8250c6c0d4150267,0x35054099ebafb8ad,0x7a8c0a31609431b0,0x18250c6c0d415026,0x35054099ebafb8e,0x67aebee39609431b,0xf98250c6c0d41502,0xb035054099ebafb8,0x267a7b8e4a609431,0x95d8250c6c0d4150,0x1b035054099e9ee3,0x267a7b8e1e68943,0xb8e1a250c6c0d415,0x31b035054099ebaf,0x50367a7b8dc97014,0xe3879c050c6c0d41,0x3606a0a8133f3a9e,0x6cf5d7dc70e0286,0x72cc3ca18d81a82a,0xc0d4150367e753dc,0xd44b74f879825106,0xc12883606a0a8133,0x1a82a06ce5daec70,0x7b8c2f00b04a50d8,0x25646c0d4150367a,0xa81b3d3dc61776d8,0xbc02c12b23606a0,0x1b0350540d9e9ee3,0xcf4f7185ddb68959,0xdb80ac8d81a82a06,0xd4150367a7b8c2ee,0xdc61776d825686c0,0x2b63606a0a8233d3,0x16e9e1c0bbb6c1])
def t119 : BT := .nd (blockTree b124) [7,63,1986,30852,375775,860688,1834412] (blockTree b125)
def b126 : List Row := rowsPacked 22 (limbs64 [0x825906c0d4150467,0x267eeef5c79876d,0x376d8259c6c0d415,0x71b035054099e9ee,0x50267a7b8ddb6896,0xe376d825a06c0d41,0x6c1b035054099e9e,0x150267aebeddb609,0xafb76da25b06c0d4,0x16c1b035054099eb,0x4150267aebeddb70,0xbafb76d825b46c0d,0x96e1b035054099e,0xd4150267aeb8ddb6,0xebae676d825bc6c0,0x609711b035054099,0xd4150267aebeddb,0x9ebafb76d825c86c,0xb689721b03505409,0xc0d4150267aebedd,0x99df79a76d825cc6,0xdb609741b0350540,0x6c0d415026771e61,0x99dc74f76d825d4,0xddb609761b035054,0x86c0d4150267a7b8,0x4099e9ee376da25d,0x8ddb701761b03505,0xd86c0d4150267a7b,0x54099e9ee395ddb5,0xbd25976d761b0350,0x5dc6c0d4150667a7,0x1b8b16e9e1c76d82,0x347])
def b127 : List Row := rowsPacked 22 (limbs64 [0x825f06c0d4150267,0x35054099e9ee376d,0x7a7b8ddb6897c1b0,0xd825f86c0d415026,0x350540d9e9ee376,0xcea7b8e1e76d7f1b,0xb6bf8d81a82a04cf,0x6a0a8133d75f71c3,0xf4f71c02c1304360,0x312c10d81a82a0ae,0x98b99a6c271c3cf7,0x896086c0d4150567,0xcfc38d96ea80c805,0x1b12c10d81a82a0a,0x11df87192dd50190,0x9db651821b035054,0x502779f34d84e387,0x3876d946086c0d41,0x6c0d41502673e3ee,0x99e9ee3805a2608,0xe1e6a1821b035054,0x86c0d4150267a7b8,0x40d9ebafb805ae60,0x8e1e6d9821b03505,0xd81a82a04cfcea7b,0x133d3dc700b80c10,0xbb6e2b043606a0a8,0xd81a82a04cf4f71,0x82b3d3dc6edb8cc1,0x4bb6e43043606a0a,0x15026787a10ee627,0xee376dc96086c0d4,0x9821b035054099e9,0x4150267a7b8ddb72,0xc79876dcb6086c0d,0x1])
def t120 : BT := .nd (blockTree b126) [7,63,1986,30852,795199,860688,1721376] (blockTree b127)
def t121 : BT := .nd t119 [7,63,1986,30852,589887,860688,1721376] t120
def t122 : BT := .nd t118 [7,63,1986,30852,273111,860688,2057776] t121
def t123 : BT := .nd t115 [7,63,1986,30852,233791,883348,1721376] t122
def t124 : BT := .nd t108 [7,63,1986,30852,233736,860688,1720383] t123
def t125 : BT := .nd t93 [7,63,1986,2047,860688,883348,1721376,1863415] t124
def t126 : BT := .nd t62 [6,63,67522,883348,883391,1721376] t125
def b128 : List Row := rowsPacked 23 (limbs64 [0xce6086c0d4150267,0x35054119e9ee376d,0xf7338e1b759821b0,0x21b035054119f9d0,0xf9d0f7338e1e7598,0x759821b035054099,0xd4150467883ee38,0x229ee3805db6086c,0x86c0d4150467e77,0x7e77229ee380ddb6,0x1db6086c0d415036,0xa0a8333f21c74f81,0x2b0640cedb043606,0x82a06cfc37396e9e,0x3dc707bb6c10d81a,0x86c0d4150267e75,0x54099e9ee3841db6,0xba61376d821b0350,0x6086c0d4150267a7,0x54099e9ee3851db,0x7b8e1576d821b035,0xb6086c0d4150467a,0x567e77229ee3859d,0x865db6086c0d4150,0xa08cfc387bb952e3,0xc70dbb6c10d81a82,0x1a82a06cf0f732a5,0x753dc70ebb6c10d8,0xb6086c0d4150367e,0xa823bf3a9ee3879d,0x37c3cedb043606a0,0x82a06cf6c9f34985,0x45cd0fbb6c10d81a,0x86c0d4150367e75,0x133f3a9eee881db6,0xc42edb043606a0a8,0xd81a82a04cf4f71,0x53dcd113b6c1])
def b129 : List Row := rowsPacked 22 (limbs64 [0xdb6086c0d4150367,0xa8133f3a9ee3899,0xf71c4eedb043606a,0x6c10d81a82a04cf4,0xa0a8133d3dd3143b,0x4f73452edb043606,0xb6c10d81a82a04cf,0x6a0a8133d4617153,0xf5d7dc56edb04360,0x3b6c10d81a82a04c,0x6a0a8133d75f716,0xcf5d7dc5aedb0436,0x73b6c10d81a82a04,0x606a0a81b3d75f71,0xf915d85c5eedb043,0x76d821b035054099,0xd4150267a7b8e30,0x9ea3028c5db6086c,0x276d821b03505409,0xc0d4150267a7c0a3,0x99e9efb8cddb6086,0x3476d821b0350540,0x6c0d4150267aebee,0x99ebafb8d5db608,0xa3776d821b035054,0x86c0d4150267b040,0x409debafb8e1db60,0xbe3876d821b03505,0xb035054099edae39,0x267aebee3976d821,0x8eddb6086c0d4150,0x1b035054099ebafb,0xa8c2e3d76d82])
def t127 : BT := .nd (blockTree b128) [7,63,1986,30852,860688,1721376,1824767] (blockTree b129)
def b130 : List Row := rowsPacked 22 (limbs64 [0xdb6086c0d4150267,0x35054099ebafb8fd,0x7aebee4076d821b0,0xddb6086c0d415036,0xa0a81b3f229ee391,0x4f7a490edb043606,0x821b035054099f91,0x150267a8ba64976d,0xee3929db6086c0d4,0xd821b035054099e9,0x4150267a7b8e4b76,0x9ee3931db6086c0d,0x6d821b035054099e,0xd4150267a7b8e4d7,0xe9ee3939db6086c0,0x76d821b035054099,0xd4150467a7b8e4f,0x3d08e9949db6086c,0x86c0d4150267e1c,0x54099e9ee3955db6,0xb8e5676d821b0350,0x6086c0d4150267a7,0x540d9e9ee395ddb,0xa3a61e771821b035,0x10d81a82a06cfcea,0x367e738e9f0f3bac,0x881dd6086c0d4150,0x6a0a8133f3a9ee3,0xcf5d7dc70eeb0436,0xf3bcc10d81a82a06,0xd4150267e753d4b0,0xebafb8e1de6086c0,0x781821b0350540d9,0x1ce71d3e1e])
def b131 : List Row := rowsPacked 22 (limbs64 [0xe06086c0d4150267,0x3505411debafb8e1,0xee3879ee791821b0,0xc0d415066761551c,0xb9cb74f805e46086,0x35054119f873e74,0xa92dd3e1e791821b,0x821b03505409de7c,0xddead548921e791,0x61e791821b035054,0xa0a8133cf952a59d,0x9aa7c50f23043606,0xc8c10d81a82a08cf,0x4ce842ed74191b3,0xb0f3dec10d81a82a,0x43606a0a81b3cbd4,0xd9fe6fbd2c70f830,0x1e7cd821b0350540,0x1a82a04cfcea7b8e,0x3b8f3d13be6c10d8,0xf9b043606a0a813,0x81a82a08ce6fcf47,0xe453dc700bf0c10d,0xc10d81a82a0cafce,0xcee470ea8e300402,0x2c10d81a82a08cf,0xecfcee453dc700c,0x903402c10d81a82a,0x7e1ba5ce5ba78ac1,0xe016086c0d415046,0x50367e77229ee384,0xe387a016086c0d41,0x3606a0a81b3f3a9e,0x9ebafb1cc7100b04,0x7805821b03505409,0xc0d4150467a7b8e5,0x7229ee3966016086,0xe7])
def t128 : BT := .nd (blockTree b130) [7,63,1986,30852,860688,1721392,1824056] (blockTree b131)
def t129 : BT := .nd t127 [7,63,1986,30852,860688,1721376,1867511] t128
def b132 : List Row := rowsPacked 23 (limbs64 [0x16086c0d4150567,0xafc3aa43d08e99d6,0x406c10d81a82a0e,0x5f9dc8e1d514a060,0x811821b0350541d,0xbf238754718600c0,0x9033043606a0a81a,0xc0d4150557e1d510,0xf2b5471802106086,0x3043606a0a8133f0,0x82a06cf4f71c950f,0x3dc72cc3cc10d81a,0x86c0d4150267e75,0x54099e9eb096a1e6,0xb9a59889821b0350,0x6086c0d4150267a7,0x540d9dc79a96628,0xa3a61e76d831b035,0x18d81a82a04cfcea,0xa81b3d92051c3b6c,0xa7c3cedb083606a0,0x1b035054099f9ce3,0x3677dd763876d84,0x7879db6206c0d415,0x606a0a823bf3a9ef,0x3d1cb0f3b6c93123,0x8d81a82a0aeed3a8,0x48e3f470edb24c4,0x6c0d41502679245a,0x99e9ee3879db658,0xe3876d961b035054,0x86c0d4150367aebe,0x33f3a9ee3879db66,0x70edb343606a0a81,0xd81a82a04cf5d7dc,0x133d75f71c3b6cf0,0xc3cedb3e3606a0a8,0x14f71])
def b133 : List Row := rowsPacked 22 (limbs64 [0xc96886c0d4150267,0x350540d9e9ee376d,0xea7b8e0176da21b0,0x6d10d81a82a04cfc,0xa0a8133d3dc707bb,0x4f71c3cedb443606,0xb6d10d81a82a04cf,0x6a0a8133d3dcd113,0xf4f74c50edb44360,0xbb6d10d81a82a04c,0x6a0a8133d75f715,0xcf5181462edb4436,0xc3b6d10d81a82a04,0x606a0a8133d75f71,0x4cf5d7dc72edb443,0x1f3b6d10d81a82a0,0x3606a0a8133d75f7,0x4cf4f71c94edb44,0x727bb6d10d81a82a,0x43606a0a8133d3dc,0xa0ccf4f71caeedb4,0x1d0f3c8d10d81a82,0x83abcf9525ba7848,0x480100b443606a0a,0x367e770ea8e30a8,0x39661e6886c0d415,0x606a0a81b3f3a9ee,0xf9d5d7dc3cedb523,0x76da91b035054099,0xd4150267aebee38,0x9ebafb9661e6b86c,0xe701b61b03505409,0xc0d4150267a7b8e1,0x29ee376dc56dc6])
def t130 : BT := .nd (blockTree b132) [7,63,1986,30852,883348,1283435,1721376] (blockTree b133)
def b134 : List Row := rowsPacked 22 (limbs64 [0xdb6dc6c0d4150267,0x35054099ebafb8e1,0x7a7b8ddb719c01b0,0xdc97006c0d415026,0x35054099e9ee376,0x67a7b8ddb729c01b,0x6dcb7006c0d41502,0xb0350540d9e9ee37,0xfc8a7b8e0176dc01,0x3b6e00d81a82a04c,0x6a0a8133d3dc70f,0xcf4f73444edb8036,0x33b6e00d81a82a04,0x606a0a8133d3dc71,0x4cf4f74c50edb803,0x15bb6e00d81a82a0,0x3606a0a8133d75f7,0x4cf5181462edb80,0x71c3b6e00d81a82a,0x3606a0a8133d75f,0xa04cf5d7dc72edb8,0xf71f3b6e00d81a82,0x803606a0a8133d75,0x2a04cf4f71c94edb,0xdc72bbb6e00d81a8,0x3803606a0a8233d3,0xabcf9525ba7c3cf2,0x100b803606a0a82,0x540d9f91c3aa38c,0x7b8e59879c01b035,0x8d81a82a04cfcea,0xa81339ddc6edb92e,0x71bb6e4b863606a0,0x14f])
def b135 : List Row := rowsPacked 22 (limbs64 [0xdb70c6c0d4150267,0x35054099e9ee3879,0x7aebee3876dc31b0,0xddb7246c0d415026,0x350540d9e9ee37e,0xcea7b8e5976dc91b,0xf6ed8d81a82a04cf,0x6a0a8133d3dc70f3,0xf4f71c4cfdbb6360,0x3f6ed8d81a82a04c,0x6a0a81b3d69ef1c,0x9d4f71cb300bb636,0x79db1b0350540d9f,0x2a04cfcea7b8e598,0xdc72dc3ced8d81a8,0x3b63606a0a81b3d3,0x4099f734f734b311,0xa6598a1db1b03505,0x6c6c0d4150267a7b,0x540d9e9ee996e287,0xd3e59879e41b0350,0xd81a82a06cfce69,0x67e753dc72cc3cfc,0x661e8046c0d41503,0x6a0a822bf3a9cdf9,0xe6fd39a72cc02360,0xd0f0d81a82a06cfc,0x50667e7539bf2cc3,0xc966228786c0d41,0x40d9f9ce06916a9c,0x7e598a21e1b03505,0xd81a82a08afcea73,0x3f39bf4e69cb30f0,0x6c11003686a0a81b,0x2a8e90bbb])
def t131 : BT := .nd (blockTree b134) [7,63,1986,30852,1244655,1310191,1721376] (blockTree b135)
def t132 : BT := .nd t130 [7,63,1986,30852,1213803,1721376,1824040] t131
def t133 : BT := .nd t129 [7,63,1986,30852,860688,1786912,2066299] t132
def b136 : List Row := rowsPacked 23 (limbs64 [0x823ac6d0d4150267,0x35054099ec90276d,0x7b2409dc608eb1b4,0x1823ac6d0d415046,0x50267b955ac80c79,0x276d833ac6d0d41,0xeb1b435054099ec9,0x150267b2409db688,0x90276da33ac6d0d4,0xeb1b435054099ec,0x4150267b2409db70,0xc90276d823b06d0d,0x8fa1b435054099e,0xd4150267b23b9db6,0xe059a76d824746d0,0x6091e1b435054099,0xd415036781669db,0x3aa8e9879db6086d,0xdb043686a0a8133f,0xa82a04cf6481470e,0xa81f6c1286758dc1,0xc11d63706a0a8133,0x1a82a04cea07dbb6,0x3d75f6ef304758dc,0x6c31d63706a0a813,0xc1a82a04cf5d7dbb,0x33d75f6edb44758d,0xb6d21d63706a0a81,0xdc1a82a04cea07db,0x133a81f6edb80758,0x3b6c120e3706a0a8,0xdc1a82a06cefb50,0x67e738d410f3b6c1,0xe1db6086e0d41502,0x2bafb8])
def b137 : List Row := rowsPacked 22 (limbs64 [0x8241c6f0d4150267,0x350540d9e04a076d,0x3a785ddb608801c0,0x6758e01a82a04cee,0xa0a8133beebac128,0xfbaebb6c11d63806,0x4758e01a82a04ce,0x6a0a8133beebaf03,0xf5d523b6c49d6380,0xb44758e01a82a04c,0x6a0a8133beebaed,0xcf5d7dbb6e01d638,0xdb04778e01a82a04,0x806a0a8133beebae,0x4cf5d733b6c11f43,0xedb04838e01a82a0,0x3806a0a8133beea2,0x4cefbcd3b6c123a,0x4edb048f8e01a82a,0x43806a0a81b3bef3,0x99fcae3a7c3cedb0,0x3876d821c0350540,0x710d41502677dd76,0x99e056476d823ac,0xddb608eb1c835054,0x4730d4150377503e,0x5168d75db608eb1f,0x10758e61a82a06cf,0x150467a8976baedb,0xa1276da23ac730d4,0x30d4150367a8976b,0xd44bb5d76d823cc7,0xc11f43986a0a8133,0xc8aebb6])
def t134 : BT := .nd (blockTree b136) [7,63,1986,30862,233736,860688,1721376] (blockTree b137)
def b138 : List Row := rowsPacked 22 (limbs64 [0xdb608730d4150367,0xa81b3f969ed6879,0x65043cedb043a06a,0xd1d43505419dfcad,0xba5002376d822007,0x43505405df39988b,0xef02609433ac7d1d,0x11d63e8ea1a82a06,0x540dde470246bb6c,0x791823ac7d1d4350,0x86a0a833bd9244a6,0x4604edb44758fa3a,0xa81bbd76a326732,0xaedb80758fa3a86a,0x50d415037791c091,0x77391db608fa1f47,0x3e8ea1a82a06ef23,0xde4a9085bb6c123a,0x24847d1d4350540d,0xa823bc8d06e976d8,0xf3b6c10fa3a86a0,0x82a06ef3074b494d,0x6c70edb043e8ea1a,0xd4350540dde47024,0x69e4476da23ac7e1,0x1003a86a0a8333d7,0x8d96eb017063b6d1,0x4f8ea1a82a0acfc3,0x87898d96e9eedb44,0x8b01d435054199f,0x1e73371b2dd3ddb6,0x73ac750d4150677e,0x6a2fb48da1db6890,0xc750d4150277c562,0x6750235db609223a,0x89433ac750d41504,0x150377c4d44bb5d6,0x5db699823ac750d4,0xa1a82a04ef238123,0x8d324baedb04758e])
def b139 : List Row := rowsPacked 22 (limbs64 [0x923ac750d4150577,0x764cfb48d45db689,0x11d63a86a0a823bd,0xf8993246c8edb4cd,0xb44758ea1a82a0cc,0xf0f135193176baed,0xd11d63a86a0a823b,0xef63a8d86baf73b6,0xdb44758ea1a82a0a,0x7c4ad92e91b44eae,0x1a23ac750d415076,0xf1764a8976ba1779,0x1d63a86a0a82b3f0,0xe1e256d26093dcd1,0xb73ac750d4150667,0x8789a8c98bb5d76d,0x88fa1d435054199f,0x553e4c5dae8d5db6,0xd41c750d4150277c,0x5056748409db6091,0x1276da241c750d41,0x82a0ccfb6c4a5ea2,0x76baedb448e8ea1a,0xa8333f0ef551931,0xd1abb6d12423a86a,0x2a0acf7ba7c98bb5,0xc470f3b6d10ea1a8,0x5054159f13512dd3,0x2ed763876da21d43,0x86a0a8133f0f1326,0xcea07dbb6c11d63b,0xdb04758f21a82a04,0xf06a0a80bbd75f6e,0x5ddf6edb048e9d63,0xa2608eb1f8350540,0xfc1a82a04eefb76d,0xefb374c2edb04758,0xb44758fc1a82a0ec,0x3ec6e360e06000ed,0x3ac7f0d415026764,0x2bafb76da2])
def t135 : BT := .nd (blockTree b138) [7,63,1986,30911,233736,860692,1721376] (blockTree b139)
def t136 : BT := .nd t134 [7,63,1986,30884,260492,860688,1721376] t135
def b140 : List Row := rowsPacked 23 (limbs64 [0xa2200800d4150367,0xa8433d3dc60e76d,0xe063b6d110e4006a,0x3f0e365baa05c200,0x6d113e4006a0a81b,0x50540d9e9ee3073b,0x718398250cb02003,0x581001a82a06cf4f,0x367a7b8c1cedb04,0xe805822c0800d415,0x6a0a81b3d3dc60,0xe9ee3073b6d11604,0x700b0200350540d9,0x82a06cf4f71839db,0xec1cedb44609001a,0x40800d4150367aeb,0x1b3d75f60e76d823,0x344a19d64006a0a8,0x350540d9ebafb07,0x5d7d839db688eb20,0x44759001a82a06cf,0x150267aebec1d00b,0xafb76db23ac800d4,0xceb200350540d9eb,0xa06cf5d7d839db6d,0x1cedb447d1001a82,0x800d4150367aeb98,0x3d75f60e76da2474,0x4c12864006a0a81b,0x50540d9e9ee30734,0x7183a61609432003,0xa19001a82a0eaf4f,0xe30e0481e0e00344,0x4320035054119ea8,0x9f9d4f71839db689,0xb6894a2003505411,0x54119e9ee30b839d,0x839db68955200350,0x29ee30b])
def b141 : List Row := rowsPacked 22 (limbs64 [0xdb5fc800d4150367,0xa81b3d3dc60e985,0x3073b6d13044006a,0x2200350540d9e9ee,0x6cf4f7183a016898,0xedb6ec11001a82a0,0xd4150367a7b8c1c,0x3dc60e935db60880,0xdb044006a0a81b3d,0x540d9e9ee3074c2e,0x83a6376d82200350,0x1001a82a06cf4f71,0x67a7b8c1d323b6c1,0xa1db608800d41503,0x6a0a81b3d25ac0e9,0xee3074c300b04400,0x989200350541d9e9,0x96ea81207031db68,0x1001a82a06cfc38d,0x67a7b8c1cedb44d1,0x6da5688800d41508,0x6dd25ba78481c0c7,0x88800d4150367e1c,0x1b3d75f60e76dae6,0x3b6d93444006a0a8,0x350540d9ebafb07,0x4f71839db6dda220,0x80d11001a82a06cf,0x150857a7b8c1cedb,0xf07001db688800d4,0x119f9dc3aa38c240,0x9db76da220035054,0x5054259f9d4f7183,0x7031e476da22003,0xf0dd2e72dd3c5612,0xedb444006a0a8233,0x8233f3a9ee9073f0,0x7402edb444006a0a,0x73a9ee30])
def t137 : BT := .nd (blockTree b140) [7,63,1986,65536,555140,860688,1721376] (blockTree b141)
def b142 : List Row := rowsPacked 22 (limbs64 [0xdb688800d4150467,0x367aebec720e8e1,0xe95ddb688800d415,0x6a0a8233d3dc60,0xa9ef0074b2edb444,0xb444006a0a8233f3,0xb3f3a9ee3074b6ed,0xc2edb444006a0a81,0x35054199e9ee3074,0x47483a7576da2200,0xd4150557e1d521e8,0x88409039e4688800,0x44006a0a842bf0ea,0x1c612078380100b4,0x1a82a0eafcee1d5,0x8481e0e003b6db90,0x350540d9f875471,0x4f7183a6176dc020,0xf0ed9001a82a08cf,0xcafcea4b581d2cb,0x8074b6ed9001a82a,0x2a0acfe5e735a92c,0xdc6edb04589061a8,0x50540d9f7dbad327,0x7d839db688eb20c3,0xc11061a82a06cf5d,0x36771d3c1cedb44,0xe985db608830d415,0x186a0a83b3d3dc60,0x240e063b6d13124,0x5054295f871b2dd5,0x838080076da220c3,0xf9dc3df551c61207,0x608b2210350540d9,0x82a06cee3a7839db,0xec1cedb44759081a,0xe8840d4150367aeb,0x1b3d75cc0e76da23,0x3b6d13044206a0a8,0x29ee307])
def b143 : List Row := rowsPacked 22 (limbs64 [0xdb688840d4150957,0x54718481e0e02001,0x4386a0a8333f2f87,0x6ea80e063b6c1160,0xe1a82a10cfc38d9,0x40b83818edb44759,0x2a0ecfc3a8c98bb6,0x818edb44c110e1a8,0x667e1c6cb7540b83,0x985db608870d4150,0x95f871b2dd501c0c,0x76da221c350543,0xc03c1c0d0601004,0x99fcb54a78b04823,0xdb608b027c350540,0x9f0d4150267a7b8d,0x99e9ee36898250c,0xddb6898227c35054,0x89f0d4150467a7b8,0xf57a69ee383da260,0xb76089f0d4150267,0x35054099e9ee376d,0x7a7b8e6176d8227c,0xda26249f0d415076,0xe365ba78481c0c76,0x3444f86a0a8133f0,0x82a04cf4f71bb6e0,0x3dd2fc3b6d113e1a,0xdb444f86a0a8133d,0xa82a04cf4f784b2e,0xd3dc730bb6d113e1,0xd13045006a0a8133,0x1a82a06cee3a7bb6,0x1d3c2eedb44c1142,0x2608a20d41506677,0x71b2dd3c2e0c76da,0x8eb29c35054099f8,0x4150267aebeddb68,0xf69f76db23aca70d,0x1])
def t138 : BT := .nd (blockTree b142) [7,63,1986,65552,860688,1721376,2066299] (blockTree b143)
def t139 : BT := .nd t137 [7,63,1986,65536,883348,1721376,1824040] t138
def t140 : BT := .nd t136 [7,63,1986,39375,233736,1721376,1735844] t139
def t141 : BT := .nd t133 [7,63,1986,30854,233736,375775,860688] t140
def b144 : List Row := rowsPacked 23 (limbs64 [0x433acb00d4150267,0x35054099ebafb609,0x7aebeddb608eb2c0,0x5823acb00d415026,0x35054099ebafb80,0x67aebeddb700eb2c,0x6d823e8b00d41502,0xc035054099ebae67,0x467a7ba5f876d822,0x805db608b00d4150,0x4150367e77229ee3,0x9ee3879db608b00d,0x45806a0a8133f3a,0x2a04cf5d7dc70edb,0xdc72bbb6c11601a8,0xb045806a0a8133d3,0x82a0caf4f71cc2ed,0xa8e300402c11601a,0x1a82a04cfcee470e,0x3a7df6edb0475962,0x6c11d65906a0a813,0x41a82a06cefbaebb,0xaeb9846edb047d16,0x43300ba0d4150267,0x35054099dc69f609,0x771a7ddb608c02e8,0x943474ba0d415026,0x835054099df69f60,0x677da7ddb6091d2e,0x898250cba0d41503,0x6a0a8133f0e9ee36,0xf4f71cc2c12865d0,0xb44c11741a82a04c,0x6a0a8133d3dc6ed,0x14f71cc2edb045d])
def b145 : List Row := rowsPacked 22 (limbs64 [0x823acbf0d4150267,0x35054099d3ed676d,0x74fbed8250ceb300,0xd823acc00d415026,0x35054159d3efb76,0xedaebeddb688eb33,0x6706a0a8133fcfe1,0x4cefb4fc3cc123a,0x6c1286759a01a82a,0x66806a0a8133d75f,0xa04cf5d7dbb6c11d,0xf6edb44759a01a82,0xd66806a0a8133d75,0x2a04cf5d7dbb6d49,0x5f6edb5a759a01a8,0x1d66806a0a8133d7,0x82a08cf5d7dbb6e0,0x76baedb047d1a01a,0xa01a82a04cfc3931,0x1b3bef34edb048e9,0xc3cedb046806a0a8,0x35054099f9d5d7d,0x67aebee3876d8234,0x6d823acd10d41502,0x4835054159d40fb7,0xb5d7d85ddb688eb3,0x66a86a0a8133fc3d,0xa04ce9f7dbb6c11d,0xf6edb80759aa1a82,0xd66b06a0a8133a7d,0x2a04cea07dbb6c11,0x1f6edb80759ac1a8,0x1be6b86a0a81b3a8,0x2bafb073b6c1])
def t142 : BT := .nd (blockTree b144) [7,63,1986,113036,233736,375775,860688] (blockTree b145)
def b146 : List Row := rowsPacked 22 (limbs64 [0xa2608d70d4150267,0x35054099ebafb76d,0x7aebee6176d8235c,0x1db688d70d415075,0xfcee1d91f6120780,0xbb6d11ae1a82a06c,0x4150367e7576112c,0x92d6965f876cd70d,0xb66b86a0a82abf3a,0x9fcbce6b525912db,0xb689823743505409,0xf0d4150267aebedd,0xd9ebafb76d823acd,0xdb688eb384350540,0x1a82a04cf5d7d839,0x3bed3eedb048e9c2,0x2c12867086a0a813,0x21a82a04cf5d7dcc,0x33d75f730bb6bf9c,0xb6d13047086a0a81,0xc21a82a04cf5d7db,0x133d75f730bb6c11,0xcc6edb047086a0a8,0x1c21a82a04cf5d7d,0x8133d75f7323b6c1,0xb4d0edb047086a0a,0x11c21a82a0eaf496,0x3b23ec240f003b6d,0x238435054099f9dc,0x50267aebee6176da,0xfb985db700e10d41,0x8238835054099eba,0x150267aeb9a6176d,0xae6985db608e30d4,0x2b])
def b147 : List Row := rowsPacked 22 (limbs64 [0xa2608e70d4150267,0x35054099ebafb76d,0x7aebee6176d8239c,0x9923e8eb0d415047,0x99e4cee8108ddb68,0xdb608fc3ac350540,0xeb0d4150277a4b59,0x7813eddb6091d42c,0x98242ceb0d415047,0x9de04e37d88ddb68,0xdb6090b3ac350540,0x35054099dc702985,0x76b27d8250d123ac,0xd82448eb0d415026,0xc35054099dac9f76,0x67aebeddb609183a,0x6dc0460eb0d41502,0xac35054099ebafb7,0x3677da7ddb6091b3,0x50d35474eb0d4150,0x86a0a8133f0dee9f,0xcef74fbb69aa3a75,0x12868e9d61a82a04,0x586a0a8133bed3ec,0x4cefb4fb80a1a3a7,0xc12888e9d61a82a0,0x7586a0a8133d753e,0x4cf5d7dbb6bfa3a,0xeeb3048e9d61a82a,0xa7586a0a8133bed3,0xa06cefb4fbb6c123,0x58eeb048e9d61a82,0xeb0d4150267eb3ee,0x14b2c77982474])
def t143 : BT := .nd (blockTree b146) [7,63,1986,233480,260236,860688,1721376] (blockTree b147)
def t144 : BT := .nd t142 [7,63,1986,196608,233736,883348,1721376] t143
def b148 : List Row := rowsPacked 23 (limbs64 [0x82474eb0d4150267,0x35054099df69f781,0x737e79f36091d3ac,0x582474eb0d415036,0xa0a8133ecebafb80,0x75cac20c123a7586,0x68e9d61a82a04ce,0x6a0a81b3c093eedb,0xcfb963b6c223a758,0x91d3ac35054099fa,0x415026751cb1db61,0xf69f76d9a474eb0d,0xa51d3ac35054099d,0xd41502677da7ddb6,0xdf69f76dac474eb0,0x7011d3ac35054099,0xd41502677da7ddb,0x9ebafb76dc3474eb,0xb76d1d3ac3505409,0xb0d41502677ba7df,0x99e049f76d82478e,0xdb6091f3ac350540,0xeb0d41502677da7d,0x99eb4f750d374d4,0xddb4dd353ac35054,0x4eb0d4150267ad3d,0x4099ebafb689434d,0xde6150d353ac3505,0xd4eb0d4150267ad3,0x54099ebafb76da24,0x3de6176d353ac350,0x4d8eb0d4150367ad,0x81b3f0e92d660943,0xb3b6c126c7586a0a,0x39d496])
def b149 : List Row := rowsPacked 22 (limbs64 [0x824dceb0d4150267,0x35054099ebafb76d,0x7aebeddb689383ac,0x5db4e0eb0d415026,0xc35054099e92d696,0x67aebed8255d433a,0x857f50ceb0d41502,0xac35054099ebafb9,0x267a4b5999609433,0x6898250ceb0d4150,0x3ac350540d9ebafb,0xcfc37da7db260943,0xbb04a19d61a82a04,0x586a0a8133d75f6d,0x4cefb4fc56c12867,0x30b04a19d61a82a0,0x7586a0a8133d75f7,0x4cf5d7dcc6c1286,0x732304a19d61a82a,0x67586a0a8133d75f,0xa0ccf496b4d0c128,0x18d1312a19d61a82,0x8133d44bb5d0e038,0xdb80d12867586a0a,0x19d61a82a06cf5d7,0x367e557604fc344a,0x965a250ceb0d4150,0x86a0a8133f3abb08,0xcf5d7dcc2d128675,0xb80a19d61a82a04,0x586a0a8133d75f73,0x6cf496b4b2fc2867,0xd1304a21d61a82a0,0xa8976ba])
def t145 : BT := .nd (blockTree b148) [7,63,1986,233736,359060,375775,860688] (blockTree b149)
def b150 : List Row := rowsPacked 22 (limbs64 [0x8255ceb0d4150267,0x35054099ebafb76d,0x7aebeddb689573ac,0xdc055ceb0d415026,0xc35054099ebafb76,0x677dd75db609583a,0x6da2564eb0d41503,0x6a0a8133d75f6177,0xf5d7dbb6c12d0758,0xb04b59d61a82a04c,0x86a0a8133d75f6ed,0xcefb4fbb6c12e675,0xdb04be1d61a82a04,0x586a0a8133d75f6e,0x4cf5d7dbb6c12fc7,0xedb44bf9d61a82a0,0x7586a0a8133d75f6,0x4cf5d7dcc2edafe,0x731bb6bf9d61a82a,0xe7586a0a8133d75f,0xa04cf5d7dcc8edaf,0xad343b6bf9d61a82,0x27586a0a8133d25,0x2a04cf5d7dbb6d13,0x5acedb16c11d61a8,0x3047586a0a80bbd2,0x5405ddf6edb44ca,0xb985db651823ac35,0x2c11d61a82a04cef,0xa0a8133d25acedb3,0x5d7dbb6cf3047586,0x40c11d61a82a04cf,0x3eebaedb])
def b151 : List Row := rowsPacked 22 (limbs64 [0xa2608eb0d4150367,0xa8133c41ccfb759,0xd7dbb6d13047586a,0x4c11d61a82a06ef5,0x99edafb0bcdeedb4,0xdd689823ac350540,0xeb0d4150267aebed,0x99ebaa5779a2608,0xde0689823ac35054,0x8eb0d4150367aebe,0xb3d75f617785a260,0xe0d13047586a0a81,0x35054099fe6fbc63,0x7aebee01689823ac,0xda2608eb0d415026,0xc35054099df78c83,0x67b2409db68d823a,0x6da4608eb0d41502,0xac350540ddd3efb7,0xe048d76da6695823,0xb047586a0a8133c8,0x82a04cf5d7dbb6d6,0xed3eedb64c11d61a,0x9b047586a0a81b3b,0x54099f86fb4fbb6d,0xbeddb6dd823ac350,0x608eb0d4150267ae,0x54099ebafb76dc5,0xebeddb73d823ac35,0x6608eb0d4150367a,0xa81b3c41ccfb985d,0x6b3ccedb047586a0,0x3ac350540d9f9d49,0x1cea4b59fa76d82])
def t146 : BT := .nd (blockTree b150) [7,63,1986,233736,860688,883348,884735,1721376] (blockTree b151)
def t147 : BT := .nd t145 [7,63,1986,233736,375807,860688,2066299] t146
def t148 : BT := .nd t144 [7,63,1986,233736,260492,860688,1721388] t147
def b152 : List Row := rowsPacked 23 (limbs64 [0xdb608eb0d4150267,0x35054099d3efb905,0x7aebee4476d823ac,0xddb608eb0d415026,0xc35054099d3ed691,0x67aebee4d76d823a,0x79db608eb0d41502,0xac35054099ebafb9,0x2677dd765f76d823,0x981db608eb0d4150,0x3ac35054099ec902,0x277aebee6176d82,0xf985db608eb0d415,0xb0d4150267b6bee6,0x99ebafb98ddb608e,0x6476d823ac350540,0xeb0d4150267aebee,0x99ebafb995db608,0xa6876d823ac35054,0x8eb0d4150267a4b5,0x4099e92d69a5db60,0x5a6b76d823ac3505,0x8eb0d4150077a4b,0x5054299e779bddb6,0x78027776d823ac3,0x641a4c84f89c4812,0x608eb0d4150267ca,0x54099e92d6a11db,0xebee61775823ac35,0xe608eb0d4150267a,0x5054099ebaa5985d,0xaebee61781823ac3,0xe4608eb0d4150377,0x4ceb2a1b25f87b9,0x530be0c11d61a82a,0x3ecd])
def b153 : List Row := rowsPacked 22 (limbs64 [0x1608eb0d4150267,0x35054099ebafb986,0x7b2409db689833ac,0xda360ceb0d415026,0xc35054099ec90276,0x67b240a6176d833a,0x6da2610eb0d41502,0xac35054099df75d7,0x267aebee6176d843,0x76da2618eb0d4150,0x3ac35054119ebafb,0xa25dae871db68988,0x49893ac3505419de,0x673246a30276da26,0x93ac3505415debb2,0x409ca8e985db6498,0x9d61a82a06ef5092,0xba44073b6d1328c4,0x89893ac3505411de,0x793245cd6476da66,0xda2624eb0d415076,0xea3262ed741c0c76,0x3127586a0a83bbf0,0x5173585f6f73b6d1,0xd4150577b3596bb,0x35927576da2624eb,0x6a0a83b3ad92e917,0xa0e063c8d1312758,0x541d9f875149976b,0x31ee689893ac350,0xcfc3e0ada4c1c09,0xedb6ec49d61a82a1,0xdf5464c5dae83818,0xc59d61a82a0eafc3,0xc3a6358240f003b6,0x943ac35054259f9d,0xec6e1207801db689,0xa8133d960cc84fb,0xb34cc2edb2c7586a,0x4cd1d61a82a04cef,0x575f6edb4])
def t149 : BT := .nd (blockTree b152) [7,63,1986,233736,860688,1729568,2066299] (blockTree b153)
def b154 : List Row := rowsPacked 22 (limbs64 [0xdb678eb0d4150757,0xcee1d91f61207801,0xb6cf1d61a82a08cf,0x4cf5d7d8e41d1c3,0x6edb52d11d61a82a,0x47586a0a82b3d75f,0xc41cc91813b6de34,0x688eb0d4150267e1,0x54099ebafb76dc0,0xebeddb705a23ac35,0x3688eb0d4150267a,0x50540d9ebafb76dc,0xaebedf076da23ac3,0xd11d61a82a04cff3,0xa8133d7604fc3b6,0xd813f2edb447586a,0x6d11d61a82a04cf5,0xa0a81b3d75f6fdbb,0x5d7dc02edb447586,0xa23ac35054099f9d,0x150367aebee3e76d,0x60e90ddb688eb0d4,0x47586a0a8133d75f,0xa04cf5d7dcaeedb4,0x112cbb6d11d61a82,0x447586a0a8133d76,0x2a0ccf5d83cb4edb,0x2172ebb6d11d61a8,0xa8133f0e20e64898,0x7dcc2edb447586a0,0xd11d61a82a04cf5d,0xa8133d75f7313b6,0xd7dcc8edb447586a,0x6d11d61a82a04cf5,0x575f7343b])
def b155 : List Row := rowsPacked 22 (limbs64 [0xe4688eb0d4150567,0xcf517f976ba0c7e1,0xcbc8d11d61a82a0c,0xbf0ea33b7f976bb2,0x6f83447586a0a82a,0x54215fe9f3c1591f,0x81e00805a23ac350,0x267e770ec8fb0a84,0x9661e688eb0d4150,0x3ac35054099ebb08,0x267aebeddb6b5a9,0xb985db6a4eb0d415,0x23ac35054099ebaf,0x502674fbeddb701b,0x8965db6c8eb0d41,0xb73ac35054099d3f,0x150267aebeddb701,0xafb76dc36dceb0d4,0xdb73ac350540d9eb,0xa06cfcaaec09f876,0x112cbb6db9d61a82,0xeb0d4150267e7576,0x99ebafb985db6dc,0xe6476db73ac35054,0xeb0d4150267aebe,0x4099df69f8addb70,0xee6176dc03ac3505,0xeb0d4150267aeb,0x54099ebafb98ddb7,0xbee6476dc03ac350,0x700eb0d4150267ae,0x54099e92d69a1db,0xebee6176dc33ac35,0x876ceb0d4150267a,0x292d6965f])
def t150 : BT := .nd (blockTree b154) [7,63,1986,233736,883348,1721376,2093055] (blockTree b155)
def t151 : BT := .nd t149 [7,63,1986,233736,877072,1721376,2066299] t150
def b156 : List Row := rowsPacked 22 (limbs64 [0x2876ceb0d4150267,0x35054099d3ed6966,0x7a4b5a59879f83ac,0x628878eb0d415026,0x350540d9e92d696,0xd68127ddb6091d3b,0x48f1d81a82a04cf,0x6a0a8133bf93eedb,0xf607f3b6d1304760,0xbb6c11d81a82a04c,0x86a0a8133d81fd30,0xcf5d7dbb6d130476,0xbb6c11da1a82a04,0x786a0a8133d75f73,0x4cefb4fbb6c123a7,0xedb048f9de1a82a0,0x7786a0a8133bed3e,0x4cf5d7dbb6d1304,0x730bb6c11de1a82a,0x47886a0a81b3d75f,0x99ebafb0bbb6d130,0xdb6091d3cc350540,0xf30d4150267aea7d,0x99dc69f76d82480,0xddb689823cc35054,0x8f30d4150267aeb8,0x4099ebae3985db60,0x9a6176d823e03505,0x1cfa0d4150277aeb,0x3774ac09db6091d4,0x6898241cfa0d4150,0x82a04eee68108ddb,0x14c2edb04839f41a,0xe68])
def b157 : List Row := rowsPacked 22 (limbs64 [0x8250cfa0d4150267,0x35054099ebae6985,0x7aeb99db609573e8,0x5db5fcfa0d415026,0x8350540d9ebae698,0x5d7305ddb689823e,0x44c11f41a82a0ccf,0xd085dae85c18f23,0xbb047d06a0a81b3f,0x54099ebae60bbb6d,0xb9a6176d823e8350,0x608fa0d4150267ae,0x54099ebae698ddb,0xeb9a6476d823e835,0xb608fa0d4150267a,0x5054119e92e69a1d,0xae83261791823e83,0x3e835054219d085d,0x6a1707031db68989,0x540d9e9f262ed90,0x4b99db689923e835,0x11f41a82a04cfc19,0xa8133d75ccedb80d,0x773f0edb447d06a0,0xd11f41a82a04cf5d,0xa8133d75cd2cbb6,0xd734c2edb447d06a,0x6e01f41a82a04cf5,0xa0a81b3d75cd30bb,0x49734b2fc3b67d06,0x8242c350540d9f73,0x4cf4f7185ddb689,0x730bb6c12161a82a,0x48686a0a8133d3dc,0xfb374c2edb0])
def t152 : BT := .nd (blockTree b156) [7,63,1986,233791,375775,860688,883348] (blockTree b157)
def b158 : List Row := rowsPacked 22 (limbs64 [0xa2609130d4150267,0x35054099ebafb76d,0x7aebee6176d8244c,0xd824a11d0d415036,0xa0a8133f3abafb76,0x9f7dbb6c12708e86,0x4a1a3a1a82a06ce,0x150267e4575f6fc3,0x69f8798250d1d0d4,0x94347435054099df,0x4150267aebee3860,0xf69f9858250d1d0d,0x95747435054099d,0xd41502677de69db6,0xdf69f76d825b11d0,0x76d7f47435054099,0xd4150267aebee61,0x9df79a7e1db6091d,0xe76d82474350540d,0xa82a04cfce7da7e1,0xd75f71c3b6c123a1,0xedb048e86a0a8133,0x1a82a04cf5d7dc7c,0x3d75f7253b6c123a,0x2edb048e86a0a813,0xa1a82a04cefb4fcc,0x33bed3f31bb6c123,0xd0edb048e86a0a81,0x3a1a82a04cefb4fc,0x133d773afc3c8c12,0x43cf23048e86a0a8,0x23a1a82a06cf5d96,0xe727df72cc3cc1])
def b159 : List Row := rowsPacked 22 (limbs64 [0xdb6891d0d4150267,0x35054099ebafb985,0x77de69f876dc0474,0x9db7011d0d415026,0x435054099df69f87,0x67aebee3876dc047,0x85db7011d0d41502,0x7435054099df69f9,0x2677be6a597e1db4,0x96df876d1d0d4150,0x474350540d9eb4f8,0xafce7ba7e59879db,0xd4b30f23a1a82a08,0x6a0a8133f3ab52b7,0xe6e734c2edb04908,0x3b6c12481a82a04c,0x6a0a8133b593f0f,0xcf4f71bb6d130494,0xc3b6c12501a82a04,0x406a0a8133d25acf,0x6cf496b450edb049,0x30bb6c12501a82a0,0xd4150267e753dc7,0x9e92d6879db60938,0xe6898250c3505409,0x30d4150267a7b8e1,0x99ebafb8e1a26094,0x1e7e18250c350540,0x430d4150267a4b5a,0x99dac9f8a21e609,0xe618798250c35054,0x9430d4150267a7b8,0x2bafb9863860])
def t153 : BT := .nd (blockTree b158) [7,63,1986,260492,883348,1721376,1735844] (blockTree b159)
def t154 : BT := .nd t152 [7,63,1986,250120,260492,860688,1721376] t153
def t155 : BT := .nd t151 [7,63,1986,233736,1721376,1760751,2066299] t154
def t156 : BT := .nd t148 [7,63,1986,233736,860688,1721376,1836659] t155
def t157 : BT := .nd t141 [7,63,1986,73728,860688,1721376,2066299] t156
def b160 : List Row := rowsPacked 23 (limbs64 [0x825cd570d4150267,0x350540d9df79a76d,0xea7b8e1e76d8255c,0x6c12ae1a82a04cfc,0xa0a81b3d75f71c3b,0xe3073b6c12d0ac86,0x82564350540d9e9e,0x6cf4f71839db689,0xd30bb6c12b21a82a,0x90d4150857a7b8c1,0xc240f07001db6895,0x50540d9f9dc3aa38,0x7183a1e76da25643,0xc12ce1a82a06cf4f,0x367e753dc6edb44,0x3879db609680d415,0x606a0a8133f3a9ee,0x4cefb4fbb6c12e6b,0xedb44c12d81a82a0,0xb606a0a8133d75f6,0x6cf5d7dcc2edb04,0x6edb44c12e41a82a,0x60d4150267e7575f,0x99e9ee376d825f97,0xdb689825d8350540,0x760d4150267a7b8d,0x99e9ee3985db609,0xddb689825f035054,0x97c0d4150857a7b8,0xefb315471801db60,0x35054119fbdc5e1,0x5d7d8e63876d825f,0x825f835054215f5b,0x87becc551c60076d,0x7e0d4150467ef723,0x6d75f6398e1db609,0xe76d7f0d4150367d,0x73a9ee39861])
def b161 : List Row := rowsPacked 22 (limbs64 [0xdb679820d4150267,0x35054099ebafb8e1,0x7a7b8ddb715a2608,0xdc9689820d415026,0x8350540d9e9ee376,0xc8a7b8e0176da260,0xb6d13041a82a04cf,0x6a0a8133d3dc707b,0xf4f71c3cedb44c10,0x3b6d13041a82a06c,0x4150267a7b981d11,0xa3028c5db689820d,0x6da260835054099e,0xd4150267aebee387,0xebafb8e5db689820,0x76da260835054099,0xd4150267aebee3e,0x9e9ee3929db68982,0xf76da26083505409,0x20d4150267a7b8e4,0xd9e9ee395ddb6898,0x1e791a2608350541,0xc39e2a4b74f0903a,0x2d13041a82a0eaf,0x91c3aa38c2a12004,0x79a260835054099f,0xd4150267a7b8e598,0xdf69f879db6c9820,0x76db260835054099,0xd4150267aebee38,0x9e9ee376dc56dd82,0xe76db76083505409,0x20d4150267a7b8e1,0x2bafb8e1db6dd8])
def t158 : BT := .nd (blockTree b160) [7,63,1986,852496,1721376,1863415,2066299] (blockTree b161)
def b162 : List Row := rowsPacked 22 (limbs64 [0xdb725820d4150267,0x350540d9e9ee3985,0x8a4b5a017e1db608,0xedb041a82a04cfc,0xa0a81b3d25ad0f3f,0x5d7dc56fc3b6c106,0xdb608350540d9f91,0x6cfc8a4b5a13805,0x730c02edb041a82a,0x20d4150267e753dc,0x99e9ee39861476d8,0x61855db608350540,0x820d4150367a7b8e,0x3f3a9ee39861676d,0x10f3b6c106a0a813,0x41a82a06ced64fc5,0xe73ed3f15c3cedb0,0x1e76d820d4150367,0xa81b3f3a92d696e,0xf71cc30f3b6c106a,0xb608350540d9f9d4,0x6cfcea7b8e63879d,0x3243cedb041a82a0,0xd4150367e753dc7,0x3a92d69a21e76d82,0xf3b6c106a0a81b3f,0x540d9f9d496b4d30,0x27e86879db608350,0xb041a82a04cfce6b,0x8133d3dcd30c44ed,0x4cc3143b6c106a0a,0xdb041a82a04ce9f7,0xa8133d75f71c456e,0x7dc7d15bb6c106a0,0x15d])
def b163 : List Row := rowsPacked 22 (limbs64 [0x2b76d820d4150267,0x35054099df69f98e,0x7a8c0a618c5db608,0x63876d820d415026,0x835054099ebafb98,0x67aebee638e1db60,0x923876d820d41502,0x835054099ebafb9,0x267a4b5a688e1db6,0x9863976d820d4150,0x60835054099ebafb,0x267aebee618f9db,0x39864a76d820d415,0xb60835054099e9ee,0x50267a7b8e6195dd,0x49879f8791820d41,0xe460835054099d9b,0x150467a4cb228879,0x74f9861e791820d4,0x20d41505579f2a4b,0xb90d6a4b22017e18,0x3f0c106a0a8233f2,0xabf3b91496b4b30f,0x9109c02c106a0a82,0x54155f95c86b525,0x51c6009860160835,0x41a82a06cfcee1d,0x7e727dad2cc510f3,0xe59879820d415046,0x50367e772292d696,0xe398659879820d41,0xc486a0a8333f3a9e,0x3c6a230643cedb44,0x121a82a0ccf512dd,0x62ed74191c3b6d13,0x70f7d2])
def t159 : BT := .nd (blockTree b162) [7,63,1986,860688,1721376,1836659,2066299] (blockTree b163)
def t160 : BT := .nd t158 [7,63,1986,860688,1283435,1721376] t159
def b164 : List Row := rowsPacked 23 (limbs64 [0xc9701a20d4150267,0x35054099e9ee376d,0x7a7b8e1e76dc0688,0x1db701a20d415026,0x835054099ebafb8e,0x67a7ba61e7e1db68,0xa1f876da20d41502,0x8835054099e9ee98,0x657aec0a387e1db6,0x20176da20d4150,0x50367aa38c4e1f0e,0xf09661e76da20d41,0xd106a0a8133f3a9e,0x6cf4f71cc30f3b6,0x31f470edb441a82a,0x20d4150367aebec5,0xeb6bafb90e3876da,0x1c3b6d106a0a8133,0x1a82a04cf5d844b3,0xbd75f730c70edb44,0x11f3b6d106a0a83a,0x7e770ec8fb1509c0,0x25776da20d415055,0xa8423f3b87547180,0xc040100402d106a0,0xa832b8803a1c0b04,0x870012cc3cd106a0,0xa0a8133f3a9ef013,0x4f71cc2edb92e006,0xf0edb801a82a04cf,0x6a0a8133d25ad0f3,0xed64fc510f3b6e00,0xc3cedb801a82a04c,0x6a0a8133d3dc730,0xcf5d7dcc31c3b6e0,0xcc3cfc3b61a82a04,0x525ad2])
def b165 : List Row := rowsPacked 22 (limbs64 [0x287e1db0d4150267,0x35054099e92d7966,0x7a4b5a598e1f876c,0x628879db0d415026,0xc350540d9dac9f96,0xcea4b6e5b9661e76,0xb30f3b61a82a06cf,0x150657e753dc730c,0x96b80259879f80d4,0xd4150557ed73b734,0xd494f002598a21e0,0x30f06a0a822bf39a,0x8afce6b525a52dcb,0x69cc32cc3c1a82a0,0x6c0a823bf39bf4e,0x6df6edb04758d821,0xd81b02a06cf0371b,0x771d3c2eedb04400,0x9433ac6c0d815026,0x36054099df75d60,0x677dd75db608eb1b,0x75823ac6c0d81502,0xb036054099df75d7,0x2677dd75db610eb1,0x76da23ac6c0d8150,0x1b036054099ebafb,0x2677dd75db700eb,0xd76d823b46c0d815,0xa1b0360540d9df75,0x4cf5d73039db608f,0xedb04838d81b02a0,0x3606c0a8133beea2,0x6cefba8bb6c1210,0xaedb048e8d81b02a,0xfabeeb])
def t161 : BT := .nd (blockTree b164) [7,63,1986,1721376,1735844,1824040,2064052] (blockTree b165)
def b166 : List Row := rowsPacked 22 (limbs64 [0xdb6086c0d8150267,0x360540d9df75d8e1,0xd6d85ddb608eb1d4,0x48e9d61b02a04cf5,0xc0a8133bee58edb0,0xfbaebb6d13047586,0xb6c11d61b02a04ce,0x6e0a8133d75f730b,0xe9d7db04a19d6360,0xb04758d81b82a04c,0x6e0a8133a75f6ed,0xcf5d7dbbcc11d636,0xdb0c758d81b82a04,0x606e0a8133d75f6e,0x4cefb4ebb6d11d63,0xedb80758d81b82a0,0x3606e0a8133a75f6,0x6cefb4ebb6c123a,0xb0f3b6c10d81b82a,0xc0dc150267e738d3,0x99ebafb8e1db6086,0xdb608eb1b8370540,0xeb0dc150267aebed,0x99df72c76d82474,0xddb689823ac37054,0x8eb0dc1502674e3e,0x4099d3afb985db60,0x75db608eb1b03805,0x746c0e01502674ed,0x54099df69d76d824,0xa7ddb6091d3ac380,0x1b0420e41504777d,0x4e3523eddb608eb,0x2])
def b167 : List Row := rowsPacked 22 (limbs64 [0x433ac6c0e4150267,0x39054099df75d609,0x77dd75db608eb1b0,0x1823ac6c0e415026,0x39054099df75d78,0x67aea91db624eb1b,0x6da23ac6c0e41502,0xb039054099df75d7,0x267aebeddb700eb1,0x76d823bc6c0e4150,0x1b039054099df75d,0x267aeb99db608fa,0x176d8241c6c0e415,0x91b039054099df75,0x502677dd45db6090,0x9a76d824746c0e41,0x821b0390540d9df7,0x4cfe571d3e1e76d,0xb1c3b6c10d81c82a,0x6380720a8133beeb,0xa04cefbaebb6c11d,0x3eedb048e9d61c82,0x4758720a8133bed,0x2a04cf5d7dbb6d13,0xebb30bb6c11d61c8,0x1d6360740a8133be,0x2a06cefbaebb6c1,0x741cedb44758d81d,0x8eb0e81503677dd,0x133beeba1776da26,0xbb6c11d6360760a8,0x8d81e02a06ee9dae,0xa2ba7dbb6c11d63e,0x2])
def t162 : BT := .nd (blockTree b166) [7,63,2002,30852,65536,860688,1721376] (blockTree b167)
def t163 : BT := .nd t161 [7,63,1990,30852,860688,1721376,1824040] t162
def t164 : BT := .nd t160 [7,63,1986,879252,1721376,1863415] t163
def b168 : List Row := rowsPacked 23 (limbs64 [0x73ac6c0f0150277,0x150267a8d75db609,0x95d609433ac6c0f0,0x8eb1b03c0540ddee,0x33bedc75d76d9260,0xb6c11d6360780a81,0xd81e02a04eebaaeb,0xec260bdcedb04758,0xb04758d81e02a06e,0x4119d6c975d4eaed,0x75db620eb1b03c05,0x3c054099ea2b32ed,0x75d575db688eb1b0,0xdc03ac6c0f015026,0x3c054119d755d76,0xba2ed75db608f31b,0xfa1b03c054099d84,0x1502675d575db608,0xf5176d8241c6c0f0,0x90a1b03c054099d2,0x1502674bd45db60,0x755d76d824746c0f,0x6d821b03c054159d,0x3f9584bc2dd3e1e7,0xedb04360780a813,0x61e02a08ce5daec7,0x59176baedb04758e,0x8e9d61e02a04cf51,0xa8133976baedb04,0xaaebb6d130475878,0x6c11d61e02a04ceb,0xa0a8133aeabb30bb,0xbaaebb6c11d63607,0x4758d81f02a04ce,0x7c0a8233976baedb,0x9da7c3cedb04360,0x7976])
def b169 : List Row := rowsPacked 22 (limbs64 [0xeb1b04a108150377,0x6ef84813eddb608,0x6c11d6360a82102a,0x20540dde04e37dbb,0xfb76d823ac6c1844,0x360840a82bbc09c6,0x5b8c46edb04400fa,0xb04205409df39977,0xf090b609433ac7d1,0x3ac7d1b0420540dd,0x81bbe1206fb76d82,0x2304758fa360840a,0x8150577c22ad22f,0x39ee608eb1f46c1,0x40a813be6b110b99,0x4af7b04758fa3608,0xfa360840a81bbe11,0x781e11f6edb44758,0xeb1f46c10815027,0x815037781beddb70,0x99db608fa1f46c10,0xd82102a08ef8475b,0xafb073b6c120e3e8,0xa360840a81bbe1a0,0xc23bdc6edb04858f,0x1d1f46c108150377,0x8ef7881beddb609,0x6c12443e8d82102a,0xa823bde606fb073b,0xf3b6c10fa360840,0x2a06ef84693adc7,0xdc70edb043e8d821,0xb04205409df09037,0xdd2e376d82260801,0x608801b04205409d,0x540dddd2e376d92,0xa7b9db608801b042,0x60840a80bbd6584b,0xb73abb6c11003])
def t165 : BT := .nd (blockTree b168) [7,63,2034,30852,233736,860688,1721376] (blockTree b169)
def b170 : List Row := rowsPacked 22 (limbs64 [0xeb2606c108150377,0x14cf0271beddb608,0xedb044c0d82102a,0xf74b4990e31b0900,0x60840a80bbf0f394,0x9de16edb04759903,0xdb608e71b0420540,0x4205405dddc5d9d5,0xf0b6094341ceb1b0,0x20e758d82102a02e,0x10815017785bb6c1,0xbda1e4609073ac6c,0x4839d6360840a80b,0x4205405de04f730,0xee9d7bd8241ceb1b,0x120e758d82102a04,0x102a02ef89813b6d,0x85bb6e020e758d82,0x223ac6c108150177,0x840a80bba75db609,0xd84edb049e1d6360,0x50ceb1b04205409d,0x5405ddc70264982,0x47b98250ceb1b042,0x6758d82102a04ef6,0xa06ee5b2eceac128,0xb6c12a0758d82102,0x420540dde04e37db,0x6fb76d92608eb1b0,0x6360840a813bc09c,0xbbac552f2324c11d,0x24c11d6360840a81,0x150177814c846f73,0x5ef649823ac6c108,0x1d6360840a813ba9,0x40df6edb4cc1])
def b171 : List Row := rowsPacked 22 (limbs64 [0x823ac6c108150277,0x15027771bee75759,0x9ee76d823ac6c108,0xc6c108150177612e,0x813b9763176d823a,0xebb6c11d6360840a,0x60840a813b980af2,0x96cbb3abb6c11d63,0xc11d6360840a80bb,0x4205409dcbb3cbb6,0xc5d9eddb608eb1b0,0x8eb1b04205409ddd,0x401dcb6579f5db60,0x5db608eb1b04205,0x23ac6c108150277a,0x501772faa6757918,0xf87b9823ac6c1081,0xd6360840a813be69,0xbbb093f0f3dcc11,0xbdcc11d6360840a8,0x1b04205405dd7b2c,0x4eeb79d5ee608eb,0xaf7b04758d82102a,0x82102a06ce5f2c4e,0xb955ad0edb06758d,0x893ac6c108150377,0x8ef64a7d75db649,0x6d1324758d82102a,0xa823bc09c6fb1abb,0xedb80c91d6360840,0x2a06ef128138df6,0xdbb6d3344758d821,0xb0420540ddf13037,0xd84ba7b9db688eb1,0x1d6360840a81bbd8,0xc496cbb3abb6d1])
def t166 : BT := .nd (blockTree b170) [7,63,2047,30852,233736,860688,1234989,1721376] (blockTree b171)
def t167 : BT := .nd t165 [7,63,2047,30852,65792,860688,862162,1721376] t166
def b172 : List Row := rowsPacked 22 (limbs64 [0xc03ac6c108150277,0x1504772d9767576d,0xa597b9db3ac6c108,0x20540dde8f4059d1,0xe676d92608fa1b04,0x360840a80bbd51ea,0x9dd74f73b6c11f4,0x5db608fa1b042054,0x4205405dcc4e69d,0xef0b76d82475071b,0x9304838d82102a08,0xbbd72055111bb6c,0xb5cc120e360840a8,0x1b04205405dd2eed,0x6ef567b9db60907,0xcedb04838d82102a,0x205409dd369d1ac3,0xb8e1db609071b04,0x71b04205405dead,0x2a0ace979d5db609,0xf7304838d8210,0x20540ddf35207dc7,0xe376d926090b1b04,0x360840a80bbd71dc,0x9dd74f73b6c1216,0x5db6090b1b042054,0x4205411dcc45b9d,0xeae3879db649821b,0x6c108150477a3b09,0x6813ee3876d92608,0x21b04205411df431,0xd12a8c2879ee76d8,0x6086c108150177a3,0xa80bbaf2247b9db,0x51c3dcedb0436084,0xd821b04205405dd7,0x9d8921e76])
def b173 : List Row := rowsPacked 22 (limbs64 [0xdb6086c108150177,0x840a8233976758e1,0xec21b43cf7304360,0x6368840a81b3e893,0x9dee556b43b6c11d,0x823ac7d1d4420540,0x420540ddec95d76d,0x62376d82474eb1f4,0x63e8840a82bba89f,0x7d8d446edb44c11d,0x1f44205409df0903,0x9e06fb985db608eb,0xb688eb1f44205415,0x13bf0ef26085e11d,0xb048ea0e758840a8,0x8840a81bba5616ed,0xec46edb44c120e75,0x1ceb1081501774e3,0xa81bbc0a6176d824,0xedb44c9304758840,0x1081504778138df6,0x6bee6176d92608eb,0xac4205409de04e33,0xe06fb76da6689823,0x689823ac4205415d,0x66b2afd7ac07b9db,0x44c11d62102a04ef,0x2a0aee5b2eceaedb,0x3f0f73b6c11d6210,0x50277a250680b2a1,0x617b9db608eb1081,0xeb108150277612ea,0x72d97675985db608,0xda2648eb10815086,0x17c9f84bec480076,0xc4a10c150367e1b2,0x33fc2bafb76da23a,0xb6c1130360860a81,0x14f71b])
def t168 : BT := .nd (blockTree b172) [7,63,2047,30852,860688,1721376,1824040,2095165] (blockTree b173)
def b174 : List Row := rowsPacked 22 (limbs64 [0xdb688eb10c150467,0x367f9fb5f65d9d5,0xd76da241ceb11c15,0x58900a8133f84bb5,0x6ce59a4bb6c120e7,0xc1286758d82502a0,0x128150367f83eeba,0xc1f75d76d823ac6c,0x11d6360940a8133f,0x502a06cf5d7dbe0c,0x575f6edb2c758d82,0x3ac6c128150367f8,0x8133fc1f75d76da2,0xebb6e01d6360940a,0xd0d82502a06cefba,0x567f839b00edb047,0x879db6086c128150,0xa06cff0e7715c74f,0xf71c3b6c10d82502,0xeb128150267f8575,0xd9df69f76d82474,0x5db689823ac4a054,0x62502a04cff07dd7,0x2bbeebb30bb6c11d,0x1eedb44758940a83,0x81b3f0fe17fb23ec,0xebb6c11d6360960a,0xb04b0540d9fe0fba,0xff073575db608fa1,0xb04758d82602a06c,0xc150467f8275f6ed,0x9ee376d822606c13,0x6c150150267eeef2,0x99ebafb7cd823ac,0x5db609071b054054,0x7dd4])
def b175 : List Row := rowsPacked 22 (limbs64 [0x824746c150150267,0x58054099ebafb76d,0x72cd258250d073ac,0xd8241ceb16015026,0xc58054099cb34976,0x676b16675609433a,0xd5db608eb1601502,0xb059054099dac599,0x377a7b8ddb608981,0x608eb1b064184150,0x82a06cf0271beddb,0x8c2eedb04400d830,0xac6c184150267a7b,0x54099ebafb609433,0xbeddb608eb1b0610,0x3ac6c184150267ae,0x54099ebafb76d9a,0xebeddb688eb1b061,0x3ac6c184150267a,0x1054099ebafb76dc,0xaeb99db608fa1b06,0x8241c6c184150267,0x61054099df75176d,0x7aebeddb609131b0,0xd8245c6c18415026,0x61054099df75176,0x67aebeddb6091d1b,0x79db6086c1841503,0xc20a8133f3a9ee38,0xf5d7dc70edb04360,0xb048e9d63082a04c,0x8c20a8133bed3eed,0x15d7dbb6d130475])
def t169 : BT := .nd (blockTree b174) [7,63,10178,30852,241928,860688,1721376] (blockTree b175)
def t170 : BT := .nd t168 [7,63,4096,233736,235466,883348,1721376] t169
def t171 : BT := .nd t167 [7,63,2047,30852,233736,1236463,1721376,1722338] t170
def t172 : BT := .nd t164 [7,63,2018,30852,65536,860688,1721376] t171
def b176 : List Row := rowsPacked 23 (limbs64 [0x823ac6c188150267,0x63054099df75d76d,0x760d75db608eb1b0,0xd823ac6c19c15036,0xe0a8233fc1f75d76,0x5ba7c3cedb04360c,0x758d00a8133fc39c,0x4ce5daebb6c120e,0xaedb80839d63402a,0x4758d00a8133976b,0xa04cefb2eceaedb0,0xbb3abb6e01d63402,0xe758d40a8133bec,0x2a04ce5daebb6c12,0xcbb3abb6c11d6350,0xb04838d40a8133be,0x2a04cf517dc70ed,0x75f73ac70edb0435,0xdb44758d60a81339,0x602a04cefb2eceae,0xd3dc6edb044c0d83,0xc11303a8d80a8233,0x813bf0e365bac3b6,0xabacc11d63a8d80a,0xe8d80a813bbedcd3,0xb8e16f7304758fc3,0xc11303e8d80a8233,0x813bf0e1e847a3b6,0xdb04859d63e8d80a,0xe8d80a813be1216e,0xe12e137bb6c11d63,0xc11d63e8d80a81b3,0x5409dfecfbaebca,0x476d8241cfa1f46c,0x71f46c054119f0d6,0x22f1071bedee6090])
def b177 : List Row := rowsPacked 22 (limbs64 [0xee6087d1b0150567,0xef3087b9984e3879,0x120e758fc3602a02,0xe1b01502777dbb6c,0x61305ee76d823ac7,0x823ac7e1b0150277,0x1502772e96e7576d,0xddb6089e260801b0,0x801b015026774b8,0x4099e9ee36094326,0x8ddb608982006c05,0x60801b0150267a7b,0x54099e9ee3805822,0xb8ddb688982006c0,0x260801b0150267a7,0x54099e9ee376dc0,0x196e75609432006c,0x2540801b01502677,0xc054099e9ee376d8,0x87b8e75759822006,0xdb608801b0150267,0x6c054099dc65b949,0x77196e7576d82200,0xddb608801b015026,0x6c054099dc65b9e,0x677196e758058220,0xd5db688801b01502,0x6c054099dc65b9,0x4677196e7576dc02,0x76d82268831b0150,0x150267d3e9a9ee3,0xc65b9d5db608831b,0x89b2106c054099d,0x71d3ddb6])
def t173 : BT := .nd (blockTree b176) [7,63,30852,32710,262094,860688,1722338] (blockTree b177)
def b178 : List Row := rowsPacked 22 (limbs64 [0x82260871b0150467,0x467e1c6cb75476d,0x19d5db608871b015,0xb0150267e1d3dd37,0xe9ee376d82260891,0x76d822246c054099,0x1b01503677196e75,0x3dc60e76d822608d,0x920e468d80a8133d,0x602a04cefbae3b6c,0x96e9eedb24c111a3,0xedb04468d80a8133,0x3602a04cee32dcea,0x3972b4eda0e7591c,0x6c11304c0d80a823,0xa81bbf0e1e8474bb,0xedb047593c4c0d80,0x1b01509678138df6,0xd8480076d8227898,0xcfc374b499154718,0xdb04581303602a04,0xc0d80a8233d3dc6e,0xe1e847a3b6c116c4,0x1824c0d80a8133f0,0x2a04cf5d7dbb6c1,0x75f6c12867593036,0x11d64c0d80a8133d,0x602a04cf5d7dbb6c,0xd75f700b04759303,0xd11d64c0d80a8133,0x3602a04cf5d7dbb6,0x3d75f6edb8075930,0x6c11f44c0d80a813,0x3602a04cf5d733b,0x54604edb048393])
def b179 : List Row := rowsPacked 22 (limbs64 [0x8250c981b0150357,0x3602a08cf5471801,0x453dc6edb04a1930,0x51303602a06cfcee,0x267a7b8c2eedb04a,0x76d82608981b0150,0x2606c054159e9ee3,0x365baa03ddb62582,0x44c0d80a8233f0e,0x3f0e1e8474bb6c93,0x6d13044c0d80a813,0x3602a04cf4f71bb,0x33d75f6edb5cc113,0xb6e03044c0d80a81,0x303602a0caf4f71b,0x470ea8e3003b6c11,0x11303602a08cfcee,0xfcee453dc6edbb6c,0x3b6c11303602a0ec,0xba5ce5ba78c41ef2,0x608981b0150367e1,0x8233f0dc7597b9db,0x1bf0edb044c0d80a,0xd80a8233f3b914f7,0xe3a7c02edb044c0,0x44c0d80a82b3f3b9,0xd521ee771c1aedb0,0x608981b0150267e1,0x54099e9ee3879db,0xebee3876d822606c,0xb608981b0150567a,0xfc3aa43d08e9949d,0xbb6c11303602a04c,0xd80a8233d3dc72b,0x914f71cb2edb044c,0x44c0d80a8133f3b,0x14f71cc2edb])
def t174 : BT := .nd (blockTree b178) [7,63,30852,67522,260492,860688,1721376] (blockTree b179)
def t175 : BT := .nd t173 [7,63,30852,65552,860688,1721376,2095165] t174
def b180 : List Row := rowsPacked 23 (limbs64 [0xdb608981b0150667,0x871b7496ea80fa1d,0x91822606c0540d5f,0xd80a81abf0ea8847,0x7e1c85c6f73044c0,0x201608981b015055,0xa822bf2387547180,0xba5c706b044c0d80,0x1303602a0cafc38d,0xe1d51c614003b6d1,0xe01303602a0aafce,0x57e470ea8e3003b6,0x525976c981b01504,0x6c054099f9ce3a7b,0x7aebeddb608eb268,0xd823ac9b1b015026,0xc6c0540d9df75d76,0xe6b208ddb608fa26,0xb6c11363602a0eae,0xcfc8e1d51c618003,0x8a527c6c054159f,0x3fabb7b771d3ddb6,0x6d114a4f8d80a823,0xa8133fbfd6e3a7bb,0x2dceaedb044f8d80,0xd113e3602a04cee3,0xa8133b8cb73abb6,0xbaebb6c11d6528d8,0x47594a3602a04cef,0x80a81b3beebaedb4,0x4f71bb6c1158538d,0x8229c6c0540d9fbb,0x8afbd7196e7576d,0xfca3b6c11583602a,0x80d80a8133f0fbb4,0x4cee32dceaedb045,0xc12865e9743602a0,0x53dc6])
def b181 : List Row := rowsPacked 22 (limbs64 [0x8250cba1b0150267,0x6c054099dc65b9d5,0x77196e7576d822e8,0x9433acbd1b015026,0x46c0540d9ebafb60,0xeaaebeddb608eb2f,0xd6659903602a02ef,0xb015026785bb6c11,0xcbb5d609433acc81,0x608eb3206c054099,0x1b01502672ed75db,0x9df75d76da23acc8,0xb6a4eb3206c05409,0x81b0150267aebedd,0xd9cbb5d76dc03acc,0xdb608fa3206c0540,0x3602a04cfd42ed75,0x3976baedb048e990,0xedb04640d80a813,0x23602a04ce5daec7,0x33976baedb047599,0xb6c11d6650d80a81,0x9a3602a06ce5daeb,0x7f8176baedb04759,0xd823accf1b015026,0xc6c0540d9cbb5d76,0xc82ed75db6091d33,0x4839a43602a04cf,0xd80a8133976baedb,0xe5daebb6e020e690,0xb04759a83602a06c,0x150267f8176baed,0xbb5d76dc03acd41b])
def t176 : BT := .nd (blockTree b180) [7,63,30852,102664,104394,860688,1721376] (blockTree b181)
def b182 : List Row := rowsPacked 22 (limbs64 [0xdb608d71b0150267,0x6c054099df65d9d5,0x72ed75db608eb370,0xd82394e11b015026,0x46c054099cbb5d76,0x677d9767576d8238,0x6d823ace51b01502,0x9c6c054099cbb5d7,0x2672ed75db609073,0x9d58250ce71b0150,0x39c6c0540d9df65d,0xcf10773ee7575982,0xabb6c11ce3602a04,0x38d80a8133becbb3,0x4cefb2ecf6edb047,0x3abb6d11ce3602a0,0x738d80a8133becbb,0x4cefb2eceaedb80,0xd3abb6c11d03602a,0x4748d80a8133dc9d,0xa04ce5d774eaedb0,0xbaedb04831d43602,0x4750d80a8133976,0x2a04eefb2eceaedb,0x4eaeb3047d1d6360,0x1d63602a04cefb77,0x8133976baedb0483,0xd2869aa0e758d80a,0x39d63602a04ce5ca,0xa8133972b4eda6a8,0xaeb04a1a0e758d80,0x839d63602a04ce5d,0x176bad1286])
def b183 : List Row := rowsPacked 22 (limbs64 [0x4441ceb1b0150267,0x6c054099cbb5d609,0x7883ed82519073ac,0xd7f41ceb1b015026,0xc6c05405dcbb5d76,0xcefb76d94609073a,0xb304839d63602a04,0x58d80a8133c41f6e,0x4ce5daebb4c120e7,0xedb04839d63602a0,0x758d80a813b976ba,0x3a752f37bb6c120e,0xac120e758d80a813,0x63602a04ce5daebb,0x33976baef304839d,0xc0c120e758d80a81,0xd63602a06ce5daeb,0x7d3176baf2b04839,0x58241ceb1b015026,0xc6c0540d9cbb5d7a,0xf32ed75f0609073a,0x4839d63602a04cf,0xd80a8133976baf9b,0xe5daec02c120e758,0xb04839d63602a06c,0x150367d3976bb04,0xc90276d8341ceb1b,0xe758d80a8133f52,0x2a04ce5daebb6c22,0x6baedb0c839d6360,0xa0e758d80a813397,0x2a06ee97b23b6c3,0x73b6c9312839d636,0x2a1024])
def t177 : BT := .nd (blockTree b182) [7,63,30852,233736,235466,375775,1236463] (blockTree b183)
def t178 : BT := .nd t176 [7,63,30852,196608,198594,860688,1721376] t177
def t179 : BT := .nd t175 [7,63,30852,67522,860688,1721376,2095165] t178
def b184 : List Row := rowsPacked 23 (limbs64 [0x9641ceb1b0150267,0x6c054099cbb5d76d,0x72ed75db661073ac,0xd9a41ceb1b015026,0xc6c054099cbb5d76,0x672ed75db689073a,0x6da941ceb1b01503,0xd80a8133faabafb7,0xe5daebb6dba0e758,0xb80839d63602a04c,0x8d80a8133976baed,0xce5daebb6e1a0e75,0xdbb6839d63602a04,0x58d80a8133972b4f,0x4ce5daebb6c12107,0xedb04849d63602a0,0x758d80a8133976ba,0x4ee5daebb6c1214,0x6c9304859d63602a,0x63602a04eee3813b,0x5b2eceaedb04859d,0x48b9d63602a04ce,0xd80a8133976baedb,0xef72e4eaa1a6a758,0xbb69a9d63602a04c,0x8d80a8133bdcb93a,0xcf5d7db04a828675,0x8b04a19d63602a04,0x58d80a8133a5cbb1,0x4cefb2eceac12867,0x3db04a19d63602a0,0x758d80a8133becbb,0x4cefb2ecead1286,0xb3ab80a19d63602a,0x3ecb])
def b185 : List Row := rowsPacked 22 (limbs64 [0x82518eb1b0150367,0xa81bbc41ccfb9d5,0x6edb04a9aa0758d8,0xb1b01502678138df,0x99ebafb76d82540e,0xdb689503ac6c0540,0xeb1b0150267aebed,0x99ebafb76dc0540,0x5db609513ac6c054,0x8eb1b01502677dd7,0x4099d755d76d8254,0xeddb609563ac6c05,0x58eb1b0150367aeb,0x133f2abafb76da25,0xbb6c12c2758d80a8,0x1d63602a04cf5d7d,0x8133976baedb04b5,0xebb6c12e0758d80a,0xf9d63602a04ce5da,0xa813bbecbb3abb6b,0x3abacc4b04758d80,0x758d80a813bbedcd,0xbc09f6f7328c9304,0x6c9304758d80a813,0x80a8133e52db37bb,0x5daebd2c9304758d,0x28c11d63602a06ee,0x5decac25d3dcedb,0x5db651823ac6c054,0x1d63602a04ce5d9d,0x813bbecbaedba0c1,0xabb0eb304758d80a,0x58d80a81b3bedcd3,0x220e67dceaeb3047])
def t180 : BT := .nd (blockTree b184) [7,63,30852,233736,375807,860688,2095165] (blockTree b185)
def b186 : List Row := rowsPacked 22 (limbs64 [0xd6608eb1b0150367,0xa81b3c41dcfb9ed,0x67dd02eb304758d8,0x23ac6c054119e20e,0xe1a822fa327575d8,0x761823ac6c0540dd,0x81b3bedcc5d9d5db,0x64eaec304758d80a,0xac6c054099f349f4,0x277ae97675769823,0x7b9db608eb1b0150,0x1b0150267612ea6f,0x9d2e5d8c5db608eb,0x576d823ac6c05409,0xb1b01502677d9764,0x99df65d949db608e,0x6676d823ac6c0540,0xeb1b01503677d976,0xbfc1f65d9b1db608,0xeedb04758d80a80b,0xc6c054099cbb3acd,0x675d1767176d823a,0xc9db608eb1b01502,0xac6c054099df65d9,0x2674e9767376d823,0x9d1db608eb1b0150,0x3ac6c054099df65d,0x2677d9767576d82,0xd9eddb608eb1b015,0x23ac6c054099df65,0x502677d976757758,0x5d9d5de608eb1b01,0x823ac6c054099d4a,0x7d97675781])
def b187 : List Row := rowsPacked 22 (limbs64 [0xe4608eb1b0150277,0x1502772fdca769d5,0x2819d5e4608eb1b0,0x8eb1b01502672ea3,0x4099df65d9d5e560,0x767579d823ac6c05,0x8eb1b01502677d9,0x540d9df65d9d5e96,0x976757c1823ac6c0,0x1d63602a04cff37d,0x81339772b3abe6c1,0xeceb00b04758d80a,0x19d63602a04cefb2,0xa8133c0ae53abb6c,0x2eceaedb08758d80,0xc49d63602a06eefb,0x9e04e5474eaedb24,0xe649893ac6c05415,0x133f57827181491e,0xceaedb14758d80a8,0x1d63602a04cefb2e,0x8133becbb3abb6cb,0xeceaedb34758d80a,0x9d63602a04cefb2,0xa81b3becbb3abb6d,0x7dceaeb344758d80,0x3ac6c054099e20e6,0x2672ea5e3176da2,0xd9d5db688eb1b015,0x23ac6c054099df65,0x502677d9767b76da,0x5d9d5db6a4eb1b01,0xb73ac6c054099df6,0x7d9767576d])
def t181 : BT := .nd (blockTree b186) [7,63,30852,233736,860688,1721405,2095165] (blockTree b187)
def t182 : BT := .nd t180 [7,63,30852,233736,860688,1720352,2095165,2097088] t181
def b188 : List Row := rowsPacked 22 (limbs64 [0xdb700eb1b0150267,0x6c054099d2e5d8c5,0x77d9767576dc03ac,0xddb700eb1b015026,0xc6c054099df65d9e,0x677d9767576dc33a,0xd5fb76ceb1b01502,0xb06c054099dee5c9,0x2677f5ca7576d823,0x76d8241ced1b0150,0x3b46c054099cbb5d,0x2677da5ddb60908,0xd9d5db608ed1b015,0x73bc6c054099df65,0x502672ed75db6090,0x5d76d82424ef1b01,0x823bc6c054099cbb,0x1502677d9767576d,0xb5d76d8241cf31b0,0x90a3cc6c054099cb,0x1502672ed75db60,0xc65d9d5db608f31b,0x6d823e46c054099d,0xb0150277b93ba757,0x399db6498241cfa1,0x41cfa1b015037781,0xef287fd91ee76d82,0xdb04839f43602a04,0x602a04ce984bceae,0x975cd3ab04a19f43,0xc12a07d0d80a8133,0x3602a04cf5d733b6,0x4a5cd3abacc11f4])
def b189 : List Row := rowsPacked 22 (limbs64 [0xdb608fa1b0150267,0x6c0540d9cbaee9ed,0xd415ca75791823e8,0x6d11f43602a04cf5,0x80a8133b9b413abb,0x5d734eaedb807d0d,0xb6c11f63602a04ce,0xd80a8133becbb3ab,0xe5daebb6c120e7f0,0xb24c11fc3602a04c,0xd80a8133976baed,0xcefb2eceaedb047f,0xabb6c12043602a04,0x38d80a8133becb73,0x4ce5daebb6c121a8,0xedb0489a0e3602a0,0x838d80a8133976ba,0x4cefba8b24c1286,0xad7304a1a0e3602a,0x6838d80a8133976b,0xa04cf517dc70c128,0x2f3ab04a1a0e3602,0xa0838d80a8133bed,0x2a04cefba8bb6c12,0x6baedb04b620e360,0x304838d80a813b97,0x8133c09f6edb28c9,0x8bb6c9304838d80a,0x120e3602a0acefba,0x7188838df6f7324c,0x98241c6c054099f8,0x1502672ed75db6b,0xf75176db4609071b,0x1])
def t183 : BT := .nd (blockTree b188) [7,63,30852,233791,860688,1721376,2095165] (blockTree b189)
def b190 : List Row := rowsPacked 22 (limbs64 [0xd6609071b0150367,0xa8133c41c6fb9d5,0x17dc70edb04838d8,0x6c120e3602a04cf5,0x80a8133d45f71d3b,0x517dc86edb04838d,0xb6c120e3602a04cf,0xd80a8133bed2f3ab,0xefb4bcf6edb04838,0xbb6c120e3602a04c,0x8d80a8233bed2f3e,0x4b57dceaf730483,0x12838d80a81b3c42,0x99f6c72ab3b6c93,0x5db6899241c6c054,0x9071b01502677dd4,0x4099ea2fb76dc064,0x5ddb6b9a241c6c05,0x89071b01502677da,0x54099df75d8e1db6,0xa5e7576da241c6c0,0x6b9071b01502677d,0x54099d2efb76dc0,0xbc2e5976dae41c6c,0xb701071b01502674,0xc054099ea2fb8e1d,0x7da5e7576dc041c6,0x926090b1b0150267,0x6c054099dc74f76d,0x72db8e7576d8242c,0xd824450d1b015026,0x46c054099cbb5d76,0x7d9767576d8243])
def b191 : List Row := rowsPacked 22 (limbs64 [0xdb609131b0150267,0x6c054099df65d9d5,0x77d9767576d82468,0x5db6091b1b015026,0x6c054099df65d9d,0x677d9767576d8247,0xd58250d1d1b01502,0x746c054099df65d9,0x2677de69db609504,0x9d5d66091d1b0150,0x4746c054099df79a,0x2677d9767576d82,0xd9eddb6091d1b015,0x24746c054099df65,0x502677d9767576da,0x5d9d5db7011d1b01,0x824846c054099df6,0x1502672eb9a7576d,0xf9a9d5db609221b0,0xd824a06c0540d9d2,0xa04cfce7196e7576,0xb73ac3cc12863602,0x4a18d80a8133b8c,0x2a04ce5d7dceb1c3,0x5f6edb04b62a0360,0x2e0a80d80a8133d7,0x2a04cefba8bb6c1,0x3dc70f3b6c12a036,0xdb04a80d80a8133d,0x602a04cf5d7dc70e,0xd3dc6edb04b0ab23,0xedb04ac8d80a8133,0xe32dcea])
def t184 : BT := .nd (blockTree b190) [7,63,30852,250120,251850,860688,1721376] (blockTree b191)
def t185 : BT := .nd t183 [7,63,30852,235466,860688,1234989,1721376] t184
def t186 : BT := .nd t182 [7,63,30852,233736,1236463,1720352,2095165] t185
def t187 : BT := .nd t179 [7,63,30852,233736,235466,860816,1721376] t186
def t188 : BT := .nd t172 [7,63,18370,233736,860688,1721376,2066299] t187
def t189 : BT := .nd t157 [7,63,1986,555140,758024,860688,1721376] t188
def b192 : List Row := rowsPacked 23 (limbs64 [0xdb609611b0150267,0x6c054099e9ee3879,0x72ed75db609705b0,0x5db6096c1b015026,0x86c054099df65d9d,0x677196e7576d825d,0x91db649821b01502,0x86c054099ea2e38,0x5674bd463176d926,0x879ee649821b0150,0xa04cf3187b9984e3,0x2f18bb6d73043602,0x92c10d80a8133975,0x2a08cee32dceaedb,0x9c73ac36eb304360,0x43602a08cfce87b9,0x87b99c73ac3ceb30,0xeb3043602a04cfce,0xa8233c41f73ac70,0x32dceb00bb6c10d8,0x10d80a8233f3b90e,0xddca971ceb0cbb6c,0xbb6c10d80a8233c3,0xb3c3dcca971ceb0d,0xeb0ebb6c10d80a81,0x6c0540d9f9ce32dc,0xe7196e75879db608,0xcedb043602a06cfc,0x50267e738cb73dc3,0xe69d62276d821b01,0xdb6086c054099cb6,0x1502674bb8e75891,0x6e99d62876d821b0,0xddb6086c054099cb,0x1502672ebee758a,0xf65d8e23176d821b,0x1])
def b193 : List Row := rowsPacked 22 (limbs64 [0x3176d821b0150267,0x6c054099df6979d6,0x77da5e7b8c5db608,0x63676d821b015026,0x86c054099dcc5d9d,0x672ebee758e1db60,0xee3876d821b01502,0x86c054099cbafb9,0x2672ebee758e5db6,0x9d63a76d821b0150,0x6086c054099cbafb,0x2672ebee758f9db,0x39d64a76d821b015,0xb6086c054195cb6e,0xdc8e1dc5d25b949d,0xddb6086c054099f9,0x1504672db8e7595,0x4b719d61e791821b,0x821b0150567a7aa5,0x7b096ee39d61e7b9,0xb043602a0cafc38,0xee470ee2e92dceb0,0x30f3043602a06cfc,0x50267e738cb73acb,0x5b9d61e76da21b01,0xdb6886c054099dc6,0x1502677d976758e1,0x6e39d5db725c01b0,0x9db7006c054099cb,0x1502677196e7587,0xbafb9d63876dc01b,0x661e76c6c0540d9c,0x2a08afce7196e759,0xe5a69ceb2cc3c360,0x739b])
def t190 : BT := .nd (blockTree b192) [7,63,30852,860688,1721376,1861685,1863671] (blockTree b193)
def b194 : List Row := rowsPacked 22 (limbs64 [0xdb608eb1b4150267,0x6e054099e05729d5,0x72ed75db609073ac,0x5db608eb1b815026,0xc6f054099d405d9d,0x678125ddb609073a,0x6d8241ceb1c01502,0xac70054099cbb5d7,0x2777d9767576d823,0x609073ac7d1d4150,0x1d415027781235db,0x12367576d823ac7d,0x23ac7d1d41505678,0xfd18d19217237b98,0xb44839d63a82a06c,0x4150367db25ed0ed,0xbba09d5db688eb1d,0xe758ec0a8133f0e,0x2a04ce5daebb6c12,0xcbb3abb6c11d63b0,0x20e758f00a8133be,0x2a04ce5daebb6c1,0xecbb3abb6c11d63c,0x120e758fa0a8333b,0xc361220917dbb6d,0x6d11d63e82a0acff,0xf87107fb99f6f73b,0x76da23ac7d054119,0x4155e20e648c0a75,0x16fb7b9a23ac7d05,0x4002a04cfc3e0c9a,0x3d3dc6edb0458130,0x6d11d64c1000a813,0x4002a04cf5d7dbb,0x53dc6edb44c113])
def b195 : List Row := rowsPacked 22 (limbs64 [0xdb68898200150557,0x8133f3b875471801,0xdceaedb04581000a,0x39d64002a04cee32,0xa8133976baedb448,0x2eceaedb44759000,0xd13044002a04cefb,0xa8133b8cb73abb6,0x32dceb30bb6c1100,0xaedb444002a0aaee,0x267e770ee2e92dce,0x76da241ceb234150,0x2c098054099cbb5d,0x657aebeddb608eb,0x1801db608b026015,0x150267e772387547,0xafb76d82474eb260,0x9823ac98054099eb,0x150267aebeddb68,0xbafb985db608eb26,0x6da23ac98054195e,0x5f9dc3b23ec1e007,0x76da26089805415,0x2a0aafc8e1d51c60,0xd49643f0edb044c0,0x2260150557e5721a,0xb8754718026176d8,0x3b6d11300a8123f3,0x14a4f82a08ce2000,0xeadbb8e9eedb44c1,0xb6d13044f82a04cf,0x4a0a8133b8cb73ab,0xefbaebb6d1304759,0xb04839d65802a04c,0x176baed])
def t191 : BT := .nd (blockTree b194) [7,63,65536,67522,860688,1721376,2066299] (blockTree b195)
def t192 : BT := .nd t190 [7,63,30854,233736,235466,860688,1721376] t191
def b196 : List Row := rowsPacked 23 (limbs64 [0x8241ceb2d0150267,0xc8054099cbb5d76d,0x7aebeddb608eb340,0xd82474eb32015026,0xcc8054099cbb5d76,0x677dd75db689823a,0x85db608eb3201502,0xaccf054099cbb5d9,0x2672ed75db6091d3,0x76d8241ceb340150,0x3acd0054099cbb5d,0x2677d9767576d82,0xd985db608e538415,0xb608e1054099cbb5,0x502677d97675985d,0x5d985db608eb3941,0x8246ce7054099cbb,0x1502674f9767576d,0x65d9d5db6898239c,0x5db608e7054099df,0xc1503777d9767598,0xeddb6091d42d073a,0xe7582a06cf024ab,0x7d9176bac12868ea,0xd82475073ac15036,0x60a81b3ec8bb5d76,0x5daebb6e023a839d,0x4341ceb054099f64,0x1502672ed75a2609,0xb5d9858250d073ac,0x95741ceb054099cb,0xc1502672ed75db60,0xbb5d985db5fd073a,0x898241ceb054099c,0x2ed75db6])
def b197 : List Row := rowsPacked 22 (limbs64 [0xb7609073ac150267,0xeb0540d9cbb5d76d,0x22ed762b76d8241c,0x6c120e7582a04cfb,0x60a8133976bb30bb,0x5daecc6edb04839d,0xb6c120e7582a04ce,0xd60a8133976bb323,0xe59a4cd0edb04839,0xb44c4a0e7582a06c,0xc150367db25ec8ed,0x22fb76da2649073a,0x44839d60a8133c41,0x2a04ce977dbb6e03,0xe04fc3b6d120e758,0xb44839d60a8133a5,0x82a04ce97844b2ed,0x5df730bb6d120e75,0xdb80839d60a8133a,0x582a04ce5daecc2e,0xa5dad2cbf0eda0e7,0xedb048d9d60a8133,0x7582a04ce9f2ecea,0x3a7cbb3ab04a1a3a,0x6c12a08e9d60a813,0xa7582a04cefb4fbb,0xb3bed3f3abacc123,0x62edb048e9d60a81,0xeb054099f64fb2ec,0x74f9767576d82474,0xddb6091d3ac15026,0x4eb054099d3e5d9e,0x4f9767576dc047])
def t193 : BT := .nd (blockTree b196) [7,63,233736,235466,860688,1047452,1721376] (blockTree b197)
def b198 : List Row := rowsPacked 22 (limbs64 [0x61609433ac150267,0xeb054099df65d9d6,0x7aebeddb60957540,0xda2609503ac15026,0xeb054099ebafb76,0x67aebee6176d8254,0x6da2609563ac1503,0xd60a8133f3abafb7,0xefb2eceaedb04ab9,0xcc2edafe7582a04c,0x9d60a8133becbb3a,0xcefb2eceaedb44c0,0xabb6d03047582a04,0x11d60a81b3becbb3,0xe20e67dceaeb344c,0x76da2608eb054099,0x3ac1502672ea5e31,0x9df65d9d5db68982,0xb76da2608eb05409,0x23ac1502677d9767,0x99d3e5d9d5db6c98,0x7576db7608eb0540,0x823ac1503677d976,0x3c41ccfb9d661759,0xb15bb6c11d60a813,0x47582a04ce9f2ece,0x33a5cbb30c62edb0,0xeb30bb6c11d60a81,0x47582a04cefb2ec,0x133becbb3dcc2edb,0xceb31bb6c11d60a8,0xb047582a04cefb2e,0x3ecbb3acc8ed])
def b199 : List Row := rowsPacked 22 (limbs64 [0xdb689893ac150367,0xa81b3f0ebb729d5,0x57dbdcedb44c91d6,0x2648eb054119f876,0xe20e648c0a7576da,0x7b9a2648eb054115,0xc150267e0f0e4efb,0xf65d9d5db701a23a,0xe1db688eb054099d,0xac1502677d976757,0xdf65d9d65976da23,0x985db688eb054099,0x3ac1502677d97675,0x9df65d9d66176dc0,0x5965f876ceb05409,0x23e81502676b1667,0x99dcd729d5db6898,0x75985db608fa0540,0x1d41c1502672eb9a,0xd9cbb5d76dae609,0xe1e76d8247507054,0xa8382a04cfceaebe,0x33d75f71c3b6c123,0xb6d1324c120e0a81,0x48382a04cefba8b,0x133beea330bb6c93,0xbb6d7344c120e0a8,0x3048382a04ce5dae,0x8133beebb1c3b6d1,0xbceaedb44c120e0a,0x73048382a04cefb4,0xa8133976baedb64d,0x4bcc2edb5cc120e0,0xfb])
def t194 : BT := .nd (blockTree b198) [7,63,233736,860688,1721376,2082683,2095165] (blockTree b199)
def t195 : BT := .nd t193 [7,63,233736,375775,860688,883348,2095165] t194
def t196 : BT := .nd t192 [7,63,96388,233736,860688,1721376,2095165] t195
def b200 : List Row := rowsPacked 23 (limbs64 [0x6176d8241c150267,0x7054155df6979d6,0xb546040076da2649,0xdb048e82a04cfc5d,0xa81b3becbb3abf0e,0x4fceb0f3b6c123a0,0x6091d054099f9c5d,0x2677d976758e1db,0xd9d66176d8247415,0xb68982054099d3e5,0x502677196e75879d,0x5d9d63876da26081,0xf876d82054099df6,0x1502676b16675879,0x29f9d628879db608,0x61e76d820540d9cb,0xa04cfce7196e7598,0xf73acc31c3b6c102,0xd63e8d80c81b3975,0x99fecfbaebb6c11,0xddb609073ac6c064,0x8eb1b01902677da5,0xc099df65d9d5db60,0x75db609073ac6c06,0x8eb1b01b02672ed,0x78099df65d9d5db6,0xd75db609073ac6c0,0x608eb1b01e02672e,0x78099cbb5d76d92,0xd9767576d823ac6c,0x241ceb1b02402677,0xc090099e20fb76d8,0x9cbee7576d823ac6,0x823ac6d1b0420367,0x5b5dd0b76d])
def b201 : List Row := rowsPacked 22 (limbs64 [0x73ac751b0420277,0x420377c4c09db609,0x5db649823ac751b0,0xa3608404ef02460b,0x892eceaedb04758e,0x4761d63608406cf,0x420277eb5b616edb,0xddb609073e8eb1b0,0x8eb1b04202774ac2,0x7795409db649823e,0x6d823e8eb1b04201,0x58d821013bae9ee7,0xbb8bb3abb6c11f47,0xc1b04758d8210233,0x1bbdb5dcdb813b6,0xdb24c4b04758d821,0xb04202778138df6e,0x9767576d89608eb1,0x608eb1b04206672d,0xe0b6bb9750b771db,0x823ac6c10815dfcb,0xa2cd65027b9e476d,0x11d63608404eec25,0x6ef3e7dceaf23b6c,0x3abb6c11d6360840,0x108119e045b2ed0f,0x742e8976d823ac6c,0xac6c108115faf6d7,0x7f2f82150276d833,0xd92624eb1b042106,0x6c90a7d8c0380576,0xb2e9532186a44fa7,0xb1b4420457eae6b1,0xfcbe085c05db608e,0x608eb1f475108359,0x80bec4c210d80ddb,0xf471d5da6b6da562,0xc11d636094230133,0x3608c04cf5d7dbb6,0x176baedb04839d6])
def t197 : BT := .nd (blockTree b200) [7,2047,30852,30911,32710,233736,860688,1721376] (blockTree b201)
def b202 : List Row := rowsPacked 22 (limbs64 [0x8241ceb1b0490267,0x54148099df69776d,0x7aebeddb608eb1b0,0xd823ac6c1845c026,0xc6c170099ebafb76,0x672ed75db609073a,0xd5db608eb1b05c02,0x1c801b0099df65d9,0x267a7b8ddb608982,0x9d5db608872006c0,0x608801b0099dc65b,0x2678796e879d5db,0xb76d823ac9821c6c,0x2260871b0195ebaf,0xdc8e1d51c60376d8,0x9073ac871b0099f9,0xc6c02672ed75db60,0xf65d9d5db608eb21,0xd5db608871b0215d,0x2387717496c0c039,0x1ceb2406c0267e9f,0xb0099cbb5d76d824,0xbeddb608eb320c41,0x41ceb3106c0267ae,0x1b0099e20fb76d82,0xebee7576d823acc4,0xb608e939c6c02672,0x71b0099cbafb9d5d,0x88176879d5db608e,0xdb608eb3a46c0267,0xeb1b00ddcbafb9d5,0xafb76d8242d073e8,0xe7d1d63601b3c092,0x365107db04a1a0])
def b203 : List Row := rowsPacked 22 (limbs64 [0xa241cfa3ac6c0267,0xeb1b00d9e20fb76d,0x2883eddb701073e8,0x4a19f4758d804cfb,0x6360133975f73ab0,0x107dbb6c12a07d1d,0xacc11f4758d804cf,0xd63601b3c41f73ab,0x45d7dc62edb047d1,0xd823e8eb1b0099f6,0xc6c02672ebee7576,0xbafb9eddb608fa3a,0x6da23e8eb1b0099c,0xac6c02672ebee757,0xcbafb9d5db700fa3,0x9d58250ceb1b0099,0x3ac6c02678817687,0x9ebafb76d825414d,0x576d82534eb1b009,0x23ac6c02677d9767,0x99df710a1e757598,0x878c5db608eb1b00,0x823ac6c01774b976,0x133db6879d66f76d,0xd0f3abb6c11d6360,0xb04758d804cf102e,0x133c40bb444eaed,0xed0f3abb6d11d636,0xdb80758d804cf102,0x601b3c40bb43ceae,0x7dbb6d7304839f43,0x41cfa1b0099f6510,0xaebee3876d82])
def t198 : BT := .nd (blockTree b202) [7,30852,233736,233791,235466,860688,1721376] (blockTree b203)
def t199 : BT := .nd t197 [7,4159,30852,233736,860688,1721376,2095165] t198
def b204 : List Row := rowsPacked 22 (limbs64 [0xdb6b9823e86c0267,0xfa1b0099cbafb9d5,0x773176758e1db608,0xe7576d823e86c026,0x91d1b0099e5372a1,0x6788176879d5db60,0x1e75879db6086c03,0x4360133f3a1e5ba,0xf102ed0f3ac70edb,0xb048ea0e7d1d606c,0x8eb0367d9575f6ed,0x20fb76da2609073e,0x4839f4758133eca,0xd604cf107dcc2edb,0x5f73abb6c123a7d1,0xb44c11f475813397,0x1d604ce5d7dceaed,0x75f73acc2edb047d,0xabb6c123a7581339,0x11d604ce9f2ed0f3,0xc40bb43ceaedb44c,0x3acc2edb04758133,0x839f406af102ed0f,0xe364fb4abb6c123a,0x22006c0d4150000d,0x13c53dc62576d8,0xc1286758d81a82a0,0x1a82a00013c575f6,0xc575f6edb04758d8,0x758d81a82a00013,0xa00013c575f6edb8,0xf71c3b6c10d81a82,0xd61a82a00013c575,0x575f730bb6c11])
def b205 : List Row := rowsPacked 22 (limbs64 [0x6c10835054010588,0xb3ba165276d823ac,0x606a0a80208f164a,0xea8e912bb6c11003,0x8d81a82a00813c70,0x81bc59204c128675,0xdb04758d81a82a00,0x54010378e1d9204e,0x409dc608eb1b0350,0x6a0a8020cf1c3b2,0x236408bc8c11d636,0xa80204f1c3b9559,0x4813b6c19d63606a,0x63606a0a80206f16,0xde38764813b6d11d,0xc03ac6c0d4150040,0x813c70ec90276d,0x4edb04760d81a82a,0x81a82a00813c5920,0xbc591dcedb047d0d,0x48e8d81a82a0081,0x10378e1c0b34edb,0x61e76d821b035054,0xa0a80206f1ceaa3a,0x6481470edb043606,0x6d0d41500409e387,0xde2c90276d823ac,0xd82474eb0d415004,0xa0081bc70e049f76,0x4edb44c11d61a82,0x35054010378e1d92,0x3b240a6176d823ac,0x6360840a80206f1c,0x1e2e556b43b6c11d,0x8241ceb1b0150041,0x378ea70e057e76d,0x576d823ac6c05401,0x100208d1c3815ca7,0x42e04edb04758d82,0x1e5f0])
def t200 : BT := .nd (blockTree b204) [8,0,63,30852,233736,860688,1721376,2095165] (blockTree b205)
def b206 : List Row := rowsPacked 22 (limbs64 [0x6c10835054020488,0x1b8db6fb76d823ac,0x1b0350540202788,0x2027871d3ddb6088,0x8250ceb1b0350540,0x350540202787dd75,0x87dd75db608eb1b0,0x8eb1b03505402027,0x40202787dd75dd60,0x75db610eb1b03505,0xb0350540202787dd,0x278aebeddb688eb1,0x700eb1b035054020,0x540202787dd75db,0xdd75db608ed1b035,0xa1b0350540202787,0x20778aeb99db608f,0xdb609071b0350540,0xfba89106a230b82d,0x3a3606a0a80406f0,0xde3eafbaebb6c12,0x9db6086c0d415008,0xa01013c739c74f87,0xbb1c3b6c10d81a82,0xea1a82a01013c3ee,0x1bc575b6edb04758,0xb048e9d61a82a010,0x4020278eb3ee58ed,0x75db689823ac3505,0xac350540202787dd,0x278aebee6176d823,0x608eb1b036054020,0x540202787dd75db,0xda5ddb609073ac6c,0x23ac6c0540202787,0x205787d9767576d8,0xdb608eb1d46c0d40,0x7d6bafb2202d])
def b207 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4020778,0xd446170702e8776d,0x6a0a80606f15d880,0x76485bb6c11d6360,0x420d4150101a238,0x9dab3eddb608eb1b,0x540402788128540,0x1d3ddb608801b035,0xb1b0350540403787,0x6f1beaebed8250ce,0xc11d63606a0a8080,0x1009e37d5d7dbb6,0xb779823ac6c0d415,0xc0d4150100de2baf,0x6fabafb76d863ac6,0x758d81a82a0201bc,0x278df575f6edb44,0xb700eb1b03505404,0x5054040278aebedd,0xaeb99db608fa1b03,0x71b035054040678,0xeeac441182ddb609,0xb035054040378df3,0x1be7de75db6091d1,0xb043606a0a80808f,0xbc73b7d4f71c3ced,0xb6c10d81a82a0201,0x40278df575f71c3,0xddb608eb1b835054,0xc35054040278aebe,0x787dcb1db6091d3a,0x89823ac350540402,0x54040378aebeddb6,0xbee6176d823ac350,0x6e0a80804f1beae,0xf15d7dbb6c11d636,0x120e758d80a80804,0xa80806f0fbaebb6c,0x2eceaedb04758d80,0x37cfb])
def t201 : BT := .nd (blockTree b206) [8,4,1986,30852,233736,233791,860688,1721376] (blockTree b207)
def t202 : BT := .nd t200 [8,4,63,128,1986,233736,860688,1721376] t201
def t203 : BT := .nd t199 [7,30852,233791,860688,860735,1721376,2095165] t202
def t204 : BT := .nd t196 [7,63,235466,860688,1721376,1863415,2066299] t203
def b208 : List Row := rowsPacked 23 (limbs64 [0x823ac6c0d4040878,0x106a170702e8776d,0x1501411e37d5d881,0x56476d823ac6c0d4,0x5054050678e1efa0,0x1182ddb609071b03,0x4050378df6daa302,0xf9db609073ac6c05,0x6a0a80c06f1b6815,0xcfbaebb6c11d6360,0x46c0d4150180de37,0xbc6f6bafb76d8247,0x48e9d61a82a0301,0x70488debee58edb,0xd823ac6c10835054,0x702788138d48fb76,0xdb608801b0350540,0x3505407027871d3d,0x87dd758250ceb1b0,0x8eb1b03505407027,0x40702787dd75db60,0x75e0608eb1b03505,0xb0350540702787dd,0x278aea91db624eb1,0x688eb1b035054070,0x540702787dd75db,0xebeddb700eb1b035,0xf1b035054070278a,0x702787dd75db608e,0xdb608fa1b0350540,0x35054070678aeb99,0x51182ddb609071b0,0x540702787dd44883,0xe69db6091d1b0350,0x1b0350540703787d,0xf1e571d3e1e76d82,0xdb043606a0a80e04,0xa80e04f0fbaec70e,0xaebb6c11d63806a0,0x7586a0a80e04f0fb,0xfb4fbb6c123a])
def b209 : List Row := rowsPacked 22 (limbs64 [0x823ac35054070278,0x702787dd766176d,0x5db608eb1b039054,0xc6c0540702787dd7,0x787da5ddb609073a,0x6d823ac6c0540702,0xd40708787d976757,0x2ddb608fa3ac6c0,0x252fb220d4461707,0x608eb1b03501c15e,0x107d9102e0b76d89,0x4758d81a80e0ef1,0xa88c2e0e05d0eedb,0xd4150200de2bb101,0xe056476d823ac6c0,0x8d81a82a04813c70,0x813c575f6edb0475,0xdb44758d81a82a04,0xa82a04813c575f6e,0x575f6edb44c11d61,0x758d81a82a0501bc,0x478df3eebaedb04,0x250ceb1b0350540b,0x2c15e2a2fb2ed918,0x76d823ac6c0d4150,0x81511c3a8becbb64,0x4758d81a8440a81,0xe5c6d1642e9f6edb,0x603c45769f45a14,0x6c11d63606a1a82a,0xb5171b4590fb073b,0x3c0d4150302622b,0x230b82ddb608eb1b,0x44576a2ba289106a,0xd6360841a82a0603,0x7b4590baaebb6c11,0x606a0a8180d1163a,0xbec46edb04758fa3,0xa0602bc576a2e368,0x1eedb04400d81a82,0x301a239bc62dd3c,0xb609073ac6c0d415,0x8a8b45915d7d8d5d,0xceb1b0350540c067,0xf12a25dae83d8250,0xe6])
def t205 : BT := .nd (blockTree b208) [8,16,63,1986,233736,860688,883348,1721376] (blockTree b209)
def b210 : List Row := rowsPacked 22 (limbs64 [0xeb1b0350540c0678,0x12a25dae83ddb608,0xb0350540c0688e6f,0xdc6d67b9db608eb1,0x50301a22bb517dbd,0x7576d823ac6c0d41,0x78aeb8da2c84bbee,0x8eb1b0350540c09,0xd27d192607801ee6,0x2a0602bc73789c3c,0x41eedb10758d81a8,0x503015e39b512ed7,0xf76da23ac6c0d41,0x8180af1cda8976ba,0x7bb6e01d63606a0a,0xc0478e2544bb5d0,0xddb608f31b035054,0x503011e2a25dae83,0xf76d823e86c0d41,0x540c0878a7976ba,0x782ddb609071b035,0xe39bc44bd4488230,0x24746c0d4150300d,0x602bc737355d76d8,0xf3b6c10d81a82a0,0x15e3cb512dd3c1f,0xe1db6086c0d41503,0xaf1cde2176ba0f8,0x6c11d63986a0a818,0x478e2544bb5d07bb,0x6091d3ac350540c0,0x15e39bc4aea7ddb,0x6da2608eb0d41503,0xaf1c4a8976ba0f7,0x2edb047586a0a818,0x478e6d44bb5d07cc,0x608eb1b03c0540c0,0x11e2a2ba2ed75db,0x6d8241ceb1b01503,0xc0578e6f12ba977,0x67576d823ac6c054,0x6043c737895d7d97,0xedb047d1d63606a0,0xe2176ba441183016,0x758d81a81812f1cd,0xd42e0c05d0eedb04,0xe6f12a25dae8])
def b211 : List Row := rowsPacked 22 (limbs64 [0xeb1b0350540d0888,0x335df7617b9db608,0xd0878b258eacf87,0xdee608eb1b035054,0xbc4e1f0604b69303,0xc6c0d41503819e39,0xa8976ba0f76d823a,0xd41503c19e39bc4,0x76ba0f76d823ac6c,0x1503c1de389beab1,0xe0f879db6086c0d4,0x33c7977db0ab16e9,0xb04758d81a82a080,0x70ea3262ed901eed,0x758d81a82a0803bc,0xa3262ed901eedb80,0x35054110678e1ea6,0xdae83ddb608eb1b0,0x54120678e6f12a25,0x3ddb608eb1b0350,0x20578e1d5a4c5db2,0x3876d821b0350541,0x3b470e4c5db203e,0x3b6c11d63606a09,0xe39dc5e1d91f6180,0xb608eb1b0350480d,0x90334575f6178e1d,0x470edb043606a0,0x60cf1cee2f0ec8fb,0xb6c11d63606a0a82,0xf1c3a8c98bb6807b,0xdb047586a0a8260e,0x8a8c98bb6407cc2e,0xc0d4150500de387a,0x5caad6476d823ac6,0x758d81a82a0a02c4,0x91c68c814eaedb04,0xac6c054140478bf5,0x364815ca7576d823,0x350d4150541a236,0xe648c09db608eb1b,0x54150388aed464c,0xd76d823ac6c10835,0xa82a0a83445929f5,0x85bb6c11d63e8d81,0xa08f15da8c99cc91,0xb6c11003606a0a82,0x70e365baa3])
def t206 : BT := .nd (blockTree b210) [8,34,63,1986,30852,233736,860688,1721376] (blockTree b211)
def t207 : BT := .nd t205 [8,32,63,1986,30852,233736,860688,862162,1721376] t206
def b212 : List Row := rowsPacked 23 (limbs64 [0xeb1b035054150378,0xd11512ed918250c,0x4c11d63606a0a82a,0x64cfb73246c8edb2,0x8d81a82a0a82bc54,0x5193176c8edb0475,0x6c0d415054162387,0x4b0bedee76d823ac,0xa82a0a8344545cd6,0x814eaedb04758d81,0xa0af0e65b25d2364,0xc8c11d63606a0a82,0x678e1d92a25daeb,0xe608eb1b03505415,0x8e1f0604b69303de,0x8eb1b03505415057,0x70ea3262ed91db68,0x758d81a82a0a82bc,0x875193176c8edb80,0xe86c0d41505411e3,0x8a7c98bb6476d823,0x9071b03505415067,0x25eac0f05025db60,0x1b035054150378db,0xf1c3aee75db6091d,0xdb043606a0a82a08,0x23c796a25baa43ce,0x3b6c10d81a82a0a8,0xa06f1c393176c91c,0xb6c123a7586a0a82,0x1505415e3875d963,0xb6476da2608eb0d4,0xa82a0af1c3a8c98b,0xb24c2edb047586a0,0x4150378e1d464c5d,0x91db609073ac6c05,0xd80a82a08f1b64bd,0xb02b94eaedb04758,0x41a82e0a834470eb,0xdb05bb6c11d63608,0x82a18f14d85b8df6,0x3b6c11d62106a0b,0x5898451b0bc480c0,0xa81bc70db6d2a6b,0x6edb04758d81a82e,0x505c150868aebec1,0x860180076d823ac3,0xe770e9ad610])
def b213 : List Row := rowsPacked 22 (limbs64 [0x6c10835068150888,0x275dcfb76d823ac,0x150478ab4aa04a15,0xddb608eb1b035068,0xb0541de37d5d7d82,0xb76d823ac6c0d41,0x4470ea32a93176c8,0xd6360841a83a0a83,0x138d48fb05bb6c11,0x606a0e82a06f12e8,0x2bafb05bb6c11d63,0x3ac6c0d41e05425e,0x5db208c1e0b76d82,0x82a0d11c3a8cba4c,0xdb04758d82106a11,0xc4e5a2c85d230a2e,0x4758d81a8460a873,0xc48110602c00edb0,0x99aaea7df64c228b,0x81a8480a89bc7378,0x580c00edb04758d,0x27df6451b0904618,0xabb3993409a4c85b,0x8420d4150088e1e6,0x68876d823ac6c10,0x23ac6c10c420d415,0xb838138df61776d8,0x4f108350541a230,0xe37d85ddb608eb1b,0xd4150488cc65604,0x776d823ac6c16442,0xd41505888138df61,0x76d823ac6c1b0420,0xa13119a8138df617,0x4758ea360841a82,0x6ed0511a88c1cedb,0x350540a23314f913,0x9db608eb1f86c108,0x420d4150488cc35,0xf62376d823ac801b,0x420d4150e788138d,0x30c001db608801b0,0xa38c8c451b09c482,0x150388e1ba5a4c8a,0xd823acc11b0420d4,0xa0a8244409f62376,0xb6c11d6758d82106,0xa83444093efb11b,0x6c11f4758d82106a,0x16473574a235073b,0x9d6360841a82a051,0x295c6edb0485])
def t208 : BT := .nd (blockTree b212) [8,63,191,1986,30852,233736,860688,1721376] (blockTree b213)
def b214 : List Row := rowsPacked 22 (limbs64 [0xeb1b0420d4150c78,0xdc4e240c0018250c,0x35024fd91f6451d0,0xac6c108350541e23,0x6fb288e5db609433,0xa82a091196bac09c,0xedb04a51d6360841,0x82a09110271bec6a,0xdb04c11d6360841a,0x2a11110271bec6ae,0xb12c11d6360841a8,0x592ba512208c1ced,0x841a82a03114f52,0x2146edb28c11d636,0x23ac6c108350541a,0xdf6441a85ddb6898,0x420d41508888138,0xf62376dae608eb1b,0x8896caa049f4ea85,0x8eb1b0420d41505,0x271bec903576dc06,0x6360841a82a1ef10,0x9c4818003b6c11d,0x9909fb23ec8c451b,0x50541a23879a8134,0xdb76d823ac6c1083,0x888138da4c87d911,0x8eb1b0420d41507,0xd29944460e791db6,0x106a0a81c453e075,0x7dbdeedb04758d82,0x108350542621c68c,0xd911f876d823ac6c,0x6a84e368aea04c87,0x58d82106a0a84c46,0xdf64411c3cedb047,0x5889ec09c6d260a7,0x608eb1b0420d4150,0x9a813eca6238e1db,0xd6360841a82a1111,0xb6abec892cbb6c11,0x2a0d114871b21870,0xbb6c11d6360841a8,0x409c69f7d94c2f30,0x758d82106a0a8144,0x91164814deedb04,0x6c11d6360841a82a,0xf1648138df73abb,0xc11d6360841a82a2,0x24118601a08003c8,0x54a7ec891248d84e,0x6a0a863c70f859a,0x3400f7b04758d821,0x3f2f460d84e240c0,0x1c3e1669])
def b215 : List Row := rowsPacked 22 (limbs64 [0xeb1b0420d4150e78,0xe84e240c001db700,0x4c84fd91f646228,0x420d4150578e1e6a,0x7690da5976ceb1b0,0x106a0a86bc7972cf,0x1800edb047d0d82,0x991647311488360c,0x505431e383987734,0x76d8242c6c1083,0x64559c646228d830,0x4150578e1661dcd2,0x61db6091d1b0420d,0xa86bc70df69fcd0,0x10f3b6c10d82106a,0x6228dc6c35120600,0x35e334e94fd51c64,0x1db6086c10835054,0x48c371b09030008e,0x1c38134991647d92,0x23a758841a82a0af,0xe1e69f69f0c3b6c1,0x823ac420d4150f78,0x90461c0c001db689,0x3f647d9188a36138,0x1a82a0cf1c381321,0x81b3f0edb0475884,0x2a18f1c7f05d5acc,0x4c2edb04758841a8,0xc92371b090381800,0xa81bc70e04d2b23e,0xedb04400d82186a0,0xd4150378a7b8c46,0xd8398250ceb1b043,0x60861a82a06f15d7,0x2bafb073b6c11d63,0x3ac6c10c350540de,0x81bc575f60e7c182,0xdb2c758d82186a0a,0xd4150378aebec1ce,0x839db688eb1b0430,0x861a82a06f15d7d,0xbafb073b6e01d636,0xe86c10c3505409e2,0x5409e2bae676d823,0x76d824746c10c350,0x10c3505415e1f79a,0x3dc60e879db6086c,0x861a82a06f1cee2d,0xafb07470edb04360,0x2b])
def t209 : BT := .nd (blockTree b214) [8,63,1986,2047,30852,233736,883348,1721376] (blockTree b215)
def t210 : BT := .nd t208 [8,63,1986,2047,30852,233736,260492,860688,1721376] t209
def t211 : BT := .nd t207 [8,63,63,1986,30852,233736,235466,860688,1721376] t210
def b216 : List Row := rowsPacked 23 (limbs64 [0x823ac430d4150378,0x6f15d7d839db689,0x2edb04758861a82a,0x505429a2bafb074c,0x7001db688eb10c3,0x70ec8fb0e060240f,0x1b0440d4150378e7,0xf0fbae839db608eb,0x11f4360881a82a06,0x5411e38f5d733b6c,0x76d823ac6c114350,0x4150778df575f60e,0x31db608eb1b0460d,0xf1c3a8c98bb64070,0x11003609e1a82a0a,0x8ee6f29ee311bb6c,0xceb1b04f0d415047,0x1e3b3b5aebed8250,0x823ac6c13c350541,0x378eced6bafb76d,0x3608eb1b04f0d415,0xa82a04f15d7d839f,0x7dbb6d11d63609e1,0x3609e1a82a08f15d,0x676b5d7dbb6e01d6,0xd0d82786a0a823c7,0x1d9aeb981cedb047,0x21a3609e1a82a06f,0x40de2bafb073b6c1,0x6d824746c13c3505,0x6a0a82bc575f60e7,0xdc70f3b6c10d8278,0x505411e3b3cedad3,0xfb8e1db6086c13c3,0xd4150478eced6ba,0xebeddb6091d3ac4f,0x3c3505409e3b3b5a,0x2bafb76da2608eb1,0x608eb13c3505411e,0x78eced6bafb985db,0x8eb1b0500d41504,0x11e3b3b5aebeddb6,0xd823ac6c14435054,0xeced6bafb76])
def b217 : List Row := rowsPacked 22 (limbs64 [0xeb1b0570d4150478,0xe3b3b5aebeddb608,0x33ac6c160350540d,0xa81bc6b2bafb6094,0xedb04758d82c06a0,0xd4150668e2d75f6,0x703000609433ac58,0x3505411e294d6138,0x2d676d8250ceb160,0x80d4150868e77169,0x70300076d823ac5,0x50478e7717874a6b,0xdb608801b0590d41,0x540de29ee311839,0xe609433ac6c16435,0xc86a0a81bc575f60,0xbec1cedb04758d82,0x1b0590d4150378ae,0xf15d7d839db668eb,0x11d6360b21a82a06,0x540de2bafb073b6d,0x76dc03ac6c164350,0x86a0a81bc575f60e,0x981cedb047d0d82c,0xb0590d4150378aeb,0x15d7d839db609131,0x23a360b21a82a06f,0x411e1f79a073b6c1,0x79db6086c1643505,0x150378e753dc60e8,0xa3876d821b0590d4,0x21a82a06f15d7d83,0x9f073b6c123a758b,0xeb164350540de1f6,0xc575f60e76da2608,0x6c11d62c86a0a81b,0x50378aebec1d30bb,0xdb608eb1b05a0d41,0x1a82a0ef15d7d839,0x2073b6c11d6360b6,0x39bc4a8976ba1])
def t212 : BT := .nd (blockTree b216) [8,63,1986,8255,30852,233736,860688,1721376] (blockTree b217)
def b218 : List Row := rowsPacked 22 (limbs64 [0xeb1b0660d4150378,0x8f15d7d839db608,0xcedb04360cc1a82a,0xa813c73a9ee30743,0xedb04758d83406a0,0x3406a0a813c575f6,0xc575f6edb80758d8,0xc11d63406a0a813,0xa0a8434575f6edb8,0x18003b6c11d63406,0xb473b8bc3b23ec38,0xb6e01d63406a0a83,0x8bc3b23ec3818003,0xac6c1a43505411e3,0x8eced6bafb76d823,0x8eb1b06a0d415027,0x4150278aebeddb60,0xee3876d821b06a0d,0xac6a0d4150868aeb,0x47d870300076d823,0xd4150478e7717876,0x5e3876d823ac6a0,0x83505421a2bafb24,0x3a1b8023876d821a,0x409e39dc5e1d91f6,0x6d823ac6c1ac3505,0xb0350540de2bafb7,0xdc62376d822006c1,0x8d83606a0a813c53,0x813c575f6c128675,0xdb04758d83606a0a,0x606a0a813c575f6e,0x575f6edb44758d83,0x758d83606a0a813c,0xa813c575f6edb80,0xcedb047d0d83606a,0x83606a0a813c575c,0xbc575f6edb048e8d,0xb6c10d83606a0a81,0xe753dc70f3])
def b219 : List Row := rowsPacked 22 (limbs64 [0xeb1b46c0d4150278,0x150378b242ddb608,0x5db608eb1b86c0d4,0x81a82a04f1be7dd7,0xfbaebb6c11d6380d,0xd6398d81a82a0cf0,0x2544bb5d0e3b6c11,0xa8d81a82a0d11cde,0xd7616edb04758fa3,0xa0a81c45464ce648,0xb6c11d63f0ea3606,0x3505419e29f6828b,0x60c76d82200751b0,0x541e23871b2dd604,0x609073ac751b0350,0x48d7604351988ddb,0x3a8d81a82a08f151,0x44bb6806304a19d6,0x58ea3606a0a84c45,0x3216820bb6c93047,0x678a8c99f6e648e5,0x608eb1d46c0d4150,0xe1d464c5db4031db,0xeb1d46c0d4150888,0x4322c2fb7b9db608,0x150688b1d7aa2e6b,0x5db608eb1d46c0d4,0x1ccb64ba4605689d,0x3ac751b0350541de,0x222eda0460c79182,0x3606a0a843c70ea3,0xe04818f7304758ea,0xcf1c3e0c096d260,0x6d11d63a8d81a82a,0x1c3a8c98bb68063b,0x1d63a8d81a82a0cf,0xa8c98bb68063b6e0,0x3a8d81a82a0cf1c3,0x76d044063b6c11f4,0xd81a82a12f14f931,0x212063b6c120e3a8,0x8db4092f51110703,0x91d1d46c0d415077,0xd464c5db4031db60,0x8d81a82a0cf1f5e1,0xd044063b6c12423a,0x1a82a0cf14f93176,0x50643cedb043a8d8,0x1e5a896eb03])
def t213 : BT := .nd (blockTree b218) [8,63,1986,30852,30852,860688,1721376,1863415] (blockTree b219)
def t214 : BT := .nd t212 [8,63,1986,16447,30852,233736,860688,1721376] t213
def b220 : List Row := rowsPacked 22 (limbs64 [0xeb1f86c0d4150b78,0x188a2712001db608,0xf194c8575a4c87d9,0x11d63f8d81a82a06,0x5415a39d5d7dbb6c,0x355db3ac7f1b0350,0xa0a81bc7979cf7ad,0x2eedb04401003606,0x6c0d4150878a7b8c,0x90b831db60887200,0xde3871b2dd50461,0xd822c0801b035054,0xa0a81bc53dc61776,0x2eedb04609003606,0x6c0d4150378aebec,0xd7d85d8250ceb200,0x6400d81a82a06f15,0xde2bafb0bbb6c11d,0x823ac801b0350540,0xa81bc575f617805,0xeedb44759003606a,0xc0d4150378aebec2,0xaebeddb6b8eb2006,0x400d81a82a06f1b3,0xe2bafb0bbb6e01d6,0x23e8801b0350540d,0xa81bc575cc1776d8,0xedb048e9003606a0,0xd4150768aebec2e,0x602e00609432006c,0xa82bc551c6270e0,0xeedb04a19003606a,0x5411e39dc8a7b8c2,0x76d82528801b0350,0x4150378a7b8c4617,0x5ddb609822006c0d,0xd81a82a0ef14f718,0x817063b6c4b04400,0x540de3871b2dd503,0x76da2608801b0350,0x6a0a81bc53dc617,0xec2eedb5cc110036,0xaeb])
def b221 : List Row := rowsPacked 22 (limbs64 [0x822006c0d4150968,0xa8e30e0602e0076d,0x1a82a0af1cee470e,0x30bbb6edb04400d8,0xd4150978e77229ee,0x831e476d822006c0,0xdd2e72dd3c761c0b,0x1003606a0a82bc70,0xc8a7b8c2efc3b6c1,0x801b03505415e39d,0x453dc617805db608,0xd81a82a08f1cee,0xa9ee30bc3cedb044,0x1003606a0a823c73,0x5d7d9202f1c3b6c1,0x4400d81a82a06f1,0x15e29ee30bcaeedb,0x5db608801b035054,0x6f1cee453dc61796,0xedb04400d81a82a0,0x5419e29ee30bcc2,0x79d5db608801b035,0x15a3875487a11d21,0xde4608801b035054,0xa84b470ea8840e05,0x402c11003606a0,0x7238754718703017,0x2006c0d4150a68e7,0x180b854240076da2,0x421a39dc3aa38c38,0x1db700801b03505,0x91c3aa38c38180b8,0x6c801b03505419a3,0x2f39c74f6a05e597,0xb20c6c0d4150478f,0x37d5d7d85ddb608e,0x608831b0350541de,0x5baa0702e0c76d89,0x3606a0a85b470e36,0x602e05003b6c1106,0x9dc8e1efaa8e30e0,0xac841b0350540de3,0x23c3eeba1776d823,0xb047d1083606a0a8,0xa18d15d730d42eed,0xedb04420d81a82,0xe31589038180b814,0x1e5e470ea8])
def t215 : BT := .nd (blockTree b220) [8,63,1986,30852,65536,860688,1236463,1721376] (blockTree b221)
def b222 : List Row := rowsPacked 22 (limbs64 [0x8221c6c0d4151168,0x1e0d06014040076d,0x3c1b0d448180b84c,0x82a06f1e5f15529e,0xbbb6c11d64f8d81a,0xb0350540de2bafb0,0x5f61776da23ac9f1,0x13e3606a0a813c57,0x843453dc6edb44c1,0x3b6c113e3606a0a,0x3b8bc3aa38c38180,0x113e3606a0a84347,0x4718703012003b6d,0x606a0a823c73b875,0xd75f6edb047594e3,0x8d81a82a08f1d9da,0x7afbcd3b6c123a53,0x4e3606a0a8534777,0x18703017003b6c11,0x4f1cee470f31547,0x6c11d6580d81a82a,0x81a82a0ed15d7dbb,0xe04800edb04580d,0x4150478e770ea8e3,0x5d8250ceb2e86c0d,0x350540de35d5d7d8,0x61776d823acba1b0,0x43606a0a8334575f,0x89c381800304a197,0xd81a82a08f15471,0x8b4f71bb6c12865d,0x743606a0a843473b,0xa38c3818003b6c11,0x6a0a81bc73b8bc3a,0xc2ec128675982360,0x46c0d4150378aebe,0x5d7d85ddb608eb30,0xd6608d81a82a08f1,0xc7abd35d7dc3cc11,0x4759823606a0a81b,0x50378aebec2eedb4,0xdb6a4eb3046c0d41,0x1a82a06f15d7d85d,0xb0bbb6e01d6608d8,0x2baf])
def b223 : List Row := rowsPacked 22 (limbs64 [0x1d3046c0d4150378,0x6f0fbcd05ddb609,0xcedb04608d81a82a,0x50540de39d5d7dc3,0x178e1db608c11b03,0x3606a0a823c575f6,0xebec2eedb0475984,0x18d81a82a0cf1bea,0x6ba1c0bbb6c11d66,0x81a82a08f1cde217,0x5d733b6c11f4618d,0x3606a0a833c71f83,0x205c18edb0475988,0x6a0a81bc70e4c5db,0xc2eedb0475998360,0x86c0d4150378aebe,0x5d7d85ddb608eb33,0x3a670d81a82a08f1,0xc721f79a0bbb6c12,0x4759a03606a0a813,0xa0a823c575f6edb0,0x2eedb04759a43606,0x1a82a0af15d7d88c,0x30bbb6e01d6690d8,0xd4150378d6d75f62,0x85ddb608eb35c6c0,0x8d81a82a10d15d7d,0xfb0e06000edb046b,0x82a08f1cee470ec8,0xdcb2edb046b8d81a,0x6a0a82b473b915d7,0xf5a6acb2ed9ae360,0xc0d4150378f2f39e,0x7d85ddb608eb3846,0x708d81a82a10d15d,0xc8fb0e06000edb04,0x1a82a04f1cee470e,0xd7dcc2edb04708d8,0x6738d81a82a06f15,0x5a2bafb0bbb6c11d,0xdb608e71b0350542,0xc3b23ec381802801,0x73b8b])
def t216 : BT := .nd (blockTree b222) [8,63,1986,30852,131072,233791,860688,1721376] (blockTree b223)
def t217 : BT := .nd t215 [8,63,1986,30852,65599,233736,860688,1721376] t216
def t218 : BT := .nd t214 [8,63,1986,30852,30911,860688,1721376,1863415] t217
def t219 : BT := .nd t211 [8,63,1986,4096,233736,260492,860688,1721376] t218
def t220 : BT := .nd t204 [8,8,1986,30852,233736,233791,860688,1721376] t219
def b224 : List Row := rowsPacked 23 (limbs64 [0xeb3ac6c0d4150378,0x6f15d7d85d8250c,0x6c11d6758d81a82a,0x50540de2bafb0bbb,0x1776da23aceb1b03,0x3606a0a81bc575f6,0xebec2eedb80759d6,0xc3ac6c0d4150378a,0x6f1648108ddb608e,0xc11da758d81a82a0,0x5411e1f75d11bb6,0x776d823bceb1b035,0xd41505787dd74461,0x88ddb608f33ac6c0,0xa0a8244710bb5d13,0xb6c120e7d1d63606,0xa82445765297813,0x6c12167d1d63606a,0xa82bc52652e6b23b,0xc12867d1d63606a0,0x41e20bb641a88c18,0x49823e8eb1b03505,0x6c99dd02220d5db6,0x58d81a82a0af15d9,0x6c823063b6c11f47,0xc6c0d41505889317,0xc2fb7b9db608fa3a,0x1a82a0910b773592,0x53abb6c11f4758d8,0xa82a0cf0b6b23ba0,0x63c8c11f4758d81,0xa10f1c3b22a4bb5d,0xdcc11f4758d81a82,0x83325b40a4c1c063,0xd63606a0a83bc70f,0x30903818edb447d1,0xd415057893176c82,0x831db700fa3ac6c0,0xa0a883c498bb6411,0xedb04859d63606,0x97bed91f6e31b03c,0x9c4c9ccd2642dd52,0x758d81a82a0af151,0xd6bafb0bbb6c121a,0xac6c0d4150478ece,0xafb1185ddb609133,0x4eb1b03505409e2b,0x2bafb6094347])
def b225 : List Row := rowsPacked 22 (limbs64 [0x1d3ac6c0d4150278,0x150278aebeddb689,0xddb7011d3ac6c0d4,0xc6c0d4150678aebe,0x1c09031db609213a,0xd415037893176d0,0xebeddb609283ac6c,0x58d81a82a0cd1cea,0xe370e06000a1a6a7,0x63606a0a81bc56de,0xd7d75f6c12869a9d,0x353ac6c0d4150478,0xe39dc5ad3dddb50d,0x24d4eb1b0350540d,0xa843473abafb76d8,0x3b69a9d63606a0,0x73b8bc3adbdc3818,0x9c1d63606a0a813c,0xa83b4575f6edb04,0x70e3049e1d63606a,0x15e387c193409f62,0xd824f0eb1b035054,0x4f15d883fdccfb76,0xa1a86758d81a82a0,0x1a82a0af15d7db04,0xd15b04a2286758d8,0xd4150378a8becbb5,0xbed82521433ac6c0,0x8d81a82a06f1acae,0x5d5d7db04a4a8675,0xceb1b0350540de3,0x334575f6356094a5,0x304a19d63606a0a8,0x4f1647d89c381800,0xc1286758d81a82a0,0x1a82a0cf15d7db04,0x706312c1286758d8,0x2a04f1512ed904e1,0xb44c1286758d81a8,0x8d81a82a06f15d7d,0x5f5d7db50c128675,0x3])
def t221 : BT := .nd (blockTree b224) [8,63,1986,30852,233736,260492,860688,1721376] (blockTree b225)
def b226 : List Row := rowsPacked 22 (limbs64 [0x433ac6c0d4150278,0x150478aebedc0609,0xddb609433ac6c0d4,0x505421e39dc5aebe,0xc7918250ceb1b03,0xe1d4604ff2ed7456,0x433ac6c0d4150478,0xe39dc5aebedf8609,0x250ceb1b0350540d,0xa823c716bafb8798,0x1c304a19d63606a0,0x82a08f15d7d9202f,0xdcb2c1286758d81a,0x6a0a813c73b8b5d7,0x5f730b04a19d6360,0x9d63606a0a82bc57,0x648839a053ab04a1,0xeb1b03505409e387,0x1da2bafba298250c,0x1a250ceb1b035054,0x1647d89c38180900,0x286758d81a82a06f,0x41da39d5d7dbb6d1,0x1c050ceb1b03505,0xf1ceb23ec4e1c0c0,0x286758d81a82a08,0x1bc73b8b5d7dbb6e,0xbb6a19d63606a0a8,0x4150568e7569ef2c,0xb4fa965433ac6c0d,0x1a82a14d1e5e765a,0x300800c1288758d8,0x92ba2c0e87030130,0x21d63606a0a83bc5,0x2fb2ed7494edb04a,0xc0d4150278e1d86a,0xaebeddb609483ac6,0x493ac6c0d4150378,0x6f1ceaebeddb609,0x6c1294758d81a82a,0x50540de2bafb11bb,0x2376da2528eb1b03,0x575f6])
def b227 : List Row := rowsPacked 22 (limbs64 [0x4b3ac6c0d4150378,0xef0fbae88ddb609,0x6c1298758d81a82a,0xbc4a8976ba2711bb,0x4eb1b03505421e39,0xb208c2e0c76d8253,0x4150478e1d464c5d,0xeddb609543ac6c0d,0x350540de3b3b5aeb,0x62376d82554eb1b0,0x63606a0a823c575f,0xaebec46edb44aa9d,0x758d81a82a04f1ca,0x6f15d7dbb6c12ae,0x6c12b2758d81a82a,0x50540de2bafb11bb,0x2376d825a4eb1b03,0x3606a0a823c575f6,0xd88c2eedb04b61d6,0x58d81a82a04f15d7,0x4f15d7dbb6c12ec7,0xc12fe758d81a82a0,0x1a82a10d15d7dbb6,0xe06000edafe758d8,0x4f1cee570ec8fb0,0x2edafe758d81a82a,0x81a82a04f15d7dcc,0x5d7dbb6c1302758d,0x4758d81a82a04f1,0x2a04f15d7dbb6c13,0x3b6c1b04758d81a8,0x8d81a82a04f16481,0xf0fbaebb6c230475,0x3304758d81a82a06,0x5419e37cfbaebb6c,0x76d88608eb1b0350,0xa239bc4a8976ba37,0x89608eb1b0350541,0x99cc91aec09db649,0xac6c0d4150488a8c,0x4a21776d94625823,0xb257])
def t222 : BT := .nd (blockTree b226) [8,63,1986,30852,233736,524288,1236463,1721376] (blockTree b227)
def t223 : BT := .nd t221 [8,63,1986,30852,233736,375775,860688,1028888] t222
def b228 : List Row := rowsPacked 23 (limbs64 [0x823ac6c0d4150888,0x2356c2fb7b9db625,0x150688b3d7ea2e6b,0x5db625823ac6c0d4,0x1ccb64ba46c9029d,0x608eb1b0350541de,0x222ed902e0c79189,0x3606a0a84bc70ea3,0x387018f7312c11d6,0xe387c1812da4c371,0x4608eb1b03505439,0x64622870300076d9,0x3c8575aac850a7df,0xb1b03505409e3359,0x9e2bafb76d96608e,0x9a608eb1b0350540,0x3505409e2bafb76d,0xafb76da2608eb1b0,0x8eb1b03505425e2b,0xae89c240c76da560,0xa04f1c3a8c9a045d,0xb6d4304758d81a82,0xd81a82a04f15d7db,0x15d7dbb6d4b04758,0x304758d81a82a06f,0x419e2bafb0bbb6d7,0x6daf608eb1b03505,0xe25b2a93176c81c7,0x2608eb1b0350540d,0xa81bc70ebafb76db,0xedb68c11d63606a0,0xd4150478aebec2e,0xebeddb6d9823ac6c,0xb03505409e39dc5a,0x2bafb76db7608eb1,0x608eb1b03505419e,0x6488399230276dbc,0xeb1b03505409e387,0x9e2bafb76dc0608,0xdc1608eb1b035054,0x3505409e2bafb76,0xbafb76dc3608eb1b,0x8eb1b03505409e2,0x5409e2bafb76dc96,0x76dd1608eb1b0350,0x2bafb])
def b229 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4150478,0xa39dc5aebeddb74d,0x6608eb1b03505425,0x3813ec381803801d,0x606a0a843c73b8bc,0xb99f6edbacc11d63,0x8f1cee2f0ebb107f,0xeb304758d81a82a0,0x843470e20e6814ea,0x3b6c11d63606a0a,0x3b8bc3b23ec38180,0x11d63606a0a823c7,0x1cee2d75f6edbb6c,0xb04758d81a82a0af,0xe77178764813b8ed,0x823ac6c0d4150478,0xe39dc5aebeddd76d,0xb608eb1b03505411,0x478e2f3abafb779d,0x76d823ac6c0d4150,0x421e39dc5aebede0,0x91db608eb1b03505,0x4604ff2ed74760c7,0xac6c0d4150688e1d,0xabb027b9e476d823,0x50541e22c9517fb9,0x75791db608eb1b03,0xe64bd9204ff7d8e6,0x4758d81a82a06f0,0x11e3875d7dbdeedb,0x1db608eb1b035054,0x50478e7716bafb7c,0xf376d823ac6c0d41,0x5411e39dc5aebed,0xb7e1db608eb1b035,0xd4150278e7716baf,0xc09f976d823ac6c0,0x3ac6c0d4150378ae,0xf1ceaebedfb76d82,0xdb04758d81a82a08,0x23c73b8b5d7dc02e,0x3b6c11d63606a0a8,0xa0cf1cee2d75f70f,0x44edb04758d81a82,0x13d813fdfc5daec])
def t224 : BT := .nd (blockTree b228) [8,63,1986,30852,233736,860688,1590304,1721376] (blockTree b229)
def b230 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4150278,0x150478aebee2b76d,0xa3176d823ac6c0d4,0x505411e2c91048c0,0x178e1db608eb1b03,0xd4150478aebec90,0x405e3976d823ac6c,0xb0350540de1f75d2,0x5f6488f9db608eb1,0x1d63606a0a823c57,0x5d7d9202f21bb6c1,0x4758d81a82a04f1,0x2a06f15d7dc8cedb,0x494edb04758d81a8,0x3505409e2bafb24,0xbafb95ddb608eb1b,0x8eb1b03505411e2,0x8e7716bafb965db6,0xd823ac6c0d415027,0x4150478aec2e5a76,0xee5b76d823ac6c0d,0x3505419e39dc5aeb,0x30b975db608eb1b0,0x5409e38764883992,0x985db608eb1b0350,0x1b03505409e2bafb,0xe2bafb989db608eb,0xb608eb1b03505409,0x505409e2bafb98dd,0xfb991db608eb1b03,0xeb1b03505409e2ba,0xde2bafb99ddb608,0x1db608eb1b035054,0xa0a813c716bafb9a,0xf7353b6c11d63606,0xd63606a0a813c575,0x1bc575f736bb6c11,0x3b6c11d63606a0a8,0xe2d761737])
def b231 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4150678,0x9220e648c0a7576d,0xac6c0d4150988e1d,0x20454a1e7576d823,0x1729bca56c97b6d9,0xb04758d81a82a08f,0x3c5b6baee814eced,0xb6c11d63606a0a83,0xec91073246173cb,0x11d63606a0a82bc7,0x91077246053dbb6c,0x8eb1b03505419e2c,0x8839923029f5db60,0x1b03505411e38764,0x41ccfba01db608eb,0xac6c0d4150478aec,0x9107340a8176d823,0x8eb1b03505409e2c,0x40de2bafba09db60,0xddb608eb1b03505,0x6a0a813c575f648a,0x5f742bb6c11d6360,0x1d63606a0a813c57,0x813c5920544bb6c1,0x53b6c11d63606a0a,0x606a0a8234575f74,0xec8ff0e3b8c11d63,0x1d63606a0a84b470,0xe0601e07003bac1,0x4150868e770ec8fb,0xe00779823ac6c0d,0x68e771787647d870,0x81823ac6c0d41509,0x91f6240e0600e007,0xd81a82a08d1c5e1d,0x3db59122f2304758,0x4758d81a82a10f1c,0x976ba4a063f0f230,0xa0a83bc70ea3427f,0x190f3c8c11d63606,0x78e1aa4bb5d25070,0x91823ac6c0d41508,0x43fcbb5d25032597,0xb03505419e38751a,0x26e919d5e4608eb1,0x387b6b959])
def t225 : BT := .nd (blockTree b230) [8,63,1986,30852,233736,860688,1721376,2095104] (blockTree b231)
def t226 : BT := .nd t224 [8,63,1986,30852,233736,860688,1721376,1834412] t225
def t227 : BT := .nd t223 [8,63,1986,30852,233736,860688,860735,1721376] t226
def b232 : List Row := rowsPacked 23 (limbs64 [0x823ac6c0d4150568,0xd1c3e0eda448c7bd,0x8304758d81a82a10,0x1d75f7830e06000f,0x58d81a82a0ed1cee,0x8fb0e06000f9b047,0xc0d4150578e1e56c,0xaec0a1e7e1823ac6,0x6a0a823c7cf9dc5,0x76052cbf0c11d636,0xd81a82a12d1f7da5,0xf0e0600100b04758,0xde39dc5e1d91f61,0x61e608eb1b035054,0xa0a84b473abafb96,0xc003b6c19d63606,0xe7716c9021b87030,0x843ac6c0d4150a68,0xf61c0c0540c0076d,0x5415a3c1cee1d91,0xda85db618eb1b035,0x6a0a833470f7d5d7,0xaf76abb6c41d6360,0xa82a2ef1e0e7736b,0x3b6c9312758d81,0x10c5e1c0c05c1806,0x590a14fd92044622,0x594c857e5b0b7eb5,0x4eb1b03505425e33,0xae85c240c76da262,0xa10f1c3a8c9a045d,0xb6e0312758d81a82,0x7d5193176c817063,0xd63606a0a84b470f,0x23ec3818003b6cb1,0x150868e77178785b,0x76d9a3ac6c0d4,0x8e771787647d8703,0x9a23ac6c0d415027,0x4150878aebeddb68,0x31db695a23ac6c0d,0x875193408bb5d090,0x88eb1b0350540de3,0x1bc575f61776dae6,0xb64d11d63606a0a8,0x4150278e1d75f6ed,0xeddb6dda23ac6c0d,0xac6c0d4150278aeb,0x868aebeddb701a23,0x76da23ac6c0d4150,0x70ec8fb0e0602400,0xe7])
def b233 : List Row := rowsPacked 22 (limbs64 [0xa23ac6c0d4150a78,0x74761207031e476d,0x378e1d4604ff2ed,0x876da23ac6c0d415,0xa82a08f1ceaebedf,0x7dc3cedb44758d81,0x6a0a823c7cf9d5d,0x202f1c3b6d11d636,0xd81a82a06f15d7d9,0xd5d7dcb2edb44758,0x8eb1b0350540de39,0x3c73abafb96ddb68,0xb6d11d63606a0a81,0x6a0a833c575f730b,0x6053abb6d11d6360,0xa833470ec9107324,0x73c8d11d63606a0,0xa10d1c3db5912212,0xedb52758d81a82,0xcee2f0ec8fb0e060,0x5c758d81a82a06f1,0x11e2bafb0bbb6e03,0x5db6b8eb1b035054,0x50478e7575f61796,0xdb701b63ac6c0d41,0x541da38bafaebed,0x9001db6dceb1b035,0x4f1c3b23ec38180,0x6e0380758d81a82a,0x81a82a06f15d7dbb,0x5d7dbb6e0b80758d,0xeb1b03505409e353,0xde2bafb76dc3700,0xdc9700eb1b035054,0xa0a83b46b6bafb76,0x18003b6e01d63606,0x40de38bc3b23ec38,0x6ddb700eb1b03505,0x6a0a843c716bafb7,0xc18f23b6e01d6360,0x1c3a8c09fe5dae8e,0xb80758d81a82a08f,0x72b8b5d7dbf0ed])
def t228 : BT := .nd (blockTree b232) [8,63,1986,30852,233736,883348,1721376,1721376] (blockTree b233)
def b234 : List Row := rowsPacked 22 (limbs64 [0xc03ac6c0d4150378,0x8f1c5aebee1e76d,0xedb80758d81a82a,0xa823c575f6480bc7,0x2cbb6e01d63606a0,0x82a04f1cee2d75f7,0xdcc2edb80758d81a,0x58d81a82a0cf15d7,0x1cc91814eaedb807,0x81a82a04f1c3b244,0x5d7dd14edb80758d,0x80758d81a82a08d1,0xed1c3db59122f23,0xedb86758d81a82a,0x8e570ec8fb0e0600,0xddb3ac6c0d415037,0xa0ef1cead3de5976,0xb2f23b6758d81a82,0x69e5a8b48b95a064,0x6ceb1b03505411e3,0x8e772ab4f7965f87,0x1db3ac6c0d415047,0xda39dcaad3de5b7e,0xfb76ceb1b0350541,0xc5e1d6dee1c0c001,0xb6758d81a82a06f1,0x15a39d5a7bcb30f3,0x65976ceb1b035054,0xa83347979cf7ad35,0x6acb6ed9d63606a0,0xa0ad1caf2f39ef5a,0xab2cc3c758d81a82,0x541da3cbce7bd69,0xe001db608ec1b035,0x10d1cee2d8204370,0xedb04768d81a82a,0xe770ec8fb0e0140,0x4778d81a82a14d1e,0xc481c0c01400edb0,0xa84347978bc3b23e,0x3b6c11e63606a0,0x797c1b0b238c3805,0x7d1f43606a0a813c,0x575ccedb04])
def b235 : List Row := rowsPacked 22 (limbs64 [0xb3e86c0d4150478,0xe2bb4f94bb9db609,0x2474fa1b03505419,0xd262eda0240c76d8,0x4fa1b03505409e3a,0x415a1cd6876d8248,0x18250cfa1b03505,0xa823c591cc36028,0xcedb04a19f43606a,0xa82a06f1e5e3d75c,0x11bb6c12947d0d81,0x1b0350540de2bae6,0x75cc2376d82608fa,0x11f43606a0a843c5,0x8441a85c18edb12c,0xa82a08f14f93176c,0x11bb6c93047d0d81,0x6a0a81bc70652ee,0x9846edb44c11f436,0xe86c0d4150678aeb,0xb640b831db6b9823,0xc0d415027896c98b,0xaeb99db6bd823e86,0x823e86c0d4150378,0x10d15d7308ddb701,0xedb047d0d81a82a,0x5e3f06c8e6120140,0x47d0d81a82a08f1e,0x7978f5d733b6edb0,0xc11f43606a0a843c,0xdc5dae8ec18f23b6,0x1a82a0cf1c3b0d3d,0x9733dcedb047d0d8,0x2a08f1c3e0d92c32,0x3f0edb047d0d81a8,0xa0a83bc7978f5d73,0x190f3b6c11f43606,0x78f2bb9cce32ed90,0x6d823e86c0d41502,0xd4150478aeb9a227,0x663676d823e86c0,0x3505421e2bae622,0x2e0c8e1db608fa1b,0x933b8bb6424110])
def t229 : BT := .nd (blockTree b234) [8,63,1986,30852,233791,235466,860688,1721376] (blockTree b235)
def t230 : BT := .nd t228 [8,63,1986,30852,233736,1236463,1721376,1760751] t229
def b236 : List Row := rowsPacked 22 (limbs64 [0x823e86c0d4150278,0x150478aeb9a6176d,0xa7576d823e86c0d4,0x505425e3836494bb,0xca1ddb608fa1b03,0x933b8bb64270d42e,0x7d0d81a82a18d14f,0x260f0600800f2304,0xc3e1706c95d1e090,0x47d0d81a82a0cd1,0xf85c1933b9ccf73,0x11f43606a0a83b47,0x1b23982405003b6d,0xa1b03505419a3cbc,0x6c8e602801db700f,0x86c0d4150468e3f0,0xf2d69cd48965db3e,0x8242c6c0d4150668,0x8fc2ab38c480076d,0x90d1b03505425a3,0xc591f61c0c001db6,0x6a0a843473b8bc3c,0x818003b6c1226360,0x13c73b8bc3b23ec3,0xb048ea3a3606a0a8,0x6a0a813c575f6ed,0x6ad0edb0490a3a36,0x1a3a3606a0a83346,0xab23ec4e1c00304a,0x68e8d81a82a06f19,0xde39d5d7dbb6c128,0x825291d1b0350540,0xa813c3ef342376d,0x4edb04c123a3606a,0xa3606a0a823c3ef3,0xdee6ac8edb12c123,0x8e8d81a82a04f1c3,0x4f15d7dbb6d1304,0x6d73048e8d81a82a,0x81a82a06f15d7dbb,0xfbcd3b6d93048e8d,0x1d1b03505409e386,0x1f79a76dc0609])
def b237 : List Row := rowsPacked 22 (limbs64 [0x824746c0d4150378,0x6f1ceaebeddb76d,0x8edb048e8d81a82a,0x50540de3875dcebc,0xfb7e1db6091d1b03,0x3606a0a81bc73aba,0x7575f70f3b6c123a,0x24746c0d4150278e,0x50278aebee2876d8,0x2b76d824746c0d41,0x6c0d4150378aebee,0xd7d9223876d82474,0x48e8d81a82a08f15,0x7df9cfbcd4b2edb0,0xc123a3606a0a813c,0xa81bc575f730bb6,0x53abb6c123a3606a,0xc0d4150568e1bef3,0x66ac891791824746,0x8d81a82a0ed1c3db,0xfb0e04800edb448e,0xd4150668e770ec8,0xec380076dc04746c,0x3505415a3879ab23,0x7ad3565976d1d1b0,0x606a0a84b47979cf,0x1cc05003b6c12423,0x568f2f1f83bdcc59,0x76d824a06c0d4150,0xa04f154718dc3800,0x3cedb04940d81a82,0xd81a82a04f14f71c,0x14f71c3cedb04a18,0xb04a18d81a82a08f,0xb473b8b5d7dc70ed,0x3cc12863606a0a82,0x668aa38c6e1c004,0x8e18250c6c0d415,0xde2c8fb1d0dc380,0xd825b14a1b035054,0x575f61776])
def t231 : BT := .nd (blockTree b236) [8,63,1986,30852,260492,860688,1721376] (blockTree b237)
def b238 : List Row := rowsPacked 22 (limbs64 [0x825286c0d4150378,0x12d15d7d85e3876d,0xedb04ac8d81a82a,0x8e1d51c61c0c05c0,0x91b03505411e39dc,0x53dc617879db6095,0x5b06c0d4150868e7,0x647d870300076d82,0xd4150868e771787,0x8c380076d825d86c,0x478ef72387beaa3,0x876d825d86c0d415,0x5409e35b5d7d9223,0x879db609821b0350,0x1b03505409e29ee3,0xe2bafb8e1db60982,0xb625821b0350541d,0x25baa1106a0c879d,0x43606a0a833c736a,0x2ed90191c3b6c4b0,0x6a0a813c70f7d26,0x3dc70f3b6d130436,0x13043606a0a813c5,0xa813c575f71c3b6d,0xf3b6d73043606a0,0x3606a0a813c575f7,0xc575f71c3b6d7304,0x2e03043606a0a813,0xa0a813c53dc6edb9,0xc70f3b6e03043606,0x43606a0a813c53d,0x434575f71c3b6e03,0x3b6e4b043606a0a8,0xb91c3df551c62700,0x3043606a0a82bc77,0xc5d7575f71c3b6e9,0x821b03505409e39d,0x11e29ee3879db76d,0x1db76d821b035054,0x50678e7716bafb8e,0x1e791db6086c0d41,0xa8ba4b74f15832])
def b239 : List Row := rowsPacked 22 (limbs64 [0xdb6086c0d4150778,0xfcbb5d1583238791,0xd81a82a06f1c3813,0x14f71c3cfc3b6c10,0xd821b0350540de39,0xbc7229ee98a1f876,0xf0edb043606a0a82,0xa39dc8e2d75f71c3,0x176d821b03505419,0x8aa38c6e2b138020,0x9db6086c0d415056,0x4f154718dc4e0087,0xf3b6c10d81a82a0,0x1a82a0ef14f71c3d,0x7064450f3b6c10d8,0x9e1dce97316e9e2,0x21e76d821b035054,0x3505415e29ee38a,0xf6488e21e76d821b,0x1a82a06f1cee2d75,0xf71cb30f3b6c10d8,0x21b0350540de39d4,0x73a9ee39861e76d8,0xedb043606a0a81bc,0x578e753de93743c,0x5879db6086c0d415,0x3b473aa90f733a67,0x444edb043606a0a8,0x391c3aa398300700,0x76d821b0350541da,0xcd53dd2371380228,0xc10d81a82a0ed1c8,0x35647d8dc0115bb6,0x6c0d4150968e770f,0xb89c0e008c5db608,0x10d1cee2edaa3021,0x11c3b6c10d81a82a,0xee2f0ec8fb1d0dc0,0x6c10d81a82a06f1c,0x1e2bafb1cc711c3b,0x3876d821b0350541,0x478aebec90398e6,0xe8e1db6086c0d415,0x2bafb240e63])
def t232 : BT := .nd (blockTree b238) [8,63,1986,30852,860688,1721376,1721407,1824063] (blockTree b239)
def t233 : BT := .nd t231 [8,63,1986,30852,524288,860688,1721376,1824040] t232
def t234 : BT := .nd t230 [8,63,1986,30852,233791,860688,1721376,2057776] t233
def t235 : BT := .nd t227 [8,63,1986,30852,233736,860688,1721407,2097088] t234
def b240 : List Row := rowsPacked 23 (limbs64 [0xdb6086c0d4150578,0xbabafb240e64a8e1,0xdb043606a0a823c6,0x1cee2d75f72cc70e,0x3b6c10d81a82a04f,0x82a0af15d7dcc31c,0x14eb1c3b6c10d81a,0x150278e1d9220918,0xe8a8e1db6086c0d4,0x86c0d4150868aebe,0x7d8e80e008e5db60,0x4150868e77178764,0x6e008f9db6086c0d,0x68e772387647d8e8,0x29db6086c0d41508,0x178754718e86e009,0x86c0d4150668e77,0x8e1d51c60095ddb6,0x21b03505439a39dc,0xc1806010021e7918,0x94f1e0b03a180983,0xc0d4150368e1ec2a,0x70ea884889e46086,0xf23043606a0a81b4,0x542963876448c70,0x80200805821b035,0x5828138803a16098,0x79821b03505425a0,0x753de83713802598,0x6a0a8334797c9cde,0xe120043cedb44360,0xa82a10d154718dc4,0x848011c3b6d10d81,0xed1cee1d91f63a1b,0xedb92e00d81a82a0,0xe470ea8e31387000,0xdb7006c0d4150568,0xd154718dc4e00879,0xc3b6e00d81a82a0e,0x2f0ec8fb1d0dc011,0xe76c6c0d4150768e,0xd4f7a09c38009661,0x63606a0a82347979,0x739ef5a6acb31c3b,0x2cc3c3606a0a822c,0x82a12d1e5e707401,0x3000edb04758da1a,0x9dc5b24086e1c0c0,0x3])
def b241 : List Row := rowsPacked 22 (limbs64 [0x823ac700d4150868,0x87647d860080076d,0x730d4150868f2f17,0x2575acc876d823ac,0x151178f2f278dc5e,0x1db608eb1f4750d4,0xa341709c480c0200,0x2af3f2c902231107,0xa86a0a82bc65320d,0xda018edb048e9d63,0x4350541de387262e,0xba0c76da2608eb1d,0x833c70ea32681176,0xbb6c11d63a86a0a,0x470ea3262eda0193,0x6d11d63a86a0a85b,0xc350c0300802003b,0x540de3995db40f06,0x76d823acb0200350,0x6a0a84b4575f60e,0x1e0e003b6c116040,0x78e7723875471848,0x91d3ac800d41504,0xde3675d7d839db6,0xda2608eb20035054,0xa0a81bc575f60e76,0x1d30bb6c11d64006,0x800d4150b68aebec,0x903c1c0076da23ac,0x3b87647d87c38180,0x13044006a0a85347,0xf0e0481e0e003b6d,0x2a0ed1c8e1d51c61,0x1cfc3b6c11001a8,0x868f172b90d6a4b2,0x985db608800d4150,0x70ea8e30903c1c00,0x688800d4150c58e7,0x903c1c0200801db,0xde05828138803a13,0xa2608eb27c350540,0xa8434575f60e76d,0xf003b6d13044f86a,0xc717875471870240,0x48e9d65386a0a823,0xd1d9dabed3eedb0,0xedb04759601a82a1,0xe2f0ec8fb0e06000,0x681821a82a06f1ce,0x2bafb073b6c11d6])
def t236 : BT := .nd (blockTree b240) [8,63,1986,30860,233736,860688,1721376] (blockTree b241)
def b242 : List Row := rowsPacked 22 (limbs64 [0x823acc10d4150378,0x6f15d7d839db689,0x2edb04759821a82a,0x50540de2bafb074c,0xe76d82474eb3383,0x6806a0a84343ed3e,0xec3818003b6c11d6,0xa81bc73b8bc3b23,0xd30bb6c11d67086a,0x10d4150768aebec1,0x8481e00985db608e,0xa0a81bc73b87647d,0x1cedb048e9d67586,0xeb0d4150378aebec,0xd7d839db689823ac,0x4759d61a82a06f15,0x9e2bafb074c2edb0,0x82474fa3ac350541,0x4d262ed902e0c76d,0x8fa3ac3505419e3,0xdb208c2e0c76da26,0xa3ac3505415e24c5,0xd902e0c985db608f,0x9d61a82a04f1262e,0xf0fb4fbb6c123a8e,0x12428e9d61a82a04,0xa82a0cd15d4fbb6c,0x83c00c12868e9d61,0xa0a823c575f69f13,0x3eedb04a1a3a7586,0x1a82a06f1cee2bed,0xf11bb6c12948e9d6,0xd3ac3505409e1f69,0x1e1f69f76d826091,0x896091d3ac350541,0x278e1ef93f6476d,0xb68982474eb0d415,0xb0d4150478aebedd,0x7d839db6b982474e,0x3ac350540de3675d,0xdf69f76db26091d,0x7])
def b243 : List Row := rowsPacked 22 (limbs64 [0x82474eb0d4150868,0x875d7da7c1e0076d,0xeb0d4150478e7717,0x57da7ddb76d82474,0xd3ac350540de39dc,0x70ebb2c791db6091,0xc123a7586a0a81bc,0x578e2d75f6fc3b6,0xe76d82474eb0d415,0x1bc73b8b5d7d83a1,0x3b6c123a7586a0a8,0x4150278e2bed3f14,0x7e2b76d82474eb0d,0x74eb0d41504787da,0xafb2403a3876d824,0x91d3ac3505411e2b,0xe7715f69f965db60,0x82474eb0d4150278,0x150378aebee6176d,0xe7576d82474eb0d4,0x61a82a08d1c37da7,0xaea7d22f23048e9d,0x8e9d61a82a0ed1c3,0xbafb4f83c00edb80,0xeb0d4150468e2f0e,0x73dda49f965db474,0x24e0eb0d4150768e,0x1c7e2b5a92c876d8,0x67586a0a83b472b9,0x870240f00344c128,0xc350540de2c8fb13,0xbafb76da2609433a,0x867586a0a81bc716,0x8e2d25acfc3b6c12,0xd8250ceb0d415047,0xda39dc5aebee6176,0xf8609433ac350541,0xcae471f8b75a4b5d,0x4a19d61a82a0ed1,0x91f61c0903c0130b,0x28eb0d4150378e2d,0x15d7d85ddb609575])
def t237 : BT := .nd (blockTree b242) [8,63,1986,233736,260492,860688,1236463,1721376] (blockTree b243)
def t238 : BT := .nd t236 [8,63,1986,131072,233736,260492,860688,1721376] t237
def b244 : List Row := rowsPacked 23 (limbs64 [0x82528eb0d4150378,0x8f15d7d85e6176d,0x6d1304aa9d61a82a,0xa843473abafb0bbb,0x3b6c12ae7586a0,0x73b8bc3b23ec240f,0xc12fe7586a0a813c,0xa83b4575f730bb6,0xf004c2edafe7586a,0x9e39dc3b23ec240,0xda2609823ac35054,0xc3505409e2bafb76,0xbafb985db609823a,0x25823ac350541de2,0x62ed901c0c76da26,0x586a0a83bc70ea32,0x381930bb6c4b047,0x50278e1d464c5db2,0xdb689a2608eb0d41,0xeb0d4150878aebed,0xd0e031db695a2608,0xde3875193408bb5,0xdae689823ac35054,0xa0a81bc575f60e76,0xf6edb64d13047586,0xeb0d4150278e1d75,0x8aebeddb6dda2608,0x1a2608eb0d415027,0x4150868aebeddb70,0x1e0076da2608eb0d,0x78e2f0ec8fb0e048,0x6da2608eb0d41503,0x2a14f1c5aebeddb7,0x3c8edb44c11d61a8,0x9fe5dae8ec381706,0x61a82a06f1c3a8c0,0x5d7dbf0edb44c11d,0x823ac350540de38b,0xc716bafb879db689,0x6d13047586a0a823,0x6f15d7d9201d1c3b,0xedb44c11d61a82a0,0x540de38b5d7dcb2,0xb96ddb689823ac35,0x716baf])
def b245 : List Row := rowsPacked 22 (limbs64 [0xa2608eb0d4150678,0x9220e648c0a7576d,0x8eb0d4150668e1d,0x6b22443817791a26,0x23ac350540de387b,0x575f60e76db26b98,0xd73047586a0a81bc,0x968aebec1d30bb6,0x76db2608eb0d415,0x2efb875d7da7c1e0,0x11d61a82a0ed1dee,0x61c0903c00edb6ec,0xb0d4150278e1d91f,0xaebee6176dc0608e,0xd3608eb0d4150478,0xe39dacaebee6176d,0xb76d823ac350540d,0xa81bc71692d67e1d,0x30bb6edb047586a0,0xd4150878e7575f7,0x4831f8791db608eb,0xe391b4f05459059a,0x476d823ac3505421,0x4ff2ed74560c985e,0xb0d4150768e1d460,0xb5a92c87e1db608e,0xa0a81bc72b91c7e2,0xad0f3f0edb047586,0xeb0d4150578e2d25,0x5a4b5a597e1db608,0x586a0a833c73b91c,0xd75f730bf0edb047,0xa0a81bc73b95c8e2,0xad1443cedb047586,0xeb0d4150378e2d25,0xeaebee61879db608,0x6c11d61a82a08d1c,0xed1c56b3213f143b,0x15bb6c11d61a82a0,0xe770ebafb4f83c01,0xdb608eb0d4150478,0xe2bafb1c83a618e1,0x976d823ac3505415,0x1cee471692d696e5])
def t239 : BT := .nd (blockTree b244) [8,63,1986,233736,860688,883348,1721376,2066299] (blockTree b245)
def b246 : List Row := rowsPacked 22 (limbs64 [0xdb608eb0d4150768,0x91e0e2b5a92c896d,0x47586a0a83b473b,0x23ec240f004c2edb,0xac3505409e39dc3b,0x2bafb9866176d823,0x76d823ac350540de,0x813c6a2bafb98a61,0x1cc2edb047586a0a,0x586a0a813c575f73,0x575f7324c2edb047,0xedb047586a0a81bc,0x678d6575f7344c2,0x5985db608eb0d415,0x8e1d9220e648c0a7,0x5db608eb0d415027,0x4150768aebee8a98,0x1e0098ddb608eb0d,0x83b473b87647d848,0x4c8edb047586a0a,0xa39dc3b23ec240f0,0x876d823ac350541d,0xee1d29ac12078026,0x8c11d61a82a08d1c,0xed1c3db5912330bc,0xedb44c49d61a82a1,0x903c1c0c0280800,0xefabb641e0d86a13,0x688eb0d4150868e6,0xfb138481e0076dc0,0xd4150968e2f0ec8,0x481e007e1db688eb,0xd1f3e55760437138,0xcbb6d11d61a82a10,0xec206e270903c012,0x11d61a82a10d1cea,0x6370903c0130bb6d,0xa82a0ed1cee1d91f,0x52590fc3b6e01d61,0x50668e57238fc56b,0x985db700eb0d41,0x425a387647d8481e,0x2597e1db3ac3505,0x9dcada525ae12078,0xb67586a0a8334763,0x1f29ad49644b6fc3,0x1cef])
def b247 : List Row := rowsPacked 22 (limbs64 [0x5976ceb0d4150568,0xd1e5e73deb4d5986,0xdb44c11f41a82a10,0xd91cc180b81000e,0x11f41a82a0ad1c7e,0x1c7a4d09dcfc3b6c,0xd823e8350541da39,0xd91cc18020026176,0x23a1a82a10d1e5e0,0x9d8109c00fc3b6c1,0x82a0ad1f7f0f1f91,0x9c010f3b6c123a1a,0x350541da1f75d4f8,0xa1d0023876d82474,0x2a0cd1cee2f0ebb9,0x80130bb6c123a1a8,0xa833473b875d4f84,0x43cedb44c106a0,0xa10d154718dc4e12,0x11c3b6d13041a82,0xc5e1d91f63a1b848,0xf0edb041a82a0cd1,0x8b91496b870010f3,0xc3b6c106a0a82347,0x33472b919a64450f,0x470fc3b6c106a0a8,0xad1cae4715ad4964,0x1443cedb041a82a0,0x415a1ad494f87001,0x261879db6083505,0xa83b4551c6270e0,0x7004c31c3b6c106a,0x21a39dc3b23ec542,0x1db608eb1b036054,0x1cee1d91f6180780,0x8eb1b03705421a3c,0xd75f69d0c001db60,0x3905421a39dc5e1,0x240c001db608eb1b,0x41da3cbc5e1d91f6,0x1db608eb1b03c05,0xf1e5f06c2baba0c0,0x11d63e8d82102a16,0x481bec6c24003b6c,0x29e38793a6d09a56,0xd8241ceb1b042054,0x53b024b9146c0076,0x2acd26430])
def t240 : BT := .nd (blockTree b246) [8,63,1986,233736,1721376,2057776,2064052] (blockTree b247)
def t241 : BT := .nd t239 [8,63,1986,233736,860688,1721376,2057776,2066299] t240
def t242 : BT := .nd t238 [8,63,1986,233736,524288,860688,883348,1721376] t241
def b248 : List Row := rowsPacked 23 (limbs64 [0x823ac6c108150978,0xdd3f635d001ee76d,0xa84bc66acec360a,0xb3abb6c11d636084,0xab959204d26427cb,0xc1284305409e3879,0x9e2bafb76d823ac6,0x8241ceb1b0430540,0x4305409e1f69776d,0x65d9d5db608eb1b0,0xceb1b0470540de1f,0x34785f69776d8241,0xb6c11d6360940a84,0x8bc3aebef0018003,0xd82a09e0a81bc73b,0x8ecd75f6edb04758,0x9073ac6c13c15047,0xde3b3b57da5ddb60,0xdb608eb1b04f0540,0xa82b46d5f65d9d5,0xdca3b6c11d6360a8,0x64150278ee70fb35,0xbeddb608eb1b0611,0x3ac6c164150278ae,0x2787da5ddb60907,0x576d823ac6c16415,0xc1841507687d9767,0x3ec300076d823ac6,0x60a81bc73b8bc3b2,0xbb3abb6c11d6360d,0x6c1b0150278d53ec,0x87da5ddb609073ac,0xd823ac6c1b015027,0x1503787d9767576,0xa1db609073ac751b,0xea3602a08f1b64bd,0xb02d04eaedb04758,0x63e8d80a81bc70eb,0x8824616edb04839d,0x823ac7d1b0150678,0x7a20ff733edee76d,0xac7d1b0150478e1d,0xe648c2e7576d823,0x22])
def b249 : List Row := rowsPacked 22 (limbs64 [0xeb260801b0150278,0x150668aebeddb608,0x60076d82260801b0,0x5409e39dc8e1d51c,0x76d8241ceb2006c0,0x2006c05409e1f697,0xa1f65d9d5db608eb,0x576d822006c05419,0x8e772387717496e7,0x9073ac8d1b015037,0xa0ed1a77da5ddb60,0xedb04759303602,0x58e771787647d860,0x1db608981b01503,0x823602a04f0320b0,0x15d7dbb6c11d6641,0x20e759823602a06f,0x409e3d55d7dbb6c1,0xd5db608eb3046c05,0x146c05415e1f65d9,0x92efb76d8241ceb3,0x3602a0ed1e4efed,0x7d86000edb047599,0x150278e77178764,0x767576d823ace71b,0x8e71b01506687d9,0x5e1dca045d9d5db6,0xb3ac6c05409e39dc,0x9e1f75d76d8241ce,0xdb608eb3ac6c0540,0x6c05411e1f65d9d5,0xb6476d8241cfa3ac,0xb1b0150478d325cb,0x815ca7576d823e8e,0x3ac6c05409e2baee,0xe1f69776d8241d07,0x242d073ac6c0540d,0xa81bc545f69776d8,0xedb048ea0e758d80,0xf4575f6])
def t243 : BT := .nd (blockTree b248) [8,63,30852,32710,233736,860688,1722338] (blockTree b249)
def b250 : List Row := rowsPacked 22 (limbs64 [0x4341ceb1b0150368,0xa823c5752e00609,0xeedb04a1a0e758d8,0x602a06f1cee2bed2,0x11bb6c1294839d63,0x3ac6c05409e1f697,0xe1f69776d8260907,0x9609073ac6c05411,0x378db69d2f6476d8,0x6498241ceb1b0150,0x2a04f11048c09db,0xbbb6d1304839d636,0x39d63602a04f0fb4,0x4f0fbaebb6d73048,0xd8304839d63602a0,0x3602a04f0fb4bbb6,0xb4bbb6e0304839d6,0x4839d63602a0cd0f,0xb8bb6aea5c00edb0,0x20e758d80a823c73,0xcee2bed2eedbb6c1,0x4839d63602a06f1,0x19e36d5d4bbc8edb,0x9db609073ac6c054,0x38764883fd6efb7b,0x609073ac6c05411e,0x78e7715f6977e1db,0x6d8241ceb1b01506,0x57539dc57dd761e7,0x241ceb1b0150278f,0x502787da5e2476d8,0x3176d8241ceb1b01,0xeb1b01503787da5e,0xbae93a3876d8241c,0x4839d63602a08f0f,0x73b8afb4bcb2edb0,0xc120e758d80a813c,0xa823c3ed2f30bb6,0x53abb6c120e758d8,0x164882460])
def b251 : List Row := rowsPacked 22 (limbs64 [0x8241ceb1b0150368,0xa82b470eba97791,0x7003b6d120e758d8,0xb0150568e76daba9,0x52e0076dc041ceb1,0x63602a06d1c5db57,0xe75692f2cbb6839d,0x82474eb1b0150278,0x1504782ebee7576d,0x67576d8250ceb1b0,0xc05411a39dc57d97,0x8117675609433ac6,0x3ac6c05409e38772,0xe2bafb76d825414a,0xb6094a3ac6c05409,0xc05419a1f65d9d5d,0x7d801db609503ac6,0x150378e77178764,0x767576d82604eb1b,0xd63602a04f1ab7d9,0xfb2eceaedb04c11,0xb12c11d63602a08f,0x3c70ebb02b94eaed,0xb6c9304758d80a83,0xebf107fb99f6f73,0x9304758d80a823c7,0x11073246053abb6c,0x324c11d63602a0ad,0x9e383c393409f6f7,0xdb689823ac6c0540,0x6c05409e0bafb9d5,0x65d9d5db6b9823ac,0x1823ac6c05409e1f,0x41de1f65d9d5db70,0xd5db759823ac6c05,0x3b8b107fb98bafb9,0xb304758d80a82347,0x23c73b8b027dceae,0xbb6edb04758d80a8,0x1cee2becbb3a])
def t244 : BT := .nd (blockTree b250) [8,63,30852,233736,235466,860688,1721376,2097088] (blockTree b251)
def t245 : BT := .nd t243 [8,63,30852,233736,235466,262094,860688,1721376] t244
def b252 : List Row := rowsPacked 22 (limbs64 [0xdb608eb1b0150778,0x4204e65c3ee757b9,0xd63602a08f1c3b94,0xafb2eceafc3b6c11,0x4758d80a823c73b8,0xe2975f73ac3cedb0,0xc11d63602a0cd1ce,0x8bb67da5cbb18bb6,0x4758d80a813c73b,0x23c3ecbb3ac70edb,0xcb2edb04758d80a8,0xa04f1cee2becbb3a,0xeb30bb6c11d63602,0xd63602a0cd0fb2ec,0x3b9408bb3abb6c11,0x58d80a82bc73b8bc,0x246053aceaedb047,0xc6c05415e2e51073,0xe5029da7576d823a,0x3602a0cf1b1b6bba,0x185cf33abb6c11d6,0x2a0af1aab9441cc9,0x4f73abb6c11d6360,0x50678b9441dc9181,0x7d9d5db608eb1b01,0x78d5dca20e648c0a,0xd5db608eb1b01504,0x11e2e5107340a819,0xe7576d823ac6c054,0x50278e1db6bb72a1,0x8a9d5db608eb1b01,0xeb1b01508687d976,0x11740e009eddb608,0x150468e771787728,0x25d9d5e4608eb1b0,0xb1b0150468e1dc92,0xf0604b69d5ee608e,0x688eb1b0150568e1,0xcee1dca045d9d5db,0xb6e01d63602a0ad1,0xa38bc3b9408bb3ab,0x5965db3ac6c05411,0x3caf72e3567])
def b253 : List Row := rowsPacked 22 (limbs64 [0x92609071b0150768,0xbbc5db546040076d,0x4838d80a833479b,0xb69d2f5d003b6d73,0x120e3602a12d1c5d,0x751200fc011c3b6c,0x5421a39dc5db559f,0x8027576d8241c6c0,0x39dc5db5fa049703,0x76d824746c05411a,0x40da39dc3cd17675,0x6e75879db6086c05,0x43602a0cd171749,0x3b9408bb3ac70edb,0x39d60a83b473b8bc,0xac8fb003b6c123a8,0xb05415a39dc5e1e9,0x4b801db6898241ce,0x9d60a82347176d5d,0x8a97a53f0edb0483,0x4839d60a82b472b,0x76daba97004c2edb,0xb6091d3ac150568e,0x1cee2f0cba9f9d5d,0xbb6d13047582a0ad,0x9a38bc3b9408bb3a,0x757e1db608eb0541,0x68e5723c0d62cb22,0xd66176d823ac1505,0xed1cee1dca045d9,0x8edb04839f4758d8,0x8f47539dc5b23ec0,0x5db608fa3ac6c066,0x39dc57dca40e049d,0x9d5db608eb1b021a,0xb6974863a1381a87,0xd41500429e79dc5,0x441e0376d823ac6c,0x9dc5b2408982f130,0xac6c0d4150081de7,0x3b23ec1e0076d823,0xa82a0203bcf839dc,0x83c00edb04758d81,0x70779e771787647d,0xdb608eb1b0350540,0xe5e2f0ec8fb07801,0x1])
def t246 : BT := .nd (blockTree b252) [8,63,30852,233791,860688,1721376,2095165] (blockTree b253)
def b254 : List Row := rowsPacked 22 (limbs64 [0xeb1b035054150679,0x82c95d26801db608,0xb0420d4151479f2f,0xa0200801db608eb1,0x7120803a180b0541,0x311478381b0b0502,0xc350542de496472,0xc1c0076d823ac6c1,0xbc3b23ec4e240903,0x82786a0a85bcf3b8,0x783800edb04758d,0x71787647d89c4812,0x1b0590d4150b79e7,0x240f07001db608eb,0xcee2f0ec8fb13890,0xd6360d81a82a12f3,0x38902a12003b6c11,0x150e79e770ec8fb1,0x1db608eb1d46c0d4,0xa441207c18050100,0x9f2f136b5db412c8,0x8eb2006c0d4150c7,0x89038180b801db60,0x79dc5e1d91f62b13,0x608801b03505439a,0xb858260200801db,0xe06e2c140743818,0x3046c0d4150b791e,0x38180b801db608eb,0xcee2f0ec8fb13890,0xd6758d81a82a14f3,0xf8703017003b6c11,0x26f3cee2f0ec8fb0,0x6c11f4758d81a82a,0x60f068300c02003b,0x51b0ac48230f8602,0x31e7cbe0b2574964,0xd82474eb1b035054,0xc3e1c0c054240076,0xe69e770ec8fb1589,0x609433ac6c0d4150,0x8703016098080200,0x47838160a04e200e,0x50ceb1b03505425e,0x2b13870300076d82,0x82a16f3647d9288c,0x3b6c1294758d81a,0x91f6271208c38180,0x3505425e79dc5e1d,0x76d82608eb1b0,0x5e1d91f62b138703,0x4758d81a82a26f3c,0x8300e02003b6c4b0,0x4883b0e870301709,0x1cddf6d6bb642591,0x8eb1b03505431e7c,0xc054240076da260,0xd91f63b1b8ac4e1c,0x3ac6c0d4150c79e1,0x38180b801db6b982,0xc5e1efac8fb1d8dc,0xeb1b0350542de7bd,0x3870300076dc0608,0x1787647d8ec6e2b1,0x11d63606a0a8734f,0x80b04c0401003b6c,0xc0dc582810074381,0x3c1])
def b255 : List Row := rowsPacked 22 (limbs64 [0x823ac6c0d4151379,0x3c180801001e476d,0x7628120743818098,0xc3d8592ba4b250f0,0x4758d81a82a18f3,0x30dc3818003f0edb,0x83bfc4e2d76044a2,0x11d63606a0a84bcf,0xe1f0e060010f3b6c,0x5439e6c8fb251186,0x8e1db608eb1b0350,0x9208c1f0e0602e00,0x79dc5e1d91f64a24,0x608eb1b03505431e,0x461b8703000965db,0xf2f939bceaec2c94,0x823ac6c0d4150b79,0x703015090026176d,0xf3cee1d91f64a230,0xdb04758d81a82a1a,0xe0e0602808004eae,0x771604fb1d0dc541,0x23ac6c0d4150b69e,0x8130781c04007918,0x7b4f0c7828120743,0x3b6d11d63606a0a8,0x301609848040100,0x8381b8b050200e87,0xeb1b03505439a47,0x58260200801db70,0x6e2c140803a1c0c,0xc6c0d41506691e0e,0x140703000965db3a,0x1b03505425a7cbce,0x260501001db608fa,0x86b48f0582410058,0x3b6c123a3606a0a,0x803a1c0b04c04010,0xd691e0e06e2c140,0x879db6086c0d415,0x38803a1609808020,0x1cd23c1c0dc58281,0x11c3b6c10d81a82a,0x7100742c13010040,0x48f074381b8b0502,0x6c123a7586a0a86b,0xa160983c0401003b,0x91e0e06e2c140803,0xda2608eb0d4150f6,0x8261207808020076,0x37160a0401d0e05,0x47586a0a83348f07,0x8a0240f003f0edb0,0x1d61a82a1cd3e0e2,0xf010040130bb6c1,0x1409c401d0b04c24,0x8d80a80b48f0702c,0x69003b6c120e75,0xa9d5db608eb1b015,0xd823ac6c0d4150e6,0x301609808020076,0x8381b8b050200e87,0x7])
def t247 : BT := .nd (blockTree b254) [9,63,1986,30852,233736,860688,1721376,1721376] (blockTree b255)
def t248 : BT := .nd t246 [9,32,63,1986,30852,233736,860688,1721376] t247
def t249 : BT := .nd t245 [8,63,30852,233736,860688,1721376,1721407,2095165] t248
def t250 : BT := .nd t242 [8,63,2047,30852,233736,860688,862162,1721376] t249
def t251 : BT := .nd t235 [8,63,1986,30852,860688,1721376,1863415,1928951] t250
def t252 : BT := .nd t220 [8,63,1986,30852,233480,860688,1721376,2095165] t251
def t253 : BT := .nd t189 [7,63,30852,591810,860688,1721376] t252
def t254 : BT := .nd t126 [7,63,1986,30852,860688,1339127,1721376] t253
def mT : BT := t254
def mP := bigStep M_ Y_ PD_ PM_ G_ mT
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
theorem cb128 : Covered mP (blockTree b128) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb129 : Covered mP (blockTree b129) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb130 : Covered mP (blockTree b130) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb131 : Covered mP (blockTree b131) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb132 : Covered mP (blockTree b132) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb133 : Covered mP (blockTree b133) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb134 : Covered mP (blockTree b134) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb135 : Covered mP (blockTree b135) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb136 : Covered mP (blockTree b136) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb137 : Covered mP (blockTree b137) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb138 : Covered mP (blockTree b138) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb139 : Covered mP (blockTree b139) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb140 : Covered mP (blockTree b140) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb141 : Covered mP (blockTree b141) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb142 : Covered mP (blockTree b142) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb143 : Covered mP (blockTree b143) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb144 : Covered mP (blockTree b144) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb145 : Covered mP (blockTree b145) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb146 : Covered mP (blockTree b146) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb147 : Covered mP (blockTree b147) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb148 : Covered mP (blockTree b148) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb149 : Covered mP (blockTree b149) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb150 : Covered mP (blockTree b150) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb151 : Covered mP (blockTree b151) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb152 : Covered mP (blockTree b152) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb153 : Covered mP (blockTree b153) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb154 : Covered mP (blockTree b154) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb155 : Covered mP (blockTree b155) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb156 : Covered mP (blockTree b156) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb157 : Covered mP (blockTree b157) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb158 : Covered mP (blockTree b158) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb159 : Covered mP (blockTree b159) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb160 : Covered mP (blockTree b160) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb161 : Covered mP (blockTree b161) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb162 : Covered mP (blockTree b162) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb163 : Covered mP (blockTree b163) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb164 : Covered mP (blockTree b164) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb165 : Covered mP (blockTree b165) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb166 : Covered mP (blockTree b166) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb167 : Covered mP (blockTree b167) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb168 : Covered mP (blockTree b168) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb169 : Covered mP (blockTree b169) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb170 : Covered mP (blockTree b170) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb171 : Covered mP (blockTree b171) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb172 : Covered mP (blockTree b172) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb173 : Covered mP (blockTree b173) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb174 : Covered mP (blockTree b174) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb175 : Covered mP (blockTree b175) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb176 : Covered mP (blockTree b176) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb177 : Covered mP (blockTree b177) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb178 : Covered mP (blockTree b178) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb179 : Covered mP (blockTree b179) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb180 : Covered mP (blockTree b180) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb181 : Covered mP (blockTree b181) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb182 : Covered mP (blockTree b182) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb183 : Covered mP (blockTree b183) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb184 : Covered mP (blockTree b184) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb185 : Covered mP (blockTree b185) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb186 : Covered mP (blockTree b186) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb187 : Covered mP (blockTree b187) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb188 : Covered mP (blockTree b188) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb189 : Covered mP (blockTree b189) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb190 : Covered mP (blockTree b190) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb191 : Covered mP (blockTree b191) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb192 : Covered mP (blockTree b192) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb193 : Covered mP (blockTree b193) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb194 : Covered mP (blockTree b194) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb195 : Covered mP (blockTree b195) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb196 : Covered mP (blockTree b196) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb197 : Covered mP (blockTree b197) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb198 : Covered mP (blockTree b198) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb199 : Covered mP (blockTree b199) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb200 : Covered mP (blockTree b200) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb201 : Covered mP (blockTree b201) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb202 : Covered mP (blockTree b202) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb203 : Covered mP (blockTree b203) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb204 : Covered mP (blockTree b204) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb205 : Covered mP (blockTree b205) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb206 : Covered mP (blockTree b206) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb207 : Covered mP (blockTree b207) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb208 : Covered mP (blockTree b208) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb209 : Covered mP (blockTree b209) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb210 : Covered mP (blockTree b210) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb211 : Covered mP (blockTree b211) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb212 : Covered mP (blockTree b212) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb213 : Covered mP (blockTree b213) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb214 : Covered mP (blockTree b214) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb215 : Covered mP (blockTree b215) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb216 : Covered mP (blockTree b216) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb217 : Covered mP (blockTree b217) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb218 : Covered mP (blockTree b218) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb219 : Covered mP (blockTree b219) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb220 : Covered mP (blockTree b220) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb221 : Covered mP (blockTree b221) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb222 : Covered mP (blockTree b222) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb223 : Covered mP (blockTree b223) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb224 : Covered mP (blockTree b224) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb225 : Covered mP (blockTree b225) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb226 : Covered mP (blockTree b226) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb227 : Covered mP (blockTree b227) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb228 : Covered mP (blockTree b228) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb229 : Covered mP (blockTree b229) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb230 : Covered mP (blockTree b230) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb231 : Covered mP (blockTree b231) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb232 : Covered mP (blockTree b232) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb233 : Covered mP (blockTree b233) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb234 : Covered mP (blockTree b234) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb235 : Covered mP (blockTree b235) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb236 : Covered mP (blockTree b236) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb237 : Covered mP (blockTree b237) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb238 : Covered mP (blockTree b238) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb239 : Covered mP (blockTree b239) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb240 : Covered mP (blockTree b240) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb241 : Covered mP (blockTree b241) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb242 : Covered mP (blockTree b242) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb243 : Covered mP (blockTree b243) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb244 : Covered mP (blockTree b244) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb245 : Covered mP (blockTree b245) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb246 : Covered mP (blockTree b246) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb247 : Covered mP (blockTree b247) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb248 : Covered mP (blockTree b248) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb249 : Covered mP (blockTree b249) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb250 : Covered mP (blockTree b250) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb251 : Covered mP (blockTree b251) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb252 : Covered mP (blockTree b252) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb253 : Covered mP (blockTree b253) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb254 : Covered mP (blockTree b254) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb255 : Covered mP (blockTree b255) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct0 : Covered mP t0 := coveredNode cb0 cb1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct1 : Covered mP t1 := coveredNode cb2 cb3 (h := [(1024,166255),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct2 : Covered mP t2 := coveredNode ct0 ct1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct3 : Covered mP t3 := coveredNode cb4 cb5 (h := [(72,0)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct4 : Covered mP t4 := coveredNode cb6 cb7 (h := [(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct5 : Covered mP t5 := coveredNode ct3 ct4 (h := [(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct6 : Covered mP t6 := coveredNode ct2 ct5 (h := [(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct7 : Covered mP t7 := coveredNode cb8 cb9 (h := [(1024,181442),(1024,181608)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct8 : Covered mP t8 := coveredNode cb10 cb11 (h := [(1024,345090),(1024,1362)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct9 : Covered mP t9 := coveredNode ct7 ct8 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct10 : Covered mP t10 := coveredNode cb12 cb13 (h := [(1024,1362)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct11 : Covered mP t11 := coveredNode cb14 cb15 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct12 : Covered mP t12 := coveredNode ct10 ct11 (h := [(1024,1362),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct13 : Covered mP t13 := coveredNode ct9 ct12 (h := [(1024,181442),(1024,279554)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct14 : Covered mP t14 := coveredNode ct6 ct13 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct15 : Covered mP t15 := coveredNode cb16 cb17 (h := [(1024,181602),(1024,361650)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct16 : Covered mP t16 := coveredNode cb18 cb19 (h := [(1024,345090),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct17 : Covered mP t17 := coveredNode ct15 ct16 (h := [(1024,181603),(1024,178594),(1024,362674)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct18 : Covered mP t18 := coveredNode cb20 cb21 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct19 : Covered mP t19 := coveredNode cb22 cb23 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct20 : Covered mP t20 := coveredNode ct18 ct19 (h := [(56,0),(72,0),(96,0),(128,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct21 : Covered mP t21 := coveredNode ct17 ct20 (h := [(1024,181603),(1024,345448),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct22 : Covered mP t22 := coveredNode cb24 cb25 (h := [(1024,115906)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct23 : Covered mP t23 := coveredNode cb26 cb27 (h := [(96,0),(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct24 : Covered mP t24 := coveredNode ct22 ct23 (h := [(1024,115906),(1024,116067)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct25 : Covered mP t25 := coveredNode cb28 cb29 (h := [(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct26 : Covered mP t26 := coveredNode cb30 cb31 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct27 : Covered mP t27 := coveredNode ct25 ct26 (h := [(1024,17602)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct28 : Covered mP t28 := coveredNode ct24 ct27 (h := [(96,0),(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct29 : Covered mP t29 := coveredNode ct21 ct28 (h := [(1024,181442),(1024,165231),(1024,166255),(1024,168303)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct30 : Covered mP t30 := coveredNode ct14 ct29 (h := [(1024,17602),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct31 : Covered mP t31 := coveredNode cb32 cb33 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct32 : Covered mP t32 := coveredNode cb34 cb35 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct33 : Covered mP t33 := coveredNode ct31 ct32 (h := [(1024,407557),(1024,4495)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct34 : Covered mP t34 := coveredNode cb36 cb37 (h := [(72,0),(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct35 : Covered mP t35 := coveredNode cb38 cb39 (h := [(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct36 : Covered mP t36 := coveredNode ct34 ct35 (h := [(72,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct37 : Covered mP t37 := coveredNode ct33 ct36 (h := [(1024,178370)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct38 : Covered mP t38 := coveredNode cb40 cb41 (h := [(1024,181506),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct39 : Covered mP t39 := coveredNode cb42 cb43 (h := [(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct40 : Covered mP t40 := coveredNode ct38 ct39 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct41 : Covered mP t41 := coveredNode cb44 cb45 (h := [(72,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct42 : Covered mP t42 := coveredNode cb46 cb47 (h := [(1024,178370),(1024,342018),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct43 : Covered mP t43 := coveredNode ct41 ct42 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct44 : Covered mP t44 := coveredNode ct40 ct43 (h := [(1024,100783),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct45 : Covered mP t45 := coveredNode ct37 ct44 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct46 : Covered mP t46 := coveredNode cb48 cb49 (h := [(2,0),(14,0),(1024,181442),(1024,345448),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct47 : Covered mP t47 := coveredNode cb50 cb51 (h := [(1024,165231)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct48 : Covered mP t48 := coveredNode ct46 ct47 (h := [(1024,178370),(1024,342018),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct49 : Covered mP t49 := coveredNode cb52 cb53 (h := [(96,0),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct50 : Covered mP t50 := coveredNode cb54 cb55 (h := [(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct51 : Covered mP t51 := coveredNode ct49 ct50 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct52 : Covered mP t52 := coveredNode ct48 ct51 (h := [(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct53 : Covered mP t53 := coveredNode cb56 cb57 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct54 : Covered mP t54 := coveredNode cb58 cb59 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct55 : Covered mP t55 := coveredNode ct53 ct54 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct56 : Covered mP t56 := coveredNode cb60 cb61 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct57 : Covered mP t57 := coveredNode cb62 cb63 (h := [(1024,181506),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct58 : Covered mP t58 := coveredNode ct56 ct57 (h := [(56,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct59 : Covered mP t59 := coveredNode ct55 ct58 (h := [(1024,1362),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct60 : Covered mP t60 := coveredNode ct52 ct59 (h := [(1024,362674)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct61 : Covered mP t61 := coveredNode ct45 ct60 (h := [(1024,181442),(1024,345090),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct62 : Covered mP t62 := coveredNode ct30 ct61 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct63 : Covered mP t63 := coveredNode cb64 cb65 (h := [(2,0),(1024,181442),(1024,345448),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct64 : Covered mP t64 := coveredNode cb66 cb67 (h := [(1024,1365),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct65 : Covered mP t65 := coveredNode ct63 ct64 (h := [(1024,348162),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct66 : Covered mP t66 := coveredNode cb68 cb69 (h := [(1024,348162),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct67 : Covered mP t67 := coveredNode cb70 cb71 (h := [(1024,184901),(1024,181635),(1024,362677)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct68 : Covered mP t68 := coveredNode ct66 ct67 (h := [(1024,181442),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct69 : Covered mP t69 := coveredNode ct65 ct68 (h := [(1024,1362),(1024,2481)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct70 : Covered mP t70 := coveredNode cb72 cb73 (h := [(1024,184514),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct71 : Covered mP t71 := coveredNode cb74 cb75 (h := [(1024,347560),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct72 : Covered mP t72 := coveredNode ct70 ct71 (h := [(1024,99666),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct73 : Covered mP t73 := coveredNode cb76 cb77 (h := [(1024,181635),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct74 : Covered mP t74 := coveredNode cb78 cb79 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct75 : Covered mP t75 := coveredNode ct73 ct74 (h := [(1024,184675),(1024,442467)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct76 : Covered mP t76 := coveredNode ct72 ct75 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct77 : Covered mP t77 := coveredNode ct69 ct76 (h := [(1024,21066),(1024,17800),(1024,367637)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct78 : Covered mP t78 := coveredNode cb80 cb81 (h := [(1024,165457),(1024,181603),(1024,178531),(1024,183651)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct79 : Covered mP t79 := coveredNode cb82 cb83 (h := [(1024,184514),(1024,345480)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct80 : Covered mP t80 := coveredNode ct78 ct79 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct81 : Covered mP t81 := coveredNode cb84 cb85 (h := [(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct82 : Covered mP t82 := coveredNode cb86 cb87 (h := [(1024,345186),(1024,329071)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct83 : Covered mP t83 := coveredNode ct81 ct82 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct84 : Covered mP t84 := coveredNode ct80 ct83 (h := [(1024,178370),(1024,178597),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct85 : Covered mP t85 := coveredNode cb88 cb89 (h := [(128,0),(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct86 : Covered mP t86 := coveredNode cb90 cb91 (h := [(1024,178597),(1024,184514),(1024,181442),(1024,184739),(1024,342440)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct87 : Covered mP t87 := coveredNode ct85 ct86 (h := [(1024,115906),(1024,374786),(1024,374978)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct88 : Covered mP t88 := coveredNode cb92 cb93 (h := [(1024,184901),(1024,20674)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct89 : Covered mP t89 := coveredNode cb94 cb95 (h := [(1024,166324),(1024,178597),(1024,165893),(1024,166321),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct90 : Covered mP t90 := coveredNode ct88 ct89 (h := [(1024,184514),(1024,115107),(1024,181442),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct91 : Covered mP t91 := coveredNode ct87 ct90 (h := [(1024,184514),(1024,181442),(1024,184707)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct92 : Covered mP t92 := coveredNode ct84 ct91 (h := [(1024,184514),(1024,181506),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct93 : Covered mP t93 := coveredNode ct77 ct92 (h := [(1024,165457),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct94 : Covered mP t94 := coveredNode cb96 cb97 (h := [(1024,181442),(1024,345090),(1025,100773),(1025,269738)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct95 : Covered mP t95 := coveredNode cb98 cb99 (h := [(96,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct96 : Covered mP t96 := coveredNode ct94 ct95 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct97 : Covered mP t97 := coveredNode cb100 cb101 (h := [(1024,181442),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct98 : Covered mP t98 := coveredNode cb102 cb103 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct99 : Covered mP t99 := coveredNode ct97 ct98 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct100 : Covered mP t100 := coveredNode ct96 ct99 (h := [(1024,181506),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct101 : Covered mP t101 := coveredNode cb104 cb105 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct102 : Covered mP t102 := coveredNode cb106 cb107 (h := [(1024,442467),(1024,181442),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct103 : Covered mP t103 := coveredNode ct101 ct102 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct104 : Covered mP t104 := coveredNode cb108 cb109 (h := [(1024,184514),(1024,181506)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct105 : Covered mP t105 := coveredNode cb110 cb111 (h := [(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct106 : Covered mP t106 := coveredNode ct104 ct105 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct107 : Covered mP t107 := coveredNode ct103 ct106 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct108 : Covered mP t108 := coveredNode ct100 ct107 (h := [(1024,181442),(1024,345250),(1024,345448),(1024,345681)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct109 : Covered mP t109 := coveredNode cb112 cb113 (h := [(1024,115906),(1024,279554)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct110 : Covered mP t110 := coveredNode cb114 cb115 (h := [(72,0),(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct111 : Covered mP t111 := coveredNode ct109 ct110 (h := [(1024,20682),(1024,181450),(1024,184675),(1024,217093),(1024,345093)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct112 : Covered mP t112 := coveredNode cb116 cb117 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct113 : Covered mP t113 := coveredNode cb118 cb119 (h := [(168,0),(1024,184514),(1024,367794)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct114 : Covered mP t114 := coveredNode ct112 ct113 (h := [(1024,184675),(1024,181506)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct115 : Covered mP t115 := coveredNode ct111 ct114 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct116 : Covered mP t116 := coveredNode cb120 cb121 (h := [(1024,181442),(1024,168367)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct117 : Covered mP t117 := coveredNode cb122 cb123 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct118 : Covered mP t118 := coveredNode ct116 ct117 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct119 : Covered mP t119 := coveredNode cb124 cb125 (h := [(1024,181603),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct120 : Covered mP t120 := coveredNode cb126 cb127 (h := [(1024,345090),(1024,1362),(1024,213578),(1024,214178),(1024,606402),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct121 : Covered mP t121 := coveredNode ct119 ct120 (h := [(57,0),(96,0),(1024,345448),(1024,1362),(1024,214178),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct122 : Covered mP t122 := coveredNode ct118 ct121 (h := [(1024,181442),(1024,345090),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct123 : Covered mP t123 := coveredNode ct115 ct122 (h := [(1024,181506),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct124 : Covered mP t124 := coveredNode ct108 ct123 (h := [(2,0),(22,0),(57,0),(73,0),(106,0),(129,0),(1024,20674),(1024,100785),(1024,442467)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct125 : Covered mP t125 := coveredNode ct93 ct124 (h := [(96,0),(1024,184514),(1024,184675),(1024,442371)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct126 : Covered mP t126 := coveredNode ct62 ct125 (h := [(57,0),(1024,345090),(1024,1362),(1024,181603),(1024,214178),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct127 : Covered mP t127 := coveredNode cb128 cb129 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct128 : Covered mP t128 := coveredNode cb130 cb131 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct129 : Covered mP t129 := coveredNode ct127 ct128 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct130 : Covered mP t130 := coveredNode cb132 cb133 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct131 : Covered mP t131 := coveredNode cb134 cb135 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct132 : Covered mP t132 := coveredNode ct130 ct131 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct133 : Covered mP t133 := coveredNode ct129 ct132 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct134 : Covered mP t134 := coveredNode cb136 cb137 (h := [(1024,184675),(1024,100945)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct135 : Covered mP t135 := coveredNode cb138 cb139 (h := [(96,0),(1024,178595),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct136 : Covered mP t136 := coveredNode ct134 ct135 (h := [(1024,442467),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct137 : Covered mP t137 := coveredNode cb140 cb141 (h := [(72,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct138 : Covered mP t138 := coveredNode cb142 cb143 (h := [(72,0),(1024,345090),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct139 : Covered mP t139 := coveredNode ct137 ct138 (h := [(72,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct140 : Covered mP t140 := coveredNode ct136 ct139 (h := [(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct141 : Covered mP t141 := coveredNode ct133 ct140 (h := [(1024,184675),(1024,348520)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct142 : Covered mP t142 := coveredNode cb144 cb145 (h := [(1024,178370),(1024,100785),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct143 : Covered mP t143 := coveredNode cb146 cb147 (h := [(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct144 : Covered mP t144 := coveredNode ct142 ct143 (h := [(72,0),(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct145 : Covered mP t145 := coveredNode cb148 cb149 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct146 : Covered mP t146 := coveredNode cb150 cb151 (h := [(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct147 : Covered mP t147 := coveredNode ct145 ct146 (h := [(1024,348162),(1024,1365),(1024,345186)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct148 : Covered mP t148 := coveredNode ct144 ct147 (h := [(1024,100785),(1024,115906)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct149 : Covered mP t149 := coveredNode cb152 cb153 (h := [(1024,2484),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct150 : Covered mP t150 := coveredNode cb154 cb155 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct151 : Covered mP t151 := coveredNode ct149 ct150 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct152 : Covered mP t152 := coveredNode cb156 cb157 (h := [(128,0),(1024,181506),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct153 : Covered mP t153 := coveredNode cb158 cb159 (h := [(1024,184675),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct154 : Covered mP t154 := coveredNode ct152 ct153 (h := [(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct155 : Covered mP t155 := coveredNode ct151 ct154 (h := [(1024,183490),(1024,347138)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct156 : Covered mP t156 := coveredNode ct148 ct155 (h := [(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct157 : Covered mP t157 := coveredNode ct141 ct156 (h := [(1024,2481),(1024,181442),(1025,100785),(1025,269745)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct158 : Covered mP t158 := coveredNode cb160 cb161 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct159 : Covered mP t159 := coveredNode cb162 cb163 (h := [(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct160 : Covered mP t160 := coveredNode ct158 ct159 (h := [(2,0),(1024,2481),(1024,345090),(1025,102993),(1025,165205),(1025,271953)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct161 : Covered mP t161 := coveredNode cb164 cb165 (h := [(1024,178531),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct162 : Covered mP t162 := coveredNode cb166 cb167 (h := [(96,0),(1024,345090),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct163 : Covered mP t163 := coveredNode ct161 ct162 (h := [(1024,345090),(1024,181442),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct164 : Covered mP t164 := coveredNode ct160 ct163 (h := [(2,0),(138,0),(141,0),(1024,184514),(1024,348520),(1025,165205),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct165 : Covered mP t165 := coveredNode cb168 cb169 (h := [(1024,348162),(1024,165231)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct166 : Covered mP t166 := coveredNode cb170 cb171 (h := [(1024,1237),(1024,1362),(1024,1617)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct167 : Covered mP t167 := coveredNode ct165 ct166 (h := [(128,0),(1024,181442),(1024,181603)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct168 : Covered mP t168 := coveredNode cb172 cb173 (h := [(1024,1362),(1024,168367),(1024,329297)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct169 : Covered mP t169 := coveredNode cb174 cb175 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct170 : Covered mP t170 := coveredNode ct168 ct169 (h := [(1024,348162),(1024,1365),(1025,410098)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct171 : Covered mP t171 := coveredNode ct167 ct170 (h := [(1024,165231),(1024,165457)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct172 : Covered mP t172 := coveredNode ct164 ct171 (h := [(96,0),(1024,345090),(1024,165231)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct173 : Covered mP t173 := coveredNode cb176 cb177 (h := [(1024,184514),(1024,181442),(1024,197813),(1024,214115)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct174 : Covered mP t174 := coveredNode cb178 cb179 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct175 : Covered mP t175 := coveredNode ct173 ct174 (h := [(1024,1362),(1024,181442)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct176 : Covered mP t176 := coveredNode cb180 cb181 (h := [(1024,181442),(1024,345090),(1025,368015)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct177 : Covered mP t177 := coveredNode cb182 cb183 (h := [(1024,348162),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct178 : Covered mP t178 := coveredNode ct176 ct177 (h := [(1024,348162),(1024,184514),(1025,181589)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct179 : Covered mP t179 := coveredNode ct175 ct178 (h := [(1024,181603),(1024,17730),(1024,197810),(1024,345448),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct180 : Covered mP t180 := coveredNode cb184 cb185 (h := [(1024,1365),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct181 : Covered mP t181 := coveredNode cb186 cb187 (h := [(1024,367957),(1024,20674)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct182 : Covered mP t182 := coveredNode ct180 ct181 (h := [(1024,184514),(1024,263346)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct183 : Covered mP t183 := coveredNode cb188 cb189 (h := [(1024,181506),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct184 : Covered mP t184 := coveredNode cb190 cb191 (h := [(1024,348162),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct185 : Covered mP t185 := coveredNode ct183 ct184 (h := [(1024,99666),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct186 : Covered mP t186 := coveredNode ct182 ct185 (h := [(1024,184514),(1024,181506),(1024,197813)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct187 : Covered mP t187 := coveredNode ct179 ct186 (h := [(1024,99666),(1024,184514),(1025,1123)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct188 : Covered mP t188 := coveredNode ct172 ct187 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct189 : Covered mP t189 := coveredNode ct157 ct188 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct190 : Covered mP t190 := coveredNode cb192 cb193 (h := [(1024,1365),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct191 : Covered mP t191 := coveredNode cb194 cb195 (h := [(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct192 : Covered mP t192 := coveredNode ct190 ct191 (h := [(1024,184675),(1024,348520)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct193 : Covered mP t193 := coveredNode cb196 cb197 (h := [(1024,348162),(1024,1365),(1025,1507)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct194 : Covered mP t194 := coveredNode cb198 cb199 (h := [(1024,1359),(1024,178370)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct195 : Covered mP t195 := coveredNode ct193 ct194 (h := [(1024,1365),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct196 : Covered mP t196 := coveredNode ct192 ct195 (h := [(1024,1365),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct197 : Covered mP t197 := coveredNode cb200 cb201 (h := [(1024,184514),(1024,184675)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct198 : Covered mP t198 := coveredNode cb202 cb203 (h := [(1024,184514),(1024,197813),(1025,1507)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct199 : Covered mP t199 := coveredNode ct197 ct198 (h := [(1024,1365),(1024,184514),(1025,397905)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct200 : Covered mP t200 := coveredNode cb204 cb205 (h := [(1024,1365),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct201 : Covered mP t201 := coveredNode cb206 cb207 (h := [(56,0),(72,0),(128,0),(168,0),(216,0),(1024,263346),(1024,184514),(1025,197896)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct202 : Covered mP t202 := coveredNode ct200 ct201 (h := [(96,0),(168,0),(1024,178370),(1024,342018)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct203 : Covered mP t203 := coveredNode ct199 ct202 (h := [(1024,181506),(1024,1365)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct204 : Covered mP t204 := coveredNode ct196 ct203 (h := [(1024,184514),(1024,345186)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct205 : Covered mP t205 := coveredNode cb208 cb209 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct206 : Covered mP t206 := coveredNode cb210 cb211 (h := [(73,0),(1024,348520),(1024,217250),(1024,345480),(1024,367957),(1025,165205),(1025,166255),(1025,168532)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct207 : Covered mP t207 := coveredNode ct205 ct206 (h := [(216,0),(1024,348162),(1024,166255),(1024,181442),(1024,184514),(1024,345186)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct208 : Covered mP t208 := coveredNode cb212 cb213 (h := [(56,0),(73,0),(128,0),(1024,348746),(1024,1365),(1024,217250),(1024,342442),(1024,345186),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct209 : Covered mP t209 := coveredNode cb214 cb215 (h := [(2,0),(96,0),(97,0),(106,0),(129,0),(138,0),(169,0),(217,0),(226,0),(1024,184514),(1024,348520),(1024,168303),(1024,184675),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct210 : Covered mP t210 := coveredNode ct208 ct209 (h := [(96,0),(128,0),(168,0),(1024,184514),(1024,100785),(1024,184675),(1024,442467)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct211 : Covered mP t211 := coveredNode ct207 ct210 (h := [(1024,184675),(1024,348162),(1024,20802),(1024,345186)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct212 : Covered mP t212 := coveredNode cb216 cb217 (h := [(57,0),(128,0),(1024,348520),(1024,1365),(1024,217250),(1024,345186),(1025,2469),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct213 : Covered mP t213 := coveredNode cb218 cb219 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct214 : Covered mP t214 := coveredNode ct212 ct213 (h := [(57,0),(72,0),(128,0),(1024,348520),(1024,1365),(1024,217250),(1024,345186),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct215 : Covered mP t215 := coveredNode cb220 cb221 (h := [(96,0),(1024,181442),(1024,345090)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct216 : Covered mP t216 := coveredNode cb222 cb223 (h := [(106,0),(1024,348162),(1024,1365),(1024,217250),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct217 : Covered mP t217 := coveredNode ct215 ct216 (h := [(57,0),(96,0),(128,0),(1024,348520),(1024,1365),(1024,217250),(1024,345186),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct218 : Covered mP t218 := coveredNode ct214 ct217 (h := [(57,0),(1024,348746),(1024,1365),(1024,217250),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct219 : Covered mP t219 := coveredNode ct211 ct218 (h := [(72,0),(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct220 : Covered mP t220 := coveredNode ct204 ct219 (h := [(56,0),(72,0),(96,0),(128,0),(1024,184514),(1024,263346)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct221 : Covered mP t221 := coveredNode cb224 cb225 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct222 : Covered mP t222 := coveredNode cb226 cb227 (h := [(128,0),(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct223 : Covered mP t223 := coveredNode ct221 ct222 (h := [(96,0),(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct224 : Covered mP t224 := coveredNode cb228 cb229 (h := [(1024,184514),(1024,348162),(1025,166261),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct225 : Covered mP t225 := coveredNode cb230 cb231 (h := [(2,0),(73,0),(97,0),(106,0),(129,0),(169,0),(178,0),(1024,184514),(1024,100785),(1024,166255),(1024,168367),(1024,184675),(1024,348520),(1024,362677),(1024,367957),(1024,442467)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct226 : Covered mP t226 := coveredNode ct224 ct225 (h := [(1024,184514),(1024,348162),(1025,166261)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct227 : Covered mP t227 := coveredNode ct223 ct226 (h := [(57,0),(96,0),(1024,348520),(1024,1365),(1024,217250),(1024,345186),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct228 : Covered mP t228 := coveredNode cb232 cb233 (h := [(1024,184514),(1024,348162),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct229 : Covered mP t229 := coveredNode cb234 cb235 (h := [(2,0),(14,0),(73,0),(100,0),(114,0),(169,0),(193,0),(217,0),(226,0),(253,0),(1024,184578),(1024,348258),(1024,166255),(1024,168367),(1024,181506),(1024,184675),(1024,345186),(1024,348520),(1025,181589)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct230 : Covered mP t230 := coveredNode ct228 ct229 (h := [(1024,184514),(1024,348162),(1025,1236)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct231 : Covered mP t231 := coveredNode cb236 cb237 (h := [(2,0),(106,0),(1024,184514),(1024,348520),(1024,442467),(1025,165205),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct232 : Covered mP t232 := coveredNode cb238 cb239 (h := [(57,0),(142,0),(1024,345090),(1024,1362),(1024,181570),(1024,181635),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct233 : Covered mP t233 := coveredNode ct231 ct232 (h := [(96,0),(1024,181442),(1024,345090),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct234 : Covered mP t234 := coveredNode ct230 ct233 (h := [(1024,181506),(1024,348162),(1025,166290),(1025,180820),(1025,337493)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct235 : Covered mP t235 := coveredNode ct227 ct234 (h := [(57,0),(96,0),(230,0),(260,0),(1024,348162),(1024,1365),(1024,345186),(1024,348520),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct236 : Covered mP t236 := coveredNode cb240 cb241 (h := [(2,0),(10,0),(97,0),(1024,100945),(1024,184514),(1024,348162),(1025,165205),(1025,166261),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct237 : Covered mP t237 := coveredNode cb242 cb243 (h := [(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct238 : Covered mP t238 := coveredNode ct236 ct237 (h := [(72,0),(1024,100785),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct239 : Covered mP t239 := coveredNode cb244 cb245 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct240 : Covered mP t240 := coveredNode cb246 cb247 (h := [(1024,168367),(1024,342018),(1024,178370),(1025,168533),(1025,337493)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct241 : Covered mP t241 := coveredNode ct239 ct240 (h := [(1024,184514),(1024,348162),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct242 : Covered mP t242 := coveredNode ct238 ct241 (h := [(96,0),(1024,184514),(1024,348162)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct243 : Covered mP t243 := coveredNode cb248 cb249 (h := [(1024,184514),(1024,184901),(1024,217250),(1025,165138),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct244 : Covered mP t244 := coveredNode cb250 cb251 (h := [(1024,348520),(1024,99666),(1025,99666)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct245 : Covered mP t245 := coveredNode ct243 ct244 (h := [(1024,99666),(1024,184514)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct246 : Covered mP t246 := coveredNode cb252 cb253 (h := [(1024,181506),(1024,367957),(1024,181635),(1025,166290),(1025,337493)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct247 : Covered mP t247 := coveredNode cb254 cb255 (h := [(2,0),(97,0),(106,0),(178,0),(182,0),(1024,184514),(1024,348520)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct248 : Covered mP t248 := coveredNode ct246 ct247 (h := [(2,0),(73,0),(1024,348162),(1024,348520),(1025,1365),(1025,335221),(1025,337493)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct249 : Covered mP t249 := coveredNode ct245 ct248 (h := [(1024,1365),(1024,184514),(1024,184642),(1024,348162),(1024,367957),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct250 : Covered mP t250 := coveredNode ct242 ct249 (h := [(2,0),(1024,184514),(1024,184906),(1024,348746),(1024,99921),(1024,100785),(1024,166255),(1024,271953),(1024,278952),(1024,337492),(1024,433354),(1024,442467),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct251 : Covered mP t251 := coveredNode ct235 ct250 (h := [(228,0),(1024,184514),(1024,348162),(1025,1233)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct252 : Covered mP t252 := coveredNode ct220 ct251 (h := [(1024,184675),(1024,20802),(1024,181635),(1024,197813),(1024,348520),(1025,165205)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct253 : Covered mP t253 := coveredNode ct189 ct252 (h := [(2,0),(1024,181442),(1024,345448),(1025,165205),(1025,166293),(1025,168533)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct254 : Covered mP t254 := coveredNode ct126 ct253 (h := [(1024,184514),(1024,348162)]) (by decide +kernel)
theorem mgood : Covered mP mT := ct254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by

  rintro ⟨C,hfan,hsize,hr⟩
  let f : BFn 6 := fun x => C.eval (List.ofFn x)
  have he (p : Fin 6 × Fin 6) : f (pt 6 (pairCode p)) = reference (pt 6 (pairCode p)) := by
    obtain ⟨i,j⟩ := p
    change C.eval (List.ofFn (pt 6 (pairCode (i,j)))) = _
    rw [codeInputs, graphRow]
    exact hr i j
  have encode : encL f points = Y_ := by
    calc
      encL f points = encL reference points := by
        apply enc_congr_rows
        intro v hv
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
        exact he p
      _ = Y_ := by decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, f x ≠ f y := by
    refine ⟨pt 6 (pairCode (0,0)),pt 6 (pairCode (0,1)),?_⟩
    rw [he (0,0),he (0,1)]
    decide +kernel
  have hl := bigLB f points M_ Y_ XS_ PD_ PM_ G_ mT 10 11 rfl (by decide +kernel)
    encode (by decide +kernel) nc (by decide +kernel) (by decide +kernel) mgood
    (by decide +kernel) 10 ⟨C,hfan,hsize,fun _ => rfl⟩
  omega

end PEqualNP.Outside.L_meta_54750.Lower

theorem PEqualNP.Outside.L_meta_54750 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650025 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := PEqualNP.Outside.L_meta_54750.Lower.lower
