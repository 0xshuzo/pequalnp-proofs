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


def wb : Nat := 1721376
def wc : Nat := 1986
def wd : Nat := 860688
def we : Nat := 30852
def wf : Nat := 233736
def wg : Nat := 883348
def wh : Nat := 2047
def wi : Nat := 2095165
def wj : Nat := 67522
def wk : Nat := 375775
def wl : Nat := 235466
def wm : Nat := 65536
def wn : Nat := 1824040
def wo : Nat := 1786912
def wp : Nat := 1236463
def wq : Nat := 233791
def wr : Nat := 2066299
def ws : Nat := 260492
def wt : Nat := 1863415
def wu : Nat := 1722338
def wv : Nat := 862162
def ww : Nat := 2057776
def wx : Nat := 1721407
def wy : Nat := 1722367
def wz : Nat := 30911
def wA : Nat := 65599
def wC : Nat := 67583
def wD : Nat := 860735
def wE : Nat := 1735844
def wF : Nat := 32710
def wG : Nat := 235519
def wH : Nat := 860690
def wI : Nat := 1213803
def wJ : Nat := 30854
def wL : Nat := 1720352
def wM : Nat := 32767
def wN : Nat := 862207
def wO : Nat := 96388
def wP : Nat := 132
def wQ : Nat := 2095104
def wR : Nat := 66064
def wS : Nat := 860820
def wU : Nat := 1720383
def wV : Nat := 69632
def wW : Nat := 1056
def wX : Nat := 14468
def wY : Nat := 1028888
def wZ : Nat := 2097088
def w0 : Nat := 336400
def w1 : Nat := 4096
def w2 : Nat := 852496
def w3 : Nat := 1834412
def w5 : Nat := 1720320
def w6 : Nat := 2018
def w7 : Nat := 229640
def w8 : Nat := 2029629
def w9 : Nat := 22660
def waa : Nat := 67538
def wac : Nat := 102664
def wad : Nat := 2095236
def wae : Nat := 1990
def waf : Nat := 26756
def wag : Nat := 376831
def wah : Nat := 879252
def waj : Nat := 1861685
def wak : Nat := 1915
def wal : Nat := 310239
def wam : Nat := 375807
def wan : Nat := 196608
def wao : Nat := 233480
def wap : Nat := 1087
def waq : Nat := 65544
def war : Nat := 884694
def was : Nat := 1786920
def wat : Nat := 526274
def wau : Nat := 2095421
def wav : Nat := 233738
def waw : Nat := 2002
def wax : Nat := 591810
def way : Nat := 2031615
def waz : Nat := 1301999
def waA : Nat := 131072
def waB : Nat := 2064052
def waC : Nat := 883350
def waD : Nat := 1867511
def waE : Nat := 65552
def waF : Nat := 8192
def waG : Nat := 991760
def waH : Nat := 273111
def waI : Nat := 1786928
def waJ : Nat := 18370
def waK : Nat := 1721380
def waL : Nat := 1721392
def waM : Nat := 589824
def waN : Nat := 16384
def waO : Nat := 233768
def waP : Nat := 1244655
def waQ : Nat := 30868
def waR : Nat := 524288
def waS : Nat := 1721384
def waT : Nat := 1047452
def waU : Nat := 860692
def waV : Nat := 1760751
def waW : Nat := 161924
def waX : Nat := 1836659
def waY : Nat := 877072
def waZ : Nat := 555140
def wa1 : Nat := 864784
def wa2 : Nat := 2070395
def wa3 : Nat := 2074491
def wa4 : Nat := 2082683
def wa5 : Nat := 1824063
def wa6 : Nat := 1787874
def wa7 : Nat := 795152
def wa8 : Nat := 260543
def wa9 : Nat := 1725472
def wba : Nat := 1729568
def wbb : Nat := 233752
def wbc : Nat := 30884
def wbd : Nat := 1994487
def wbe : Nat := 758024
def wbf : Nat := 133058
def wbg : Nat := 1787903
def wbh : Nat := 883391
def wbi : Nat := 860720
def wbj : Nat := 1721378
def wbk : Nat := 233740
def wbl : Nat := 250120
def wbm : Nat := 30860
def wbn : Nat := 376799
def wbo : Nat := 813716
def wbp : Nat := 817812
def wbq : Nat := 1283435
def wbs : Nat := 1863423
def wbt : Nat := 73728
def wbu : Nat := 71618
def wbv : Nat := 241928
def wbx : Nat := 96916
def wby : Nat := 1786943
def wbz : Nat := 866964
def wbA : Nat := 1722306
def wbC : Nat := 1721508
def wbD : Nat := 1791008
def wbE : Nat := 1787440
def wbF : Nat := 359060
def wbG : Nat := 262094
def wbH : Nat := 1795104
def wbL : Nat := 233868
def wbN : Nat := 1824746
def wbO : Nat := 342676
def wbP : Nat := 1014420
def wbQ : Nat := 198594
def wbV : Nat := 860696
def wbW : Nat := 1234989
def wbX : Nat := 2096189
def wb3 : Nat := 1787424
def wb7 : Nat := 1801380
def ha : Nat × Nat := (1024,184514)
def hb : Nat × Nat := (1024,181442)
def hc : Nat × Nat := (1024,348162)
def hd : Nat × Nat := (1024,345090)
def he : Nat × Nat := (1025,165205)
def hf : Nat × Nat := (1024,1365)
def hg : Nat × Nat := (1025,168533)
def hh : Nat × Nat := (1024,184675)
def hi : Nat × Nat := (2,0)
def hj : Nat × Nat := (1024,181506)
def hk : Nat × Nat := (1024,348520)
def hl : Nat × Nat := (96,0)
def hm : Nat × Nat := (1024,1362)
def hn : Nat × Nat := (1024,178370)
def ho : Nat × Nat := (72,0)
def hp : Nat × Nat := (1024,181603)
def hq : Nat × Nat := (1024,345186)
def hr : Nat × Nat := (1024,345448)
def hs : Nat × Nat := (1024,342018)
def ht : Nat × Nat := (1025,166261)
def hu : Nat × Nat := (1024,100785)
def hv : Nat × Nat := (57,0)
def hw : Nat × Nat := (128,0)
def hx : Nat × Nat := (106,0)
def hy : Nat × Nat := (97,0)
def hz : Nat × Nat := (1024,166255)
def hA : Nat × Nat := (1024,181635)
def hB : Nat × Nat := (1024,99666)
def hC : Nat × Nat := (73,0)
def hD : Nat × Nat := (1024,442467)
def hE : Nat × Nat := (1024,217250)
def hF : Nat × Nat := (82,0)
def hG : Nat × Nat := (1025,166293)
def hH : Nat × Nat := (1024,197813)
def hI : Nat × Nat := (1024,184901)
def hJ : Nat × Nat := (1024,20802)
def hK : Nat × Nat := (1024,165231)
def hL : Nat × Nat := (1024,17730)
def hM : Nat × Nat := (1024,183490)
def hN : Nat × Nat := (1024,214178)
def hO : Nat × Nat := (138,0)
def hP : Nat × Nat := (1024,115906)
def hQ : Nat × Nat := (168,0)
def hR : Nat × Nat := (1024,197810)
def hS : Nat × Nat := (1025,337493)
def hT : Nat × Nat := (1024,168303)
def hU : Nat × Nat := (178,0)
def hV : Nat × Nat := (129,0)
def hW : Nat × Nat := (1024,168367)
def hX : Nat × Nat := (216,0)
def hY : Nat × Nat := (1024,362677)
def hZ : Nat × Nat := (1024,165457)
def h0 : Nat × Nat := (1024,178597)
def h1 : Nat × Nat := (1024,347138)
def h2 : Nat × Nat := (1024,367957)
def h3 : Nat × Nat := (1024,20674)
def h4 : Nat × Nat := (1025,102993)
def h5 : Nat × Nat := (56,0)
def h6 : Nat × Nat := (1024,17602)
def h7 : Nat × Nat := (1025,168532)
def h8 : Nat × Nat := (1024,2481)
def h9 : Nat × Nat := (1024,442371)
def haa : Nat × Nat := (1024,345480)
def hab : Nat × Nat := (169,0)
def hac : Nat × Nat := (1024,348746)
def had : Nat × Nat := (1025,99666)
def hae : Nat × Nat := (1025,403025)
def haf : Nat × Nat := (1024,409602)
def hag : Nat × Nat := (1024,409794)
def hah : Nat × Nat := (1024,99921)
def hai : Nat × Nat := (1024,116034)
def haj : Nat × Nat := (1025,166325)
def hak : Nat × Nat := (5,0)
def hal : Nat × Nat := (1025,165138)
def ham : Nat × Nat := (1025,166255)
def han : Nat × Nat := (1025,410098)
def hao : Nat × Nat := (1024,362674)
def hap : Nat × Nat := (1024,180418)
def haq : Nat × Nat := (1024,184642)
def har : Nat × Nat := (83,0)
def has : Nat × Nat := (1024,344066)
def hat : Nat × Nat := (1024,100945)
def hau : Nat × Nat := (228,0)
def hav : Nat × Nat := (1024,329297)
def haw : Nat × Nat := (1024,1359)
def hax : Nat × Nat := (107,0)
def hay : Nat × Nat := (1024,181608)
def haz : Nat × Nat := (1024,184674)
def haA : Nat × Nat := (1025,335221)
def haB : Nat × Nat := (183,0)
def haC : Nat × Nat := (1024,181602)
def haD : Nat × Nat := (14,0)
def haE : Nat × Nat := (1024,184680)
def haF : Nat × Nat := (1024,165077)
def haG : Nat × Nat := (1025,166290)
def haH : Nat × Nat := (217,0)
def haI : Nat × Nat := (226,0)
def haJ : Nat × Nat := (1025,2469)
def haK : Nat × Nat := (1024,2415)
def haL : Nat × Nat := (1024,184578)
def haM : Nat × Nat := (1024,263346)
def haN : Nat × Nat := (143,0)
def haO : Nat × Nat := (1025,204202)
def haP : Nat × Nat := (139,0)
def haQ : Nat × Nat := (1024,178595)
def haR : Nat × Nat := (142,0)
def haS : Nat × Nat := (1024,181634)
def haT : Nat × Nat := (87,0)
def haU : Nat × Nat := (111,0)
def haV : Nat × Nat := (3,0)
def haW : Nat × Nat := (1024,20881)
def haX : Nat × Nat := (1024,181669)
def haY : Nat × Nat := (1024,440325)
def haZ : Nat × Nat := (1024,181829)
def ha0 : Nat × Nat := (1025,397905)
def ha1 : Nat × Nat := (1024,348258)
def ha2 : Nat × Nat := (181,0)
def ha3 : Nat × Nat := (1024,279554)
def ha4 : Nat × Nat := (1024,181570)
def ha5 : Nat × Nat := (1024,269745)
def ha6 : Nat × Nat := (1025,100785)
def ha7 : Nat × Nat := (1025,1507)
def ha8 : Nat × Nat := (1024,168532)
def ha9 : Nat × Nat := (1024,17768)
def hba : Nat × Nat := (1024,178594)
def hbb : Nat × Nat := (1024,178531)
def hbc : Nat × Nat := (110,0)
def hbd : Nat × Nat := (22,0)
def hbe : Nat × Nat := (179,0)
def hbf : Nat × Nat := (1024,165297)
def hbg : Nat × Nat := (1024,184741)
def hbh : Nat × Nat := (1024,367954)
def hbi : Nat × Nat := (1024,168529)
def hbj : Nat × Nat := (1025,368015)
def hbk : Nat × Nat := (180,0)
def hbl : Nat × Nat := (182,0)
def hbm : Nat × Nat := (230,0)
def hbn : Nat × Nat := (1024,4527)
def hbo : Nat × Nat := (1024,1364)
def hbp : Nat × Nat := (1025,269745)
def hbq : Nat × Nat := (1024,348322)
def hbr : Nat × Nat := (10,0)
def hbs : Nat × Nat := (1024,184898)
def hbt : Nat × Nat := (1024,361653)
def hbu : Nat × Nat := (1024,102993)
def hbv : Nat × Nat := (1024,335215)
def hbw : Nat × Nat := (1024,115107)
def hbz : Nat × Nat := (1024,17666)
def hbA : Nat × Nat := (1024,214019)
def hbB : Nat × Nat := (1024,164869)
def hbC : Nat × Nat := (1024,164867)
def hbD : Nat × Nat := (1024,100783)
def hbE : Nat × Nat := (1024,345681)
def hbF : Nat × Nat := (1024,395442)
def hbG : Nat × Nat := (1024,181450)
def hbH : Nat × Nat := (1024,20680)
def hbI : Nat × Nat := (1024,433354)
def hbJ : Nat × Nat := (272,0)
def hbK : Nat × Nat := (1024,361650)
def hbL : Nat × Nat := (1024,116067)
def hbM : Nat × Nat := (1024,1391)
def hbN : Nat × Nat := (1024,345674)
def hbO : Nat × Nat := (1024,1237)
def hbP : Nat × Nat := (1024,347560)
def hbQ : Nat × Nat := (1025,181589)
def hbR : Nat × Nat := (1024,20840)
def hbS : Nat × Nat := (1025,197896)
def hbT : Nat × Nat := (1024,348515)
def hbU : Nat × Nat := (1024,442632)
def hbV : Nat × Nat := (1024,20682)
def hbW : Nat × Nat := (1024,217091)
def hbX : Nat × Nat := (1024,181617)
def hbY : Nat × Nat := (1024,17608)
def hbZ : Nat × Nat := (1024,345457)
def hb0 : Nat × Nat := (1024,18001)
def hb1 : Nat × Nat := (1024,181841)
def hb2 : Nat × Nat := (1024,16578)
def hb3 : Nat × Nat := (1024,165074)
def hb4 : Nat × Nat := (1024,17610)
def hb5 : Nat × Nat := (1024,214021)
def hb6 : Nat × Nat := (1024,183715)
def hb7 : Nat × Nat := (1024,279714)
def hb8 : Nat × Nat := (1024,342442)
def hb9 : Nat × Nat := (1024,183651)
def hca : Nat × Nat := (1024,440485)
def hcb : Nat × Nat := (1024,165362)
def hcc : Nat × Nat := (1024,165138)
def hcd : Nat × Nat := (1024,217090)
def hce : Nat × Nat := (1024,217093)
def hcf : Nat × Nat := (1025,1123)
def hcg : Nat × Nat := (1025,271953)
def hch : Nat × Nat := (1025,1233)
def hci : Nat × Nat := (1025,1365)
def hcj : Nat × Nat := (1024,17777)
def hck : Nat × Nat := (1024,165893)
def hcl : Nat × Nat := (1024,329137)
def hcm : Nat × Nat := (1025,1125)
def hcn : Nat × Nat := (1024,1617)
def hco : Nat × Nat := (1024,442568)
def hcp : Nat × Nat := (1024,410627)
def hcq : Nat × Nat := (1024,345093)
def hcs : Nat × Nat := (1024,428037)
def hct : Nat × Nat := (1024,99331)
def hcu : Nat × Nat := (1024,263761)
def hcv : Nat × Nat := (1024,271953)
def hcw : Nat × Nat := (1025,165202)
def hcx : Nat × Nat := (1024,166321)
def hcy : Nat × Nat := (1024,184739)
def hcz : Nat × Nat := (1024,217489)
def hcA : Nat × Nat := (1025,166287)
def hcB : Nat × Nat := (1024,329071)
def hcC : Nat × Nat := (1024,409858)
def hcD : Nat × Nat := (1024,213578)
def hcE : Nat × Nat := (1024,4689)
def hcF : Nat × Nat := (1024,337489)
def hcG : Nat × Nat := (1024,278952)
def hcH : Nat × Nat := (1025,362895)
def hcI : Nat × Nat := (1024,400722)
def hcJ : Nat × Nat := (1025,2149)
def hcK : Nat × Nat := (1025,430673)
def hcL : Nat × Nat := (1024,348561)
def hcP : Nat × Nat := (1024,166319)
def hcQ : Nat × Nat := (1024,181605)
def hcS : Nat × Nat := (1024,334853)
def hcT : Nat × Nat := (1024,376834)
def hcU : Nat × Nat := (1024,165295)
def hcV : Nat × Nat := (1025,100517)
def hcX : Nat × Nat := (1024,214371)
def hcY : Nat × Nat := (1024,342440)
def hcZ : Nat × Nat := (1024,430255)
def hc0 : Nat × Nat := (1024,442370)
def hc1 : Nat × Nat := (1024,442562)
def hc3 : Nat × Nat := (1024,367637)
def hc4 : Nat × Nat := (1024,181674)
def hc5 : Nat × Nat := (1024,367794)
def hc7 : Nat × Nat := (1024,114882)
def hc8 : Nat × Nat := (1024,337263)
def hc9 : Nat × Nat := (1024,374947)
def hdb : Nat × Nat := (1025,100773)
def hdc : Nat × Nat := (1025,269738)
def hdd : Nat × Nat := (1024,408145)
def hde : Nat × Nat := (1024,409698)
def hdh : Nat × Nat := (1024,337492)
def hdk : Nat × Nat := (1024,342376)
def b0 : List Row := [([3,662,wh,wo],[]),([3,wh,66198,wb],[]),([3,wh,waC,wbg],[]),([3,66198,wC,wb],[]),([3,wC,waC,wbg],[]),([4,2,660,wh,wo],[]),([4,2,wh,66196,wb],[]),([4,2,wh,wg,wbg],[]),([4,2,66196,wC,wb],[]),([4,2,wC,wg,wbg],[]),([4,63,1387,wc,wo],[haK]),([4,63,1387,wj,wb],[haK]),([4,63,wc,we,1786384],[]),([4,63,wc,311295,wg],[]),([4,63,wc,wg,1785856],[]),([4,63,wc,wg,1785919],[]),([4,63,wc,wo,2095764],[]),([4,63,wj,wag,wg],[]),([4,63,wj,wg,w5],[]),([4,63,wj,wg,wU],[]),([4,63,wj,wg,1787842],[]),([4,63,wj,wb,2095764],[]),([4,63,wg,wU,w8],[])]
def b1 : List Row := [([4,wP,wh,66066,wb],[]),([4,134,wh,wR,wb],[]),([4,660,wh,65538,wb],[]),([4,662,wh,wm,wb],[]),([4,1913,wf,wd,wy],[]),([4,wak,wf,wH,wy],[]),([4,wh,we,66066,wy],[]),([4,wh,we,590354,wy],[]),([4,wh,we,wH,wbg],[]),([4,wh,wJ,wR,wy],[]),([4,wh,wJ,590352,wy],[]),([4,wh,wJ,wd,wbg],[]),([4,wh,wm,waC,wy],[hcj]),([4,wh,65538,wg,wy],[]),([4,wh,wC,waC,wb],[hbX]),([4,wh,wf,860822,wy],[]),([4,wh,wf,877206,wy],[]),([4,wh,wG,860822,wb],[]),([4,wh,waC,wo],[haC,hbK]),([4,wh,wbh,war,wo],[h6,haC]),([4,we,wC,wH,wbg],[]),([4,wJ,wC,wd,wbg],[])]
def t0 : BT := .nd (blockTree b0) [4,63,883348,1785919,2095165] (blockTree b1)
def b2 : List Row := [([4,wA,wg,1785919,wi],[]),([4,wC,waC,wb],[haC,hbK]),([4,wC,wbh,war,wb],[h6,haC]),([4,wf,wd,wy,2095238],[]),([4,wf,wH,wy,wad],[]),([5,2,wP,wh,wR,wb],[]),([5,2,660,wh,wm,wb],[]),([5,2,wak,wf,wd,wy],[]),([5,2,wh,we,wR,wy],[]),([5,2,wh,we,590352,wy],[]),([5,2,wh,we,wd,wbg],[]),([5,2,wh,wm,wg,wy],[hcj]),([5,2,wh,wC,wg,wb],[hbX]),([5,2,wh,wf,wS,wy],[]),([5,2,wh,wf,877204,wy],[]),([5,2,wh,wG,wS,wb],[]),([5,2,wh,wg,wo],[hp,hao]),([5,2,we,wC,wd,wbg],[]),([5,2,wM,wf,wg,wy],[]),([5,2,wC,wg,wb],[hp,hao]),([5,2,wf,wd,wy,wad],[]),([5,32,63,wc,wg,wa6],[hz,hb])]
def b3 : List Row := [([5,32,wc,wA,wg,wu],[hz,hb]),([5,55,wc,wg,wo],[hb,hd]),([5,55,wj,wg,wb],[hb,hd]),([5,63,660,wc,wh,wo],[hn]),([5,63,660,wc,wo],[hn,hs]),([5,63,660,wh,wj,wb],[(1024,14530)]),([5,63,wW,wc,we,wbE],[hck]),([5,63,wW,wc,wg,wo],[hb,hK,hz]),([5,63,wW,wj,wg,wb],[hb,hK,hz]),([5,63,wap,wc,wg,wo],[hb,hL]),([5,63,wap,wj,wg,wb],[hb,hL]),([5,63,1188,wc,wn,ww],[hcP]),([5,63,1387,wc,wm,wb],[hl,haK,(1024,2417)]),([5,63,1519,wc,we,wo],[(1024,4463)]),([5,63,1519,we,wj,wb],[(1024,4463)]),([5,63,wak,wc,wR,wb],[haK]),([5,63,wak,wc,wd,wo],[haK]),([5,63,wak,wj,wd,wb],[haK]),([5,63,wak,wl,wd,wu],[]),([5,63,wc,wh,31380,wo],[hap,(1024,180579)]),([5,63,wc,wh,66196,wb],[hn]),([5,63,wc,wh,wbx,wbE],[hb,hp])]
def t1 : BT := .nd (blockTree b2) [5,32,63,67522,883348,1787874] (blockTree b3)
def t2 : BT := .nd t0 [4,32767,233736,883350,1722367] t1
def b4 : List Row := [([5,63,wc,wh,wS,wo],[hn,haQ]),([5,63,wc,wh,wg,wo],[hb,hp]),([5,63,wc,wh,wg,was],[hP,hbL]),([5,63,wc,wh,wg,waI],[hb,hp]),([5,63,wc,wh,wg,wby],[hL,ha9]),([5,63,wc,wh,wg,1787176],[hP,hbL]),([5,63,wc,wh,wg,wbE],[hb,hp]),([5,63,wc,wh,wg,wbg],[h6]),([5,63,wc,wh,wI,wo],[hb,hp]),([5,63,wc,we,wR,wag],[]),([5,63,wc,we,wR,w5],[]),([5,63,wc,we,311295,wd],[]),([5,63,wc,we,wd,1785856],[]),([5,63,wc,we,wd,1785919],[]),([5,63,wc,we,wo,2095632],[]),([5,63,wc,we,1822984,2056720],[]),([5,63,wc,we,wn,2056720],[]),([5,63,wc,31380,wo],[hap,has]),([5,63,wc,wM,wbx,wb],[]),([5,63,wc,wM,wg,wo],[hb]),([5,63,wc,wm,wag,wg],[ho]),([5,63,wc,wm,wg,w5],[ho]),([5,63,wc,wm,wg,wU],[hcj])]
def b5 : List Row := [([5,63,wc,65568,wg,wu],[hb]),([5,63,wc,wA,wbn,wg],[hl,hb]),([5,63,wc,wA,wg,wL],[hbX]),([5,63,wc,wR,wb,wad],[]),([5,63,wc,66196,wC,wb],[hn]),([5,63,wc,66196,wb],[hn,hs]),([5,63,wc,66592,wg,wb],[hb,hK]),([5,63,wc,66623,wg,wb],[hL,hb]),([5,63,wc,wC,wbx,wb],[hb,hp]),([5,63,wc,wC,wk,wg],[hn,hp]),([5,63,wc,wC,wS,wb],[hn,haQ]),([5,63,wc,wC,wg,wb],[hb,hp]),([5,63,wc,wC,wg,wx],[hL,ha9]),([5,63,wc,wC,wg,wy],[h6,hcj]),([5,63,wc,wC,wg,wo],[hb,hp]),([5,63,wc,wC,wg,wby],[hL,ha9]),([5,63,wc,wC,wg,wbg],[h6]),([5,63,wc,wC,wI,wb],[h6,hp]),([5,63,wc,wbx,wbE],[hb,hd]),([5,63,wc,wf,wag,wS],[]),([5,63,wc,wf,wd,1720452],[]),([5,63,wc,wf,wS,w5],[])]
def t3 : BT := .nd (blockTree b4) [5,63,1986,65536,1721376,2095764] (blockTree b5)
def b6 : List Row := [([5,63,wc,277140,wo],[hn,hs]),([5,63,wc,293524,wal],[hap,has]),([5,63,wc,293524,wo],[hap,has]),([5,63,wc,309727,wg],[hb,hd]),([5,63,wc,309983,wg],[hb,ha3]),([5,63,wc,wal,wbz],[hn,hs]),([5,63,wc,wal,wg],[hb,hd]),([5,63,wc,wal,wI],[hb,hd]),([5,63,wc,310271,wg],[hd,hm]),([5,63,wc,wbO,wo],[hn,hs]),([5,63,wc,wbF,wo],[hb,hd]),([5,63,wc,589864,wg,wu],[hb]),([5,63,wc,591144,wg,wb],[hP]),([5,63,wc,591167,wg,wb],[hbz]),([5,63,wc,591871,wg,wb],[hb,hp]),([5,63,wc,wbo,wo],[hap,has]),([5,63,wc,wbp,wo],[hap,has]),([5,63,wc,wd,wo,wad],[]),([5,63,wc,wS,wo],[hn,hs]),([5,63,wc,wN,wg,wo],[hb]),([5,63,wc,wN,wg,was],[hP]),([5,63,wc,wN,wg,1787176],[hP])]
def b7 : List Row := [([5,63,wc,wah,wo],[hb,hd]),([5,63,wc,wg,884735,wo],[hb]),([5,63,wc,wg,wb,2029568],[hao]),([5,63,wc,wg,1785888],[hb,hR]),([5,63,wc,wg,wo],[hb,hd]),([5,63,wc,wg,wo,wQ],[hao]),([5,63,wc,wg,1786916],[hb,hd]),([5,63,wc,wg,was],[hP,hd]),([5,63,wc,wg,waI],[hb,hd]),([5,63,wc,wg,1786932],[hb,hd]),([5,63,wc,wg,1787176],[hP,ha3]),([5,63,wc,wg,wbE],[hb,hd]),([5,63,wc,waC,wo],[hp,hr]),([5,63,wc,wbh,war,wo],[hbY,hp,hbA]),([5,63,wc,wbP,wo],[ha,hc]),([5,63,wc,wI,wo],[hb,hd]),([5,63,wc,wI,was],[hP,hd]),([5,63,wc,wI,waI],[hb,hd]),([5,63,wc,1279339,wo],[hap,has]),([5,63,wc,wbq,wo],[hap,has]),([5,63,wc,1754475,wo],[hn,hs]),([5,63,wc,wo,1820011],[hn,hs])]
def t4 : BT := .nd (blockTree b6) [5,63,1986,866964,1786912] (blockTree b7)
def t5 : BT := .nd t3 [5,63,1986,277140,310239] t4
def t6 : BT := .nd t2 [5,63,1986,2047,310239,883348] t5
def b8 : List Row := [([5,63,waw,wg,wo],[hb,hd]),([5,63,2006,wg,wo],[hd,hb]),([5,63,w6,wj,wg,wb],[hbZ]),([5,63,w6,wg,wo],[hd,hm]),([5,63,wh,31380,wj,wb],[h6]),([5,63,wh,wF,wg,wo],[hb,hcQ]),([5,63,wh,wj,wk,wg],[hb]),([5,63,wh,wj,wS,wb],[hn]),([5,63,wh,wj,wg,wb],[hb]),([5,63,wh,wj,wg,wx],[hL]),([5,63,wh,wj,wg,wu],[hb]),([5,63,wh,wj,wg,wy],[h6]),([5,63,wh,wj,wg,wo],[hb,hp]),([5,63,wh,wj,wg,wa6],[hb,hp]),([5,63,wh,wj,wI,wb],[hb]),([5,63,wh,waa,wbx,wb],[hb]),([5,63,wh,waa,wg,wb],[hb]),([5,63,wh,70292,wv,wb],[]),([5,63,wh,wbQ,wg,wb],[]),([5,63,wh,wl,wS,wu],[]),([5,63,wh,wax,wg,wb],[hb]),([5,63,wh,wv,wg,wo],[hb,hp]),([5,63,wh,wv,wg,1787168],[hb,hp])]
def b9 : List Row := [([5,63,wh,wg,wb,wa6],[]),([5,63,wh,wg,wb,w8],[hm]),([5,63,wh,wg,wo,wa6],[hK]),([5,63,wh,wg,wo,wi],[hm]),([5,63,waJ,wg,wo],[hb,hd]),([5,63,we,wj,wag,wd],[]),([5,63,we,wj,wd,w5],[]),([5,63,we,wj,wd,wU],[]),([5,63,we,wj,wd,1787842],[]),([5,63,we,wj,wb,2095632],[]),([5,63,we,wf,wbA,2056720],[]),([5,63,we,wd,wU,w8],[]),([5,63,we,wd,1785919,wi],[]),([5,63,wF,wC,wg,wb],[h6,hcQ]),([5,63,wF,wf,wg,wbA],[]),([5,63,wM,wj,wg,wb],[hb]),([5,63,wM,wl,wg,wu],[]),([5,63,wM,wbG,wg,wu],[]),([5,63,wm,wg,wU,wi],[hcj]),([5,63,wA,wg,wL,wi],[hbX]),([5,63,66196,wj,wC,wb],[hn]),([5,63,66196,wj,wb],[hn,hs])]
def t7 : BT := .nd (blockTree b8) [5,63,2047,883348,884694,1786912] (blockTree b9)
def b10 : List Row := [([5,63,67451,wj,wd,wb],[haK]),([5,63,wj,67554,wg,wb],[hb,hK]),([5,63,wj,wC,wbx,wb],[hb,hp]),([5,63,wj,wC,wk,wg],[hb,hp]),([5,63,wj,wC,wS,wb],[hn,haQ]),([5,63,wj,wC,wg,wb],[hb,hp]),([5,63,wj,wC,wg,wx],[hL,ha9]),([5,63,wj,wC,wg,wu],[hb,hp]),([5,63,wj,wC,wg,wo],[hb,hp]),([5,63,wj,wC,wg,wa6],[hb,hp]),([5,63,wj,wC,wg,wbg],[h6]),([5,63,wj,wC,wI,wb],[hb,hp]),([5,63,wj,wbx,wb],[hb,hd]),([5,63,wj,98303,wg,wb],[hb]),([5,63,wj,wal,wg],[hb,hd]),([5,63,wj,wbO,wk],[hn,hs]),([5,63,wj,wbO,wb],[hn,hs]),([5,63,wj,wbF,wk],[hb,hd]),([5,63,wj,wbF,wb],[hb,hd]),([5,63,wj,wk,wbz],[hn,hs]),([5,63,wj,wk,wg],[hb,hd]),([5,63,wj,wk,wI],[hb,hd])]
def b11 : List Row := [([5,63,wj,wbn,wg],[hb,hR]),([5,63,wj,wd,wb,2029700],[]),([5,63,wj,wd,wb,wad],[]),([5,63,wj,wS,wb],[hn,hs]),([5,63,wj,wN,wg,wb],[hb]),([5,63,wj,wbz,wb],[hn,hs]),([5,63,wj,wah,wb],[hb,hd]),([5,63,wj,wg,884735,wb],[hb]),([5,63,wj,wg,wL],[hb,hR]),([5,63,wj,wg,1721344],[hd,hm]),([5,63,wj,wg,wb],[hb,hd]),([5,63,wj,wg,wb,2029568],[hao]),([5,63,wj,wg,wb,wQ],[]),([5,63,wj,wg,waK],[hb,hd]),([5,63,wj,wg,waS],[hP,hd]),([5,63,wj,wg,waL],[hb,hd]),([5,63,wj,wg,1721396],[hb,hd]),([5,63,wj,wg,1721504],[hb,hd]),([5,63,wj,wg,1721632],[hb,ha3]),([5,63,wj,wg,1721888],[hb,hd]),([5,63,wj,wg,1722016],[hb,hd]),([5,63,wj,wg,wo],[hb,hd])]
def t8 : BT := .nd (blockTree b10) [5,63,67522,375807,883348] (blockTree b11)
def t9 : BT := .nd t7 [5,63,67266,883348,1721376] t8
def b12 : List Row := [([5,63,wj,wg,wb3],[hb,hd]),([5,63,wj,wg,1787552],[hb,hd]),([5,63,wj,waC,wb],[hp,hr]),([5,63,wj,wbh,war,wb],[hbY,hp,hbA]),([5,63,wj,wbP,wb],[ha,hc]),([5,63,wj,wI,wb],[hb,hd]),([5,63,wj,wI,wo],[hb,hd]),([5,63,wj,wb,1754475],[hn,hs]),([5,63,67526,wg,wb],[hb,hd]),([5,63,67530,wg,was],[(1024,99695),hb]),([5,63,waa,wC,wg,wb],[hb,hp]),([5,63,waa,wbx,wb],[hb,hd]),([5,63,waa,wk,wg],[hb,hd]),([5,63,waa,wg,wb],[hb,hd]),([5,63,waa,wg,waI],[hb,hd]),([5,63,waa,wI,wb],[hb,hd]),([5,63,67542,wg,wb],[hd,hb]),([5,63,67554,wg,wb],[hd,hm]),([5,63,wC,98246,wg,wb],[hb,hcQ]),([5,63,wC,wv,wg,wb],[hb,hp]),([5,63,wC,wg,war,wb],[hb,hay]),([5,63,wC,wg,wb,wa6],[hK]),([5,63,wC,wg,wb,w8],[hm])]
def b13 : List Row := [([5,63,wbu,wN,wg,wb],[hb]),([5,63,71679,wv,wg,wb],[hb]),([5,63,83906,wg,wb],[hb,hd]),([5,63,wbQ,wbP,wb],[ha,hc]),([5,63,wf,wd,wbA,1734788],[]),([5,63,wf,wd,wbA,wad],[]),([5,63,wl,wd,wu,wad],[]),([5,63,wal,wg,wi],[hm,hb]),([5,63,wk,wax,wg],[hb,hd]),([5,63,wk,wg,w8],[hm,hb]),([5,63,wat,wg,wo],[hb,hd]),([5,63,542658,wg,wo],[hb,hd]),([5,63,wax,591871,wg,wb],[hb,hp]),([5,63,wax,wg,wb],[hb,hd]),([5,63,wax,wg,wo],[hb,hd]),([5,63,wax,wI,wb],[hb,hd]),([5,63,591826,wg,wb],[hb,hd]),([5,63,608194,wg,wb],[hb,hd]),([5,63,608194,wg,wo],[hb,hd]),([5,63,wg,1505341,wb],[hm,hb]),([5,63,wg,wL,w8],[hb,hR]),([5,63,wg,wb,2029613],[hm,hb])]
def t10 : BT := .nd (blockTree b12) [5,63,67583,883348,1721376,2095165] (blockTree b13)
def b14 : List Row := [([5,63,wg,1785888,wi],[hb,hR]),([5,63,wg,wo,w8],[hm,hb]),([5,63,wg,wo,wi],[hm,hb]),([5,63,wg,wo,wau],[hm,hb]),([5,63,wg,was,wi],[hm,hP]),([5,63,wg,waI,wi],[hm,hb]),([5,63,wg,1787168,wi],[(1024,1298),hb]),([5,63,wg,wb3,wi],[hm,hb]),([5,63,wI,wb,w8],[hm,hb]),([5,63,wI,wo,wi],[hm,hb]),([5,wP,wh,wf,wH,wy],[]),([5,wP,wh,wG,wH,wb],[]),([5,134,wh,wf,wd,wy],[]),([5,134,wh,wG,wd,wb],[]),([5,191,wj,wg,wb],[hb,hd]),([5,575,wj,wg,wb],[hb,hd]),([5,662,wh,wf,wd,wb],[hba]),([5,662,wh,wf,wH,wb],[hba]),([5,703,wj,wg,wb],[hb,hd]),([5,wap,wj,wg,wb],[hb,hR]),([5,1913,wh,wf,wd,wb],[hbM,(1024,1457)]),([5,wak,wh,wf,wH,wb],[haK,h8])]
def b15 : List Row := [([5,wh,16516,wf,wH,wy],[]),([5,wh,16518,wf,wd,wy],[]),([5,wh,we,wm,wH,wy],[hb0]),([5,wh,we,65538,wd,wy],[]),([5,wh,we,66066,wb],[hp,hao]),([5,wh,we,66111,waa,wb],[hb,hp]),([5,wh,we,wC,wH,wb],[hb1,hp]),([5,wh,we,wf,374784,wH],[]),([5,wh,we,wf,wag,wH],[]),([5,wh,we,wf,wd,1720322],[]),([5,wh,we,wf,wH,w5],[]),([5,wh,we,wf,wH,wy],[]),([5,wh,we,wf,860694,wy],[]),([5,wh,we,wf,waC,wy],[]),([5,wh,we,wf,1236461,wy],[]),([5,wh,we,wav,wH,wy],[]),([5,wh,we,wq,wH,wy],[]),([5,wh,we,wG,wH,wy],[]),([5,wh,we,wH,wy,wn],[]),([5,wh,we,wH,wy,1824767],[]),([5,wh,we,wH,wy,wt],[]),([5,wh,we,wH,wo],[hp,hba,hao])]
def t11 : BT := .nd (blockTree b14) [5,2045,30852,233736,860688,1722367] (blockTree b15)
def t12 : BT := .nd t10 [5,63,883348,1721376,2029629] t11
def t13 : BT := .nd t9 [5,63,67522,883348,1787168] t12
def t14 : BT := .nd t6 [5,63,1990,883348,1786912] t13
def b16 : List Row := [([5,wh,we,wD,wv,was],[h6,hbL]),([5,wh,wJ,wm,wd,wy],[hb0]),([5,wh,wJ,wR,wb],[haC,hbK]),([5,wh,wJ,wC,wd,wb],[hb1,haC]),([5,wh,wJ,wf,374784,wd],[]),([5,wh,wJ,wf,wag,wd],[]),([5,wh,wJ,wf,wd,w5],[]),([5,wh,wJ,wf,wd,wy],[]),([5,wh,wJ,wf,wH,wy],[]),([5,wh,wJ,wf,waC,wy],[]),([5,wh,wJ,wf,wp,wy],[]),([5,wh,wJ,wav,wd,wy],[]),([5,wh,wJ,wq,wd,wy],[]),([5,wh,wJ,wG,wd,wy],[]),([5,wh,wJ,wd,wy,wn],[]),([5,wh,wJ,wd,wy,1824767],[]),([5,wh,wJ,wd,wy,wt],[]),([5,wh,wJ,wd,wo],[haC,h0,hbK]),([5,wh,30870,wf,wd,wy],[]),([5,wh,wz,wF,wR,wb],[h6,haC]),([5,wh,wz,wF,wd,wo],[h6,haC]),([5,wh,wz,wj,wg,wb],[hb]),([5,wh,wM,wf,waC,wb],[])]
def b17 : List Row := [([5,wh,wm,wbh,war,wb],[h6,haC]),([5,wh,65538,wg,wb],[hp,hao]),([5,wh,wA,wj,wg,wb],[hb,hp]),([5,wh,wA,wv,wg,wb],[hb,hp]),([5,wh,wA,wg,war,wb],[hb,hay]),([5,wh,wA,wg,wb,wu],[hK]),([5,wh,wA,wg,wb,wi],[(1024,1234)]),([5,wh,69695,wv,wg,wb],[h6,hp]),([5,wh,wf,wd,waC,wy],[haW]),([5,wh,wf,wd,wb,2095238],[]),([5,wh,wf,wd,wy,2066297],[]),([5,wh,wf,wH,wg,wy],[]),([5,wh,wf,wH,waC,wy],[haW]),([5,wh,wf,wH,wb,wad],[]),([5,wh,wf,wH,wy,wr],[]),([5,wh,wf,860822,wb],[hba,(1024,427183)]),([5,wh,wf,860863,862166,wb],[(1024,14530),hba,hb]),([5,wh,wf,wN,waC,wb],[haS,haW,hba]),([5,16447,wj,wg,wb],[hb,hd]),([5,we,wM,wf,wH,wy],[]),([5,we,wA,wd,1785919,wi],[]),([5,we,66111,waa,wb],[hb,hd])]
def t15 : BT := .nd (blockTree b16) [5,2047,65536,883350,1721376] (blockTree b17)
def b18 : List Row := [([5,we,wC,wD,wv,wb],[h6,hp]),([5,we,wf,wd,1720322,wQ],[]),([5,we,wf,wd,wU,wbA],[]),([5,we,wf,wd,wy,2095106],[]),([5,we,wf,wH,wN,wy],[haW]),([5,we,wf,wH,w5,wQ],[]),([5,we,wf,wH,wy,wQ],[]),([5,wJ,wM,wf,wd,wy],[]),([5,wJ,wC,wd,wb],[haC,h0,hbK]),([5,wJ,wf,wd,wN,wy],[haW]),([5,wJ,wf,wd,w5,wQ],[]),([5,wJ,wf,wd,wy,wQ],[]),([5,wz,wF,wC,wd,wb],[h6,haC]),([5,wz,wj,wC,wg,wb],[hb,hp]),([5,wz,wC,98246,wd,wb],[h6,haC]),([5,wz,wf,wg,wU,wi],[]),([5,wA,wj,wC,wg,wb],[hb,hp]),([5,wA,wj,wk,wg],[hb,hd]),([5,wA,wj,wg,wb],[hb,hd]),([5,wA,wj,wg,wo],[hb,hd]),([5,wA,wj,wI,wb],[hb,hd]),([5,wA,waa,wg,wb],[hb,hd])]
def b19 : List Row := [([5,wA,wC,wv,wg,wb],[hb,hp]),([5,wA,wC,wg,war,wb],[hb,hay]),([5,wA,wC,wg,wb,wu],[hK]),([5,wA,wC,wg,wb,wi],[hm]),([5,wA,wk,wg,wi],[hm,hb]),([5,wA,wat,wg,wb],[hb,hd]),([5,wA,542658,wg,wb],[hb,hd]),([5,wA,wg,wL,wi],[hb,hR]),([5,wA,wg,wb,w8],[hm,hb]),([5,wA,wg,wb,wi],[hm,hb]),([5,wA,wg,wb,wau],[hm,hb]),([5,wA,wg,wo,wi],[hm,hb]),([5,wA,wI,wb,wi],[hm,hb]),([5,66111,wg,wb,wi],[hm,hb]),([5,wf,wd,wb,wQ,2095238],[]),([5,wf,wH,wb,wQ,wad],[]),([5,589887,wax,wg,wb],[hb,hd]),([5,589887,wg,wb,wi],[hm,hb]),([5,wg,wb,w8,wZ],[hm,hR]),([5,wg,wo,wi,wZ],[hm,hR]),([6,0,63,wc,wg,wo],[hb,hd]),([6,0,63,wj,wg,wb],[hb,hd])]
def t16 : BT := .nd (blockTree b18) [5,65599,67542,883348,1721376] (blockTree b19)
def t17 : BT := .nd t15 [5,30852,67583,860690,1721376] t16
def b20 : List Row := [([6,2,63,wj,wg,wb],[hp,hr,he]),([6,2,wP,wh,wf,wd,wy],[]),([6,2,wP,wh,wG,wd,wb],[]),([6,2,660,wh,wf,wd,wb],[hba,haQ]),([6,2,wak,wh,wf,wd,wb],[haK,h8]),([6,2,wh,16516,wf,wd,wy],[]),([6,2,wh,we,wm,wd,wy],[hb0]),([6,2,wh,we,wR,wb],[hp,hao]),([6,2,wh,we,wC,wd,wb],[hb1,hp]),([6,2,wh,we,wf,374784,wd],[(1024,374786)]),([6,2,wh,we,wf,wag,wd],[]),([6,2,wh,we,wf,wd,w5],[]),([6,2,wh,we,wf,wd,wy],[]),([6,2,wh,we,wf,wH,wy],[]),([6,2,wh,we,wf,wg,wy],[haf]),([6,2,wh,we,wf,wp,wy],[]),([6,2,wh,we,wav,wd,wy],[]),([6,2,wh,we,wq,wd,wy],[]),([6,2,wh,we,wG,wd,wy],[]),([6,2,wh,we,wd,wy,wn],[]),([6,2,wh,we,wd,wy,1824767],[]),([6,2,wh,we,wd,wy,wt],[]),([6,2,wh,we,wd,wo],[hp,h0,hao])]
def b21 : List Row := [([6,2,wh,wM,wf,wg,wb],[]),([6,2,wh,wm,wg,wb],[hp,hao]),([6,2,wh,wf,wd,wg,wy],[haW]),([6,2,wh,wf,wd,wb,wad],[]),([6,2,wh,wf,wd,wy,wr],[]),([6,2,wh,wf,wS,wb],[haQ,(1024,428207)]),([6,2,wh,wf,wN,wg,wb],[hA,haW,haQ]),([6,2,we,wM,wf,wd,wy],[]),([6,2,we,wC,wd,wb],[hp,h0,hao]),([6,2,we,wf,wd,wN,wy],[haW]),([6,2,we,wf,wd,w5,wQ],[(1024,361475)]),([6,2,we,wf,wd,wy,wQ],[]),([6,2,wf,wd,wb,wQ,wad],[(1024,361475)]),([6,4,63,wc,wg,wo],[hb,hd]),([6,4,63,wj,wg,wb],[hb,hd]),([6,4,wc,wA,wg,wb],[h5,ho,hl,hw,hb,hd]),([6,6,wh,we,wf,wd,wy],[]),([6,8,63,wc,wg,wo],[hb,hd]),([6,8,63,wj,wg,wb],[hb,hd]),([6,8,wc,wA,wg,wb],[ho,hw,hb,hd]),([6,16,63,wc,wg,wo],[hb,hd]),([6,16,63,wj,wg,wb],[hb,hd])]
def t18 : BT := .nd (blockTree b20) [6,2,2047,30854,233736,860688,1722367] (blockTree b21)
def b22 : List Row := [([6,18,wh,we,wf,wd,wy],[]),([6,20,63,wc,wg,wo],[hb,hd]),([6,20,63,wj,wg,wb],[hb,hd]),([6,20,wc,wA,wg,wb],[h5,ho,hl,hw,hb,hd]),([6,31,wc,we,wf,wag,wd],[]),([6,31,wh,we,wf,wd,wu],[]),([6,32,63,wc,we,wd,wa6],[hz,hT,hb]),([6,32,63,wc,wm,wg,wu],[hz,hb,(1024,214385)]),([6,32,63,wc,wj,wg,wb],[hl,hbZ,hz,hb]),([6,32,63,wc,wg,wo],[hC,hd,hm,h7]),([6,32,63,we,wj,wd,wa6],[hz,hT,hb]),([6,32,63,wF,wf,wg,wu],[(1024,168296),hb,ha]),([6,32,63,wj,wg,wb],[hd,hm,h7]),([6,32,wc,we,wA,wd,wu],[hz,hT,hb]),([6,32,wc,wA,wg,wb],[h5,hv,ho,hw,hd,hm,(1025,180820)]),([6,55,wc,we,wd,wo],[hb,hd]),([6,55,wc,wm,wg,wb],[ho,hb,hd]),([6,55,wc,wf,wah,wb],[ha,hc]),([6,55,wc,wbo,wd,wb],[h9,hb]),([6,55,wc,wbp,wd,wb],[h9,hb]),([6,55,wc,wah,wb,wt],[ha,hc]),([6,55,wc,wg,wb,waD],[ha,hc])]
def b23 : List Row := [([6,61,wc,we,wf,wd,wU],[]),([6,61,we,wf,wd,wU,wi],[]),([6,63,63,wc,wj,wg,wb],[hbZ,hL,hb,hN]),([6,63,63,wc,wg,wo],[hr,hm,hN,he]),([6,63,63,wj,wg,wb],[hr,hm,hN,he]),([6,63,wP,wc,wh,wR,wb],[hn]),([6,63,wP,wc,wh,wd,wo],[hn,h0]),([6,63,wP,wc,wR,wb],[hn,hs]),([6,63,wP,wc,wC,wd,wb],[hn,h0]),([6,63,wP,wc,wf,wag,wd],[]),([6,63,wP,wc,wf,wd,w5],[]),([6,63,wP,wc,wd,wo],[hn,hs]),([6,63,wP,wh,wj,wd,wb],[hn]),([6,63,wP,wh,wl,wd,wu],[]),([6,63,wP,wj,wC,wd,wb],[hn,h0]),([6,63,wP,wj,wd,wb],[hn,hs]),([6,63,528,wc,wh,we,wo],[hap,(1024,180579)]),([6,63,528,wc,we,wo],[hap,has]),([6,63,528,wh,we,wj,wb],[h6]),([6,63,660,wc,wh,wm,wb],[hw,hn,hb2]),([6,63,660,wc,wm,wb],[hn,hs]),([6,63,660,wh,wf,wv,wb],[])]
def t19 : BT := .nd (blockTree b22) [6,55,30852,67522,860688,1721376] (blockTree b23)
def t20 : BT := .nd t18 [6,16,1986,65599,883348,1721376] t19
def t21 : BT := .nd t17 [6,2,63,1986,883348,1786912] t20
def b24 : List Row := [([6,63,wW,wc,we,wd,wo],[hb,hK,hz,hT]),([6,63,wW,wc,we,wn,ww],[hW,hn,(1024,337327)]),([6,63,wW,wc,wm,wg,wb],[hl,hb,hK,hz]),([6,63,wW,wc,wf,wd,wbC],[hck,hcx]),([6,63,wW,wc,wf,wS,wb],[hn,hK,hz,hb]),([6,63,wW,we,wj,wd,wb],[hb,hK,hz,hT]),([6,63,wW,we,wf,wu,ww],[hbB]),([6,63,wW,wf,wd,wu,wE],[hbC]),([6,63,wap,wc,we,wd,wo],[hb,hL]),([6,63,wap,wc,wm,wg,wb],[hl,hb,hL]),([6,63,wap,we,wj,wd,wb],[hb,hL]),([6,63,1188,wc,wf,wb,ww],[hck,hcP,hcS]),([6,63,1188,wc,wd,wb,wn],[hcx,hM]),([6,63,1320,wc,we,wn,ww],[hW,(1024,99759),hbD]),([6,63,1320,we,wd,wu,wn],[hb3]),([6,63,1387,wc,wf,wd,wb],[haK,h8]),([6,63,1519,wc,we,wm,wb],[hw,(1024,4463),(1024,4593)]),([6,63,wak,wc,wm,wd,wb],[hl,haK,h8]),([6,63,wak,wc,w7,wd,wb],[haK,h8]),([6,63,wak,wc,wf,wk,wd],[h8]),([6,63,wak,wc,wf,w2,wb],[haK,(1024,2641)]),([6,63,wak,wc,wf,wd,wb],[haK,h8]),([6,63,wak,wc,wf,wd,wx],[hl,h8])]
def b25 : List Row := [([6,63,wak,wc,wf,wd,wy],[h8]),([6,63,wak,wc,wf,wp,wb],[haK,h8]),([6,63,wak,wc,wq,wd,wb],[hQ,haK]),([6,63,wak,wc,235387,wd,wb],[hb]),([6,63,wak,wc,wG,wd,wb],[haK]),([6,63,wak,wc,wd,wb,wn],[hn,hbf,hW,hcl]),([6,63,wak,wc,wd,wb,wt],[haK]),([6,63,wak,wf,wl,wd,wb],[]),([6,63,wak,wf,wd,wb,wu],[hbf]),([6,63,wak,wf,wd,wb,wi],[(1024,1231),hm]),([6,63,wc,wh,4228,wR,wb],[hn,(1024,178563)]),([6,63,wc,wh,we,wR,wk],[hb,hp]),([6,63,wc,wh,we,wR,wb],[hb,hp]),([6,63,wc,wh,we,wR,wx],[hL,ha9]),([6,63,wc,wh,we,wR,wy],[h6]),([6,63,wc,wh,we,wR,wbE],[hb,hp]),([6,63,wc,wh,we,70292,wb],[(1024,178563),hb,hA,(1024,342408)]),([6,63,wc,wh,we,wbx,wb],[hb,hp,hcT,(1024,377026)]),([6,63,wc,wh,we,wal,wd],[hb,hp]),([6,63,wc,wh,we,590352,wb],[hb,hp]),([6,63,wc,wh,we,590352,wy],[h6]),([6,63,wc,wh,we,wd,wo],[hb,hp])]
def t22 : BT := .nd (blockTree b24) [6,63,1915,1986,233736,860688,1722235] (blockTree b25)
def b26 : List Row := [([6,63,wc,wh,we,wd,waI],[hb,hp]),([6,63,wc,wh,we,wd,wby],[hL,ha9]),([6,63,wc,wh,we,wd,1787176],[hP,hbL]),([6,63,wc,wh,we,wd,wbE],[hb,hp]),([6,63,wc,wh,we,wd,wbg],[h6]),([6,63,wc,wh,we,wg,wo],[hl,hb,hp]),([6,63,wc,wh,we,wp,wo],[hb,hp]),([6,63,wc,wh,we,wb,wbE],[hb,hck,hp]),([6,63,wc,wh,we,wb,2031087],[hb,hp]),([6,63,wc,wh,31380,wm,wb],[hw,hb,hb2,hp]),([6,63,wc,wh,wm,wk,wg],[hl,hb,hp]),([6,63,wc,wh,wm,wS,wb],[hl,hn,haQ]),([6,63,wc,wh,wm,wg,wb],[hl,hb,hp]),([6,63,wc,wh,wm,wg,wx],[hl,hL,ha9]),([6,63,wc,wh,wm,wg,wy],[hl,h6]),([6,63,wc,wh,wm,wg,wo],[hl,hb,hp]),([6,63,wc,wh,wm,wI,wb],[hl,hb,hp]),([6,63,wc,wh,waq,wg,wb],[hl,hb,hp]),([6,63,wc,wh,waE,wg,wb],[hl,hb,hp]),([6,63,wc,wh,wA,wg,wb],[ho,hl,hQ,hd,hr]),([6,63,wc,wh,65668,wd,wb],[hn,h0]),([6,63,wc,wh,65800,wg,wb],[hb,hp])]
def b27 : List Row := [([6,63,wc,wh,wR,wg,wb],[hl,hb,hp]),([6,63,wc,wh,wR,wb,wr],[hb,hp]),([6,63,wc,wh,wC,wg,wb],[hb2]),([6,63,wc,wh,70292,wd,wb],[hw,hn,(1024,178563),hM]),([6,63,wc,wh,wO,wd,wo],[hb,hp]),([6,63,wc,wh,wan,wg,wb],[hl,ha,hb,hh]),([6,63,wc,wh,w7,wg,wb],[ha,hb,hh]),([6,63,wc,wh,wf,wk,wS],[haQ,hb]),([6,63,wc,wh,wf,wS,wb],[hn,haQ,hb]),([6,63,wc,wh,wf,wS,wx],[hl,hai,(1024,14760)]),([6,63,wc,wh,wf,wS,wbC],[hn,h0,hb]),([6,63,wc,wh,wf,wS,wy],[hP]),([6,63,wc,wh,wf,877204,wb],[ha,hb,hcy]),([6,63,wc,wh,wf,877204,wy],[hP]),([6,63,wc,wh,wf,wah,wb],[ha,hb,hh]),([6,63,wc,wh,wf,wg,wo],[ha,hb,hh]),([6,63,wc,wh,wf,1236331,wb],[hn,haQ,hb]),([6,63,wc,wh,wq,wS,wb],[hQ,hj,(1024,181672)]),([6,63,wc,wh,wbL,wd,wbC],[h0]),([6,63,wc,wh,wbL,wS,wb],[hn,h0,hb]),([6,63,wc,wh,wG,wS,wb],[hb]),([6,63,wc,wh,waM,wg,wb],[hl,hb,hp])]
def t23 : BT := .nd (blockTree b26) [6,63,1986,2047,66064,96916,1721376] (blockTree b27)
def t24 : BT := .nd t22 [6,63,1986,2047,30852,860688,1786920] t23
def b28 : List Row := [([6,63,wc,wh,wd,wo,wr],[hb,hp]),([6,63,wc,wh,wS,wb,wn],[hn,hbf,hcP,haQ,hcl]),([6,63,wc,wh,wS,wb,wt],[hn,haQ]),([6,63,wc,wh,wah,wb,wt],[ha,hh]),([6,63,wc,wh,wg,wb,wo],[hQ,hb,(1024,165233),hz,hp,(1024,329073)]),([6,63,wc,wh,wg,wb,waD],[ha,hh]),([6,63,wc,wh,wg,wb,way],[hb,hp]),([6,63,wc,wh,wg,wo],[hi,hy,hV,hO,hb,hr,hz,hp,he]),([6,63,wc,wh,wg,wn,ww],[hb,haX,hcU]),([6,63,wc,wh,wE,wn,ww],[hn,hbb]),([6,63,wc,w1,wg,wo],[hb,hd]),([6,63,wc,w1,wg,wbD],[hb,hd,(1025,397908),(1025,403028)]),([6,63,wc,4228,wR,wb],[hn,hs]),([6,63,wc,6143,wf,wg,wb],[h3,hh]),([6,63,wc,waF,wg,wo],[hb,hd]),([6,63,wc,wX,wf,wag,wd],[]),([6,63,wc,wX,wal,wd],[hn,hs]),([6,63,wc,wX,wd,wo],[hn,hs]),([6,63,wc,waN,wg,wo],[ho,hb,hd]),([6,63,wc,w9,wd,wo],[hb,hd]),([6,63,wc,w9,wp,wo],[hb,hd]),([6,63,wc,waf,wd,wo],[hb,hd])]
def b29 : List Row := [([6,63,wc,we,wM,74256,wb],[hb]),([6,63,wc,we,wM,wd,wo],[hb]),([6,63,wc,we,wm,wag,wd],[hl]),([6,63,wc,we,wm,wd,w5],[hl]),([6,63,wc,we,wm,wd,wU],[hb0]),([6,63,wc,we,wm,wb,2095632],[hl]),([6,63,wc,we,65568,wd,wu],[hb]),([6,63,wc,we,wA,wbn,wd],[hw,hb]),([6,63,wc,we,wA,wd,wL],[hb1]),([6,63,wc,we,wR,wC,wb],[hb,hp]),([6,63,wc,we,wR,wk],[hb,hd]),([6,63,wc,we,wR,wb],[hb,hd]),([6,63,wc,we,wR,wb,wQ],[hao]),([6,63,wc,we,wR,wbE],[hb,hd]),([6,63,wc,we,66592,wd,wb],[hb,hK]),([6,63,wc,we,66623,wd,wb],[hL,hb]),([6,63,wc,we,wC,wk,wd],[hp]),([6,63,wc,we,wC,wd,wb],[hb,hp]),([6,63,wc,we,wC,wd,wx],[hL,ha9]),([6,63,wc,we,wC,wd,wy],[h6,hb0]),([6,63,wc,we,wC,wd,wo],[hb,hp]),([6,63,wc,we,wC,wd,wby],[hL,ha9])]
def t25 : BT := .nd (blockTree b28) [6,63,1986,30852,32767,66064,1721376] (blockTree b29)
def b30 : List Row := [([6,63,wc,we,wC,wg,wb],[ho,hb,hp]),([6,63,wc,we,wC,wp,wb],[h6,hp]),([6,63,wc,we,70292,wb],[hb,hd]),([6,63,wc,we,71679,wd,wb],[hb]),([6,63,wc,we,71679,wg,wb],[hb]),([6,63,wc,we,74256,wb],[hb,hd]),([6,63,wc,we,wbx,wb],[hb,hd]),([6,63,wc,we,wac,wag,wd],[]),([6,63,wc,we,102719,wbn,wd],[]),([6,63,wc,we,104447,wk,wd],[hb]),([6,63,wc,we,104447,wd,wb],[hb]),([6,63,wc,we,169455,wf,wb],[]),([6,63,wc,we,198192,wb],[hb,hT]),([6,63,wc,we,233472,wd,w5],[]),([6,63,wc,we,wao,wd,wU],[]),([6,63,wc,we,wf,w0,wag],[]),([6,63,wc,we,wf,374845,wd],[]),([6,63,wc,we,wf,wag,wd],[]),([6,63,wc,we,wf,wag,wg],[]),([6,63,wc,we,wf,wag,wp],[]),([6,63,wc,we,wf,wd,w5],[]),([6,63,wc,we,wf,wd,wU],[])]
def b31 : List Row := [([6,63,wc,we,wf,wg,w5],[]),([6,63,wc,we,wf,wg,wU],[ho]),([6,63,wc,we,wf,wp,w5],[]),([6,63,wc,we,wf,wp,wU],[]),([6,63,wc,we,wf,w5,2056720],[hw]),([6,63,wc,we,wf,wb,1927696],[]),([6,63,wc,we,wf,wb,2056720],[]),([6,63,wc,we,waO,wbi,wu],[]),([6,63,wc,we,wq,wag,wd],[]),([6,63,wc,we,wq,wd,w5],[]),([6,63,wc,we,wq,wd,wU],[]),([6,63,wc,we,wq,wd,wbA],[]),([6,63,wc,we,234792,861744,wb],[]),([6,63,wc,we,wG,wag,wd],[]),([6,63,wc,we,wG,wd,w5],[]),([6,63,wc,we,wG,waG,wb],[hM]),([6,63,wc,we,270864,wal],[hap,has]),([6,63,wc,we,270864,wo],[hap,has]),([6,63,wc,we,274431,wd,wb],[]),([6,63,wc,we,302047,wd],[haY,hbn]),([6,63,wc,we,309727,wd],[hb,hd]),([6,63,wc,we,309983,wd],[hb,ha3])]
def t26 : BT := .nd (blockTree b30) [6,63,1986,30852,233736,860690,1722367] (blockTree b31)
def t27 : BT := .nd t25 [6,63,1986,30852,67583,860688,1787903] t26
def t28 : BT := .nd t24 [6,63,1986,2047,860688,883348,1786912] t27
def t29 : BT := .nd t21 [6,63,1056,1986,30852,66064,1721376] t28
def t30 : BT := .nd t14 [5,2047,30852,860735,862162,1786912] t29
def b32 : List Row := [([6,63,wc,we,wal,wg],[hb,hd]),([6,63,wc,we,wal,wp],[hb,hd]),([6,63,wc,we,310271,wd],[hd,hm]),([6,63,wc,we,w0,wo],[hb,hd]),([6,63,wc,we,wag,wd,wn],[]),([6,63,wc,we,wag,wd,wt],[]),([6,63,wc,we,589864,wd,wu],[hb]),([6,63,wc,we,590352,wb],[hb,hd]),([6,63,wc,we,591144,wd,wb],[hP]),([6,63,wc,we,591167,wd,wb],[hbz]),([6,63,wc,we,591871,wd,wb],[hb,hp]),([6,63,wc,we,wa7,wo],[hap,has]),([6,63,wc,we,796407,wd,wb],[]),([6,63,wc,we,796415,wd,wb],[]),([6,63,wc,we,796671,wd,wb],[]),([6,63,wc,we,w2,wo],[hb,hd]),([6,63,wc,we,wd,wN,wo],[hb]),([6,63,wc,we,wd,wN,was],[hP]),([6,63,wc,we,wd,wN,1787176],[hP]),([6,63,wc,we,wd,1300744,wb],[]),([6,63,wc,we,wd,w5,1822984],[]),([6,63,wc,we,wd,w5,wn],[]),([6,63,wc,we,wd,w5,wt],[])]
def b33 : List Row := [([6,63,wc,we,wd,wU,1823039],[]),([6,63,wc,we,wd,wU,wn],[]),([6,63,wc,we,wd,wU,wt],[]),([6,63,wc,we,wd,wb,1822720],[]),([6,63,wc,we,wd,wb,1822984],[]),([6,63,wc,we,wd,wb,2029568],[hao,h9]),([6,63,wc,we,wd,1785888],[hb,hR]),([6,63,wc,we,wd,wo],[hb,hd]),([6,63,wc,we,wd,wo,wQ],[hao]),([6,63,wc,we,wd,1786916],[hb,hd]),([6,63,wc,we,wd,was],[hP,hd]),([6,63,wc,we,wd,waI],[hb,hd]),([6,63,wc,we,wd,1787176],[hP,ha3]),([6,63,wc,we,wd,wbE],[hb,hd]),([6,63,wc,we,wd,wbH],[haY,hbn]),([6,63,wc,we,wd,1795116],[haY,hbn]),([6,63,wc,we,wd,1795120],[h9,h8]),([6,63,wc,we,wH,wo],[hp,hr]),([6,63,wc,we,waU,wo],[hd,hb]),([6,63,wc,we,wD,wv,wo],[hb4,hp,hb5]),([6,63,wc,we,wD,wv,was],[hb4,hbL,hb5]),([6,63,wc,we,wa1,wo],[hb,hd])]
def t31 : BT := .nd (blockTree b32) [6,63,1986,30852,860688,1720383,1823016] (blockTree b33)
def b34 : List Row := [([6,63,wc,we,waY,wo],[hb,hd]),([6,63,wc,we,wg,wo],[hb,hd]),([6,63,wc,we,wg,was],[hP,hd]),([6,63,wc,we,wg,waI],[hb,hd]),([6,63,wc,we,waG,wo],[ha,hc]),([6,63,wc,we,wI,wo],[hb,hd]),([6,63,wc,we,wp,wo],[hb,hd]),([6,63,wc,we,wp,was],[hP,hd]),([6,63,wc,we,wp,waI],[hb,hd]),([6,63,wc,we,wp,wbH],[hbn,hb]),([6,63,wc,we,waP,wo],[hb,hd]),([6,63,wc,we,waz,wo],[hap,has]),([6,63,wc,we,wb,wbE],[hb,hR,hcV]),([6,63,wc,we,wb,2031087],[hb,hd]),([6,63,wc,we,waV,wo],[hb,hd]),([6,63,wc,we,wo,1826287],[hap,has]),([6,63,wc,wJ,wf,wd,wy],[]),([6,63,wc,wJ,wd,wo],[hp,hr]),([6,63,wc,waQ,66048,wb],[hd,hb]),([6,63,wc,waQ,wd,wo],[hd,hb]),([6,63,wc,wbc,wf,wbi,wu],[]),([6,63,wc,wbc,wf,wg,wu],[])]
def b35 : List Row := [([6,63,wc,wz,wF,wd,wo],[hbY,hp,hbA]),([6,63,wc,wz,wj,wg,wb],[hl,hbE,hL,hb,hN]),([6,63,wc,wz,wbu,wg,wb],[hL,hN,hag]),([6,63,wc,wz,wf,wbn,wg],[]),([6,63,wc,wz,wf,wg,wL],[hQ]),([6,63,wc,wz,wl,wg,wu],[hag]),([6,63,wc,wz,wg,wu,wn],[hZ,hP]),([6,63,wc,wz,wg,wo],[hv,hbN,hm,hN,he]),([6,63,wc,31380,wm,wb],[hb,hd]),([6,63,wc,31908,wf,861744,wb],[]),([6,63,wc,31908,wf,wg,wb],[]),([6,63,wc,31908,234792,wd,wb],[]),([6,63,wc,31935,wf,wg,wb],[]),([6,63,wc,wM,wm,wg,wb],[hl,hb]),([6,63,wc,wM,wV,wg,wb],[hb]),([6,63,wc,wM,wO,wd,wb],[]),([6,63,wc,wM,wf,wk,wg],[]),([6,63,wc,wM,wf,wg,wb],[]),([6,63,wc,wM,wf,wg,wx],[hl]),([6,63,wc,wM,wf,wg,wy],[]),([6,63,wc,wM,wf,wI,wb],[]),([6,63,wc,wM,wq,wg,wb],[hQ])]
def t32 : BT := .nd (blockTree b34) [6,63,1986,30884,233768,860688,1722338] (blockTree b35)
def t33 : BT := .nd t31 [6,63,1986,30852,864784,1791008] t32
def b36 : List Row := [([6,63,wc,wM,ws,wg,wb],[]),([6,63,wc,wM,wa8,wg,wb],[hQ]),([6,63,wc,wM,262143,wg,wb],[]),([6,63,wc,wM,wg,wb,wn],[hZ,hav]),([6,63,wc,wM,wg,wb,wt],[ha]),([6,63,wc,39375,wg,wn],[hb,hd]),([6,63,wc,39375,wE,wn],[hn,hs]),([6,63,wc,39375,wn,w3],[hbD,hn]),([6,63,wc,wm,wC,wg,wb],[ho,hb,hp]),([6,63,wc,wm,wal,wg],[ho,hb,hd]),([6,63,wc,wm,wbO,wk],[ho,hn,hs]),([6,63,wc,wm,wbO,wb],[ho,hn,hs]),([6,63,wc,wm,wbF,wk],[ho,hb,hd]),([6,63,wc,wm,wbF,wb],[ho,hb,hd]),([6,63,wc,wm,wk,wbz],[ho,hn,hs]),([6,63,wc,wm,wk,wg],[ho,hb,hd]),([6,63,wc,wm,wk,wI],[ho,hb,hd]),([6,63,wc,wm,wam,wg],[ho,hF,hd,hm]),([6,63,wc,wm,wbo,wb],[hb,hd]),([6,63,wc,wm,wbp,wb],[hb,hd]),([6,63,wc,wm,wd,wb,wad],[ho]),([6,63,wc,wm,wS,wb],[ho,hn,hs]),([6,63,wc,wm,wN,wg,wb],[ho,hb])]
def b37 : List Row := [([6,63,wc,wm,wah,wb],[ho,hb,hd]),([6,63,wc,wm,wg,884735,wb],[ho,hb]),([6,63,wc,wm,wg,wL],[ho,hb,hR]),([6,63,wc,wm,wg,wb],[ho,hb,hd]),([6,63,wc,wm,wg,wb,wQ],[ho,hb,hao]),([6,63,wc,wm,wg,waK],[ho,hb,hd]),([6,63,wc,wm,wg,waS],[ho,hP,hd]),([6,63,wc,wm,wg,waL],[ho,hb,hd]),([6,63,wc,wm,wg,1721396],[ho,hb,hd]),([6,63,wc,wm,wg,wo],[ho,hb,hd]),([6,63,wc,wm,waC,wb],[ho,hp,hr]),([6,63,wc,wm,wbh,war,wb],[ho,hbY,hp,hbA]),([6,63,wc,wm,wbP,wb],[ho,ha,hc]),([6,63,wc,wm,wI,wb],[ho,hb,hd]),([6,63,wc,wm,wI,wo],[ho,hb,hd]),([6,63,wc,wm,1279339,wb],[hb,hd]),([6,63,wc,wm,wbq,wb],[hb,hd]),([6,63,wc,wm,wb,1754475],[ho,hn,hs]),([6,63,wc,65538,wg,wb],[ho,hp,hr,he]),([6,63,wc,65540,wg,wb],[ho,hb,hd]),([6,63,wc,waq,wk,wg],[ho,hb,hd]),([6,63,wc,waq,wN,wg,wb],[ho,hb])]
def t34 : BT := .nd (blockTree b36) [6,63,1986,65536,866964,1721376] (blockTree b37)
def b38 : List Row := [([6,63,wc,waq,wg,was],[ho,hb,hd,(1025,102996)]),([6,63,wc,waq,wI,wb],[ho,hb,hd]),([6,63,wc,waE,wk,wg],[ho,hb,hd]),([6,63,wc,waE,wg,wb],[ho,hb,hd]),([6,63,wc,waE,wg,waI],[ho,hb,hd]),([6,63,wc,waE,wI,wb],[ho,hb,hd]),([6,63,wc,65556,wg,wb],[ho,hb,hd]),([6,63,wc,65568,wg,wb],[ho,hF,hd,hm]),([6,63,wc,wA,wj,wg,wb],[hl,hp,hL,hN,hd]),([6,63,wc,wA,wC,wg,wb],[ho,hl,hQ,hd,hr]),([6,63,wc,wA,wk,wg],[hv,ho,hl,hr,hm]),([6,63,wc,wA,wv,wg,wb],[hl,hp,hL,hN,hd]),([6,63,wc,wA,wg,war,wb],[hl,hw,hbX,hr,hL,hN]),([6,63,wc,wA,wg,wb],[hv,ho,hr,hm,hN,he]),([6,63,wc,wA,wg,wb,wu],[hb,(1024,345250),hr,hbZ]),([6,63,wc,wA,wg,wb,wi],[hbX,hL,hb3,hr]),([6,63,wc,wA,wg,wx],[hv,hd,hm,hcj,he]),([6,63,wc,wA,wg,wu],[hv,hF,hN,hb3,hp,he]),([6,63,wc,wA,wg,wo],[hv,ho,hr,hm,hN,he]),([6,63,wc,wA,wg,wby],[hv,hd,hm,hr,he]),([6,63,wc,wA,wI,wb],[hv,ho,hr,hm,hN,he]),([6,63,wc,65668,wd,wb],[hn,hs])]
def b39 : List Row := [([6,63,wc,65800,wg,wb],[hb,hd]),([6,63,wc,65810,wg,wb],[hj,hr,he]),([6,63,wc,65855,wv,wg,wb],[hr,hL,hN]),([6,63,wc,65855,wg,wb],[hr,hm,hN,he]),([6,63,wc,wR,wbx,wb],[ho,hb,hd]),([6,63,wc,wR,wg,wb],[ho,hb,hd]),([6,63,wc,wR,wb,wr],[hb,hd]),([6,63,wc,66111,wg,wb],[hv,ho,hr,hm,hN,he]),([6,63,wc,wC,wO,wd,wb],[hb,hp]),([6,63,wc,wC,wf,wg,wb],[ha,hh]),([6,63,wc,wC,wd,wg,wb],[hl,hb,hp]),([6,63,wc,wC,wd,wb,wr],[hb,h8,hp]),([6,63,wc,wC,wg,wb],[hi,hy,hO,hbX,hbZ,hz,hb,he]),([6,63,wc,wV,wN,wg,wb],[ho,hb]),([6,63,wc,wV,wg,wo],[hb,hd]),([6,63,wc,69695,wv,wg,wb],[hl,hL,hp,hN]),([6,63,wc,70292,wd,wb],[hn,hs]),([6,63,wc,71679,wd,wg,wb],[hl,hb]),([6,63,wc,81920,wg,wb],[ho,hb,hd]),([6,63,wc,88196,wd,wb],[hb,hd]),([6,63,wc,88196,wp,wb],[hb,hd]),([6,63,wc,wO,wal,wd],[hb,hd])]
def t35 : BT := .nd (blockTree b38) [6,63,1986,65800,862207,883348,1721376] (blockTree b39)
def t36 : BT := .nd t34 [6,63,1986,65544,883348,1721376] t35
def t37 : BT := .nd t33 [6,63,1986,32767,235519,883348,1721376] t36
def b40 : List Row := [([6,63,wc,wO,wd,wo],[hb,hd]),([6,63,wc,wO,wg,wo],[hb,hd]),([6,63,wc,wO,wp,wo],[hb,hd]),([6,63,wc,wO,waP,wb],[hb,hd]),([6,63,wc,96404,wd,waI],[hd,hb]),([6,63,wc,98568,wg,wb],[hb,hd]),([6,63,wc,113036,wd,wn],[hu,hn]),([6,63,wc,waA,wg,wo],[ha,hc]),([6,63,wc,waW,wG,wd,wb],[hM]),([6,63,wc,waW,wd,wo],[ha,hc]),([6,63,wc,wan,wk,wg],[ha,hc]),([6,63,wc,wan,wg,wb],[ha,hc]),([6,63,wc,wan,wg,wo],[ha,hc]),([6,63,wc,wan,wbP,wb],[ho,ha,hc]),([6,63,wc,wan,wI,wb],[ha,hc]),([6,63,wc,196616,wg,wb],[ha,hc]),([6,63,wc,196656,wg,wb],[hb,hc]),([6,63,wc,196671,wg,wb],[hv,hc,hf,hb,hE,he]),([6,63,wc,227460,wd,wo],[ha,hc]),([6,63,wc,229384,wg,wb],[ha,hc]),([6,63,wc,w7,wk,wg],[ha,hc]),([6,63,wc,w7,wg,wb],[ha,hc]),([6,63,wc,w7,wI,wb],[ha,hc])]
def b41 : List Row := [([6,63,wc,229695,wg,wb],[hj,hc]),([6,63,wc,231291,wf,wd,wb],[h8]),([6,63,wc,231291,wd,wb],[h8,hb]),([6,63,wc,233472,wd,wb,wad],[]),([6,63,wc,wf,235387,wd,wb],[h8]),([6,63,wc,wf,wG,wS,wb],[hn,haQ,hb]),([6,63,wc,wf,wal,wg],[ha,hc]),([6,63,wc,wf,wk,wd,wad],[(1024,14530)]),([6,63,wc,wf,wk,wS],[hn,hs]),([6,63,wc,wf,wk,wN,wg],[ha]),([6,63,wc,wf,wk,wah],[ha,hc]),([6,63,wc,wf,wam,wv,wg],[hq]),([6,63,wc,wf,wag,wd,wg],[]),([6,63,wc,wf,wag,wd,wr],[]),([6,63,wc,wf,853883,wd,wb],[]),([6,63,wc,wf,wd,862075,wb],[]),([6,63,wc,wf,wd,wg,w5],[]),([6,63,wc,wf,wd,wg,wU],[haW]),([6,63,wc,wf,wd,1243268,wb],[]),([6,63,wc,wf,wd,w5,1734788],[hw]),([6,63,wc,wf,wd,w5,wr],[]),([6,63,wc,wf,wd,w5,wad],[hw])]
def t38 : BT := .nd (blockTree b40) [6,63,1986,229691,883348,1721376] (blockTree b41)
def b42 : List Row := [([6,63,wc,wf,wd,wb,1734788],[]),([6,63,wc,wf,wd,wb,1865860],[]),([6,63,wc,wf,wd,wb,wad],[]),([6,63,wc,wf,wd,wb,2095764],[]),([6,63,wc,wf,wd,wx,wad],[ho]),([6,63,wc,wf,wd,wy,wad],[]),([6,63,wc,wf,wbi,wg,wu],[hb]),([6,63,wc,wf,wD,wg,wL],[hj,haW]),([6,63,wc,wf,wS,wN,wb],[hn]),([6,63,wc,wf,wS,wb],[hn,hs]),([6,63,wc,wf,wS,wb,wQ],[hn,(1024,428207)]),([6,63,wc,wf,wS,wbC],[hn,hs]),([6,63,wc,wf,861744,wg,wb],[hb]),([6,63,wc,wf,861759,wg,wb],[hj]),([6,63,wc,wf,wN,wg,wb],[ha]),([6,63,wc,wf,wN,wg,wx],[hJ,(1024,17809)]),([6,63,wc,wf,wN,wg,wy],[h3,haW]),([6,63,wc,wf,wN,wI,wb],[h8,hb]),([6,63,wc,wf,862868,wb],[hn,hs]),([6,63,wc,wf,877204,wb],[ha,hc]),([6,63,wc,wf,wah,wb],[ha,hc]),([6,63,wc,wf,wg,1234944,wb],[])]
def b43 : List Row := [([6,63,wc,wf,wg,wo],[ha,hc]),([6,63,wc,wf,wg,was],[ha,hc]),([6,63,wc,wf,wg,waI],[ha,hc]),([6,63,wc,wf,waT,wo],[ha,hc]),([6,63,wc,wf,wI,wo],[ha,hc]),([6,63,wc,wf,1217899,wb],[ha,hc]),([6,63,wc,wf,1236331,wb],[hn,hs]),([6,63,wc,wf,wp,wb,wad],[]),([6,63,wc,wq,wd,wb,wad],[hw]),([6,63,wc,wq,wS,wb],[hj,hs]),([6,63,wc,wq,wv,wg,wx],[haa,hbz,(1024,17809),(1024,17832)]),([6,63,wc,wq,wN,wg,wb],[hc,(1024,17809)]),([6,63,wc,wq,wah,wb],[hj,hc]),([6,63,wc,wq,wg,wo],[hj,hc]),([6,63,wc,wq,wg,waI],[hj,hc]),([6,63,wc,wbL,wd,wbC],[hn,(1024,197807)]),([6,63,wc,wbL,wS,wb],[hn,hs]),([6,63,wc,235387,wd,wb],[h8,hb]),([6,63,wc,wG,wd,wb,wad],[hn]),([6,63,wc,wG,wS,wb],[hb,hd]),([6,63,wc,wG,wN,wg,wb],[hb,hA,hM]),([6,63,wc,ws,wg,wo],[ha,hc])]
def t39 : BT := .nd (blockTree b42) [6,63,1986,233736,883348,1721376,2064384] (blockTree b43)
def t40 : BT := .nd t38 [6,63,1986,233736,860688,1720383,2066299] t39
def b44 : List Row := [([6,63,wc,262739,wn,ww],[hn,hbD]),([6,63,wc,273044,wd,wb],[hn,hs,hg]),([6,63,wc,waH,862868,wb],[hn,hs,hg]),([6,63,wc,waH,wg,ww],[haX,hd,hg]),([6,63,wc,waH,wE,ww],[hn,hs]),([6,63,wc,waH,w3,ww],[hn,(1024,197807)]),([6,63,wc,293524,wd,wb],[h9,hb]),([6,63,wc,293591,wg,wb],[hb,hd]),([6,63,wc,wal,wd,wg],[hb,hd]),([6,63,wc,wal,wd,wr],[hb,hd]),([6,63,wc,wal,wg],[hi,hF,hb,hr]),([6,63,wc,wal,wg,wb],[hb,hd,hg]),([6,63,wc,wal,wg,wo],[hb,hd,hg]),([6,63,wc,361307,wn,ww],[hn,hs]),([6,63,wc,wk,waM,wg],[hl,hb,hd]),([6,63,wc,wk,wbo,wd],[h9,hb]),([6,63,wc,wk,wbp,wd],[h9,hb]),([6,63,wc,wk,wd,wbq],[h8,hb]),([6,63,wc,wk,wah,wt],[ha,hc]),([6,63,wc,wk,wg,wo],[hb,hd]),([6,63,wc,wk,wg,waD],[ha,hc]),([6,63,wc,wk,wg,way],[hb,hd])]
def b45 : List Row := [([6,63,wc,540672,wg,wo],[ho,hb,hd]),([6,63,wc,waZ,wd,wo],[hb,hd]),([6,63,wc,waM,wg,wb],[ho,hb,hd]),([6,63,wc,waM,wg,wo],[ho,hb,hd]),([6,63,wc,waM,wI,wb],[ho,hb,hd]),([6,63,wc,589840,wg,wb],[ho,hb,hd]),([6,63,wc,589864,wg,wb],[ho,hF,hd,hm]),([6,63,wc,589887,wg,wb],[hv,ho,hr,hm,hN,he]),([6,63,wc,606208,wg,wb],[ho,hb,hd]),([6,63,wc,606208,wg,wo],[ho,hb,hd]),([6,63,wc,620676,wd,wo],[hb,hd]),([6,63,wc,wbo,wd,wb],[h9,hb]),([6,63,wc,wbo,wah,wb],[hb,hd]),([6,63,wc,wbo,wp,wb],[hb,hd]),([6,63,wc,wbo,wb,ww],[haX,hd]),([6,63,wc,817300,wd,wb],[hd,hb]),([6,63,wc,wbp,wd,wb],[h9,hb]),([6,63,wc,wbp,wg,wb],[hb,hd]),([6,63,wc,wbp,wp,wb],[hb,hd]),([6,63,wc,wbp,wb,way],[hb,hd]),([6,63,wc,wbp,wb,ww],[haX,hd]),([6,63,wc,w2,wo,wr],[hb,hd])]
def t41 : BT := .nd (blockTree b44) [6,63,1986,524288,883348,1786912] (blockTree b45)
def b46 : List Row := [([6,63,wc,wd,wg,was],[hP,hd]),([6,63,wc,wd,wg,waI],[hb,hd]),([6,63,wc,wd,wI,wo],[hb,hd]),([6,63,wc,wd,1279339,wb],[h8,hb]),([6,63,wc,wd,wbq,wb],[h8,hb]),([6,63,wc,wd,wb,wn,wad],[hbf,hW,hcl]),([6,63,wc,wd,wb,1824107],[h8,hn,hg]),([6,63,wc,wd,wb,wt,wad],[hb]),([6,63,wc,wd,wb,1865860],[hb,hd]),([6,63,wc,wd,wbC,wn],[hcx,hn,hg]),([6,63,wc,wd,wo,2000763],[hb,hd]),([6,63,wc,wd,wo,wr],[hb,hd]),([6,63,wc,wd,wo,wa2],[hb,hd]),([6,63,wc,wd,wo,wa3],[hb,hd]),([6,63,wc,wd,wo,wa4],[hn,hs]),([6,63,wc,wd,was,wr],[hP,hd]),([6,63,wc,wd,waI,wr],[hb,hd]),([6,63,wc,wd,wbH,wr],[h8,hb]),([6,63,wc,wd,wn,1984115],[(1024,2447),hu]),([6,63,wc,wD,wg,wu,wn],[hP,hbf,hj]),([6,63,wc,wD,wg,wo],[hv,hr,hm,hN,he]),([6,63,wc,wD,wg,was],[hv,hr,hm,(1024,214114),he])]
def b47 : List Row := [([6,63,wc,wS,wb,wt],[hn,hs]),([6,63,wc,wN,wg,wb,wn],[hb,(1024,116113),hbf]),([6,63,wc,wN,wg,wb,wt],[hb2,hn]),([6,63,wc,862868,wb,wn],[hn,hs,hg]),([6,63,wc,wah,wb,wn],[hb,hd,hg]),([6,63,wc,wah,wb,wt],[ha,hc]),([6,63,wc,wah,wb,wbs],[ha,hc]),([6,63,wc,wah,wb,waD],[ha,hc]),([6,63,wc,wah,wb,wbd],[hb,hd]),([6,63,wc,wg,wg,wo],[hb,hd]),([6,63,wc,wg,wbh,wo],[hv,hd,hm,hp,hN,he]),([6,63,wc,wg,wY,wo],[ha,hc]),([6,63,wc,wg,waT,wo],[ha,hc]),([6,63,wc,wg,wI,wo],[hb,hd]),([6,63,wc,wg,wp,wo],[hb,hd]),([6,63,wc,wg,1279339,wb],[hb,hd]),([6,63,wc,wg,1507327,wb],[hb,hd]),([6,63,wc,wg,wb,wo],[hb,hd,hg]),([6,63,wc,wg,wb,was],[hb,hd,hg]),([6,63,wc,wg,wb,waI],[hb,hd]),([6,63,wc,wg,wb,wby],[hv,hbc,hd,hm,ha4,he]),([6,63,wc,wg,wb,1803560],[hb,hd])]
def t42 : BT := .nd (blockTree b46) [6,63,1986,860820,1721376,1824040] (blockTree b47)
def t43 : BT := .nd t41 [6,63,1986,860688,883348,1786912] t42
def t44 : BT := .nd t40 [6,63,1986,260492,1008144,1824040] t43
def t45 : BT := .nd t37 [6,63,1986,96388,852496,1721376] t44
def b48 : List Row := [([6,63,wc,wg,wb,1865909],[hh,hq]),([6,63,wc,wg,wb,waD],[ha,hc]),([6,63,wc,wg,wb,1867519],[ha,hc]),([6,63,wc,wg,wb,1900543],[ha,hc]),([6,63,wc,wg,wb,1998583],[hb,hd]),([6,63,wc,wg,wb,w8],[hp,hL,hR,he]),([6,63,wc,wg,wb,2031103],[hb,hd]),([6,63,wc,wg,wb,2031359],[hb,hd]),([6,63,wc,wg,wb,way],[hb,hd]),([6,63,wc,wg,wx,wo],[hd,hm,ha4,hp,(1024,329073),he]),([6,63,wc,wg,wE,wo],[hp,hd,hg]),([6,63,wc,wg,wo],[hi,hb,hr,he,hg]),([6,63,wc,wg,wo,wo],[hb,hd,hg]),([6,63,wc,wg,wo,wby],[hv,hbc,hd,hm,ha4,hp,he]),([6,63,wc,wg,wo,wb7],[hp,hd,hg]),([6,63,wc,wg,wo,wn],[hb,hd]),([6,63,wc,wg,wo,wt],[(140,0),ha,hc]),([6,63,wc,wg,wo,way],[hb,hd]),([6,63,wc,wg,wo,ww],[haX,hd,hg]),([6,63,wc,wg,wo,waB],[hb,hd,hg]),([6,63,wc,wg,wo,wr],[hb,hd]),([6,63,wc,wg,wo,wi],[hp,hL,hR,hr,he]),([6,63,wc,wg,was],[hi,haD,hP,hr,he,hg])]
def b49 : List Row := [([6,63,wc,wg,wby],[hL,hr,he]),([6,63,wc,wg,wbD,ww],[haX,hd]),([6,63,wc,wg,wn,ww],[haX,hd]),([6,63,wc,wg,wn,2057791],[(1024,116131),hd]),([6,63,wc,wg,wa5,ww],[hj,hd]),([6,63,wc,waT,wn,ww],[hbg,hbD]),([6,63,wc,wI,1279339,wb],[hb,hd]),([6,63,wc,wI,wb,wo],[hb,hd]),([6,63,wc,wI,wb,waD],[ha,hc]),([6,63,wc,wI,wb,way],[hb,hd]),([6,63,wc,wI,wo],[hi,hb,hr,he]),([6,63,wc,wI,wn,ww],[haX,hd,hg]),([6,63,wc,1217899,wb,wt],[ha,hc]),([6,63,wc,wp,1279339,wb],[h8,hb]),([6,63,wc,wp,wbq,wb],[h8,hb]),([6,63,wc,wp,wo,wr],[hb,hd]),([6,63,wc,waP,wbq,wb],[(1024,2641),hb]),([6,63,wc,wbq,wb,ww],[haX,h8,hg]),([6,63,wc,wb,wo,waB],[hn,hs,hg]),([6,63,wc,wE,wo,ww],[hn,hs,hg]),([6,63,wc,wE,wn,ww],[hn,hs]),([6,63,wc,wo,wb7,ww],[hn,hs,hg])]
def t46 : BT := .nd (blockTree b48) [6,63,1986,883348,1786928] (blockTree b49)
def b50 : List Row := [([6,63,wc,wo,waB],[hz,hs,hn,hg]),([6,63,wc,wb7,wn,ww],[hn,hs]),([6,63,wc,wn,w3,ww],[hbD,hn]),([6,63,wae,wh,wf,wS,wb],[hn,h0,hb]),([6,63,wae,we,wd,wo],[hd,hb]),([6,63,wae,wm,wg,wb],[ho,hb,hd]),([6,63,wae,wf,860816,wb],[hn,hs]),([6,63,wae,wf,wS,wb],[hn,hs]),([6,63,waw,we,66048,wb],[hd,hb]),([6,63,waw,we,wR,wb],[hd,hb]),([6,63,waw,we,wd,wo],[hd,hb]),([6,63,waw,wm,wg,wb],[ho,hb,hd]),([6,63,2006,wm,wg,wb],[ho,hd,hb]),([6,63,w6,we,wj,wd,wb],[hbE]),([6,63,w6,we,wl,wd,wu],[]),([6,63,w6,we,wd,wo],[hd,hm]),([6,63,w6,wF,wf,wg,wb],[ha]),([6,63,w6,wm,wg,wb],[ho,hd,hK]),([6,63,w6,wf,wv,wg,wb],[hq,ha]),([6,63,wh,we,wF,wR,wb],[hb,hay,hcT]),([6,63,wh,we,wF,wd,wo],[hb,hay]),([6,63,wh,we,wR,waa,wb],[hb,hp])]
def b51 : List Row := [([6,63,wh,we,wR,wb,wi],[hm]),([6,63,wh,we,wj,wk,wd],[hb]),([6,63,wh,we,wj,wd,wb],[hb]),([6,63,wh,we,wj,wd,wx],[hL]),([6,63,wh,we,wj,wd,wu],[hb]),([6,63,wh,we,wj,wd,wy],[h6]),([6,63,wh,we,wj,wd,wo],[hb,hp]),([6,63,wh,we,wj,wd,wa6],[hb,hp]),([6,63,wh,we,wj,wg,wb],[hb]),([6,63,wh,we,wj,wp,wb],[hb]),([6,63,wh,we,waa,wd,wb],[hb,hb6]),([6,63,wh,we,wbu,wd,wb],[hb]),([6,63,wh,we,wbu,wg,wb],[h6,hag]),([6,63,wh,we,wbQ,wd,wb],[]),([6,63,wh,we,wf,wd,wbA],[]),([6,63,wh,we,wf,wH,wu],[hA,hh]),([6,63,wh,we,wf,wH,wy],[]),([6,63,wh,we,wav,wd,wu],[]),([6,63,wh,we,wl,374813,wd],[]),([6,63,wh,we,wl,wd,wu],[]),([6,63,wh,we,wl,wg,wu],[hcX]),([6,63,wh,we,wl,wp,wu],[])]
def t47 : BT := .nd (blockTree b50) [6,63,2047,30852,66064,1721376,1722338] (blockTree b51)
def t48 : BT := .nd t46 [6,63,1986,1786912,1824040,2064052] t47
def b52 : List Row := [([6,63,wh,we,wd,wv,wo],[hb,hp]),([6,63,wh,we,wd,wv,1787168],[hl,hb,hp]),([6,63,wh,we,wd,wb,wa6],[]),([6,63,wh,we,wd,wb,w8],[hm]),([6,63,wh,we,wd,wu,waj],[]),([6,63,wh,we,wd,wo,wa6],[hK]),([6,63,wh,we,wd,wo,wi],[hm]),([6,63,wh,we,wn,wbN,ww],[(1024,99759)]),([6,63,wh,wJ,wf,wd,wu],[hA,hh]),([6,63,wh,wJ,wf,wd,wy],[]),([6,63,wh,wF,wm,wg,wb],[hl,hb,hcQ]),([6,63,wh,wm,wj,wg,wb],[hb,hp]),([6,63,wh,wm,wv,wg,wb],[hb,hp]),([6,63,wh,wm,wg,war,wb],[hb,hay]),([6,63,wh,wm,wg,wb,wu],[hK,(1024,165233),hbZ]),([6,63,wh,wm,wg,wb,wi],[hm]),([6,63,wh,65792,wv,wg,wb],[hb,hp]),([6,63,wh,wj,wO,wd,wb],[hb]),([6,63,wh,wj,wf,wg,wb],[ha,hb]),([6,63,wh,wj,wd,wg,wb],[hl,hb]),([6,63,wh,wj,wd,wb,wr],[hb]),([6,63,wh,wj,wg,wb],[hi,hy,hV,hb,hz,hp,hd,he]),([6,63,wh,wV,wv,wg,wb],[h6])]
def b53 : List Row := [([6,63,wh,wf,wl,wS,wb],[haQ]),([6,63,wh,wf,wk,wv,wg],[hb]),([6,63,wh,wf,wS,wv,wb],[hn,haQ,hb]),([6,63,wh,wf,wS,862166,wb],[hn,(1024,178600),hb]),([6,63,wh,wf,wS,wb,wu],[hK,hbf]),([6,63,wh,wf,wS,wb,wi],[haw,hm]),([6,63,wh,wf,wv,wg,wb],[h3,hb]),([6,63,wh,wf,wv,wg,wx],[hai,(1024,17832)]),([6,63,wh,wf,wv,wg,wu],[hb7]),([6,63,wh,wf,wv,wg,wy],[hP]),([6,63,wh,wf,wv,wI,wb],[h8,h3,hb]),([6,63,wh,wf,wg,wbW,wb],[hbO,hm]),([6,63,wh,wf,wg,wu,wE],[]),([6,63,wh,wq,wv,wg,wb],[hj,(1024,17832),hr]),([6,63,wh,wl,wd,wg,wu],[(1024,214417),(1024,214435)]),([6,63,wh,wl,wd,wu,wr],[]),([6,63,wh,wl,wv,wg,wb],[hq]),([6,63,wh,wG,wv,wg,wb],[hb]),([6,63,wh,wv,wg,wb,wn],[hb,(1024,116136),hcU]),([6,63,wh,wv,wg,wb,wt],[h3,(1024,213416)]),([6,63,w1,wj,wg,wb],[hb,hd]),([6,63,w1,wbu,wg,wb],[hd,hb,(1025,99717),(1025,410196)])]
def t49 : BT := .nd (blockTree b52) [6,63,2047,71618,860688,883348,1721376] (blockTree b53)
def b54 : List Row := [([6,63,waF,wj,wg,wb],[hb,hd]),([6,63,wX,wj,wk,wd],[hn,hs]),([6,63,wX,wj,wd,wb],[hn,hs]),([6,63,waN,wj,wg,wb],[hb,hd]),([6,63,waJ,we,wd,wo],[hb,hd]),([6,63,waJ,wm,wg,wb],[ho,hb,hd]),([6,63,w9,wj,wd,wb],[hb,hd]),([6,63,w9,wj,wp,wb],[hb,hd]),([6,63,waf,wj,wd,wb],[hb,hd]),([6,63,we,wF,wC,wd,wb],[h6,hay]),([6,63,we,wF,wf,wd,wbA],[]),([6,63,we,wM,wj,wd,wb],[hb]),([6,63,we,wM,wl,wd,wu],[]),([6,63,we,wM,wbG,wd,wu],[]),([6,63,we,wm,wd,wU,wi],[hb0]),([6,63,we,wA,wd,wL,wi],[hb1]),([6,63,we,wR,wj,wC,wb],[hb,hp]),([6,63,we,wR,wj,wb],[hb,hd]),([6,63,we,wR,waa,wb],[hd,hb]),([6,63,we,wR,wb,wi],[hm,hb]),([6,63,we,67266,wd,wb],[hb,hd]),([6,63,we,wj,67554,wd,wb],[hb,hK])]
def b55 : List Row := [([6,63,we,wj,wC,wd,wb],[hb,hp]),([6,63,we,wj,wC,wd,wx],[hL,ha9]),([6,63,we,wj,wC,wd,wu],[hb,hp]),([6,63,we,wj,wC,wd,wo],[hb,hp]),([6,63,we,wj,wC,wd,wa6],[hb,hp]),([6,63,we,wj,wC,wd,wbg],[h6]),([6,63,we,wj,wC,wg,wb],[hb,hp]),([6,63,we,wj,wC,wp,wb],[hb,hp]),([6,63,we,wj,98303,wd,wb],[hb]),([6,63,we,wj,wal,wd],[hb,hd]),([6,63,we,wj,w0,wk],[hb,hd]),([6,63,we,wj,w0,wb],[hb,hd]),([6,63,we,wj,wk,wd],[hb,hd]),([6,63,we,wj,wk,wg],[hb,hd]),([6,63,we,wj,wk,wp],[hb,hd]),([6,63,we,wj,wam,wd],[hd,hm]),([6,63,we,wj,wbn,wd],[hb,hR]),([6,63,we,wj,w2,wb],[hb,hd]),([6,63,we,wj,wd,wN,wb],[hb]),([6,63,we,wj,wd,wL],[hb,hR]),([6,63,we,wj,wd,1721344],[hd,hm]),([6,63,we,wj,wd,wb],[hb,hd])]
def t50 : BT := .nd (blockTree b54) [6,63,30852,67522,67583,375775,860688] (blockTree b55)
def t51 : BT := .nd t49 [6,63,6082,233736,883348,1725472] t50
def t52 : BT := .nd t48 [6,63,2047,30852,591810,860688,1721376] t51
def b56 : List Row := [([6,63,we,wj,wd,wb,wQ],[]),([6,63,we,wj,wd,waK],[hb,hd]),([6,63,we,wj,wd,waS],[hP,hd]),([6,63,we,wj,wd,waL],[hb,hd]),([6,63,we,wj,wd,1721504],[hb,hd]),([6,63,we,wj,wd,1721632],[hb,ha3]),([6,63,we,wj,wd,1721888],[hb,hd]),([6,63,we,wj,wd,wba],[haY,hbn]),([6,63,we,wj,wd,wo],[hb,hd]),([6,63,we,wj,wd,1787168],[hb,ha3]),([6,63,we,wj,wd,wb3],[hb,hd]),([6,63,we,wj,wH,wb],[hp,hr]),([6,63,we,wj,waU,wb],[hd,hb]),([6,63,we,wj,wD,wv,wb],[hb4,hp,hb5]),([6,63,we,wj,860816,wb],[hb,hd]),([6,63,we,wj,wa1,wb],[hb,hd]),([6,63,we,wj,waY,wb],[hb,hd]),([6,63,we,wj,wg,wb],[hb,hd]),([6,63,we,wj,wg,wo],[hb,hd]),([6,63,we,wj,waG,wb],[ha,hc]),([6,63,we,wj,wI,wb],[hb,hd]),([6,63,we,wj,wp,wb],[hb,hd]),([6,63,we,wj,wp,wo],[hb,hd])]
def b57 : List Row := [([6,63,we,wj,wb,waV],[hb,hd]),([6,63,we,67526,wd,wb],[hd,hb]),([6,63,we,67530,wd,was],[hb,(1024,99695)]),([6,63,we,67530,wD,wv,wb],[hb4,hp,hb5]),([6,63,we,waa,wC,wd,wb],[hb,hp,hb6]),([6,63,we,waa,wk,wd],[hd,hb]),([6,63,we,waa,wd,wb],[hd,hb]),([6,63,we,waa,wd,waI],[hd,hb]),([6,63,we,waa,wD,wb],[hb6,hd]),([6,63,we,waa,wg,wb],[hd,hb]),([6,63,we,waa,wp,wb],[hb,hd]),([6,63,we,67554,wd,wb],[hd,hm]),([6,63,we,wC,98246,wd,wb],[hb,hay]),([6,63,we,wC,wd,wv,wb],[hb,hp]),([6,63,we,wC,wd,wb,wa6],[hK]),([6,63,we,wC,wd,wb,w8],[hm]),([6,63,we,wC,wd,wb,wi],[hm]),([6,63,we,75714,wd,wbH],[hb,hd]),([6,63,we,83906,wd,wb],[hb,hd]),([6,63,we,wbQ,waG,wb],[ha,hc]),([6,63,we,wao,wd,wU,wi],[]),([6,63,we,wf,wl,wag,wd],[])]
def t53 : BT := .nd (blockTree b56) [6,63,30852,67522,1244655,1721376] (blockTree b57)
def b58 : List Row := [([6,63,we,wf,wl,wd,wU],[]),([6,63,we,wf,374845,wd,wi],[]),([6,63,we,wf,376768,wd,wi],[]),([6,63,we,wf,wag,wd,wi],[]),([6,63,we,wf,wd,wv,wbA],[hcz]),([6,63,we,wf,wd,w5,wbA],[]),([6,63,we,wf,wd,w5,wi],[]),([6,63,we,wf,wd,wU,wi],[]),([6,63,we,wf,wd,wU,wau],[]),([6,63,we,wf,wd,wU,wbX],[]),([6,63,we,wf,wd,wbA,wQ],[]),([6,63,we,wf,wd,wbA,wi],[]),([6,63,we,wf,wbi,wv,wu],[hz]),([6,63,we,wf,wg,wU,wi],[]),([6,63,we,wf,wp,wU,wi],[]),([6,63,we,wq,wd,wU,wi],[]),([6,63,we,wl,wd,wN,wu],[hb,(1024,214417)]),([6,63,we,wl,wd,wU,wi],[]),([6,63,we,wl,wd,wu,wQ],[]),([6,63,we,wal,wd,wi],[hm,hb]),([6,63,we,wk,wax,wd],[hb,hd]),([6,63,we,wk,wd,w8],[hm,hb])]
def b59 : List Row := [([6,63,we,wax,591871,wd,wb],[hb,hp]),([6,63,we,wax,wd,wb],[hb,hd]),([6,63,we,wax,wd,wo],[hb,hd]),([6,63,we,wax,wg,wb],[hb,hd]),([6,63,we,wax,wp,wb],[hb,hd]),([6,63,we,591826,wd,wb],[hd,hb]),([6,63,we,wd,wv,wb3],[hd,hm]),([6,63,we,wd,1505341,wb],[hm,hb]),([6,63,we,wd,wL,w8],[hb,hR]),([6,63,we,wd,wU,1823016,wi],[]),([6,63,we,wd,wU,1823039,wi],[]),([6,63,we,wd,wU,wn,wi],[]),([6,63,we,wd,wU,wt,wi],[]),([6,63,we,wd,wb,2029613],[hm,hb]),([6,63,we,wd,wb,w8],[hm,hb]),([6,63,we,wd,1785888,wi],[hb,hR]),([6,63,we,wd,wo,w8],[hm,hb]),([6,63,we,wd,wo,wi],[hm,hb]),([6,63,we,wd,wo,wau],[hm,hb]),([6,63,we,wd,was,wi],[hm,hP]),([6,63,we,wd,waI,wi],[hm,hb]),([6,63,we,wd,1787168,wi],[(1024,1298),hb])]
def t54 : BT := .nd (blockTree b58) [6,63,30852,526274,860688,1786912] (blockTree b59)
def t55 : BT := .nd t53 [6,63,30852,233736,235466,860688,1720320] t54
def b60 : List Row := [([6,63,we,wd,wbH,wi],[haY,hm]),([6,63,we,wg,wb,w8],[hm,hb]),([6,63,we,wg,wo,wi],[hm,hb]),([6,63,we,wp,wb,w8],[hm,hb]),([6,63,we,wp,wo,wi],[hm,hb]),([6,63,wJ,wj,wd,wb],[hp,hr]),([6,63,waQ,wj,wd,wb],[hd,hb]),([6,63,wbc,wF,wf,wd,wu],[(1024,168296)]),([6,63,wz,wF,wj,wd,wb],[hbY,hp,hbA]),([6,63,wz,wj,98246,wd,wb],[hbY,hp,hbA]),([6,63,wz,wj,wg,wb],[hbN,hm,hN,he]),([6,63,wz,wf,wg,wL,wi],[]),([6,63,31364,wj,wd,wb],[hb,hd]),([6,63,wF,wM,wf,wg,wu],[hb7]),([6,63,wF,wj,wg,wb],[haZ,hL,hR,he]),([6,63,wF,wf,wg,1722016],[hc,ha]),([6,63,wF,wl,860816,wb],[hcY,ha]),([6,63,wF,wl,wg,wu],[ha,hb,hH]),([6,63,wF,wbG,wg,wu],[ha,hb,hH]),([6,63,wF,wg,wu,wn],[hb,hZ,hj,hR]),([6,63,wM,wf,wl,wg,wb],[(1024,99697)]),([6,63,wM,wf,wg,wb,wu],[hZ])]
def b61 : List Row := [([6,63,wm,wj,wC,wg,wb],[hb,hp]),([6,63,wm,wj,wk,wg],[hb,hd]),([6,63,wm,wj,wg,wb],[hb,hd]),([6,63,wm,wj,wg,wo],[hb,hd]),([6,63,wm,wj,wI,wb],[hb,hd]),([6,63,wm,wk,wg,wi],[hm,hb]),([6,63,wm,wat,wg,wb],[hb,hd]),([6,63,wm,542658,wg,wb],[hb,hd]),([6,63,wm,wg,wL,wi],[hb,hR]),([6,63,wm,wg,wb,w8],[hm,hb]),([6,63,wm,wg,wb,wi],[hm,hb]),([6,63,wm,wg,wb,wau],[hm,hb]),([6,63,wm,wg,wo,wi],[hm,hb]),([6,63,wm,wI,wb,wi],[hm,hb]),([6,63,waq,67530,wg,wb],[hb,hd,hcm]),([6,63,waq,wg,wb,wi],[hm,hb]),([6,63,waE,waa,wg,wb],[hb,hd]),([6,63,waE,wg,wb,wi],[hm,hb]),([6,63,wA,wj,wg,wb],[hr,hm,hN,he]),([6,63,wA,wg,wb,wi],[hbh,hp,hd,he]),([6,63,65792,wj,wg,wb],[hb,hd]),([6,63,65792,wg,wb,wi],[hm,hb])]
def t56 : BT := .nd (blockTree b60) [6,63,32767,233736,883348,1721376,2095165] (blockTree b61)
def b62 : List Row := [([6,63,66048,wg,wb,wi],[hm,hb]),([6,63,66176,wj,wg,wb],[h5,hb,hd]),([6,63,wj,wj,wg,wb],[hp,hL,hR,he]),([6,63,wj,wC,wO,wd,wb],[hb,hp]),([6,63,wj,wC,wf,wg,wb],[ha,hb,hh]),([6,63,wj,wC,wd,wg,wb],[hl,hb,hp]),([6,63,wj,wC,wd,wb,wr],[hb,hp]),([6,63,wj,wC,wg,wb],[hi,hy,hV,hb,hr,hz,hp,he]),([6,63,wj,wV,wg,wb],[hb,hd]),([6,63,wj,wO,wk,wd],[hb,hd]),([6,63,wj,wO,wd,wb],[hb,hd]),([6,63,wj,wO,wd,wo],[hb,hd]),([6,63,wj,wO,wg,wb],[hb,hd]),([6,63,wj,wO,wp,wb],[hb,hd]),([6,63,wj,96900,wd,wb],[hb,hd]),([6,63,wj,98246,wg,wb],[haZ,hL,hR,he]),([6,63,wj,waA,wg,wb],[ha,hc]),([6,63,wj,waW,wd,wb],[ha,hc]),([6,63,wj,wf,wk,wg],[ha,hc]),([6,63,wj,wf,wg,wb],[ha,hc]),([6,63,wj,wf,wg,wo],[ha,hc]),([6,63,wj,wf,wI,wb],[ha,hc])]
def b63 : List Row := [([6,63,wj,wl,wg,wb],[hh,hq]),([6,63,wj,ws,wg,wb],[ha,hc]),([6,63,wj,wk,wd,wg],[hb,hd]),([6,63,wj,wk,wd,wr],[hb,hd]),([6,63,wj,wk,wg],[hi,hb,hr]),([6,63,wj,wk,wg,wb],[hb,hd,hg]),([6,63,wj,waR,wg,wb],[ho,hb,hd]),([6,63,wj,540672,wg,wb],[ho,hb,hd]),([6,63,wj,waZ,wd,wb],[hb,hd]),([6,63,wj,w2,wb,wr],[hb,hd]),([6,63,wj,wd,wg,wb],[hb,hd]),([6,63,wj,wd,wg,wo],[hb,hd]),([6,63,wj,wd,wI,wb],[hb,hd]),([6,63,wj,wd,wb,2000763],[hb,hd]),([6,63,wj,wd,wb,wr],[hb,hd]),([6,63,wj,wd,wb,wa2],[hb,hd]),([6,63,wj,wd,wb,wa3],[hb,hd]),([6,63,wj,wd,wb,wa4],[hn,hs]),([6,63,wj,wd,wo,wr],[hb,hd]),([6,63,wj,wD,wg,wb],[hv,hr,hm,hN,he]),([6,63,wj,wv,wg,wb],[hp,hL,hR,he]),([6,63,wj,wg,wg,wb],[hb,hd])]
def t57 : BT := .nd (blockTree b62) [6,63,67522,233791,883348,1721376] (blockTree b63)
def t58 : BT := .nd t56 [6,63,66048,67522,883348,1721376] t57
def t59 : BT := .nd t55 [6,63,30852,860688,1787424,2095165] t58
def t60 : BT := .nd t52 [6,63,30852,67522,860688,1721376,2029568] t59
def t61 : BT := .nd t45 [6,63,1986,883348,1721376,1819944] t60
def t62 : BT := .nd t30 [6,63,1986,30852,310239,860688] t61
def b64 : List Row := [([6,63,wj,wg,war,wb],[hb,hL,hR,hr,he]),([6,63,wj,wg,wY,wb],[ha,hc]),([6,63,wj,wg,waT,wb],[ha,hc]),([6,63,wj,wg,wI,wb],[hb,hd]),([6,63,wj,wg,wp,wb],[hb,hd]),([6,63,wj,wg,wb],[hi,hb,hr,he,hg]),([6,63,wj,wg,wb,wb],[hb,hd,hg]),([6,63,wj,wg,wb,wx],[hv,hbc,hd,hm,ha4,hp,he]),([6,63,wj,wg,wb,wu],[hbZ,hb,he]),([6,63,wj,wg,wb,wE],[hp,hd,hg]),([6,63,wj,wg,wb,wo],[hd,hb,hg]),([6,63,wj,wg,wb,wa6],[hb,ha4,hR,hr,he]),([6,63,wj,wg,wb,wn],[(1024,345489),hb]),([6,63,wj,wg,wb,wt],[ha,hc]),([6,63,wj,wg,wb,w8],[hp,hL,hR,hr,he]),([6,63,wj,wg,wb,way],[hb,hd]),([6,63,wj,wg,wb,ww],[haX,hd,hg]),([6,63,wj,wg,wb,waB],[hb,hd,hg]),([6,63,wj,wg,wb,wr],[hb,hd]),([6,63,wj,wg,wb,wi],[hp,hL,hR,hr,he]),([6,63,wj,wg,wb,wZ],[hv,hr,hm,hp,hN,he]),([6,63,wj,wg,wx],[hL,hr,he]),([6,63,wj,wg,wu],[hb,(1024,214385),he])]
def b65 : List Row := [([6,63,wj,wg,wa6],[hb,hp,hN,he]),([6,63,wj,wI,wb],[hi,hb,hr,he]),([6,63,wj,wp,wb,wr],[hb,hd]),([6,63,wj,wb,wE,ww],[hn,hs,hg]),([6,63,wj,wb,waB],[hz,hs,hn,hg]),([6,63,67530,wf,wg,wb],[ha,hc]),([6,63,waa,96404,wd,wb],[hd,hb]),([6,63,waa,wf,wg,wb],[ha,hc]),([6,63,waa,wq,wg,wb],[hj,hc]),([6,63,waa,wd,wg,wb],[hb,hd]),([6,63,waa,wd,wb,wr],[hd,hb]),([6,63,waa,wg,wb],[hi,hb,hr,he,(1025,166485)]),([6,63,70272,wv,wg,wb],[hd,hm]),([6,63,wbu,wv,wg,wb],[hb,hL,hR]),([6,63,wO,wd,wb,w8],[hm,hb]),([6,63,wO,wd,wo,wi],[hm,hb]),([6,63,96900,wl,wv,wb],[hbP,ha]),([6,63,168200,wl,wg,wb],[hc,hf]),([6,63,wan,wbQ,wg,wb],[hc,ha,hbQ]),([6,63,wan,wg,wb,wi],[hf,ha]),([6,63,wbQ,227460,wd,wb],[ha,hc]),([6,63,wbQ,wf,wg,wb],[hc,hf])]
def t63 : BT := .nd (blockTree b64) [6,63,67522,883348,1786912] (blockTree b65)
def b66 : List Row := [([6,63,w7,wg,wb,wi],[hf,ha]),([6,63,231370,wf,wg,wb],[hc,hf]),([6,63,wf,wl,wd,wb,wad],[]),([6,63,wf,wl,wS,wb],[hs,haw]),([6,63,wf,wl,wN,wg,wb],[ha]),([6,63,wf,wl,wah,wb],[hc,hf]),([6,63,wf,wl,wg,wo],[hc,hf]),([6,63,wf,wl,wg,wb3],[hc,hf]),([6,63,wf,wG,wv,wg,wb],[hb,ha]),([6,63,wf,wax,wg,wb],[ha,hc]),([6,63,wf,wd,wg,wU,wi],[haW]),([6,63,wf,wd,wU,wr,wi],[]),([6,63,wf,wd,wb,wu,wad],[hbf]),([6,63,wf,wd,wb,wi,wad],[]),([6,63,wf,wD,wg,wL,wi],[hj,haW]),([6,63,wf,wS,wb,wi],[haw,hn]),([6,63,wf,wv,wN,wg,wu],[ha]),([6,63,wf,wv,wg,wb,wQ],[]),([6,63,wf,wv,wg,1722016],[hc,hf]),([6,63,wf,wN,wg,wb,wi],[hf]),([6,63,wf,wah,wb,wi],[hf,ha]),([6,63,wf,wg,wb,w8],[hf,ha])]
def b67 : List Row := [([6,63,wq,wl,wv,wg,wb],[hj,ha]),([6,63,234376,wv,wg,wb],[hc,hf]),([6,63,wl,wk,wv,wg],[hq,ha]),([6,63,wl,wv,wN,wg,wb],[ha]),([6,63,wl,wv,wg,wb],[hq,ha]),([6,63,wl,wv,wg,wu],[(1024,214417),ha,he]),([6,63,wl,wv,wI,wb],[hq,ha]),([6,63,wl,wah,wb,wt],[ha,hq]),([6,63,wl,wg,wbW,wb],[hB,ha]),([6,63,wl,wg,wb,1928951],[ha,hq]),([6,63,wG,wv,wg,wb],[hb,hd]),([6,63,waM,wax,wg,wb],[hb,hd]),([6,63,waM,wg,wb,wi],[hm,hb]),([6,63,wax,620676,wd,wb],[hb,hd]),([6,63,wax,wd,wg,wb],[hb,hd]),([6,63,wax,wd,wb,wr],[hb,hd]),([6,63,wax,wg,wb],[hi,hb,hr,he]),([6,63,wax,wg,wb,wn],[(1024,345489),hb]),([6,63,wbo,wd,wb,wi],[hm,hb]),([6,63,wbp,wd,wb,wi],[hm,hb]),([6,63,wd,wg,wb,w8],[hm,hb]),([6,63,wd,wg,wo,wi],[hm,hb])]
def t64 : BT := .nd (blockTree b66) [6,63,233736,883348,1786912,2095165] (blockTree b67)
def t65 : BT := .nd t63 [6,63,229640,231370,883348,1721376] t64
def b68 : List Row := [([6,63,wd,wb,w8,wr],[hm,hb]),([6,63,wd,wo,wr,wi],[hm,hb]),([6,63,wv,wg,wb,wbN],[hb,hq]),([6,63,wv,wg,wb,waj],[hq,hB]),([6,63,wv,wg,wu,wn],[(1024,279953),hb]),([6,63,wah,wb,wt,wi],[ha,hf]),([6,63,wg,wb,wo,wi],[hm,hb,hg]),([6,63,wg,wb,waD,wi],[ha,hf]),([6,63,wg,wb,w8],[hm,hp,hbh,he,hg]),([6,63,wg,wb,way,wi],[hb,hm]),([6,63,wg,wo,wi],[hm,hp,hbh,he,hg]),([6,63,wg,wn,ww,wi],[haX,hm]),([6,63,wE,wn,ww,wi],[haw,hn]),([6,63,wn,w3,ww,wi],[haw,hbD]),([6,wP,wh,wf,wH,wb],[hba,(1024,427183)]),([6,wP,wh,wf,wD,wv,wb],[(1024,14530),hba,hb]),([6,134,wh,wf,wd,wb],[h0,hcZ]),([6,191,wae,wh,wf,wd,wb],[hn,h0,hb]),([6,191,wae,wf,wd,wb],[hn,hs]),([6,191,we,wj,wd,wb],[hb,hd]),([6,191,wF,wl,wd,wb],[hb8,ha]),([6,575,we,wj,wd,wb],[hb,hd]),([6,703,wF,wf,wg,wb],[hc,ha])]
def b69 : List Row := [([6,wW,wh,we,wf,wd,wbj],[hbC,hbB,hZ]),([6,wW,wh,we,wf,wH,wb],[hK,hz,hp,hh]),([6,wW,wh,wJ,wf,wd,wb],[hK,hT,haC,haz]),([6,wW,we,wf,wd,wx,wu],[]),([6,wap,we,wj,wd,wb],[hb,hR]),([6,2045,wh,we,wf,wd,wb],[(1024,1379),hbM,hcn]),([6,wh,wh,we,wf,wH,wb],[hbs,hA]),([6,wh,wh,wJ,wf,wd,wb],[hI,haS]),([6,wh,we,wJ,wf,wd,wy],[haf,hc0]),([6,wh,we,wz,wj,wd,wb],[hb,hc1]),([6,wh,we,wM,wf,wH,wb],[hp,hh]),([6,wh,we,wm,wH,wb],[hp,hba,hao]),([6,wh,we,wm,wD,wv,wb],[h6,hp]),([6,wh,we,65538,wd,wb],[hp,h0,hao]),([6,wh,we,waq,wD,wv,wb],[h6,hp]),([6,wh,we,wA,wj,wd,wb],[hb,hp]),([6,wh,we,wA,wd,wv,wb],[hb,hp]),([6,wh,we,wA,wd,wb,wu],[hK]),([6,wh,we,wA,wd,wb,wi],[hm]),([6,wh,we,wf,wav,wd,wy],[hu]),([6,wh,we,wf,wG,wH,wb],[hh,hba,hA]),([6,wh,we,wf,wk,wH],[hbs,hA,hY])]
def t66 : BT := .nd (blockTree b68) [6,703,233736,862162,883348,1721376] (blockTree b69)
def b70 : List Row := [([6,wh,we,wf,wd,wH,wy],[]),([6,wh,we,wf,wd,wU,wi],[]),([6,wh,we,wf,wd,wb,2095106],[]),([6,wh,we,wf,wd,wx,wbX],[]),([6,wh,we,wf,wd,wy,2097149],[hbM]),([6,wh,we,wf,wH,wN,wb],[hbs,hA]),([6,wh,we,wf,wH,wb],[hbs,hA,hY]),([6,wh,we,wf,wH,wb,wy],[hbs,hA]),([6,wh,we,wf,wH,wb,wQ],[hh,hbF,(1024,427183)]),([6,wh,we,wf,wH,wbj],[hI,hA,hY]),([6,wh,we,wf,wH,wx],[(1024,21066),(1024,17800),hc3]),([6,wh,we,wf,wH,wy],[hu,hD]),([6,wh,we,wf,860694,wb],[hbs,(1024,181640),(1024,367797)]),([6,wh,we,wf,wD,wv,wb],[h3,hb,hh]),([6,wh,we,wf,wD,wv,wx],[(1024,115914),hbR]),([6,wh,we,wf,wD,wv,wy],[hP]),([6,wh,we,wf,wD,war,wb],[h3,haE]),([6,wh,we,wf,wD,wbW,wb],[hbO,hm,hcn]),([6,wh,we,wf,waC,wb],[hh,hA,hY]),([6,wh,we,wf,wbh,war,wb],[h3,hh]),([6,wh,we,wf,1236461,wb],[hbs,hA,hY]),([6,wh,we,wav,wd,wbj],[hI,hY])]
def b71 : List Row := [([6,wh,we,wq,wd,wx,wi],[]),([6,wh,we,wq,wd,wu,wn],[]),([6,wh,we,wq,wH,wb],[hA,hc4,hc5]),([6,wh,we,wq,wD,wv,wb],[hbG,hay]),([6,wh,we,wG,wH,wb],[hA,hbF]),([6,wh,we,wG,wD,wv,wb],[hb,hA,hb6,hbP]),([6,wh,we,ws,wH,wb],[hD,hh]),([6,wh,we,wd,wbj,wn],[haZ,hZ,hS]),([6,wh,we,wd,wx,wn,wbN],[hah]),([6,wh,we,wH,wb,wn],[(1024,181826),hA,hao,hS]),([6,wh,we,wH,wb,wt],[hbs,hY]),([6,wh,we,wD,wv,wb,wn],[hb,(1024,181826),hZ]),([6,wh,we,wD,wv,wb,wt],[(1024,16962),h3,hh,(1024,213570)]),([6,wh,wJ,wM,wf,wd,wb],[haC,haz]),([6,wh,wJ,wm,wd,wb],[haC,h0,hbK]),([6,wh,wJ,wf,wG,wd,wb],[haz,h0,haS]),([6,wh,wJ,wf,wk,wd],[hI,haS,hbt]),([6,wh,wJ,wf,wd,wN,wb],[hI,haS]),([6,wh,wJ,wf,wd,wb],[hI,haS,hbt]),([6,wh,wJ,wf,wd,wb,wy],[hI,haS]),([6,wh,wJ,wf,wd,wb,wQ],[haz,(1024,394418),hcZ]),([6,wh,wJ,wf,wd,wbj],[hI,hA,hY])]
def t67 : BT := .nd (blockTree b70) [6,2047,30852,233738,860690,1721376] (blockTree b71)
def t68 : BT := .nd t66 [6,2047,30852,233736,375775,860735,862162] t67
def t69 : BT := .nd t65 [6,63,860688,1283435,1721376,2095165] t68
def b72 : List Row := [([6,wh,wJ,wf,wd,wy],[(1024,99761),(1024,442466)]),([6,wh,wJ,wf,wH,wb],[hI,hA,hY]),([6,wh,wJ,wf,wg,wb],[hh,haf]),([6,wh,wJ,wf,waC,wb],[haz,haS,hbt]),([6,wh,wJ,wf,wp,wb],[hI,haS,hbt]),([6,wh,wJ,wav,wd,wb],[hI,haS,hY]),([6,wh,wJ,wq,wd,wb],[haS,hc4,hc5]),([6,wh,wJ,wG,wd,wb],[haS,(1024,394418)]),([6,wh,wJ,ws,wd,wb],[hD,hh]),([6,wh,wJ,260494,wd,wb],[(1024,442466),haz]),([6,wh,wJ,wd,wb,wn],[haZ,haS,hbK,hS]),([6,wh,wJ,wd,wb,wt],[hI,hbt]),([6,wh,30862,wf,wd,wb],[hI,hah]),([6,wh,30870,wf,wd,wb],[(1024,184906),haS,hbt]),([6,wh,wz,wF,wm,wd,wb],[h6,haC,hc0,hc1]),([6,wh,wz,wF,wf,wk,wd],[haz]),([6,wh,wz,wF,wf,wd,wb],[h3,haz]),([6,wh,wz,wF,wf,wd,wx],[h3,hbR]),([6,wh,wz,wF,wf,wd,wy],[hP]),([6,wh,wz,wF,wf,wg,wb],[h3,hh]),([6,wh,wz,wF,wf,wp,wb],[h3,haz]),([6,wh,wz,wF,wq,wd,wb],[(1024,181448),hay]),([6,wh,wz,wF,wG,wd,wb],[hb,haS])]
def b73 : List Row := [([6,wh,wz,wF,wa8,wd,wb],[hj,haC]),([6,wh,wz,wF,wd,wb,wn],[hP,hW,haC]),([6,wh,wz,wF,wd,wb,wt],[h3,haz]),([6,wh,wz,wf,wbG,wd,wb],[hah]),([6,wh,wz,wf,wd,war,wb],[h3,haz]),([6,wh,wz,wf,wd,wb,2064441],[hbO]),([6,wh,wz,wf,wv,wg,wb],[h3]),([6,wh,wf,wq,wv,wg,wb],[hh]),([6,wh,wf,ws,wH,wb],[hu,hh]),([6,wh,wf,260494,wd,wb],[(1024,99761),haz]),([6,wh,wf,wd,waC,wb],[haz,haS,hbt]),([6,wh,wf,wd,wbh,war,wb],[h3,haz]),([6,wh,wf,wd,wb,2066297],[haz,haS,hbt]),([6,wh,wf,wH,wg,wb],[hh,hba,hA,hY]),([6,wh,wf,wH,waC,wb],[hh,hA,hY]),([6,wh,wf,wH,wb,wr],[hh,hA,hY]),([6,wh,wf,wD,wv,wg,wb],[h3,hb,hh]),([6,wh,wf,wD,wv,wb,wr],[(1024,2466),h3,hb,hh]),([6,wh,wf,wD,wg,war,wb],[ha,haE]),([6,wh,wf,wD,wg,wb,wi],[hbO,hm]),([6,4159,6082,wf,wg,wb],[ha,hc]),([6,4159,wf,wl,wg,wb],[hB,ha])]
def t70 : BT := .nd (blockTree b72) [6,2047,30911,32710,260492,860688,1721376] (blockTree b73)
def b74 : List Row := [([6,16447,we,wj,wd,wb],[hb,hd]),([6,we,wz,wj,wC,wd,wb],[hb,hp]),([6,we,wz,wf,wd,wU,wi],[]),([6,we,wA,wj,wC,wd,wb],[hb,hp]),([6,we,wA,wj,wk,wd],[hb,hd]),([6,we,wA,wj,wd,wb],[hb,hd]),([6,we,wA,wj,wd,wo],[hb,hd]),([6,we,wA,wj,wg,wb],[hb,hd]),([6,we,wA,wj,wp,wb],[hb,hd]),([6,we,wA,waa,wd,wb],[hd,hb]),([6,we,wA,wC,wd,wv,wb],[hb,hp]),([6,we,wA,wC,wd,wb,wu],[hK]),([6,we,wA,wC,wd,wb,wi],[hm]),([6,we,wA,wk,wd,wi],[hm,hb]),([6,we,wA,wat,wd,wb],[hb,hd]),([6,we,wA,wd,wL,wi],[hb,hR]),([6,we,wA,wd,wb,w8],[hm,hb]),([6,we,wA,wd,wb,wi],[hm,hb]),([6,we,wA,wd,wb,wau],[hm,hb]),([6,we,wA,wd,wo,wi],[hm,hb]),([6,we,wA,wg,wb,wi],[hm,hb]),([6,we,wA,wp,wb,wi],[hm,hb])]
def b75 : List Row := [([6,we,66111,wd,wv,wb],[hd,hm]),([6,we,66111,wd,wb,wi],[hm,hb]),([6,we,73791,75714,wd,wb],[hb,hd]),([6,we,wf,wG,wH,wb],[hh,hbF]),([6,we,wf,wG,wD,wv,wb],[hb,hh]),([6,we,wf,wd,wD,wU,wi],[haW]),([6,we,wf,wd,w5,wi,wZ],[]),([6,we,wf,wd,wU,wi,wZ],[]),([6,we,wf,wd,wb,wQ,2095106],[(1024,361475)]),([6,we,wf,wH,wb,wQ],[hY,hh]),([6,we,wf,wD,wv,wb,wQ],[hY,(1024,427011)]),([6,we,wq,wl,wD,wv,wb],[hb,(1024,184658)]),([6,we,wG,wD,wv,wb],[hb,hd]),([6,we,589887,wax,wd,wb],[hb,hd]),([6,we,589887,wd,wb,wi],[hm,hb]),([6,we,wd,wb,w8,wZ],[hm,hR]),([6,we,wd,wo,wi,wZ],[hm,hR]),([6,wJ,wf,wG,wd,wb],[haz,(1024,394418)]),([6,wJ,wf,wd,wb,wQ],[hbt,haz]),([6,30862,wf,wG,wd,wb],[(1024,99506),haz]),([6,wz,wF,wf,wG,wd,wb],[haz]),([6,wz,wF,wf,wd,wb,wQ],[hbt])]
def t71 : BT := .nd (blockTree b74) [6,30852,66111,235466,862162,1721376] (blockTree b75)
def t72 : BT := .nd t70 [6,4287,233736,235466,883348,1721376] t71
def b76 : List Row := [([6,wm,wA,wg,wb,wi],[hm,hb]),([6,wm,wg,wb,wi,wZ],[hm,hR]),([6,wA,wj,wO,wd,wb],[hb,hd]),([6,wA,wj,wf,wg,wb],[ha,hc]),([6,wA,wj,wd,wg,wb],[hb,hd]),([6,wA,wj,wd,wb,wr],[hb,hd]),([6,wA,wj,wg,wb],[hi,hb,hr,he,hg]),([6,wA,wO,wd,wb,wi],[hm,hb]),([6,wA,wf,wl,wg,wb],[hB,ha]),([6,wA,wf,wg,wb,wi],[hf,ha]),([6,wA,wd,wg,wb,wi],[hm,hb]),([6,wA,wd,wb,wr,wi],[hm,hb]),([6,wA,wg,wb,wi],[hi,haD,hm,hp,hbh,he,(1025,180821)]),([6,66111,wf,wl,wg,wb],[hB,ha]),([6,wf,wd,wb,wi,wad,wZ],[]),([6,wq,wD,wg,wb,wi],[hj,hf]),([7,0,63,wc,we,wd,wo],[hb,hd]),([7,0,63,wc,wm,wg,wb],[(104,0),hb,hd]),([7,0,63,we,wj,wd,wb],[hb,hd]),([7,2,63,wc,we,wf,wd,wy],[h3,(1024,20738)]),([7,2,63,wc,we,wd,wo],[hp,hr,he]),([7,2,63,wc,wm,wg,wb],[(104,0),hp,hr,he])]
def b77 : List Row := [([7,2,63,wh,we,wf,wd,wy],[]),([7,2,63,we,wj,wd,wb],[hp,hr,he]),([7,2,wP,wh,wf,wd,wb],[h0,hcZ]),([7,2,wW,wh,we,wf,wd,wb],[hK,hz,hT,hp,hh]),([7,2,wh,wh,we,wf,wd,wb],[hI,hA]),([7,2,wh,we,wM,wf,wd,wb],[hp,hh]),([7,2,wh,we,wm,wd,wb],[hp,h0,hao]),([7,2,wh,we,wf,wG,wd,wb],[hh,h0,hA]),([7,2,wh,we,wf,wk,wd],[hI,hA,hY]),([7,2,wh,we,wf,wd,wN,wb],[hI,hA]),([7,2,wh,we,wf,wd,wb],[hI,hA,hY]),([7,2,wh,we,wf,wd,wb,wy],[hI,hA]),([7,2,wh,we,wf,wd,wb,wQ],[(1024,594101),hh,hbF]),([7,2,wh,we,wf,wd,wbj],[hI,hA,hY]),([7,2,wh,we,wf,wd,wx],[(1024,21066),(1024,17800),hc3]),([7,2,wh,we,wf,wd,wy],[hu,hD]),([7,2,wh,we,wf,wH,wb],[hI,hA,hY]),([7,2,wh,we,wf,wg,wb],[hh,hA,hY]),([7,2,wh,we,wf,wp,wb],[hI,hA,hY]),([7,2,wh,we,wav,wd,wb],[hI,hA,hY]),([7,2,wh,we,wq,wd,wb],[hA,hc4,hc5]),([7,2,wh,we,wG,wd,wb],[hA,hbF])]
def t73 : BT := .nd (blockTree b76) [7,2,63,2047,30852,233736,860688,1722338] (blockTree b77)
def b78 : List Row := [([7,2,wh,we,wd,wb,wn],[haZ,hA,hao,hS]),([7,2,wh,we,wd,wb,wt],[hI,hY]),([7,2,wh,wJ,wf,wd,wb],[hI,hA,hY]),([7,2,wh,wf,ws,wd,wb],[hu,hh,hbS]),([7,2,wh,wf,wd,wg,wb],[hh,hA,hY]),([7,2,wh,wf,wd,wb,wr],[hh,hA,hY]),([7,2,we,wf,wG,wd,wb],[hh,hbF]),([7,2,we,wf,wd,wb,wQ],[hY,hh,(1025,197992)]),([7,4,63,wc,we,wd,wo],[hd,hb]),([7,4,63,wc,wm,wg,wb],[hb,hd]),([7,4,63,wc,wf,860816,wb],[hn,hs]),([7,4,63,we,wj,wd,wb],[hd,hb]),([7,4,191,wc,wf,wd,wb],[hw,hn,hs]),([7,4,wc,we,wA,wd,wb],[h5,ho,hl,hw,hQ,hd,hb]),([7,4,wc,wz,wq,wd,wb],[h5,hw,h0,(1024,181448)]),([7,6,wh,we,wf,wd,wb],[hI,(1024,181640),(1024,367797)]),([7,8,63,wc,we,wd,wo],[hb,hd]),([7,8,63,wc,wm,wg,wb],[hd,hb]),([7,8,63,we,wj,wd,wb],[hb,hd]),([7,8,wc,we,wA,wd,wb],[hl,hQ,hb,hd]),([7,10,wh,we,wf,wd,wb],[hI,hah,(1025,108113)]),([7,10,we,wf,wG,wd,wb],[(1024,99506),hh])]
def b79 : List Row := [([7,16,63,wc,we,wd,wo],[hd,hb]),([7,16,63,wc,wm,wg,wb],[hb,hd]),([7,16,63,we,wj,wd,wb],[hd,hb]),([7,16,wc,we,wA,wd,wb],[h5,ho,hl,hw,hQ,hb,hd]),([7,18,wh,we,wf,wd,wb],[(1024,184906),hA,hY]),([7,20,63,wc,wm,wg,wb],[hb,hd]),([7,20,wc,wz,wf,wg,wb],[h5,hQ,ha,hc]),([7,20,wc,wf,wD,wg,wb],[h5,ho,hQ,ha,hH]),([7,31,63,wc,we,wf,wbn,wd],[ha,haL]),([7,31,63,wc,we,wf,wd,wu],[ha,haL]),([7,31,wc,wh,we,wf,wk,wd],[hh]),([7,31,wc,wh,we,wf,wd,wb],[hh]),([7,31,wc,we,wf,wam,wd],[hc,hf,hq]),([7,32,63,wc,we,wm,wd,wu],[hz,hT,hb,(1024,214609)]),([7,32,63,wc,we,wj,wd,wb],[hw,hbE,hz,hT,hb]),([7,32,63,wc,we,wf,374813,wd],[hn,hb,hM,ha]),([7,32,63,wc,we,wf,wbn,wd],[hn,hb,hM,ha,(1024,374946)]),([7,32,63,wc,we,wf,wd,wL],[hK,hz,hT,hb,ha]),([7,32,63,wc,we,wf,wd,wu],[hz,hT,hb,ha]),([7,32,63,wc,we,wf,wbi,wu],[hbB,hT]),([7,32,63,wc,we,wf,wg,wu],[hT,hb,ha]),([7,32,63,wc,we,wf,wp,wu],[hz,hb,ha])]
def t74 : BT := .nd (blockTree b78) [7,16,63,1986,30852,66048,1721376] (blockTree b79)
def t75 : BT := .nd t73 [7,2,2047,30852,260492,860688,1721376] t74
def t76 : BT := .nd t72 [6,65536,65599,67522,883348,1721376] t75
def t77 : BT := .nd t69 [6,2047,30854,233736,860688,1721407] t76
def b80 : List Row := [([7,32,63,wc,we,wq,wd,wu],[hz,hT,hj]),([7,32,63,wc,we,wl,wd,wu],[hz,hT,hb,ha]),([7,32,63,wc,we,wd,wu,wn],[hZ,hn,hb,hM]),([7,32,63,wc,we,wd,wu,wbN],[hn,hb,hM]),([7,32,63,wc,we,wd,wu,wt],[hz,hT,ha]),([7,32,63,wc,we,wd,wo],[hC,hd,hm,hcA,h7]),([7,32,63,wc,wbc,wf,wd,wu],[hbC,hz]),([7,32,63,wc,wF,wf,wg,wb],[hl,hT,hb,ha]),([7,32,63,wc,wm,wg,wb],[hC,hd,hm,h7]),([7,32,63,wc,wf,wd,wg,wu],[hz,hb,ha,hcz]),([7,32,63,wc,wf,wd,wu,wr],[hT,hb,ha]),([7,32,63,wc,wf,wv,wg,wb],[hw,hq,hz,hb,ha,hcz]),([7,32,63,w6,we,wf,wd,wu],[hbC,hbB,hZ]),([7,32,63,wh,we,wf,wd,wu],[hbC,hbB,hZ]),([7,32,63,we,wF,wf,wd,wu],[(1024,168296),hb,ha]),([7,32,63,we,wj,wd,wb],[hd,hm,hcA,h7]),([7,32,63,we,wf,wd,wv,wu],[hz,hb,ha,hcz]),([7,32,63,we,wf,wd,wL,wi],[hz,hT,hb,ha]),([7,32,63,we,wf,wd,wu,wi],[haF,hz,hT,hb]),([7,32,wc,we,wA,wd,wb],[h5,hv,hl,hQ,hd,hm,hcA,(1025,180820)]),([7,32,wc,we,wf,wq,wd,wu],[(1024,166002),(1024,168050),ha]),([7,32,wc,we,wf,wd,wu,wZ],[hz,hT,hR,hH]),([7,34,63,wc,we,wl,wd,wu],[hz,hT,hb,ha,hcX])]
def b81 : List Row := [([7,34,wc,wh,we,wf,wd,wb],[hbT,hz,hT,(1024,345443)]),([7,34,wc,wh,we,wf,wd,wu],[(1024,279907),hz,hT]),([7,34,wh,we,wf,wd,wb],[(1024,348741),hK,(1025,171375),(1025,173652)]),([7,36,63,wc,we,wf,wd,wu],[ha,hz,hT,hb]),([7,40,63,wc,we,wf,wd,wu],[ha,hat,hbu,hb]),([7,40,63,wc,we,wd,wu,wn],[hb,hat,hbu,hZ]),([7,47,wc,wh,we,wf,wd,wb],[h3,hb,hh]),([7,47,wc,wh,we,wf,wp,wb],[h3,hb,hh]),([7,47,wc,we,wq,wd,wb],[hj,hc]),([7,47,wc,we,wq,wp,wb],[hj,hc]),([7,48,63,wc,we,wf,wd,wu],[ha,hz,hT,hb]),([7,55,1730,we,wf,wd,wb],[ha,hc]),([7,55,1730,we,wd,wb,wt],[ha,hc]),([7,55,wc,2039,we,wf,wd,wb],[ha,haa,hh]),([7,55,wc,2039,we,wd,wb,wt],[ha,hh]),([7,55,wc,wh,we,wf,wd,wb],[hI,haa]),([7,55,wc,wh,we,wd,wb,wt],[hI]),([7,55,wc,waf,wf,wd,wb],[ha,hc]),([7,55,wc,waf,wd,wb,wt],[ha,hc]),([7,55,wc,we,wm,wd,wb],[hl,hb,hd]),([7,55,wc,we,wf,wk,wd],[ha,hc]),([7,55,wc,we,wf,wd,wb],[ha,hc])]
def t78 : BT := .nd (blockTree b80) [7,34,63,1986,30852,860688,1722338,1824040] (blockTree b81)
def b82 : List Row := [([7,55,wc,we,wf,wp,wb],[ha,hc]),([7,55,wc,we,wq,wd,wb],[hj,hc]),([7,55,wc,we,wl,wd,wb],[haa,ha]),([7,55,wc,we,ws,wd,wb],[hbU,ha]),([7,55,wc,we,wk,wd,wt],[ha,hc]),([7,55,wc,we,wa7,wd,wb],[hb,hd]),([7,55,wc,we,wd,wb,wn],[hb,hd,hg]),([7,55,wc,we,wd,wb,wt],[ha,hc]),([7,55,wc,we,wd,wb,wbs],[ha,hc]),([7,55,wc,we,wd,wb,1863671],[ha,hc]),([7,55,wc,we,wd,wb,waD],[ha,hc]),([7,55,wc,we,wd,wb,wbd],[hb,hd]),([7,55,wc,we,wg,wb,wt],[ha,hc]),([7,55,wc,we,wp,wb,wt],[ha,hc]),([7,55,wc,wf,ws,wd,wb],[ha5,ha]),([7,55,wc,wf,wd,wg,wb],[ha,hc]),([7,55,wc,wf,wd,wb,wr],[ha,hc]),([7,55,wc,ws,wd,wb,wt],[ha,hc]),([7,55,wc,wd,wg,wb,wt],[ha,hc]),([7,55,wc,wd,wb,wt,wr],[ha,hc]),([7,55,we,wf,wl,wd,wb],[hc,hf]),([7,55,we,wf,wd,wb,wi],[hf,ha])]
def b83 : List Row := [([7,55,we,wd,wb,wt,wi],[ha,hf]),([7,59,63,1858,wc,wf,wd,wb],[(1024,2242),(1024,14658),(1024,211106),(1024,2408),h8,(1024,204209)]),([7,59,wc,wh,we,wf,wd,wb],[ha,hh]),([7,59,wc,wh,wf,wd,wb,wr],[(1024,2242),h3,hh]),([7,61,63,wc,we,wf,wd,wL],[ha,hb]),([7,61,63,wc,we,wf,wd,wu],[ha,hb]),([7,61,63,we,wf,wd,wL,wi],[ha,(1024,1379),hb]),([7,61,63,we,wf,wd,wu,wi],[haF,(1024,165219),hb]),([7,63,63,wc,we,wj,wd,wb],[hbE,hL,hb,hN]),([7,63,63,wc,we,wf,wbn,wd],[hj,ha]),([7,63,63,wc,we,wf,wd,wL],[hj,ha]),([7,63,63,wc,we,wl,wd,wu],[ha,hb]),([7,63,63,wc,we,wd,wu,wn],[hb,hZ,hj]),([7,63,63,wc,we,wd,wo],[hr,hm,hN,he]),([7,63,63,wc,wF,wf,wg,wb],[hJ,hj,ha,hE,haf]),([7,63,63,wc,wm,wg,wb],[hr,hm,hN,he]),([7,63,63,wc,wf,wv,wg,wb],[hq,hJ,hj,ha,hE]),([7,63,63,we,wj,wd,wb],[hr,hm,hN,he]),([7,63,63,we,wf,wd,wL,wi],[hj,ha]),([7,63,wP,wW,wc,wf,wd,wb],[hn,hK,hz,hT,hb]),([7,63,wP,wc,wh,wm,wd,wb],[hw,hn,h0]),([7,63,wP,wc,wh,wf,wk,wd],[h0,hb])]
def t79 : BT := .nd (blockTree b82) [7,55,30852,235466,860688,1721376,1863415] (blockTree b83)
def t80 : BT := .nd t78 [7,55,1986,30852,233736,883348,1721376] t79
def b84 : List Row := [([7,63,wP,wc,wh,wf,wd,wx],[hw,hai,(1024,14762)]),([7,63,wP,wc,wh,wf,wd,wbC],[hn,h0,hb]),([7,63,wP,wc,wh,wf,wd,wy],[hP]),([7,63,wP,wc,wh,wf,wS,wb],[h5,hn,h0,hb]),([7,63,wP,wc,wh,wf,wp,wb],[hn,h0,hb]),([7,63,wP,wc,wh,wq,wd,wb],[hX,hj,hc4]),([7,63,wP,wc,wh,wbL,wd,wb],[hn,h0,hb]),([7,63,wP,wc,wh,wG,wd,wb],[hb]),([7,63,wP,wc,wh,wd,wb,wn],[hn,hbf,hcx,hW,h0,hcl]),([7,63,wP,wc,wh,wd,wb,wt],[hn,h0]),([7,63,wP,wc,wm,wd,wb],[hl,hn,hs]),([7,63,wP,wc,wf,wG,wd,wb],[hn,h0,hb]),([7,63,wP,wc,wf,wk,wd],[hn,hs]),([7,63,wP,wc,wf,wd,wN,wb],[hn]),([7,63,wP,wc,wf,wd,wb],[hn,hs]),([7,63,wP,wc,wf,wd,wb,wQ],[hn,hcZ]),([7,63,wP,wc,wf,wd,wbC],[hn,hs]),([7,63,wP,wc,wf,wS,wb],[h5,hn,hs]),([7,63,wP,wc,wf,wp,wb],[hn,hs]),([7,63,wP,wc,wq,wd,wb],[hj,hs]),([7,63,wP,wc,wbL,wd,wb],[hn,hs]),([7,63,wP,wc,wG,wd,wb],[hb,hd]),([7,63,wP,wc,wd,wb,wn],[hn,hs,hg])]
def b85 : List Row := [([7,63,wP,wae,wh,wf,wd,wb],[hn,h0,hb]),([7,63,wP,wae,wf,wd,wb],[hs,hn]),([7,63,wP,wh,wf,wl,wd,wb],[h0]),([7,63,wP,wh,wf,wd,wv,wb],[hn,(1024,178602),hb]),([7,63,wP,wh,wf,wd,wb,wu],[hK,hbf]),([7,63,wP,wh,wf,wd,wb,wi],[haw,hm]),([7,63,wP,wf,wl,wd,wb],[hs,haw]),([7,63,wP,wf,wd,wb,wi],[haw,hn]),([7,63,396,wc,wf,wd,wb],[hn,hu,h4]),([7,63,528,wc,wh,we,wm,wb],[hQ,hb,hb2,hp]),([7,63,528,wc,we,wm,wb],[hb,hd]),([7,63,660,wc,wh,wf,wd,wb],[hQ,hn,hc7,hb]),([7,63,660,wc,wf,wd,wb],[hn,hs]),([7,63,wW,wc,we,wm,wd,wb],[hw,hb,hK,hz,hT]),([7,63,wW,wc,we,wf,wk,wd],[hn,hb,hM,ha,hc]),([7,63,wW,wc,we,wf,wd,wb],[ha,hK,hz,hT,hb]),([7,63,wW,wc,we,wf,wd,wx],[hJ,hd]),([7,63,wW,wc,we,wf,861744,wb],[hT,hc8]),([7,63,wW,wc,we,wf,wg,wb],[ha,hK,hT,hb]),([7,63,wW,wc,we,wf,wp,wb],[ha,hK,hz,hb]),([7,63,wW,wc,we,wf,wb,ww],[hQ,hW,hn,hb,(1024,337327)]),([7,63,wW,wc,we,wq,wd,wb],[hj,hK,hz,hT])]
def t81 : BT := .nd (blockTree b84) [7,63,132,1986,860688,1721376,1863415] (blockTree b85)
def b86 : List Row := [([7,63,wW,wc,we,wG,wd,wb],[hb,hK,hz,hT]),([7,63,wW,wc,we,wd,wb,wn],[hb,hn,hM,hd]),([7,63,wW,wc,we,wd,wb,wt],[ha,hK,hz,hT]),([7,63,wW,wc,31908,wf,wd,wb],[hz,hbv]),([7,63,wW,wc,wf,wd,wg,wb],[ha,hK,hz,hb]),([7,63,wW,wc,wf,wd,wb,wE],[hQ,hz,hb,hM,hbv]),([7,63,wW,wc,wf,wd,wb,wr],[ha,hK,hT,hb]),([7,63,wW,w6,we,wf,wd,wb],[hK,hbv,hc8,hd]),([7,63,wW,wh,we,wf,wd,wu],[hZ]),([7,63,wW,we,wf,wl,wd,wb],[hB,(1024,166162),(1024,168210),ha]),([7,63,wW,we,wf,wd,wb,wu],[haF]),([7,63,wW,we,wf,wd,wb,wi],[ha,haw,hm,hbo]),([7,63,wap,wc,we,wm,wd,wb],[hw,hb,hL]),([7,63,wap,wc,we,wf,wk,wd],[hj,ha,(1024,375106)]),([7,63,wap,wc,we,wf,wd,wb],[hj,ha,hJ]),([7,63,wap,wc,we,wf,wd,wx],[hw,hai]),([7,63,wap,wc,we,wf,861712,wb],[ha,hj,(1024,328709),hc8]),([7,63,wap,wc,we,wf,wg,wb],[hl,hj,ha,hJ]),([7,63,wap,wc,we,wf,wp,wb],[hj,ha,hJ]),([7,63,wap,wc,we,wq,wd,wb],[hX,hj,hc]),([7,63,wap,wc,we,234760,wd,wb],[hd,hj,ha,hav]),([7,63,wap,wc,we,234815,wd,wb],[hj,hL])]
def b87 : List Row := [([7,63,wap,wc,we,wd,wb,wn],[hd,hW,hb,hj,hav]),([7,63,wap,wc,we,wd,wb,wt],[ha,hJ]),([7,63,wap,wc,31876,wf,wd,wb],[ha,hj,(1024,328707),hbv]),([7,63,wap,wc,wf,wd,wg,wb],[hw,hj,ha,hJ]),([7,63,wap,wc,wf,wd,wb,wr],[hj,ha,hJ]),([7,63,wap,we,wf,wl,wd,wb],[hB,ha]),([7,63,wap,we,wf,wd,wb,wi],[hf,hj,ha]),([7,63,1188,wc,we,wf,wd,wb],[ha,hK,hz,hT,hb]),([7,63,1188,wc,wf,wd,wb],[hz,(1024,165903),hn,(1024,335055),hc9,h7]),([7,63,1215,wc,we,wf,wd,wb],[ha,hj,hJ]),([7,63,1320,wc,we,wf,wd,wb],[ha,hah,hat,hbu,hb]),([7,63,1320,wc,we,wd,wb,wn],[hQ,hb,hah,hat,hbu]),([7,63,1343,wc,we,wf,wd,wb],[ha,hJ,hj]),([7,63,1343,wc,we,wd,wb,wn],[hd,hb3,hW,hb,hav]),([7,63,1519,wc,we,wf,wd,wb],[ha,hb]),([7,63,1519,wc,we,wf,wp,wb],[ha,hb]),([7,63,1535,wc,we,wf,wd,wb],[ha,hb]),([7,63,1535,wc,we,wf,wp,wb],[ha,hb]),([7,63,1584,wc,we,wf,wd,wb],[hT,ha,hK,hz,hb]),([7,63,1599,wc,we,wf,wd,wb],[hj,ha,hJ]),([7,63,1783,wc,we,wf,wd,wb],[ha,hj,hh,hq]),([7,63,1783,wc,we,wd,wb,wt],[ha,hh])]
def t82 : BT := .nd (blockTree b86) [7,63,1087,1986,30852,235466,860688,1721376] (blockTree b87)
def t83 : BT := .nd t81 [7,63,1056,1986,30852,234792,860688,1721376] t82
def t84 : BT := .nd t80 [7,63,132,1986,2047,233736,860688,1721376] t83
def b88 : List Row := [([7,63,1791,wc,we,wd,wb,wt],[ha,hh]),([7,63,wak,wc,wh,wf,wd,wb],[haK,h8]),([7,63,wak,wc,we,wf,wd,wb],[h3,hb]),([7,63,wak,wc,wf,wd,wb],[hi,hy,(114,0),hab,(186,0),(1024,2469),(1024,2474),hW,hn,he]),([7,63,wak,wc,wf,wd,wb,wr],[ha,hb]),([7,63,1919,wc,we,wf,wd,wb],[ha,hb]),([7,63,1919,wc,wf,wd,wb,wr],[ha,(1024,2242),hb]),([7,63,wc,wh,w1,wf,wg,wb],[ha,hb,hh,(1024,407921),haf,hag]),([7,63,wc,wh,4228,wf,wd,wb],[hn,h0,hb]),([7,63,wc,wh,4228,wG,wd,wb],[hb,hA]),([7,63,wc,wh,8324,wf,wd,wb],[hn,(1024,178757),hb]),([7,63,wc,wh,wX,wf,wk,wd],[(1024,178757),hb]),([7,63,wc,wh,wX,wf,wd,wb],[hn,hbb,hb]),([7,63,wc,wh,16516,wf,wd,wb],[ha,hb,hbg]),([7,63,wc,wh,16516,wf,wd,wy],[hP]),([7,63,wc,wh,w9,wf,wd,wb],[ha,hb,hh]),([7,63,wc,wh,w9,wf,wp,wb],[ha,hb,hh]),([7,63,wc,wh,waf,wf,wd,wb],[ha,hb,hh]),([7,63,wc,wh,waf,wd,wb,wt],[ha,hh]),([7,63,wc,wh,we,wm,wk,wd],[hw,hb,hp]),([7,63,wc,wh,we,wm,wd,wb],[hw,hb,hp]),([7,63,wc,wh,we,wm,wd,wx],[hw,hL,ha9]),([7,63,wc,wh,we,wm,wd,wy],[hw,h6])]
def b89 : List Row := [([7,63,wc,wh,we,wm,wg,wb],[hl,hw,hb,hp]),([7,63,wc,wh,we,wm,wp,wb],[hw,hb,hp]),([7,63,wc,wh,we,waq,wd,wb],[hw,hb,hp]),([7,63,wc,wh,we,waE,wd,wb],[hw,hb,hp,hb6]),([7,63,wc,wh,we,wA,wd,wb],[ho,hw,hX,hd,hr]),([7,63,wc,wh,we,65800,wd,wb],[hb,hp]),([7,63,wc,wh,we,wR,wf,wb],[hM,hb,hb9]),([7,63,wc,wh,we,wR,wG,wb],[hb,hA]),([7,63,wc,wh,we,wR,wd,wb],[hw,hb,hb6,hp,hbP]),([7,63,wc,wh,we,wR,wb],[hi,hy,hV,hab,hU,hb,hr,hz,hp,he]),([7,63,wc,wh,we,wC,wd,wb],[hb2]),([7,63,wc,wh,we,wV,wd,wb],[hw,hb,hp]),([7,63,wc,wh,we,wV,wg,wb],[hw,hb,hp,haf,hag]),([7,63,wc,wh,we,wO,wd,wb],[hb,h9,hp,hc0,hc1,hco]),([7,63,wc,wh,we,wac,wk,wd],[haZ]),([7,63,wc,wh,we,wac,wd,wb],[hb,hp]),([7,63,wc,wh,we,wan,wd,wb],[hw,ha,hb,hh]),([7,63,wc,wh,we,w7,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,233472,wd,wb],[ha,hA,hh,haa]),([7,63,wc,wh,we,wao,wd,wb],[ha,hA,hh]),([7,63,wc,wh,we,wf,w0,wk],[(1024,183877),hb]),([7,63,wc,wh,we,wf,w0,wb],[hM,hb,hb9])]
def t85 : BT := .nd (blockTree b88) [7,63,1986,2047,30852,65536,860688,1786912] (blockTree b89)
def b90 : List Row := [([7,63,wc,wh,we,wf,374813,wd],[hI,hb,(1024,374978)]),([7,63,wc,wh,we,wf,wk,wd],[hI,hb]),([7,63,wc,wh,we,wf,wk,wg],[hh,hb,haf,hag]),([7,63,wc,wh,we,wf,wk,wp],[hI,hb]),([7,63,wc,wh,we,wf,wam,wd],[hac,hd]),([7,63,wc,wh,we,wf,wag,wd],[]),([7,63,wc,wh,we,wf,w2,wb],[ha,hb,hh]),([7,63,wc,wh,we,wf,wd,w5],[hX,h3]),([7,63,wc,wh,we,wf,wd,wL],[hX,ha,hb,hh]),([7,63,wc,wh,we,wf,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,wf,wd,wbj],[haq,hA,hh,haa]),([7,63,wc,wh,we,wf,wd,waK],[ha,hb,haE]),([7,63,wc,wh,we,wf,wd,waS],[hP,(1024,99695),hbL]),([7,63,wc,wh,we,wf,wd,waL],[ha,hb,hh]),([7,63,wc,wh,we,wf,wd,wx],[hw,hai,hbR]),([7,63,wc,wh,we,wf,wd,wbC],[ha,hb,hI]),([7,63,wc,wh,we,wf,wd,1721640],[hP,(1024,99695),hbL,(1024,116099)]),([7,63,wc,wh,we,wf,wd,1721904],[ha,hb,hh]),([7,63,wc,wh,we,wf,wd,wy],[hP]),([7,63,wc,wh,we,wf,wd,wo],[ha,hb,hh]),([7,63,wc,wh,we,wf,wH,wb],[hX,hI,hA,haa,hk]),([7,63,wc,wh,we,wf,waU,wb],[ha,haQ,hb,haE])]
def b91 : List Row := [([7,63,wc,wh,we,wf,waY,wb],[ha,hb,hh]),([7,63,wc,wh,we,wf,wg,wb],[ha,hb,hh,haf,hag]),([7,63,wc,wh,we,wf,wg,wx],[hw,hai,hbR,haf,(1024,409922)]),([7,63,wc,wh,we,wf,wg,wy],[hP,haf,hag]),([7,63,wc,wh,we,wf,waG,wb],[ha,hh]),([7,63,wc,wh,we,wf,wI,wb],[ha,hb,hh,haf,hag]),([7,63,wc,wh,we,wf,wp,wb],[ha,hb,hh]),([7,63,wc,wh,we,wf,wp,wx],[hw,hai,hbR]),([7,63,wc,wh,we,wf,wp,wy],[hP]),([7,63,wc,wh,we,wf,waP,wb],[ha,hb,hh]),([7,63,wc,wh,we,wf,wb,waV],[hM,hb,hb9]),([7,63,wc,wh,we,wav,wd,wb],[hX,haL,hb,hh]),([7,63,wc,wh,we,wbk,wd,wb],[ha,hb,haE]),([7,63,wc,wh,we,wbb,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,waO,wd,wb],[hb,hZ,hp]),([7,63,wc,wh,we,wq,wk,wd],[hj,hay]),([7,63,wc,wh,we,wq,wd,wb],[hX,hj,hay]),([7,63,wc,wh,we,wq,wd,wx],[ho,hw,hX,hc,hL,ha9]),([7,63,wc,wh,we,wq,wd,wu],[hj,hA]),([7,63,wc,wh,we,wq,wd,wy],[hbz]),([7,63,wc,wh,we,wq,wg,wb],[hX,hj,hay,haf,hcC]),([7,63,wc,wh,we,wq,wp,wb],[hX,hj,hay])]
def t86 : BT := .nd (blockTree b90) [7,63,1986,2047,30852,233736,860820,1721376] (blockTree b91)
def t87 : BT := .nd t85 [7,63,1986,2047,30852,233736,374784,860688] t86
def b92 : List Row := [([7,63,wc,wh,we,234264,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,234792,wd,wb],[hb,hZ,hp,hav]),([7,63,wc,wh,we,wG,wk,wd],[hb,hA]),([7,63,wc,wh,we,wG,wd,wb],[hb,hA]),([7,63,wc,wh,we,wG,wd,wx],[hL,(1024,17800)]),([7,63,wc,wh,we,wG,wd,wy],[h6]),([7,63,wc,wh,we,wG,wg,wb],[hb,hA,haf,hag]),([7,63,wc,wh,we,wG,wp,wb],[hb,hA]),([7,63,wc,wh,we,wbl,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,ws,wg,wb],[ha,hb,hh,hcT,(1024,377026)]),([7,63,wc,wh,we,waH,wd,wb],[hb,hp,hca,(1024,606370),(1024,606530)]),([7,63,wc,wh,we,wk,wd,wn],[hb,hp]),([7,63,wc,wh,we,wk,wd,wt],[hI]),([7,63,wc,wh,we,waM,wd,wb],[hw,hb,hp]),([7,63,wc,wh,we,wbe,wd,wb],[ha,hb,hh]),([7,63,wc,wh,we,wa7,wd,wb],[hb,(1024,16965),hp,hcD,h9,(1024,606210),(1024,606402)]),([7,63,wc,wh,we,wd,waz,wb],[hb,hcE,hp,(1024,206417)]),([7,63,wc,wh,we,wd,wb,wo],[hX,hb,hZ,hz,hW,hp,hav]),([7,63,wc,wh,we,wd,wb,wn],[hb,hZ,hW,hp,hav]),([7,63,wc,wh,we,wd,wb,wa5],[hj,hay]),([7,63,wc,wh,we,wd,wb,1824767],[hb,hA]),([7,63,wc,wh,we,wd,wb,1861632],[hb,hh,hA,hk,h9])]
def b93 : List Row := [([7,63,wc,wh,we,wd,wb,wt],[ha,hh]),([7,63,wc,wh,we,wd,wb,wbs],[ha,hh]),([7,63,wc,wh,we,wd,wb,1863679],[ha,hh]),([7,63,wc,wh,we,wd,wb,waD],[ha,hh]),([7,63,wc,wh,we,wd,wb,wbd],[hb,hp]),([7,63,wc,wh,we,wd,wb,way],[hb,hp]),([7,63,wc,wh,we,wd,wx,wn],[hd,(1024,116072),hav]),([7,63,wc,wh,we,wd,wx,wa5],[hL,ha9]),([7,63,wc,wh,we,wd,wx,wt],[hJ,hbR]),([7,63,wc,wh,we,wd,wy,wn],[hP]),([7,63,wc,wh,we,wd,wy,1824767],[h6]),([7,63,wc,wh,we,wd,wy,wt],[h3]),([7,63,wc,wh,we,wd,wo],[hi,hy,hV,hab,hU,hb,hr,hz,hW,hp,he]),([7,63,wc,wh,we,wd,wn,ww],[hb,hbi,haZ,hZ,hcF]),([7,63,wc,wh,we,wg,wb,wn],[hb,hZ,hp,hav,haf,hag]),([7,63,wc,wh,we,wg,wb,wt],[ha,hh,haf,hag]),([7,63,wc,wh,we,wp,waz,wb],[hb,hp]),([7,63,wc,wh,we,wp,wb,wn],[hb,hZ,hp,hav]),([7,63,wc,wh,we,wp,wb,wt],[ha,hh]),([7,63,wc,wh,we,wb,wn,ww],[hb,hbi,hp,hcF]),([7,63,wc,wh,we,wn,ww],[hV,hW,hbD,hap,hca,hS]),([7,63,wc,wh,wJ,wf,wd,wb],[hX,hI,hA,haa,hk])]
def t88 : BT := .nd (blockTree b92) [7,63,1986,2047,30852,860688,1721376,1861685] (blockTree b93)
def b94 : List Row := [([7,63,wc,wh,wz,wf,wg,wb],[hc,hd,hbT,hag,hcC,(1024,409922)]),([7,63,wc,wh,31380,wf,wd,wb],[ha,hbw,hb,hh,hcG]),([7,63,wc,wh,wM,wf,wg,wb],[]),([7,63,wc,wh,wm,wO,wd,wb],[hl,hb,hp]),([7,63,wc,wh,wm,wf,wg,wb],[hl,ha,hb,hh]),([7,63,wc,wh,wm,wd,wg,wb],[hl,hw,hb,hp]),([7,63,wc,wh,wm,wd,wb,wr],[hl,hb,hp]),([7,63,wc,wh,wm,wg,wb],[hi,hl,hy,hx,hV,hab,hU,hb,hr,hz,hp,he]),([7,63,wc,wh,wV,wd,wg,wb],[hl,hw,hb,hp]),([7,63,wc,wh,wO,wf,wd,wb],[ha,hb,hh]),([7,63,wc,wh,waW,wf,wd,wb],[ha,hh]),([7,63,wc,wh,w7,wd,wb,wr],[ha,hb,hh]),([7,63,wc,wh,wf,wbL,wd,wb],[hn,h0]),([7,63,wc,wh,wf,wk,wd,wg],[hQ,ha,hb,hh]),([7,63,wc,wh,wf,wk,wd,wr],[hh,hb]),([7,63,wc,wh,wf,waZ,wd,wb],[ha,hb,hh]),([7,63,wc,wh,wf,w2,wb,wr],[ha,hb,hh]),([7,63,wc,wh,wf,wd,wS,wb],[hw,hn,h0,hb]),([7,63,wc,wh,wf,wd,wg,wb],[hw,ha,hb,hh]),([7,63,wc,wh,wf,wd,wg,wx],[hl,hw,hai,hbR]),([7,63,wc,wh,wf,wd,wg,wy],[hw,hP]),([7,63,wc,wh,wf,wd,wI,wb],[hw,ha,h8,hb,hh])]
def b95 : List Row := [([7,63,wc,wh,wf,wd,wb,wr],[ha,hb,hh]),([7,63,wc,wh,wf,wd,wb,wa2],[ha,hb,hh]),([7,63,wc,wh,wf,wd,wb,wa3],[ha,hb,hh]),([7,63,wc,wh,wf,wd,wb,wa4],[hn,hbb,hb]),([7,63,wc,wh,wf,wd,wb,wad],[hn]),([7,63,wc,wh,wf,wd,wb,2097019],[hn,h0,hb]),([7,63,wc,wh,wf,wd,wx,wr],[hl,hai,hbR]),([7,63,wc,wh,wf,wd,wy,wr],[hP]),([7,63,wc,wh,wf,wD,wg,wb],[ho,hl,hw,hX,hc,hd,hk]),([7,63,wc,wh,wf,wS,wb],[hi,hy,hx,hV,hab,hU,hn,hcY,hcP,haQ,he]),([7,63,wc,wh,wf,wN,wg,wb],[hc7]),([7,63,wc,wh,wf,wg,wp,wb],[ha,hb,hh]),([7,63,wc,wh,wf,wg,wb,wE],[hQ,hh,hK,hb,ha]),([7,63,wc,wh,wf,wg,wb,ww],[ha,hbg,(1024,165265),hcU,hb,(1024,329105)]),([7,63,wc,wh,wf,wg,wb,wr],[ha,hb,hh]),([7,63,wc,wh,wf,wp,wb,wr],[ha,hb,hh]),([7,63,wc,wh,wf,wb,wE,ww],[hck,hbb,hb,hcS]),([7,63,wc,wh,wq,wd,wg,wb],[hw,hX,hj,hay]),([7,63,wc,wh,wq,wd,wb,wr],[hQ,hj,hay]),([7,63,wc,wh,wG,wd,wg,wb],[hw,hb,hA]),([7,63,wc,wh,wG,wd,wb,wr],[hb,h8,hA]),([7,63,wc,wh,wd,wg,wb,wn],[hl,hb,hbf,hp,hcl])]
def t89 : BT := .nd (blockTree b94) [7,63,1986,2047,233736,860688,1721376,1721508] (blockTree b95)
def t90 : BT := .nd t88 [7,63,1986,2047,30868,233736,860688,1721376] t89
def t91 : BT := .nd t87 [7,63,1986,2047,30852,233868,860688,1721376] t90
def t92 : BT := .nd t84 [7,63,1791,1986,30852,233736,860688,1721376] t91
def t93 : BT := .nd t77 [7,32,63,1986,30852,233768,860688,1722338] t92
def b96 : List Row := [([7,63,wc,wh,wd,wb,wE,wn],[hn,(1024,166481),hbb,(1024,335441)]),([7,63,wc,wh,wd,wb,wn,wr],[hb,hZ,hW,hp,hav]),([7,63,wc,wh,wd,wb,wt,wr],[ha,hh]),([7,63,wc,w1,we,wd,wo],[hb,hd]),([7,63,wc,w1,wm,wg,wb],[hl,hb,hd]),([7,63,wc,w1,wV,wg,wb],[hl,hb,hd,ha0,hae,(1025,410196)]),([7,63,wc,w1,wf,wk,wg],[ha,hc,ha0,hae]),([7,63,wc,w1,wf,wg,wb],[ha,hc,ha0,hae,han]),([7,63,wc,w1,wf,wg,wa9],[ho,ha,hc,han]),([7,63,wc,w1,wf,wI,wb],[ha,hc,ha0,hae,han]),([7,63,wc,w1,wq,wg,wb],[hj,hc,hae,han]),([7,63,wc,w1,wg,wb,wn],[hb,hd,hg,ha0,hae]),([7,63,wc,w1,wg,wb,wt],[ha,hc,ha0,hae,han]),([7,63,wc,4100,wf,wg,wb],[ha,hc,ha0,hae,han]),([7,63,wc,4100,wq,wg,wb],[hj,hc,haG,hae]),([7,63,wc,4104,wf,wg,wb],[ha,hc,ha0,hae,han]),([7,63,wc,4159,wf,wg,wb],[hk,hf,hE,hq,hag,he,ha0]),([7,63,wc,4228,wf,wG,wd,wb],[hn,h0,hb]),([7,63,wc,4228,wf,wd,wb],[hn,hs]),([7,63,wc,4228,wq,wd,wb],[hj,hs]),([7,63,wc,4228,wG,wd,wb],[hb,hd]),([7,63,wc,6143,we,wf,wd,wb],[ha,hb,hh]),([7,63,wc,6276,wf,wd,wb],[hn,hs])]
def b97 : List Row := [([7,63,wc,waF,wm,wg,wb],[hl,hb,hd]),([7,63,wc,waF,wO,wd,wb],[hb,hd,hdb,hdc,(1025,407985)]),([7,63,wc,8324,wf,wd,wN,wb],[hn]),([7,63,wc,8324,wf,wd,wb],[hn,hs]),([7,63,wc,10239,we,wf,wd,wb],[ha,hb,hh]),([7,63,wc,10372,wf,wd,wb],[hn,hs]),([7,63,wc,10372,waH,wd,wb],[hn,hs,ht,hg]),([7,63,wc,10372,wd,wb,wn],[hn,hs,ht,hg]),([7,63,wc,12288,wf,wg,wb],[ha,hc]),([7,63,wc,wX,wm,wk,wd],[hl,hn,hs]),([7,63,wc,wX,wm,wd,wb],[hl,hn,hs]),([7,63,wc,wX,wac,wk,wd],[hn,hs,he]),([7,63,wc,wX,wac,wd,wb],[hn,hs]),([7,63,wc,wX,wf,w0,wk],[hn,hs,he]),([7,63,wc,wX,wf,w0,wb],[hn,hs]),([7,63,wc,wX,wf,wk,wd],[hn,hs]),([7,63,wc,wX,wf,wk,wbz],[hn,hs]),([7,63,wc,wX,wf,wk,wg],[ha,hc]),([7,63,wc,wX,wf,wk,wp],[hn,hs]),([7,63,wc,wX,wf,wam,wd],[hs,haw,hq]),([7,63,wc,wX,wf,wd,wb],[hn,hs]),([7,63,wc,wX,wf,wbz,wb],[hn,hs])]
def t94 : BT := .nd (blockTree b96) [7,63,1986,8192,30852,860688,1786912] (blockTree b97)
def b98 : List Row := [([7,63,wc,wX,wf,wp,wb],[hn,hs]),([7,63,wc,wX,wq,wk,wd],[hj,hs]),([7,63,wc,wX,wq,wd,wb],[hj,hs]),([7,63,wc,wX,244108,wk,wd],[hD,hn]),([7,63,wc,wX,244108,wd,wb],[hn,hs]),([7,63,wc,wX,ws,wk,wd],[hD,ha]),([7,63,wc,wX,ws,wd,wb],[ha,hc]),([7,63,wc,wX,wk,wd,wn],[hn,hs]),([7,63,wc,wX,wk,wd,wt],[hn,hs]),([7,63,wc,wX,wd,wb,wn],[hn,hs,hg]),([7,63,wc,wX,wd,wb,wt],[hn,hs]),([7,63,wc,waN,we,wd,wo],[ho,hb,hd]),([7,63,wc,waN,wm,wg,wb],[ho,hl,hb,hd]),([7,63,wc,16416,we,wf,wd,wu],[hz,hW,hb,ha]),([7,63,wc,16516,wf,wd,wb],[ha,hc]),([7,63,wc,17440,we,wf,wd,wb],[ha,hcb,hz,hW,hb]),([7,63,wc,17471,we,wf,wd,wb],[hj,ha,hJ]),([7,63,wc,18431,we,wf,wd,wb],[ha,hb,hh]),([7,63,wc,18564,wf,wd,wb],[ha,hc]),([7,63,wc,20480,wf,wg,wb],[ha,hc,ha0,hae,han]),([7,63,wc,20480,wg,wb,wn],[hb,hd,ha0,hae]),([7,63,wc,w9,wm,wd,wb],[hl,hb,hd])]
def b99 : List Row := [([7,63,wc,w9,wf,wk,wd],[ha,hc]),([7,63,wc,w9,wf,wk,wp],[ha,hc]),([7,63,wc,w9,wf,wd,wb],[ha,hc]),([7,63,wc,w9,wf,wg,wb],[ha,hc]),([7,63,wc,w9,wf,wp,wb],[ha,hc]),([7,63,wc,w9,wf,waP,wb],[ha,hc]),([7,63,wc,w9,wf,wb,waV],[hM,h1]),([7,63,wc,w9,wq,wd,wb],[hj,hc]),([7,63,wc,w9,wq,wp,wb],[hj,hc]),([7,63,wc,w9,252300,wd,wb],[ha,hc]),([7,63,wc,w9,252300,wp,wb],[ha,hc]),([7,63,wc,w9,wd,waz,wb],[hb,hd]),([7,63,wc,w9,wd,wb,wn],[hb,hd,hg]),([7,63,wc,w9,wd,wb,wt],[ha,hc]),([7,63,wc,w9,wp,waz,wb],[hb,hd]),([7,63,wc,w9,wp,wb,wn],[hb,hd]),([7,63,wc,w9,wp,wb,wt],[ha,hc]),([7,63,wc,waf,wm,wd,wb],[hl,hb,hd]),([7,63,wc,waf,wf,wk,wd],[ha,hc]),([7,63,wc,waf,wf,wd,wb],[ha,hc]),([7,63,wc,waf,wf,wah,wb],[ha,hc]),([7,63,wc,waf,wf,wp,wb],[ha,hc])]
def t95 : BT := .nd (blockTree b98) [7,63,1986,22660,65536,1236463,1721376] (blockTree b99)
def t96 : BT := .nd t94 [7,63,1986,14468,233736,883348,1721376] t95
def b100 : List Row := [([7,63,wc,waf,ws,wd,wb],[hD,ha]),([7,63,wc,waf,wk,wd,wt],[ha,hc]),([7,63,wc,waf,wa7,wd,wb],[hb,hd]),([7,63,wc,waf,wd,wb,wn],[hb,hd,ht,hg]),([7,63,wc,waf,wd,wb,wt],[ha,hc]),([7,63,wc,waf,wd,wb,wbs],[ha,hc]),([7,63,wc,waf,wd,wb,waD],[ha,hc]),([7,63,wc,waf,wd,wb,wbd],[hb,hd]),([7,63,wc,waf,wah,wb,wt],[ha,hc]),([7,63,wc,waf,wp,wb,wt],[ha,hc]),([7,63,wc,30724,wf,wg,wb],[ha,hc]),([7,63,wc,we,we,wd,wo],[hb,hd]),([7,63,wc,we,wbc,wf,wd,wu],[hD,hz,hT,ha]),([7,63,wc,we,wz,wj,wd,wb],[hw,hbE,hco,hL,hb,hN]),([7,63,wc,we,wz,wf,wbn,wd],[hj,ha]),([7,63,wc,we,wz,wf,wd,wL],[hX,hj,ha]),([7,63,wc,we,wz,wl,wd,wu],[ha,hb,hbA,hcX]),([7,63,wc,we,wz,wd,wu,wn],[hZ,hb,hj,(1024,279555)]),([7,63,wc,we,wz,wd,wo],[hv,hbN,hm,hN,he]),([7,63,wc,we,31908,wf,wd,wb],[hD,hz,hT,ha]),([7,63,wc,we,31935,wf,wd,wb],[hj,ha]),([7,63,wc,we,wM,wm,wd,wb],[hw,hb,h9]),([7,63,wc,we,wM,wf,wk,wd],[hb,ha])]
def b101 : List Row := [([7,63,wc,we,wM,wf,wd,wx],[hw,hai]),([7,63,wc,we,wM,wf,wd,wy],[hP]),([7,63,wc,we,wM,wf,wg,wb],[hb,ha]),([7,63,wc,we,wM,wf,wp,wb],[hb,ha]),([7,63,wc,we,wM,wq,wd,wb],[hX,hj]),([7,63,wc,we,wM,wG,wd,wb],[hb]),([7,63,wc,we,wM,ws,wd,wb],[hD]),([7,63,wc,we,wM,wa8,wd,wb],[hX,hj]),([7,63,wc,we,wM,262143,wd,wb],[hb]),([7,63,wc,we,wM,wd,wb,wn],[hb,hZ,hW,hav]),([7,63,wc,we,wM,wd,wb,wt],[ha]),([7,63,wc,we,39375,wd,wn],[hb,hd]),([7,63,wc,we,39375,wb,wn],[hb,hd,hg]),([7,63,wc,we,39375,wn],[hbi,has,hap,hg]),([7,63,wc,we,wm,wC,wd,wb],[hl,hb,hp]),([7,63,wc,we,wm,wal,wd],[hl,hb,hd]),([7,63,wc,we,wm,w0,wk],[hl,hb,hd]),([7,63,wc,we,wm,w0,wb],[hl,hb,hd]),([7,63,wc,we,wm,wk,wd],[hl,hb,hd]),([7,63,wc,we,wm,wk,wg],[hl,hb,hd]),([7,63,wc,we,wm,wk,wp],[hl,hb,hd]),([7,63,wc,we,wm,wam,wd],[hl,hx,hd,hm])]
def t97 : BT := .nd (blockTree b100) [7,63,1986,30852,32767,233736,860688,1721376] (blockTree b101)
def b102 : List Row := [([7,63,wc,we,wm,w2,wb],[hl,hb,hd]),([7,63,wc,we,wm,wd,wN,wb],[hl,hb]),([7,63,wc,we,wm,wd,wL],[hl,hb,hR]),([7,63,wc,we,wm,wd,wb],[hl,hb,hd]),([7,63,wc,we,wm,wd,wb,wQ],[hl,hb,hao]),([7,63,wc,we,wm,wd,waK],[hl,hb,hd]),([7,63,wc,we,wm,wd,waS],[hl,hP,hd]),([7,63,wc,we,wm,wd,waL],[hl,hb,hd]),([7,63,wc,we,wm,wd,wba],[hl,haY,hbn,(1025,407985)]),([7,63,wc,we,wm,wd,wo],[hl,hb,hd]),([7,63,wc,we,wm,wH,wb],[hl,hp,hr]),([7,63,wc,we,wm,waU,wb],[hl,hd,hb]),([7,63,wc,we,wm,wD,wv,wb],[hl,hb4,hp,hb5]),([7,63,wc,we,wm,wa1,wb],[hl,hb,hd]),([7,63,wc,we,wm,waY,wb],[hl,hb,hd]),([7,63,wc,we,wm,wg,wb],[hl,hb,hd]),([7,63,wc,we,wm,wg,wo],[hl,hb,hd]),([7,63,wc,we,wm,waG,wb],[hl,ha,hc]),([7,63,wc,we,wm,wI,wb],[hl,hb,hd]),([7,63,wc,we,wm,wp,wb],[hl,hb,hd]),([7,63,wc,we,wm,wp,wo],[hl,hb,hd]),([7,63,wc,we,wm,waP,wb],[hl,hb,hd])]
def b103 : List Row := [([7,63,wc,we,wm,wb,waV],[hl,hb,hd]),([7,63,wc,we,65538,wd,wb],[hl,hp,hr,he]),([7,63,wc,we,65540,wd,wb],[hl,hd,hb]),([7,63,wc,we,waq,wk,wd],[hl,hb,hd]),([7,63,wc,we,waq,wd,wN,wb],[hl,hb]),([7,63,wc,we,waq,wd,wb],[hl,hb,hd]),([7,63,wc,we,waq,wd,was],[hl,hb,hd,(1025,100751),(1025,102996)]),([7,63,wc,we,waq,wD,wv,wb],[hl,hb4,hp,hb5]),([7,63,wc,we,waq,wg,wb],[hl,hd,hb]),([7,63,wc,we,waq,wp,wb],[hl,hb,hd]),([7,63,wc,we,waE,wk,wd],[hl,hd,hb]),([7,63,wc,we,waE,wd,wb],[hl,hd,hb]),([7,63,wc,we,waE,wd,waI],[hl,hd,hb]),([7,63,wc,we,waE,wD,wb],[hb6,hd]),([7,63,wc,we,waE,wg,wb],[hl,hd,hb]),([7,63,wc,we,waE,wp,wb],[hl,hb,hd]),([7,63,wc,we,65568,wd,wb],[hl,hx,hd,hm]),([7,63,wc,we,wA,wj,wd,wb],[hw,hp,hL,hN,hd]),([7,63,wc,we,wA,wC,wd,wb],[hl,hw,hX,hd,hr]),([7,63,wc,we,wA,wk,wd],[hv,hl,hw,hr,hm]),([7,63,wc,we,wA,wd,wv,wb],[hw,hQ,hp,hL,hN,hd]),([7,63,wc,we,wA,wd,wb],[hv,hl,hr,hm,hN,he])]
def t98 : BT := .nd (blockTree b102) [7,63,1986,30852,65536,1301999,1721376] (blockTree b103)
def t99 : BT := .nd t97 [7,63,1986,30852,65536,795152,1721376] t98
def t100 : BT := .nd t96 [7,63,1986,26756,233791,860688,1721376] t99
def b104 : List Row := [([7,63,wc,we,wA,wd,wb,wi],[hb1,hL,hb3,hr]),([7,63,wc,we,wA,wd,wx],[hv,hd,hm,hb0,he]),([7,63,wc,we,wA,wd,wu],[hv,hx,hN,hb3,hp,he]),([7,63,wc,we,wA,wd,wo],[hv,hl,hr,hm,hN,he]),([7,63,wc,we,wA,wd,wby],[hv,hd,hm,hr,he]),([7,63,wc,we,wA,wg,wb],[hv,ho,hF,hl,hbN,hm,hN,he]),([7,63,wc,we,wA,wp,wb],[hv,hl,hr,hm,hN,he]),([7,63,wc,we,65800,wd,wN,wb],[hb]),([7,63,wc,we,65800,wd,wb],[hb,hd]),([7,63,wc,we,65810,wd,wb],[hr,hj,he]),([7,63,wc,we,65855,wd,wv,wb],[hw,hr,hL,hN]),([7,63,wc,we,65855,wd,wb],[hr,hm,hN,he]),([7,63,wc,we,wR,wf,wG,wb],[hM,hb,hb9]),([7,63,wc,we,wR,wf,wb],[hM,h1]),([7,63,wc,we,wR,wq,wb],[hj,h1]),([7,63,wc,we,wR,wG,wb],[hb,hd]),([7,63,wc,we,wR,wd,wb],[hl,hb,hd]),([7,63,wc,we,wR,wb],[hi,hy,hb,hr,he,haj]),([7,63,wc,we,66111,wd,wb],[hv,hl,hr,hm,hN,hbP,he]),([7,63,wc,we,wC,wf,wd,wb],[ha,hb,hh]),([7,63,wc,we,wC,wd,wb],[hi,hC,hV,hU,hb,hb1,hbE,hz,hW,h9,he]),([7,63,wc,we,wV,wk,wd],[hb,hd]),([7,63,wc,we,wV,wk,wg],[hb,hd])]
def b105 : List Row := [([7,63,wc,we,wV,wd,wbD],[hb,hd,hcH,hbj]),([7,63,wc,we,wV,wa1,wb],[hb,hd,(1025,100753),(1025,269713)]),([7,63,wc,we,wV,wg,wb],[hb,hd]),([7,63,wc,we,wV,wg,wbD],[hb,hd,(1025,395695),(1025,400815)]),([7,63,wc,we,wV,wI,wb],[hb,hd]),([7,63,wc,we,wV,wp,wb],[hb,hd]),([7,63,wc,we,69640,wd,wb],[hb,hd]),([7,63,wc,we,69640,wg,wb],[hd,hb]),([7,63,wc,we,69652,wd,wb],[hd,hb]),([7,63,wc,we,69652,wg,wb],[hd,hb]),([7,63,wc,we,69695,wd,wb],[hv,hd,hm,hN,he]),([7,63,wc,we,69695,wg,wb],[hv,hF,hd,hm,hN,he]),([7,63,wc,we,wbt,wk,wd],[h9,hb,ha6,hbp]),([7,63,wc,we,wbt,wd,wb],[h9,hb,ha6,hbp]),([7,63,wc,we,wbt,wd,wbH],[hl,hb,hd]),([7,63,wc,we,wbt,wg,wb],[hb,hd]),([7,63,wc,we,wbt,wp,wb],[h9,hb,ha6,hbp]),([7,63,wc,we,73740,wd,wb],[hb,hd,ha6]),([7,63,wc,we,73744,wd,wb],[h9,hb,ha6,hbp]),([7,63,wc,we,73791,wd,wb],[hr,h9,ha6,he]),([7,63,wc,we,81920,wd,wb],[hl,hb,hd]),([7,63,wc,we,wO,wk,wd],[hb,hd])]
def t101 : BT := .nd (blockTree b104) [7,63,1986,30852,69632,860688,1721376] (blockTree b105)
def b106 : List Row := [([7,63,wc,we,wO,wd,wo],[hb,hd]),([7,63,wc,we,wO,wg,wb],[hb,hd]),([7,63,wc,we,wO,wp,wb],[hb,hd]),([7,63,wc,we,96396,wd,wb],[hD,hb]),([7,63,wc,we,96404,wd,wb],[hd,hb]),([7,63,wc,we,96447,wd,wb],[h9,hd,he]),([7,63,wc,we,98568,wd,wb],[hb,hd]),([7,63,wc,we,102408,wd,wb],[hb,hd]),([7,63,wc,we,wac,w0,wk],[hb,hd,he]),([7,63,wc,we,wac,w0,wb],[hb,hd]),([7,63,wc,we,wac,wk,wd],[hb,hd]),([7,63,wc,we,wac,wk,wg],[hb,hd,he]),([7,63,wc,we,wac,wk,wp],[hb,hd]),([7,63,wc,we,wac,wam,wd],[hx,hd,hm]),([7,63,wc,we,wac,wd,wb],[hb,hd]),([7,63,wc,we,wac,wd,wn],[hb,hd,hcH,hbj]),([7,63,wc,we,wac,wg,wb],[hb,hd]),([7,63,wc,we,wac,wp,wb],[hb,hd]),([7,63,wc,we,102687,wk,wd],[hj,hd]),([7,63,wc,we,102687,wd,wb],[hj,hd]),([7,63,wc,we,102719,wk,wd],[hd,hm]),([7,63,wc,we,102719,wd,wb],[hd,hm,hN,he])]
def b107 : List Row := [([7,63,wc,we,113036,wd,wb],[hb,hd,hG]),([7,63,wc,we,129420,wk,wd],[hD,hb]),([7,63,wc,we,129420,wd,wb],[hD,hb]),([7,63,wc,we,waA,wG,wd,wb],[hb,hM]),([7,63,wc,we,waA,wd,wo],[ha,hc]),([7,63,wc,we,131104,wf,wd,wu],[ha,hz,hT,hb,(1024,217681)]),([7,63,wc,we,131104,wl,wd,wb],[ha,hz,hT,hb,(1024,217681)]),([7,63,wc,we,131135,wl,wd,wb],[hq,ha,hE]),([7,63,wc,we,132128,wf,wd,wb],[ha,hcc,hz,hT,hb]),([7,63,wc,we,132159,wf,wd,wb],[ha,hJ,hj]),([7,63,wc,we,133119,wf,wd,wb],[ha,hb,hh]),([7,63,wc,we,wan,wk,wd],[ha,hc]),([7,63,wc,we,wan,wd,wb],[ha,hc]),([7,63,wc,we,wan,wd,wo],[ha,hc]),([7,63,wc,we,wan,wg,wb],[ha,hc]),([7,63,wc,we,wan,waG,wb],[hl,ha,hc]),([7,63,wc,we,wan,wp,wb],[ha,hc]),([7,63,wc,we,196616,wd,wb],[ha,hc]),([7,63,wc,we,196656,wd,wb],[hc,hb]),([7,63,wc,we,196671,wd,wb],[hv,hc,hf,hb,hE,he]),([7,63,wc,we,200704,wd,wb],[ha,hc]),([7,63,wc,we,200704,wg,wb],[ha,hc])]
def t102 : BT := .nd (blockTree b106) [7,63,1986,30852,113036,375775,860688] (blockTree b107)
def t103 : BT := .nd t101 [7,63,1986,30852,96388,860688,1721376] t102
def b108 : List Row := [([7,63,wc,we,227460,wd,wb],[ha,hc]),([7,63,wc,we,229384,wd,wb],[ha,hc]),([7,63,wc,we,w7,wk,wd],[ha,hc]),([7,63,wc,we,w7,w2,wb],[ha,hc]),([7,63,wc,we,w7,wd,wb],[ha,hc]),([7,63,wc,we,w7,wg,wb],[ha,hc]),([7,63,wc,we,w7,wp,wb],[ha,hc]),([7,63,wc,we,229691,wd,wb],[hj,hc]),([7,63,wc,we,229695,wd,wb],[hj,hc]),([7,63,wc,we,233472,wd,wb],[ha,hc]),([7,63,wc,we,233472,wd,wb,wQ],[ha,hY,hbF,hcI]),([7,63,wc,we,wao,wk,wd],[ha,hc]),([7,63,wc,we,wao,wd,wL],[ha,hA,hH]),([7,63,wc,we,wao,wd,wb],[ha,hc]),([7,63,wc,we,wao,wg,wb],[ha,hc]),([7,63,wc,we,wao,wp,wb],[ha,hc]),([7,63,wc,we,233533,wd,wb],[hA,hk]),([7,63,wc,we,233535,wd,wb],[hA,hc]),([7,63,wc,we,wf,waO,wd,wu],[hu,ha,hb]),([7,63,wc,we,wf,wq,wbn,wd],[hQ,ha,hj]),([7,63,wc,we,wf,wq,wd,wL],[ha,hj]),([7,63,wc,we,wf,234792,wd,wb],[hu,ha,hB,hb])]
def b109 : List Row := [([7,63,wc,we,wf,wG,wk,wd],[ha,hb,hh]),([7,63,wc,we,wf,wG,wd,wb],[ha,hb,hh]),([7,63,wc,we,wf,wG,wg,wb],[ha,hb,hh,haf,hag]),([7,63,wc,we,wf,wG,wp,wb],[hI,hb]),([7,63,wc,we,wf,262143,wd,wb],[ha,hb]),([7,63,wc,we,wf,wal,wd],[ha,hc]),([7,63,wc,we,wf,328208,wb],[hM,h1]),([7,63,wc,we,wf,w0,wk],[hM,h1]),([7,63,wc,we,wf,w0,wam],[h1,hbo,hq]),([7,63,wc,we,wf,w0,wb],[hM,h1]),([7,63,wc,we,wf,wbO,wk],[hM,h1,he]),([7,63,wc,we,wf,wbO,wb],[hM,h1,haj]),([7,63,wc,we,wf,wbF,wk],[hM,h1]),([7,63,wc,we,wf,wbF,wb],[hM,h1]),([7,63,wc,we,wf,367583,wd],[haY,hbn]),([7,63,wc,we,wf,371679,wd],[hcp,ha,han]),([7,63,wc,we,wf,374847,wd],[hcd,hbO,(1024,214114),(1024,374978)]),([7,63,wc,we,wf,375263,wd],[ha,hc]),([7,63,wc,we,wf,375519,wd],[ha,ha3]),([7,63,wc,we,wf,375647,wd],[ha,hc]),([7,63,wc,we,wf,wk,wag,wd],[(140,0),ha]),([7,63,wc,we,wf,wk,w2],[ha,hc])]
def t104 : BT := .nd (blockTree b108) [7,63,1986,30852,233736,234815,860688,1721376] (blockTree b109)
def b110 : List Row := [([7,63,wc,we,wf,wk,wd,wN],[ha]),([7,63,wc,we,wf,wk,wd,wQ],[ha,hY]),([7,63,wc,we,wf,wk,wH],[hh,hk]),([7,63,wc,we,wf,wk,waU],[hc,ha]),([7,63,wc,we,wf,wk,wD,wv],[hbG,hh,hcq]),([7,63,wc,we,wf,wk,wa1],[ha,hc]),([7,63,wc,we,wf,wk,wbz],[ha,hc]),([7,63,wc,we,wf,wk,waY],[ha,hc]),([7,63,wc,we,wf,wk,wg],[ha,hc]),([7,63,wc,we,wf,wk,waG],[ha,hc]),([7,63,wc,we,wf,wk,wI],[ha,hc]),([7,63,wc,we,wf,wk,wp],[ha,hc]),([7,63,wc,we,wf,wk,waP],[ha,hc]),([7,63,wc,we,wf,wk,waV],[hM,h1]),([7,63,wc,we,wf,wam,wbn,wd],[ha,hc]),([7,63,wc,we,wf,wam,wag,wd],[(140,0),hc]),([7,63,wc,we,wf,wam,wd],[hc,hf,hq]),([7,63,wc,we,wf,wam,wd,wv],[hq,hc]),([7,63,wc,we,wf,wam,wd,wi],[hB,hc]),([7,63,wc,we,wf,wam,wg],[hF,hc,hf,hq]),([7,63,wc,we,wf,wam,wp],[hc,hf,hq]),([7,63,wc,we,wf,wag,wd],[hi,hy,hx,hu,hD])]
def b111 : List Row := [([7,63,wc,we,wf,524320,wd,wu],[hz,hT,hb,ha]),([7,63,wc,we,wf,525344,wd,wb],[ha,hK,hz,hT,hb]),([7,63,wc,we,wf,525375,wd,wb],[hj,ha,hJ]),([7,63,wc,we,wf,526335,wd,wb],[ha,hb,hh]),([7,63,wc,we,wf,w2,wb],[ha,hc]),([7,63,wc,we,wf,wd,wbi,wu],[hT,ha,hz]),([7,63,wc,we,wf,wd,wD,wL],[hX,hj,ha]),([7,63,wc,we,wf,wd,861744,wb],[hT,ha,hz]),([7,63,wc,we,wf,wd,861759,wb],[hj,ha]),([7,63,wc,we,wf,wd,wN,wb],[ha]),([7,63,wc,we,wf,wd,wN,wx],[hl,hJ]),([7,63,wc,we,wf,wd,wN,wy],[h3]),([7,63,wc,we,wf,wd,884735,wb],[ha]),([7,63,wc,we,wf,wd,1030143,wb],[ha]),([7,63,wc,we,wf,wd,1234944,wb],[]),([7,63,wc,we,wf,wd,w5],[hi,hy,hx,hab,hU,hu,hD]),([7,63,wc,we,wf,wd,w5,wb],[ha]),([7,63,wc,we,wf,wd,w5,wQ],[hQ]),([7,63,wc,we,wf,wd,wL],[ha,hj,hH]),([7,63,wc,we,wf,wd,wL,wU],[hj,ha]),([7,63,wc,we,wf,wd,wL,wZ],[hQ,ha,haM]),([7,63,wc,we,wf,wd,1720381],[h3,hbM,hbz,(1024,197653)])]
def t105 : BT := .nd (blockTree b110) [7,63,1986,30852,233736,376831,860688,1721376] (blockTree b111)
def t106 : BT := .nd t104 [7,63,1986,30852,233736,375775,860688] t105
def t107 : BT := .nd t103 [7,63,1986,30852,221184,860688,1721376] t106
def t108 : BT := .nd t100 [7,63,1986,30852,65599,860688,1721376,1722338] t107
def b112 : List Row := [([7,63,wc,we,wf,wd,wU,wb],[ha,hJ,hj]),([7,63,wc,we,wf,wd,wU,wi],[h3]),([7,63,wc,we,wf,wd,wb],[ha,hc]),([7,63,wc,we,wf,wd,wb,1861632],[hY]),([7,63,wc,we,wf,wd,wb,2064384],[ha]),([7,63,wc,we,wf,wd,wb,wQ],[ha,hY]),([7,63,wc,we,wf,wd,wb,2095133],[hB,ha]),([7,63,wc,we,wf,wd,wb,wad],[ha]),([7,63,wc,we,wf,wd,wb,2095368],[hB,hu,ha,haM,hY]),([7,63,wc,we,wf,wd,wb,2095632],[ha]),([7,63,wc,we,wf,wd,wb,2096095],[ha]),([7,63,wc,we,wf,wd,waK],[ha,hc]),([7,63,wc,we,wf,wd,waS],[hP,hc]),([7,63,wc,we,wf,wd,1721388],[hP,hc]),([7,63,wc,we,wf,wd,waL],[ha,hc]),([7,63,wc,we,wf,wd,1721396],[ha,hc]),([7,63,wc,we,wf,wd,1721400],[hP,hc]),([7,63,wc,we,wf,wd,1721405],[hk,h3]),([7,63,wc,we,wf,wd,wx,wQ],[hl,hJ,hc3]),([7,63,wc,we,wf,wd,wx,2095167],[hJ]),([7,63,wc,we,wf,wd,wx,2096127],[hJ]),([7,63,wc,we,wf,wd,wx,wbX],[hk]),([7,63,wc,we,wf,wd,wbC],[ha,hc])]
def b113 : List Row := [([7,63,wc,we,wf,wd,1721904],[ha,hc]),([7,63,wc,we,wf,wd,wy,wQ],[h3]),([7,63,wc,we,wf,wd,wa9],[hcp,ha,han]),([7,63,wc,we,wf,wd,1725476],[ha,hc,han]),([7,63,wc,we,wf,wd,1725480],[hdd,hP,han]),([7,63,wc,we,wf,wd,wba],[haY,hbn]),([7,63,wc,we,wf,wd,1729572],[haY,hbn]),([7,63,wc,we,wf,wd,1729584],[hca,ha]),([7,63,wc,we,wf,wd,1733664],[hcp,(1024,2450)]),([7,63,wc,we,wf,wd,wo],[ha,hc]),([7,63,wc,we,wf,wd,was],[ha,hc]),([7,63,wc,we,wf,wd,waI],[ha,hc]),([7,63,wc,we,wf,wd,wbD],[ha,hc]),([7,63,wc,we,wf,wd,wbH],[haY,ha]),([7,63,wc,we,wf,wH,wb],[hh,hk]),([7,63,wc,we,wf,wH,wbj],[hh,hk]),([7,63,wc,we,wf,wH,wx],[hv,hk,haa,h2]),([7,63,wc,we,wf,waU,wb],[hc,ha]),([7,63,wc,we,wf,waU,waK],[hc,ha]),([7,63,wc,we,wf,860694,wb],[hcy,hk]),([7,63,wc,we,wf,wbV,waS],[ha,hc]),([7,63,wc,we,wf,wbi,wv,wb],[hc,hz,hq])]
def t109 : BT := .nd (blockTree b112) [7,63,1986,30852,233736,860688,1721640] (blockTree b113)
def b114 : List Row := [([7,63,wc,we,wf,wD,wv,wx],[(1024,115914),hcd,hcq,hk]),([7,63,wc,we,wf,wD,war,wb],[hbV,hbG,hcy,hce]),([7,63,wc,we,wf,wD,wbW,wb],[(1024,4309),(1024,4434),hcE,hbV,hbG]),([7,63,wc,we,wf,wS,wb],[ha,hc]),([7,63,wc,we,wf,wN,wg,wb],[ha]),([7,63,wc,we,wf,wN,wp,wb],[ha,hcE]),([7,63,wc,we,wf,wa1,wb],[ha,hc]),([7,63,wc,we,wf,wa1,wa9],[ha,hc,han]),([7,63,wc,we,wf,864788,wb],[hc,ha]),([7,63,wc,we,wf,wbz,wb],[ha,hc]),([7,63,wc,we,wf,waY,wb],[ha,hc]),([7,63,wc,we,wf,877076,wb],[hc,ha]),([7,63,wc,we,wf,wah,wb],[ha,hc]),([7,63,wc,we,wf,881168,wb],[ha,hc]),([7,63,wc,we,wf,883220,wb],[hc,ha]),([7,63,wc,we,wf,wg,884735,wb],[ha]),([7,63,wc,we,wf,wg,wL],[ha,hj,hH]),([7,63,wc,we,wf,wg,wb],[ha,hc]),([7,63,wc,we,wf,wg,wb,wQ],[ha,hY,haf,hag]),([7,63,wc,we,wf,wg,waK],[ha,hc]),([7,63,wc,we,wf,wg,waS],[hP,hc]),([7,63,wc,we,wf,wg,waL],[ha,hc])]
def b115 : List Row := [([7,63,wc,we,wf,wg,wa9],[ha,hc,han]),([7,63,wc,we,wf,wg,wo],[ha,hc]),([7,63,wc,we,wf,wg,wbD],[ha,hc]),([7,63,wc,we,wf,waC,wb],[hh,hk]),([7,63,wc,we,wf,wbh,war,wb],[hbV,hh,hce]),([7,63,wc,we,wf,waG,wb],[ha,hc]),([7,63,wc,we,wf,waG,wn],[ha,hc,hcH,hbj]),([7,63,wc,we,wf,995856,wb],[ha,hc]),([7,63,wc,we,wf,1008144,wb],[ha,hc]),([7,63,wc,we,wf,wbP,wb],[ha,hc]),([7,63,wc,we,wf,wY,wo],[ha,hc,hcJ]),([7,63,wc,we,wf,1105391,wb],[ha,hc]),([7,63,wc,we,wf,wI,wb],[ha,hc]),([7,63,wc,we,wf,1220079,wb],[ha,hc]),([7,63,wc,we,wf,1232367,wb],[ha,hc]),([7,63,wc,we,wf,1236335,wb],[ha,hc]),([7,63,wc,we,wf,1236461,wb],[hh,hk]),([7,63,wc,we,wf,wp,wL],[ha,hj,hH]),([7,63,wc,we,wf,wp,wb],[ha,hc]),([7,63,wc,we,wf,wp,wb,wQ],[ha,hY]),([7,63,wc,we,wf,wp,waK],[ha,hc]),([7,63,wc,we,wf,wp,waS],[hP,hc])]
def t110 : BT := .nd (blockTree b114) [7,63,1986,30852,233736,883348,1721396] (blockTree b115)
def t111 : BT := .nd t109 [7,63,1986,30852,233736,860735,862162,1721376] t110
def b116 : List Row := [([7,63,wc,we,wf,wp,wa9],[hcp,(1024,2450)]),([7,63,wc,we,wf,wp,wba],[hbn,ha]),([7,63,wc,we,wf,wp,wo],[ha,hc]),([7,63,wc,we,wf,waP,wb],[ha,hc]),([7,63,wc,we,wf,wb,1754475],[hM,h1,haj]),([7,63,wc,we,wf,wb,waV],[hM,h1]),([7,63,wc,we,wf,wb,1768943],[hM,h1]),([7,63,wc,we,wf,wx,wu,ww],[hW,hbB,hbi,hj,(1024,332136)]),([7,63,wc,we,wav,wk,wd],[haL,ha1]),([7,63,wc,we,wav,wd,wb],[haL,ha1]),([7,63,wc,we,wav,wd,wbj],[hh,hk]),([7,63,wc,we,wav,wd,wx],[hv,ha1,hJ,(1024,99669)]),([7,63,wc,we,wav,wH,wb],[hh,hk]),([7,63,wc,we,wav,wg,wb],[haL,ha1]),([7,63,wc,we,wav,wp,wb],[haL,ha1]),([7,63,wc,we,wbk,wk,wd],[ha,hc]),([7,63,wc,we,wbk,wd,wb],[ha,hc]),([7,63,wc,we,wbk,wd,waK],[hc,ha]),([7,63,wc,we,wbk,waU,wb],[hc,ha]),([7,63,wc,we,wbk,wg,wb],[ha,hc]),([7,63,wc,we,wbk,wp,wb],[ha,hc]),([7,63,wc,we,233742,wd,wb],[haL,ha1]),([7,63,wc,we,wbb,wk,wd],[ha,hc])]
def b117 : List Row := [([7,63,wc,we,wbb,wd,waL],[hc,ha]),([7,63,wc,we,wbb,wg,wb],[ha,hc]),([7,63,wc,we,wbb,wp,wb],[ha,hc]),([7,63,wc,we,233754,wd,wb],[haL,ha1]),([7,63,wc,we,233756,wd,wb],[ha,hc]),([7,63,wc,we,233756,wg,wb],[ha,hc]),([7,63,wc,we,233759,wk,wd],[haL,hc]),([7,63,wc,we,233759,wd,wb],[haL,hc]),([7,63,wc,we,waO,wl,wd,wb],[hc,hb]),([7,63,wc,we,waO,wk,wd],[hb,hc]),([7,63,wc,we,waO,wd,wb],[hb,hc]),([7,63,wc,we,waO,wd,wu],[hb,hZ,hj,hR]),([7,63,wc,we,waO,wbi,wb],[hc,hf,hq]),([7,63,wc,we,waO,wg,wb],[hb,hc]),([7,63,wc,we,waO,wp,wb],[hb,hc]),([7,63,wc,we,233770,wd,wb],[hj,ha1]),([7,63,wc,we,233772,wd,wb],[hA,hc]),([7,63,wc,we,233775,wd,wb],[hj,hc]),([7,63,wc,we,233775,wp,wb],[hj,hc]),([7,63,wc,we,233784,wd,wb],[hb,hc]),([7,63,wc,we,233787,wd,wb],[hj,hc]),([7,63,wc,we,233789,wd,wb],[hA,hk])]
def t112 : BT := .nd (blockTree b116) [7,63,1986,30852,233752,860688,1721376] (blockTree b117)
def b118 : List Row := [([7,63,wc,we,wq,wl,wd,wb],[hh,hj]),([7,63,wc,we,wq,wl,wd,wx],[hai,ha1]),([7,63,wc,we,wq,wl,wg,wb],[hI,hj,hde,hcC]),([7,63,wc,we,wq,wl,wp,wb],[hh,hj]),([7,63,wc,we,wq,wG,wd,wx],[hc,hL]),([7,63,wc,we,wq,wbG,wd,wb],[hj,haL]),([7,63,wc,we,wq,w0,wk],[hj,h1]),([7,63,wc,we,wq,w0,wb],[hj,h1]),([7,63,wc,we,wq,375744,wd],[hv,hc,hf,hbz,hL]),([7,63,wc,we,wq,wk,wd],[hj,hc]),([7,63,wc,we,wq,wk,wg],[hj,hc]),([7,63,wc,we,wq,wk,wp],[hj,hc]),([7,63,wc,we,wq,wam,wd],[hc,hf,hd]),([7,63,wc,we,wq,wbn,wd],[hj,haM]),([7,63,wc,we,wq,w2,wb],[hj,hc]),([7,63,wc,we,wq,wd,wv,wx],[hQ,haa,hc,hb4,(1024,17994)]),([7,63,wc,we,wq,wd,wN,wb],[hX,hc]),([7,63,wc,we,wq,wd,1030106,wb],[ha1]),([7,63,wc,we,wq,wd,wL],[hj,haM]),([7,63,wc,we,wq,wd,1721344],[hc,hf,hd]),([7,63,wc,we,wq,wd,wb],[hj,hc]),([7,63,wc,we,wq,wd,wb,waj],[hh])]
def b119 : List Row := [([7,63,wc,we,wq,wd,wbj],[hA,hbq]),([7,63,wc,we,wq,wd,waK],[hj,hc]),([7,63,wc,we,wq,wd,waS],[(1024,115970),hc]),([7,63,wc,we,wq,wd,waL],[hj,hc]),([7,63,wc,we,wq,wd,wx],[hv,hc,hf,hL]),([7,63,wc,we,wq,wd,wx,wi],[hbz,hL,hk]),([7,63,wc,we,wq,wd,1721504],[hj,hc]),([7,63,wc,we,wq,wd,1721632],[hA,ha3]),([7,63,wc,we,wq,wd,1721888],[hj,hc]),([7,63,wc,we,wq,wd,wu,wn],[hb,hA]),([7,63,wc,we,wq,wd,wa9],[hdd,hj,han]),([7,63,wc,we,wq,wd,wba],[hj,hc]),([7,63,wc,we,wq,wd,wo],[hj,hc]),([7,63,wc,we,wq,wd,waI],[hj,hc]),([7,63,wc,we,wq,wH,wb],[hA,hk]),([7,63,wc,we,wq,waU,wb],[ho,hj,hc]),([7,63,wc,we,wq,wbi,wb],[hc,hT]),([7,63,wc,we,wq,wD,wv,wb],[hbG,haa,hA,hce]),([7,63,wc,we,wq,860816,wb],[hj,hc]),([7,63,wc,we,wq,wa1,wb],[hj,hc]),([7,63,wc,we,wq,864788,wb],[hj,hc]),([7,63,wc,we,wq,waY,wb],[hj,hc])]
def t113 : BT := .nd (blockTree b118) [7,63,1986,30852,233791,860688,1721376,2095104] (blockTree b119)
def t114 : BT := .nd t112 [7,63,1986,30852,233791,235466,375775,860688] t113
def t115 : BT := .nd t111 [7,63,1986,30852,233736,1236463,1721392] t114
def b120 : List Row := [([7,63,wc,we,wq,wg,wx],[hv,ho,hF,hc,hf,hL]),([7,63,wc,we,wq,waG,wb],[hc,hf,hE,he]),([7,63,wc,we,wq,991792,wb],[hj,hT]),([7,63,wc,we,wq,wI,wb],[hj,hc]),([7,63,wc,we,wq,wp,wb],[hj,hc]),([7,63,wc,we,wq,wp,wx],[hv,hc,hf,hL]),([7,63,wc,we,wq,waP,wb],[hj,hc]),([7,63,wc,we,wq,wb,waV],[hj,h1]),([7,63,wc,we,wbL,wd,wb],[ha,hc]),([7,63,wc,we,233919,wd,wb],[hj,hc]),([7,63,wc,we,234264,wd,wb],[ha,hc]),([7,63,wc,we,234303,wd,wb],[hj,hc]),([7,63,wc,we,234792,wd,wb],[hb,hd]),([7,63,wc,we,234815,wd,wb],[hj,hd]),([7,63,wc,we,wG,ws,wd,wb],[ha,hb]),([7,63,wc,we,wG,wk,wd],[hb,hd]),([7,63,wc,we,wG,wd,wN,wb],[hb,hA,hM]),([7,63,wc,we,wG,wd,wY,wb],[hh,hb]),([7,63,wc,we,wG,wd,wb],[hb,hd]),([7,63,wc,we,wG,wd,wb,wt],[hb,ha,hA]),([7,63,wc,we,wG,wd,wb,wQ],[ha,hbF]),([7,63,wc,we,wG,wg,wb],[hb,hd]),([7,63,wc,we,wG,wp,wb],[hb,hd])]
def b121 : List Row := [([7,63,wc,we,235983,wd,wb],[ha,hc]),([7,63,wc,we,wbv,wk,wd],[ha,hc]),([7,63,wc,we,wbv,wd,wb],[ha,hc]),([7,63,wc,we,wbv,wd,wba],[ha,hc]),([7,63,wc,we,wbv,wg,wb],[ha,hc]),([7,63,wc,we,wbv,wp,wb],[ha,hc]),([7,63,wc,we,241932,wd,wb],[hD,ha]),([7,63,wc,we,241944,wd,wb],[ha,hc]),([7,63,wc,we,241983,wd,wb],[hj,hc]),([7,63,wc,we,244108,wk,wd],[hD,ha]),([7,63,wc,we,244108,wd,wb],[ha,hc]),([7,63,wc,we,wbl,wk,wd],[ha,hc]),([7,63,wc,we,wbl,wd,wb],[ha,hc]),([7,63,wc,we,wbl,waY,wb],[ha,hc]),([7,63,wc,we,wbl,wg,wb],[ha,hc]),([7,63,wc,we,wbl,wp,wb],[ha,hc]),([7,63,wc,we,250124,wd,wb],[ha,hc]),([7,63,wc,we,250152,wd,wb],[hb,hc]),([7,63,wc,we,250175,wd,wb],[hj,hc]),([7,63,wc,we,252300,wd,wb],[ha,hc]),([7,63,wc,we,252300,wp,wb],[ha,hc]),([7,63,wc,we,258312,wd,wb],[ha,hc])]
def t116 : BT := .nd (blockTree b120) [7,63,1986,30852,235519,1721376,2057776] (blockTree b121)
def b122 : List Row := [([7,63,wc,we,260236,wd,wb],[hD,ha]),([7,63,wc,we,260364,wd,wb],[ha,hc]),([7,63,wc,we,ws,w0,wk],[hD,hM,he]),([7,63,wc,we,ws,w0,wb],[hD,hM]),([7,63,wc,we,ws,wk,wd],[hD,ha]),([7,63,wc,we,ws,wk,wg],[ha,hc]),([7,63,wc,we,ws,wk,wp],[hD,ha]),([7,63,wc,we,ws,wam,wd],[hD,hc]),([7,63,wc,we,ws,w2,wb],[ha,hc]),([7,63,wc,we,ws,wd,wL],[hD,ha]),([7,63,wc,we,ws,wd,wb],[hD,ha]),([7,63,wc,we,ws,wd,waK],[hc,ha,hcK]),([7,63,wc,we,ws,wd,waS],[hbU,hP]),([7,63,wc,we,ws,wd,1721388],[hP,hc]),([7,63,wc,we,ws,wd,waL],[hD,ha]),([7,63,wc,we,ws,wd,wba],[ha,hc]),([7,63,wc,we,ws,wd,wo],[ha,hc]),([7,63,wc,we,ws,wd,wbH],[hD,ha]),([7,63,wc,we,ws,wH,wb],[hD,hh]),([7,63,wc,we,ws,waU,wb],[hbU,ha]),([7,63,wc,we,ws,wa1,wb],[(1024,409699),ha]),([7,63,wc,we,ws,waY,wb],[hD,ha])]
def b123 : List Row := [([7,63,wc,we,ws,waG,wb],[hD,ha]),([7,63,wc,we,ws,1008144,wb],[hD,ha]),([7,63,wc,we,ws,wI,wb],[ha,hc]),([7,63,wc,we,ws,wp,wb],[hD,ha]),([7,63,wc,we,ws,waP,wb],[ha,hc]),([7,63,wc,we,ws,wb,waV],[hD,hM]),([7,63,wc,we,260494,wd,wb],[hD,haL]),([7,63,wc,we,260508,wd,wb],[hD,ha]),([7,63,wc,we,260524,wd,wb],[hp,hc]),([7,63,wc,we,wa8,wk,wd],[hj,hc]),([7,63,wc,we,wa8,wd,wb],[hj,hc]),([7,63,wc,we,wa8,wd,wx],[hc,h9]),([7,63,wc,we,wa8,wg,wb],[hj,hc]),([7,63,wc,we,wa8,wp,wb],[hj,hc]),([7,63,wc,we,262143,wd,wb],[hb,hd]),([7,63,wc,we,262739,wd,wb],[hb,hd]),([7,63,wc,we,270864,wd,wb],[hb,hd,hg]),([7,63,wc,we,272405,wd,wb],[hb,hq]),([7,63,wc,we,waH,wk,wd],[hb,hd]),([7,63,wc,we,waH,wd,wb],[hb,hd,hg]),([7,63,wc,we,waH,wd,wx],[hd,hm,hai,(1024,606530),he]),([7,63,wc,we,waH,wd,wbd],[hb,hd])]
def t117 : BT := .nd (blockTree b122) [7,63,1986,30852,260492,883348,1721376] (blockTree b123)
def t118 : BT := .nd t116 [7,63,1986,30852,260108,860688,1721376] t117
def b124 : List Row := [([7,63,wc,we,waH,wg,wb],[hb,hd]),([7,63,wc,we,waH,wp,wb],[hb,hd]),([7,63,wc,we,waH,wb,ww],[hb,hd,hg]),([7,63,wc,we,waH,wn,ww],[hap,has,hg]),([7,63,wc,we,waH,ww],[(1024,180805),has,hca,hg]),([7,63,wc,we,273151,wd,wb],[hd,hm,hb7,he]),([7,63,wc,we,293591,wd,wb],[hb,hd]),([7,63,wc,we,wal,wd],[hi,hx,hb,hr]),([7,63,wc,we,wal,wd,wb],[hb,hd,hG,hg]),([7,63,wc,we,wal,wd,wo],[hb,hd,hG,hg]),([7,63,wc,we,w0,wk,wn],[hb,hd]),([7,63,wc,we,w0,wk,wt],[hM,h1]),([7,63,wc,we,w0,wb,wn],[hb,hd,hg]),([7,63,wc,we,w0,wb,wt],[hM,h1]),([7,63,wc,we,374813,wd,wn],[hb,hZ,hj,hR,ha3]),([7,63,wc,we,wk,waM,wd],[hw,hb,hd]),([7,63,wc,we,wk,wbe,wd],[ha,hc]),([7,63,wc,we,wk,wa7,wd],[hb,hd]),([7,63,wc,we,wk,wd,waz],[hb,hd]),([7,63,wc,we,wk,wd,wo],[hb,hd]),([7,63,wc,we,wk,wd,wn],[hb,hd]),([7,63,wc,we,wk,wd,wa5],[hj,hd])]
def b125 : List Row := [([7,63,wc,we,wk,wd,waX],[ha,hc]),([7,63,wc,we,wk,wd,waj],[hh,hq]),([7,63,wc,we,wk,wd,wt],[ha,hc]),([7,63,wc,we,wk,wd,wbs],[ha,hc]),([7,63,wc,we,wk,wd,waD],[ha,hc]),([7,63,wc,we,wk,wd,wbd],[hb,hd]),([7,63,wc,we,wk,wd,way],[hb,hd]),([7,63,wc,we,wk,wg,wn],[hb,hd]),([7,63,wc,we,wk,wg,wt],[ha,hc]),([7,63,wc,we,wk,wp,waz],[hb,hd]),([7,63,wc,we,wk,wp,wn],[hb,hd,hg]),([7,63,wc,we,wk,wp,wt],[ha,hc]),([7,63,wc,we,wk,wn,ww],[hb,hd,hg]),([7,63,wc,we,wam,wd,wn],[hd,hm,hq]),([7,63,wc,we,wam,wd,wt],[hc,hf]),([7,63,wc,we,waR,wd,wo],[hl,hb,hd]),([7,63,wc,we,waM,wd,wb],[hl,hb,hd]),([7,63,wc,we,waM,wd,wo],[hl,hb,hd]),([7,63,wc,we,waM,wg,wb],[hl,hb,hd]),([7,63,wc,we,waM,wp,wb],[hl,hb,hd]),([7,63,wc,we,589840,wd,wb],[hl,hb,hd]),([7,63,wc,we,589864,wd,wb],[hl,hx,hd,hm])]
def t119 : BT := .nd (blockTree b124) [7,63,1986,30852,375775,860688,1834412] (blockTree b125)
def b126 : List Row := [([7,63,wc,we,598016,wd,wb],[h9,hb,ha6,hbp]),([7,63,wc,we,610304,wd,wb],[hb,hd]),([7,63,wc,we,610304,wg,wb],[hb,hd]),([7,63,wc,we,620676,wd,wb],[hb,hd]),([7,63,wc,we,wbe,wd,wb],[ha,hc]),([7,63,wc,we,wbe,wg,wb],[ha,hc]),([7,63,wc,we,wbe,wp,wb],[ha,hc]),([7,63,wc,we,758040,wd,wb],[ha,hc]),([7,63,wc,we,758056,wd,wb],[hb,hc]),([7,63,wc,we,758079,wd,wb],[hj,hc]),([7,63,wc,we,766216,wd,wb],[ha,hc]),([7,63,wc,we,774408,wd,wb],[ha,hc]),([7,63,wc,we,774408,wg,wb],[ha,hc]),([7,63,wc,we,784780,wd,wb],[hD,ha]),([7,63,wc,we,786960,wd,wb],[h9,hb]),([7,63,wc,we,794640,wd,wb],[hd,hb]),([7,63,wc,we,wa7,wd,wb],[hb,hd]),([7,63,wc,we,wa7,wg,wb],[hb,hd]),([7,63,wc,we,wa7,wp,wb],[hb,hd]),([7,63,wc,we,wa7,wb,way],[hb,hd]),([7,63,wc,we,wa7,wb,ww],[haZ,hd]),([7,63,wc,we,795191,wd,wb],[hx,hd,hm,hcD,hN,(1024,606402)])]
def b127 : List Row := [([7,63,wc,we,wbo,wd,wb],[hb,hd]),([7,63,wc,we,wbo,wg,wb],[hb,hd]),([7,63,wc,we,wbp,wd,wb],[hb,hd]),([7,63,wc,we,w2,wb,wn],[hb,hd,hg]),([7,63,wc,we,w2,wb,wt],[ha,hc]),([7,63,wc,we,wd,wd,wo],[hb,hd]),([7,63,wc,we,wd,wD,wu,wn],[hb,hZ,hbi,hj,(1024,279557)]),([7,63,wc,we,wd,wD,wo],[hv,hr,hm,hN,he]),([7,63,wc,we,wd,wD,was],[hv,hr,hm,(1024,214114),he]),([7,63,wc,we,wd,wN,wb,wn],[hb,hZ,hbi,hav]),([7,63,wc,we,wd,wN,wb,wt],[ha,hb2]),([7,63,wc,we,wd,wg,wo],[hb,hd]),([7,63,wc,we,wd,900063,wn],[hb,hd]),([7,63,wc,we,wd,wY,wo],[ha,hc]),([7,63,wc,we,wd,1197088,wn],[hb,hd,hg]),([7,63,wc,we,wd,wp,wo],[hb,hd]),([7,63,wc,we,wd,wbq,wb],[hb,hd]),([7,63,wc,we,wd,1299752,wb],[hb,hd]),([7,63,wc,we,wd,1300781,wb],[hp,hcn,hcE,hL,hR]),([7,63,wc,we,wd,waz,wb],[hb,hd]),([7,63,wc,we,wd,1302015,wb],[hb,hd]),([7,63,wc,we,wd,1310191,wb],[h9,hb])]
def t120 : BT := .nd (blockTree b126) [7,63,1986,30852,795199,860688,1721376] (blockTree b127)
def t121 : BT := .nd t119 [7,63,1986,30852,589887,860688,1721376] t120
def t122 : BT := .nd t118 [7,63,1986,30852,273111,860688,2057776] t121
def t123 : BT := .nd t115 [7,63,1986,30852,233791,883348,1721376] t122
def t124 : BT := .nd t108 [7,63,1986,30852,233736,860688,1720383] t123
def t125 : BT := .nd t93 [7,63,1986,2047,860688,883348,1721376,1863415] t124
def t126 : BT := .nd t62 [6,63,67522,883348,883391,1721376] t125
def b128 : List Row := [([7,63,wc,we,wd,1507327,wb],[hb,hd]),([7,63,wc,we,wd,wL,1823016],[hb,hj,hR,hg]),([7,63,wc,we,wd,wL,wn],[hb,hj,hR,hg]),([7,63,wc,we,wd,wL,wt],[ha,hH]),([7,63,wc,we,wd,wb,wo],[hb,hd,hG,hg]),([7,63,wc,we,wd,wb,was],[hb,hd,hG,hg]),([7,63,wc,we,wd,wb,waI],[hd,hb,hG]),([7,63,wc,we,wd,wb,wby],[hv,haR,hd,hm,ha4,he]),([7,63,wc,we,wd,wb,wbD],[hb,hd,hg]),([7,63,wc,we,wd,wb,wbH],[hb,hd]),([7,63,wc,we,wd,wb,wb7],[hp,hd]),([7,63,wc,we,wd,wb,1803560],[hb,hd]),([7,63,wc,we,wd,wb,1807656],[hb,hd]),([7,63,wc,we,wd,wb,1819944],[hb,hd,hG,hg]),([7,63,wc,we,wd,wb,1822760],[hb,hai,hA,hR,he]),([7,63,wc,we,wd,wb,1823016],[hb,hai,hj,hR]),([7,63,wc,we,wd,wb,1823784],[hb,hd,hg]),([7,63,wc,we,wd,wb,wn],[hb,hd,hg]),([7,63,wc,we,wd,wb,wn,wQ],[hZ,hW,hav,hao]),([7,63,wc,we,wd,wb,1824042],[hj,hq,hg]),([7,63,wc,we,wd,wb,1824044],[hA,hd,hg]),([7,63,wc,we,wd,wb,1824056],[hb,hd]),([7,63,wc,we,wd,wb,wa5],[hj,hd])]
def b129 : List Row := [([7,63,wc,we,wd,wb,1826287],[hb,hd,hg]),([7,63,wc,we,wd,wb,1832232],[hb,hd]),([7,63,wc,we,wd,wb,w3],[hp,hd]),([7,63,wc,we,wd,wb,1834431],[hj,hd]),([7,63,wc,we,wd,wb,1835057],[hI,hq]),([7,63,wc,we,wd,wb,waX],[ha,hc]),([7,63,wc,we,wd,wb,1836671],[ha,hc]),([7,63,wc,we,wd,wb,1847031],[ha,hc]),([7,63,wc,we,wd,wb,1855223],[ha,hc]),([7,63,wc,we,wd,wb,1861168],[hI,hc,hG]),([7,63,wc,we,wd,wb,1861632],[hb,hd]),([7,63,wc,we,wd,wb,waj],[hh,hq]),([7,63,wc,we,wd,wb,1861695],[hh,hd]),([7,63,wc,we,wd,wb,1862391],[ha,hd]),([7,63,wc,we,wd,wb,1862903],[ha,hc]),([7,63,wc,we,wd,wb,1863287],[ha,hc]),([7,63,wc,we,wd,wb,1863413],[hh,ha1]),([7,63,wc,we,wd,wb,wt],[ha,hc]),([7,63,wc,we,wd,wb,wt,wQ],[hb,hY]),([7,63,wc,we,wd,wb,wbs],[ha,hc]),([7,63,wc,we,wd,wb,1863679],[ha,hc]),([7,63,wc,we,wd,wb,1865909],[hI,hq])]
def t127 : BT := .nd (blockTree b128) [7,63,1986,30852,860688,1721376,1824767] (blockTree b129)
def b130 : List Row := [([7,63,wc,we,wd,wb,1867519],[ha,hc]),([7,63,wc,we,wd,wb,1900543],[ha,hc]),([7,63,wc,we,wd,wb,1984115],[hb,hd,hG]),([7,63,wc,we,wd,wb,1992240],[haZ,hd,hG]),([7,63,wc,we,wd,wb,1993781],[hp,hq]),([7,63,wc,we,wd,wb,wbd],[hb,hd]),([7,63,wc,we,wd,wb,1994495],[hb,hd]),([7,63,wc,we,wd,wb,1998583],[hb,hd]),([7,63,wc,we,wd,wb,2000763],[hb,hd]),([7,63,wc,we,wd,wb,2023423],[hb,hd]),([7,63,wc,we,wd,wb,2027519],[hb,hd]),([7,63,wc,we,wd,wb,w8],[hp,hL,hR,he]),([7,63,wc,we,wd,wb,2031103],[hb,hd]),([7,63,wc,we,wd,wb,2031359],[hb,hd]),([7,63,wc,we,wd,wb,way],[hb,hd]),([7,63,wc,we,wd,wbj,wn],[hp,hr,hg]),([7,63,wc,we,wd,waK,wn],[hd,hb,hg]),([7,63,wc,we,wd,waK,1824044],[hb,hd,hg]),([7,63,wc,we,wd,waK,wt],[ha,hc]),([7,63,wc,we,wd,waS,wn],[hP,hd,hg]),([7,63,wc,we,wd,waS,wt],[ha,hc]),([7,63,wc,we,wd,waL,wn],[hd,hb,hg])]
def b131 : List Row := [([7,63,wc,we,wd,waL,wt],[ha,hc]),([7,63,wc,we,wd,wx,wu,wn],[hb,ha4,hr,hZ]),([7,63,wc,we,wd,wx,wo],[hd,hm,ha4,hp,hav,he]),([7,63,wc,we,wd,wx,wn],[hd,hm,hai,hav]),([7,63,wc,we,wd,wx,wn,wbN],[hr,haa]),([7,63,wc,we,wd,wx,wn,wi],[hP,hai,hav]),([7,63,wc,we,wd,wx,w3],[hd,hD]),([7,63,wc,we,wd,wx,1863360],[hv,hc,hf,hL]),([7,63,wc,we,wd,wy,wn],[hP,ha3]),([7,63,wc,we,wd,wa9,wt],[(1024,606607),ha,han]),([7,63,wc,we,wd,wba,wn],[hb,hd,hg]),([7,63,wc,we,wd,wba,1832232],[(1024,445443),hb]),([7,63,wc,we,wd,wba,wt],[(1024,445443),(1024,2484)]),([7,63,wc,we,wd,wE,wo],[hb,hd,hG,hg]),([7,63,wc,we,wd,wo],[hi,hb,hr,he,hG,hg]),([7,63,wc,we,wd,wo,wo],[hb,hd,hG,hg]),([7,63,wc,we,wd,wo,wby],[hv,haR,hd,hm,ha4,hp,he]),([7,63,wc,we,wd,wo,wb7],[hb,hd,hG,hg]),([7,63,wc,we,wd,wo,wn],[hb,hd,hg]),([7,63,wc,we,wd,wo,wt],[hbk,ha,hc]),([7,63,wc,we,wd,wo,way],[hb,hd]),([7,63,wc,we,wd,wo,ww],[hb,hd,hG,hg])]
def t128 : BT := .nd (blockTree b130) [7,63,1986,30852,860688,1721392,1824056] (blockTree b131)
def t129 : BT := .nd t127 [7,63,1986,30852,860688,1721376,1867511] t128
def b132 : List Row := [([7,63,wc,we,wd,wo,wi],[hp,hL,hR,hr,he]),([7,63,wc,we,wd,was],[hi,(18,0),hP,hr,he,hG,hg]),([7,63,wc,we,wd,waI],[hi,(18,0),hy,hb,hr,he,hG]),([7,63,wc,we,wd,wby],[hL,hr,he]),([7,63,wc,we,wd,wbH],[hi,hb,hr,haY,he]),([7,63,wc,we,wd,wn,wbd],[hb,hd]),([7,63,wc,we,wd,wn,ww],[hb,hd,hg]),([7,63,wc,we,wd,wn,2057791],[(1024,116293),hd]),([7,63,wc,we,wd,wa5,ww],[hj,hd]),([7,63,wc,we,wd,w3,ww],[hD,hb]),([7,63,wc,we,wH,wb,wn],[hp,hr,hg]),([7,63,wc,we,wH,wb,wt],[hh,hk]),([7,63,wc,we,waU,wb,wn],[hd,hb,hg]),([7,63,wc,we,waU,wb,wt],[hc,ha]),([7,63,wc,we,wbi,wb,wn],[hM,hd,hg]),([7,63,wc,we,wD,wv,wb,wn],[hbG,haZ,hcq,hbi]),([7,63,wc,we,wD,wv,wb,wt],[(1024,16965),hbV,hh,hcD,hce]),([7,63,wc,we,wa1,wb,wn],[hb,hd]),([7,63,wc,we,wa1,wb,wt],[ha,hc]),([7,63,wc,we,waY,wb,wn],[hb,hd,hg]),([7,63,wc,we,waY,wb,wt],[ha,hc]),([7,63,wc,we,wah,wb,wt],[ha,hc]),([7,63,wc,we,881168,wb,wn],[hb,hd])]
def b133 : List Row := [([7,63,wc,we,wg,waz,wb],[hb,hd]),([7,63,wc,we,wg,wb,wo],[hb,hd,hg]),([7,63,wc,we,wg,wb,wbD],[hb,hd]),([7,63,wc,we,wg,wb,wn],[hb,hd]),([7,63,wc,we,wg,wb,wa5],[hj,hd]),([7,63,wc,we,wg,wb,w3],[hp,hd]),([7,63,wc,we,wg,wb,waX],[ha,hc]),([7,63,wc,we,wg,wb,waj],[hh,hq]),([7,63,wc,we,wg,wb,wt],[ha,hc]),([7,63,wc,we,wg,wb,wbs],[ha,hc]),([7,63,wc,we,wg,wb,waD],[ha,hc]),([7,63,wc,we,wg,wb,wbd],[hb,hd]),([7,63,wc,we,wg,wb,2027519],[hb,hd]),([7,63,wc,we,wg,wb,way],[hb,hd]),([7,63,wc,we,wg,wx,wn],[ho,hF,hd,hm,hai,hav]),([7,63,wc,we,wg,wo],[hi,hF,(86,0),hb,hr,he,hg]),([7,63,wc,we,wg,wn,ww],[hb,hd,hg]),([7,63,wc,we,waG,wb,wn],[ha,hc,hg]),([7,63,wc,we,waG,wb,wt],[ha,hc]),([7,63,wc,we,wY,wn,ww],[ha,hc]),([7,63,wc,we,1197088,wp,wn],[hb,hd]),([7,63,wc,we,wI,wbq,wb],[hb,hd])]
def t130 : BT := .nd (blockTree b132) [7,63,1986,30852,883348,1283435,1721376] (blockTree b133)
def b134 : List Row := [([7,63,wc,we,wI,wb,wt],[ha,hc]),([7,63,wc,we,wp,1299752,wb],[hb,hd]),([7,63,wc,we,wp,waz,wb],[hb,hd]),([7,63,wc,we,wp,1302015,wb],[hb,hd]),([7,63,wc,we,wp,1310191,wb],[hb,hd]),([7,63,wc,we,wp,wb,wo],[hb,hd,hG]),([7,63,wc,we,wp,wb,wn],[hb,hd]),([7,63,wc,we,wp,wb,wa5],[hj,hd]),([7,63,wc,we,wp,wb,1826287],[hb,hd]),([7,63,wc,we,wp,wb,w3],[hp,hd]),([7,63,wc,we,wp,wb,waX],[ha,hc]),([7,63,wc,we,wp,wb,waj],[hh,hq]),([7,63,wc,we,wp,wb,wt],[ha,hc]),([7,63,wc,we,wp,wb,wbs],[ha,hc]),([7,63,wc,we,wp,wb,waD],[ha,hc]),([7,63,wc,we,wp,wb,wbd],[hb,hd]),([7,63,wc,we,wp,wb,way],[hb,hd]),([7,63,wc,we,wp,wx,wn],[hd,hm,hai,hav]),([7,63,wc,we,wp,wo],[hi,hb,hr,he,hG]),([7,63,wc,we,wp,wn,ww],[hb,hd,hg]),([7,63,wc,we,1236479,waz,wb],[hb,hcE]),([7,63,wc,we,waP,waz,wb],[hb,hd])]
def b135 : List Row := [([7,63,wc,we,waP,wb,wn],[hb,hd]),([7,63,wc,we,waP,wb,wt],[ha,hc]),([7,63,wc,we,waz,wb,waV],[hb,hd]),([7,63,wc,we,waz,wb,ww],[hb,hd,hg]),([7,63,wc,we,wb,waV,wn],[hb,hd]),([7,63,wc,we,wb,waV,1826287],[hb,hd]),([7,63,wc,we,wb,waV,wt],[hM,h1]),([7,63,wc,we,wb,wo,ww],[hb,hd,hg]),([7,63,wc,we,wb,wn,ww],[hb,hd,hg]),([7,63,wc,we,wb,wn,waB],[hb,hd]),([7,63,wc,we,wb,wa5,ww],[hj,hd,hcV]),([7,63,wc,we,wb,w3,ww],[hp,hd]),([7,63,wc,we,wb,w3,waB],[hp,hd]),([7,63,wc,we,wx,wn,ww],[hd,hbi,hg]),([7,63,wc,we,wE,wn,ww],[hb,hd,hg]),([7,63,wc,we,wo,wn,ww],[hap,has,hg]),([7,63,wc,we,wo,ww],[hbi,has,hap,hg]),([7,63,wc,we,wn,wn,ww],[hap,has,hg]),([7,63,wc,we,wn,wa5,ww],[hv,has,(1024,1361),hW,(1024,180482),hg]),([7,63,wc,we,wn,w3,ww],[hap,has,hg]),([7,63,wc,we,wn,ww],[hbi,has,hap,hg]),([7,63,wc,wJ,wm,wd,wb],[hl,hp,hr])]
def t131 : BT := .nd (blockTree b134) [7,63,1986,30852,1244655,1310191,1721376] (blockTree b135)
def t132 : BT := .nd t130 [7,63,1986,30852,1213803,1721376,1824040] t131
def t133 : BT := .nd t129 [7,63,1986,30852,860688,1786912,2066299] t132
def b136 : List Row := [([7,63,wc,wJ,wf,wd,wb],[hh,hk]),([7,63,wc,wJ,wf,wd,wbj],[hh,hk]),([7,63,wc,wJ,wf,wd,wx],[hv,hk,haa,h2]),([7,63,wc,wJ,wf,wH,wb],[hh,hk]),([7,63,wc,wJ,wf,wg,wb],[hh,hk]),([7,63,wc,wJ,wf,waC,wb],[hh,hk]),([7,63,wc,wJ,wf,wp,wb],[hh,hk]),([7,63,wc,wJ,wav,wd,wb],[hh,hk]),([7,63,wc,wJ,wq,wd,wb],[hA,hk]),([7,63,wc,wJ,ws,wd,wb],[hD,hh]),([7,63,wc,wJ,260494,wd,wb],[hD,hh]),([7,63,wc,wJ,wd,wb,wn],[hp,hr,hg]),([7,63,wc,wJ,wd,wb,wt],[hh,hk]),([7,63,wc,wbm,wf,wk,wd],[ha,hat]),([7,63,wc,wbm,wf,wd,wb],[ha,hat]),([7,63,wc,wbm,wf,wd,waS],[ha,hc]),([7,63,wc,wbm,wf,wbV,wb],[ha,hc]),([7,63,wc,wbm,wf,wg,wb],[ha,hc]),([7,63,wc,wbm,wf,883356,wb],[ha,hat]),([7,63,wc,wbm,wf,wp,wb],[ha,hat]),([7,63,wc,wbm,wl,wd,wb],[hat,ha]),([7,63,wc,wbm,wd,wb,wn],[hat,hb,hg]),([7,63,wc,wbm,wd,wb,wt],[ha,hc])]
def b137 : List Row := [([7,63,wc,30862,wl,wd,wb],[hat,hh]),([7,63,wc,waQ,wm,wd,wb],[hl,hd,hb]),([7,63,wc,waQ,wf,wk,wd],[hc,ha]),([7,63,wc,waQ,wf,wd,wb],[hc,ha]),([7,63,wc,waQ,wf,wd,waL],[hc,ha]),([7,63,wc,waQ,wf,wD,wb],[hbw,hc]),([7,63,wc,waQ,wf,wg,wb],[hc,ha]),([7,63,wc,waQ,wf,wp,wb],[ha,hc]),([7,63,wc,waQ,wbb,wd,wb],[hc,ha]),([7,63,wc,waQ,wq,wd,wb],[hj,hc]),([7,63,wc,waQ,wl,wd,wb],[hq,ha]),([7,63,wc,waQ,ws,wd,wb],[hD,ha]),([7,63,wc,waQ,260508,wd,wb],[hD,ha]),([7,63,wc,waQ,wd,wb,wn],[hd,hb,hS]),([7,63,wc,waQ,wd,wb,wt],[hc,ha]),([7,63,wc,30870,wf,wd,wb],[hk,hh]),([7,63,wc,30876,wf,wd,wb],[ha,hat]),([7,63,wc,wbc,wF,wf,wd,wb],[hc,hT,hq]),([7,63,wc,wbc,wf,wbi,wb],[hc,hf,hq]),([7,63,wc,wbc,wf,wg,wb],[hF,hc,hf,hq]),([7,63,wc,wbc,waO,wd,wb],[hc,hf,hq]),([7,63,wc,wbc,wq,wd,wb],[hc,hz])]
def t134 : BT := .nd (blockTree b136) [7,63,1986,30862,233736,860688,1721376] (blockTree b137)
def b138 : List Row := [([7,63,wc,wbc,wd,wb,wn],[hn,hd,hS]),([7,63,wc,30892,wd,wb,wn],[hat,hn,hS]),([7,63,wc,wz,wF,wm,wd,wb],[hw,hbY,hp,hbA,h9,hco]),([7,63,wc,wz,wF,wf,wk,wd],[hh]),([7,63,wc,wz,wF,wf,wd,wb],[hbH,hh,hbW]),([7,63,wc,wz,wF,wf,wd,wx],[(1024,115912),hcd,hk]),([7,63,wc,wz,wF,wf,wg,wb],[hh,hJ,hj,hE,hq,hc]),([7,63,wc,wz,wF,wf,wp,wb],[hbH,hh,hbW]),([7,63,wc,wz,wF,wq,wd,wb],[(1024,181448),hA,hbW]),([7,63,wc,wz,wF,ws,wd,wb],[hI,(1024,20744),(1024,217187)]),([7,63,wc,wz,wF,wa8,wd,wb],[hp,(1024,17672),hbW]),([7,63,wc,wz,wF,wd,wb,wn],[(1024,115912),hW,hp,(1024,279555)]),([7,63,wc,wz,wF,wd,wb,wt],[hbH,hh,hbW]),([7,63,wc,wz,wM,wf,wg,wb],[hX,hd,hc]),([7,63,wc,wz,wm,wg,wb],[hv,hl,hbN,hm,hN,he]),([7,63,wc,wz,wV,wg,wb],[hd,hm,hN,hag,he]),([7,63,wc,wz,wO,wd,wb],[hd,hm,hN,hc1,hco,he]),([7,63,wc,wz,wf,wl,wg,wb],[hac,hJ,ha,hq,hag,hcC]),([7,63,wc,wz,wf,wbG,wd,wb],[hbH,hat]),([7,63,wc,wz,wf,wk,wg],[hc,hf,hq,hag]),([7,63,wc,wz,wf,wd,war,wb],[hbH,hh,hbW]),([7,63,wc,wz,wf,wd,wb,2064441],[(1024,2261),hbH])]
def b139 : List Row := [([7,63,wc,wz,wf,wv,wg,wb],[hq,hJ,ha,hE,hc]),([7,63,wc,wz,wf,wg,war,wb],[hk,hJ,hE,hag]),([7,63,wc,wz,wf,wg,wb],[hc,hf,hE,hq,hag,he]),([7,63,wc,wz,wf,wg,wb,wu],[hc,hbq,hq,hbT]),([7,63,wc,wz,wf,wg,wb,wi],[hac,hJ,hB,haF,hag]),([7,63,wc,wz,wf,wg,wx],[hl,hc,hf,hq,hk,(1024,409922),he]),([7,63,wc,wz,wf,wg,wu],[hF,hE,haF,hag,he]),([7,63,wc,wz,wf,wI,wb],[hc,hf,hE,hq,hag,he]),([7,63,wc,wz,wq,wg,wb],[hQ,hc,hf,hE,hd,hcC]),([7,63,wc,wz,wl,ws,wd,wb],[hh,(1024,20744)]),([7,63,wc,wz,wl,wg,wb],[hF,hq,hB,hag,had]),([7,63,wc,wz,ws,wg,wb],[hc,hf,hE,hq,(1024,377026),he]),([7,63,wc,wz,wa8,wg,wb],[hQ,hc,hf,hE,hd,(1024,377090)]),([7,63,wc,wz,wg,wb,wn],[hw,hd,hm,hq,hag]),([7,63,wc,wz,wg,wb,wt],[hc,hf,hE,hag,he]),([7,63,wc,31116,wf,wd,wb],[ha,hat]),([7,63,wc,31380,wf,wd,wb],[ha,hc]),([7,63,wc,wM,wf,ws,wd,wb],[ha]),([7,63,wc,wM,wf,wd,wg,wb],[ha]),([7,63,wc,wM,wf,wd,wb,wr],[h8,ha]),([7,63,wc,wM,wf,wg,wb],[hi,hy,hx,hab,hU,ha,hz]),([7,63,wc,39375,wf,wg,wb],[ha,hc])]
def t135 : BT := .nd (blockTree b138) [7,63,1986,30911,233736,860692,1721376] (blockTree b139)
def t136 : BT := .nd t134 [7,63,1986,30884,260492,860688,1721376] t135
def b140 : List Row := [([7,63,wc,wm,wm,wg,wb],[ho,hb,hd]),([7,63,wc,wm,wA,wg,wb],[hv,ho,(76,0),hl,hr,hm,hN,he]),([7,63,wc,wm,wV,wg,wb],[ho,hb,hd]),([7,63,wc,wm,wO,wk,wd],[ho,hb,hd]),([7,63,wc,wm,wO,wd,wb],[ho,hb,hd]),([7,63,wc,wm,wO,wd,wo],[ho,hb,hd]),([7,63,wc,wm,wO,wg,wb],[ho,hb,hd]),([7,63,wc,wm,wO,wp,wb],[ho,hb,hd]),([7,63,wc,wm,waA,wg,wb],[ho,ha,hc]),([7,63,wc,wm,waW,wd,wb],[ho,ha,hc]),([7,63,wc,wm,wf,wk,wg],[ho,ha,hc]),([7,63,wc,wm,wf,wg,wb],[ho,ha,hc]),([7,63,wc,wm,wf,wg,wo],[ho,ha,hc]),([7,63,wc,wm,wf,waT,wb],[ha,hc]),([7,63,wc,wm,wf,wI,wb],[ho,ha,hc]),([7,63,wc,wm,wq,wg,wb],[ho,hj,hc]),([7,63,wc,wm,ws,wg,wb],[ho,ha,hc]),([7,63,wc,wm,wk,wd,wg],[ho,hb,hd]),([7,63,wc,wm,wk,wd,wr],[ho,hb,hd]),([7,63,wc,wm,wk,wg],[hi,ho,hC,hF,hx,hb,hr]),([7,63,wc,wm,wk,wg,wb],[ho,hb,hd,hg]),([7,63,wc,wm,waR,wg,wb],[ho,hl,hb,hd]),([7,63,wc,wm,540672,wg,wb],[ho,hl,hb,hd])]
def b141 : List Row := [([7,63,wc,wm,w2,wb,wr],[ho,hb,hd]),([7,63,wc,wm,wd,wg,wb],[ho,hb,hd]),([7,63,wc,wm,wd,wg,wo],[ho,hb,hd]),([7,63,wc,wm,wd,wI,wb],[ho,hb,hd]),([7,63,wc,wm,wd,wb,2000763],[ho,hb,hd]),([7,63,wc,wm,wd,wb,wr],[ho,hb,hd]),([7,63,wc,wm,wd,wb,wa2],[ho,hb,hd]),([7,63,wc,wm,wd,wb,wa3],[ho,hb,hd]),([7,63,wc,wm,wd,wb,wa4],[ho,hn,hs]),([7,63,wc,wm,wd,wo,wr],[ho,hb,hd]),([7,63,wc,wm,wD,wg,wb],[hv,ho,hF,hr,hm,hN,he]),([7,63,wc,wm,wg,wg,wb],[ho,hb,hd]),([7,63,wc,wm,wg,wbh,wb],[hv,ho,hF,hd,hm,hp,hN,he]),([7,63,wc,wm,wg,wY,wb],[ho,ha,hc]),([7,63,wc,wm,wg,waT,wb],[ho,ha,hc]),([7,63,wc,wm,wg,wI,wb],[ho,hb,hd]),([7,63,wc,wm,wg,wp,wb],[ho,hb,hd]),([7,63,wc,wm,wg,wb],[hi,ho,hC,hF,hb,hr,he,hg]),([7,63,wc,wm,wg,wb,wb],[ho,hb,hd,hg]),([7,63,wc,wm,wg,wb,wx],[hv,ho,hF,haR,hd,hm,ha4,hp,he]),([7,63,wc,wm,wg,wb,wE],[ho,hp,hd,hg]),([7,63,wc,wm,wg,wb,wo],[ho,hb,hd,hg])]
def t137 : BT := .nd (blockTree b140) [7,63,1986,65536,555140,860688,1721376] (blockTree b141)
def b142 : List Row := [([7,63,wc,wm,wg,wb,wt],[ho,hbk,ha,hc]),([7,63,wc,wm,wg,wb,way],[ho,hb,hd]),([7,63,wc,wm,wg,wb,ww],[ho,haX,hd,hg]),([7,63,wc,wm,wg,wb,waB],[ho,hb,hd,hg]),([7,63,wc,wm,wg,wb,wr],[ho,hb,hd]),([7,63,wc,wm,wg,wb,wi],[ho,hp,hL,hR,hr,he]),([7,63,wc,wm,wg,wx],[ho,hF,hL,hr,he]),([7,63,wc,wm,wg,wo],[hi,ho,hC,hF,hb,hr,he,hg]),([7,63,wc,wm,wI,wb],[hi,ho,hC,hF,hb,hr,he]),([7,63,wc,wm,wp,wb,wr],[ho,hb,hd]),([7,63,wc,wm,wb,wE,ww],[ho,hn,hs,hg]),([7,63,wc,wm,wb,waB],[ho,hz,hs,hn,hg,hS]),([7,63,wc,waq,96396,wd,wb],[hb,hu,hcf,(1025,100751),h4]),([7,63,wc,waq,wf,wg,wb],[ho,ha,hc]),([7,63,wc,waq,wd,wg,wb],[ho,hd,hb]),([7,63,wc,waq,wd,wb,wr],[ho,hb,hd]),([7,63,wc,waq,wD,wg,wb],[hv,ho,hF,hr,hm,hN,he]),([7,63,wc,waq,wg,wb],[hi,hbr,ho,hC,hF,hb,hr,h4,he,hg]),([7,63,wc,waE,96404,wd,wb],[ho,hd,hb]),([7,63,wc,waE,wf,wg,wb],[ho,ha,hc]),([7,63,wc,waE,wq,wg,wb],[ho,hj,hc]),([7,63,wc,waE,wd,wg,wb],[ho,hb,hd])]
def b143 : List Row := [([7,63,wc,waE,wg,wb],[hi,hbr,ho,hC,hF,hb,hr,he,(1025,166485)]),([7,63,wc,wA,wO,wd,wb],[hv,ho,hr,hm,hN,he]),([7,63,wc,wA,wf,wg,wb],[hv,ho,hl,hk,hf,hE,hq,he]),([7,63,wc,wA,wd,wg,wb],[hv,ho,hl,hr,hm,hN,he]),([7,63,wc,wA,wd,wb,wr],[hv,ho,hr,hm,hN,he]),([7,63,wc,wA,wg,wb],[hi,hak,hbr,hv,(61,0),ho,hC,hy,hw,hV,haN,hd,hr,hS]),([7,63,wc,wV,wO,wd,wb],[hb,hd]),([7,63,wc,wV,wk,wd,wg],[hb,hd]),([7,63,wc,wV,wd,wg,wb],[hb,hd]),([7,63,wc,wV,wd,wg,wbD],[hb,hd,hcH,hbj]),([7,63,wc,wV,wd,wI,wb],[hb,hd]),([7,63,wc,wV,wd,wb,wr],[hb,hd]),([7,63,wc,wV,wD,wg,wb],[hv,ho,hF,hd,hm,hN,he]),([7,63,wc,wV,wg,wp,wb],[hb,hd]),([7,63,wc,wV,wg,wb,wE],[hp,hd]),([7,63,wc,wV,wg,wb,ww],[haX,hd]),([7,63,wc,wV,wg,wb,wr],[hb,hd]),([7,63,wc,69640,wd,wg,wb],[hd,hb]),([7,63,wc,69652,wd,wg,wb],[hl,hd,hb]),([7,63,wc,69695,wd,wg,wb],[hv,hl,hd,hm,hN,he]),([7,63,wc,wbt,wf,wg,wb],[ha,hc]),([7,63,wc,wbt,wf,waT,wb],[hu,ha])]
def t138 : BT := .nd (blockTree b142) [7,63,1986,65552,860688,1721376,2066299] (blockTree b143)
def t139 : BT := .nd t137 [7,63,1986,65536,883348,1721376,1824040] t138
def t140 : BT := .nd t136 [7,63,1986,39375,233736,1721376,1735844] t139
def t141 : BT := .nd t133 [7,63,1986,30854,233736,375775,860688] t140
def b144 : List Row := [([7,63,wc,wO,wf,wk,wd],[ha,hc]),([7,63,wc,wO,wf,wd,wb],[ha,hc]),([7,63,wc,wO,wf,wd,wo],[ha,hc]),([7,63,wc,wO,wf,wp,wb],[ha,hc]),([7,63,wc,wO,wq,wd,wb],[hj,hc]),([7,63,wc,wO,wd,wb,wE],[hp,hd]),([7,63,wc,wO,wd,wb,wo],[hb,hd,hG,hg]),([7,63,wc,wO,wd,wb,wn],[hb,hd,hg]),([7,63,wc,wO,wd,wb,wt],[ha,hc]),([7,63,wc,wO,wd,wb,way],[hb,hd]),([7,63,wc,wO,wd,wb,wr],[hb,hd]),([7,63,wc,wO,wd,wo],[hi,hb,hr,he,hG,hg]),([7,63,wc,96396,wf,wd,wb],[ha,hu]),([7,63,wc,96404,wf,wd,wb],[hc,ha]),([7,63,wc,96404,wq,wd,wb],[hw,hj,hc]),([7,63,wc,wac,129420,wk,wd],[hu,hb]),([7,63,wc,wac,129420,wd,wb],[hu,hb]),([7,63,wc,wac,ws,wk,wd],[hu,ha]),([7,63,wc,wac,ws,wd,wb],[hu,ha]),([7,63,wc,wac,wk,wd,wg],[hb,hd,he]),([7,63,wc,wac,wk,wd,wr],[hb,hd]),([7,63,wc,wac,wd,wg,wb],[hb,hd]),([7,63,wc,wac,wd,wb,wr],[hb,hd])]
def b145 : List Row := [([7,63,wc,113036,wf,wd,wb],[hn,hu]),([7,63,wc,129420,wf,wk,wd],[ha,hu]),([7,63,wc,129420,wf,wd,wb],[ha,hu]),([7,63,wc,135168,wf,wg,wb],[ha,hc,ha0,hae,han]),([7,63,wc,147456,ws,wd,wn],[hu,ha]),([7,63,wc,waW,wf,wk,wd],[ha,hc]),([7,63,wc,waW,wf,wd,wb],[ha,hc]),([7,63,wc,waW,wf,wg,wb],[ha,hc]),([7,63,wc,waW,wf,waG,wb],[ha,hc]),([7,63,wc,waW,wf,wbP,wb],[ha,hc]),([7,63,wc,waW,wf,wp,wb],[ha,hc]),([7,63,wc,waW,wq,wd,wb],[hc,hf,hE,he]),([7,63,wc,waW,ws,wd,wb],[hD,ha]),([7,63,wc,waW,wd,wb,wn],[ha,hc,hg]),([7,63,wc,waW,wd,wb,wt],[ha,hc]),([7,63,wc,161932,wf,wd,wb],[ha,hat]),([7,63,wc,168200,wf,wg,wb],[hl,ha,hc,ha0,hae]),([7,63,wc,186764,wf,wd,wb],[ha,hu]),([7,63,wc,186764,wf,wp,wb],[ha,hu]),([7,63,wc,194956,wf,wd,wb],[ha,hat]),([7,63,wc,194956,wf,wp,wb],[ha,hat]),([7,63,wc,wan,227460,wd,wb],[ho,ha,hc])]
def t142 : BT := .nd (blockTree b144) [7,63,1986,113036,233736,375775,860688] (blockTree b145)
def b146 : List Row := [([7,63,wc,wan,wd,wg,wb],[ha,hc]),([7,63,wc,wan,wd,wb,wr],[ha,hc]),([7,63,wc,wan,wg,wb],[hi,hC,hF,ha,hk,he,hg]),([7,63,wc,wan,wg,wb,ww],[hbg,hc,hg]),([7,63,wc,wan,wb,wE,ww],[hn,hs,hg]),([7,63,wc,wan,wb,waB],[hz,hs,hn,hg,hS]),([7,63,wc,200704,wd,wg,wb],[ha,hc]),([7,63,wc,227460,wf,wd,wb],[ha,hc]),([7,63,wc,w7,wf,wg,wb],[ho,ha,hc]),([7,63,wc,w7,ws,wd,wb],[hu,ha]),([7,63,wc,w7,wk,wd,wr],[ha,hc]),([7,63,wc,w7,w2,wb,wr],[ha,hc]),([7,63,wc,w7,wd,wg,wb],[ha,hc]),([7,63,wc,w7,wd,wb,wr],[ha,hc]),([7,63,wc,w7,wd,wb,wa2],[ha,hc]),([7,63,wc,w7,wd,wb,wa3],[ha,hc]),([7,63,wc,w7,wd,wb,wa4],[hn,hs]),([7,63,wc,w7,wg,wb],[hi,hC,hF,ha,hk,he,hg]),([7,63,wc,w7,wg,wb,wr],[ha,hc]),([7,63,wc,w7,wp,wb,wr],[ha,hc]),([7,63,wc,229691,wd,wb,wr],[hj,hc]),([7,63,wc,229695,wd,wb,wr],[hj,hc])]
def b147 : List Row := [([7,63,wc,wao,wd,wg,wb],[ha,hc]),([7,63,wc,wao,wd,wb,wr],[ha,hc]),([7,63,wc,wf,wq,wv,wg,wb],[hw,hh,hA,hE]),([7,63,wc,wf,wbL,wd,wb],[hn,hs]),([7,63,wc,wf,wG,ws,wd,wb],[ha,hh]),([7,63,wc,wf,wG,wd,wg,wb],[hw,ha,hb,hh]),([7,63,wc,wf,wG,wd,wb,wr],[hh,hb]),([7,63,wc,wf,244108,wk,wd],[hu,hn]),([7,63,wc,wf,244108,wd,wb],[hu,hn]),([7,63,wc,wf,252300,wd,wb],[ha,hc]),([7,63,wc,wf,252300,wp,wb],[ha,hc]),([7,63,wc,wf,260236,wd,wb],[hu,ha]),([7,63,wc,wf,ws,w0,wk],[hu,hM,he]),([7,63,wc,wf,ws,w0,wb],[hu,hM]),([7,63,wc,wf,ws,wk,wd],[hu,ha]),([7,63,wc,wf,ws,wk,wp],[hu,ha]),([7,63,wc,wf,ws,wam,wd],[hu,hc]),([7,63,wc,wf,ws,w2,wb],[ha,hc]),([7,63,wc,wf,ws,wd,wL],[hu,ha]),([7,63,wc,wf,ws,wd,wb],[hu,ha]),([7,63,wc,wf,ws,wd,waK],[ha5,ha,hbS]),([7,63,wc,wf,ws,wd,waS],[ha5,hP])]
def t143 : BT := .nd (blockTree b146) [7,63,1986,233480,260236,860688,1721376] (blockTree b147)
def t144 : BT := .nd t142 [7,63,1986,196608,233736,883348,1721376] t143
def b148 : List Row := [([7,63,wc,wf,ws,wd,waL],[hu,ha]),([7,63,wc,wf,ws,wd,wba],[(1024,445443),(1024,2484)]),([7,63,wc,wf,ws,wd,wo],[ha,hc,hcJ]),([7,63,wc,wf,ws,wd,wbH],[haY,hbn]),([7,63,wc,wf,ws,wH,wb],[hu,hh]),([7,63,wc,wf,ws,waU,wb],[ha5,ha,hbS]),([7,63,wc,wf,ws,wbV,wb],[ha5,hc7]),([7,63,wc,wf,ws,waY,wb],[hu,ha]),([7,63,wc,wf,ws,waG,wb],[hu,ha]),([7,63,wc,wf,ws,1008144,wb],[hu,ha]),([7,63,wc,wf,ws,wp,wb],[hu,ha]),([7,63,wc,wf,ws,waP,wb],[ha,hc]),([7,63,wc,wf,ws,wb,waV],[hu,hM]),([7,63,wc,wf,260494,wd,wb],[hu,hh]),([7,63,wc,wf,260508,wd,wb],[hu,ha]),([7,63,wc,wf,w0,wbF,wk],[hM,h1]),([7,63,wc,wf,w0,wbF,wb],[hM,h1]),([7,63,wc,wf,w0,wk,wg],[ha,hc]),([7,63,wc,wf,w0,wk,wr],[hM,h1]),([7,63,wc,wf,w0,wg,wb],[ha,hc]),([7,63,wc,wf,w0,wb,wr],[hM,h1]),([7,63,wc,wf,wbO,wk,wd],[hn,hs,he]),([7,63,wc,wf,wbO,wd,wb],[hn,hs,hg])]
def b149 : List Row := [([7,63,wc,wf,wbF,wd,wb],[ha,hc]),([7,63,wc,wf,361307,wg,wb],[ha,hc]),([7,63,wc,wf,361307,wb,ww],[hn,hs]),([7,63,wc,wf,wk,waZ,wd],[ha,hc]),([7,63,wc,wf,wk,w2,wr],[ha,hc]),([7,63,wc,wf,wk,wd,wbz],[hn,hs]),([7,63,wc,wf,wk,wd,wg],[ha,hc]),([7,63,wc,wf,wk,wd,waT],[hu,ha,he]),([7,63,wc,wf,wk,wd,wI],[ha,hc]),([7,63,wc,wf,wk,wd,waX],[hu,ha]),([7,63,wc,wf,wk,wd,wr],[ha,hc]),([7,63,wc,wf,wk,wd,wa2],[ha,hc]),([7,63,wc,wf,wk,wd,wa3],[ha,hc]),([7,63,wc,wf,wk,wd,wa4],[hn,hs]),([7,63,wc,wf,wk,wD,wg],[hv,ho,hx,hc,hf,hq]),([7,63,wc,wf,wk,wg,wp],[ha,hc]),([7,63,wc,wf,wk,wg,wE],[hh,hc,haj]),([7,63,wc,wf,wk,wg,ww],[hbg,hc,hg]),([7,63,wc,wf,wk,wg,wr],[ha,hc]),([7,63,wc,wf,wk,wp,wr],[ha,hc]),([7,63,wc,wf,wk,wE,ww],[hn,hs]),([7,63,wc,wf,wam,wd,wg],[hc,hf,hq])]
def t145 : BT := .nd (blockTree b148) [7,63,1986,233736,359060,375775,860688] (blockTree b149)
def b150 : List Row := [([7,63,wc,wf,waZ,wd,wb],[ha,hc]),([7,63,wc,wf,waZ,wg,wb],[ha,hc]),([7,63,wc,wf,waZ,wp,wb],[ha,hc]),([7,63,wc,wf,555156,wd,wb],[hc,ha]),([7,63,wc,wf,waM,wg,wb],[hl,ha,hc]),([7,63,wc,wf,620676,wd,wb],[ha,hc]),([7,63,wc,wf,686212,wd,wb],[ha,hc]),([7,63,wc,wf,784780,wd,wb],[hu,ha]),([7,63,wc,wf,wbo,wd,wb],[ha,hc]),([7,63,wc,wf,wbp,wd,wb],[ha,hc]),([7,63,wc,wf,w2,wg,wb],[ha,hc]),([7,63,wc,wf,w2,wb,wr],[ha,hc]),([7,63,wc,wf,w2,wb,wa2],[ha,hc]),([7,63,wc,wf,w2,wb,wa3],[ha,hc]),([7,63,wc,wf,w2,wb,wa4],[hn,hs]),([7,63,wc,wf,860176,wg,wb],[ha,hc]),([7,63,wc,wf,wd,wS,wb],[hn,hs]),([7,63,wc,wf,wd,wN,wg,wb],[ha]),([7,63,wc,wf,wd,wN,wb,wr],[ha]),([7,63,wc,wf,wd,wbz,wb],[hn,hs]),([7,63,wc,wf,wd,wah,wb],[ha,hc]),([7,63,wc,wf,wd,882836,wb],[hc,ha])]
def b151 : List Row := [([7,63,wc,wf,wd,wg,wL],[ha,hj,hH]),([7,63,wc,wf,wd,wg,wb],[ha,hc]),([7,63,wc,wf,wd,wg,wb,wQ],[hl,ha,hY]),([7,63,wc,wf,wd,wg,waK],[ha,hc]),([7,63,wc,wf,wd,wg,waS],[hP,hc]),([7,63,wc,wf,wd,wg,waL],[ha,hc]),([7,63,wc,wf,wd,wg,1721396],[hl,ha,hc]),([7,63,wc,wf,wd,wg,wa9],[hcp,ha,han]),([7,63,wc,wf,wd,wg,wo],[ha,hc]),([7,63,wc,wf,wd,wg,wbD],[hcp,ha]),([7,63,wc,wf,wd,waC,wb],[hh,hk]),([7,63,wc,wf,wd,883356,wb],[ha,hu]),([7,63,wc,wf,wd,wbh,war,wb],[hbH,hh,hbW]),([7,63,wc,wf,wd,wbP,wb],[ha,hc]),([7,63,wc,wf,wd,waT,wb],[hu,ha]),([7,63,wc,wf,wd,1049699,wb],[hu,ha,he]),([7,63,wc,wf,wd,wI,wb],[ha,hc]),([7,63,wc,wf,wd,wbq,wb],[ha,hc]),([7,63,wc,wf,wd,1542011,wb],[ha,hc]),([7,63,wc,wf,wd,wL,wr],[ha,hj,hH]),([7,63,wc,wf,wd,wb,wbC],[hn,hs,hg]),([7,63,wc,wf,wd,wb,1754475],[hn,hs,hg])]
def t146 : BT := .nd (blockTree b150) [7,63,1986,233736,860688,883348,884735,1721376] (blockTree b151)
def t147 : BT := .nd t145 [7,63,1986,233736,375807,860688,2066299] t146
def t148 : BT := .nd t144 [7,63,1986,233736,260492,860688,1721388] t147
def b152 : List Row := [([7,63,wc,wf,wd,wb,1910387],[ha,hu]),([7,63,wc,wf,wd,wb,1935227],[ha,hc]),([7,63,wc,wf,wd,wb,1984115],[hn,hu]),([7,63,wc,wf,wd,wb,2000763],[ha,hc]),([7,63,wc,wf,wd,wb,2065787],[ha,hc]),([7,63,wc,wf,wd,wb,2066043],[hc,ha]),([7,63,wc,wf,wd,wb,2066297],[hh,hk]),([7,63,wc,wf,wd,wb,wr],[ha,hc]),([7,63,wc,wf,wd,wb,wr,wQ],[ha,hY]),([7,63,wc,wf,wd,wb,wa2],[ha,hc]),([7,63,wc,wf,wd,wb,wa3],[ha,hc]),([7,63,wc,wf,wd,wb,2078587],[ha,hc]),([7,63,wc,wf,wd,wb,wa4],[hn,hs]),([7,63,wc,wf,wd,wb,2086779],[hn,hs]),([7,63,wc,wf,wd,wb,2090875],[hn,hs]),([7,63,wc,wf,wd,wb,wQ,wad],[]),([7,63,wc,wf,wd,wb,wad],[hi,hC,hF,hV,hO,hu,hz,hW,hcs,hbI]),([7,63,wc,wf,wd,wb,2097019],[hn,hs]),([7,63,wc,wf,wd,waK,wr],[ha,hc]),([7,63,wc,wf,wd,waS,wr],[hP,hc]),([7,63,wc,wf,wd,waL,wr],[ha,hc]),([7,63,wc,wf,wd,wx,wu,wE],[(1024,166290),(1024,335250),hbC]),([7,63,wc,wf,wd,wa9,wr],[(1024,2450),ha])]
def b153 : List Row := [([7,63,wc,wf,wd,wo,wr],[ha,hc]),([7,63,wc,wf,wH,wg,wb],[hh,hk]),([7,63,wc,wf,wH,waC,wb],[hh,hk]),([7,63,wc,wf,wH,wb,wr],[hh,hk]),([7,63,wc,wf,waU,wg,wb],[hc,ha]),([7,63,wc,wf,waU,wb,wr],[ha,hc]),([7,63,wc,wf,wbV,wg,wb],[ha,hc]),([7,63,wc,wf,wbi,wg,wb],[hx,hc,hf,hq]),([7,63,wc,wf,wD,wv,wg,wb],[hh,hq,hJ,hj,hE,hc]),([7,63,wc,wf,wD,wv,wb,wr],[hbV,hbG,hh,hce,hcq]),([7,63,wc,wf,wD,wN,wg,wb],[ho,hX,hc]),([7,63,wc,wf,wD,wg,war,wb],[hk,hj,hJ,hE]),([7,63,wc,wf,wD,wg,wb],[hv,ho,hc,hf,hE,hq,he]),([7,63,wc,wf,wD,wg,wb,wu],[ha,hbq,hj,hq,hc,hcL,(1024,348579)]),([7,63,wc,wf,wD,wg,wb,wi],[hk,hj,hJ,hB,haF]),([7,63,wc,wf,wD,wg,wx],[hv,ho,hc,hf,haW,hq,he]),([7,63,wc,wf,wD,wg,wu],[hv,hF,hx,hE,haF,hal,he]),([7,63,wc,wf,wD,wI,wb],[hv,ho,hc,hf,hE,hq,h4,he]),([7,63,wc,wf,wS,wb],[hi,hC,hF,hn,hcY,he,hg]),([7,63,wc,wf,wN,wg,wb],[hi,hC,hF,hU,ha,hu,hz,(1024,184721),hcL]),([7,63,wc,wf,wa1,wb,wr],[(1024,2449),ha]),([7,63,wc,wf,waY,wg,wb],[ha,hc])]
def t149 : BT := .nd (blockTree b152) [7,63,1986,233736,860688,1729568,2066299] (blockTree b153)
def b154 : List Row := [([7,63,wc,wf,wah,wb],[hi,hC,hF,ha,hk,he,hg]),([7,63,wc,wf,wah,wb,wt],[ho,hbk,ha,hc]),([7,63,wc,wf,wg,waG,wb],[ha,hc]),([7,63,wc,wf,wg,wbW,wb],[hh,hJ,hj,hH,he]),([7,63,wc,wf,wg,wp,wb],[ha,hc]),([7,63,wc,wf,wg,1236479,wb],[ha,hc]),([7,63,wc,wf,wg,waP,wb],[ha,hc]),([7,63,wc,wf,wg,wb,wa9],[ha,hc,han]),([7,63,wc,wf,wg,wb,wE],[hh,hc]),([7,63,wc,wf,wg,wb,1735871],[hh,hc]),([7,63,wc,wf,wg,wb,waV],[ha,hc]),([7,63,wc,wf,wg,wb,wo],[ha,hc,hg]),([7,63,wc,wf,wg,wb,waD],[ha,hc]),([7,63,wc,wf,wg,wb,1928951],[ho,ha,hc]),([7,63,wc,wf,wg,wb,way],[ha,hc]),([7,63,wc,wf,wg,wb,ww],[hbg,hc]),([7,63,wc,wf,wg,wb,2057791],[hcy,hc]),([7,63,wc,wf,wg,wb,2064441],[hI,(1024,1425),hJ,hj,hH,he]),([7,63,wc,wf,wg,wb,wr],[ha,hc]),([7,63,wc,wf,wg,wb,2066303],[ha,hc]),([7,63,wc,wf,wg,wb,wa3],[ha,hc]),([7,63,wc,wf,wg,wb,wa4],[ha,hc])]
def b155 : List Row := [([7,63,wc,wf,wg,wx,wE],[hv,hc,hf,haq,hq]),([7,63,wc,wf,wg,wx,ww],[hc,hf,haq,(1024,329105),hq,he]),([7,63,wc,wf,wg,wa9],[ha,hk,(1024,407921),han,(1025,410196)]),([7,63,wc,wf,wg,wo],[hi,hC,hF,(86,0),ha,hk,he,hg]),([7,63,wc,wf,wg,wn,ww],[hbg,hc]),([7,63,wc,wf,waG,wbP,wb],[ha,hc]),([7,63,wc,wf,waG,wb,wr],[ha,hc]),([7,63,wc,wf,waT,wp,wb],[ha,hu]),([7,63,wc,wf,waT,wb,ww],[hbg,hu]),([7,63,wc,wf,wI,wp,wb],[ha,hc]),([7,63,wc,wf,wI,waP,wb],[ha,hc]),([7,63,wc,wf,wI,wb,wE],[hh,hc,haj]),([7,63,wc,wf,wI,wb,ww],[hbg,hc,hg]),([7,63,wc,wf,wI,wb,wr],[ha,hc]),([7,63,wc,wf,wI,wb,wa3],[ha,hc]),([7,63,wc,wf,wp,wb,waX],[hu,ha]),([7,63,wc,wf,wp,wb,wr],[ha,hc]),([7,63,wc,wf,wp,wb,wa2],[ha,hc]),([7,63,wc,wf,wp,wb,wa3],[ha,hc]),([7,63,wc,wf,wp,wb,wa4],[hn,hs]),([7,63,wc,wf,waP,wb,wr],[ha,hc]),([7,63,wc,wf,wb,wE,ww],[hn,hs])]
def t150 : BT := .nd (blockTree b154) [7,63,1986,233736,883348,1721376,2093055] (blockTree b155)
def t151 : BT := .nd t149 [7,63,1986,233736,877072,1721376,2066299] t150
def b156 : List Row := [([7,63,wc,wf,wb,w3,ww],[hn,hu]),([7,63,wc,wf,wE,wn,ww],[hn,hs]),([7,63,wc,wf,wn,w3,ww],[hn,hs]),([7,63,wc,wav,ws,wd,wb],[hu,hh,hbS]),([7,63,wc,wav,260494,wd,wb],[hu,haL]),([7,63,wc,wav,wd,wg,wb],[haL,ha1]),([7,63,wc,wav,wd,wb,wr],[haL,ha1]),([7,63,wc,wbk,wd,wg,wb],[ha,hc]),([7,63,wc,wbk,wd,wb,wr],[ha,hc]),([7,63,wc,wbb,ws,wd,wb],[hu,ha]),([7,63,wc,wbb,260508,wd,wb],[hu,ha]),([7,63,wc,wbb,wd,wg,wb],[ha,hc]),([7,63,wc,wbb,wd,wb,wr],[ha,hc]),([7,63,wc,233756,wd,wg,wb],[hl,ha,hc]),([7,63,wc,waO,ws,wd,wb],[hu,hc]),([7,63,wc,waO,260524,wd,wb],[hu,hb]),([7,63,wc,waO,wd,wg,wb],[hb,hc]),([7,63,wc,waO,wd,wb,wr],[hb,hc]),([7,63,wc,233787,wd,wb,wr],[hj,hc]),([7,63,wc,wq,wl,ws,wd,wb],[hh,hct]),([7,63,wc,wq,wl,wd,wg,wb],[hw,hh,hj]),([7,63,wc,wq,wl,wd,wb,wr],[hh,hj])]
def b157 : List Row := [([7,63,wc,wq,wk,wd,wr],[hj,hc]),([7,63,wc,wq,waZ,wd,wb],[hj,hc]),([7,63,wc,wq,w2,wb,wr],[hj,hc]),([7,63,wc,wq,wd,wg,wb],[hl,hj,hc]),([7,63,wc,wq,wd,wg,wx],[hv,hl,hc,hf,hL,he]),([7,63,wc,wq,wd,wI,wb],[hl,hj,hc]),([7,63,wc,wq,wd,wb,wr],[hj,hc]),([7,63,wc,wq,wd,wb,wa2],[hj,hc]),([7,63,wc,wq,wd,wb,wa3],[hj,hc]),([7,63,wc,wq,wd,wb,wa4],[hj,hs]),([7,63,wc,wq,wd,wx,wr],[hv,hc,hf,hL]),([7,63,wc,wq,wD,wg,wb],[hv,ho,hl,hQ,hk,hf,hE,hd]),([7,63,wc,wq,wv,wg,wb],[hj,haM,hal]),([7,63,wc,wq,wg,wp,wb],[hj,hc]),([7,63,wc,wq,wg,wb,wE],[hA,hc]),([7,63,wc,wq,wg,wb,ww],[hj,hc]),([7,63,wc,wq,wg,wb,wr],[hj,hc]),([7,63,wc,wq,wp,wb,wr],[hj,hc]),([7,63,wc,wq,wb,wE,ww],[hj,hs,hcV]),([7,63,wc,wG,wd,wg,wb],[hl,hb,hd]),([7,63,wc,wG,wd,wb,wr],[hb,hd]),([7,63,wc,wbv,wd,wb,wr],[h8,ha])]
def t152 : BT := .nd (blockTree b156) [7,63,1986,233791,375775,860688,883348] (blockTree b157)
def b158 : List Row := [([7,63,wc,wbl,wd,wg,wb],[ha,hc]),([7,63,wc,wbl,wd,wb,wr],[ha,hc]),([7,63,wc,ws,waH,wd,wb],[ha,hc,hg]),([7,63,wc,ws,361307,wd,wb],[ha,hu]),([7,63,wc,ws,wk,wd,wE],[ha,hc,hG]),([7,63,wc,ws,wk,wd,wn],[hu,ha]),([7,63,wc,ws,wk,wd,wt],[ha,hc]),([7,63,wc,ws,wk,wd,wr],[hu,ha]),([7,63,wc,ws,waZ,wd,wb],[hD,ha]),([7,63,wc,ws,wbe,wd,wb],[hu,ha]),([7,63,wc,ws,w2,wb,wr],[ha,hc]),([7,63,wc,ws,wd,wb,wE],[hD,ha]),([7,63,wc,ws,wd,wb,wn],[hu,ha,hg]),([7,63,wc,ws,wd,wb,wt],[ha,hc]),([7,63,wc,ws,wd,wb,waD],[ha,hc]),([7,63,wc,ws,wd,wb,wbd],[ha,hc]),([7,63,wc,ws,wd,wb,wr],[hu,ha]),([7,63,wc,ws,wd,wb,wa2],[hu,ha]),([7,63,wc,ws,wd,wb,wa4],[hu,ha]),([7,63,wc,ws,wd,wx,wE],[hbU,hc]),([7,63,wc,ws,wd,wx,wn],[ha5,hc]),([7,63,wc,ws,wd,wn,ww],[ha,hu,hg])]
def b159 : List Row := [([7,63,wc,ws,wg,wb,wr],[ha,hc]),([7,63,wc,ws,wp,wb,wE],[hD,ha]),([7,63,wc,ws,wp,wb,wn],[hu,ha]),([7,63,wc,ws,wp,wb,wt],[ha,hc]),([7,63,wc,ws,wp,wb,wr],[hu,ha]),([7,63,wc,ws,wb,wE,ww],[hD,hM]),([7,63,wc,ws,wb,wE,waB],[hb9,h1]),([7,63,wc,ws,wb,wn,ww],[hu,hM,hg]),([7,63,wc,ws,wn,ww],[(1024,183877),(1024,269743),h1,hg]),([7,63,wc,wa8,wd,wb,wr],[hj,h8]),([7,63,wc,262739,wd,wb,wn],[hu,hn]),([7,63,wc,waH,wd,wg,wb],[hb,hd]),([7,63,wc,waH,wd,wb,wE],[hn,hs]),([7,63,wc,waH,wd,wb,w3],[hn,hs]),([7,63,wc,waH,wd,wb,wr],[hb,hd,hg]),([7,63,wc,361307,wd,wb,wn],[hn,hs]),([7,63,wc,wk,wd,wg,wn],[hb,hd]),([7,63,wc,wk,wd,wg,wt],[ha,hc]),([7,63,wc,wk,wd,wE,wn],[hn,hs]),([7,63,wc,wk,wd,wn,w3],[hu,hn]),([7,63,wc,wk,wd,wn,wr],[hb,hd]),([7,63,wc,wk,wd,wt,wr],[ha,hc])]
def t153 : BT := .nd (blockTree b158) [7,63,1986,260492,883348,1721376,1735844] (blockTree b159)
def t154 : BT := .nd t152 [7,63,1986,250120,260492,860688,1721376] t153
def t155 : BT := .nd t151 [7,63,1986,233736,1721376,1760751,2066299] t154
def t156 : BT := .nd t148 [7,63,1986,233736,860688,1721376,1836659] t155
def t157 : BT := .nd t141 [7,63,1986,73728,860688,1721376,2066299] t156
def b160 : List Row := [([7,63,wc,waZ,784780,wd,wb],[hD,ha]),([7,63,wc,waZ,wd,wb,wn],[hb,hd,hg]),([7,63,wc,waZ,wd,wb,wt],[ha,hc]),([7,63,wc,waM,620676,wd,wb],[ho,hb,hd]),([7,63,wc,waM,wd,wg,wb],[ho,hb,hd]),([7,63,wc,waM,wd,wb,wr],[ho,hb,hd]),([7,63,wc,waM,wg,wb],[hi,ho,hC,hF,hb,hr,he,hg]),([7,63,wc,waM,wg,wb,wn],[ho,hb,hd]),([7,63,wc,610304,wd,wg,wb],[hb,hd,hg]),([7,63,wc,620676,wd,wb,wn],[hb,hd,hg]),([7,63,wc,wbe,784780,wd,wb],[hu,ha]),([7,63,wc,wbe,wd,wg,wb],[ha,hc]),([7,63,wc,wbe,wd,wb,wr],[ha,hc]),([7,63,wc,774408,wd,wg,wb],[ha,hc,hg]),([7,63,wc,wa7,wbp,wd,wb],[hb,hd]),([7,63,wc,wa7,wd,wg,wb],[hb,hd]),([7,63,wc,wa7,wd,wb,wr],[hb,hd]),([7,63,wc,wbo,wd,wg,wb],[hb,hd]),([7,63,wc,wbo,wd,wb],[hi,hb,hr,h9,h4,he,ht,hcg]),([7,63,wc,wbo,wd,wb,wt],[hbk,ha,hc,hch]),([7,63,wc,wbp,wd,wb],[hi,hb,hr,h9,h4,he,hG,hcg]),([7,63,wc,wbp,wd,wb,wt],[hbk,ha,hc,hch]),([7,63,wc,w2,wb,wn,wr],[hb,hd,hg])]
def b161 : List Row := [([7,63,wc,wd,wah,wb,wt],[ha,hc]),([7,63,wc,wd,wg,wbq,wb],[hb,hd]),([7,63,wc,wd,wg,waz,wb],[hb,hd]),([7,63,wc,wd,wg,wb,wo],[hb,hd,hG]),([7,63,wc,wd,wg,wb,wbD],[hb,hd]),([7,63,wc,wd,wg,wb,wn],[hb,hd]),([7,63,wc,wd,wg,wb,wa5],[ho,hj,hd]),([7,63,wc,wd,wg,wb,waj],[hh,hq]),([7,63,wc,wd,wg,wb,wt],[ha,hc]),([7,63,wc,wd,wg,wb,wbs],[ha,hc]),([7,63,wc,wd,wg,wb,waD],[ha,hc]),([7,63,wc,wd,wg,wb,wbd],[hb,hd]),([7,63,wc,wd,wg,wb,2027519],[hb,hd]),([7,63,wc,wd,wg,wb,way],[hb,hd]),([7,63,wc,wd,wg,wx,wn],[ho,hF,hd,hm,hai,hcl,he]),([7,63,wc,wd,wg,wo],[hi,hF,(86,0),hb,hr,he,hG]),([7,63,wc,wd,wg,wn,ww],[hb,hd]),([7,63,wc,wd,waT,wb,wn],[hu,ha]),([7,63,wc,wd,waT,wb,wt],[ha,hc]),([7,63,wc,wd,wI,wbq,wb],[hb,hd]),([7,63,wc,wd,wI,wb,wn],[hb,hd]),([7,63,wc,wd,wI,wb,wt],[ha,hc])]
def t158 : BT := .nd (blockTree b160) [7,63,1986,852496,1721376,1863415,2066299] (blockTree b161)
def b162 : List Row := [([7,63,wc,wd,waz,wb,wr],[hb,hd]),([7,63,wc,wd,wb,wE,wo],[hn,hs,hG]),([7,63,wc,wd,wb,wE,wn],[hn,hs]),([7,63,wc,wd,wb,wE,waX],[ha,hc,hG]),([7,63,wc,wd,wb,wo,wb7],[hn,hs,hG]),([7,63,wc,wd,wb,wo,wr],[hb,hd,hg]),([7,63,wc,wd,wb,1803560,wr],[hb,hd]),([7,63,wc,wd,wb,1807656,wr],[hb,hd]),([7,63,wc,wd,wb,1819944,wr],[hb,hd,hg]),([7,63,wc,wd,wb,wn,w3],[hu,hn]),([7,63,wc,wd,wb,wn,waX],[hu,ha,hg]),([7,63,wc,wd,wb,wn,waB],[hn,hs,hg]),([7,63,wc,wd,wb,wn,wr],[hb,hd,hg]),([7,63,wc,wd,wb,wn,wa2],[hb,hd,hg]),([7,63,wc,wd,wb,wn,wa3],[hb,hd,hg]),([7,63,wc,wd,wb,wn,wa4],[hn,hs,hg]),([7,63,wc,wd,wb,wn,2086779],[hn,hs,hg]),([7,63,wc,wd,wb,wn,2097084],[hu,hn,hg]),([7,63,wc,wd,wb,wa5,wr],[hj,hd]),([7,63,wc,wd,wb,w3,wr],[hp,hu]),([7,63,wc,wd,wb,waX,wt],[ha,hc]),([7,63,wc,wd,wb,waX,waD],[ha,hc])]
def b163 : List Row := [([7,63,wc,wd,wb,waX,wa2],[hu,ha]),([7,63,wc,wd,wb,waj,wr],[hh,hq]),([7,63,wc,wd,wb,wt,wr],[ha,hc]),([7,63,wc,wd,wb,wt,wa2],[ha,hc]),([7,63,wc,wd,wb,wt,wa3],[ha,hc]),([7,63,wc,wd,wb,wt,wa4],[hn,hs]),([7,63,wc,wd,wb,wbs,wr],[ha,hc]),([7,63,wc,wd,wb,waD,wr],[ha,hc]),([7,63,wc,wd,wb,wbd,wr],[hb,hd]),([7,63,wc,wd,wb,way,wr],[hb,hd]),([7,63,wc,wd,wx,wE,wn],[hs,(1024,166481)]),([7,63,wc,wd,wx,wn,w3],[ha5,hs]),([7,63,wc,wd,wx,wn,wr],[hd,hm,hai,hav]),([7,63,wc,wd,wE,wo],[hz,hs,hn,hG,haj]),([7,63,wc,wd,wE,wn,ww],[hn,hs,hG,hg]),([7,63,wc,wd,wo,wb7],[hz,hs,hn,hG,haj]),([7,63,wc,wd,wo,wr],[hi,hb,hr,he,hg]),([7,63,wc,wd,wn,w3,ww],[hn,hu,hg]),([7,63,wc,wd,wn,ww,waB],[hn,hs,hG,hg]),([7,63,wc,wd,wn,ww,wr],[hb,hd,hg]),([7,63,wc,wD,wg,wb,wn],[hv,hw,hQ,hd,hm,hq]),([7,63,wc,wD,wg,wb,wt],[hv,hc,hf,hE,h4,he])]
def t159 : BT := .nd (blockTree b162) [7,63,1986,860688,1721376,1836659,2066299] (blockTree b163)
def t160 : BT := .nd t158 [7,63,1986,860688,1283435,1721376] t159
def b164 : List Row := [([7,63,wc,wg,wp,waz,wb],[hb,hd]),([7,63,wc,wg,wp,wb,wn],[hb,hd]),([7,63,wc,wg,wp,wb,wt],[ha,hc]),([7,63,wc,wg,wb,wE,wn],[hp,hd]),([7,63,wc,wg,wb,wE,w3],[hp,hd]),([7,63,wc,wg,wb,wE,wt],[hh,hc]),([7,63,wc,wg,wb,wo],[hi,hx,hbc,hO,hb,hr]),([7,63,wc,wg,wb,wn,ww],[haX,hd,hg]),([7,63,wc,wg,wb,wn,wr],[hb,hd]),([7,63,wc,wg,wb,wt,waD],[(140,0),ha,hc]),([7,63,wc,wg,wb,wt,1928951],[ha,hc,hch]),([7,63,wc,wg,wb,wt,ww],[hbg,hc]),([7,63,wc,wg,wb,wt,wr],[ha,hc]),([7,63,wc,wg,wb,waD],[hi,hO,(141,0),ha,hk,he,hg]),([7,63,wc,wg,wb,way],[hi,hb,hr,he,hg]),([7,63,wc,wg,wo],[hi,haV,hak,har,haT,hx,hax,haU]),([7,63,wc,wg,wn,ww],[hi,hx,hO,haX,hd,hg]),([7,63,wc,wp,waz,wb,wr],[hb,hd]),([7,63,wc,wp,wb,wE,wn],[hn,hs]),([7,63,wc,wp,wb,wn,w3],[hu,hn]),([7,63,wc,wp,wb,wn,wr],[hb,hd]),([7,63,wc,wp,wb,wt,wr],[ha,hc]),([7,63,wc,wb,wE,wn,ww],[hn,hs])]
def b165 : List Row := [([7,63,wc,wb,wE,w3,ww],[hbb,hs]),([7,63,wc,wb,wE,wt,ww],[hn,hs]),([7,63,wc,wb,wn,w3,ww],[hu,hn]),([7,63,wc,wb,wn,ww,waB],[h0,hs,hg]),([7,63,wc,wb,wn,ww,wr],[hb,hd,hg]),([7,63,wc,wE,wn,ww],[hi,hbb,hs,hcV,hg,(1025,269642)]),([7,63,wc,wn,w3,ww],[hi,hbD,hs,hn,hg]),([7,63,wc,wn,ww,waB],[hW,hs,hn,hg]),([7,63,wc,wn,ww,wr],[hbi,has,hap,hg]),([7,63,wae,wh,we,wf,wd,wb],[ha,h0,hb,haE]),([7,63,wae,we,wm,wd,wb],[hl,hd,hb]),([7,63,wae,we,wf,wk,wd],[hc,ha]),([7,63,wae,we,wf,wd,wb],[hc,ha]),([7,63,wae,we,wf,wd,waK],[hc,ha]),([7,63,wae,we,wf,waU,wb],[hc,ha]),([7,63,wae,we,wf,wg,wb],[ha,hc]),([7,63,wae,we,wf,wp,wb],[hc,ha]),([7,63,wae,we,wbk,wd,wb],[hc,ha]),([7,63,wae,we,wq,wd,wb],[ho,hj,hc]),([7,63,wae,we,wl,wd,wb],[hq,ha]),([7,63,wae,we,235470,wd,wb],[hq,ha]),([7,63,wae,we,ws,wd,wb],[hc,ha,hcK])]
def t161 : BT := .nd (blockTree b164) [7,63,1986,1721376,1735844,1824040,2064052] (blockTree b165)
def b166 : List Row := [([7,63,wae,we,wd,wb,wt],[hc,ha]),([7,63,wae,wz,wf,wd,wb],[hl,h0,hc]),([7,63,wae,wf,ws,wd,wb],[ha5,ha]),([7,63,wae,wf,wd,wg,wb],[hc,ha]),([7,63,wae,wf,wd,wb,wr],[ha,hc]),([7,63,1994,we,wf,wk,wd],[ha,hah]),([7,63,1994,we,wf,wd,wb],[ha,hah]),([7,63,1994,we,wf,wd,waS],[ha,hc]),([7,63,1994,we,wf,wbV,wb],[ha,hc]),([7,63,1994,we,wf,wg,wb],[hah,ha]),([7,63,1994,we,wf,wp,wb],[ha,hah]),([7,63,1994,we,ws,wd,wb],[hah,ha]),([7,63,1994,we,wd,wb,wn],[hah,hb,hg]),([7,63,1994,we,wd,wb,wt],[ha,hc]),([7,63,1994,wbm,wf,wd,wb],[ha,hc]),([7,63,1994,wf,ws,wd,wb],[ha5,ha]),([7,63,1994,wf,wd,wg,wb],[ha,(1024,99761)]),([7,63,1994,wf,wd,wb,wr],[ha,hah]),([7,63,1998,we,wf,wd,wb],[hc,hah]),([7,63,1998,we,ws,wd,wb],[hah,ha]),([7,63,1998,wf,ws,wd,wb],[hu,ha]),([7,63,waw,wh,we,wf,wd,wb],[ha,hbw,hb,hh])]
def b167 : List Row := [([7,63,waw,we,wf,wk,wd],[hc,ha]),([7,63,waw,we,wf,wd,wb],[hc,ha]),([7,63,waw,we,wf,wd,waL],[hc,ha]),([7,63,waw,we,wf,wD,wb],[hbw,hc]),([7,63,waw,we,wf,wg,wb],[hc,ha]),([7,63,waw,we,wf,wp,wb],[ha,hc]),([7,63,waw,we,wbb,wd,wb],[hc,ha]),([7,63,waw,we,wq,wd,wb],[hj,hc]),([7,63,waw,we,wl,wd,wb],[hq,ha]),([7,63,waw,we,235482,wd,wb],[hq,ha]),([7,63,waw,we,ws,wd,wb],[hD,ha]),([7,63,waw,we,wd,wb,wn],[hd,hb,hS]),([7,63,waw,we,wd,wb,wt],[hc,ha]),([7,63,waw,waQ,wf,wd,wb],[hc,ha]),([7,63,waw,wf,ws,wd,wb],[hu,ha]),([7,63,waw,wf,wd,wg,wb],[ha,hc]),([7,63,waw,wf,wd,wb,wr],[hc,ha]),([7,63,2006,we,wf,wd,wb],[hc,ha]),([7,63,2006,we,wf,wg,wb],[ho,hc,ha]),([7,63,2006,wf,wd,wg,wb],[hl,hc,ha]),([7,63,2010,we,wf,wd,wb],[hc,hah]),([7,63,w6,we,wF,wf,wd,wb],[ha,hK,hq])]
def t162 : BT := .nd (blockTree b166) [7,63,2002,30852,65536,860688,1721376] (blockTree b167)
def t163 : BT := .nd t161 [7,63,1990,30852,860688,1721376,1824040] t162
def t164 : BT := .nd t160 [7,63,1986,879252,1721376,1863415] t163
def b168 : List Row := [([7,63,w6,we,wf,wl,wd,wb],[hc,hq]),([7,63,w6,we,wf,wk,wd],[hc,(1024,374946)]),([7,63,w6,we,wf,wd,wv,wb],[hc,hb,ha]),([7,63,w6,we,wf,wd,wb],[hc,hK]),([7,63,w6,we,wf,wd,wb,wu],[hcb,hZ]),([7,63,w6,we,wf,wd,wb,wi],[hK,hB,haF]),([7,63,w6,we,wf,wbi,wb],[hc,hf,hbB,hq]),([7,63,w6,we,wf,wg,wb],[hc,hK]),([7,63,w6,we,wf,wp,wb],[hc,hK]),([7,63,w6,we,waO,wd,wb],[hc,hf,hK,hZ]),([7,63,w6,we,wq,wd,wb],[hc,hK]),([7,63,w6,we,wl,wd,wb],[hq,hB]),([7,63,w6,we,235498,wd,wb],[hq,hB]),([7,63,w6,we,ws,wd,wb],[hc,hK]),([7,63,w6,we,wd,wb,wn],[hd,hm,(1024,165263),hZ,hS]),([7,63,w6,we,wd,wb,wt],[hc,hf]),([7,63,w6,wbc,wf,wd,wb],[hc,hf,hbC,hq]),([7,63,w6,wf,ws,wd,wb],[hc,hf]),([7,63,w6,wf,wd,wg,wb],[hc,hK]),([7,63,w6,wf,wd,wb,wr],[hc,hK]),([7,63,2022,we,wf,wd,wb],[hc,hK]),([7,63,2026,we,wf,wd,wb],[hc,hf]),([7,63,2026,we,wd,wb,wn],[hd,hah,hci,hS])]
def b169 : List Row := [([7,63,wh,6082,we,wf,wd,wb],[ha,hh,haf]),([7,63,wh,10178,we,wf,wd,wb],[ha,hb,hh]),([7,63,wh,waJ,we,wf,wd,wb],[ha,hb,hh]),([7,63,wh,we,wF,wm,wd,wb],[hw,hb,hay,hc0,hco]),([7,63,wh,we,wF,wf,wk,wd],[hI,haf]),([7,63,wh,we,wF,wf,wd,wb],[ha,haE,haf]),([7,63,wh,we,wF,wf,wd,wx],[hJ,(1024,116072),haf]),([7,63,wh,we,wF,wf,wd,wu],[ho,hb7,hI,(1024,409762),hD]),([7,63,wh,we,wF,wf,wd,wy],[hP,haf]),([7,63,wh,we,wF,wf,wg,wb],[ha,haf,haE]),([7,63,wh,we,wF,wf,wp,wb],[ha,haE]),([7,63,wh,we,wF,wq,wd,wb],[hj,hay,haf]),([7,63,wh,we,wF,wl,wd,wb],[ho,ha,(1024,184712),hde]),([7,63,wh,we,wF,wG,wd,wb],[hb,(1024,181640),haf]),([7,63,wh,we,wF,ws,wd,wb],[ha,haE,hcT]),([7,63,wh,we,wF,wbG,wd,wb],[ho,ha,haE,(1024,376930)]),([7,63,wh,we,wF,wd,wb,wn],[hb,hay,hW,haf]),([7,63,wh,we,wF,wd,wb,wt],[ha,haE,haf]),([7,63,wh,we,wm,wj,wd,wb],[hb,hp]),([7,63,wh,we,wm,wd,wv,wb],[hb,hp]),([7,63,wh,we,wm,wd,wb,wu],[hK,hZ,hbE]),([7,63,wh,we,wm,wd,wb,wi],[hm])]
def t165 : BT := .nd (blockTree b168) [7,63,2034,30852,233736,860688,1721376] (blockTree b169)
def b170 : List Row := [([7,63,wh,we,wj,wf,wd,wb],[ha,hb,hh]),([7,63,wh,we,wj,wd,wb],[hi,hV,hab,hb,hz,hW,hp,hd,hco,he]),([7,63,wh,we,wbf,wf,wd,wb],[hI]),([7,63,wh,we,wao,wd,wb,wi],[hf,hA]),([7,63,wh,we,wf,wl,wk,wd],[hI]),([7,63,wh,we,wf,wl,wd,wb],[hI]),([7,63,wh,we,wf,wl,wd,wx],[hac]),([7,63,wh,we,wf,wl,wd,wu],[hh]),([7,63,wh,we,wf,wl,wd,wy],[hah]),([7,63,wh,we,wf,wl,wg,wb],[hh,hag]),([7,63,wh,we,wf,wl,wp,wb],[hI]),([7,63,wh,we,wf,wbG,wd,wb],[hah]),([7,63,wh,we,wf,374813,wd,wb],[hZ]),([7,63,wh,we,wf,wk,wd,wv],[hh,hb]),([7,63,wh,we,wf,wk,wd,wu],[hk]),([7,63,wh,we,wf,wk,wd,wi],[hf,hm]),([7,63,wh,we,wf,wat,wd,wb],[ha,hb,hh]),([7,63,wh,we,wf,wd,wv,wb],[ha,hb,hh]),([7,63,wh,we,wf,wd,wv,wx],[hai,(1024,116298)]),([7,63,wh,we,wf,wd,wv,wu],[hw,hb7,hh]),([7,63,wh,we,wf,wd,wv,wy],[hP]),([7,63,wh,we,wf,wd,war,wb],[ha,haE])]
def b171 : List Row := [([7,63,wh,we,wf,wd,wL,wi],[ha,hb]),([7,63,wh,we,wf,wd,wb,wu],[hK,hZ]),([7,63,wh,we,wf,wd,wb,waj],[hf]),([7,63,wh,we,wf,wd,wb,2064441],[hbO,(1024,1425)]),([7,63,wh,we,wf,wd,wb,wi],[hf,hm]),([7,63,wh,we,wf,wd,wb,2095293],[hf]),([7,63,wh,we,wf,wd,wb,wau],[hf,hA]),([7,63,wh,we,wf,wd,wb,2095677],[hbO,hm]),([7,63,wh,we,wf,wd,wb,wbX],[]),([7,63,wh,we,wf,wd,wx,wi],[hai,hbM]),([7,63,wh,we,wf,wd,wu,wE],[hD]),([7,63,wh,we,wf,wd,wu,wn],[hu,hZ]),([7,63,wh,we,wf,wd,wu,ww],[(1024,165265)]),([7,63,wh,we,wf,wd,wu,wi],[hcc]),([7,63,wh,we,wf,wd,wy,wi],[(1024,1298),hbM]),([7,63,wh,we,wf,wH,wb],[hac,haa,h2]),([7,63,wh,we,wf,wD,wv,wb],[hc,hd,hk]),([7,63,wh,we,wf,wv,wg,wb],[hQ,ha,hb,hh]),([7,63,wh,we,wf,wv,wp,wb],[ha,hb,hh,(1024,206417)]),([7,63,wh,we,wf,wg,war,wb],[ha,haE,hag]),([7,63,wh,we,wf,wg,wb,wu],[hK,hZ,hbT]),([7,63,wh,we,wf,wg,wb,wi],[hf,hm,hag])]
def t166 : BT := .nd (blockTree b170) [7,63,2047,30852,233736,860688,1234989,1721376] (blockTree b171)
def t167 : BT := .nd t165 [7,63,2047,30852,65792,860688,862162,1721376] t166
def b172 : List Row := [([7,63,wh,we,wf,wp,wb,wi],[hf,hm]),([7,63,wh,we,wf,wb,wu,ww],[(1024,337327),hbB,hcS,hcF]),([7,63,wh,we,wq,wd,wv,wb],[hj,(1024,181834),hr]),([7,63,wh,we,wq,wd,wb,wu],[hK]),([7,63,wh,we,wq,wd,wb,wi],[hj,hcn]),([7,63,wh,we,wl,ws,wd,wb],[hI]),([7,63,wh,we,wl,wd,wv,wb],[hw,hq,hh,hbP]),([7,63,wh,we,wl,wd,wY,wb],[hB]),([7,63,wh,we,wl,wd,wb,wu],[haa]),([7,63,wh,we,wl,wd,wb,wn],[hQ,hah,(1024,99759)]),([7,63,wh,we,wl,wd,wb,wt],[hI,haa]),([7,63,wh,we,wl,wd,wb,wi],[hB]),([7,63,wh,we,wl,wd,wu],[hi,hcX,ha,(1024,214597),hD]),([7,63,wh,we,wG,wd,wv,wb],[hb,hA,hbP]),([7,63,wh,we,wG,wd,wb,wu],[hK]),([7,63,wh,we,wG,wd,wb,wi],[hm,hcn]),([7,63,wh,we,wd,wv,wb,wn],[hb,(1024,181834),hZ,hcF]),([7,63,wh,we,wd,wv,wb,wt],[ha,hh,hcD,(1024,606210)]),([7,63,wh,we,wd,wb,wu,wn],[hZ,hr,(1024,335441),hcF]),([7,63,wh,we,wd,wb,wu,wbN],[(1024,165263)]),([7,63,wh,we,wd,wb,wu,wt],[hK]),([7,63,wh,we,wd,wb,wn,wbN],[hah])]
def b173 : List Row := [([7,63,wh,we,wd,wb,wt,wi],[hf]),([7,63,wh,we,wd,wu,wn],[hab,hZ,hu,(1024,606370)]),([7,63,wh,wJ,wf,wd,wb],[hac,haa,h2]),([7,63,wh,wz,wF,wf,wd,wb],[hc,hk]),([7,63,wh,wF,wf,ws,wd,wb],[hw,ha,(1024,105905)]),([7,63,wh,wF,wf,wd,wg,wb],[hw,hQ,ha,haE,haf]),([7,63,wh,wF,wf,wd,wb,wr],[ha,haE]),([7,63,wh,wF,wf,wg,wb],[haf,hI,(1024,1425),(1024,376930),he]),([7,63,wh,wf,wl,ws,wd,wb],[hI,hct]),([7,63,wh,wf,wl,wd,wg,wb],[hw,ha,(1024,99761)]),([7,63,wh,wf,wl,wd,wb,wr],[hh]),([7,63,wh,wf,wd,wv,wg,wb],[ha,hb,hh]),([7,63,wh,wf,wd,wv,wb,wr],[ha,(1024,2474),hb,hh]),([7,63,wh,wf,wd,wg,war,wb],[ha,haE]),([7,63,wh,wf,wd,wg,wb,wu],[(1024,165300),(1024,165265),hbf,hcL,(1024,348579)]),([7,63,wh,wf,wd,wg,wb,wi],[hf,hm]),([7,63,wh,wf,wd,wb,wu,wE],[hbv,hbC,hcS,(1024,335055),(1024,335441)]),([7,63,wh,wf,wd,wb,wu,wr],[hK,hZ]),([7,63,wh,wf,wd,wb,wr,wi],[hf,hm]),([7,63,wh,wf,wv,wg,wb],[hi,hV,ha,(1024,184744),hu,hcU,hz,he]),([7,63,w1,6082,wf,wg,wb],[ha,hc,hae]),([7,63,w1,we,wj,wd,wb],[hb,hd])]
def t168 : BT := .nd (blockTree b172) [7,63,2047,30852,860688,1721376,1824040,2095165] (blockTree b173)
def b174 : List Row := [([7,63,w1,wf,wg,wb,wi],[hf,ha,ha0,han]),([7,63,4224,wf,wl,wg,wb],[hc,hf,(1025,335250)]),([7,63,4228,wf,wl,wd,wb],[hs,haw]),([7,63,6082,we,wf,wk,wd],[hc,ha,hae]),([7,63,6082,we,wf,wd,wb],[hc,ha,hae]),([7,63,6082,we,wf,wd,wa9],[ha,hc]),([7,63,6082,we,wf,wa1,wb],[ha,hc,hae]),([7,63,6082,we,wf,wg,wb],[hc,ha,hae]),([7,63,6082,we,wf,wp,wb],[hc,ha]),([7,63,6082,we,wq,wd,wb],[(1024,400977),hj,hae]),([7,63,6082,we,wd,wb,wn],[hd,hb,ht,hg,hae]),([7,63,6082,we,wd,wb,wt],[ha,hc,hae]),([7,63,6082,wf,ws,wd,wb],[hu,ha]),([7,63,6082,wf,wd,wg,wb],[hc,ha,hae]),([7,63,6082,wf,wd,wb,wr],[hc,ha]),([7,63,6082,wf,wg,wb],[hC,ha,hk,(1024,400753),hae,he]),([7,63,6086,we,wf,wd,wb],[hc,ha,hae]),([7,63,6086,we,wq,wd,wb],[hc,hj,hae]),([7,63,6090,we,wf,wd,wb],[ha,hah,hae]),([7,63,waF,we,wj,wd,wb],[hb,hd,hdb,hbp]),([7,63,10178,we,wf,wd,wba],[ha,hc]),([7,63,10178,we,wl,wd,wb],[hq,ha])]
def b175 : List Row := [([7,63,10178,we,ws,wd,wb],[ha,hc]),([7,63,wX,wf,wl,wk,wd],[hs,haw]),([7,63,wX,wf,wl,wd,wb],[hs,haw]),([7,63,wX,wf,wk,wd,wi],[haw,hn]),([7,63,wX,wf,wd,wb,wi],[haw,hn]),([7,63,waN,we,wj,wd,wb],[hb,hd]),([7,63,waJ,18431,we,wf,wd,wb],[ha,hb,hh]),([7,63,waJ,we,wm,wd,wb],[hl,hb,hd]),([7,63,waJ,we,wf,wk,wd],[ha,hc]),([7,63,waJ,we,wf,wd,wb],[ha,hc]),([7,63,waJ,we,wf,waY,wb],[ha,hc]),([7,63,waJ,we,wf,wg,wb],[ha,hc]),([7,63,waJ,we,wf,wp,wb],[ha,hc]),([7,63,waJ,we,wq,wd,wb],[hj,hc]),([7,63,waJ,we,wl,wd,wb],[hq,ha]),([7,63,waJ,we,wbl,wd,wb],[ha,hc]),([7,63,waJ,we,251850,wd,wb],[hq,ha]),([7,63,waJ,we,ws,wd,wb],[ha,hc]),([7,63,waJ,we,wd,wb,wn],[hb,hd,hg]),([7,63,waJ,we,wd,wb,wt],[ha,hc]),([7,63,waJ,wf,ws,wd,wb],[hu,ha]),([7,63,waJ,wf,wd,wg,wb],[ha,hc])]
def t169 : BT := .nd (blockTree b174) [7,63,10178,30852,241928,860688,1721376] (blockTree b175)
def t170 : BT := .nd t168 [7,63,4096,233736,235466,883348,1721376] t169
def t171 : BT := .nd t167 [7,63,2047,30852,233736,1236463,1721376,1722338] t170
def t172 : BT := .nd t164 [7,63,2018,30852,65536,860688,1721376] t171
def b176 : List Row := [([7,63,18374,we,wf,wd,wb],[hc,ha]),([7,63,18402,we,wf,wd,wb],[hc,hcb]),([7,63,22466,we,wf,wd,wb],[hc,ha,hae]),([7,63,22466,we,wd,wb,wn],[hd,hm,hg,hae]),([7,63,w9,wf,wl,wd,wb],[hc,hf]),([7,63,w9,wf,wl,wp,wb],[hc,hf]),([7,63,w9,wf,wd,wb,wi],[hf,ha]),([7,63,w9,wf,wp,wb,wi],[hf,ha]),([7,63,waf,wf,wl,wd,wb],[hc,hf]),([7,63,waf,wf,wd,wb,wi],[hf,ha]),([7,63,waf,wl,wd,wb,wt],[ha,hq]),([7,63,waf,wd,wb,wt,wi],[ha,hf]),([7,63,30724,wf,wg,wb,wi],[hf,ha]),([7,63,we,we,wj,wd,wb],[hb,hd]),([7,63,we,wz,wj,wd,wb],[hbN,hm,hN,he]),([7,63,we,wz,wf,wd,wL,wi],[hj,ha]),([7,63,we,wF,wM,wf,wd,wu],[hI,hb]),([7,63,we,wF,wj,wd,wb],[haZ,hL,hR,he]),([7,63,we,wF,wf,wG,wd,wb],[hI,haf]),([7,63,we,wF,wf,wd,wb,wQ],[(1024,367797),haf]),([7,63,we,wF,wf,wd,1721504],[hc,ha,(1025,435793)]),([7,63,we,wF,wq,wl,wd,wb],[hk,hde]),([7,63,we,wF,wl,wd,wu],[ha,hb,hH,hbA])]
def b177 : List Row := [([7,63,we,wF,wd,wu,wn],[hb,hZ,hj,hR,(1024,279555)]),([7,63,we,wM,wf,wl,wd,wb],[ha]),([7,63,we,wM,wf,wd,wb,wu],[hcb,hZ]),([7,63,we,wM,wf,wd,wb,wi],[hm,hf]),([7,63,we,wm,wj,wC,wd,wb],[hb,hp]),([7,63,we,wm,wj,wk,wd],[hb,hd]),([7,63,we,wm,wj,wd,wb],[hb,hd]),([7,63,we,wm,wj,wd,wo],[hb,hd]),([7,63,we,wm,wj,wg,wb],[hb,hd]),([7,63,we,wm,wj,wp,wb],[hb,hd]),([7,63,we,wm,wk,wd,wi],[hm,hb]),([7,63,we,wm,wat,wd,wb],[hb,hd]),([7,63,we,wm,wd,wL,wi],[hb,hR]),([7,63,we,wm,wd,wb,w8],[hm,hb]),([7,63,we,wm,wd,wb,wi],[hm,hb]),([7,63,we,wm,wd,wb,wau],[hm,hb]),([7,63,we,wm,wd,wo,wi],[hm,hb]),([7,63,we,wm,wg,wb,wi],[hm,hb]),([7,63,we,wm,wp,wb,wi],[hm,hb]),([7,63,we,waq,67530,wd,wb],[hb,hd,hcf,hcm]),([7,63,we,waq,wd,wb,wi],[hm,hb]),([7,63,we,waE,waa,wd,wb],[hd,hb])]
def t173 : BT := .nd (blockTree b176) [7,63,30852,32710,262094,860688,1722338] (blockTree b177)
def b178 : List Row := [([7,63,we,wA,wj,wd,wb],[hr,hm,hN,he]),([7,63,we,wA,wd,wb,wi],[hbh,hp,hd,he]),([7,63,we,65792,wj,wd,wb],[hb,hd]),([7,63,we,65792,wd,wb,wi],[hm,hb]),([7,63,we,66048,wj,wd,wb],[ho,hb,hd]),([7,63,we,66048,wl,wv,wb],[hbP,ha]),([7,63,we,66048,wd,wv,wb],[hd,hm]),([7,63,we,66048,wd,wb,wi],[hm,hb]),([7,63,we,wR,wf,wl,wb],[h1,hbo]),([7,63,we,wj,wj,wd,wb],[hp,hL,hR,he]),([7,63,we,wj,wC,wf,wd,wb],[ha,hb,hh]),([7,63,we,wj,wC,wd,wb],[hi,hV,hab,hb,hr,hz,hW,hp,he]),([7,63,we,wj,wO,wd,wb],[hb,hd]),([7,63,we,wj,98246,wd,wb],[haZ,hL,hR,he]),([7,63,we,wj,waA,wd,wb],[ha,hc]),([7,63,we,wj,wf,wk,wd],[ha,hc]),([7,63,we,wj,wf,wd,wb],[ha,hc]),([7,63,we,wj,wf,wd,wo],[ha,hc]),([7,63,we,wj,wf,wg,wb],[ha,hc]),([7,63,we,wj,wf,wp,wb],[ha,hc]),([7,63,we,wj,wq,wd,wb],[hj,hc]),([7,63,we,wj,wl,wd,wb],[hh,hq])]
def b179 : List Row := [([7,63,we,wj,wk,wd],[hi,hb,hr]),([7,63,we,wj,wk,wd,wb],[hb,hd,hG,hg]),([7,63,we,wj,waR,wd,wb],[hl,hb,hd]),([7,63,we,wj,wd,wd,wb],[hb,hd]),([7,63,we,wj,wd,wD,wb],[hC,hr,hm,hN,he]),([7,63,we,wj,wd,wv,wb],[hp,hL,hR,he]),([7,63,we,wj,wd,wg,wb],[hb,hd]),([7,63,we,wj,wd,wY,wb],[ha,hc]),([7,63,we,wj,wd,wp,wb],[hb,hd]),([7,63,we,wj,wd,wb],[hi,hb,hr,he,hG,hg]),([7,63,we,wj,wd,wb,wb],[hb,hd,hG,hg]),([7,63,we,wj,wd,wb,wx],[hC,(150,0),hd,hm,ha4,hp,he]),([7,63,we,wj,wd,wb,wu],[hbE,hb,he]),([7,63,we,wj,wd,wb,wE],[hb,hd,hG,hg]),([7,63,we,wj,wd,wb,wo],[hd,hb,hG,hg]),([7,63,we,wj,wd,wb,wa6],[hb,ha4,hR,hr,he]),([7,63,we,wj,wd,wb,wn],[hb,hd]),([7,63,we,wj,wd,wb,wt],[ha,hc]),([7,63,we,wj,wd,wb,w8],[hp,hL,hR,hr,he]),([7,63,we,wj,wd,wb,way],[hb,hd]),([7,63,we,wj,wd,wb,ww],[hb,hd,hG,hg]),([7,63,we,wj,wd,wb,wr],[hb,hd])]
def t174 : BT := .nd (blockTree b178) [7,63,30852,67522,260492,860688,1721376] (blockTree b179)
def t175 : BT := .nd t173 [7,63,30852,65552,860688,1721376,2095165] t174
def b180 : List Row := [([7,63,we,wj,wd,wb,wZ],[hC,hr,hm,hp,hN,he]),([7,63,we,wj,wd,wx],[hL,hr,he]),([7,63,we,wj,wd,wu],[hb,(1024,214609),he]),([7,63,we,wj,wd,wo],[hi,hb,hr,he,hG]),([7,63,we,wj,wd,wa6],[hb,hp,hN,he]),([7,63,we,wj,wg,wb],[hi,(85,0),hb,hr,he,hg]),([7,63,we,wj,wp,wb],[hi,hb,hr,he,hG]),([7,63,we,wj,wb,ww],[(1024,168530),hd,hb,hg]),([7,63,we,67530,wf,wd,wb],[ha,hc]),([7,63,we,waa,wf,wd,wb],[hc,ha]),([7,63,we,waa,wq,wd,wb],[hw,hk,hj]),([7,63,we,waa,wd,wb],[hi,hy,hb,hr,he,hG,(1025,344661)]),([7,63,we,wV,wbu,wd,wb],[hd,hb,(1025,99715),(1025,269713),hbj]),([7,63,we,wV,wbu,wg,wb],[hd,hb,(1025,395688),(1025,400815)]),([7,63,we,wV,wd,wb,wi],[hm,hb]),([7,63,we,wV,wg,wb,wi],[hm,hb]),([7,63,we,wbu,wf,wd,wb],[hc,ha]),([7,63,we,wbu,wf,wg,wb],[hc,ha]),([7,63,we,wbt,75714,wd,wb],[hb,hd,hbp]),([7,63,we,wbt,wd,wb,wi],[hm,hb,ha6]),([7,63,we,75714,wd,wb],[hbI,hd,hbp,he]),([7,63,we,wO,wd,wb,wi],[hm,hb]),([7,63,we,wac,104394,wk,wd],[hb,hd])]
def b181 : List Row := [([7,63,we,wac,wk,wd,wi],[hm,hb]),([7,63,we,wac,wd,wb,wi],[hm,hb]),([7,63,we,104394,wf,wk,wd],[ha,hc]),([7,63,we,104394,wf,wd,wb],[ha,hc,hbj]),([7,63,we,wbf,133119,wf,wd,wb],[hI]),([7,63,we,wbf,wf,wk,wd],[hc,hf]),([7,63,we,wbf,wf,wd,wb],[hc,hf]),([7,63,we,wbf,wf,wg,wb],[hc,ha]),([7,63,we,wbf,wf,waG,wb],[ha,hc]),([7,63,we,wbf,wf,wp,wb],[hc,hf]),([7,63,we,wbf,wq,wd,wb],[hc,hf,hbQ]),([7,63,we,wbf,ws,wd,wb],[hc,hf]),([7,63,we,wbf,wd,wb,wt],[hc,hf]),([7,63,we,133066,wf,wd,wb],[hc,hf]),([7,63,we,133090,wf,wd,wb],[hc,hf]),([7,63,we,137154,wf,wd,wb],[hc,hf,hae]),([7,63,we,149442,wf,wd,wb],[hc,hf]),([7,63,we,149442,ws,wd,wb],[hc,hf,hG]),([7,63,we,168200,wl,wd,wb],[hc,hf]),([7,63,we,168200,wl,wp,wb],[hc,hf]),([7,63,we,169930,wf,wd,wb],[hc,hf,hae]),([7,63,we,169930,wf,wp,wb],[hc,hf])]
def t176 : BT := .nd (blockTree b180) [7,63,30852,102664,104394,860688,1721376] (blockTree b181)
def b182 : List Row := [([7,63,we,wan,wd,wb,wi],[hf,ha]),([7,63,we,wbQ,wf,wd,wb],[hc,hf]),([7,63,we,w7,231370,wd,wb],[hc,hf]),([7,63,we,w7,wd,wb,wi],[hf,ha]),([7,63,we,231370,wf,wd,wb],[hc,hf]),([7,63,we,wao,wl,wd,wb],[hc,hf]),([7,63,we,wao,wk,wd,wi],[hf,ha]),([7,63,we,wao,wd,wL,wi],[ha,hA,hH]),([7,63,we,wao,wd,wb,wi],[hf,ha]),([7,63,we,wao,wd,wb,wau],[hf,ha]),([7,63,we,wao,wg,wb,wi],[hf,ha]),([7,63,we,wao,wp,wb,wi],[hf,ha]),([7,63,we,233533,wd,wb,wi],[hA,h2]),([7,63,we,233535,wd,wb,wi],[hA,hf]),([7,63,we,233728,235458,wd,wb],[hc,hf]),([7,63,we,233728,wd,wb,wi],[hf,ha]),([7,63,we,wf,wq,wd,wL,wi],[hA,ha]),([7,63,we,wf,235458,wd,wb],[hc,hf]),([7,63,we,wf,wl,w0,wk],[h1,hbo]),([7,63,we,wf,wl,w0,wb],[h1,hbo]),([7,63,we,wf,wl,wk,wd],[hc,hf]),([7,63,we,wf,wl,wk,wg],[hc,hf])]
def b183 : List Row := [([7,63,we,wf,wl,wam,wd],[hc,hf]),([7,63,we,wf,wl,wbn,wd],[ha,hH]),([7,63,we,wf,wl,w2,wb],[hc,hf]),([7,63,we,wf,wl,wd,wN,wb],[ha]),([7,63,we,wf,wl,wd,wL],[ha,hH]),([7,63,we,wf,wl,wd,1721344],[hc,hf]),([7,63,we,wf,wl,wd,wb],[hc,hf]),([7,63,we,wf,wl,wd,wb,wQ],[hB,hah]),([7,63,we,wf,wl,wd,waK],[hc,hf]),([7,63,we,wf,wl,wd,waS],[hc,hf]),([7,63,we,wf,wl,wd,waL],[hc,hf]),([7,63,we,wf,wl,wd,1721504],[hc,hf,hcf]),([7,63,we,wf,wl,wd,1721888],[hc,hf]),([7,63,we,wf,wl,wd,wa9],[hc,hf,han]),([7,63,we,wf,wl,wd,wba],[hc,hf]),([7,63,we,wf,wl,wd,wo],[hc,hf]),([7,63,we,wf,wl,wd,wb3],[hc,hf,hcm]),([7,63,we,wf,wl,wH,wb],[hh,hk,hbQ]),([7,63,we,wf,wl,waU,wb],[hc,hf]),([7,63,we,wf,wl,wbV,wb],[hc,hf]),([7,63,we,wf,wl,860698,wb],[hk,hB]),([7,63,we,wf,wl,wD,wv,wb],[hbV,hh,hcq])]
def t177 : BT := .nd (blockTree b182) [7,63,30852,233736,235466,375775,1236463] (blockTree b183)
def t178 : BT := .nd t176 [7,63,30852,196608,198594,860688,1721376] t177
def t179 : BT := .nd t175 [7,63,30852,67522,860688,1721376,2095165] t178
def b184 : List Row := [([7,63,we,wf,wl,wa1,wb],[hc,hf]),([7,63,we,wf,wl,864912,wb],[hc,hf]),([7,63,we,wf,wl,waY,wb],[hc,hf]),([7,63,we,wf,wl,wg,wb],[hc,hf]),([7,63,we,wf,wl,waG,wb],[ha,hc,hbj]),([7,63,we,wf,wl,wI,wb],[hc,hf]),([7,63,we,wf,wl,wp,wb],[hc,hf]),([7,63,we,wf,wl,waP,wb],[hc,hf]),([7,63,we,wf,wl,wb,waV],[h1,hbo]),([7,63,we,wf,235470,wd,wb],[hc,hf]),([7,63,we,wf,235482,wd,wb],[hc,hf]),([7,63,we,wf,235498,wd,wb],[hc,hf]),([7,63,we,wf,wG,wd,wv,wb],[hh,hb]),([7,63,we,wf,wG,wd,wb,wi],[hf,hm]),([7,63,we,wf,251850,wd,wb],[hc,hf]),([7,63,we,wf,w0,wk,wi],[hbo,hM]),([7,63,we,wf,w0,wb,wi],[hbo,hM]),([7,63,we,wf,wk,wat,wd],[ha,hc]),([7,63,we,wf,wk,wd,waj],[hf,hB]),([7,63,we,wf,wk,wd,wi],[hf,ha]),([7,63,we,wf,wk,wd,wau],[hf,ha]),([7,63,we,wf,wk,wg,wi],[hf,ha]),([7,63,we,wf,wk,wp,wi],[hf,ha])]
def b185 : List Row := [([7,63,we,wf,wbn,wd,wi],[ha,hj,hH]),([7,63,we,wf,wat,526335,wd,wb],[ha,hb,hh]),([7,63,we,wf,wat,wd,wb],[ha,hc]),([7,63,we,wf,wat,wg,wb],[ha,hc]),([7,63,we,wf,wat,wp,wb],[ha,hc]),([7,63,we,wf,526290,wd,wb],[hc,ha]),([7,63,we,wf,526306,wd,wb],[hc,hK]),([7,63,we,wf,542658,wd,wb],[ha,hc]),([7,63,we,wf,542658,wg,wb],[ha,hc,haj]),([7,63,we,wf,wax,wd,wb],[ha,hc]),([7,63,we,wf,657346,wd,wb],[hc,hf]),([7,63,we,wf,759754,wd,wb],[hc,hf]),([7,63,we,wf,w2,wb,wi],[hf,ha]),([7,63,we,wf,wd,wD,wL,wi],[hj,ha]),([7,63,we,wf,wd,wv,wN,wu],[ha,hh]),([7,63,we,wf,wd,wv,wb,wQ],[hY,hbI]),([7,63,we,wf,wd,wv,1721888],[hc,hf]),([7,63,we,wf,wd,wN,wb,wu],[hK,hZ,hcL]),([7,63,we,wf,wd,wN,wb,wi],[hf]),([7,63,we,wf,wd,1570877,wb],[hf,ha]),([7,63,we,wf,wd,wL,wU,wi],[hj,ha]),([7,63,we,wf,wd,wL,wi],[ha,hj,hH])]
def t180 : BT := .nd (blockTree b184) [7,63,30852,233736,375807,860688,2095165] (blockTree b185)
def b186 : List Row := [([7,63,we,wf,wd,wL,wau],[ha,hA,hH]),([7,63,we,wf,wd,wL,wbX],[ha,hj,hH]),([7,63,we,wf,wd,1720381,wi],[h3,hbM,hbz,(1024,197653)]),([7,63,we,wf,wd,wU,wb,wi],[hf,hj,ha]),([7,63,we,wf,wd,wU,wi],[h3,hu,hD]),([7,63,we,wf,wd,1721344,wi],[hf,hc]),([7,63,we,wf,wd,wb,wu,wQ],[hK,hZ]),([7,63,we,wf,wd,wb,waj],[hf,hB]),([7,63,we,wf,wd,wb,1964093],[hf,ha]),([7,63,we,wf,wd,wb,w8],[hf,ha]),([7,63,we,wf,wd,wb,2078781],[hf,ha]),([7,63,we,wf,wd,wb,2091069],[hf,ha,hae]),([7,63,we,wf,wd,wb,wQ,wi],[hf]),([7,63,we,wf,wd,wb,2095133],[hf,hK]),([7,63,we,wf,wd,wb,2095149],[hf,ha]),([7,63,we,wf,wd,wb,2095157],[hf,hah]),([7,63,we,wf,wd,wb,2095161],[hf,ha]),([7,63,we,wf,wd,wb,wi],[hf,ha]),([7,63,we,wf,wd,wb,wau],[hf,ha]),([7,63,we,wf,wd,waK,wi],[hf,ha]),([7,63,we,wf,wd,waS,wi],[hf,hP]),([7,63,we,wf,wd,waL,wi],[hf,ha])]
def b187 : List Row := [([7,63,we,wf,wd,wx,wi,2095167],[h2,hbM]),([7,63,we,wf,wd,wx,wi,wbX],[h3,hf]),([7,63,we,wf,wd,1721504,wi],[hf,ha]),([7,63,we,wf,wd,1721632,wi],[hf,ha]),([7,63,we,wf,wd,1721888,wi],[hf,ha]),([7,63,we,wf,wd,wa9,wi],[hf,ha,han]),([7,63,we,wf,wd,wba,wi],[haY,hf]),([7,63,we,wf,wd,wo,wi],[hf,ha]),([7,63,we,wf,wH,wb,wi],[h2,hh]),([7,63,we,wf,waU,wb,wi],[hf,ha]),([7,63,we,wf,wD,wv,wb,wi],[hbV,hbG,hh]),([7,63,we,wf,wD,wv,wu],[hce,hh,(1024,4309),hal,(1025,183637)]),([7,63,we,wf,860816,wb,wi],[hf,ha]),([7,63,we,wf,wa1,wb,wi],[hf,ha]),([7,63,we,wf,waY,wb,wi],[hf,ha]),([7,63,we,wf,883220,wb,wi],[hf,ha]),([7,63,we,wf,wg,wL,wi],[ha,hj,hH]),([7,63,we,wf,wg,wb,waj],[hB,hf]),([7,63,we,wf,wg,wb,wi],[hf,ha]),([7,63,we,wf,wg,wb,wau],[hf,ha]),([7,63,we,wf,waG,wb,wi],[hf,ha]),([7,63,we,wf,wI,wb,wi],[hf,ha])]
def t181 : BT := .nd (blockTree b186) [7,63,30852,233736,860688,1721405,2095165] (blockTree b187)
def t182 : BT := .nd t180 [7,63,30852,233736,860688,1720352,2095165,2097088] t181
def b188 : List Row := [([7,63,we,wf,wp,wb,waj],[hf,hB]),([7,63,we,wf,wp,wb,wi],[hf,ha]),([7,63,we,wf,wp,wb,wau],[hf,ha]),([7,63,we,wf,waP,wb,wi],[hf,ha]),([7,63,we,wf,wb,waV,wi],[hbo,hM]),([7,63,we,wav,wd,wb,wi],[h2,haL]),([7,63,we,wbk,wl,wd,wb],[hc,hf]),([7,63,we,wbk,235470,wd,wb],[hB,ha]),([7,63,we,wbk,wd,wb,wi],[hf,ha]),([7,63,we,wbb,wl,wd,wb],[hc,hf]),([7,63,we,wbb,235482,wd,wb],[hc,hf]),([7,63,we,wbb,wd,wb,wi],[hf,ha]),([7,63,we,waO,wl,wd,wb],[hc,hf]),([7,63,we,waO,235498,wd,wb],[hc,hf]),([7,63,we,waO,wd,wb,wi],[hf,hb]),([7,63,we,233789,wd,wb,wi],[hA,h2]),([7,63,we,wq,wl,wd,wv,wb],[hj,hh]),([7,63,we,wq,wl,wd,wb,wu],[hk,haq,(1024,217681)]),([7,63,we,wq,wl,wd,wb,wi],[hB,(1024,99669)]),([7,63,we,wq,wk,wd,wi],[hj,hf]),([7,63,we,wq,wat,wd,wb],[hj,hc]),([7,63,we,wq,wd,wL,wi],[hj,haM])]
def b189 : List Row := [([7,63,we,wq,wd,wb,wau],[hA,hf]),([7,63,we,wq,wd,wx,wi],[h2,hbz,hc]),([7,63,we,wq,wg,wb,wi],[(1024,599381),hj]),([7,63,we,wq,wp,wb,wi],[hj,hf]),([7,63,we,233864,wd,wb,wi],[hf,ha]),([7,63,we,234248,wl,wd,wb],[hc,hf]),([7,63,we,234248,wd,wv,wb],[hc,hf]),([7,63,we,234248,wd,wb,wi],[hf,ha]),([7,63,we,234760,wd,wb,wi],[hm,ha]),([7,63,we,wl,wbv,wd,wb],[hc,hf]),([7,63,we,wl,wbl,wd,wb],[hc,hf]),([7,63,we,wl,wk,wd,wv],[hq,ha]),([7,63,we,wl,wk,wd,wY],[hc,hf]),([7,63,we,wl,wk,wd,wt],[ha,hq]),([7,63,we,wl,wk,wd,wi],[hB,ha]),([7,63,we,wl,wat,wd,wb],[hq,ha]),([7,63,we,wl,wbe,wd,wb],[hc,hf]),([7,63,we,wl,wd,wv,wN,wb],[ha,hh]),([7,63,we,wl,wd,wv,wb],[hq,ha]),([7,63,we,wl,wd,wv,wu],[ha,hb,hH,hb5,he]),([7,63,we,wl,wd,wY,wb],[hc,hf]),([7,63,we,wl,wd,1068263,wb],[hq,ha])]
def t183 : BT := .nd (blockTree b188) [7,63,30852,233791,860688,1721376,2095165] (blockTree b189)
def b190 : List Row := [([7,63,we,wl,wd,wL,wi],[ha,hb,hH]),([7,63,we,wl,wd,wb,wt],[ha,hq]),([7,63,we,wl,wd,wb,1863671],[ha,hq]),([7,63,we,wl,wd,wb,1928951],[ha,hq]),([7,63,we,wl,wd,wb,wi],[hB,ha]),([7,63,we,wl,wd,wb,wau],[hB,ha]),([7,63,we,wl,wd,wb,2095677],[hB,ha]),([7,63,we,wl,wd,wu,wi],[ha,hb3,hh,hH]),([7,63,we,wl,wD,wv,wb],[haa,(1024,4434),had]),([7,63,we,wl,wv,wg,wb],[hq,ha]),([7,63,we,wl,wv,wp,wb],[ha,hq]),([7,63,we,wl,wg,wY,wb],[hB,ha]),([7,63,we,wl,wg,wb,wt],[hc,ha]),([7,63,we,wl,wg,wb,wi],[hB,ha]),([7,63,we,wl,wY,wp,wb],[ha,hB]),([7,63,we,wl,wY,wb,ww],[hI,hB]),([7,63,we,wl,wp,wb,wt],[ha,hq]),([7,63,we,wl,wp,wb,wi],[hB,ha]),([7,63,we,wG,wd,wv,wb],[hd,hb]),([7,63,we,wG,wd,wb,wi],[hb,hm]),([7,63,we,wbv,243658,wd,wb],[hc,hf]),([7,63,we,wbv,wd,wb,wi],[hf,ha])]
def b191 : List Row := [([7,63,we,wbl,wd,wb,wi],[hf,ha]),([7,63,we,260108,wd,wb,wi],[hf,ha]),([7,63,we,260236,wd,wb,wi],[hf,ha]),([7,63,we,260364,wd,wb,wi],[hf,ha]),([7,63,we,ws,wk,wd,wi],[hf,ha]),([7,63,we,ws,wat,wd,wb],[hD,ha]),([7,63,we,ws,wd,wL,wi],[hD,ha]),([7,63,we,ws,wd,wb,wi],[hf,ha]),([7,63,we,ws,wd,wb,wau],[hf,ha]),([7,63,we,ws,wg,wb,wi],[hf,ha]),([7,63,we,ws,wp,wb,wi],[hf,ha]),([7,63,we,wa8,wd,wb,wi],[hj,hf]),([7,63,we,wbG,wd,wb,wi],[hD,hB]),([7,63,we,waH,wd,wb,wi],[hm,hb,hg]),([7,63,we,wk,wd,wn,wi],[hm,hb]),([7,63,we,wk,wd,wt,wi],[ha,hf]),([7,63,we,wat,wbe,wd,wb],[ha,hc]),([7,63,we,wat,759754,wd,wb],[hq,ha]),([7,63,we,wat,wd,wb,wn],[hb,hd]),([7,63,we,wat,wd,wb,wt],[ha,hc]),([7,63,we,waM,wax,wd,wb],[hb,hd]),([7,63,we,waM,wd,wb,wi],[hm,hb])]
def t184 : BT := .nd (blockTree b190) [7,63,30852,250120,251850,860688,1721376] (blockTree b191)
def t185 : BT := .nd t183 [7,63,30852,235466,860688,1234989,1721376] t184
def t186 : BT := .nd t182 [7,63,30852,233736,1236463,1720352,2095165] t185
def t187 : BT := .nd t179 [7,63,30852,233736,235466,860816,1721376] t186
def t188 : BT := .nd t172 [7,63,18370,233736,860688,1721376,2066299] t187
def t189 : BT := .nd t157 [7,63,1986,555140,758024,860688,1721376] t188
def b192 : List Row := [([7,63,we,wax,wd,wb,wn],[hb,hd]),([7,63,we,wbe,759754,wd,wb],[hc,hf]),([7,63,we,wbe,wd,wb,wi],[hf,ha]),([7,63,we,wa7,wd,wb,wi],[hm,hb]),([7,63,we,wd,wv,wb,wbN],[hb,hq]),([7,63,we,wd,wv,wb,waj],[hq,hB]),([7,63,we,wd,wv,wu,wn],[hb,hZ,hj,hR,(1024,279557)]),([7,63,we,wd,wY,wb,waj],[hB,hf]),([7,63,we,wd,waz,wb,wi],[hm,hb]),([7,63,we,wd,wL,1823016,wi],[hb,hj,hR,hg]),([7,63,we,wd,wL,wn,wi],[hb,hj,hR,hg]),([7,63,we,wd,wL,wt,wi],[ha,hH]),([7,63,we,wd,wb,wo,wi],[hm,hb,hG,hg]),([7,63,we,wd,wb,1822760,wi],[hb,hai,hA,hR]),([7,63,we,wd,wb,1823016,wi],[hb,hai,hj,hR]),([7,63,we,wd,wb,1823784,wi],[hm,hb,hg]),([7,63,we,wd,wb,wn,wi],[hm,hb,hg]),([7,63,we,wd,wb,wn,wau],[hm,hb,hg]),([7,63,we,wd,wb,wa5,wi],[hj,hm]),([7,63,we,wd,wb,wbN,wi],[hb,hB]),([7,63,we,wd,wb,w3,wi],[hp,hm]),([7,63,we,wd,wb,waX,wi],[ha,hf]),([7,63,we,wd,wb,waj,wt],[hf,ha])]
def b193 : List Row := [([7,63,we,wd,wb,waj,wi],[hB,ha]),([7,63,we,wd,wb,waj,wau],[hB,ha]),([7,63,we,wd,wb,1863360,wi],[hf,hj]),([7,63,we,wd,wb,wt,wi],[ha,hf]),([7,63,we,wd,wb,wt,wau],[ha,hf]),([7,63,we,wd,wb,wbs,wi],[ha,hf]),([7,63,we,wd,wb,1863671,wi],[ha,hf]),([7,63,we,wd,wb,waD,wi],[ha,hf]),([7,63,we,wd,wb,wbd,wi],[hb,hm]),([7,63,we,wd,wb,w8],[hm,hp,hbh,he,hG,hg]),([7,63,we,wd,wb,way,wi],[hb,hm]),([7,63,we,wd,wx,wn,wi],[hbh,hP,hai,hd]),([7,63,we,wd,wu,wn,wi],[hb,hcc,hZ,hR,he]),([7,63,we,wd,wo,wi],[hm,hp,hbh,he,hG,hg]),([7,63,we,wd,wn,ww,wi],[hm,hb,hg]),([7,63,we,wg,wb,wn,wi],[hm,hb]),([7,63,we,wg,wb,wt,wi],[hf,ha]),([7,63,we,wp,waz,wb,wi],[hb,hm]),([7,63,we,wp,wb,wn,wi],[hm,hb]),([7,63,we,wp,wb,wt,wi],[ha,hf]),([7,63,we,wb,wn,ww,wi],[hm,hb,hg]),([7,63,we,wn,ww,wi],[hbi,(1024,1361),hap,hg])]
def t190 : BT := .nd (blockTree b192) [7,63,30852,860688,1721376,1861685,1863671] (blockTree b193)
def b194 : List Row := [([7,63,wJ,wf,wd,wb,wi],[h2,hh]),([7,63,wbm,wf,wl,wd,wb],[hc,hf]),([7,63,wbm,wf,wd,wb,wi],[hf,hat]),([7,63,30862,wf,wl,wd,wb],[hB,hh]),([7,63,waQ,wf,wl,wd,wb],[hc,hf]),([7,63,waQ,wf,wd,wb,wi],[hf,ha]),([7,63,wz,wF,wf,wl,wd,wb],[hbH,hh]),([7,63,wz,wF,wf,wd,wb,wi],[hbH,hh]),([7,63,wz,wF,wf,wd,wu],[hbW,hI,(1024,2261),(1024,214115),(1025,178517)]),([7,63,wz,wf,wl,wg,wb],[hac,hB,had]),([7,63,wz,wf,wg,wb,wi],[(1024,599381),hc,he]),([7,63,31108,wf,wl,wd,wb],[hc,hf]),([7,63,31108,wf,wd,wb,wi],[hf,ha]),([7,63,31364,wf,wl,wd,wb],[hc,hf]),([7,63,31364,wf,wd,wb,wi],[hf,ha]),([7,63,wF,wf,wl,wg,wb],[ha,hJ,hH,haf,hde,hae]),([7,63,wF,wf,wg,wb,wu],[ha,hj,haq,hH,he]),([7,63,wF,wf,wg,wb,wi],[hh,hJ,hj,hH]),([7,63,wF,wf,wg,wu],[ha,hI,hE,hal,he]),([7,63,wm,wj,wO,wd,wb],[hb,hd]),([7,63,wm,wj,wf,wg,wb],[ha,hc]),([7,63,wm,wj,wd,wg,wb],[hb,hd])]
def b195 : List Row := [([7,63,wm,wj,wg,wb],[hi,hb,hr,he,hg]),([7,63,wm,wO,wd,wb,wi],[hm,hb]),([7,63,wm,wf,wl,wg,wb],[hc,hf]),([7,63,wm,wf,wg,wb,wi],[hf,ha]),([7,63,wm,wd,wg,wb,wi],[hm,hb]),([7,63,wm,wd,wb,wr,wi],[hm,hb]),([7,63,wm,wg,wb,wi],[hm,hp,hbh,he,hg]),([7,63,66048,wf,wl,wg,wb],[hc,hf]),([7,63,wj,wO,wf,wd,wb],[ha,hc]),([7,63,wj,wO,wd,wb],[hi,hb,hr,he,hG,hg]),([7,63,wj,wf,ws,wd,wb],[ha,hc]),([7,63,wj,wf,wd,wg,wb],[ha,hc]),([7,63,wj,wf,wd,wb,wr],[ha,hc]),([7,63,wj,wf,wg,wb],[hi,hC,ha,hk,he,hg]),([7,63,wj,wd,wg,wb],[hi,hb,hr,he,hG]),([7,63,wj,wd,wb,wE],[hz,hs,hn,hG,haj]),([7,63,wj,wd,wb,wr],[hi,hb,hr,he,hg]),([7,63,wj,wg,wb],[hi,haU]),([7,63,wV,wbu,wd,wg,wb],[hd,hb,(1025,99715),hbj]),([7,63,wV,wd,wg,wb,wi],[hm,hb]),([7,63,wbu,wf,wd,wg,wb],[hc,ha]),([7,63,wO,wf,wl,wd,wb],[hc,hf])]
def t191 : BT := .nd (blockTree b194) [7,63,65536,67522,860688,1721376,2066299] (blockTree b195)
def t192 : BT := .nd t190 [7,63,30854,233736,235466,860688,1721376] t191
def b196 : List Row := [([7,63,96900,wf,wl,wd,wb],[hc,hf]),([7,63,wbf,waW,wf,wd,wb],[ha,hc]),([7,63,wbf,wf,ws,wd,wb],[hc,hf]),([7,63,wbf,wf,wd,wg,wb],[hc,ha]),([7,63,wbf,wf,wd,wb,wr],[hc,hf]),([7,63,149442,wf,ws,wd,wb],[hc,hf]),([7,63,waW,wf,wl,wd,wb],[hc,hf]),([7,63,waW,wf,wd,wb,wi],[hf,ha]),([7,63,w7,231370,wd,wb,wr],[hc,hf]),([7,63,w7,wd,wb,wr,wi],[hf,ha]),([7,63,231370,wf,wd,wb,wr],[hc,hf]),([7,63,wao,260236,wd,wb,wi],[hf,hu]),([7,63,wao,wd,wg,wb,wi],[hf,ha]),([7,63,wao,wd,wb,wr,wi],[hf,ha]),([7,63,wf,wl,wG,ws,wd,wb],[ha,hct,hh]),([7,63,wf,wl,ws,wk,wd],[hc,hf,ha7]),([7,63,wf,wl,ws,wd,wb],[hc,hf,ha7]),([7,63,wf,wl,ws,wp,wb],[hc,hf,ha7]),([7,63,wf,wl,wk,wd,wg],[hc,hf]),([7,63,wf,wl,wk,wd,wr],[hc,hf]),([7,63,wf,wl,waZ,wd,wb],[hc,hf]),([7,63,wf,wl,w2,wb,wr],[hc,hf]),([7,63,wf,wl,wd,wg,wb],[hc,hf])]
def b197 : List Row := [([7,63,wf,wl,wd,wI,wb],[hc,hf]),([7,63,wf,wl,wd,wb,waX],[hc,hf,ha7]),([7,63,wf,wl,wd,wb,wr],[hc,hf]),([7,63,wf,wl,wd,wb,wa2],[hc,hf]),([7,63,wf,wl,wd,wb,wa3],[hc,hf]),([7,63,wf,wl,wd,wb,wa4],[hs,haw]),([7,63,wf,wl,wD,wg,wb],[hk,hB,had]),([7,63,wf,wl,wv,wg,wb],[ha,hJ,hH]),([7,63,wf,wl,wg,wp,wb],[ha,hB]),([7,63,wf,wl,wg,wb,wE],[hh,hB]),([7,63,wf,wl,wg,wb,ww],[hbg,hB]),([7,63,wf,wl,wg,wb,wr],[ha,hB]),([7,63,wf,wl,wp,wb,wr],[hc,hf]),([7,63,wf,wl,wb,wE,ww],[hn,hB]),([7,63,wf,260236,wd,wb,wi],[hf,hu]),([7,63,wf,ws,wk,wd,wi],[hf,hu]),([7,63,wf,ws,wat,wd,wb],[hu,ha]),([7,63,wf,ws,wd,wL,wi],[hu,ha]),([7,63,wf,ws,wd,wb,waj],[hf,ha,ha7]),([7,63,wf,ws,wd,wb,wi],[hf,hu]),([7,63,wf,ws,wd,wb,wau],[hf,hu]),([7,63,wf,ws,wp,wb,wi],[hf,hu])]
def t193 : BT := .nd (blockTree b196) [7,63,233736,235466,860688,1047452,1721376] (blockTree b197)
def b198 : List Row := [([7,63,wf,wk,wd,wr,wi],[hf,ha]),([7,63,wf,wat,waZ,wd,wb],[ha,hc]),([7,63,wf,wat,wd,wg,wb],[ha,hc]),([7,63,wf,wat,wd,wb,wr],[ha,hc]),([7,63,wf,542658,wd,wg,wb],[ha,hc,hg]),([7,63,wf,waZ,wd,wb,wi],[hf,ha]),([7,63,wf,w2,wb,wr,wi],[hf,ha]),([7,63,wf,860176,wg,wb,wi],[hf,ha]),([7,63,wf,wd,882836,wb,wi],[hf,ha]),([7,63,wf,wd,wg,wL,wi],[ha,hj,hH]),([7,63,wf,wd,wg,wb,waj],[hB,hf]),([7,63,wf,wd,wg,wb,wi],[hf,ha]),([7,63,wf,wd,wg,wb,wau],[hf,ha]),([7,63,wf,wd,waT,wb,wi],[hf,hu]),([7,63,wf,wd,wI,wb,wi],[hf,ha]),([7,63,wf,wd,wL,wr,wi],[ha,hj,hH]),([7,63,wf,wd,wb,waX,wi],[hf,hu]),([7,63,wf,wd,wb,waj,wr],[hf,hB]),([7,63,wf,wd,wb,wr,wi],[hf,ha]),([7,63,wf,wd,wb,wr,wau],[hf,ha]),([7,63,wf,wd,wb,wa2,wi],[hf,ha]),([7,63,wf,wd,wb,wa3,wi],[hf,ha])]
def b199 : List Row := [([7,63,wf,wD,wg,wb,wi],[h2,hc,he]),([7,63,wf,wv,wg,wb,wu],[ha,hcL,he]),([7,63,wf,wv,wg,wb,wi],[hh,hJ,hj,hH]),([7,63,wf,wv,wg,wu],[ha,hcz,he,hal]),([7,63,wf,wg,wp,wb,wi],[hf,ha]),([7,63,wf,wg,wb,wE,wi],[hf,ha]),([7,63,wf,wg,wb,ww,wi],[hf,ha]),([7,63,wf,wg,wb,wr,wi],[hf,ha]),([7,63,wf,wp,wb,wr,wi],[hf,ha]),([7,63,wf,wb,wE,ww,wi],[haw,hn]),([7,63,wq,wd,wg,wb,wi],[h2,hj]),([7,63,wq,wd,wb,wr,wi],[hj,hf]),([7,63,wl,ws,wd,wY,wb],[hc,hf]),([7,63,wl,ws,wd,wb,wn],[ha,hc,hg]),([7,63,wl,ws,wd,wb,wt],[ha,hc]),([7,63,wl,wd,wv,wg,wb],[hq,ha]),([7,63,wl,wd,wv,wb,wr],[hq,ha]),([7,63,wl,wd,wg,wY,wb],[hc,hf]),([7,63,wl,wd,wg,wb,wt],[hc,ha]),([7,63,wl,wd,wg,wb,wi],[hB,ha]),([7,63,wl,wd,wY,waT,wb],[hc,hf]),([7,63,wl,wd,wY,wb,wr],[hB,ha])]
def t194 : BT := .nd (blockTree b198) [7,63,233736,860688,1721376,2082683,2095165] (blockTree b199)
def t195 : BT := .nd t193 [7,63,233736,375775,860688,883348,2095165] t194
def t196 : BT := .nd t192 [7,63,96388,233736,860688,1721376,2095165] t195
def b200 : List Row := [([7,63,wl,wd,wb,wr,wi],[hB,ha]),([7,63,wl,wv,wg,wb],[hi,hh,hq,had,ht]),([7,63,ws,wd,wb,wE,wi],[hf,ha]),([7,63,ws,wd,wb,wn,wi],[hu,hf,hg]),([7,63,ws,wd,wb,wt,wi],[hf,ha]),([7,63,ws,wd,wb,wr,wi],[hf,hu]),([7,63,wd,wg,wb,wn,wi],[hm,hb]),([7,63,wd,wg,wb,wt,wi],[hf,ha]),([7,63,wd,wb,wE,wn,wi],[haw,hn]),([7,63,wd,wb,wn,w3,wi],[hu,haw]),([7,63,wd,wb,wn,wr,wi],[hm,hb,hg]),([7,63,wd,wb,wt,wr,wi],[ha,hf]),([7,191,we,wF,wf,wd,wb],[hc,ha,(1025,435793)]),([7,191,we,wf,wl,wd,wb],[hB,ha]),([7,191,we,wf,wd,wb,wi],[hf,ha]),([7,319,we,wf,wl,wd,wb],[hc,hf]),([7,319,we,wf,wd,wb,wi],[hf,ha]),([7,575,we,wf,wl,wd,wb],[hc,hf]),([7,575,we,wf,wd,wv,wb],[hc,hf]),([7,575,we,wf,wd,wb,wi],[hf,ha]),([7,wap,we,wf,wl,wd,wb],[ha,hH]),([7,wap,we,wf,wd,wb,wi],[ha,hcB]),([7,wh,we,wJ,wf,wd,wb],[hI,hA,hY])]
def b201 : List Row := [([7,wh,we,wz,wf,wl,wd,wb],[hh,hag]),([7,wh,we,wz,wf,wd,wv,wb],[(144,0),h3,hh]),([7,wh,we,wz,wf,wd,wb,wi],[hf,hag]),([7,wh,we,wf,wav,wd,wb],[hI,hY,hbS]),([7,wh,we,wf,wq,wl,wd,wb],[hI,hct]),([7,wh,we,wf,wq,wd,wv,wb],[hh,hcu]),([7,wh,we,wf,wq,wd,wb,wu],[hK]),([7,wh,we,wf,wq,wd,wb,wi],[hf,hA]),([7,wh,we,wf,wd,wH,wb],[hh,h0,hA,hY]),([7,wh,we,wf,wd,wD,wv,wb],[ha,hb,hh]),([7,wh,we,wf,wd,wD,wb,wi],[hf,hm]),([7,wh,we,wf,wd,wb,wbj],[hI,hK,hA,hY,haA,hS]),([7,wh,we,wf,wd,wb,wx,wu],[hh,hbC,hbB,(1024,164885),hZ]),([7,wh,we,wf,wd,wb,wx,wi],[ha,hav]),([7,wh,we,wf,wd,wb,wi,wZ],[hf,hm,hh]),([7,wh,we,wf,wd,wb,2097149],[hI,hA,hY,(1025,197992)]),([7,wh,we,wf,wH,wb],[hh,hbs,haA,hS]),([7,wh,we,wf,wD,wv,wb],[haD,hx,(149,0),ha,hbs,hk,hah,hu,hbw,(1024,165460),hz,hcu,hcG,(1024,427011),hD,(1025,183637)]),([7,wh,wJ,wf,wd,wb],[haz,hI,haA,hS]),([7,wh,wz,wF,wf,wd,wb],[(6,0),(105,0),(114,0),(137,0),ha,haz,(1024,348514),hW,h0,hb8,hc,(1024,427013),(1025,178517)]),([7,4159,6082,we,wf,wd,wb],[ha,hc]),([7,4159,we,wf,wl,wd,wb],[hc,hf])]
def t197 : BT := .nd (blockTree b200) [7,2047,30852,30911,32710,233736,860688,1721376] (blockTree b201)
def b202 : List Row := [([7,4287,we,wf,wl,wd,wb],[hB,ha]),([7,8255,10178,we,wf,wd,wb],[ha,hc]),([7,16447,waJ,we,wf,wd,wb],[ha,hc]),([7,16447,we,wf,wl,wd,wb],[hc,hf]),([7,16447,we,wf,wd,wb,wi],[hf,ha]),([7,we,wm,wA,wj,wd,wb],[hb,hd]),([7,we,wm,wA,wd,wb,wi],[hm,hb]),([7,we,wm,wd,wb,wi,wZ],[hm,hR]),([7,we,wA,wj,wf,wd,wb],[ha,hc]),([7,we,wA,wj,wd,wb],[(6,0),hb,hr,he,hG,hg]),([7,we,wA,wf,wl,wd,wb],[hc,hf]),([7,we,wA,wf,wd,wb,wi],[hf,ha]),([7,we,wA,wd,wb,wi],[(6,0),(18,0),hm,hp,hbh,he,hG,(1025,180821)]),([7,we,66111,wf,wl,wd,wb],[hc,hf]),([7,we,131135,wbf,wf,wd,wb],[ha,hc]),([7,we,131135,wf,wl,wd,wb],[ha,hH]),([7,we,131135,wf,wd,wb,wi],[ha,hf]),([7,we,wao,233535,wd,wb,wi],[ha,hf]),([7,we,wao,wd,wb,wi,wZ],[hf,hH]),([7,we,233535,wf,wd,wb,wi],[ha,hf]),([7,we,wf,wq,wl,wG,wd,wb],[ha,hct,hh]),([7,we,wf,wq,wl,wk,wd],[ha,hH,ha7])]
def b203 : List Row := [([7,we,wf,wq,wl,wg,wb],[ha,hH]),([7,we,wf,wq,wl,wp,wb],[ha,hH,ha7]),([7,we,wf,wq,wk,wd,wi],[ha,hf]),([7,we,wf,wq,wat,wd,wb],[ha,hH]),([7,we,wf,wq,wd,wL,wi],[ha,hH]),([7,we,wf,wq,wd,wb,waj],[ha,hf,ha7]),([7,we,wf,wq,wd,wb,wi],[ha,hf]),([7,we,wf,wq,wd,wb,wau],[ha,hf]),([7,we,wf,wq,wg,wb,wi],[ha,hf]),([7,we,wf,wq,wp,wb,wi],[ha,hf]),([7,we,wf,wk,wd,wi,wZ],[hf,hH]),([7,we,wf,524351,wat,wd,wb],[ha,hc]),([7,we,wf,524351,wd,wb,wi],[hf,ha]),([7,we,wf,wd,wL,wi,wZ],[hH,ha]),([7,we,wf,wd,wb,waj,wZ],[hf,hB]),([7,we,wf,wd,wb,wQ,wi,wZ],[hY]),([7,we,wf,wd,wb,wi,wZ],[hf,hH]),([7,we,wf,wd,wb,wi,2097096],[hf,hH]),([7,we,wf,wg,wb,wi,wZ],[hf,hH]),([7,we,wf,wp,wb,wi,wZ],[hf,hH]),([7,we,wq,wl,wd,wY,wb],[ha,hH,ha7]),([7,we,wq,wl,wd,wb,wt],[ha,hc])]
def t198 : BT := .nd (blockTree b202) [7,30852,233736,233791,235466,860688,1721376] (blockTree b203)
def t199 : BT := .nd t197 [7,4159,30852,233736,860688,1721376,2095165] t198
def b204 : List Row := [([7,we,wq,wd,wY,wb,wi],[ha,hf]),([7,we,wq,wd,wb,wt,wi],[hf,hj]),([7,we,wq,wd,wb,wi,wZ],[h2,haM]),([7,we,ws,wd,wb,wi,wZ],[hf,hH]),([7,we,wd,wb,wn,wi,wZ],[hm,hR,hg]),([7,we,wd,wb,wt,wi,wZ],[hf,hH]),([7,wf,wq,wl,ws,wd,wb],[ha,hc,ha7]),([7,wf,wq,wl,wd,wg,wb],[ha,hH,ha7]),([7,wf,wq,wl,wd,wb,wr],[ha,hH]),([7,wf,wq,ws,wd,wb,wi],[ha,hf]),([7,wf,wq,wd,wg,wb,wi],[ha,hf]),([7,wf,wq,wd,wb,wr,wi],[ha,hf]),([7,wf,ws,wd,wb,wi,wZ],[hf,hu]),([7,wf,wd,wg,wb,wi,wZ],[hf,hH]),([7,wf,wd,wb,wr,wi,wZ],[hf,hH]),([7,wq,wl,ws,wd,wb],[hct,ha,ha7]),([8,0,63,wc,we,wm,wd,wb],[(136,0),hb,hd]),([8,0,63,wc,we,wf,wk,wd],[ha,hc]),([8,0,63,wc,we,wf,wd,wb],[ha,hc]),([8,0,63,wc,we,wf,wp,wb],[ha,hc]),([8,0,63,wc,we,wd,wb,wt],[ha,hc]),([8,0,63,wc,wf,wd,wb,wr],[ha,hc])]
def b205 : List Row := [([8,2,63,wc,wh,we,wf,wd,wb],[(280,0),hI,hA,haa,hk]),([8,2,63,wc,we,wm,wd,wb],[(136,0),hp,hr,he]),([8,2,63,wc,we,wf,wk,wd],[hh,hk]),([8,2,63,wc,we,wf,wd,wb],[hh,hk,he]),([8,2,63,wc,we,wf,wd,wbj],[hh,hk,he]),([8,2,63,wc,we,wf,wd,wx],[(81,0),hk,hJ,haa,h2,he]),([8,2,63,wc,we,wf,wH,wb],[hh,hk]),([8,2,63,wc,we,wf,wg,wb],[hh,hk,he]),([8,2,63,wc,we,wf,wp,wb],[hh,hk,he]),([8,2,63,wc,we,wav,wd,wb],[hh,hk]),([8,2,63,wc,we,wq,wd,wb],[hA,hk]),([8,2,63,wc,we,ws,wd,wb],[hD,hh,he]),([8,2,63,wc,we,wd,wb,wn],[hp,hr,hg]),([8,2,63,wc,we,wd,wb,wt],[hh,hk,he]),([8,2,63,wc,wJ,wf,wd,wb],[hh,hk]),([8,2,63,wc,wf,ws,wd,wb],[hu,hh,he]),([8,2,63,wc,wf,wd,wg,wb],[hh,hk,he]),([8,2,63,wc,wf,wd,wb,wr],[hh,hk,he]),([8,2,63,wh,we,wf,wd,wb],[hac,haa,h2]),([8,2,63,we,wf,wl,wd,wb],[hcI,hh,he,hbQ]),([8,2,63,we,wf,wd,wb,wi],[h2,hh,he]),([8,2,wh,we,wf,wd,wb],[hh,hI,haA,hS])]
def t200 : BT := .nd (blockTree b204) [8,0,63,30852,233736,860688,1721376,2095165] (blockTree b205)
def b206 : List Row := [([8,4,63,wc,wh,we,wf,wd,wb],[ha,h0,hb,haE]),([8,4,63,wc,we,wm,wd,wb],[hd,hb]),([8,4,63,wc,we,wf,wk,wd],[hc,ha]),([8,4,63,wc,we,wf,wd,wb],[hc,ha]),([8,4,63,wc,we,wf,wd,waK],[hc,ha]),([8,4,63,wc,we,wf,waU,wb],[hc,ha]),([8,4,63,wc,we,wf,wg,wb],[ha,hc]),([8,4,63,wc,we,wf,wp,wb],[hc,ha]),([8,4,63,wc,we,wbk,wd,wb],[hc,ha]),([8,4,63,wc,we,wq,wd,wb],[hj,hc]),([8,4,63,wc,we,wl,wd,wb],[h5,hl,hw,hQ,hX,hq,ha]),([8,4,63,wc,we,ws,wd,wb],[hc,ha,hcK]),([8,4,63,wc,we,wd,wb,wn],[hd,hb,hg]),([8,4,63,wc,we,wd,wb,wt],[hc,ha]),([8,4,63,wc,wz,wf,wd,wb],[h0,hc]),([8,4,63,wc,wf,ws,wd,wb],[ha5,ha,hbS]),([8,4,63,wc,wf,wd,wg,wb],[hc,ha]),([8,4,63,wc,wf,wd,wb,wr],[ha,hc]),([8,4,63,wae,we,wf,wd,wb],[hc,ha]),([8,4,63,we,wf,wl,wd,wb],[hB,ha]),([8,4,63,we,wf,wd,wb,wi],[hf,ha]),([8,4,wc,we,wz,wf,wd,wb],[h5,hX,ha,hc,hcK])]
def b207 : List Row := [([8,4,wc,we,wf,wd,wb,wZ],[h5,ho,hl,hw,hQ,hH,hc]),([8,6,63,wc,we,wf,wd,wb],[hI,hk,he]),([8,8,63,wc,wh,we,wf,wd,wb],[ha,haa,hah,hat,hbu,hh]),([8,8,63,wc,we,wm,wd,wb],[hd,hb]),([8,8,63,wc,we,wf,wk,wd],[ha,hc,h4]),([8,8,63,wc,we,wf,wd,wb],[ha,hc,h4]),([8,8,63,wc,we,wf,wd,waS],[ha,hc]),([8,8,63,wc,we,wf,wbV,wb],[ha,hc,h4]),([8,8,63,wc,we,wf,wg,wb],[ha,hc,h4]),([8,8,63,wc,we,wf,wp,wb],[ha,hc]),([8,8,63,wc,we,wq,wd,wb],[hj,hc]),([8,8,63,wc,we,wl,wd,wb],[h5,hw,hX,haa,ha,h4]),([8,8,63,wc,we,ws,wd,wb],[hbU,ha,h4]),([8,8,63,wc,we,wd,wb,wn],[hb,hd,h4,hg]),([8,8,63,wc,we,wd,wb,wt],[ha,hc,h4]),([8,8,63,wc,wbm,wf,wd,wb],[ha,hc]),([8,8,63,wc,wf,ws,wd,wb],[ha5,ha]),([8,8,63,wc,wf,wd,wg,wb],[ha,hc]),([8,8,63,wc,wf,wd,wb,wr],[ha,hc,h4]),([8,8,63,1994,we,wf,wd,wb],[ha,hc]),([8,8,63,we,wf,wl,wd,wb],[hc,ha]),([8,8,63,we,wf,wd,wb,wi],[hf,ha,h4])]
def t201 : BT := .nd (blockTree b206) [8,4,1986,30852,233736,233791,860688,1721376] (blockTree b207)
def t202 : BT := .nd t200 [8,4,63,128,1986,233736,860688,1721376] t201
def t203 : BT := .nd t199 [7,30852,233791,860688,860735,1721376,2095165] t202
def t204 : BT := .nd t196 [7,63,235466,860688,1721376,1863415,2066299] t203
def b208 : List Row := [([8,8,wc,we,wf,wd,wb,wZ],[h5,ho,hl,hQ,hX,hH,hc,h4]),([8,10,63,wc,we,wf,wd,wb],[hk,hh,h4,he]),([8,10,63,wc,we,wl,wd,wb],[h5,hw,hh,hq,had,h4]),([8,10,63,we,wf,wl,wd,wb],[hcI,hh,had]),([8,12,63,wc,we,wf,wd,wb],[hc,ha,h4]),([8,12,63,wc,we,ws,wd,wb],[ha,hc,ha6]),([8,12,63,wc,wf,ws,wd,wb],[ha5,ha,ha6]),([8,16,63,wc,wh,we,wf,wd,wb],[ha,hbw,hb,hh]),([8,16,63,wc,we,wm,wd,wb],[hd,hb]),([8,16,63,wc,we,wf,wk,wd],[hc,ha]),([8,16,63,wc,we,wf,wd,wb],[hc,ha]),([8,16,63,wc,we,wf,wd,waL],[hc,ha]),([8,16,63,wc,we,wf,wD,wb],[hbw,hc]),([8,16,63,wc,we,wf,wg,wb],[hc,ha]),([8,16,63,wc,we,wf,wp,wb],[ha,hc]),([8,16,63,wc,we,wbb,wd,wb],[hc,ha]),([8,16,63,wc,we,wq,wd,wb],[hj,hc]),([8,16,63,wc,we,wl,wd,wb],[h5,hw,hQ,hX,hq,ha]),([8,16,63,wc,we,ws,wd,wb],[hD,ha]),([8,16,63,wc,we,wd,wb,wn],[hd,hb,hS]),([8,16,63,wc,we,wd,wb,wt],[hc,ha]),([8,16,63,wc,waQ,wf,wd,wb],[hc,ha]),([8,16,63,wc,wf,ws,wd,wb],[hu,ha])]
def b209 : List Row := [([8,16,63,wc,wf,wd,wb,wr],[hc,ha]),([8,16,63,waw,we,wf,wd,wb],[hc,ha]),([8,16,63,we,wf,wl,wd,wb],[hB,ha]),([8,16,63,we,wf,wd,wb,wi],[hf,ha]),([8,16,wc,we,wf,wq,wd,wb],[h5,ho,hl,hw,hQ,hX,ha,haM]),([8,16,wc,we,wf,wd,wD,wb],[h5,hl,hX,ha,hH]),([8,16,wc,we,wf,wd,wb,wZ],[h5,ho,hl,hw,hQ,hH,hc]),([8,18,63,wc,we,wf,wd,wb],[hk,hh,he]),([8,20,63,wc,we,wf,wd,wb],[ha,hc]),([8,20,63,wc,we,wf,wg,wb],[ha,hc]),([8,20,63,wc,wf,wd,wg,wb],[ha,hc]),([8,24,63,wc,we,wf,wd,wb],[hc,ha,h4]),([8,31,63,wc,we,wf,wk,wd],[hk,hf,ha,hq]),([8,31,63,wc,we,wf,wd,wb],[hk,hf,ha,hq,he]),([8,32,63,1024,wc,we,wf,wd,wb],[ha,hK,hz,hT,hb,hcB,hbv,hc8,hd,hc]),([8,32,63,wc,wc,we,wf,wd,wb],[ho,ha,hz,hT,hb,hq,hc]),([8,32,63,wc,w6,we,wf,wd,wb],[h5,hl,hw,hQ,hX,hbJ,hK,hq,hc]),([8,32,63,wc,wh,we,wf,wd,wb],[hc,hK,hz,hT,hd,hbT]),([8,32,63,wc,we,wF,wf,wd,wb],[hw,ha,hT,hb,hq,hc]),([8,32,63,wc,we,wm,wd,wb],[hC,hd,hm,hcA,h7]),([8,32,63,wc,we,wf,wl,wd,wb],[hQ,ha,hc,hz,hT,hq]),([8,32,63,wc,we,wf,wk,wd],[hC,hc,hf,hq,ham,h7])]
def t205 : BT := .nd (blockTree b208) [8,16,63,1986,233736,860688,883348,1721376] (blockTree b209)
def b210 : List Row := [([8,32,63,wc,we,wf,wd,wb],[hC,hc,hf,hq,ham,h7]),([8,32,63,wc,we,wf,wd,wb,wu],[hn,hb,hM,ha,hq,hc]),([8,32,63,wc,we,wf,wd,wb,wi],[ha,hB,hz,hT,hb,hc]),([8,32,63,wc,we,wf,wd,wu],[hi,hC,hE,h3,hu,hD,he,ham,h7]),([8,32,63,wc,we,wf,wbi,wb],[hC,hc,hf,hq,h7]),([8,32,63,wc,we,wf,wg,wb],[hC,hc,hf,hq,h7]),([8,32,63,wc,we,wf,wp,wb],[hC,hc,hf,hq,ham]),([8,32,63,wc,we,waO,wd,wb],[hC,hc,hf,hq]),([8,32,63,wc,we,wq,wd,wb],[hC,hc,hf,hd]),([8,32,63,wc,we,wl,wd,wb],[h5,hC,hw,hX,hq,hB,ham,h7]),([8,32,63,wc,we,ws,wd,wb],[hc,hD,h7]),([8,32,63,wc,we,wd,wb,wn],[hC,hd,hm,hq,hS]),([8,32,63,wc,we,wd,wb,wt],[hC,hc,hf,ham,h7]),([8,32,63,wc,wbc,wf,wd,wb],[hC,hc,hf,hq,ham]),([8,32,63,wc,wf,ws,wd,wb],[hu,hc,ham,h7]),([8,32,63,wc,wf,wd,wg,wb],[hC,hc,hf,hq,ham]),([8,32,63,wc,wf,wd,wb,wr],[hC,hc,hf,hq,h7]),([8,32,63,w6,we,wf,wd,wb],[hc,hf,hK,hq]),([8,32,63,we,wf,wl,wd,wb],[hB,hc,ham,h7]),([8,32,63,we,wf,wd,wb,wi],[hf,ha,hc,ham,h7]),([8,32,wc,we,wf,wq,wd,wb],[h5,hv,hw,hX,hc,hf,ham,h7]),([8,32,wc,we,wf,wd,wb,wZ],[h5,hv,hl,hQ,hc,hf,hq,ham,h7])]
def b211 : List Row := [([8,34,63,wc,we,wf,wd,wb,wu],[hbq,ha,hbb,hj,hb9,haa,hbT,hk]),([8,34,63,wc,we,wf,wd,wu],[hC,hE,haF,hh,hal,he,ham,h7]),([8,36,63,wc,we,wf,wd,wb],[hC,hc,hf,hq,ham,h7]),([8,40,63,wc,we,wf,wd,wb],[hC,hc,hf,haa,h4,ham]),([8,40,63,wc,we,wd,wb,wn],[hC,hd,hm,haa,hci,h4,hS]),([8,47,63,wc,we,wf,wd,wb],[hC,hk,hf,hE,hq,he]),([8,47,63,wc,we,wf,wp,wb],[hC,hk,hf,hE,hq,(1025,1221),he]),([8,48,63,wc,we,wf,wd,wb],[hC,hc,hf,hq,ham,h7]),([8,55,63,wc,we,wf,wd,wb],[hC,hk,hf,hE,haa,he]),([8,55,63,wc,we,wd,wb,wt],[hC,hk,hf,hE,he]),([8,55,wc,we,wf,wd,wb],[hi,hy,ha,hk,he,ht,hg]),([8,55,wc,we,wf,wd,wb,wt],[hl,ha,hc]),([8,55,wc,we,wd,wb,wt],[hi,ha,hk,he,ht,hg]),([8,59,63,wc,we,wf,wd,wb],[hC,hac,hf,hE,hq,he]),([8,59,63,wc,wf,wd,wb,wr],[hC,hk,hf,hE,hq,(1025,1219),he]),([8,61,63,wc,we,wf,wd,wb],[hk,haa,h2]),([8,61,63,wc,we,wf,wd,wb,wi],[hh,h3,hb,hk,hcI]),([8,61,63,we,wf,wd,wb,wi],[h2,hh,hk,(1025,1379)]),([8,63,63,wc,wc,we,wf,wd,wb],[hh,hJ,hj,hE,hq,hc]),([8,63,63,wc,wh,we,wf,wd,wb],[hc,hd,hk]),([8,63,63,wc,we,wF,wf,wd,wb],[hI,hJ,hj,hE,hq,hc]),([8,63,63,wc,we,wm,wd,wb],[hr,hm,hN,he])]
def t206 : BT := .nd (blockTree b210) [8,34,63,1986,30852,233736,860688,1721376] (blockTree b211)
def t207 : BT := .nd t205 [8,32,63,1986,30852,233736,860688,862162,1721376] t206
def b212 : List Row := [([8,63,63,wc,we,wf,wk,wd],[hk,hf,hq]),([8,63,63,wc,we,wf,wd,wv,wb],[hk,hJ,hj,ha,hE,hq]),([8,63,63,wc,we,wf,wd,wb],[hk,hf,hE,hq,he]),([8,63,63,wc,we,wf,wd,wb,wu],[ha,hbq,hk,hj,hq]),([8,63,63,wc,we,wf,wd,wb,wi],[hh,hk,hJ,hB,haF,hj]),([8,63,63,wc,we,wf,wd,wx],[hc,hf,hq,hk,he]),([8,63,63,wc,we,wf,wd,wu],[hC,hE,haF,hh,hal,he]),([8,63,63,wc,we,wf,wg,wb],[hk,hf,hE,hq,he]),([8,63,63,wc,we,wf,wp,wb],[hk,hf,hE,hq,he]),([8,63,63,wc,we,wq,wd,wb],[hk,hf,hE,hd]),([8,63,63,wc,we,wl,wd,wb],[(48,0),(52,0),hC,haa,hB,had]),([8,63,63,wc,we,ws,wd,wb],[hbU,hc,he]),([8,63,63,wc,we,wd,wb,wn],[hr,hm,hq,hS]),([8,63,63,wc,we,wd,wb,wt],[hk,hf,hE,he]),([8,63,63,wc,wf,ws,wd,wb],[ha5,hc,he]),([8,63,63,wc,wf,wd,wg,wb],[hk,hf,hE,hq,he]),([8,63,63,wc,wf,wd,wb,wr],[hk,hf,hE,hq,he]),([8,63,63,we,wf,wl,wd,wb],[hk,hB,had]),([8,63,63,we,wf,wd,wb,wi],[h2,hh,hc,he]),([8,63,wP,wc,wh,we,wf,wd,wb],[h5,h0,ha,hb,hI,hb8]),([8,63,wP,wc,wh,wf,wd,wb],[hi,hv,hV,(146,0),hab,haH,(234,0),hn,hb8,hW,h0,he]),([8,63,wP,wc,we,wf,wd,wb],[h5,ha,hc]),([8,63,wP,wc,wf,wd,wb],[hi,hv,hy,(114,0),hn,hb8,he,hg])]
def b213 : List Row := [([8,63,264,wc,wh,we,wf,wd,wb],[ha,hA,hah,hat,hbu,hh,hcu,haa]),([8,63,264,wc,we,wf,wd,wb],[h5,ha,hc,h4]),([8,63,319,wc,we,wf,wd,wb],[h5,hk,hf,hE,hcu,hq,he]),([8,63,528,wc,wh,we,wf,wd,wb],[h5,ha,hbw,hb,hh,hcG]),([8,63,528,wc,we,wf,wd,wb],[h5,ha,hc]),([8,63,575,wc,we,wf,wd,wb],[h5,hC,hw,hk,hf,hE,hcG,hq,he]),([8,63,wW,wc,wh,we,wf,wd,wb],[hbJ,h3,hK,hz,hT,hcB]),([8,63,wW,wc,we,wf,wd,wb],[hi,h5,hv,(81,0),hV,(146,0),haH,(234,0),ha,hu,hc,hD,ham,h7]),([8,63,wap,wc,we,wf,wd,wb],[hi,(6,0),h5,hy,hw,hV,hab,haH,ha,hu,haF,hz,hW,hh,hE,hcB,hc,hD,he]),([8,63,wc,wh,wh,we,wf,wd,wb],[]),([8,63,wc,wh,w1,we,wf,wd,wb],[hl,ha,hb,hh,hdd,(1024,409603)]),([8,63,wc,wh,waF,we,wf,wd,wb],[hl,ha,hb,hh,haY,h9]),([8,63,wc,wh,waN,we,wf,wd,wb],[hl,ha,hb,hh]),([8,63,wc,wh,we,we,wf,wd,wb],[hl,ha,hb,hh,hD]),([8,63,wc,wh,we,wz,wf,wd,wb],[ho,hw,hQ,hbJ,hac,h0,hcd,hd,h9]),([8,63,wc,wh,we,wM,wf,wd,wb],[hn,h9]),([8,63,wc,wh,we,wm,wf,wd,wb],[hw,ha,hb,hh]),([8,63,wc,wh,we,wm,wd,wb],[hi,hy,hw,hV,hO,hab,haH,haI,hb,hr,hz,hW,hp,he]),([8,63,wc,wh,we,waA,wf,wd,wb],[hw,ha,hh]),([8,63,wc,wh,we,wf,wf,wd,wb],[hw,ha,hu,hh]),([8,63,wc,wh,we,wf,wq,wd,wb],[ho,hQ,hbJ,hc,hj,hk]),([8,63,wc,wh,we,wf,wG,wd,wb],[hb,hP])]
def t208 : BT := .nd (blockTree b212) [8,63,191,1986,30852,233736,860688,1721376] (blockTree b213)
def b214 : List Row := [([8,63,wc,wh,we,wf,wk,wd],[hi,hy,hV,hO,hU,ha2,haH,ha,hk,hu,hh,hD]),([8,63,wc,wh,we,wf,wk,wd,wb],[hbk,hbJ,ha,hb,hh,hc9,hca]),([8,63,wc,wh,we,wf,waR,wd,wb],[hQ,ha,hb,hh]),([8,63,wc,wh,we,wf,wd,wd,wb],[hQ,ha,hb,hh]),([8,63,wc,wh,we,wf,wd,wD,wb],[ho,hw,hX,hbJ,hc,hk,hbw,hd]),([8,63,wc,wh,we,wf,wd,wN,wb],[hc7]),([8,63,wc,wh,we,wf,wd,wg,wb],[hl,hQ,hX,ha,hb,hh]),([8,63,wc,wh,we,wf,wd,wY,wb],[hw,ha,hbu,hah,hu,hh,hcu,hcv]),([8,63,wc,wh,we,wf,wd,wp,wb],[hQ,hau,ha,hb,hh]),([8,63,wc,wh,we,wf,wd,wb],[hi,hy,hV,hO,hab,haH,haI,ha,hk,hu,hz,hW,hh,hD,he]),([8,63,wc,wh,we,wf,wd,wb,wb],[hX,ha,hz,hW,hb,hh]),([8,63,wc,wh,we,wf,wd,wb,wx],[ho,hw,hbJ,(284,0),hc,haE,hd]),([8,63,wc,wh,we,wf,wd,wb,wy],[ha,h3,hb]),([8,63,wc,wh,we,wf,wd,wb,wE],[hX,ha,hz,hh,hK,hT,hb,hbv,hD]),([8,63,wc,wh,we,wf,wd,wb,wn],[hw,hX,ha,hu,hcb,hW,hb,hh,(1024,329202)]),([8,63,wc,wh,we,wf,wd,wb,wt],[hw,(284,0),ha,hh,hD]),([8,63,wc,wh,we,wf,wd,wb,ww],[hX,ha,ha8,hI,(1024,165460),hz,hb,hdh]),([8,63,wc,wh,we,wf,wd,wb,wr],[hl,(284,0),ha,hu,hb,hh]),([8,63,wc,wh,we,wf,wd,wb,wQ],[hh,hk]),([8,63,wc,wh,we,wf,wd,wb,wi],[ha,hb,hh,hk]),([8,63,wc,wh,we,wf,wd,wx],[hi,(26,0),(61,0),hy,hw,hV,hO,hab,(229,0),hJ,hk,hu,hai,hD,hcw,he]),([8,63,wc,wh,we,wf,wd,wy],[hi,(61,0),hy,hV,hO,hab,h3,ha3,hu,hD,hcw,he])]
def b215 : List Row := [([8,63,wc,wh,we,wf,wp,wb],[hi,hy,hV,hO,ha2,haH,haI,ha,hk,hu,hz,hh,hD,he]),([8,63,wc,wh,we,wf,wb,ww],[hab,hW,hM,hca,hS]),([8,63,wc,wh,we,wq,wd,wb],[hi,(18,0),hy,hab,hX,haH,hj,hk,hz,hW,hA,h9,hal]),([8,63,wc,wh,we,wG,wd,wb],[hi,hy,hab,haH,haI,hb,haa,hz,hW,hA,h9,hcw]),([8,63,wc,wh,we,ws,wd,wb],[hy,hD,hu,ha,he]),([8,63,wc,wh,we,wd,wb,wn],[hi,hy,hV,hQ,hab,hU,haH,haI,hb,hr,hu,hp,hD]),([8,63,wc,wh,we,wd,wb,wt],[hi,hy,hV,hab,hU,haI,(229,0),ha,hk,hz,hW,hh,he]),([8,63,wc,wh,wf,ws,wd,wb],[hy,hu,ha,hD,he]),([8,63,wc,wh,wf,wd,wg,wb],[hi,hy,hx,hw,hV,hO,hab,haH,haI,ha,hk,hu,hz,hh,he]),([8,63,wc,wh,wf,wd,wb,wE],[hab,hz,hn,hc9,haA,haG]),([8,63,wc,wh,wf,wd,wb,wr],[hi,hy,hx,hV,hab,hU,(229,0),ha,hk,hW,hh,he]),([8,63,wc,w1,we,wm,wd,wb],[hw,hb,hd]),([8,63,wc,w1,we,wf,wk,wd],[ho,ha,hc]),([8,63,wc,w1,we,wf,wd,wb],[ho,ha,hc]),([8,63,wc,w1,we,wf,wd,wa9],[ho,ha,hc]),([8,63,wc,w1,we,wf,wa1,wb],[ho,ha,hc]),([8,63,wc,w1,we,wf,wg,wb],[ho,ha,hc]),([8,63,wc,w1,we,wf,wp,wb],[ho,ha,hc]),([8,63,wc,w1,we,wq,wd,wb],[hj,hc]),([8,63,wc,w1,we,ws,wd,wb],[hD,ha]),([8,63,wc,w1,we,wd,wb,wn],[ho,hb,hd,ht,hg]),([8,63,wc,w1,we,wd,wb,wt],[ho,ha,hc])]
def t209 : BT := .nd (blockTree b214) [8,63,1986,2047,30852,233736,883348,1721376] (blockTree b215)
def t210 : BT := .nd t208 [8,63,1986,2047,30852,233736,260492,860688,1721376] t209
def t211 : BT := .nd t207 [8,63,63,1986,30852,233736,235466,860688,1721376] t210
def b216 : List Row := [([8,63,wc,w1,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,w1,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,w1,wf,wg,wb],[hi,ho,hC,hF,hy,hx,ha,hk,he,hg]),([8,63,wc,4100,we,wf,wd,wb],[ho,hc,ha]),([8,63,wc,4100,we,wq,wd,wb],[hj,hc,haG]),([8,63,wc,4104,we,wf,wd,wb],[ho,ha,hc,h4]),([8,63,wc,4159,we,wf,wd,wb],[hv,ho,hk,hf,hE,hq,he]),([8,63,wc,waF,we,wm,wd,wb],[hw,hb,hd,hdb,hdc]),([8,63,wc,waF,we,wf,wk,wd],[ha,hc,haJ,haO]),([8,63,wc,waF,we,wf,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,waF,we,wf,wd,wba],[ho,ha,hc]),([8,63,wc,waF,we,wf,wg,wb],[ha,hc]),([8,63,wc,waF,we,wf,wp,wb],[ha,hc,haJ,haO]),([8,63,wc,waF,we,wq,wd,wb],[ho,hj,hc,haO]),([8,63,wc,waF,we,wbv,wd,wb],[ho,ha,hc]),([8,63,wc,waF,we,ws,wd,wb],[ho,ha,hc]),([8,63,wc,waF,we,wd,wb,wn],[hb,hd,haJ,hg,haO]),([8,63,wc,waF,we,wd,wb,wt],[ha,hc,haJ,haO]),([8,63,wc,waF,wf,ws,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,waF,wf,wd,wg,wb],[ha,hc]),([8,63,wc,waF,wf,wd,wb,wr],[ha,hc,haJ,haO]),([8,63,wc,8196,we,wf,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,8208,we,wf,wd,wb],[ha,hc,haJ,haO])]
def b217 : List Row := [([8,63,wc,12288,we,wf,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,wX,we,wf,wk,wd],[ha,hc,(1025,1231)]),([8,63,wc,wX,we,wf,wd,wb],[ha,hc,ht]),([8,63,wc,wX,wf,wk,wd],[hi,hy,hx,hO,hn,hdk]),([8,63,wc,wX,wf,wk,wd,wb],[hn,hs,ht,hg]),([8,63,wc,wX,wf,wd,wb],[hi,hy,hx,hn,hdk,he,ht,hg]),([8,63,wc,waN,we,wm,wd,wb],[ho,hw,hb,hd]),([8,63,wc,waN,we,wf,wk,wd],[ho,ha,hc]),([8,63,wc,waN,we,wf,wd,wb],[ho,ha,hc]),([8,63,wc,waN,we,wf,waY,wb],[ho,ha,hc]),([8,63,wc,waN,we,wf,wg,wb],[ho,ha,hc]),([8,63,wc,waN,we,wf,wp,wb],[ho,ha,hc]),([8,63,wc,waN,we,wq,wd,wb],[ho,hj,hc]),([8,63,wc,waN,we,wbl,wd,wb],[ho,ha,hc]),([8,63,wc,waN,we,ws,wd,wb],[ho,hD,ha]),([8,63,wc,waN,we,wd,wb,wn],[ho,hb,hd,hg]),([8,63,wc,waN,we,wd,wb,wt],[ho,ha,hc]),([8,63,wc,waN,wf,ws,wd,wb],[ho,hu,ha]),([8,63,wc,waN,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,waN,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,16388,we,wf,wd,wb],[ho,ha,hc]),([8,63,wc,16416,we,wf,wd,wb],[ho,hF,hc,hf,hq,ham,h7])]
def t212 : BT := .nd (blockTree b216) [8,63,1986,8255,30852,233736,860688,1721376] (blockTree b217)
def b218 : List Row := [([8,63,wc,20480,we,wf,wd,wb],[ho,ha,hc]),([8,63,wc,20480,we,wd,wb,wn],[ho,hb,hd,hg]),([8,63,wc,w9,we,wf,wd,wb],[ha,hc]),([8,63,wc,w9,we,wf,wp,wb],[ha,hc]),([8,63,wc,w9,wf,wd,wp,wb],[ha,hc]),([8,63,wc,w9,wf,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,w9,wf,wp,wb],[hi,hy,hx,ha,hk,he,ht]),([8,63,wc,24576,we,wf,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,waf,we,wf,wd,wb],[ha,hc]),([8,63,wc,waf,we,wd,wb,wt],[ha,hc]),([8,63,wc,waf,wf,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,waf,wf,wd,wb,wt],[hl,hau,ha,hc]),([8,63,wc,waf,wd,wb,wt],[hi,hU,ha2,ha,hk,he,ht,hg]),([8,63,wc,30724,we,wf,wd,wb],[ha,hc]),([8,63,wc,we,we,wm,wd,wb],[hw,hb,hd]),([8,63,wc,we,we,wf,wk,wd],[ha,hc]),([8,63,wc,we,we,wf,wd,wb],[ha,hc]),([8,63,wc,we,we,wf,wg,wb],[ha,hc]),([8,63,wc,we,we,wf,wp,wb],[ha,hc]),([8,63,wc,we,we,wq,wd,wb],[hj,hc]),([8,63,wc,we,we,ws,wd,wb],[ha,hc]),([8,63,wc,we,we,wd,wb,wn],[hb,hd,hg])]
def b219 : List Row := [([8,63,wc,we,wJ,wf,wd,wb],[hI,hk]),([8,63,wc,we,wbm,wf,wd,wb],[hc,ha,h4]),([8,63,wc,we,waQ,wf,wd,wb],[hc,ha]),([8,63,wc,we,wbc,wf,wd,wb],[hx,hc,hf,hq,ham,h7]),([8,63,wc,we,wz,wF,wf,wd,wb],[hI,hc,hJ,hj,hE,hq]),([8,63,wc,we,wz,wM,wf,wd,wb],[hbJ,hac,hd]),([8,63,wc,we,wz,wm,wd,wb],[hv,hw,hbN,hm,hN,he]),([8,63,wc,we,wz,wf,wl,wd,wb],[hw,(152,0),hQ,hh,hc,hJ,hq]),([8,63,wc,we,wz,wf,wk,wd],[hv,hac,hf,hq]),([8,63,wc,we,wz,wf,wd,wv,wb],[(192,0),hac,hcs,hbI,hJ,hj,ha,hE,hq]),([8,63,wc,we,wz,wf,wd,wb],[hv,hac,hf,hE,hq,he]),([8,63,wc,we,wz,wf,wd,wb,wu],[ha,hbq,hz,hac,hj,hq,(1024,348163),hbT]),([8,63,wc,we,wz,wf,wd,wb,wi],[hac,hh,hJ,hB,haF,hj]),([8,63,wc,we,wz,wf,wd,wx],[hv,hw,hac,hf,hcd,hq,he]),([8,63,wc,we,wz,wf,wd,wu],[hv,hF,hx,hE,haF,hh,hal,he]),([8,63,wc,we,wz,wf,wg,wb],[hv,hac,hf,hE,hq,he]),([8,63,wc,we,wz,wf,wp,wb],[hv,hac,hf,hE,hq,he]),([8,63,wc,we,wz,wq,wd,wb],[hv,hX,hac,hf,hE,hd]),([8,63,wc,we,wz,wl,wd,wb],[hv,hF,(100,0),hx,(116,0),hq,hB,hh,had]),([8,63,wc,we,wz,ws,wd,wb],[hv,hac,hf,hE,hq,he,hcK]),([8,63,wc,we,wz,wa8,wd,wb],[hv,hX,hac,hf,hE,hd]),([8,63,wc,we,wz,wd,wb,wn],[hv,hQ,hbN,hm,hq,hS])]
def t213 : BT := .nd (blockTree b218) [8,63,1986,30852,30852,860688,1721376,1863415] (blockTree b219)
def t214 : BT := .nd t212 [8,63,1986,16447,30852,233736,860688,1721376] t213
def b220 : List Row := [([8,63,wc,we,wM,wf,wd,wb],[hi,hV,hO,haH,haI,ha,hz,hW,hc,hcs,hbI]),([8,63,wc,we,39375,wf,wd,wb],[ha,hc,hg]),([8,63,wc,we,39375,wf,wb],[ha8,h1,hM,hg,hS]),([8,63,wc,we,wm,wm,wd,wb],[hl,hb,hd]),([8,63,wc,we,wm,wA,wd,wb],[hv,hl,(100,0),hw,hr,hm,hN,he]),([8,63,wc,we,wm,wO,wd,wb],[hl,hb,hd]),([8,63,wc,we,wm,waA,wd,wb],[hl,ha,hc]),([8,63,wc,we,wm,wf,wk,wd],[hl,ha,hc]),([8,63,wc,we,wm,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wm,wf,wd,wo],[hl,ha,hc]),([8,63,wc,we,wm,wf,wg,wb],[hl,ha,hc]),([8,63,wc,we,wm,wf,wY,wb],[ha,hc,hcJ]),([8,63,wc,we,wm,wf,wp,wb],[hl,ha,hc]),([8,63,wc,we,wm,wq,wd,wb],[hl,hj,hc]),([8,63,wc,we,wm,ws,wd,wb],[hl,ha,hc]),([8,63,wc,we,wm,wk,wd],[hi,hl,hy,hx,hO,hb,hr]),([8,63,wc,we,wm,wk,wd,wb],[hl,hb,hd,hG,hg]),([8,63,wc,we,wm,waR,wd,wb],[hl,hw,hb,hd]),([8,63,wc,we,wm,wd,wd,wb],[hl,hb,hd]),([8,63,wc,we,wm,wd,wD,wb],[hv,hl,hx,hr,hm,hN,he]),([8,63,wc,we,wm,wd,wg,wb],[hl,hb,hd]),([8,63,wc,we,wm,wd,wY,wb],[hl,ha,hc])]
def b221 : List Row := [([8,63,wc,we,wm,wd,wb],[hi,hl,hy,hx,hb,hr,he,hG,hg]),([8,63,wc,we,wm,wd,wb,wb],[hl,hb,hd,hG,hg]),([8,63,wc,we,wm,wd,wb,wx],[hv,hl,hx,hbl,hd,hm,ha4,hp,he]),([8,63,wc,we,wm,wd,wb,wE],[hl,hb,hd,hG,hg]),([8,63,wc,we,wm,wd,wb,wo],[hl,hb,hd,hG,hg]),([8,63,wc,we,wm,wd,wb,wn],[hl,hb,hd,hg]),([8,63,wc,we,wm,wd,wb,wt],[hl,hau,ha,hc]),([8,63,wc,we,wm,wd,wb,way],[hl,hb,hd]),([8,63,wc,we,wm,wd,wb,ww],[hl,hb,hd,hG,hg]),([8,63,wc,we,wm,wd,wb,wr],[hl,hb,hd]),([8,63,wc,we,wm,wd,wb,wi],[hl,hp,hL,hR,hr,he]),([8,63,wc,we,wm,wd,wx],[hl,hx,hL,hr,he]),([8,63,wc,we,wm,wd,wo],[hi,hl,hy,hx,hb,hr,he,hG,hg]),([8,63,wc,we,wm,wg,wb],[hi,hF,(86,0),hl,hy,hx,hb,hr,he,hg]),([8,63,wc,we,wm,wp,wb],[hi,hl,hy,hx,hb,hr,he,hG]),([8,63,wc,we,wm,wb,ww],[hl,(1024,168530),hd,hb,hg,hS]),([8,63,wc,we,waq,wf,wd,wb],[hl,ha,hc,h4]),([8,63,wc,we,waq,wd,wD,wb],[hv,hl,hx,hr,hm,hN,he]),([8,63,wc,we,waq,wd,wb],[hi,haD,hl,hy,hx,hb,hr,h4,he,hG,hg]),([8,63,wc,we,waE,wf,wd,wb],[hl,hc,ha]),([8,63,wc,we,waE,wq,wd,wb],[hl,hQ,hj,hc]),([8,63,wc,we,waE,wd,wb],[hi,haD,hl,hy,hx,hV,haR,hb,hr,he,hG,hS])]
def t215 : BT := .nd (blockTree b220) [8,63,1986,30852,65536,860688,1236463,1721376] (blockTree b221)
def b222 : List Row := [([8,63,wc,we,wA,wd,wb],[hi,hak,haD,hv,(61,0),hC,har,hl,hy,hV,hQ,hab,haB,hd,hr,(1025,335253),hS]),([8,63,wc,we,wV,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wV,wf,wg,wb],[hl,ha,hc]),([8,63,wc,we,wV,wd,wg,wb],[hb,hd]),([8,63,wc,we,wV,wd,wb],[hi,hy,hx,hb,hr,he,ht,hg]),([8,63,wc,we,wV,wg,wb],[hi,hF,hy,hx,hb,hr,he,hg]),([8,63,wc,we,wbt,wf,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,we,wbt,ws,wd,wb],[hD,ha,ha6,hbp]),([8,63,wc,we,wbt,wd,wb],[hi,hl,hy,hx,hb,hr,h9,he,hG,hg]),([8,63,wc,we,wO,wf,wd,wb],[ha,hc]),([8,63,wc,we,wO,wd,wb],[hi,hF,hx,hb,hr,he,hg]),([8,63,wc,we,wac,wf,wk,wd],[hl,ha,hc,(1025,1234)]),([8,63,wc,we,wac,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wac,wk,wd],[hi,hy,hx,hO,hb,hr]),([8,63,wc,we,wac,wk,wd,wb],[hb,hd,ht,hg]),([8,63,wc,we,wac,wd,wb],[hi,hy,hx,hb,hr,he,ht,hg]),([8,63,wc,we,waA,wf,wk,wd],[hl,ha,hc]),([8,63,wc,we,waA,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,waA,wf,wd,wn],[ha,hc,hcH,hbj]),([8,63,wc,we,waA,wf,wg,wb],[hl,ha,hc]),([8,63,wc,we,waA,wf,waG,wb],[hl,ha,hc]),([8,63,wc,we,waA,wf,wp,wb],[hl,ha,hc])]
def b223 : List Row := [([8,63,wc,we,waA,ws,wd,wb],[hl,hD,ha]),([8,63,wc,we,waA,wd,wb,wn],[ha,hc,hg]),([8,63,wc,we,waA,wd,wb,wt],[hl,ha,hc]),([8,63,wc,we,131080,wf,wd,wb],[hl,ha,hc,h4]),([8,63,wc,we,131104,wf,wd,wb],[hl,hx,hc,hf,ham,h7]),([8,63,wc,we,131104,wq,wd,wb],[hj,hc,hal,haG]),([8,63,wc,we,131135,wf,wd,wb],[hv,hl,hk,hf,hE,he]),([8,63,wc,we,135168,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,147456,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,147456,ws,wd,wb],[hl,hD,ha,hG]),([8,63,wc,we,waW,wf,wd,wb],[ha,hc]),([8,63,wc,we,168200,wf,wd,wb],[hl,hw,ha,hc]),([8,63,wc,we,168200,wf,wp,wb],[hl,hw,ha,hc,hch]),([8,63,wc,we,wan,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wan,wd,wb],[hi,hy,hx,ha,hk,he,hG,hg]),([8,63,wc,we,wan,wd,wb,ww],[ha,hc,hG,hg]),([8,63,wc,we,wan,wb,ww],[ha8,h1,hM,hg,hS]),([8,63,wc,we,w7,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,w7,wd,wb],[hi,hy,hx,ha,hk,he,hG,hg]),([8,63,wc,we,w7,wd,wb,wr],[ha,hc]),([8,63,wc,we,wao,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wao,wd,wb],[hi,haD,hy,hx,ha,hk,he,ht,hg])]
def t216 : BT := .nd (blockTree b222) [8,63,1986,30852,131072,233791,860688,1721376] (blockTree b223)
def t217 : BT := .nd t215 [8,63,1986,30852,65599,233736,860688,1721376] t216
def t218 : BT := .nd t214 [8,63,1986,30852,30911,860688,1721376,1863415] t217
def t219 : BT := .nd t211 [8,63,1986,4096,233736,260492,860688,1721376] t218
def t220 : BT := .nd t204 [8,8,1986,30852,233736,233791,860688,1721376] t219
def b224 : List Row := [([8,63,wc,we,wf,wf,wk,wd],[hl,ha,hc]),([8,63,wc,we,wf,wf,wd,wb],[hl,ha,hc]),([8,63,wc,we,wf,wf,wg,wb],[hl,ha,hc]),([8,63,wc,we,wf,wf,wp,wb],[hl,ha,hc]),([8,63,wc,we,wf,wav,wd,wb],[hw,hh,hk]),([8,63,wc,we,wf,wbk,wd,wb],[hw,hc,ha]),([8,63,wc,we,wf,wbb,wd,wb],[hl,hw,hc,ha]),([8,63,wc,we,wf,waO,wd,wb],[hw,hO,hc,hf,ham]),([8,63,wc,we,wf,wq,wl,wd,wb],[hh,hB,haM,hc]),([8,63,wc,we,wf,wq,wG,wd,wb],[hk,hj,haM,hs]),([8,63,wc,we,wf,wq,wk,wd],[hv,hw,hQ,hk,hf]),([8,63,wc,we,wf,wq,wd,wv,wb],[hQ,hX,hh,hA,hE,hcv,hc]),([8,63,wc,we,wf,wq,wd,wb],[hv,hw,hk,hf,hE]),([8,63,wc,we,wf,wq,wd,wb,wu],[ha,hbq,hk,hj,hcc]),([8,63,wc,we,wf,wq,wd,wb,wi],[hh,hA,hk,haF]),([8,63,wc,we,wf,wq,wd,wx],[hv,hc,hf,hai,hk,he]),([8,63,wc,we,wf,wq,wd,wu],[hv,hx,hE,hh,haF,hb7,hal,he]),([8,63,wc,we,wf,wq,wg,wb],[hv,ho,hF,hw,hk,hf,hE]),([8,63,wc,we,wf,wq,wp,wb],[hv,hw,hk,hf,hE]),([8,63,wc,we,wf,wG,wd,wb],[hi,hC,hab,hb,ha,hk,hbF,hB,hai,hcc,hz,hW,hj,hb7,(1024,328818),hq]),([8,63,wc,we,wf,wbv,wd,wb],[hl,ha,hc,haJ,haO]),([8,63,wc,we,wf,wbl,wd,wb],[hl,hw,ha,hc]),([8,63,wc,we,wf,ws,wk,wd],[ha,hc])]
def b225 : List Row := [([8,63,wc,we,wf,ws,wg,wb],[ha,hc]),([8,63,wc,we,wf,ws,wp,wb],[ha,hc]),([8,63,wc,we,wf,wa8,wd,wb],[hv,hF,hx,hac,hf,hE]),([8,63,wc,we,wf,waH,wd,wb],[ha,hc,hg]),([8,63,wc,we,wf,w0,wk],[hi,hy,hx,hU,hM,(1024,347496)]),([8,63,wc,we,wf,w0,wk,wd],[ha,hc,(1025,1236)]),([8,63,wc,we,wf,w0,wk,wb],[hM,h1,ht,hg]),([8,63,wc,we,wf,w0,wd,wb],[ha,hc,hg]),([8,63,wc,we,wf,w0,wb],[hi,hy,hx,hM,(1024,347496),he,ht,hg]),([8,63,wc,we,wf,361307,wd,wb],[ha,hc]),([8,63,wc,we,wf,374813,wd],[hx,hO,ha,hh,hE,hal,he]),([8,63,wc,we,wf,374813,wd,wb],[ha,hj,haq,hH,hc]),([8,63,wc,we,wf,wk,wk,wd],[ha,hc]),([8,63,wc,we,wf,wk,wam,wd],[haR,hc,hf,ha,hq]),([8,63,wc,we,wf,wk,392159,wd],[ha,hc,(1025,1231)]),([8,63,wc,we,wf,wk,506847,wd],[ha,hc,(1025,1234)]),([8,63,wc,we,wf,wk,waR,wd],[hQ,ha,hc]),([8,63,wc,we,wf,wk,wd],[hi,hy,hx,hO,ha,hk]),([8,63,wc,we,wf,wk,wd,wd],[ha,hc]),([8,63,wc,we,wf,wk,wd,wD],[hv,hl,hO,hk,hf,hq]),([8,63,wc,we,wf,wk,wd,wg],[ha,hc]),([8,63,wc,we,wf,wk,wd,900063],[ha,hc,(1025,1236)])]
def t221 : BT := .nd (blockTree b224) [8,63,1986,30852,233736,260492,860688,1721376] (blockTree b225)
def b226 : List Row := [([8,63,wc,we,wf,wk,wd,wp],[ha,hc]),([8,63,wc,we,wf,wk,wd,wb],[ha,hc,ht,hg]),([8,63,wc,we,wf,wk,wd,wx],[hv,haR,hc,hf,haq,hh,hq,he]),([8,63,wc,we,wf,wk,wd,wE],[ha,hc,ht,hg]),([8,63,wc,we,wf,wk,wd,wn],[ha,hc,ht]),([8,63,wc,we,wf,wk,wd,wt],[hl,hau,ha,hc]),([8,63,wc,we,wf,wk,wd,ww],[ha,hc,ht,hg]),([8,63,wc,we,wf,wk,wd,wr],[ha,hc]),([8,63,wc,we,wf,wk,wd,wi],[hh,hj,hH,hk,he]),([8,63,wc,we,wf,wk,wd,2097151],[ha,hc]),([8,63,wc,we,wf,wk,wg],[hi,hF,hy,hx,hO,ha,hk]),([8,63,wc,we,wf,wk,wg,wb],[ha,hc,hg]),([8,63,wc,we,wf,wk,wp],[hi,hy,hx,hO,ha,hk,hg]),([8,63,wc,we,wf,wk,wp,wb],[ha,hc,ht,hg]),([8,63,wc,we,wf,wk,wb,ww],[hM,h1,hg]),([8,63,wc,we,wf,wk,ww],[(1024,183877),h1,hca,hg,hS]),([8,63,wc,we,wf,wam,wd],[hi,hak,(18,0),har,hy,hx,hax,haN,hc,hk]),([8,63,wc,we,wf,wam,wd,wb],[hbm,hc,hf,ha,hq,hbq,he]),([8,63,wc,we,wf,392159,wd,wb],[ha,hc]),([8,63,wc,we,wf,506847,wd,wb],[ha,hc,hg]),([8,63,wc,we,wf,waR,wd,wb],[hw,ha,hc]),([8,63,wc,we,wf,waR,wg,wb],[hw,ha,hc])]
def b227 : List Row := [([8,63,wc,we,wf,524304,wd,wb],[hw,hc,ha]),([8,63,wc,we,wf,524320,wd,wb],[hw,hO,hc,hf,hq,ham,h7]),([8,63,wc,we,wf,524351,wd,wb],[hv,hl,hw,hk,hf,hE,hq,he]),([8,63,wc,we,wf,532480,wd,wb],[ha,hc,haJ,haO]),([8,63,wc,we,wf,540672,wd,wb],[hw,ha,hc]),([8,63,wc,we,wf,540672,wg,wb],[hw,ha,hc,haj]),([8,63,wc,we,wf,waZ,wd,wb],[ha,hc]),([8,63,wc,we,wf,waM,wd,wb],[hw,ha,hc]),([8,63,wc,we,wf,655360,wd,wb],[hw,ha,hc]),([8,63,wc,we,wf,wbe,wd,wb],[hl,hw,ha,hc]),([8,63,wc,we,wf,wa7,wd,wb],[ha,hc]),([8,63,wc,we,wf,w2,wd,wb],[ha,hc]),([8,63,wc,we,wf,w2,wb],[hi,hy,hx,ha,hk,he,haj,hg]),([8,63,wc,we,wf,w2,wb,wr],[ha,hc]),([8,63,wc,we,wf,860176,wd,wb],[ha,hc]),([8,63,wc,we,wf,wd,wd,wb],[ha,hc]),([8,63,wc,we,wf,wd,wH,wb],[hh,hk]),([8,63,wc,we,wf,wd,waU,wb],[hc,ha]),([8,63,wc,we,wf,wd,wbV,wb],[hc,ha,h4]),([8,63,wc,we,wf,wd,wbi,wb],[hU,hc,hf,hq,ham,h7]),([8,63,wc,we,wf,wd,wD,wv,wb],[hh,hc,hJ,hj,hE,hq]),([8,63,wc,we,wf,wd,wD,wN,wb],[hl,hbJ,hc,hk])]
def t222 : BT := .nd (blockTree b226) [8,63,1986,30852,233736,524288,1236463,1721376] (blockTree b227)
def t223 : BT := .nd t221 [8,63,1986,30852,233736,375775,860688,1028888] t222
def b228 : List Row := [([8,63,wc,we,wf,wd,wD,wb,wu],[ha,hbq,ha8,hk,hj,hq,(1024,348165),(1024,348741)]),([8,63,wc,we,wf,wd,wD,wb,wi],[hh,hk,hJ,hB,haF,hj]),([8,63,wc,we,wf,wd,wD,wx],[hv,hl,hk,hf,hcd,hq,he]),([8,63,wc,we,wf,wd,wD,wu],[hv,hx,hO,hU,hE,haF,hh,hal,he]),([8,63,wc,we,wf,wd,wN,wb],[hi,hy,hx,haH,haI,ha,hu,hbu,hz,ha8,hc,hcs,(1024,433157),hD]),([8,63,wc,we,wf,wd,wa1,wb],[ha,hc]),([8,63,wc,we,wf,wd,waY,wb],[ha,hc]),([8,63,wc,we,wf,wd,wg,wb],[ha,hc]),([8,63,wc,we,wf,wd,wbh,wb],[hv,hF,hO,hc,hf,hh,hE,hq,he]),([8,63,wc,we,wf,wd,900063,wb],[ha,hc]),([8,63,wc,we,wf,wd,waG,wb],[ha,hc]),([8,63,wc,we,wf,wd,wY,wb],[hl,ha,hc]),([8,63,wc,we,wf,wd,1028927,wb],[hx,hk,hf,hE,hcu,hcv]),([8,63,wc,we,wf,wd,waT,wb],[ha,hc,he]),([8,63,wc,we,wf,wd,1068263,wb],[hl,ha,hc]),([8,63,wc,we,wf,wd,1197088,wb],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wI,wb],[ha,hc]),([8,63,wc,we,wf,wd,wbW,wb],[hh,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wd,wp,wb],[ha,hc]),([8,63,wc,we,wf,wd,1236479,wb],[ha,hc]),([8,63,wc,we,wf,wd,waP,wb],[ha,hc]),([8,63,wc,we,wf,wd,waz,wb],[ha,hc]),([8,63,wc,we,wf,wd,1572863,wb],[ha,hc])]
def b229 : List Row := [([8,63,wc,we,wf,wd,1704992,wb],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wL],[hi,hbd,hy,hx,ha,hh,he,ht,hg]),([8,63,wc,we,wf,wd,wL,wb],[ha,hj,haq,hH,hc,he,ht,hg]),([8,63,wc,we,wf,wd,wL,wi],[hh,hj,hH,he]),([8,63,wc,we,wf,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,we,wf,wd,wb,wb],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wbj],[hh,hk,he,ht,hg]),([8,63,wc,we,wf,wd,wb,waK],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,waS],[ha,hc,hg,ht]),([8,63,wc,we,wf,wd,wb,waL],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wx],[hv,hbl,hc,hf,haq,hh,hq,he]),([8,63,wc,we,wf,wd,wb,wx,wu],[hh,hc,hj,haq,hq,hk]),([8,63,wc,we,wf,wd,wb,wx,wi],[hbk,ha,haq,hh,hk,hB,hj]),([8,63,wc,we,wf,wd,wb,wy],[ha,hc,he]),([8,63,wc,we,wf,wd,wb,wa9],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wba],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wE],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,1735871],[hh,hc]),([8,63,wc,we,wf,wd,wb,waV],[ha,hc,hg]),([8,63,wc,we,wf,wd,wb,wo],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wn],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,wa5],[hc,hf,haL,haq,hh,(1024,329202)])]
def t224 : BT := .nd (blockTree b228) [8,63,1986,30852,233736,860688,1590304,1721376] (blockTree b229)
def b230 : List Row := [([8,63,wc,we,wf,wd,wb,waX],[ha,hc]),([8,63,wc,we,wf,wd,wb,waj],[hh,hJ,hH,hk]),([8,63,wc,we,wf,wd,wb,wt],[hl,hau,ha,hc]),([8,63,wc,we,wf,wd,wb,wbs],[hl,hau,hc,ha]),([8,63,wc,we,wf,wd,wb,waD],[hau,ha,hc]),([8,63,wc,we,wf,wd,wb,1928951],[hl,hau,ha,hc]),([8,63,wc,we,wf,wd,wb,1966079],[ha,hc]),([8,63,wc,we,wf,wd,wb,wbd],[hau,ha,hc]),([8,63,wc,we,wf,wd,wb,way],[ha,hc]),([8,63,wc,we,wf,wd,wb,ww],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,2057791],[hI,hc]),([8,63,wc,we,wf,wd,wb,waB],[ha,hc,ht,hg]),([8,63,wc,we,wf,wd,wb,2064441],[hI,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wd,wb,wr],[ha,hc]),([8,63,wc,we,wf,wd,wb,2066303],[ha,hc]),([8,63,wc,we,wf,wd,wb,wa2],[ha,hc]),([8,63,wc,we,wf,wd,wb,wa3],[ha,hc]),([8,63,wc,we,wf,wd,wb,2080767],[ha,hc]),([8,63,wc,we,wf,wd,wb,wa4],[ha,hc,ht]),([8,63,wc,we,wf,wd,wb,2088959],[ha,hc]),([8,63,wc,we,wf,wd,wb,2093055],[ha,hc]),([8,63,wc,we,wf,wd,wb,2094904],[hI,hc,ht])]
def b231 : List Row := [([8,63,wc,we,wf,wd,wb,wi],[hh,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wd,wb,wi,wZ],[(316,0),hh,hk,hY,hB,haF,haM,(1024,328725),h2]),([8,63,wc,we,wf,wd,wb,2095167],[hh,hA,hc,hY]),([8,63,wc,we,wf,wd,wb,2095293],[hI,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wd,wb,wau],[hh,hJ,hA,hH,hk]),([8,63,wc,we,wf,wd,wb,2095677],[hh,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wd,wb,2096127],[ha,hj,hH,hc]),([8,63,wc,we,wf,wd,wb,wbX],[hh,hj,hH,hk]),([8,63,wc,we,wf,wd,wb,2096639],[ha,hc]),([8,63,wc,we,wf,wd,wb,2096895],[hau,ha,hc]),([8,63,wc,we,wf,wd,wb,2097023],[ha,hc]),([8,63,wc,we,wf,wd,wb,2097149],[hh,hk]),([8,63,wc,we,wf,wd,wb,2097151],[ha,hc]),([8,63,wc,we,wf,wd,wbj],[hx,haq,hk,he]),([8,63,wc,we,wf,wd,waK],[hi,hbd,hC,hy,hx,ha,hk,he,hg]),([8,63,wc,we,wf,wd,waS],[hi,hbd,hx,ha,hk,he,ht,hg]),([8,63,wc,we,wf,wd,waL],[hi,hbd,hy,hx,hV,ha,hk,he,ht]),([8,63,wc,we,wf,wd,wx],[hJ,hk,had,he]),([8,63,wc,we,wf,wd,wx,wE],[hv,hbm,hc,hf,haq,hbv,hq,he]),([8,63,wc,we,wf,wd,wx,wn],[hv,hx,hbm,hc,hf,hai,he]),([8,63,wc,we,wf,wd,wx,ww],[hv,hbm,hc,hf,haq,hdh,hq,he]),([8,63,wc,we,wf,wd,wx,wi],[hJ,(1024,328725),hk,h2,had,he])]
def t225 : BT := .nd (blockTree b230) [8,63,1986,30852,233736,860688,1721376,2095104] (blockTree b231)
def t226 : BT := .nd t224 [8,63,1986,30852,233736,860688,1721376,1834412] t225
def t227 : BT := .nd t223 [8,63,1986,30852,233736,860688,860735,1721376] t226
def b232 : List Row := [([8,63,wc,we,wf,wd,wy],[h3,hcd,had,hal,he]),([8,63,wc,we,wf,wd,wa9],[hi,hy,hx,hdd,ha,hc,he,hg]),([8,63,wc,we,wf,wd,wba],[hi,hy,hx,ha,hk,haY,he]),([8,63,wc,we,wf,wd,wE,wn],[hh,hc,ht,hg,han]),([8,63,wc,we,wf,wd,wE,ww],[hh,hc,(1025,2213),(1025,442964)]),([8,63,wc,we,wf,wd,wo],[hi,hy,hx,hbc,ha,hk,he,ht,hg]),([8,63,wc,we,wf,wd,wn,ww],[ha,hc,hg]),([8,63,wc,we,wf,wH,wb],[hi,hv,hy,hx,hU,hh,hk,ht,hg]),([8,63,wc,we,wf,waU,wb],[hi,(18,0),(86,0),hy,hx,ha,hk,he,hg,haA]),([8,63,wc,we,wf,wbV,wb],[hbu,ha,hc,h4,he]),([8,63,wc,we,wf,wbi,wb],[ha8,hM,hc,h7,hg,haA]),([8,63,wc,we,wf,wD,wv,wb],[hi,(18,0),hv,hl,hy,hx,(146,0),(197,0),hX,haI,hh,hk,hu,hbu,hz,ha8,(1024,184522),hI,hcv,(1024,348165),hcs,hbI,hD]),([8,63,wc,we,wf,wD,wg,wb],[hv,hF,hl,hc,hf,hh,hE,hq,he]),([8,63,wc,we,wf,wD,wp,wb],[hv,hl,hk,hf,hE,hq,h4,he]),([8,63,wc,we,wf,wa1,wb],[hi,hy,hx,ha,hk,(1024,409603),he,ht,hg]),([8,63,wc,we,wf,waY,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,we,wf,wg,wg,wb],[ha,hc]),([8,63,wc,we,wf,wg,wbh,wb],[hv,hF,hc,hf,hh,hE,hq,he]),([8,63,wc,we,wf,wg,wY,wb],[hl,ha,hc]),([8,63,wc,we,wf,wg,waT,wb],[ha,hc,he]),([8,63,wc,we,wf,wg,wI,wb],[ha,hc]),([8,63,wc,we,wf,wg,wp,wb],[ha,hc]),([8,63,wc,we,wf,wg,wb],[hi,hF,hy,hx,ha,hk,he,hg])]
def b233 : List Row := [([8,63,wc,we,wf,wg,wb,wx],[hv,ho,hF,hbl,hc,hf,haq,hh,hq,he]),([8,63,wc,we,wf,wg,wb,wE],[ha,hc,hg]),([8,63,wc,we,wf,wg,wb,wn],[ha,hc,hg,han]),([8,63,wc,we,wf,wg,wb,wt],[hl,hau,ha,hc]),([8,63,wc,we,wf,wg,wb,ww],[ha,hc,hg]),([8,63,wc,we,wf,wg,wb,waB],[ha,hc,hg]),([8,63,wc,we,wf,wg,wb,wr],[ha,hc]),([8,63,wc,we,wf,wg,wb,wi],[hh,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wg,wx],[ho,hF,hJ,hk,had,he]),([8,63,wc,we,wf,waG,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,we,wf,wY,wp,wb],[hl,ha,hc]),([8,63,wc,we,wf,wY,wb,ww],[hl,ha,hc,hg]),([8,63,wc,we,wf,1197088,wp,wb],[ha,hc,(1025,1236),ht]),([8,63,wc,we,wf,wI,wb],[hi,hF,hy,hx,ha,hk,he]),([8,63,wc,we,wf,wp,wp,wb],[ha,hc]),([8,63,wc,we,wf,wp,1236479,wb],[ha,hc,(1025,1221)]),([8,63,wc,we,wf,wp,waP,wb],[ha,hc]),([8,63,wc,we,wf,wp,waz,wb],[ha,hc,hch]),([8,63,wc,we,wf,wp,wb],[hi,hy,hx,ha,hk,he,ht]),([8,63,wc,we,wf,wp,wb,wb],[ha,hc,ht]),([8,63,wc,we,wf,wp,wb,wx],[hv,hbl,hc,hf,haq,hh,hq,he]),([8,63,wc,we,wf,wp,wb,wE],[ha,hc,ht,haj])]
def t228 : BT := .nd (blockTree b232) [8,63,1986,30852,233736,883348,1721376,1721376] (blockTree b233)
def b234 : List Row := [([8,63,wc,we,wf,wp,wb,wn],[ha,hc,ht]),([8,63,wc,we,wf,wp,wb,wt],[hl,hau,ha,hc]),([8,63,wc,we,wf,wp,wb,ww],[ha,hc,ht,hg]),([8,63,wc,we,wf,wp,wb,wr],[ha,hc]),([8,63,wc,we,wf,wp,wb,wi],[hh,hJ,hj,hH,hk,he]),([8,63,wc,we,wf,wp,wb,2097151],[ha,hc]),([8,63,wc,we,wf,wp,wx],[hJ,hk,had,he]),([8,63,wc,we,wf,waP,wb],[hi,hy,hx,ha,hk,he,haj]),([8,63,wc,we,wf,wb,wb,ww],[hM,h1,hg]),([8,63,wc,we,wf,wb,wx,ww],[hv,h1,hbo,hW,hq,hS,(1025,2213)]),([8,63,wc,we,wf,wb,wE,ww],[hM,h1,haj,hg]),([8,63,wc,we,wf,wb,wE,waB],[hM,h1,haj,hg]),([8,63,wc,we,wf,wb,waV],[hi,hy,hx,hM,(1024,347496),he,ht]),([8,63,wc,we,wf,wb,wn,ww],[hM,h1,hg]),([8,63,wc,we,wf,wb,ww],[ha8,h1,hM,hg,hS]),([8,63,wc,we,wf,wb,waB],[ha8,h1,hM,hg,hS,haj]),([8,63,wc,we,wf,wn,ww],[ha8,h1,hM,hg,hS]),([8,63,wc,we,wav,wd,wb],[hi,hx,hU,hh,ha1,ht,hg]),([8,63,wc,we,wbk,wd,wb],[hi,haD,hx,ha,hk,he,hg,haA]),([8,63,wc,we,wbb,wd,wb],[hi,haD,hy,hx,hV,ha,hk,he,ht,hS]),([8,63,wc,we,waO,wd,wb],[hi,haD,hx,hb,hk,hci,haA,hS]),([8,63,wc,we,wq,wq,wd,wb],[hj,hc])]
def b235 : List Row := [([8,63,wc,we,wq,wG,wd,wb],[hA,haM,hd,hc]),([8,63,wc,we,wq,ws,wd,wb],[hv,hF,hac,hf,hE,hbS]),([8,63,wc,we,wq,wa8,wd,wb],[hac,hj]),([8,63,wc,we,wq,wk,wd],[hi,haD,hab,hj,hk]),([8,63,wc,we,wq,wk,wd,wb],[hj,hc,haG,hS]),([8,63,wc,we,wq,waR,wd,wb],[hw,hj,hc]),([8,63,wc,we,wq,wd,wd,wb],[hw,hj,hc]),([8,63,wc,we,wq,wd,wD,wb],[hv,hl,hQ,hX,hk,hf,hE,hd]),([8,63,wc,we,wq,wd,wv,wb],[hw,hA,haM,hal]),([8,63,wc,we,wq,wd,wg,wb],[hw,hj,hc]),([8,63,wc,we,wq,wd,wY,wb],[hv,hl,hk,hf,hE,hcv]),([8,63,wc,we,wq,wd,1028927,wb],[hj,hc]),([8,63,wc,we,wq,wd,wp,wb],[hw,hj,hc]),([8,63,wc,we,wq,wd,wb],[hi,haD,hV,hj,hk,hal,haG,hS]),([8,63,wc,we,wq,wd,wb,wb],[hj,hc,haG,hS]),([8,63,wc,we,wq,wd,wb,wx],[hv,hbl,hc,hf,hA,hd,hbq,he]),([8,63,wc,we,wq,wd,wb,wu],[hj,haM,hbq,hk,hal,he]),([8,63,wc,we,wq,wd,wb,wE],[hj,hc,haG,hS]),([8,63,wc,we,wq,wd,wb,wn],[hv,hk,hf,hb,hj,hA,hS]),([8,63,wc,we,wq,wd,wb,wa5],[hj,hc]),([8,63,wc,we,wq,wd,wb,1863360],[(100,0),hX,hj,hc]),([8,63,wc,we,wq,wd,wb,wt],[hv,hl,hX,hau,hk,hf,hA,hE])]
def t229 : BT := .nd (blockTree b234) [8,63,1986,30852,233791,235466,860688,1721376] (blockTree b235)
def t230 : BT := .nd t228 [8,63,1986,30852,233736,1236463,1721376,1760751] t229
def b236 : List Row := [([8,63,wc,we,wq,wd,wb,wr],[hj,hc]),([8,63,wc,we,wq,wd,wb,wi],[hA,haM,hk,hal]),([8,63,wc,we,wq,wd,wb,wZ],[hv,hl,hQ,(244,0),hk,hf,hA,hE,hd]),([8,63,wc,we,wq,wd,wx],[hi,hak,hv,hC,har,hV,haB,hc,hk,hal,hcw,he]),([8,63,wc,we,wq,wd,wu],[hj,hA,hE,hal,hcw,he]),([8,63,wc,we,wq,wg,wb],[hi,haD,hF,hj,hk,hal,hS]),([8,63,wc,we,wq,wp,wb],[hi,haD,hj,hk,hal,haG]),([8,63,wc,we,wq,wb,ww],[hdh,hj,h1,hS]),([8,63,wc,we,wG,wd,wb],[hi,hV,hb,haa,hcw,haG]),([8,63,wc,we,wbv,wd,wb],[hi,hy,hx,ha,hk,h9,he,ht,hg]),([8,63,wc,we,wbl,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,we,ws,ws,wd,wb],[ha,hc]),([8,63,wc,we,ws,wa8,wd,wb],[hac,hD]),([8,63,wc,we,ws,wk,wd],[hi,hx,hO,ha,hk,hD]),([8,63,wc,we,ws,wk,wd,wb],[ha,hc,hg]),([8,63,wc,we,ws,waR,wd,wb],[hw,hD,ha]),([8,63,wc,we,ws,wd,wd,wb],[hD,ha]),([8,63,wc,we,ws,wd,wD,wb],[hk,hD,ha6,he]),([8,63,wc,we,ws,wd,wg,wb],[ha,hc]),([8,63,wc,we,ws,wd,wY,wb],[ha,hc]),([8,63,wc,we,ws,wd,waT,wb],[hD,ha,he]),([8,63,wc,we,ws,wd,wp,wb],[hD,ha])]
def b237 : List Row := [([8,63,wc,we,ws,wd,wb,wb],[ha,hc,hg]),([8,63,wc,we,ws,wd,wb,wx],[hbU,hc,he]),([8,63,wc,we,ws,wd,wb,wE],[ha,hc,hg]),([8,63,wc,we,ws,wd,wb,wn],[ha,hc,hg]),([8,63,wc,we,ws,wd,wb,w3],[ha,hc]),([8,63,wc,we,ws,wd,wb,waX],[ha,hc]),([8,63,wc,we,ws,wd,wb,wt],[hau,ha,hc]),([8,63,wc,we,ws,wd,wb,ww],[hD,ha,hg,(1025,442964)]),([8,63,wc,we,ws,wd,wb,wr],[ha,hc]),([8,63,wc,we,ws,wd,wb,wi],[hD,ha,he]),([8,63,wc,we,ws,wd,wx],[hJ,hk,hD,had,he]),([8,63,wc,we,ws,wg,wb],[hi,hF,hx,ha,hk,he,hg]),([8,63,wc,we,ws,wp,wb],[hi,hx,ha,hk,hD,he]),([8,63,wc,we,ws,wb,ww],[ha8,h1,hM,hg,hS]),([8,63,wc,we,wa8,wd,wb],[hi,haD,hj,hk,h9,ha6,hal,haG,hS]),([8,63,wc,we,waH,wd,wb],[hi,hx,hU,hb,hr]),([8,63,wc,we,waH,wd,wb,wn],[hb,hd]),([8,63,wc,we,wk,wd,wb,wn],[hb,hd]),([8,63,wc,we,wk,wd,wb,wt],[ha,hc,ht,hg]),([8,63,wc,we,wk,wd,wn],[hi,hx,hU,hb,hr]),([8,63,wc,we,wk,wd,wt],[hi,hx,hU,ha2,ha,hk]),([8,63,wc,we,waR,wbe,wd,wb],[hl,ha,hc])]
def t231 : BT := .nd (blockTree b236) [8,63,1986,30852,260492,860688,1721376] (blockTree b237)
def b238 : List Row := [([8,63,wc,we,waR,wd,wb,wt],[hl,ha,hc]),([8,63,wc,we,waM,wd,wb],[hi,hl,hy,hx,hb,hr,he,hG,hg]),([8,63,wc,we,waM,wd,wb,wn],[hl,hb,hd,hg]),([8,63,wc,we,wbe,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,we,wa7,wd,wb],[hi,hx,hb,hr,h4,he,hG,hcg]),([8,63,wc,we,wa7,wd,wb,wt],[hau,ha,hc,hch]),([8,63,wc,we,wd,wd,wb,wn],[hb,hd]),([8,63,wc,we,wd,wd,wb,wt],[ha,hc]),([8,63,wc,we,wd,wD,wb,wn],[hv,hQ,hX,hr,hm,hq,h7]),([8,63,wc,we,wd,wD,wb,wt],[hv,hk,hf,hE,h4,he]),([8,63,wc,we,wd,wg,wb,wn],[hb,hd]),([8,63,wc,we,wd,wg,wb,wt],[ha,hc]),([8,63,wc,we,wd,wY,wb,wn],[ha,hc]),([8,63,wc,we,wd,wY,wb,wt],[ha,hc]),([8,63,wc,we,wd,wp,waz,wb],[hb,hd]),([8,63,wc,we,wd,wp,wb,wn],[hb,hd]),([8,63,wc,we,wd,wp,wb,wt],[ha,hc]),([8,63,wc,we,wd,waz,wb],[hi,hO,hb,hr,h4,he,hG,hcg]),([8,63,wc,we,wd,1590304,wb,wt],[ha,hc,(1025,1234),ht,hg]),([8,63,wc,we,wd,wb,wb,wn],[hb,hd]),([8,63,wc,we,wd,wb,wb,wt],[ha,hc,ht,hg]),([8,63,wc,we,wd,wb,wx,wn],[hv,haR,hd,hm,hp,hq])]
def b239 : List Row := [([8,63,wc,we,wd,wb,wx,wt],[hv,haR,hc,hf,haq,hh,he]),([8,63,wc,we,wd,wb,wE,wn],[hb,hd,hG]),([8,63,wc,we,wd,wb,wE,w3],[hp,hd,hG]),([8,63,wc,we,wd,wb,wE,wt],[ha,hc,ht,hG,hg]),([8,63,wc,we,wd,wb,wo],[hi,hO,haR,hU,hb,hr]),([8,63,wc,we,wd,wb,wn],[hi,hO,hU,hb,hr]),([8,63,wc,we,wd,wb,wn,wn],[hb,hd]),([8,63,wc,we,wd,wb,wn,wa5],[hv,hO,hd,hm,hj,hp,hA]),([8,63,wc,we,wd,wb,wn,w3],[hb,hd]),([8,63,wc,we,wd,wb,wn,wt],[hau,ha,hc,ht,hg]),([8,63,wc,we,wd,wb,wn,ww],[hb,hd,hg]),([8,63,wc,we,wd,wb,wn,wr],[hb,hd,hg]),([8,63,wc,we,wd,wb,wn,2094904],[haZ,hd,hg]),([8,63,wc,we,wd,wb,wn,wi],[hp,hj,hR,hr,hg]),([8,63,wc,we,wd,wb,wa5],[hi,hbd,hy,hj,hr,he,hG]),([8,63,wc,we,wd,wb,w3],[hi,hO,hU,hp,hd,hD,hG]),([8,63,wc,we,wd,wb,waX],[hi,hU,ha,hk,hD,he,hg]),([8,63,wc,we,wd,wb,waj],[hi,hbd,hO,hU,hh,hq,had,ht,hg]),([8,63,wc,we,wd,wb,wt],[hi,hU,ha2,ha,hk,he,ht,hg]),([8,63,wc,we,wd,wb,wt,wt],[hbk,ha,hc]),([8,63,wc,we,wd,wb,wt,wbs],[hbk,hau,ha,hc]),([8,63,wc,we,wd,wb,wt,waD],[hbk,hau,ha,hc])]
def t232 : BT := .nd (blockTree b238) [8,63,1986,30852,860688,1721376,1721407,1824063] (blockTree b239)
def t233 : BT := .nd t231 [8,63,1986,30852,524288,860688,1721376,1824040] t232
def t234 : BT := .nd t230 [8,63,1986,30852,233791,860688,1721376,2057776] t233
def t235 : BT := .nd t227 [8,63,1986,30852,233736,860688,1721407,2097088] t234
def b240 : List Row := [([8,63,wc,we,wd,wb,wt,wbd],[hbk,hau,ha,hc,(1025,1234)]),([8,63,wc,we,wd,wb,wt,ww],[ha,hc,ht,hg]),([8,63,wc,we,wd,wb,wt,wr],[ha,hc]),([8,63,wc,we,wd,wb,wt,wi],[hh,hJ,hH,hk,he]),([8,63,wc,we,wd,wb,wt,2097151],[ha,hc]),([8,63,wc,we,wd,wb,wbs],[hi,hbd,ha2,ha,hk,he,ht,hg]),([8,63,wc,we,wd,wb,waD],[hi,hU,ha2,ha,hk,he,hG,hg]),([8,63,wc,we,wd,wb,wbd],[hi,hU,ha2,hb,hr,he,ht,hg]),([8,63,wc,we,wd,wb,way],[hi,hb,hr,he,hG,hg]),([8,63,wc,we,wd,wx,wn],[hi,hak,(18,0),hv,hC,har,hy,hax,haN,haB,hd,hr,hci,he]),([8,63,wc,we,wd,wx,wa5],[hL,hr,he]),([8,63,wc,we,wd,wx,wt],[hJ,hk,he]),([8,63,wc,we,wd,wo],[hi,haV,hak,har,haT,hax,haU,hO,haP,haN]),([8,63,wc,we,wd,wn,ww],[hi,hO,hU,haZ,hd,hg,h7,(1025,337492),hS]),([8,63,wc,we,wg,wb,wn],[hi,hF,hO,hU,hb,hr]),([8,63,wc,we,wg,wb,wt],[hi,hF,hU,ha2,ha,hk,he,hg]),([8,63,wc,we,wp,waz,wb],[hi,hx,hO,hb,hr,he,hG]),([8,63,wc,we,wp,wb,wn],[hi,hO,hU,hb,hr]),([8,63,wc,we,wp,wb,wt],[hi,hU,ha2,ha,hk,he,ht]),([8,63,wc,we,wb,wn,ww],[hi,hx,hO,haZ,hd,hg,hS]),([8,63,wc,we,wb,wt,ww],[ha8,h1,hM,hg]),([8,63,wc,we,wn,ww],[hi,hax,hg,hS]),([8,63,wc,wJ,wf,wd,wb],[hi,hv,hy,hx,hU,hh,hk,ht,hg])]
def b241 : List Row := [([8,63,wc,waQ,wf,wd,wb],[hi,hbr,hy,ha,hk,he,ht,hS]),([8,63,wc,wbc,wf,wd,wb],[hz,hn,hc,ham,ht,hcA,(1025,166319),hS]),([8,63,wc,wz,wF,wf,wd,wb],[hi,hbr,hv,hV,hO,(145,0),(154,0),(185,0),hX,haI,hh,hk,(1024,184520),(1024,348163),hW,hcs,hbI]),([8,63,wc,wz,wf,ws,wd,wb],[hv,hac,hf,hE,he]),([8,63,wc,wz,wf,wd,wg,wb],[hv,hc,hf,hh,hE,hq,he]),([8,63,wc,wz,wf,wd,wb,wr],[hv,hac,hf,hE,hq,he]),([8,63,wc,wz,wf,wg,wb],[hi,hak,hbr,hv,hy,hQ,hab,haB,hac,hc,(1025,168367)]),([8,63,wc,wm,wO,wf,wd,wb],[ho,ha,hc]),([8,63,wc,wm,wO,wd,wb],[hi,ho,hC,hF,hb,hr,he,hG,hg]),([8,63,wc,wm,wf,ws,wd,wb],[ho,ha,hc,hcJ]),([8,63,wc,wm,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,wm,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,wm,wf,wg,wb],[hi,ho,hC,hF,hy,hx,hbc,ha,hk,he,hg]),([8,63,wc,wm,wd,wg,wb],[hi,ho,hC,hF,hx,hbc,hb,hr,he,hG]),([8,63,wc,wm,wd,wb,wE],[ho,hz,hs,hn,hG,haj,(1025,335253)]),([8,63,wc,wm,wd,wb,wr],[hi,ho,hC,hF,hb,hr,he,hg]),([8,63,wc,wm,wg,wb],[hi,haV,hak,ho,hC,hF,har,hax,haU,hO,haP,haN]),([8,63,wc,wV,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,wV,wd,wg,wb],[hi,hC,hF,hx,hb,hr,he,ht]),([8,63,wc,wbt,wf,ws,wd,wb],[hu,ha,haJ,haO]),([8,63,wc,wO,wf,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,waA,waW,wf,wd,wb],[ho,ha,hc])]
def t236 : BT := .nd (blockTree b240) [8,63,1986,30860,233736,860688,1721376] (blockTree b241)
def b242 : List Row := [([8,63,wc,waA,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,waA,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,147456,wf,ws,wd,wb],[ho,hu,ha]),([8,63,wc,waW,wf,wd,wb],[hi,hy,hx,ha,hk,he,ht,hg]),([8,63,wc,w7,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,w7,wd,wb,wr],[hi,hC,hF,ha,hk,he,hg]),([8,63,wc,wf,wf,ws,wd,wb],[ho,ha,hc]),([8,63,wc,wf,wf,wd,wg,wb],[ho,ha,hc]),([8,63,wc,wf,wf,wd,wb,wr],[ho,ha,hc]),([8,63,wc,wf,wq,ws,wd,wb],[hv,hl,hk,hf,hE,hcf]),([8,63,wc,wf,wq,wd,wg,wb],[hv,hl,hw,hk,hf,hE]),([8,63,wc,wf,wq,wd,wb,wr],[hv,hl,hk,hf,hE]),([8,63,wc,wf,ws,ws,wd,wb],[hu,ha]),([8,63,wc,wf,ws,wa8,wd,wb],[hu,hc]),([8,63,wc,wf,ws,wk,wd],[hi,hC,hO,hu,ha,hc]),([8,63,wc,wf,ws,wk,wd,wb],[hu,ha,ht,hg]),([8,63,wc,wf,ws,waR,wd,wb],[hw,hu,ha]),([8,63,wc,wf,ws,wd,wd,wb],[hu,ha]),([8,63,wc,wf,ws,wd,wD,wb],[hk,hu,h4,he]),([8,63,wc,wf,ws,wd,wg,wb],[ha,hc]),([8,63,wc,wf,ws,wd,wY,wb],[ho,ha,hc,hcJ]),([8,63,wc,wf,ws,wd,waT,wb],[hu,ha,he])]
def b243 : List Row := [([8,63,wc,wf,ws,wd,wb],[hi,hC,hu,ha,hc,he,ht,hg]),([8,63,wc,wf,ws,wd,wb,wb],[hu,ha,ht,hg]),([8,63,wc,wf,ws,wd,wb,wx],[ha5,hc,he]),([8,63,wc,wf,ws,wd,wb,wE],[ha,hc,ht]),([8,63,wc,wf,ws,wd,wb,wn],[ho,ha,hc,ht,hg]),([8,63,wc,wf,ws,wd,wb,w3],[hu,ha,ht]),([8,63,wc,wf,ws,wd,wb,waX],[hu,ha]),([8,63,wc,wf,ws,wd,wb,wt],[ho,hau,ha,hc]),([8,63,wc,wf,ws,wd,wb,ww],[hu,ha,ht,hg]),([8,63,wc,wf,ws,wd,wb,wr],[ha,hc]),([8,63,wc,wf,ws,wd,wb,wi],[hu,ha,he]),([8,63,wc,wf,ws,wd,wx],[hJ,hu,hc,he]),([8,63,wc,wf,ws,wp,wb],[hi,hC,hu,ha,hc,he,ht]),([8,63,wc,wf,ws,wb,ww],[hu,hW,hM,hg]),([8,63,wc,wf,361307,wd,wb],[hz,hs,hn,ht,haG,hG,haj]),([8,63,wc,wf,wk,wd,wg],[hi,hC,hF,hx,hO,ha,hk]),([8,63,wc,wf,wk,wd,wg,wb],[ha,hc,ht]),([8,63,wc,wf,wk,wd,wb,wE],[hn,hs,ht]),([8,63,wc,wf,wk,wd,wb,wr],[ha,hc,ht,hg]),([8,63,wc,wf,wk,wd,wE],[hbb,hs,hc9,ht,haG,hG,haj]),([8,63,wc,wf,wk,wd,wr],[hi,hC,hF,hx,ha,hk,ht]),([8,63,wc,wf,waR,waZ,wd,wb],[hl,ha,hc])]
def t237 : BT := .nd (blockTree b242) [8,63,1986,233736,260492,860688,1236463,1721376] (blockTree b243)
def t238 : BT := .nd t236 [8,63,1986,131072,233736,260492,860688,1721376] t237
def b244 : List Row := [([8,63,wc,wf,waR,wd,wb,wr],[hl,ha,hc]),([8,63,wc,wf,540672,wd,wg,wb],[hl,ha,hc,hg]),([8,63,wc,wf,waZ,wd,wb],[hi,hC,hF,ha,hk,he,ht,hg]),([8,63,wc,wf,w2,wd,wb,wr],[ha,hc]),([8,63,wc,wf,w2,wb,wr],[hi,hC,hF,ha,hk,he,hg]),([8,63,wc,wf,wd,wd,wg,wb],[ha,hc]),([8,63,wc,wf,wd,wd,wb,wr],[ha,hc]),([8,63,wc,wf,wd,wD,wg,wb],[hv,ho,hk,hf,hE,hq,he]),([8,63,wc,wf,wd,wD,wb,wr],[hv,ho,hk,hf,hE,hq,he]),([8,63,wc,wf,wd,wg,wg,wb],[ha,hc]),([8,63,wc,wf,wd,wg,wbh,wb],[hv,hx,hc,hf,hh,hE,hq,he]),([8,63,wc,wf,wd,wg,wY,wb],[ho,ha,hc]),([8,63,wc,wf,wd,wg,waT,wb],[ha,hc,he]),([8,63,wc,wf,wd,wg,wI,wb],[ha,hc]),([8,63,wc,wf,wd,wg,wp,wb],[ha,hc]),([8,63,wc,wf,wd,wg,wb],[hi,hC,hF,hx,ha,hk,he,ht]),([8,63,wc,wf,wd,wg,wb,wb],[ha,hc,ht]),([8,63,wc,wf,wd,wg,wb,wx],[hv,hl,hx,hbl,hc,hf,haq,hh,hq,he]),([8,63,wc,wf,wd,wg,wb,wE],[ha,hc,ht]),([8,63,wc,wf,wd,wg,wb,wn],[ha,hc,ht]),([8,63,wc,wf,wd,wg,wb,wt],[ho,hau,ha,hc]),([8,63,wc,wf,wd,wg,wb,ww],[ha,hc,ht]),([8,63,wc,wf,wd,wg,wb,waB],[ha,hc,ht])]
def b245 : List Row := [([8,63,wc,wf,wd,wg,wb,wi],[hh,hJ,hj,hH,hk,he]),([8,63,wc,wf,wd,wg,wx],[hl,hx,hJ,hk,had,he]),([8,63,wc,wf,wd,wY,waT,wb],[ho,ha,hc]),([8,63,wc,wf,wd,wY,wb,wr],[ho,ha,hc]),([8,63,wc,wf,wd,waT,wb],[hi,hC,hu,ha,hc,he,h4,ht,hcg]),([8,63,wc,wf,wd,wI,wb],[hi,hC,hF,hx,ha,hk,he]),([8,63,wc,wf,wd,wp,wb,wr],[ha,hc]),([8,63,wc,wf,wd,1704992,wb,wr],[ha,hc,(1025,1231),hg]),([8,63,wc,wf,wd,wb,wb,wE],[hn,hs,ht]),([8,63,wc,wf,wd,wb,wb,wr],[ha,hc,hg]),([8,63,wc,wf,wd,wb,wx,wE],[hv,hs,haw,hz,hq,haA,(1025,2213),hG]),([8,63,wc,wf,wd,wb,wx,wr],[hv,haR,hc,hf,haq,hh,hq,he]),([8,63,wc,wf,wd,wb,wE],[hz,hs,hn,ht,haG,hG,haj]),([8,63,wc,wf,wd,wb,wE,wn],[hn,hs,ht]),([8,63,wc,wf,wd,wb,wE,ww],[hn,hs,ht,hG,hg]),([8,63,wc,wf,wd,wb,wE,wr],[ha,hc,ht,hG,haj,hg]),([8,63,wc,wf,wd,wb,wn,w3],[hn,hs,ht]),([8,63,wc,wf,wd,wb,wn,wr],[ha,hc,hg]),([8,63,wc,wf,wd,wb,w3],[hu,hz,hn,ht]),([8,63,wc,wf,wd,wb,waX],[hi,hC,hu,ha,hc,he,hg]),([8,63,wc,wf,wd,wb,wt,wr],[ho,hbk,ha,hc]),([8,63,wc,wf,wd,wb,ww,waB],[hn,hs,ht,hG,hg])]
def t239 : BT := .nd (blockTree b244) [8,63,1986,233736,860688,883348,1721376,2066299] (blockTree b245)
def b246 : List Row := [([8,63,wc,wf,wd,wb,waB],[hz,hs,hn,ht,haA,hG,hg]),([8,63,wc,wf,wd,wb,wr],[hi,hC,hF,ha,hk,he,hg]),([8,63,wc,wf,wd,wb,wr,wr],[ha,hc]),([8,63,wc,wf,wd,wb,wr,2066303],[ha,hc,(1025,1219)]),([8,63,wc,wf,wd,wb,wr,wa2],[ha,hc]),([8,63,wc,wf,wd,wb,wr,wa3],[ha,hc]),([8,63,wc,wf,wd,wb,wr,wa4],[ha,hc,(1025,1231)]),([8,63,wc,wf,wd,wb,wr,wi],[hh,hJ,hj,hH,hk,he]),([8,63,wc,wf,wd,wb,wr,2097151],[ha,hc]),([8,63,wc,wf,wd,wb,wa2],[hi,hC,hF,ha,hk,he,hg]),([8,63,wc,wf,wd,wb,wa3],[hi,hC,hF,ha,hk,he,hg]),([8,63,wc,wf,wd,wb,wa4],[hi,hC,hF,hn,hdk,he,hg]),([8,63,wc,wf,wd,wx,wr],[hJ,hk,had,he]),([8,63,wc,wf,wD,wg,wb],[hi,hak,haD,hv,ho,hC,hF,har,hQ,hab,haB,hk,hc,h4,h7]),([8,63,wc,wf,wg,wp,wb],[hi,hC,hF,hO,ha,hk,he,ht]),([8,63,wc,wf,wg,wb,wE],[hi,hC,hF,hO,hU,hh,hc,haj,han]),([8,63,wc,wf,wg,wb,ww],[hi,hC,hF,hO,hU,hbg,hc,hg]),([8,63,wc,wf,wg,wb,wr],[hi,hC,hF,hU,ha,hk,he,hg]),([8,63,wc,wf,wp,wb,wE],[hz,hs,hn,ht,haG,hG,haj]),([8,63,wc,wf,wp,wb,wr],[hi,hC,hF,ha,hk,he]),([8,63,wc,wf,wb,wE,ww],[hi,hC,hF,hbb,hs,(1025,2213),haj,hg,(1025,204106)]),([8,63,wc,wf,wb,wE,waB],[hz,hs,hn,haj,(1025,335285),hg])]
def b247 : List Row := [([8,63,wc,wf,wb,ww,wr],[ha8,h1,hM,hg,hS]),([8,63,wc,wq,wd,wg,wb],[hi,hbr,hl,hy,hj,hk,hal,haG]),([8,63,wc,wq,wd,wb,wE],[hA,hbv,hs,haG,hG]),([8,63,wc,wq,wd,wb,wr],[hi,hbr,hy,hj,hk,hal,hS]),([8,63,wc,ws,wd,wb,wE],[hi,hO,hh,hbU,hG,haG,(1025,335250),(1025,442964)]),([8,63,wc,ws,wd,wb,wn],[hi,hO,hu,hc,ha]),([8,63,wc,ws,wd,wb,wt],[hi,ha2,hD,hc,he,ht,hg]),([8,63,wc,ws,wd,wb,wr],[hi,hF,hu,hc,he,hg]),([8,63,wc,wd,wg,wb,wn],[hi,hF,hO,hU,hb,hr]),([8,63,wc,wd,wg,wb,wt],[hi,hF,hU,ha2,ha,hk,he,ht]),([8,63,wc,wd,wb,wE,wn],[hi,hx,hbb,hs,hG,(1025,335253)]),([8,63,wc,wd,wb,wE,w3],[hz,hD,hG,haj]),([8,63,wc,wd,wb,wE,wt],[hz,hs,hn,ht,hG,haj]),([8,63,wc,wd,wb,wn,w3],[hi,hx,hu,hs,hn]),([8,63,wc,wd,wb,wn,wr],[hi,hx,hO,hb,hr]),([8,63,wc,wd,wb,wt,wr],[hi,hO,(141,0),ha,hk,he,hg]),([8,63,wae,we,wf,wd,wb],[hi,hC,hy,ha,hk,he,hg,haA]),([8,63,1994,we,wf,wd,wb],[hi,hy,hah,ha,hc,he,ht,hg]),([8,63,waw,we,wf,wd,wb],[hi,hy,hV,ha,hk,he,ht,hS]),([8,63,w6,we,wf,wd,wb],[hi,hy,hK,hc,hci,haA,hS]),([8,63,wh,we,wF,wf,wd,wb],[hi,hV,hab,ha,haE,hk,hW,hbv,hb8,(1024,433157),he]),([8,63,wh,we,wf,wl,wd,wb],[hi,hab,haH,hB,hh,hah,hcb,hz,hW,haa])]
def t240 : BT := .nd (blockTree b246) [8,63,1986,233736,1721376,2057776,2064052] (blockTree b247)
def t241 : BT := .nd t239 [8,63,1986,233736,860688,1721376,2057776,2066299] t240
def t242 : BT := .nd t238 [8,63,1986,233736,524288,860688,883348,1721376] t241
def b248 : List Row := [([8,63,wh,we,wf,wd,wb,wu],[hi,hK,hbT,hu,hcc,hcb,(1024,165460),(1024,348741),hD]),([8,63,wh,we,wf,wd,wb,wi],[hf,hu,hz,hW,hh,hk,h2,hD,he]),([8,63,w1,6082,we,wf,wd,wb],[ha,hc]),([8,63,w1,we,wf,wl,wd,wb],[hB,ha]),([8,63,w1,we,wf,wd,wb,wi],[hf,ha]),([8,63,4224,we,wf,wl,wd,wb],[hB,ha,(1025,335250)]),([8,63,6082,we,wf,wd,wb],[hi,hy,(1024,400977),ha,hc,he,ht,hg]),([8,63,waF,10178,we,wf,wd,wb],[ha,hc,haO]),([8,63,waF,we,wf,wl,wd,wb],[hB,ha,haJ,haO]),([8,63,waF,we,wf,wd,wb,wi],[hf,ha,haJ]),([8,63,10178,we,wf,wd,wb],[hbI,hc,haO,he,hdc]),([8,63,waN,waJ,we,wf,wd,wb],[ha,hc]),([8,63,waN,we,wf,wl,wd,wb],[hB,ha]),([8,63,waN,we,wf,wd,wb,wi],[hf,ha]),([8,63,waJ,we,wf,wd,wb],[hi,hy,ha,hk,he,ht,hg]),([8,63,30724,we,wf,wd,wb,wi],[hf,ha,(1025,1224)]),([8,63,we,we,wf,wl,wd,wb],[hB,ha]),([8,63,we,we,wf,wd,wb,wi],[hf,ha]),([8,63,we,wz,wf,wl,wd,wb],[hac,hB,had]),([8,63,we,wz,wf,wd,wb,wi],[(1024,599381),hh,hc,he]),([8,63,we,wF,wf,wl,wd,wb],[hI,hJ,hH]),([8,63,we,wF,wf,wd,wb,wu],[ha,hj,haq,hH,(1024,348163),he]),([8,63,we,wF,wf,wd,wb,wi],[hI,hJ,hj,hH])]
def b249 : List Row := [([8,63,we,wm,wj,wf,wd,wb],[ha,hc]),([8,63,we,wm,wj,wd,wb],[hi,hb,hr,he,hG,hg]),([8,63,we,wm,wf,wl,wd,wb],[hB,ha]),([8,63,we,wm,wf,wd,wb,wi],[hf,ha]),([8,63,we,wm,wd,wb,wi],[hm,hp,hbh,he,hG,hg]),([8,63,we,66048,wf,wl,wd,wb],[hB,ha,hcm]),([8,63,we,wj,wf,wd,wb],[hi,hy,ha,hk,he,ht,hg]),([8,63,we,wj,wd,wb],[hi,haT,(151,0)]),([8,63,we,waA,wbf,wf,wd,wb],[ha,hc]),([8,63,we,waA,wf,wl,wd,wb],[ha,hc,hbj]),([8,63,we,waA,wf,wd,wb,wi],[hf,ha]),([8,63,we,132096,wf,wl,wd,wb],[ha,hB,had,(1025,335215),(1025,337492)]),([8,63,we,wbf,wf,wd,wb],[hi,hy,ha,hk,he,ht,hg]),([8,63,we,wao,wf,wd,wb,wi],[hf,ha]),([8,63,we,wao,wd,wb,wi],[hf,hh,h2,he,ht,hg]),([8,63,we,wf,wf,wl,wd,wb],[hc,ha]),([8,63,we,wf,wf,wd,wb,wi],[hf,ha]),([8,63,we,wf,wq,wl,wd,wb],[hk,hf,hB,hcf]),([8,63,we,wf,wq,wd,wb,wi],[h2,hh,hA,hc]),([8,63,we,wf,wl,wl,wd,wb],[hB,ha]),([8,63,we,wf,wl,wG,wd,wb],[hB,ha,hq]),([8,63,we,wf,wl,ws,wd,wb],[ha,hc,(1025,362888)])]
def t243 : BT := .nd (blockTree b248) [8,63,30852,32710,233736,860688,1722338] (blockTree b249)
def b250 : List Row := [([8,63,we,wf,wl,wk,wd],[hi,hB,hc]),([8,63,we,wf,wl,wk,wd,wb],[hB,ha,ht,hg]),([8,63,we,wf,wl,waR,wd,wb],[hw,hB,ha]),([8,63,we,wf,wl,wd,wd,wb],[hB,ha]),([8,63,we,wf,wl,wd,wD,wb],[hk,hB,hcm,had]),([8,63,we,wf,wl,wd,wv,wb],[hh,hJ,hH]),([8,63,we,wf,wl,wd,wg,wb],[hB,ha]),([8,63,we,wf,wl,wd,wY,wb],[hc,ha]),([8,63,we,wf,wl,wd,1030106,wb],[hB,ha]),([8,63,we,wf,wl,wd,wp,wb],[hB,ha]),([8,63,we,wf,wl,wd,wb],[hi,hB,hc,had,ht,hg]),([8,63,we,wf,wl,wd,wb,wb],[hB,ha,ht,hg]),([8,63,we,wf,wl,wd,wb,wx],[hB,hc,had]),([8,63,we,wf,wl,wd,wb,wu],[ha,hcc,haq,hH,hk,he]),([8,63,we,wf,wl,wd,wb,wE],[hB,ha,ht,hg]),([8,63,we,wf,wl,wd,wb,wn],[hc,ha,ht,hg,hbQ,hbj]),([8,63,we,wf,wl,wd,wb,wbN],[hB,ha]),([8,63,we,wf,wl,wd,wb,waj],[hB,ha]),([8,63,we,wf,wl,wd,wb,wt],[(244,0),hc,ha]),([8,63,we,wf,wl,wd,wb,ww],[hB,ha,ht,hg]),([8,63,we,wf,wl,wd,wb,wr],[hB,ha]),([8,63,we,wf,wl,wd,wb,wi],[hh,hJ,hH,hk])]
def b251 : List Row := [([8,63,we,wf,wl,wd,wx],[hB,hc,he]),([8,63,we,wf,wl,wg,wb],[hi,hB,hc,had,hg]),([8,63,we,wf,wl,wp,wb],[hi,hB,hc,had,ht]),([8,63,we,wf,wl,wb,ww],[hB,h1,hg]),([8,63,we,wf,ws,wd,wb,wi],[ha,hf]),([8,63,we,wf,wk,wd,wb,wi],[hf,ha,ht,hg]),([8,63,we,wf,wk,wd,wi],[hf,hh,h2,he]),([8,63,we,wf,waR,wat,wd,wb],[ha,hc]),([8,63,we,wf,waR,wd,wb,wi],[hf,ha]),([8,63,we,wf,wat,wd,wb],[hi,ha,hk,he,ht,hg]),([8,63,we,wf,860176,wd,wb,wi],[hf,ha,(1025,1226)]),([8,63,we,wf,wd,wd,wb,wi],[hf,ha]),([8,63,we,wf,wd,wD,wb,wi],[h2,hh,hc,he]),([8,63,we,wf,wd,wv,wb,wu],[ha,hj,haq,hH,(1024,348165),he]),([8,63,we,wf,wd,wv,wb,wi],[hh,hJ,hj,hH]),([8,63,we,wf,wd,wv,wu],[ha,hh,hE,he,hal]),([8,63,we,wf,wd,wg,wb,wi],[ha,hf]),([8,63,we,wf,wd,wY,wb,wi],[hf,ha]),([8,63,we,wf,wd,wp,wb,wi],[hf,ha]),([8,63,we,wf,wd,wL,wb,wi],[ha,hf,hj,haq,hH,ht,hg]),([8,63,we,wf,wd,wL,wi],[ha,hh,ht,hg]),([8,63,we,wf,wd,wb,wb,wi],[hf,ha,ht,hg])]
def t244 : BT := .nd (blockTree b250) [8,63,30852,233736,235466,860688,1721376,2097088] (blockTree b251)
def t245 : BT := .nd t243 [8,63,30852,233736,235466,262094,860688,1721376] t244
def b252 : List Row := [([8,63,we,wf,wd,wb,wu,wi],[ha,(1024,165205),hj,hh,hH,h2,he]),([8,63,we,wf,wd,wb,wE,wi],[hf,ha,ht,hg]),([8,63,we,wf,wd,wb,wn,wi],[ha,hf,ht,hg]),([8,63,we,wf,wd,wb,waj],[hf,hB,ha,had,ht,hg]),([8,63,we,wf,wd,wb,wt,wi],[hf,ha]),([8,63,we,wf,wd,wb,ww,wi],[hf,ha,ht,hg]),([8,63,we,wf,wd,wb,wr,wi],[hf,ha]),([8,63,we,wf,wd,wb,wi],[hf,hh,h2,he,ht,hg]),([8,63,we,wf,wd,wb,wi,wi],[hh,hJ,hj,hH,h2]),([8,63,we,wf,wd,wb,wi,2095167],[hh,h2,hA,hY,(1025,1379)]),([8,63,we,wf,wd,wb,wi,2095293],[hI,hJ,hj,hH,h2,(1025,1224)]),([8,63,we,wf,wd,wb,wi,wau],[hh,hJ,hA,hH,h2]),([8,63,we,wf,wd,wb,wi,2095677],[hh,hJ,hj,hH,h2,(1025,1226)]),([8,63,we,wf,wd,wb,wi,wbX],[hh,hj,hH,h2]),([8,63,we,wf,wd,wb,wi,wZ],[h2,hc,hY,he]),([8,63,we,wf,wd,wb,wi,2097151],[hf,ha]),([8,63,we,wf,wd,wb,wau],[hi,hbd,hf,hh,h2,he,ht,hg]),([8,63,we,wf,wd,wx,wi],[hf,hJ,h2,he]),([8,63,we,wf,wd,wu,wi],[haF,hh,hal,he]),([8,63,we,wf,wg,wb,wi],[hf,hh,h2,he,hg]),([8,63,we,wf,wp,wb,wi],[hf,hh,h2,he,ht]),([8,63,we,wf,wb,ww,wi],[ha8,hbo,hM,hS])]
def b253 : List Row := [([8,63,we,wl,wd,wv,wb],[hi,hh,hq,had,ht,hbp,(1025,344660)]),([8,63,we,wl,wd,wY,wb],[hi,hc,hB,hcm,had,ht]),([8,63,we,wl,wd,wb,wt],[hi,(189,0),(190,0),hq,ha,haa,had,ht,hg]),([8,63,we,wl,wd,wb,wi],[hi,hbd,hB,hh,hcI,had,ht,hg]),([8,63,we,ws,wd,wb,wi],[hf,hD,he,hg]),([8,63,we,wd,wb,wn,wi],[hm,hp,hbh]),([8,63,we,wd,wb,wt,wi],[hf,hh,h2,he,ht,hg]),([8,63,wf,wl,ws,wd,wb],[hi,ha,hk,hcf,he,ht,hg]),([8,63,wf,wl,wd,wg,wb],[hi,hB,hc,had,ht]),([8,63,wf,wl,wd,wb,wE],[hdk,hB,ht,haj]),([8,63,wf,wl,wd,wb,wr],[hi,hB,hc,had,hg]),([8,63,wf,ws,wd,wb,wi],[hu,hf,he,ht,hg]),([8,63,wf,wd,wg,wb,wi],[hf,hh,h2,he,ht]),([8,63,wf,wd,wb,wE,wi],[hz,haw,hn,haA,hG,haj]),([8,63,wf,wd,wb,wr,wi],[hf,hh,h2,he,hg]),([8,we,wf,wq,wl,wd,wb],[hbr,ha,hk,ht,hg,hbQ,(1025,362888)]),([8,we,wf,wq,wd,wb,wi],[hbr,hbd,haM,ha,ht,hg]),([8,we,wf,wd,wb,wi,wZ],[(18,0),hO,ha2,(197,0),hf,hY,ht,hg]),([9,2,63,wc,we,wf,wd,wb],[(6,0),hC,(81,0),(137,0),(146,0),(234,0),hh,hk,ht,hg]),([9,4,63,wc,we,wf,wd,wb],[hi,hC,ha,hk,he,hg,haA]),([9,8,63,wc,we,wf,wd,wb],[hi,hC,ha,hk,he,ht,hg]),([9,16,63,wc,we,wf,wd,wb],[hi,hC,ha,hk,he,ht,hS])]
def t246 : BT := .nd (blockTree b252) [8,63,30852,233791,860688,1721376,2095165] (blockTree b253)
def b254 : List Row := [([9,63,63,wc,we,wf,wd,wb],[hi,(239,0),hc,hk,haA,hS]),([9,63,wc,wh,we,wf,wd,wb],[hi,haV,hak,(61,0),(86,0),haT,hy,hax,haU,hV,hO,haP,haN,hab,hbe,haB,haH,haI,(227,0),(231,0)]),([9,63,wc,w1,we,wf,wd,wb],[hi,ho,hC,hF,hV,hO,ha,hk,he,ht,hg]),([9,63,wc,waF,we,wf,wd,wb],[hi,ho,hC,hF,hV,hO,ha,hk,he,ht,hg]),([9,63,wc,waN,we,wf,wd,wb],[hi,ho,hC,hF,hV,hO,ha,hk,he,ht,hg]),([9,63,wc,we,we,wf,wd,wb],[hi,hF,(86,0),hV,hO,ha,hk,he,hg]),([9,63,wc,we,wz,wf,wd,wb],[hi,hak,haD,hv,hbc,hV,hX,haH,(231,0),hac,hc,haJ,ham,hS]),([9,63,wc,we,wm,wf,wd,wb],[hi,hl,hy,hx,hV,hO,haR,ha,hk,he,ht,hg]),([9,63,wc,we,wm,wd,wb],[hi,haV,hak,har,haT,hl,hy,hx,hax,haP,haN,hU,hbe,haB]),([9,63,wc,we,waA,wf,wd,wb],[hi,hl,hy,hx,hV,hO,ha,hk,he,ht,hg]),([9,63,wc,we,wf,wf,wd,wb],[hi,hl,hy,hx,hbc,ha,hk,he,ht,hg]),([9,63,wc,we,wf,wq,wd,wb],[hi,hak,(18,0),hv,(61,0),hC,har,hy,hbc,hw,hV,haR,hab,haH,(231,0),hc,hk,haA,hS]),([9,63,wc,we,wf,ws,wd,wb],[hi,hF,(86,0),hy,hx,hbc,hO,haR,ha,hk,he,hg]),([9,63,wc,we,wf,wk,wd],[hi,haV,hak,har,haT,hy,hx,hax,haU,hO,haP,haN,hbe,haB]),([9,63,wc,we,wf,wk,wd,wb],[hi,hy,hx,hO,haR,haI,hbm,ha,hk]),([9,63,wc,we,wf,waR,wd,wb],[hi,hy,hx,hw,hV,hO,ha,hk,he,ht,hg]),([9,63,wc,we,wf,wd,wd,wb],[hi,hy,hx,hO,haR,ha,hk,he,ht]),([9,63,wc,we,wf,wd,wD,wb],[hi,hak,hbd,hv,har,hl,hy,hx,hax,hbl,hX,haH,(231,0),hk,hc,haJ,h4,h7,haA]),([9,63,wc,we,wf,wd,wg,wb],[hi,hF,(86,0),hy,hx,hO,haR,hU,hbl,ha,hk,he]),([9,63,wc,we,wf,wd,wY,wb],[hi,hl,hy,hx,hU,hbl,ha,hk,h4,he,ht,hcg]),([9,63,wc,we,wf,wd,wp,wb],[hi,hy,hx,hO,haR,hU,hbl,ha,hk,he,ht]),([9,63,wc,we,wf,wd,wb],[hi,haV,hak,har,haT,hy,hx,hax,haU,haP,haN,hU,hbe,haB])]
def b255 : List Row := [([9,63,wc,we,wf,wd,wb,wx],[hi,hak,(26,0),hv,hC,har,hy,hx,hax,hV,haP,hbl,haB,hbm,(231,0),hc,hk,hci,he]),([9,63,wc,we,wf,wd,wb,wE],[hi,hy,hx,hU,haI,hbm,hh,hc,ht,ham,(1025,335215),haA]),([9,63,wc,we,wf,wd,wb,wn],[hi,hy,hx,hbc,hU,haI,hbm,ha,hk]),([9,63,wc,we,wf,wd,wb,wt],[hi,hl,hy,hx,hbc,haI,hau,(229,0),hbm,ha,hk,he,ht,hg]),([9,63,wc,we,wf,wd,wb,ww],[hi,hy,hx,hU,haI,hbm,hI,hc,hg,h7,(1025,337492),hS]),([9,63,wc,we,wf,wd,wb,wr],[hi,hF,(86,0),hy,hx,haI,hbm,ha,hk,he,hg]),([9,63,wc,we,wf,wd,wb,wi],[hi,(26,0),(85,0),hy,hx,(109,0),(141,0),hU,ha2,ha,hh,ht,hg]),([9,63,wc,we,wf,wd,wx],[hi,hak,hbd,hC,har,hx,hax,hV,haP,haB,he]),([9,63,wc,we,wf,wg,wb],[hi,haV,hak,hF,har,haT,hy,hx,hax,haU,haP,haN,hU,hbe,haB]),([9,63,wc,we,wf,wp,wb],[hi,haV,hak,har,haT,hy,hx,hax,haU,haP,haN,hU,hbe,haB]),([9,63,wc,we,wf,wb,ww],[hi,hy,hx,haP,hg,hS]),([9,63,wc,we,wq,wd,wb],[hi,hak,haD,har,haT,haU,hV,haN,haB]),([9,63,wc,we,ws,wd,wb],[hi,haV,hak,har,haT,hx,hax,haU,haP,haN,hU,hbe,haB]),([9,63,wc,we,wd,wb,wn],[hi,haV,hak,har,haT,hax,haU,hO,haP,haN,hU,hbe,haB]),([9,63,wc,we,wd,wb,wt],[hi,haV,hak,har,haT,hax,haU,hO,haP,haN,hU,hbe,ha2,haB]),([9,63,wc,wf,ws,wd,wb],[hi,haV,hak,hC,har,haT,hax,haU,haP,haN,hU,hbe,haB]),([9,63,wc,wf,wd,wg,wb],[hi,haV,hak,hC,hF,har,haT,hx,hax,haU,haP,haN,hU,hbe,haB]),([9,63,wc,wf,wd,wb,wE],[hi,hC,hF,haP,ht,haA]),([9,63,wc,wf,wd,wb,wr],[hi,haV,hak,hC,hF,har,haT,hax,haU,hO,haP,haN,hbe,haB]),([9,63,we,wf,wl,wd,wb],[hi]),([9,63,we,wf,wd,wb,wi],[]),([10,63,wc,we,wf,wd,wb],[hi,haV,hak,har,haT,hy,hx,hax,haU,haP,haN,hU,hbe,haB])]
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
