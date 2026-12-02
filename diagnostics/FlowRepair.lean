import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18539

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

open PEqualNP.MetaComplexity.NestedCover
variable {n : Nat}
abbrev BFun (n : Nat) := (Fin n → Bool) → Bool
abbrev graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : BFun n := graphFun G ∅
def shore (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) := decide (∃ j, G.Adj i j)
def restrictB (P : Fin n → Bool) (x : Fin n → Bool) (i : Fin n) := P i && x i
theorem holds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graph G x = true ↔ ∃ a b, G.Adj a b ∧ x a=true ∧ x b=true := by simp [graph,graphFun]
theorem splitMask (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ i j k, G.Adj i j → ¬ H.Adj i k) :
    (∀ i, ¬ (shore G i=true ∧ shore H i=true)) ∧
    (∀ x, graph (G ⊔ H) (restrictB (shore G) x) = graph G x) ∧
    (∀ x, graph (G ⊔ H) (restrictB (shore H) x) = graph H x) := by
  have div (i : Fin n) : ¬(shore G i=true ∧ shore H i=true) := by
    simp only [shore,decide_eq_true_eq]
    rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    exact apart i j k hj hk
  refine ⟨div,?_,?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [holds, holds]
    simp only [restrictB,Bool.and_eq_true] 
    constructor
    · rintro ⟨a,b,(ab|ab),⟨ga,xa⟩,gb,xb⟩
      · exact ⟨a,b,ab,xa,xb⟩
      · exact (div a ⟨ga,decide_eq_true ⟨b,ab⟩⟩).elim
    · rintro ⟨a,b,ab,xa,xb⟩
      exact ⟨a,b,Or.inl ab,⟨decide_eq_true ⟨b,ab⟩,xa⟩,decide_eq_true ⟨a,ab.symm⟩,xb⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [holds, holds]
    simp only [restrictB,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b,(ab|ab),⟨ha,xa⟩,hb,xb⟩
      · exact (div a ⟨decide_eq_true ⟨b,ab⟩,ha⟩).elim
      · exact ⟨a,b,ab,xa,xb⟩
    · rintro ⟨a,b,ab,xa,xb⟩
      exact ⟨a,b,Or.inr ab,⟨decide_eq_true ⟨b,ab⟩,xa⟩,decide_eq_true ⟨a,ab.symm⟩,xb⟩
theorem nonconstant (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edge : ∃ a b, G.Adj a b) : graph G (fun _ => true) ≠ graph G (fun _ => false) := by
  obtain ⟨a,b,e⟩ := edge
  have T := (holds G (fun _ => true)).2 ⟨a,b,e,rfl,rfl⟩
  rw [T]
  simp [graph,graphFun]
abbrev Acc := List Stat × List Gate
def initMask (P : Fin n → Bool) : Acc :=
  (List.ofFn (fun i : Fin n => bif P i then Sum.inr i.val else Sum.inl false),[])
def cofactor (C : Circuit) (P : Fin n → Bool) := elim n C.gates (initMask P)
theorem input_mask (p : Fin n → Bool) (x : Fin n → Bool) :
    Inv n (List.ofFn x) (List.ofFn (restrictB p x)) (initMask p) := by
  refine ⟨by simp [initMask],?_⟩
  intro i
  by_cases hi:i<n
  · let j : Fin n := ⟨i,hi⟩
    have read {α : Type} (f : Fin n → α) (d : α) : (List.ofFn f).getD i d=f j := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
    simp only [initMask,read,List.length_nil,Nat.add_zero]
    cases h:p j <;> simp [h,statValid,statVal,wiresFrom,restrictB,read,j,hi]
  · have outside {α : Type} (f : Fin n → α) (d : α) : (List.ofFn f).getD i d=d :=
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
    simp [initMask,outside,statValid,statVal,hi]
theorem cofactor_size (C : Circuit) (P : Fin n → Bool) (g : BFun n)
    (ok : FanInTwo C) (correct : ∀ x,C.eval (List.ofFn (restrictB P x)) = g x)
    (live : g (fun _ => true) ≠ g (fun _ => false)) :
    HasCircuitSize n g (cofactor C P).2.length := by
  let A := cofactor C P
  have read (x : Fin n → Bool) : statVal (wiresFrom A.2 (List.ofFn x))
      (A.1.getD C.output (.inl false))=g x :=
    ((inv_elim n (List.ofFn x) (by simp) C.gates _ _ ok (input_mask P x)).2 C.output).2.trans (correct x)
  cases ht:A.1.getD C.output (.inl false) with
  | inl b =>
    exfalso
    apply live
    simpa only [←read,ht,statVal]
  | inr j =>
    refine ⟨⟨A.2,j⟩,elim_ok n C.gates (initMask P) (by simp [initMask]),le_rfl,?_⟩
    intro x
    change (wiresFrom A.2 (List.ofFn x)).getD j false=g x
    simpa only [ht,statVal] using read x
def emitted (n : Nat) (A : Acc) (g : Gate) :=
  (simplify g.op (n+A.2.length) (g.inputs.map fun i => A.1.getD i (.inl false))).1
def trace2 (n : Nat) : List Gate → Acc → Acc → List (Bool × Bool)
  | [],_,_ => []
  | g::gs,A,B => ((emitted n A g).isSome,(emitted n B g).isSome) ::
       trace2 n gs (elimStep n A g) (elimStep n B g)
theorem ledger (k : Nat) (gs : List Gate) (A B : Acc) :
    (elim k gs A).2.length+(elim k gs B).2.length +
        (trace2 k gs A B).count (false,false) =
      A.2.length+B.2.length+gs.length+(trace2 k gs A B).count (true,true) := by
  induction gs generalizing A B with
  | nil => simp [elim,trace2]
  | cons g gs ih =>
    have h := ih (elimStep k A g) (elimStep k B g)
    have step (X : Acc) : (elimStep k X g).2.length = X.2.length+(emitted k X g).toList.length := by
      simp [elimStep,emitted]
    simp only [step] at h
    simp only [elim_cons,trace2,List.length_cons,List.count_cons]
    clear ih step
    cases ha:emitted k A g <;> cases hb:emitted k B g <;> simp [ha,hb] at h ⊢ <;> omega
theorem paid_split (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ i j k, G.Adj i j → ¬H.Adj i k) (eg : ∃ a b,G.Adj a b) (eh : ∃ a b,H.Adj a b)
    (C : Circuit) (ok : FanInTwo C) (spec : ∀ x,C.eval (List.ofFn x)=graph (G⊔H) x)
    (cheap : let T := trace2 n C.gates (initMask (shore G)) (initMask (shore H))
             T.count (true,true) < T.count (false,false)) :
    ∃ u v, u+v+1 ≤ C.size ∧ HasCircuitSize n (graph G) u ∧ HasCircuitSize n (graph H) v := by
  obtain ⟨_,hg,hh⟩ := splitMask G H apart
  have cg := cofactor_size C (shore G) _ ok (fun x => (spec _).trans (hg x)) (nonconstant G eg)
  have ch := cofactor_size C (shore H) _ ok (fun x => (spec _).trans (hh x)) (nonconstant H eh)
  refine ⟨_,_,?_,cg,ch⟩
  have L := ledger n C.gates (initMask (shore G)) (initMask (shore H))
  change (elim n C.gates (initMask (shore G))).2.length+
    (elim n C.gates (initMask (shore H))).2.length+1≤C.gates.length
  change _ < _ at cheap
  simp only [initMask,List.length_nil,Nat.zero_add] at L cheap ⊢
  omega
def isW : Stat → Bool | .inl _ => false | .inr _ => true
def mixed (p : Stat × Stat) := (isW p.1 && isW p.2).toNat
def pairStep (op : GateOp) (m k : Nat) (ss : List (Stat × Stat)) :=
  (simplify op m (ss.map Prod.fst),simplify op k (ss.map Prod.snd))
def fee (op : GateOp) (ss : List (Stat × Stat)) :=
  match op with | .not => (ss.head?.map mixed).getD 0 | _ => 0
set_option maxHeartbeats 2000000 in
theorem gateToll (op : GateOp) (m k : Nat) (ss : List (Stat × Stat)) (hl : ss.length≤2) :
    let r := pairStep op m k ss
    r.1.1.isSome.toNat+r.2.1.isSome.toNat+mixed (r.1.2,r.2.2)
      ≤ 1+(ss.map mixed).sum+fee op ss := by
  rcases ss with _ | ⟨⟨a,b⟩,_ | ⟨⟨c,d⟩,_ | ⟨e,tl⟩⟩⟩
  · cases op <;> simp [pairStep,simplify,simpNot,simpAnd,simpOr,fee,mixed,isW] <;> decide
  · cases op <;> cases a <;> cases b <;>
      (try casesm* Bool) <;> simp [pairStep,simplify,simpNot,simpAnd,simpOr,fee,mixed,isW] <;> decide
  · cases op <;> cases a <;> cases b <;> cases c <;> cases d <;>
      (try casesm* Bool) <;> simp [pairStep,simplify,simpNot,simpAnd,simpOr,fee,mixed,isW] <;> decide
  · simp at hl
def ins2 (A B : Acc) (g : Gate) : List (Stat × Stat) :=
  g.inputs.map fun i => (A.1.getD i (.inl false), B.1.getD i (.inl false))
def new2 (k : Nat) (A B : Acc) (g : Gate) := pairStep g.op (k+A.2.length) (k+B.2.length) (ins2 A B g)
def flow (k : Nat) : List Gate → Acc → Acc → Int
  | [],_,_ => 0
  | g::gs,A,B => (( (ins2 A B g).map mixed).sum : Int) + (fee g.op (ins2 A B g) : Int) -
      (mixed ((new2 k A B g).1.2,(new2 k A B g).2.2) : Int) +
      flow k gs (elimStep k A g) (elimStep k B g)
theorem sumToll (k : Nat) (gs : List Gate) (A B : Acc) (ok : ∀ g∈gs,g.inputs.length≤2) :
    ((elim k gs A).2.length:Int)+((elim k gs B).2.length:Int) ≤
      A.2.length+B.2.length+(gs.length:Int)+flow k gs A B := by
  induction gs generalizing A B with
  | nil => simp [elim,flow]
  | cons g gs ih =>
    have suff := ih (elimStep k A g) (elimStep k B g) (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have rate := gateToll g.op (k+A.2.length) (k+B.2.length) (ins2 A B g) (by simpa [ins2] using ok g List.mem_cons_self)
    change (new2 k A B g).1.1.isSome.toNat+(new2 k A B g).2.1.isSome.toNat+
       mixed ((new2 k A B g).1.2,(new2 k A B g).2.2) ≤ _ at rate
    have ls : (elimStep k A g).2.length = A.2.length+(new2 k A B g).1.1.isSome.toNat := by
      simp only [elimStep,new2,pairStep,ins2,List.map_map,Function.comp_def,List.length_append]
      cases simplify g.op (k+A.2.length) (g.inputs.map fun i => A.1.getD i (.inl false)) with
      | mk z q => cases z <;> rfl
    have rs : (elimStep k B g).2.length = B.2.length+(new2 k A B g).2.1.isSome.toNat := by
      simp only [elimStep,new2,pairStep,ins2,List.map_map,Function.comp_def,List.length_append]
      cases simplify g.op (k+B.2.length) (g.inputs.map fun i => B.1.getD i (.inl false)) with
      | mk z q => cases z <;> rfl
    rw [ls,rs] at suff
    simp only [flow,elim_cons,List.length_cons]
    omega
theorem flow_split (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ i j k, G.Adj i j → ¬H.Adj i k) (eg : ∃ a b,G.Adj a b) (eh : ∃ a b,H.Adj a b)
    (C : Circuit) (ok : FanInTwo C) (spec : ∀ x,C.eval (List.ofFn x)=graph (G⊔H) x)
    (exclusive : flow n C.gates (initMask (shore G)) (initMask (shore H)) < 0) :
    ∃ u v, u+v+1 ≤ C.size ∧ HasCircuitSize n (graph G) u ∧ HasCircuitSize n (graph H) v := by
  obtain ⟨_,hg,hh⟩ := splitMask G H apart
  have cg := cofactor_size C (shore G) _ ok (fun x => (spec _).trans (hg x)) (nonconstant G eg)
  have ch := cofactor_size C (shore H) _ ok (fun x => (spec _).trans (hh x)) (nonconstant H eh)
  refine ⟨_,_,?_,cg,ch⟩
  have S := sumToll n C.gates (initMask (shore G)) (initMask (shore H)) (fun g h => (ok g h).2)
  change (elim n C.gates (initMask (shore G))).2.length+
    (elim n C.gates (initMask (shore H))).2.length+1≤C.gates.length
  simp only [initMask,List.length_nil,Int.natCast_zero,zero_add] at S exclusive ⊢
  omega
end PEqualNP.Outside.L_meta_18539
