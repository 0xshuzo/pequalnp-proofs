import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55543.Paid

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

/-! ## Section 1: Self-contained circuit simplification, relabeling, and gate elimination -/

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


end PEqualNP.Outside.L_meta_55543.Paid


namespace PEqualNP.Outside.L_meta_55543.Core

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents


abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

/-! ## Section 1: Self-contained circuit simplification, relabeling, and gate elimination -/

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

/-! ## NOT-free circuits give NOT-free Runs (a copy of run_live with the NOT branch removed) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

/-- bit `i` is set when some wire differs at points `i` and `d + i` -/
def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

/-- the union of the wires that are false at point `q` -/
def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

/-- `pD` entries `(d, R)`: every bit `i` of `R` has `y i ≠ y (d + i)`, both inside the mask.
`pM` entries `(q, P)`: `y q` is false and every bit of `P` is a true point of `y`. -/
def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

/-- a bit map of tables: bit `k` of `actL pi w` is bit `pi[k]` of `w` (a symmetry of the target) -/
def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

/-- a successor not stored as it is may be stored up to the symmetry named by its hint -/
def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  · dsimp only
    split
    · rename_i hh
      exact Nat.ble_eq.mpr (probe_run h _ _ _ _ hh.1 hh.2)
    · rfl
def probeRoots : List (List Nat × Nat) := []
def urootHint (ws : List Nat) : Nat := (probeRoots.lookup (isort ws)).getD 0

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && ucheck m y t ys ((h.lookup tag).getD 0) && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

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
        (fun tag ys => via y pD pM t ys && ucheck m y t ys ((h.lookup tag).getD 0) && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ucheck_sound hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || !ucheck m y cap zs (urootHint zs) || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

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
    have hd := via_sound hp hcap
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


def input {n : Nat} (i j : Fin n) : Fin n → Bool := fun k => decide (k = i ∨ k = j)
def codePair (p : Fin 5 × Fin 5) : Nat := 2 ^ p.1.val ||| 2 ^ p.2.val
def reference (x : Fin 5 → Bool) := decide (∃ i j : Fin 5, (fun k=>decide (k=i ∨ k=j))=x ∧ (4344764:Nat).testBit (6 * min i.val j.val + max i.val j.val)=true)
def samplePairs : List (Fin 5 × Fin 5) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]
def points := samplePairs.map codePair
theorem rowCode : ∀ i j : Fin 5, pt 5 (codePair (i,j)) = input i j := by decide +kernel

theorem enc_congr_rows {n : Nat} (f g : BFn n) (l : List Nat)
    (h : ∀ v ∈ l, f (pt n v) = g (pt n v)) : encL f l = encL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [encL]
    rw [h a (by simp), ih (fun v hv => h v (by simp [hv]))]

def M_ : ℕ := 32767

def Y_ : ℕ := 8956

def XS_ : List ℕ := [31, 482, 3652, 13448, 26896]

def PD_ : List (ℕ × ℕ) := [(1, 13186), (2, 2627), (3, 1699), (4, 211), (5, 1003), (6, 119), (7, 185), (8, 94), (9, 45), (10, 20), (11, 8), (12, 6), (13, 1)]

def PM_ : List (ℕ × ℕ) := [(0, 8956), (1, 8956), (8, 8956), (10, 8956), (11, 8956), (12, 8956), (14, 8956)]

def G_ : List (List ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,27,13320,26896] BT.lf) [4,27,13448,27024] BT.lf) [4,27,19447,26896] (BT.nd (BT.nd BT.lf [4,31,13320,26900] BT.lf) [4,31,13324,26896] BT.lf)) [4,31,13448,27028] (BT.nd (BT.nd (BT.nd BT.lf [4,31,13452,27024] BT.lf) [4,31,19443,26896] BT.lf) [4,31,19447,26900] (BT.nd (BT.nd BT.lf [4,155,13448,26896] BT.lf) [4,159,13448,26900] BT.lf))) [4,159,13452,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,204,13471,26896] BT.lf) [4,482,13468,26911] BT.lf) [4,3652,8351,32152] (BT.nd (BT.nd BT.lf [4,13320,26896,32740] BT.lf) [4,13448,26896,32612] BT.lf)) [4,13448,27024,32740] (BT.nd (BT.nd (BT.nd BT.lf [4,19447,26896,32740] BT.lf) [5,4,31,13320,26896] BT.lf) [5,4,31,13448,27024] (BT.nd (BT.nd BT.lf [5,4,31,19447,26896] BT.lf) [5,4,159,13448,26896] BT.lf)))) [5,20,482,13448,26911] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,27,128,13448,26896] BT.lf) [5,27,418,13448,26896] BT.lf) [5,27,482,5871,13448] (BT.nd (BT.nd BT.lf [5,27,482,13448,26896] BT.lf) [5,27,482,13802,26896] BT.lf)) [5,27,482,19319,26896] (BT.nd (BT.nd (BT.nd BT.lf [5,27,507,13448,26896] BT.lf) [5,27,511,13448,26896] BT.lf) [5,27,13448,26896,27122] (BT.nd (BT.nd BT.lf [5,27,13448,26896,32285] BT.lf) [5,31,128,13448,26900] BT.lf))) [5,31,128,13452,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,31,132,13448,26896] BT.lf) [5,31,204,13448,26896] BT.lf) [5,31,443,13448,26896] (BT.nd (BT.nd BT.lf [5,31,482,608,3652,13448,26896] BT.lf) [5,31,482,5867,13448] BT.lf)) [5,31,482,5871,13452] (BT.nd (BT.nd (BT.nd BT.lf [5,31,482,13448,26900] BT.lf) [5,31,482,13448,26902] BT.lf) [5,31,482,13448,26908] (BT.nd (BT.nd BT.lf [5,31,482,13452,26896] BT.lf) [5,31,482,13452,26900] BT.lf))))) [5,31,482,13454,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,31,482,13468,26896] BT.lf) [5,31,482,13516,26896] BT.lf) [5,31,482,13802,26900] (BT.nd (BT.nd BT.lf [5,31,482,13806,26896] BT.lf) [5,31,482,19315,26896] BT.lf)) [5,31,482,19319,26900] (BT.nd (BT.nd (BT.nd BT.lf [5,31,486,13448,26900] BT.lf) [5,31,486,13452,26896] BT.lf) [5,31,486,13802,26896] (BT.nd (BT.nd BT.lf [5,31,507,13448,26896] BT.lf) [5,31,511,13448,26900] BT.lf))) [5,31,511,13452,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,31,511,13516,26896] BT.lf) [5,31,2628,19447,26896] BT.lf) [5,31,3588,13320,26896] (BT.nd (BT.nd BT.lf [5,31,3652,5743,13448] BT.lf) [5,31,3652,5871,13320] BT.lf)) [5,31,3652,5871,19447] (BT.nd (BT.nd (BT.nd BT.lf [5,31,3652,8320,32152] BT.lf) [5,31,3652,13320,26896] BT.lf) [5,31,3652,13448,27024] (BT.nd (BT.nd BT.lf [5,31,3652,13448,27032] BT.lf) [5,31,3652,13448,28048] BT.lf)))) [5,31,3652,19319,27024] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,31,3652,19447,26896] BT.lf) [5,31,3780,13448,27024] BT.lf) [5,31,13320,15948,26896] (BT.nd (BT.nd BT.lf [5,31,13320,16076,26896] BT.lf) [5,31,13320,26896,28500] BT.lf)) [5,31,13320,26896,29115] (BT.nd (BT.nd (BT.nd BT.lf [5,31,13448,15884,26896] BT.lf) [5,31,13448,15948,26896] BT.lf) [5,31,13448,16076,27024] (BT.nd (BT.nd BT.lf [5,31,13448,16883,26896] BT.lf) [5,31,13448,26896,32324] BT.lf))) [5,31,13448,26900,27122] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,31,13448,26900,27126] BT.lf) [5,31,13448,26900,32285] BT.lf) [5,31,13448,27024,28500] (BT.nd (BT.nd BT.lf [5,31,13448,27024,28628] BT.lf) [5,31,13448,27024,29115] BT.lf)) [5,31,13452,26896,27122] (BT.nd (BT.nd (BT.nd BT.lf [5,31,13452,26896,32285] BT.lf) [5,31,16076,19447,26896] BT.lf) [5,31,19447,26896,28500] (BT.nd (BT.nd BT.lf [5,31,19447,26896,29115] BT.lf) [5,128,13448,26896,32740] BT.lf)))))) [5,159,3652,5871,13448] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,159,3652,13448,26896] BT.lf) [5,159,3652,13448,27024] BT.lf) [5,159,3652,19319,26896] (BT.nd (BT.nd BT.lf [5,159,3780,13448,26896] BT.lf) [5,159,13448,16076,26896] BT.lf)) [5,159,13448,26896,28500] (BT.nd (BT.nd (BT.nd BT.lf [5,159,13448,26896,29115] BT.lf) [5,223,3652,13448,26896] BT.lf) [5,223,13448,16076,26896] (BT.nd (BT.nd BT.lf [5,480,13448,26896,32740] BT.lf) [5,482,3652,13471,26911,32152] BT.lf))) [5,482,5871,13448,32740] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,482,13448,26896,32740] BT.lf) [5,482,13448,26900,32736] BT.lf) [5,482,13452,26896,32736] (BT.nd (BT.nd BT.lf [5,482,13802,26896,32740] BT.lf) [5,482,19319,26896,32740] BT.lf)) [5,511,13448,26896,32740] (BT.nd (BT.nd (BT.nd BT.lf [5,511,13471,16076,26896] BT.lf) [5,1183,3652,13448,26896] BT.lf) [5,3652,3679,13320,26896] (BT.nd (BT.nd BT.lf [5,3652,3679,13448,27024] BT.lf) [5,3652,3679,19447,26896] BT.lf)))) [5,3652,3807,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,3652,8351,13448,26896] BT.lf) [5,3652,13320,26896,32736] BT.lf) [5,3652,13448,26896,32608] (BT.nd (BT.nd BT.lf [5,3652,13448,27024,32736] BT.lf) [5,3652,19447,26896,32736] BT.lf)) [5,3679,3780,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [5,13448,26896,27122,32740] BT.lf) [5,13448,26896,32285,32740] BT.lf) [6,4,31,128,13448,26896] (BT.nd (BT.nd BT.lf [6,4,31,482,5871,13448] BT.lf) [6,4,31,482,13448,26896] BT.lf))) [6,4,31,482,13448,26900] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,4,31,482,13452,26896] BT.lf) [6,4,31,482,13802,26896] BT.lf) [6,4,31,482,19319,26896] (BT.nd (BT.nd BT.lf [6,4,31,486,13448,26896] BT.lf) [6,4,31,511,13448,26896] BT.lf)) [6,4,31,13448,26896,27122] (BT.nd (BT.nd (BT.nd BT.lf [6,4,31,13448,26896,32285] BT.lf) [6,4,482,13448,26896,32736] BT.lf) [6,6,31,482,13448,26896] (BT.nd (BT.nd BT.lf [6,12,31,482,13448,26896] BT.lf) [6,20,31,482,13448,26896] BT.lf))))) [6,27,31,482,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,27,482,3652,13448,26896] BT.lf) [6,27,482,13448,26896] BT.lf) [6,27,482,13448,26896,29115] (BT.nd (BT.nd BT.lf [6,31,68,482,13448,26896] BT.lf) [6,31,68,511,13448,26896] BT.lf)) [6,31,128,3652,5871,13448] (BT.nd (BT.nd (BT.nd BT.lf [6,31,128,3652,13448,26896] BT.lf) [6,31,128,3652,13448,27024] BT.lf) [6,31,128,3652,19319,26896] (BT.nd (BT.nd BT.lf [6,31,128,3780,13448,26896] BT.lf) [6,31,128,13448,16076,26896] BT.lf))) [6,31,128,13448,26896,28500] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,128,13448,26896,29115] BT.lf) [6,31,130,3652,13448,26896] BT.lf) [6,31,136,3652,13448,26896] (BT.nd (BT.nd BT.lf [6,31,159,3652,13448,26896] BT.lf) [6,31,192,3652,13448,26896] BT.lf)) [6,31,192,13448,16076,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,226,3652,5871,13448] BT.lf) [6,31,226,3652,13448,26896] BT.lf) [6,31,384,3652,13448,26896] (BT.nd (BT.nd BT.lf [6,31,418,3652,13448,26896] BT.lf) [6,31,418,13448,26896,29115] BT.lf)))) [6,31,480,3652,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,486,13448,26896] BT.lf) [6,31,482,1028,13448,26896] BT.lf) [6,31,482,1604,5871,13448] (BT.nd (BT.nd BT.lf [6,31,482,1604,13448,26896] BT.lf) [6,31,482,2052,13448,26896] BT.lf)) [6,31,482,2628,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,2628,19319,26896] BT.lf) [6,31,482,3588,13448,26896] BT.lf) [6,31,482,3652,5871,13448] (BT.nd (BT.nd BT.lf [6,31,482,3652,5871,13802] BT.lf) [6,31,482,3652,5871,19319] BT.lf))) [6,31,482,3652,13320,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,3652,13448,26896] BT.lf) [6,31,482,3652,13448,26896,32159] BT.lf) [6,31,482,3652,13448,26898] (BT.nd (BT.nd BT.lf [6,31,482,3652,13448,26900] BT.lf) [6,31,482,3652,13448,26904] BT.lf)) [6,31,482,3652,13448,26911,32152] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,3652,13448,26960] BT.lf) [6,31,482,3652,13448,27024] BT.lf) [6,31,482,3652,13448,27920] (BT.nd (BT.nd BT.lf [6,31,482,3652,13450,26896] BT.lf) [6,31,482,3652,13452,26896] BT.lf))))))) [6,31,482,3652,13464,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,3652,13471,26896,32152] BT.lf) [6,31,482,3652,13512,26896] BT.lf) [6,31,482,3652,13704,26896] (BT.nd (BT.nd BT.lf [6,31,482,3652,13802,26896] BT.lf) [6,31,482,3652,15496,26896] BT.lf)) [6,31,482,3652,18965,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,3652,19319,26896] BT.lf) [6,31,482,3652,19447,26896] BT.lf) [6,31,482,3654,13448,26896] (BT.nd (BT.nd BT.lf [6,31,482,3660,13448,26896] BT.lf) [6,31,482,3668,13448,26896] BT.lf))) [6,31,482,3780,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,3908,13448,26896] BT.lf) [6,31,482,4070,5871,13448] BT.lf) [6,31,482,4070,13448,26896] (BT.nd (BT.nd BT.lf [6,31,482,4070,13802,26896] BT.lf) [6,31,482,4070,19319,26896] BT.lf)) [6,31,482,4267,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,5871,13448,16076] BT.lf) [6,31,482,5871,13448,28500] BT.lf) [6,31,482,5871,13448,29115] (BT.nd (BT.nd BT.lf [6,31,482,11844,13448,26896] BT.lf) [6,31,482,13448,13452,26896] BT.lf)))) [6,31,482,13448,16076,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,13448,16366,26896] BT.lf) [6,31,482,13448,16691,26896] BT.lf) [6,31,482,13448,26896,26900] (BT.nd (BT.nd BT.lf [6,31,482,13448,26896,28500] BT.lf) [6,31,482,13448,26896,28662] BT.lf)) [6,31,482,13448,26896,28697] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,13448,26896,29115] BT.lf) [6,31,482,13448,26896,29179] BT.lf) [6,31,482,13448,26896,30139] (BT.nd (BT.nd BT.lf [6,31,482,13448,26896,31163] BT.lf) [6,31,482,13448,26896,32732] BT.lf))) [6,31,482,13448,26896,32740] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,13448,26896,32763] BT.lf) [6,31,482,13448,26900] BT.lf) [6,31,482,13448,26911,28500] (BT.nd (BT.nd BT.lf [6,31,482,13452,26896] BT.lf) [6,31,482,13471,16076,26896] BT.lf)) [6,31,482,13802,16076,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,482,13802,16366,26896] BT.lf) [6,31,482,13802,26896,28500] BT.lf) [6,31,482,13802,26896,29115] (BT.nd (BT.nd BT.lf [6,31,482,16076,19319,26896] BT.lf) [6,31,482,19319,26896,28500] BT.lf))))) [6,31,482,19319,26896,29115] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,486,3652,13448,26896] BT.lf) [6,31,490,3652,13448,26896] BT.lf) [6,31,498,3652,13448,26896] (BT.nd (BT.nd BT.lf [6,31,511,3652,5871,13448] BT.lf) [6,31,511,3652,13448,26896] BT.lf)) [6,31,511,3652,19319,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,511,13448,16076,26896] BT.lf) [6,31,511,13448,26896,28500] BT.lf) [6,31,511,13448,26896,29115] (BT.nd (BT.nd BT.lf [6,31,1152,3652,13448,26896] BT.lf) [6,31,1506,3652,13448,26896] BT.lf))) [6,31,2530,3652,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,3588,13448,26896,32285] BT.lf) [6,31,3652,3780,13448,26896] BT.lf) [6,31,3652,4070,5871,13448] (BT.nd (BT.nd BT.lf [6,31,3652,4070,13448,26896] BT.lf) [6,31,3652,4070,19319,26896] BT.lf)) [6,31,3652,4095,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,3652,5645,13448,26896] BT.lf) [6,31,3652,5871,13448,27122] BT.lf) [6,31,3652,5871,13448,32285] (BT.nd (BT.nd BT.lf [6,31,3652,8320,13448,26896] BT.lf) [6,31,3652,8674,13448,26896] BT.lf)))) [6,31,3652,13320,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,3652,13320,26896] BT.lf) [6,31,3652,13320,26896,32285] BT.lf) [6,31,3652,13448,19447,26896] (BT.nd (BT.nd BT.lf [6,31,3652,13448,26896,27024] BT.lf) [6,31,3652,13448,26896,27122] BT.lf)) [6,31,3652,13448,26896,27135] (BT.nd (BT.nd (BT.nd BT.lf [6,31,3652,13448,26896,28662] BT.lf) [6,31,3652,13448,26896,28697] BT.lf) [6,31,3652,13448,26896,32256] (BT.nd (BT.nd BT.lf [6,31,3652,13448,26896,32285] BT.lf) [6,31,3652,13448,26896,32287] BT.lf))) [6,31,3652,13448,26896,32349] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,3652,13448,26896,32541] BT.lf) [6,31,3652,13448,26896,32639] BT.lf) [6,31,3652,13448,27024] (BT.nd (BT.nd BT.lf [6,31,3652,13448,27122,32152] BT.lf) [6,31,3652,13802,26896,32285] BT.lf)) [6,31,3652,19319,19447,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,31,3652,19319,26896,27122] BT.lf) [6,31,3652,19319,26896,32285] BT.lf) [6,31,3652,19447,26896] (BT.nd (BT.nd BT.lf [6,31,4070,13448,26896,27122] BT.lf) [6,31,4070,13448,26896,28500] BT.lf)))))) [6,31,4070,13448,26896,29115] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,31,4070,13448,26896,32285] BT.lf) [6,31,13448,16076,26896,27122] BT.lf) [6,31,13448,16076,26896,32285] (BT.nd (BT.nd BT.lf [6,31,13448,26896,27122,28500] BT.lf) [6,31,13448,26896,27122,28662] BT.lf)) [6,31,13448,26896,27122,29115] (BT.nd (BT.nd (BT.nd BT.lf [6,31,13448,26896,28500,28662] BT.lf) [6,31,13448,26896,28500,32285] BT.lf) [6,31,13448,26896,29115,32285] (BT.nd (BT.nd BT.lf [6,95,482,3652,13448,26896] BT.lf) [6,128,159,3652,13448,26896] BT.lf))) [6,128,3652,3679,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,128,3652,13448,26896,32736] BT.lf) [6,159,482,3652,13448,26896] BT.lf) [6,159,3652,13448,26896] (BT.nd (BT.nd BT.lf [6,287,482,3652,13448,26896] BT.lf) [6,480,3652,13448,26896,32736] BT.lf)) [6,482,1055,3652,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,482,2079,3652,13448,26896] BT.lf) [6,482,3652,3679,5871,13448] BT.lf) [6,482,3652,3679,13448,26896] (BT.nd (BT.nd BT.lf [6,482,3652,3679,13802,26896] BT.lf) [6,482,3652,3679,19319,26896] BT.lf)))) [6,482,3652,5871,13448,32736] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,482,3652,8223,13448,26896] BT.lf) [6,482,3652,13448,13471,26896,26911] BT.lf) [6,482,3652,13448,26896,29088] (BT.nd (BT.nd BT.lf [6,482,3652,13448,26896,32736] BT.lf) [6,482,3652,13448,26896,32740] BT.lf)) [6,482,3652,13802,26896,32736] (BT.nd (BT.nd (BT.nd BT.lf [6,482,3652,19319,26896,32736] BT.lf) [6,482,3679,13448,26896,29115] BT.lf) [6,482,4070,13448,26896,32736] (BT.nd (BT.nd BT.lf [6,482,13448,16076,26896,32736] BT.lf) [6,482,13448,26896,28500,32736] BT.lf))) [6,482,13448,26896,29115,32736] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,482,13448,26896,32736,32740] BT.lf) [6,482,13448,26896,32740] BT.lf) [6,511,3652,3679,13448,26896] (BT.nd (BT.nd BT.lf [6,511,3652,13448,13471,26896] BT.lf) [6,511,3652,13448,26896,32736] BT.lf)) [6,3652,3679,4070,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [6,3652,3679,4095,13448,26896] BT.lf) [6,3652,3679,13448,26896,27122] BT.lf) [6,3652,3679,13448,26896,32285] (BT.nd (BT.nd BT.lf [6,3652,4070,13448,26896,32736] BT.lf) [6,3652,13448,26896,27122,32736] BT.lf))))) [6,3652,13448,26896,32285,32736] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,2,31,482,3652,13448,26896] BT.lf) [7,4,31,482,3652,13448,26896] BT.lf) [7,4,31,482,13448,26896] (BT.nd (BT.nd BT.lf [7,8,31,482,3652,13448,26896] BT.lf) [7,16,31,482,3652,13448,26896] BT.lf)) [7,31,31,482,3652,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [7,31,64,482,3652,13448,26896] BT.lf) [7,31,128,482,3652,13448,26896] BT.lf) [7,31,128,3652,13448,26896] (BT.nd (BT.nd BT.lf [7,31,256,482,3652,13448,26896] BT.lf) [7,31,482,482,3652,13448,26896] BT.lf))) [7,31,482,511,3652,13448,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,31,482,1024,3652,13448,26896] BT.lf) [7,31,482,2048,3652,13448,26896] BT.lf) [7,31,482,3652,3652,13448,26896] (BT.nd (BT.nd BT.lf [7,31,482,3652,3679,13448,26896] BT.lf) [7,31,482,3652,4070,13448,26896] BT.lf)) [7,31,482,3652,5871,13448] (BT.nd (BT.nd (BT.nd BT.lf [7,31,482,3652,5871,13448,26896] BT.lf) [7,31,482,3652,8192,13448,26896] BT.lf) [7,31,482,3652,13448,13448,26896] (BT.nd (BT.nd BT.lf [7,31,482,3652,13448,13471,26896] BT.lf) [7,31,482,3652,13448,13802,26896] BT.lf)))) [7,31,482,3652,13448,16076,26896] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,31,482,3652,13448,19319,26896] BT.lf) [7,31,482,3652,13448,26896] BT.lf) [7,31,482,3652,13448,26896,26896] (BT.nd (BT.nd BT.lf [7,31,482,3652,13448,26896,26911] BT.lf) [7,31,482,3652,13448,26896,27122] BT.lf)) [7,31,482,3652,13448,26896,28500] (BT.nd (BT.nd (BT.nd BT.lf [7,31,482,3652,13448,26896,29115] BT.lf) [7,31,482,3652,13448,26896,32152] BT.lf) [7,31,482,3652,13448,26896,32285] (BT.nd (BT.nd BT.lf [7,31,482,3652,13448,26896,32736] BT.lf) [7,31,482,3652,13802,26896] BT.lf))) [7,31,482,3652,19319,26896] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,31,482,4070,13448,26896] BT.lf) [7,31,482,13448,16076,26896] BT.lf) [7,31,482,13448,26896,28500] (BT.nd (BT.nd BT.lf [7,31,482,13448,26896,29115] BT.lf) [7,31,511,3652,13448,26896] BT.lf)) [7,31,3652,4070,13448,26896] (BT.nd (BT.nd (BT.nd BT.lf [7,31,3652,13448,26896,27122] BT.lf) [7,31,3652,13448,26896,32285] BT.lf) [7,482,3652,3679,13448,26896] (BT.nd (BT.nd BT.lf [7,482,3652,13448,26896,32736] BT.lf) [8,31,482,3652,13448,26896] BT.lf))))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := [([4,27,13320,26896],[(0,131145),(2,65643),(4,131145),(6,131145),(8,131145),(10,98379)]),([4,27,13448,27024],[(0,131145),(2,65643),(4,131145),(6,131145),(8,131145),(10,98379)]),([4,27,19447,26896],[(0,131145),(2,65643),(4,131145),(6,131145),(8,131145),(10,75873)]),([4,31,13320,26900],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,98475)]),([4,31,13324,26896],[(0,131241),(2,163915),(4,131241),(6,131241),(8,131241),(10,65707)]),([4,31,13448,27028],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,98475)]),([4,31,13452,27024],[(0,131241),(2,163915),(4,131241),(6,131241),(8,131241),(10,65707)]),([4,31,19443,26896],[(0,131241),(2,163915),(4,131241),(6,131241),(8,131241),(10,174145)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := [([4,31,19447,26900],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,174177)]),([4,155,13448,26896],[(0,131145),(2,65643),(4,131145),(6,131145),(8,131145),(10,98379)]),([4,159,13448,26900],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,98475)]),([4,159,13452,26896],[(0,131241),(2,163915),(4,131241),(6,131241),(8,131241),(10,65707)]),([4,204,13471,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,139425),(58,131241),(61,131241),(73,139425),(74,131241)]),([4,482,13468,26911],[(0,75938),(2,75938),(4,75938),(6,75938),(8,75938),(10,65835),(58,75938),(61,75937),(73,65835)]),([4,3652,8351,32152],[(0,98473),(2,98473),(4,98473),(6,98473),(8,98473),(10,106657),(58,98379),(61,98473),(73,106657)]),([4,13320,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,131145)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := [([4,13448,26896,32612],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,131145)]),([4,13448,27024,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,131145)]),([4,19447,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,131145)]),([5,4,31,13320,26896],[(0,131241),(2,131241),(4,131241),(6,163947),(8,131241),(10,131241),(12,131241),(14,98475),(58,131241),(61,131241),(73,131241),(74,131241),(97,98475),(98,131241)]),([5,4,31,13448,27024],[(0,131241),(2,131241),(4,131241),(6,163947),(8,131241),(10,131241),(12,131241),(14,98475),(58,131241),(61,131241),(73,131241),(74,131241),(97,98475),(98,131241)]),([5,4,31,19447,26896],[(0,131241),(2,131241),(4,131241),(6,163947),(8,131241),(10,131241),(12,131241),(14,174177),(58,131241),(61,131241),(74,131241),(77,131241),(97,174177),(98,131241)]),([5,4,159,13448,26896],[(0,131241),(2,131241),(4,131241),(6,163947),(8,131241),(10,131241),(12,131241),(14,98475),(58,131241),(61,131241),(73,131241),(74,131241),(97,98475),(98,131241)]),([5,20,482,13448,26911],[(0,108706),(2,108706),(4,108706),(6,108706),(8,108706),(10,108706),(12,108706),(14,98603),(57,108706),(58,108706),(73,108706),(74,108706),(82,108706),(85,108705),(98,108706),(101,108706),(105,98603)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_3 : List (List ℕ × List (ℕ × ℕ)) := [([5,27,128,13448,26896],[(0,131145),(2,65643),(4,131145),(6,131145),(8,131145),(10,131145),(12,131145),(14,98379),(57,131145),(58,131145),(82,131145),(85,131145),(105,98379),(106,131145)]),([5,27,418,13448,26896],[(0,131148),(2,65643),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(82,131148),(85,131145),(105,132265)]),([5,27,482,5871,13448],[(0,98379),(2,65643),(4,98379),(6,98379),(8,98379),(10,131148),(12,98379),(14,75873),(58,98379),(85,98379),(106,98379),(109,98379)]),([5,27,482,13448,26896],[(0,131148),(2,65643),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(82,131148),(85,131145),(105,132265)]),([5,27,482,13802,26896],[(0,131148),(2,65643),(4,131148),(6,99499),(8,131148),(10,131148),(12,131148),(14,98379),(82,131148),(85,131148)]),([5,27,482,19319,26896],[(0,131148),(2,65643),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,75873),(58,131148),(81,131145),(82,131148),(105,132265)]),([5,27,507,13448,26896],[(0,131148),(2,163977),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(61,131148),(73,131148),(85,131145),(105,131241)]),([5,27,511,13448,26896],[(0,131145),(2,65673),(4,131145),(6,131145),(8,131145),(10,131145),(12,131145),(14,98603),(58,131145),(61,131145),(73,131145),(85,131145),(105,131145)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_4 : List (List ℕ × List (ℕ × ℕ)) := [([5,27,13448,26896,27122],[(0,132265),(2,65643),(4,132265),(6,132265),(8,132265),(10,98379),(12,132265),(14,132265),(82,132265),(98,131241),(110,131145),(114,132265),(117,132265)]),([5,27,13448,26896,32285],[(0,131148),(2,65643),(4,131148),(6,131148),(8,131148),(10,98379),(12,131148),(14,131148),(98,131148),(109,131148),(110,131145),(114,131145)]),([5,31,128,13448,26900],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,65705),(12,65705),(14,98475),(57,65705),(58,65705),(82,65705),(85,65705),(105,98475),(106,65705)]),([5,31,128,13452,26896],[(0,131241),(2,163915),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65707),(57,131241),(58,131241),(82,131241),(85,131241),(105,65707),(106,131241)]),([5,31,132,13448,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98475),(57,131241),(82,131241),(105,98475),(106,131241)]),([5,31,204,13448,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,434347),(57,131241),(73,131241),(74,131241),(82,131241),(105,434347),(106,131241)]),([5,31,443,13448,26896],[(0,131241),(2,163977),(4,131241),(6,65771),(8,131241),(10,131241),(12,131241),(14,98507),(61,131148),(73,131241),(105,239681)]),([5,31,482,608,3652,13448,26896],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_5 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,482,5867,13448],[(0,98603),(2,164940),(4,98603),(6,98603),(8,98603),(10,65705),(12,98603),(14,305249),(58,98603),(85,98603),(106,98603),(109,98475)]),([5,31,482,5871,13452],[(0,65835),(2,164939),(4,65835),(6,65835),(8,65835),(10,131241),(12,65835),(14,305217),(58,65835),(85,65835),(106,65835),(109,65707)]),([5,31,482,13448,26900],[(0,65705),(2,164940),(4,65705),(6,65705),(8,65705),(10,65705),(12,65705),(14,98603),(58,65705),(82,65705),(85,65705),(105,66729)]),([5,31,482,13448,26902],[(0,65705),(2,294988),(4,65705),(6,66795),(8,65705),(10,65705),(12,65705),(14,98603),(57,65698),(82,65705)]),([5,31,482,13448,26908],[(0,65705),(2,164940),(4,65705),(6,65705),(8,65705),(10,65705),(12,65705),(14,437547),(58,65705),(73,65705),(74,65705),(82,65705),(85,65705),(105,66729)]),([5,31,482,13452,26896],[(0,131241),(2,164939),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65835),(58,131241),(82,131241),(85,131241),(105,132265)]),([5,31,482,13452,26900],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(58,131241),(82,131241),(85,131241),(105,132265)]),([5,31,482,13454,26896],[(0,131241),(2,230475),(4,131241),(6,66795),(8,131241),(10,131241),(12,131241),(14,65835),(82,131241),(85,131241),(105,239682)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_6 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,482,13468,26896],[(0,436393),(2,164939),(4,436393),(6,436393),(8,436393),(10,436393),(12,436393),(14,65835),(58,436393),(82,436393),(85,436393),(97,75938),(98,436393),(105,65835)]),([5,31,482,13516,26896],[(0,131241),(2,164939),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65835),(58,131241),(82,131241),(85,131241),(105,132265)]),([5,31,482,13802,26900],[(0,65705),(2,164940),(4,65705),(6,99499),(8,65705),(10,65705),(12,65705),(14,98603),(82,65705),(85,65705)]),([5,31,482,13806,26896],[(0,131241),(2,164939),(4,131241),(6,66731),(8,131241),(10,131241),(12,131241),(14,65835),(82,131241),(85,131241)]),([5,31,482,19315,26896],[(0,131241),(2,164939),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,305217),(58,131241),(81,131241),(82,131241),(105,132265)]),([5,31,482,19319,26900],[(0,65705),(2,164940),(4,65705),(6,65705),(8,65705),(10,65705),(12,65705),(14,305249),(58,65705),(81,65705),(82,65705),(105,66729)]),([5,31,486,13448,26900],[(0,66729),(2,164937),(4,66729),(6,66729),(8,66729),(10,66729),(12,66729),(14,98603),(58,65705),(82,66729),(85,65705),(105,66729)]),([5,31,486,13452,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,66859),(58,131241),(85,131241),(105,132265)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_7 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,486,13802,26896],[(0,131241),(2,164971),(4,131241),(6,99393),(8,131241),(10,131241),(12,131241),(14,98370)]),([5,31,507,13448,26896],[(0,131241),(2,163977),(4,131241),(6,65771),(8,131241),(10,131241),(12,131241),(14,98603),(61,131148),(73,131241),(105,239681)]),([5,31,511,13448,26900],[(0,65705),(2,163913),(4,65705),(6,65705),(8,65705),(10,65705),(12,65705),(14,98603),(58,65705),(61,65705),(73,65705),(85,65705),(105,65705)]),([5,31,511,13452,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65835),(58,131241),(61,131241),(73,131241),(85,131241),(105,131241)]),([5,31,511,13516,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65835),(58,131241),(61,131241),(73,131241),(85,131241),(105,131241)]),([5,31,2628,19447,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,174177),(57,131148),(62,131241),(82,131241),(85,131241),(105,174177)]),([5,31,3588,13320,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,436521)]),([5,31,3652,5743,13448],[(0,98477),(2,163949),(4,98477),(6,98477),(8,98477),(10,131241),(12,98477),(14,176225),(57,98379),(62,98475),(85,98477),(105,240843)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_8 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,3652,5871,13320],[(0,98477),(2,163949),(4,98477),(6,98477),(8,98477),(10,131241),(12,98477),(14,176225),(57,98379),(62,98475),(85,98477),(105,437451)]),([5,31,3652,5871,19447],[(0,176225),(2,163949),(4,176225),(6,176225),(8,176225),(10,131241),(12,176225),(14,98477),(57,75873),(62,174177),(85,176225),(109,174177)]),([5,31,3652,8320,32152],[(0,98473),(2,163945),(4,98473),(6,98473),(8,98473),(10,98473),(12,98473),(14,172129),(57,98379),(62,98473),(73,98473),(74,98473),(81,98473),(82,98473),(105,106657),(114,98473),(117,98473)]),([5,31,3652,13320,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,436425)]),([5,31,3652,13448,27024],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,239817)]),([5,31,3652,13448,27032],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,237741),(57,131148),(62,131241),(73,110761),(74,98473),(81,131241),(105,239817)]),([5,31,3652,13448,28048],[(0,131241),(2,163949),(4,131241),(6,239681),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(82,131241)]),([5,31,3652,19319,27024],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,176225),(57,131148),(62,131241),(85,131241),(105,239817)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_9 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,3652,19447,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,176225),(57,131148),(62,131241),(85,131241),(105,436425)]),([5,31,3780,13448,27024],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,239817)]),([5,31,13320,15948,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,437451),(58,131241),(78,131241),(82,131241),(85,131241),(113,436425)]),([5,31,13320,16076,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,437451),(58,131241),(78,131241),(82,131241),(85,131241),(113,436425)]),([5,31,13320,26896,28500],[(0,436425),(2,163949),(4,436425),(6,436425),(8,436425),(10,98477),(12,436425),(14,436425),(74,436425),(102,436393),(106,436425),(114,436425),(117,436425)]),([5,31,13320,26896,29115],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,98477),(12,131241),(14,131241),(101,131148),(102,131241),(106,131241),(114,131241)]),([5,31,13448,15884,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65771),(58,131241),(85,131241),(113,65771)]),([5,31,13448,15948,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,65771),(58,131241),(85,131241),(113,65771)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_10 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,13448,16076,27024],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,240843),(58,131241),(78,131241),(82,131241),(85,131241),(113,239817)]),([5,31,13448,16883,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,239681),(58,131241),(81,437547),(113,239681)]),([5,31,13448,26896,32324],[(0,65771),(2,163977),(4,65771),(6,65771),(8,65771),(10,65771),(12,65771),(14,131241),(57,65643),(97,139425),(114,65771)]),([5,31,13448,26900,27122],[(0,65705),(2,164971),(4,65705),(6,65705),(8,65705),(10,98603),(12,65705),(14,65705),(82,65705),(98,65705),(110,65705),(114,66729)]),([5,31,13448,26900,27126],[(0,66729),(2,164937),(4,66729),(6,66729),(8,66729),(10,98603),(12,66729),(14,66729),(82,66729),(98,65705),(110,65705),(114,66729),(117,66729)]),([5,31,13448,26900,32285],[(0,65705),(2,164940),(4,65705),(6,65705),(8,65705),(10,98603),(12,65705),(14,65705),(98,65705),(109,65705),(110,65705),(114,65833)]),([5,31,13448,27024,28500],[(0,241865),(2,163949),(4,241865),(6,241865),(8,241865),(10,98477),(12,241865),(14,241865),(74,241865),(102,239785),(106,239817),(114,239817)]),([5,31,13448,27024,28628],[(0,239817),(2,163949),(4,239817),(6,239817),(8,239817),(10,98477),(12,239817),(14,239817),(74,239817),(102,239785),(106,239817),(114,239817),(117,239817)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_11 : List (List ℕ × List (ℕ × ℕ)) := [([5,31,13448,27024,29115],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,98477),(12,131241),(14,131241),(101,131148),(102,131241),(106,131241),(114,131241)]),([5,31,13452,26896,27122],[(0,132265),(2,164939),(4,132265),(6,132265),(8,132265),(10,65835),(12,132265),(14,132265),(82,132265),(98,131241),(110,131241),(114,132265),(117,132265)]),([5,31,13452,26896,32285],[(0,131241),(2,164939),(4,131241),(6,131241),(8,131241),(10,65835),(12,131241),(14,131241),(98,131241),(109,131241),(110,131241),(114,131369)]),([5,31,16076,19447,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,207276),(62,131241),(74,131241),(85,131241),(86,131241),(105,436425)]),([5,31,19447,26896,28500],[(0,436425),(2,163949),(4,436425),(6,436425),(8,436425),(10,176225),(12,436425),(14,436425),(74,436425),(102,436393),(110,436425),(114,436425),(117,436425)]),([5,31,19447,26896,29115],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,176225),(12,131241),(14,131241),(101,131148),(102,131241),(110,131241),(114,131241)]),([5,128,13448,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131145),(58,65643),(61,65643),(73,65643),(74,65643),(98,65643),(101,65643)]),([5,159,3652,5871,13448],[(0,98477),(2,163949),(4,98477),(6,98477),(8,98477),(10,131241),(12,98477),(14,176225),(57,98379),(62,98475),(85,98477),(105,437451)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_12 : List (List ℕ × List (ℕ × ℕ)) := [([5,159,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,436425)]),([5,159,3652,13448,27024],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,436425)]),([5,159,3652,19319,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,176225),(57,131148),(62,131241),(85,131241),(105,436425)]),([5,159,3780,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(62,131241),(81,131241),(105,436425)]),([5,159,13448,16076,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,437451),(58,131241),(78,131241),(82,131241),(85,131241),(113,436425)]),([5,159,13448,26896,28500],[(0,436425),(2,163949),(4,436425),(6,436425),(8,436425),(10,98477),(12,436425),(14,436425),(74,436425),(102,436393),(106,436425),(114,436425),(117,436425)]),([5,159,13448,26896,29115],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,98477),(12,131241),(14,131241),(101,131148),(102,131241),(106,131241),(114,131241)]),([5,223,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(57,131148),(62,131241),(81,131241),(105,436521)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_13 : List (List ℕ × List (ℕ × ℕ)) := [([5,223,13448,16076,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,437547),(58,131241),(78,131241),(82,131241),(85,131241),(113,436521)]),([5,480,13448,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131148),(58,65643),(61,65643),(73,65643),(98,65643),(101,65643)]),([5,482,3652,13471,26911,32152],[(96,98473),(136,75977)]),([5,482,5871,13448,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,98379),(61,65643),(74,65643),(77,65643),(101,65643)]),([5,482,13448,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131148),(58,65643),(61,65643),(73,65643),(101,65643)]),([5,482,13448,26900,32736],[(0,164940),(2,164940),(4,164940),(6,164940),(8,164940),(10,164940),(12,164940),(14,65705),(58,164940),(61,163913),(73,164937),(101,294988)]),([5,482,13452,26896,32736],[(0,164939),(2,164939),(4,164939),(6,164939),(8,164939),(10,164939),(12,164939),(14,131241),(58,164939),(61,163915),(73,164939),(101,294987)]),([5,482,13802,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131148),(58,65643),(61,65643)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_14 : List (List ℕ × List (ℕ × ℕ)) := [([5,482,19319,26896,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131148),(57,65643),(58,65643),(73,65643),(101,65643)]),([5,511,13448,26896,32740],[(0,65673),(2,65673),(4,65673),(6,65673),(8,65673),(10,65673),(12,65673),(14,131145),(61,65673),(73,65673),(101,295019),(102,131145),(106,65673)]),([5,511,13471,16076,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,139425),(61,131241),(77,131241),(78,131241),(86,131241),(97,131241),(113,436425)]),([5,1183,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,108609),(8,131241),(10,131241),(12,131241),(14,98379),(57,131148),(62,131241),(105,65643)]),([5,3652,3679,13320,26896],[(0,131148),(2,108609),(4,131148),(6,163949),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(61,131148)]),([5,3652,3679,13448,27024],[(0,131148),(2,108609),(4,131148),(6,163949),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(61,131148)]),([5,3652,3679,19447,26896],[(0,131148),(2,108609),(4,131148),(6,163949),(8,131148),(10,131148),(12,131148),(14,75873),(58,131148),(61,131148)]),([5,3652,3807,13448,26896],[(0,131148),(2,108609),(4,131148),(6,163949),(8,131148),(10,131148),(12,131148),(14,98379),(58,131148),(61,131148)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_15 : List (List ℕ × List (ℕ × ℕ)) := [([5,3652,8351,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(58,131148),(61,131241),(73,131241),(97,98477),(113,98477),(114,131241)]),([5,3652,13320,26896,32736],[(0,163949),(2,163949),(4,163949),(6,163949),(8,163949),(10,163949),(12,163949),(14,131241),(57,163947),(73,163949),(97,131241),(98,163949)]),([5,3652,13448,26896,32608],[(0,163949),(2,163949),(4,163949),(6,163949),(8,163949),(10,163949),(12,163949),(14,131241),(57,163947),(73,163949),(97,131241),(98,163949)]),([5,3652,13448,27024,32736],[(0,163949),(2,163949),(4,163949),(6,163949),(8,163949),(10,163949),(12,163949),(14,131241),(57,163947),(73,163949),(97,131241),(98,163949)]),([5,3652,19447,26896,32736],[(0,163949),(2,163949),(4,163949),(6,163949),(8,163949),(10,163949),(12,163949),(14,131241),(61,163947),(73,163949),(97,131241),(98,163949)]),([5,3679,3780,13448,26896],[(0,131148),(2,163949),(4,131148),(6,108609),(8,131148),(10,131148),(12,131148),(14,98379)]),([5,13448,26896,27122,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,132265),(58,65643),(78,65643),(82,65643),(85,65643),(117,65643)]),([5,13448,26896,32285,32740],[(0,65643),(2,65643),(4,65643),(6,65643),(8,65643),(10,65643),(12,65643),(14,131148),(77,65643),(78,65643),(82,65643),(117,163977)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_16 : List (List ℕ × List (ℕ × ℕ)) := [([6,4,31,128,13448,26896],[(0,131241),(2,131241),(4,131241),(6,163947),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98475),(58,131241),(61,131241),(73,131241),(74,131241),(81,131241),(82,131241),(97,131241),(98,131241),(114,131241),(117,131241),(129,98475),(130,131241),(145,98475),(146,131241)]),([6,4,31,482,5871,13448],[(0,98603),(2,98603),(4,98603),(6,164971),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(58,98603),(61,98603),(73,98603),(74,98603),(82,98603),(98,98603),(101,98603),(117,98603),(129,172161),(130,98603),(146,98603),(149,98475)]),([6,4,31,482,13448,26896],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(73,131241),(74,131241),(82,131241),(97,131241),(98,131241),(114,131241),(117,131241),(129,98603),(130,131241),(145,132265)]),([6,4,31,482,13448,26900],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,65705),(58,131241),(61,131241),(73,131241),(74,131241),(77,65705),(82,131241),(97,131241),(98,131241),(101,65705),(114,131241),(117,131241),(129,98603),(130,131241),(133,131241),(145,132265)]),([6,4,31,482,13452,26896],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131241),(58,131241),(61,131241),(73,131241),(74,131241),(77,131241),(82,131241),(97,131241),(98,131241),(101,131241),(114,131241),(117,131241),(129,98603),(130,131241),(133,131241),(145,132265)]),([6,4,31,482,13802,26896],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,99499),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(73,131241),(74,131241),(97,131241),(98,131241),(114,131241),(117,131241),(129,98603),(130,131241)]),([6,4,31,482,19319,26896],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(58,131241),(61,131241),(73,131241),(74,131241),(82,131241),(98,131241),(101,131241),(113,131241),(114,131241),(129,305249),(130,131241),(145,132265)]),([6,4,31,486,13448,26896],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(74,131241),(77,131241),(82,131241),(97,131241),(98,131241),(114,131241),(117,131241),(129,98603),(130,131241),(145,132265)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_17 : List (List ℕ × List (ℕ × ℕ)) := [([6,4,31,511,13448,26896],[(0,131241),(2,131241),(4,131241),(6,163977),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(74,131241),(77,131241),(82,131241),(85,131241),(97,131241),(98,131241),(105,131241),(117,131241),(129,98603),(130,131241),(145,131241)]),([6,4,31,13448,26896,27122],[(0,132265),(2,132265),(4,132265),(6,164971),(8,132265),(10,132265),(12,132265),(14,98603),(16,132265),(18,132265),(58,132265),(61,132265),(73,132265),(74,132265),(97,98603),(98,132265),(114,132265),(129,132265),(130,132265),(138,131241),(150,131241),(154,132265),(157,132265)]),([6,4,31,13448,26896,32285],[(0,131241),(2,131241),(4,131241),(6,164971),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(61,131241),(73,131241),(74,131241),(97,98603),(98,131241),(130,131241),(133,131241),(138,131241),(149,131241),(150,131241),(154,131369)]),([6,4,482,13448,26896,32736],[(0,164971),(2,164971),(4,164971),(6,164971),(8,164971),(10,164971),(12,164971),(14,164971),(16,164971),(18,131241),(57,164971),(58,164971),(73,164971),(74,164971),(82,164971),(85,163947),(97,164971),(98,164971),(105,164971),(129,131241),(130,164971),(141,295019)]),([6,6,31,482,13448,26896],[(0,131241),(2,131241),(4,131241),(6,295019),(8,131241),(10,66795),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(73,131241),(81,131241),(97,131241),(98,131241),(114,131241),(129,98603),(130,131241),(145,239682)]),([6,12,31,482,13448,26896],[(0,131241),(2,131241),(4,131241),(6,165004),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(58,131241),(61,131241),(73,131241),(74,131241),(82,131241),(97,131241),(98,131241),(105,131241),(106,131241),(114,131241),(117,131241),(129,437547),(130,131241),(145,132265)]),([6,20,31,482,13448,26896],[(0,436393),(2,436393),(4,436393),(6,164971),(8,436393),(10,436393),(12,436393),(14,436393),(16,436393),(18,98603),(58,436393),(61,436393),(73,436393),(74,436393),(82,436393),(97,436393),(98,436393),(114,436393),(117,436393),(129,98603),(130,436393),(137,108706),(138,436393),(145,98603)]),([6,27,31,482,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(62,131148),(73,131241),(74,131241),(81,131241),(82,131241),(85,131148),(97,131241),(105,131241),(109,131148),(114,131241),(117,131241),(129,98603),(137,131148),(141,436300),(145,132265)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_18 : List (List ℕ × List (ℕ × ℕ)) := [([6,27,482,3652,13448,26896],[(0,131148),(2,164973),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,131148),(16,131148),(18,98379),(58,131148),(73,131148),(74,131148),(78,131148),(81,131148),(82,131148),(86,131148),(106,131148),(109,131148),(113,131148),(117,131148),(137,132265),(145,436300),(149,131151)]),([6,27,482,13448,26896],[(1,131148),(3,131148),(5,131148),(7,131148),(9,131148),(11,131148),(13,98379),(15,98379),(59,131148),(63,131148),(75,131148),(79,131148),(83,131148),(87,131148),(99,98379),(103,436300),(107,98379),(111,131148),(115,108609),(119,131148)]),([6,27,482,13448,26896,29115],[(0,131148),(2,164973),(4,131148),(6,131148),(8,131148),(10,131148),(12,131148),(14,98379),(16,131148),(18,131148),(58,131148),(82,131148),(85,131148),(105,132265),(130,131148),(133,131148),(134,131148),(138,131148),(141,131148),(142,131148),(146,131148),(150,131148),(154,131241),(158,98379)]),([6,31,68,482,13448,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131241),(62,131241),(74,131241),(81,131241),(82,131241),(105,131241),(106,131241),(114,131241),(117,131241),(137,98603),(138,131241),(145,132265)]),([6,31,68,511,13448,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131241),(62,131241),(74,131241),(77,131241),(82,131241),(85,131241),(97,131241),(105,131241),(106,131241),(117,131241),(137,98603),(138,131241),(145,131241)]),([6,31,128,3652,5871,13448],[(0,98477),(2,163949),(4,98477),(6,98477),(8,98477),(10,98477),(12,98477),(14,131241),(16,98477),(18,176225),(57,98477),(58,98477),(73,98379),(78,98475),(81,98477),(82,98477),(106,98477),(109,98477),(117,98477),(138,98477),(141,98477),(145,437451)]),([6,31,128,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,98477),(138,131241),(145,436425)]),([6,31,128,3652,13448,27024],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(106,131241),(109,131241),(113,131241),(137,98477),(138,131241),(141,131241),(145,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_19 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,128,3652,19319,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,176225),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(105,131241),(106,131241),(117,131241),(137,176225),(138,131241),(145,436425)]),([6,31,128,3780,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(73,131148),(78,131241),(82,131241),(85,131241),(106,131241),(109,131241),(113,131241),(137,98477),(138,131241),(145,436425)]),([6,31,128,13448,16076,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437451),(57,131241),(58,131241),(74,131241),(82,131241),(85,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(137,437451),(138,131241),(153,436425)]),([6,31,128,13448,26896,28500],[(0,436425),(2,163949),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,98477),(16,436425),(18,436425),(57,436425),(58,436425),(82,436425),(85,436425),(98,436425),(105,98477),(106,436425),(134,436393),(137,436425),(138,436425),(146,436425),(154,436425),(157,436425)]),([6,31,128,13448,26896,29115],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(16,131241),(18,131241),(57,131241),(58,131241),(82,131241),(85,131241),(105,98477),(106,131241),(133,131148),(134,131241),(138,131241),(141,131241),(146,131241),(154,131241)]),([6,31,130,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,98477),(138,131241),(145,436425)]),([6,31,136,3652,13448,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,434349),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(97,131241),(98,131241),(106,131241),(109,131241),(113,131241),(137,434349),(138,131241),(145,436425)]),([6,31,159,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(61,131241),(73,131241),(77,131241),(78,131241),(81,131241),(86,131241),(97,131241),(101,131241),(109,131241),(113,131241),(129,98477),(133,438441),(137,98477),(145,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_20 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,192,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,98477),(138,131241),(145,436521)]),([6,31,192,13448,16076,26896],[(0,131241),(2,163947),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(57,131241),(58,131241),(74,131241),(82,131241),(85,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(137,437547),(138,131241),(153,436521)]),([6,31,226,3652,5871,13448],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,131372),(16,98603),(18,305249),(58,98603),(73,98379),(78,98603),(81,98507),(82,98603),(106,98603),(109,98603),(117,98603),(138,98603),(141,98477),(145,437547)]),([6,31,226,3652,13448,26896],[(0,131372),(2,164973),(4,131372),(6,131372),(8,131372),(10,131372),(12,131372),(14,131372),(16,131372),(18,98603),(58,131372),(73,131148),(78,131369),(81,131276),(82,131372),(106,131372),(109,131241),(113,131372),(137,132265),(138,131372),(145,436521)]),([6,31,384,3652,13448,26896],[(0,131247),(2,163949),(4,131247),(6,131247),(8,131247),(10,131247),(12,131247),(14,131247),(16,131247),(18,98477),(57,131247),(58,131247),(73,131148),(78,131244),(81,131247),(82,131247),(106,131247),(109,131241),(113,131247),(137,98477),(138,131247),(145,436428)]),([6,31,418,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98507),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436428)]),([6,31,418,13448,26896,29115],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98507),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131148),(134,131241),(138,131241),(141,131241),(146,131241),(154,131241)]),([6,31,480,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131241),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,98603),(145,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_21 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,486,13448,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(62,131241),(78,131241),(82,131241),(85,131241),(105,131241),(106,131241),(113,131241),(114,131241),(137,98603),(145,98603)]),([6,31,482,1028,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98605),(58,131241),(73,131241),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(114,131241),(137,132265),(145,98605),(146,131241)]),([6,31,482,1604,5871,13448],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(58,98603),(73,98379),(78,98603),(81,98507),(82,98603),(109,98603),(114,98603),(117,98603),(138,98603),(141,98477),(145,172161)]),([6,31,482,1604,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131241),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425),(146,131241)]),([6,31,482,2052,13448,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(114,131241),(137,132265),(145,98603),(146,131241)]),([6,31,482,2628,13448,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(114,131241),(137,132265),(145,108706)]),([6,31,482,2628,19319,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(105,131241),(106,131241),(114,131241),(117,131241),(137,132265),(145,108706)]),([6,31,482,3588,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436524)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_22 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,3652,5871,13448],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(58,98603),(73,98379),(78,98603),(81,98507),(82,98603),(109,98603),(117,98603),(138,98603),(141,98477),(145,437547)]),([6,31,482,3652,5871,13802],[(0,98603),(2,164973),(4,98603),(6,99501),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(73,98379),(78,98603),(82,98603),(117,98603),(138,98603),(141,98603),(145,437547)]),([6,31,482,3652,5871,19319],[(0,305249),(2,164973),(4,305249),(6,305249),(8,305249),(10,305249),(12,305249),(14,131241),(16,305249),(18,98603),(58,305249),(73,75873),(78,305249),(81,206945),(82,305249),(109,305249),(117,305249),(137,172161),(138,305249),(149,172161)]),([6,31,482,3652,13320,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(106,131241),(109,131241),(113,131241),(137,132265),(141,131247),(145,436425)]),([6,31,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,482,3652,13448,26896,32159],[(172,131241),(180,131247),(188,131241),(196,131241),(204,131241)]),([6,31,482,3652,13448,26898],[(0,131241),(2,131241),(4,131241),(6,132333),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131234),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(113,131241),(145,436425)]),([6,31,482,3652,13448,26900],[(0,131241),(2,164940),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(74,65705),(78,131241),(81,131241),(82,131241),(86,65705),(106,131241),(109,131241),(113,131241),(117,65705),(137,132265),(145,436425),(149,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_23 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,3652,13448,26904],[(0,131241),(2,165007),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,440619),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(97,110761),(98,98473),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,482,3652,13448,26911,32152],[(136,131241),(184,436425),(204,131241)]),([6,31,482,3652,13448,26960],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(106,131241),(113,131241)]),([6,31,482,3652,13448,27024],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(109,131241),(113,131241),(137,132265),(141,131247),(145,436425)]),([6,31,482,3652,13448,27920],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,436289),(12,131241),(14,131241),(16,131241),(18,172161),(58,131241),(73,131148),(81,131241),(82,131241),(106,131241),(109,131241),(114,131241),(137,132265)]),([6,31,482,3652,13450,26896],[(0,131241),(2,230509),(4,131241),(6,99565),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,241762),(145,436425)]),([6,31,482,3652,13452,26896],[(0,131241),(2,164939),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(106,131241),(109,131241),(113,131241),(117,131241),(137,132265),(145,436425),(149,131241)]),([6,31,482,3652,13464,26896],[(0,438441),(2,164973),(4,438441),(6,438441),(8,438441),(10,438441),(12,438441),(14,438441),(16,438441),(18,98603),(58,438441),(73,438348),(78,436393),(81,438441),(82,438441),(106,438441),(109,438441),(113,436393),(129,110754),(130,438441),(137,98603),(145,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_24 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,3652,13471,26896,32152],[(56,139425),(136,98473),(184,436425),(196,438441)]),([6,31,482,3652,13512,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436524)]),([6,31,482,3652,13704,26896],[(0,131305),(2,164973),(4,131305),(6,434413),(8,131305),(10,131305),(12,131305),(14,131305),(16,131305),(18,98603),(58,131305),(73,131148),(78,131305),(81,131276),(82,131305),(106,131241),(109,131247),(113,131305),(145,436524)]),([6,31,482,3652,13802,26896],[(0,131241),(2,164973),(4,131241),(6,99501),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(73,131148),(78,131241),(82,131241),(106,131241),(109,131241),(113,131241),(145,436425)]),([6,31,482,3652,15496,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,437313),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131241),(81,131241),(82,131241),(106,131241),(109,131241),(137,132265),(146,131241)]),([6,31,482,3652,18965,26896],[(0,131241),(2,164973),(4,131241),(6,99501),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(73,131148),(78,131241),(82,131241),(105,131241),(106,131241),(117,131241),(145,436425)]),([6,31,482,3652,19319,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(105,131241),(106,131241),(117,131241),(137,132265),(145,436425)]),([6,31,482,3652,19447,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(106,131241),(109,131241),(117,131241),(137,132265),(141,131247),(145,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_25 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,3654,13448,26896],[(0,131241),(2,197741),(4,131241),(6,66797),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(78,131241),(82,131241),(106,131241),(113,131241),(137,241730),(145,436425)]),([6,31,482,3660,13448,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,440619),(58,131241),(78,131241),(81,131241),(82,131241),(98,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,482,3668,13448,26896],[(0,438441),(2,164973),(4,438441),(6,438441),(8,438441),(10,438441),(12,438441),(14,438441),(16,438441),(18,98603),(58,438441),(78,436393),(81,438441),(82,438441),(106,438441),(109,438441),(113,436393),(130,438441),(137,98603),(145,436425)]),([6,31,482,3780,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(82,131241),(85,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,482,3908,13448,26896],[(0,131273),(2,164973),(4,131273),(6,131273),(8,131273),(10,131273),(12,131273),(14,131273),(16,131273),(18,98603),(58,131273),(73,131148),(78,131241),(81,131273),(82,131241),(106,131273),(109,131247),(113,131273),(137,132271),(145,436425)]),([6,31,482,4070,5871,13448],[(0,98603),(2,164973),(4,98603),(6,66795),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(78,98603),(82,98603),(85,98603),(109,98603),(117,98603),(138,98603),(145,437547)]),([6,31,482,4070,13448,26896],[(0,131241),(2,164973),(4,131241),(6,66795),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(78,131241),(82,131241),(85,131241),(106,131241),(113,131241),(137,239682),(145,436393)]),([6,31,482,4070,13802,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(78,131241),(82,131241),(85,131241),(106,131241),(109,131241),(113,131241),(137,98603),(145,436393)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_26 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,4070,19319,26896],[(0,131241),(2,164973),(4,131241),(6,66795),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(78,131241),(82,131241),(85,131241),(106,131241),(117,131241),(137,239682),(145,436393)]),([6,31,482,4267,13448,26896],[(0,436425),(2,164973),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,436425),(16,436425),(18,98603),(58,436425),(78,436393),(82,436393),(85,436425),(106,436425),(109,436425),(113,436425),(130,436425),(137,98603),(145,131241),(146,436425)]),([6,31,482,5871,13448,16076],[(0,437547),(2,164971),(4,437547),(6,437547),(8,437547),(10,131241),(12,437547),(14,305580),(16,437547),(18,437547),(58,437547),(85,437547),(98,437547),(106,437547),(109,437451),(134,437547),(138,437547),(141,437547),(150,437547),(154,437547),(157,437547)]),([6,31,482,5871,13448,28500],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,436425),(12,98603),(14,305249),(16,98603),(18,98603),(58,98603),(74,98603),(85,98603),(106,98603),(109,98477),(134,98603),(137,66795),(138,98603),(149,131241),(150,98603),(154,437547)]),([6,31,482,5871,13448,29115],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,131241),(12,98603),(14,305249),(16,98603),(18,98603),(58,98603),(85,98603),(106,98603),(109,98477),(133,98379),(134,98603),(138,98603),(141,98507),(150,98603),(154,172161)]),([6,31,482,11844,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,482,13448,13452,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(58,131241),(74,131241),(78,131241),(82,131241),(85,131241),(86,131241),(102,131241),(106,131241),(109,131241),(113,131241),(114,131241),(117,131241),(137,132265),(145,108706),(149,131241),(153,108706)]),([6,31,482,13448,16076,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(58,131241),(74,131241),(82,131241),(85,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(137,132265),(153,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_26 : K_26.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_27 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,13448,16366,26896],[(0,131241),(2,164971),(4,131241),(6,66795),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(74,131241),(82,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(137,239682),(153,436393)]),([6,31,482,13448,16691,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(58,131241),(74,131241),(82,131241),(85,131241),(102,131241),(105,131241),(106,131241),(113,437547),(114,131241),(137,132265),(153,131241)]),([6,31,482,13448,26896,26900],[(0,98603),(2,164971),(4,98603),(6,98603),(8,98603),(10,305249),(12,98603),(14,98603),(16,98603),(18,98603),(58,98603),(82,98603),(85,98475),(98,98603),(102,65705),(105,98603),(106,65705),(110,65836),(114,108706),(118,65705),(134,436393),(137,98603),(138,98603),(146,108706),(153,98603),(154,98603),(157,98603)]),([6,31,482,13448,26896,28500],[(0,436425),(2,164973),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,98603),(16,436425),(18,436425),(58,436425),(82,436425),(85,436425),(98,436425),(105,98603),(134,436393),(137,66795),(138,436393),(146,436425),(154,436425),(157,436425)]),([6,31,482,13448,26896,28662],[(0,436393),(2,164973),(4,436393),(6,66795),(8,436393),(10,436393),(12,436393),(14,98603),(16,436393),(18,436393),(82,436393),(98,436393),(105,239682),(134,436393),(138,436393),(141,436393),(146,436393),(154,436393),(157,436393)]),([6,31,482,13448,26896,28697],[(0,131241),(2,164973),(4,131241),(6,66795),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(82,131241),(105,239682),(134,131241),(137,239682),(138,131241),(146,131241),(154,98603)]),([6,31,482,13448,26896,29115],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131148),(134,131241),(138,131241),(141,131241),(146,131241),(154,131241)]),([6,31,482,13448,26896,29179],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131148),(134,131241),(138,131241),(141,131241),(146,131241),(154,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_27 : K_27.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_28 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,13448,26896,30139],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,172161),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131148),(134,131241),(138,131241),(141,131241),(146,131241),(149,131241),(154,131241)]),([6,31,482,13448,26896,31163],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131241),(134,131241),(138,131241),(141,131241),(146,131241),(154,131241),(157,131241)]),([6,31,482,13448,26896,32732],[(0,436425),(2,164971),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,437547),(16,436425),(18,436425),(58,436425),(74,436425),(82,436425),(85,436425),(98,436425),(105,434475),(134,436393),(138,436393),(141,436425),(146,436425),(149,436425),(154,436425),(157,436425)]),([6,31,482,13448,26896,32740],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131241),(58,131241),(61,65643),(73,65643),(77,65676),(82,131241),(85,131241),(97,65676),(101,65643),(105,132265),(129,65643),(133,164971),(134,131241),(138,131241),(141,131241),(146,131241),(154,436393)]),([6,31,482,13448,26896,32763],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(82,131241),(85,131241),(105,132265),(133,131241),(134,131241),(138,131241),(141,131241),(146,131241),(149,131241),(154,131241),(157,131241)]),([6,31,482,13448,26900],[(1,65705),(3,65705),(5,65705),(7,65705),(9,65705),(11,65705),(13,98603),(15,98603),(59,65705),(63,65705),(75,65705),(79,65705),(83,65705),(87,65705),(99,98603),(103,436393),(107,98603),(111,65836),(115,76962),(119,65705)]),([6,31,482,13448,26911,28500],[(0,436425),(2,436425),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,98603),(16,436425),(18,436425),(57,436386),(58,436425),(73,110793),(82,436425),(85,436425),(98,436425),(101,436425),(105,98603),(133,110754),(134,436393),(137,66795),(138,436393),(146,436425),(157,436425),(158,98603)]),([6,31,482,13452,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,65835),(15,65835),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,65835),(103,436393),(107,65835),(111,131372),(115,75938),(119,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_28 : K_28.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_29 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,482,13471,16076,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(57,131241),(58,131241),(74,131241),(77,131241),(82,131241),(85,131241),(101,131241),(102,131241),(106,131241),(109,131241),(117,131241),(118,131241),(129,145707),(137,132265),(153,436425)]),([6,31,482,13802,16076,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(58,131241),(74,131241),(82,131241),(85,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(137,437547),(153,436425)]),([6,31,482,13802,16366,26896],[(0,131241),(2,164971),(4,131241),(6,99499),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(74,131241),(82,131241),(85,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(153,436393)]),([6,31,482,13802,26896,28500],[(0,436425),(2,164973),(4,436425),(6,99501),(8,436425),(10,436425),(12,436425),(14,98603),(16,436425),(18,436425),(82,436425),(85,436425),(98,436425),(134,436393),(138,436393),(146,436393),(154,436425),(157,436425)]),([6,31,482,13802,26896,29115],[(0,131241),(2,164973),(4,131241),(6,99501),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(82,131241),(85,131241),(133,131148),(134,131241),(138,131241),(146,131241),(154,131241)]),([6,31,482,16076,19319,26896],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305580),(58,131241),(78,131241),(82,131241),(85,131241),(98,131241),(105,131241),(106,131241),(117,131241),(118,131241),(137,132265),(145,436425)]),([6,31,482,19319,26896,28500],[(0,436425),(2,164973),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,305249),(16,436425),(18,436425),(58,436425),(81,436425),(82,436425),(98,436425),(105,305249),(134,436393),(137,66795),(138,436393),(150,436425),(154,436425),(157,436425)]),([6,31,482,19319,26896,29115],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,305249),(16,131241),(18,131241),(58,131241),(81,131241),(82,131241),(105,132265),(133,131148),(134,131241),(138,131241),(141,131241),(150,131241),(154,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_29 : K_29.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_30 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,486,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131241),(78,131241),(81,131241),(86,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,490,3652,13448,26896],[(0,131241),(2,165007),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,99627),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(97,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,498,3652,13448,26896],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,132265),(16,132265),(18,98603),(58,131241),(73,132172),(78,132265),(81,132265),(82,132265),(106,132265),(109,131241),(113,132265),(137,132265),(145,436425)]),([6,31,511,3652,5871,13448],[(0,98603),(2,163977),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,131241),(16,98603),(18,305249),(58,98603),(61,98603),(73,98603),(78,98603),(81,98507),(86,98603),(109,98603),(117,98603),(129,139425),(141,434349),(145,437547)]),([6,31,511,3652,13448,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(61,131241),(73,131241),(78,131241),(81,131241),(86,131241),(97,131241),(109,131241),(113,131241),(137,131241),(145,436425)]),([6,31,511,3652,19319,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,305249),(58,131241),(61,131241),(73,131241),(78,131241),(81,131241),(86,131241),(101,131241),(105,131241),(117,131241),(137,131241),(145,436425)]),([6,31,511,13448,16076,26896],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,437547),(58,131241),(61,131241),(73,131241),(74,131241),(82,131241),(85,131241),(97,131241),(102,131241),(109,131241),(110,131241),(114,131241),(117,131241),(137,131241),(153,436425)]),([6,31,511,13448,26896,28500],[(0,436425),(2,163977),(4,436425),(6,436425),(8,436425),(10,436425),(12,436425),(14,98603),(16,436425),(18,436425),(58,436425),(61,436425),(73,436425),(85,436425),(98,436425),(105,98603),(134,436393),(137,65771),(142,436425),(146,436425),(154,436425),(157,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_30 : K_30.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_31 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,511,13448,26896,29115],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(58,131241),(61,131241),(73,131241),(85,131241),(105,131241),(133,131241),(134,131241),(141,131241),(142,131241),(146,131241),(154,131241)]),([6,31,1152,3652,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,239681),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(73,131148),(81,131241),(106,131241),(109,131241),(114,131241),(137,98477),(138,131241),(145,65771)]),([6,31,1506,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,239681),(12,131241),(14,131241),(16,131241),(18,98507),(58,131241),(73,131148),(81,131241),(109,131241),(137,132265),(145,65771)]),([6,31,2530,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131241),(78,131241),(81,131241),(82,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436425)]),([6,31,3588,13448,26896,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436524),(130,131241),(138,131241),(141,131241),(149,131241),(150,131241),(154,131372)]),([6,31,3652,3780,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131148),(58,131241),(73,131148),(74,131241),(82,131241),(85,131241),(109,131241),(117,131241),(137,98477),(145,98477)]),([6,31,3652,4070,5871,13448],[(0,98507),(2,164973),(4,98507),(6,239682),(8,98507),(10,98507),(12,98507),(14,131241),(16,98507),(18,206945),(57,98379),(74,98507),(82,98507),(85,98507),(109,98507),(117,98507),(149,98477)]),([6,31,3652,4070,13448,26896],[(0,131241),(2,164973),(4,131241),(6,239682),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98507),(57,131148),(74,131241),(82,131241),(85,131241),(117,131241),(137,66795),(145,132265)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_31 : K_31.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_32 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,3652,4070,19319,26896],[(0,131241),(2,164973),(4,131241),(6,239682),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,206945),(57,131148),(74,131241),(82,131241),(85,131241),(113,131241),(137,66795),(145,132265)]),([6,31,3652,4095,13448,26896],[(0,131241),(2,163977),(4,131241),(6,239681),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98507),(57,131148),(74,131241),(77,131241),(82,131241),(85,131241),(97,131241),(117,131241),(137,65771),(145,131241)]),([6,31,3652,5645,13448,26896],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,132265),(16,132265),(18,98603),(57,132265),(62,132265),(74,131241),(82,132265),(85,132265),(105,132265),(117,131241),(137,98603),(145,131372),(146,132265),(154,132265)]),([6,31,3652,5871,13448,27122],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,132265),(12,98603),(14,305249),(16,98603),(18,98603),(57,98379),(62,98603),(85,98603),(105,437547),(113,172162),(130,98603),(137,239682),(138,98507),(149,131372),(150,98603),(158,98477)]),([6,31,3652,5871,13448,32285],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,131241),(12,98603),(14,305249),(16,98603),(18,98603),(57,98379),(62,98603),(85,98603),(105,437547),(130,98603),(138,98507),(141,98603),(150,98603),(157,98603),(158,172161)]),([6,31,3652,8320,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131148),(62,131241),(73,131241),(74,131241),(81,131241),(82,131241),(105,131241),(114,131241),(117,131241),(137,98477),(145,98477),(146,131241),(153,98477),(154,131241)]),([6,31,3652,8674,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131148),(62,131241),(74,131241),(81,131241),(82,131241),(105,131241),(117,131241),(137,98603),(145,132265),(154,131241)]),([6,31,3652,13320,13448,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(57,131148),(62,131241),(74,131241),(81,131241),(82,131241),(98,131241),(102,131241),(105,131241),(106,131241),(110,131241),(114,131241),(117,131241),(118,131241),(137,436425),(145,110753),(153,438505),(157,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_32 : K_32.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_33 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,3652,13320,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,98477),(15,98477),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,98477),(103,438441),(107,98477),(111,131241),(115,110753),(119,131241)]),([6,31,3652,13320,26896,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436425),(130,131241),(134,131241),(138,131241),(141,131241),(142,131241),(146,131241),(149,131241),(150,131241),(154,131372),(158,98477)]),([6,31,3652,13448,19447,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(57,131148),(62,131241),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(98,131241),(106,131241),(109,131241),(113,131241),(117,131241),(118,131241),(137,436425),(145,438505),(149,131241),(153,131241)]),([6,31,3652,13448,26896,27024],[(0,98477),(2,163949),(4,98477),(6,98477),(8,98477),(10,176225),(12,98477),(14,98477),(16,98477),(18,98477),(57,98379),(62,98475),(81,437451),(98,98477),(102,241833),(105,98477),(106,241868),(110,131241),(114,110753),(118,131241),(130,98477),(137,98477),(138,98477),(150,131241),(153,98477),(154,98477),(157,98477)]),([6,31,3652,13448,26896,27122],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,98603),(16,132265),(18,132265),(57,132265),(62,132265),(81,132265),(105,98603),(114,132265),(130,131241),(137,239682),(138,132265),(150,131241),(154,132265),(157,132265)]),([6,31,3652,13448,26896,27135],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131148),(62,131241),(73,131241),(81,131241),(105,98603),(114,131241),(130,131241),(133,131241),(138,131241),(141,131241),(150,131241),(154,131241),(157,131241)]),([6,31,3652,13448,26896,28662],[(0,132265),(2,164973),(4,132265),(6,239682),(8,132265),(10,132265),(12,132265),(14,98507),(16,132265),(18,132265),(57,132172),(105,66795),(114,132265),(130,131241),(138,132265),(141,132265),(150,131241),(154,132265),(157,132265)]),([6,31,3652,13448,26896,28697],[(0,131241),(2,164973),(4,131241),(6,239682),(8,131241),(10,131241),(12,131241),(14,98507),(16,131241),(18,131241),(57,131148),(105,66795),(130,131241),(137,66795),(138,131241),(150,131241),(154,98507)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_33 : K_33.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_34 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,3652,13448,26896,32256],[(0,131241),(2,163977),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131241),(62,131241),(73,131241),(81,131241),(105,436425),(129,139425),(130,131241),(137,131241),(138,131241),(150,131241),(154,438572)]),([6,31,3652,13448,26896,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436425),(130,131241),(138,131241),(141,131241),(149,131241),(150,131241),(154,131372)]),([6,31,3652,13448,26896,32287],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436425),(130,131241),(133,131241),(138,131241),(141,131241),(149,131241),(150,131241),(154,131372)]),([6,31,3652,13448,26896,32349],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98507),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436428),(130,131241),(138,131241),(141,131241),(149,131241),(150,131241),(154,131276)]),([6,31,3652,13448,26896,32541],[(0,131372),(2,164973),(4,131372),(6,131372),(8,131372),(10,131372),(12,131372),(14,98603),(16,131372),(18,131372),(57,131148),(62,131369),(81,131372),(105,436521),(130,131372),(138,131276),(141,131372),(149,131372),(150,131241),(154,131372),(157,131372)]),([6,31,3652,13448,26896,32639],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98477),(16,131241),(18,131241),(57,131148),(62,131241),(81,131241),(105,436425),(130,131241),(133,131241),(138,131241),(141,131241),(149,131241),(150,131241),(154,131241),(157,131241)]),([6,31,3652,13448,27024],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,98477),(15,98477),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,98477),(103,241833),(107,98477),(111,131241),(115,110753),(119,131241)]),([6,31,3652,13448,27122,32152],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,132265),(16,132265),(18,172162),(57,132265),(62,132265),(74,98473),(81,132265),(82,132265),(98,131241),(105,132265),(106,132265),(117,98473),(118,131241),(137,108706),(146,132265),(149,132265),(157,110753),(158,132265)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_34 : K_34.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_35 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,3652,13802,26896,32285],[(0,99501),(2,164973),(4,99501),(6,99501),(8,99501),(10,99501),(12,99501),(14,99501),(16,99501),(18,131241),(57,99501),(62,99499),(81,99499),(105,99501),(141,99501),(149,131241),(150,131241)]),([6,31,3652,19319,19447,26896],[(0,131241),(2,163949),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,172161),(57,131148),(62,131241),(74,131241),(78,131241),(82,131241),(85,131241),(86,131241),(98,131241),(106,131241),(109,131241),(113,131241),(114,131241),(117,131241),(137,436425),(145,131241),(149,176225),(153,131241)]),([6,31,3652,19319,26896,27122],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,305249),(16,132265),(18,132265),(57,132265),(62,132265),(85,132265),(105,305249),(118,305249),(130,131241),(137,239682),(138,132265),(146,131241),(154,132265),(157,132265)]),([6,31,3652,19319,26896,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,305249),(16,131241),(18,131241),(57,131148),(62,131241),(85,131241),(105,436425),(130,131241),(138,131241),(141,131241),(146,131241),(149,99501),(154,131372)]),([6,31,3652,19447,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,176225),(15,176225),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,176225),(103,438441),(107,176225),(111,131241),(115,131241),(119,176225)]),([6,31,4070,13448,26896,27122],[(0,239682),(2,164973),(4,239682),(6,239682),(8,239682),(10,239682),(12,239682),(14,239682),(16,239682),(18,98603),(62,239682),(81,239682),(98,131138),(105,239682),(110,131138),(114,239682),(137,239682),(142,131241),(154,239682),(157,239682)]),([6,31,4070,13448,26896,28500],[(0,66795),(2,164973),(4,66795),(6,66795),(8,66795),(10,66795),(12,66795),(14,66795),(16,66795),(18,98507),(58,65771),(85,65771),(98,66795),(105,66795),(110,66795),(114,66795),(137,66795),(142,131273),(154,66795),(157,66795)]),([6,31,4070,13448,26896,29115],[(0,239682),(2,164973),(4,239682),(6,239682),(8,239682),(10,239682),(12,239682),(14,239682),(16,239682),(18,131241),(58,239681),(85,239681),(105,239682),(133,131148),(141,131241),(142,131241),(154,239682)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_35 : K_35.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_36 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,4070,13448,26896,32285],[(0,66795),(2,164973),(4,66795),(6,66795),(8,66795),(10,66795),(12,66795),(14,66795),(16,66795),(18,131241),(62,66795),(81,66795),(105,66795),(141,131241),(142,131241),(149,131241),(154,66795)]),([6,31,13448,16076,26896,27122],[(0,132265),(2,164971),(4,132265),(6,132265),(8,132265),(10,132265),(12,132265),(14,437547),(16,132265),(18,132265),(58,132265),(78,132265),(82,132265),(85,132265),(106,132265),(113,434475),(130,131241),(142,131241),(145,239682),(150,131241),(154,132265),(157,132265)]),([6,31,13448,16076,26896,32285],[(0,131241),(2,164971),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,437547),(16,131241),(18,131241),(58,131241),(78,131241),(82,131241),(85,131241),(113,436425),(130,131241),(141,131241),(142,131241),(149,131241),(150,131241),(154,131372)]),([6,31,13448,26896,27122,28500],[(0,98603),(2,164973),(4,98603),(6,305249),(8,98603),(10,98603),(12,98603),(14,98603),(16,98603),(18,98603),(74,98603),(82,110754),(98,98603),(110,98477),(114,98603),(117,98603),(134,98603),(138,434475),(146,98603),(149,98603),(153,66795),(154,239682)]),([6,31,13448,26896,27122,28662],[(0,239682),(2,164973),(4,239682),(6,239682),(8,239682),(10,239682),(12,239682),(14,132265),(16,239682),(18,239682),(82,132265),(114,239682),(117,239682),(134,239682),(138,239682),(146,239682),(149,239682),(154,239682),(157,239682)]),([6,31,13448,26896,27122,29115],[(0,132265),(2,164973),(4,132265),(6,132265),(8,132265),(10,98603),(12,132265),(14,132265),(16,132265),(18,132265),(82,132265),(98,131241),(110,131241),(114,132265),(117,132265),(133,132265),(134,132265),(138,132265),(146,132265),(154,132265),(157,132265)]),([6,31,13448,26896,28500,28662],[(0,66795),(2,164973),(4,66795),(6,66795),(8,66795),(10,66795),(12,66795),(14,436425),(16,66795),(18,66795),(74,66795),(114,66795),(117,66795),(130,65771),(142,65771),(146,66795),(149,66795),(154,66795),(157,66795)]),([6,31,13448,26896,28500,32285],[(0,436425),(2,164973),(4,436425),(6,436425),(8,436425),(10,98603),(12,436425),(14,436425),(16,436425),(18,436425),(74,436425),(102,436393),(106,436425),(114,436425),(117,436425),(130,436425),(141,436425),(142,436425),(146,436521),(154,436425),(157,436393)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_36 : K_36.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_37 : List (List ℕ × List (ℕ × ℕ)) := [([6,31,13448,26896,29115,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,98603),(12,131241),(14,131241),(16,131241),(18,131241),(101,131148),(102,131241),(106,131241),(114,131241),(130,131241),(141,131241),(142,131241),(146,131372),(157,66795),(158,239682)]),([6,95,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(73,131148),(78,131241),(81,131241),(106,131241),(109,131241),(113,131241),(137,132265),(145,436524)]),([6,128,159,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,163949),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98477),(57,131241),(58,131241),(61,131241),(73,131241),(74,131241),(77,131241),(81,131148),(86,131241),(97,131241),(98,131241),(101,131241),(113,131241),(129,98477),(130,131241),(133,131241),(145,436425)]),([6,128,3652,3679,13448,26896],[(0,131148),(2,131148),(4,131148),(6,108609),(8,131148),(10,163949),(12,131148),(14,131148),(16,131148),(18,98379),(57,131148),(58,131148),(73,131148),(74,131148),(82,131148),(85,131148),(98,131148),(101,131148),(129,98379),(130,131148)]),([6,128,3652,13448,26896,32736],[(0,163949),(2,163949),(4,163949),(6,163949),(8,163949),(10,163949),(12,163949),(14,163949),(16,163949),(18,131241),(57,163949),(58,163949),(74,163949),(77,163949),(81,163947),(97,163949),(98,163949),(105,163949),(130,163949),(133,163949),(137,131241),(138,163949)]),([6,159,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(109,131241),(113,131241),(137,132265),(141,131247),(145,436425)]),([6,159,3652,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,98477),(15,98477),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,98477),(103,438441),(107,98477),(111,131241),(115,110753),(119,131241)]),([6,287,482,3652,13448,26896],[(0,131372),(2,164973),(4,131372),(6,139501),(8,131372),(10,131372),(12,131372),(14,131372),(16,131372),(18,98603),(73,131148),(78,131372),(81,131276),(82,131372),(106,131372),(113,131372),(138,131372),(145,436524)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_37 : K_37.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_38 : List (List ℕ × List (ℕ × ℕ)) := [([6,480,3652,13448,26896,32736],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,98603),(16,131241),(18,131241),(57,131241),(58,131241),(74,131241),(77,163949),(81,131241),(97,98603),(105,436425),(130,131241),(133,131241),(137,131241),(138,131148)]),([6,482,1055,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,164973),(8,131241),(10,108609),(12,131241),(14,131241),(16,131241),(18,98379),(57,131241),(73,131241),(74,131241),(81,131148),(86,131241),(98,131241),(101,131241),(129,132265),(145,65643)]),([6,482,2079,3652,13448,26896],[(0,131148),(2,131148),(4,131148),(6,164973),(8,131148),(10,142401),(12,131148),(14,131148),(16,131148),(18,98603),(57,131148),(73,131148),(74,131148),(81,131148),(86,131148),(98,131148),(101,131148),(113,131148),(129,132265)]),([6,482,3652,3679,5871,13448],[(0,98379),(2,98379),(4,98379),(6,108609),(8,98379),(10,164973),(12,98379),(14,131148),(16,98379),(18,75873),(57,98379),(73,98379),(82,98379),(85,98379),(101,98379),(130,98379),(133,98379)]),([6,482,3652,3679,13448,26896],[(0,131148),(2,131148),(4,131148),(6,108609),(8,131148),(10,164973),(12,131148),(14,131148),(16,131148),(18,98379),(57,131148),(73,131148),(82,131148),(85,131148),(98,131148),(101,131148),(129,132265)]),([6,482,3652,3679,13802,26896],[(0,131148),(2,99501),(4,131148),(6,108609),(8,131148),(10,164973),(12,131148),(14,131148),(16,131148),(18,98379),(82,131148),(85,131148),(98,131148),(101,131148)]),([6,482,3652,3679,19319,26896],[(0,131148),(2,131148),(4,131148),(6,108609),(8,131148),(10,164973),(12,131148),(14,131148),(16,131148),(18,75873),(57,131148),(73,131148),(82,131148),(85,131148),(97,131148),(98,131148),(129,132265)]),([6,482,3652,5871,13448,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,98603),(57,164973),(58,164973),(77,164973),(85,164973),(98,164973),(101,163949),(105,164971),(133,98603),(137,98603),(138,164973)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_38 : K_38.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_39 : List (List ℕ × List (ℕ × ℕ)) := [([6,482,3652,8223,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(57,131241),(58,131241),(73,131241),(82,131148),(85,131241),(98,131241),(101,131241),(105,131241),(129,132265),(137,98603),(153,98603),(154,131241)]),([6,482,3652,13448,13471,26896,26911],[(80,145707),(136,110793),(168,131241),(196,131241)]),([6,482,3652,13448,26896,29088],[(0,164973),(2,164973),(4,164973),(6,108609),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131148),(57,164973),(74,164973),(77,163949),(97,164973),(133,131148),(137,65643),(138,164973)]),([6,482,3652,13448,26896,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(57,164973),(58,164973),(74,164973),(77,163949),(81,164971),(97,164973),(105,164973),(133,131241),(137,131241),(138,164973)]),([6,482,3652,13448,26896,32740],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131148),(57,164973),(58,164973),(62,65643),(74,164973),(77,163949),(81,164971),(85,65645),(97,164973),(105,164973),(109,65643),(133,131148),(137,131148),(138,164973),(141,164973)]),([6,482,3652,13802,26896,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(58,164973),(74,164973),(77,164973),(81,164971),(105,164973),(137,131241),(138,164973)]),([6,482,3652,19319,26896,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(57,164973),(58,164973),(73,163949),(74,164973),(85,164971),(97,164973),(105,164973),(133,131241),(137,131241),(138,164973)]),([6,482,3679,13448,26896,29115],[(0,108609),(2,108609),(4,108609),(6,108609),(8,108609),(10,108609),(12,108609),(14,108609),(16,108609),(18,131148),(57,108609),(74,108609),(77,108609),(97,108609),(133,108609),(141,131148),(142,131148)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_39 : K_39.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_40 : List (List ℕ × List (ℕ × ℕ)) := [([6,482,4070,13448,26896,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(58,164973),(61,164973),(74,164973),(81,164971),(97,164973),(105,164973),(137,131241)]),([6,482,13448,16076,26896,32736],[(0,164971),(2,164971),(4,164971),(6,164971),(8,164971),(10,164971),(12,164971),(14,164971),(16,164971),(18,131241),(58,164971),(61,163947),(74,164971),(77,163947),(82,164971),(85,164971),(97,164971),(113,164971),(133,131241),(141,165007),(145,131241)]),([6,482,13448,26896,28500,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,436425),(58,164973),(61,163949),(73,164973),(97,164973),(98,164973),(106,164971),(114,164973),(117,164973),(133,436425),(149,164973),(153,436393)]),([6,482,13448,26896,29115,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(58,164973),(61,163949),(73,164973),(98,164973),(101,164973),(106,164971),(114,164973),(133,131241),(153,164971),(158,108609)]),([6,482,13448,26896,32736,32740],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,98603),(12,131241),(14,131241),(16,131241),(18,131241),(58,131241),(61,131241),(73,132265),(98,131241),(101,131241),(102,65643),(106,65643),(110,65676),(114,65676),(118,65643),(130,131241),(133,131241),(138,131241),(146,436393),(153,131148),(154,131241),(157,131241)]),([6,482,13448,26896,32740],[(1,65643),(3,65643),(5,65643),(7,65643),(9,65643),(11,65643),(13,131148),(15,131148),(59,65643),(63,65643),(75,65643),(79,65643),(83,65643),(87,65643),(99,131148),(103,65643),(107,131148),(111,65676),(115,436300),(119,65643)]),([6,511,3652,3679,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,163977),(12,131241),(14,131241),(16,131241),(18,98603),(57,131148),(62,131241),(73,131148),(78,131241),(82,131241),(85,131241),(101,131148),(105,131241),(113,131241),(129,131148),(137,98603)]),([6,511,3652,13448,13471,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,139425),(57,131241),(62,131241),(77,131241),(78,131241),(81,131241),(82,131241),(101,131241),(102,131241),(106,131241),(109,131241),(114,131241),(117,131241),(129,131241),(137,436425),(145,139425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_40 : K_40.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_41 : List (List ℕ × List (ℕ × ℕ)) := [([6,511,3652,13448,26896,32736],[(0,163977),(2,163977),(4,163977),(6,163977),(8,163977),(10,163977),(12,163977),(14,163977),(16,163977),(18,131241),(57,163977),(62,163977),(77,163977),(81,163977),(97,163977),(105,163977),(133,131241),(134,131241),(137,131241),(138,163977),(146,163977)]),([6,3652,3679,4070,13448,26896],[(0,131148),(2,131148),(4,131148),(6,164973),(8,131148),(10,131148),(12,131148),(14,131148),(16,131148),(18,98379),(58,131148),(61,131148),(74,131148),(77,131148),(82,131148),(97,131148),(117,131148),(129,98379),(145,132172)]),([6,3652,3679,4095,13448,26896],[(0,131148),(2,108609),(4,131148),(6,163977),(8,131148),(10,131148),(12,131148),(14,131148),(16,131148),(18,98379),(58,131148),(61,131148),(74,131148),(77,131148),(82,131148),(85,131148),(105,131148),(117,131148),(145,131148)]),([6,3652,3679,13448,26896,27122],[(0,132265),(2,108609),(4,132265),(6,164973),(8,132265),(10,132265),(12,132265),(14,98379),(16,132265),(18,132265),(58,132265),(61,132265),(114,132265),(130,132172),(138,131148),(150,131148),(154,132265),(157,132265)]),([6,3652,3679,13448,26896,32285],[(0,131148),(2,108609),(4,131148),(6,164973),(8,131148),(10,131148),(12,131148),(14,98379),(16,131148),(18,131148),(58,131148),(61,131148),(130,131148),(138,131148),(149,131148),(150,131148),(154,131148)]),([6,3652,4070,13448,26896,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(58,164973),(61,164973),(85,163949),(97,164973),(105,164973),(130,164973),(141,131241)]),([6,3652,13448,26896,27122,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,132265),(57,164971),(73,164973),(82,164973),(97,164973),(98,164973),(110,163949),(114,164973),(117,164973),(129,132265),(130,164973),(157,131241)]),([6,3652,13448,26896,32285,32736],[(0,164973),(2,164973),(4,164973),(6,164973),(8,164973),(10,164973),(12,164973),(14,164973),(16,164973),(18,131241),(57,164971),(73,164973),(98,164973),(101,164973),(109,164973),(110,163949),(114,164973),(129,131241),(130,164973),(157,163977)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_41 : K_41.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_42 : List (List ℕ × List (ℕ × ℕ)) := [([7,2,31,482,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(57,131241),(58,131241),(61,131241),(73,131241),(74,131241),(77,131241),(81,131241),(82,131241),(97,131241),(98,131241),(101,131241),(105,131148),(110,131241),(113,131241),(114,131241),(129,131241),(130,131241),(133,131241),(146,131241),(149,131241),(153,131241),(169,98603),(170,131241),(173,131241),(185,98603),(193,436425)]),([7,4,31,482,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,164973),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(57,131241),(58,131241),(61,131241),(73,131241),(74,131241),(77,131241),(82,131241),(97,131241),(98,131241),(101,131241),(102,131241),(105,131241),(106,131241),(110,131241),(113,131241),(114,131241),(118,131241),(129,131241),(130,131241),(133,131241),(146,131241),(149,131241),(153,131241),(157,131241),(169,98603),(170,131241),(173,131241),(185,132265),(193,436425),(197,131241)]),([7,4,31,482,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98603),(19,98603),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98603),(135,131241),(139,98603),(143,436393),(147,98603),(151,131372),(155,108706),(159,131241)]),([7,8,31,482,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,165007),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,440619),(57,131241),(58,131241),(61,131241),(73,131241),(74,131241),(77,131241),(82,131241),(97,131241),(98,131241),(101,131241),(105,131148),(110,131241),(113,131241),(114,131241),(129,131241),(130,131241),(133,131241),(137,131241),(138,131241),(146,131241),(149,131241),(153,131241),(169,440619),(170,131241),(173,131241),(185,132265),(193,436425)]),([7,16,31,482,3652,13448,26896],[(0,438441),(2,438441),(4,438441),(6,164973),(8,438441),(10,438441),(12,438441),(14,438441),(16,438441),(18,438441),(20,438441),(22,98603),(57,131241),(58,438441),(61,438441),(73,438441),(74,438441),(77,131241),(82,438441),(97,438441),(98,438441),(101,131241),(105,438348),(110,436393),(113,438441),(114,438441),(129,438441),(130,438441),(133,131241),(146,438441),(149,438441),(153,436393),(169,98603),(170,438441),(173,438441),(177,110754),(178,438441),(185,98603),(193,436425)]),([7,31,31,482,3652,13448,26896],[(0,131241),(2,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(49,131241),(50,131241),(53,131241),(54,131241),(73,131241),(74,131241),(77,131241),(97,131241),(101,131241),(102,131241),(113,131241),(114,131241),(129,131241),(133,131241),(146,131241),(149,131241),(153,131241),(169,98603),(173,438441),(185,132265),(193,436425)]),([7,31,64,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(57,131241),(58,131241),(62,131241),(74,131241),(81,131241),(82,131241),(85,131241),(97,131148),(102,131241),(105,131241),(106,131241),(109,131241),(113,131241),(114,131241),(137,131241),(138,131241),(141,131241),(146,131241),(149,131241),(153,131241),(177,98603),(178,131241),(181,131241),(185,132265),(193,436524)]),([7,31,128,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(57,131241),(58,131241),(62,131241),(74,131241),(78,131241),(81,131241),(82,131241),(85,131241),(86,131241),(97,131148),(102,131241),(105,131241),(106,131241),(109,131241),(113,131241),(114,131241),(117,131241),(137,131241),(138,131241),(141,131241),(145,131241),(146,131241),(149,131241),(153,131241),(177,98603),(178,131241),(181,131241),(185,132265),(189,131247),(193,436425)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_42 : K_42.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_43 : List (List ℕ × List (ℕ × ℕ)) := [([7,31,128,3652,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98477),(19,98477),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98477),(135,438441),(139,98477),(143,131241),(147,98477),(151,131241),(155,110753),(159,131241)]),([7,31,256,482,3652,13448,26896],[(0,131372),(2,164973),(4,131372),(6,131372),(8,131372),(10,131372),(12,131372),(14,131372),(16,131372),(18,131372),(20,131372),(22,98603),(57,131372),(58,131372),(62,131241),(74,131372),(81,131241),(82,131372),(85,131372),(97,131148),(102,131372),(105,131372),(106,131372),(109,131241),(113,131276),(114,131372),(137,131372),(138,131372),(141,131241),(146,131372),(149,131247),(153,131372),(177,98603),(178,131372),(181,131372),(185,132271),(186,131372),(193,436524)]),([7,31,482,482,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(62,131241),(65,131241),(66,131241),(69,131241),(70,131241),(97,131148),(102,131241),(105,131241),(106,131241),(109,131241),(137,131241),(138,131241),(141,131241),(153,131241),(177,98603),(181,131372),(193,436425)]),([7,31,482,511,3652,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(61,131241),(62,131241),(74,131241),(77,131241),(78,131241),(81,131241),(82,131241),(85,131241),(86,131241),(97,131241),(102,131241),(105,131241),(106,131241),(109,131241),(113,131241),(117,131241),(118,131241),(129,131241),(137,131241),(138,131241),(141,131241),(145,131241),(149,131241),(153,131241),(169,98603),(177,132265),(181,131372),(185,131241),(189,438572),(193,436425)]),([7,31,482,1024,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,172161),(58,131241),(73,131241),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(97,131148),(102,131241),(105,131241),(106,131241),(113,131241),(114,131241),(117,131241),(138,131241),(141,131241),(145,131241),(146,131241),(149,131241),(153,131241),(154,131241),(177,132265),(185,110754),(186,131241),(189,131241),(193,110754)]),([7,31,482,2048,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(73,131241),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(97,131241),(102,131241),(105,131241),(106,131241),(113,131241),(114,131241),(117,131241),(138,131241),(141,131241),(145,131241),(146,131241),(149,131241),(153,131241),(177,132265),(185,98603),(186,131241),(189,131241),(193,436425),(194,131241)]),([7,31,482,3652,3652,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(73,131148),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(89,131241),(90,131241),(93,131241),(94,131241),(138,131241),(141,131241),(145,131241),(149,131241),(177,132265),(185,98603),(189,131241)]),([7,31,482,3652,3679,13448,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(57,131241),(58,131241),(61,131148),(73,131148),(77,131241),(78,131241),(81,131241),(82,131241),(97,131148),(98,131241),(101,131241),(102,131241),(105,131241),(106,131241),(110,131241),(114,131241),(117,131241),(118,131241),(129,131241),(133,131148),(138,131241),(141,131241),(145,131241),(153,131241),(157,131241),(169,131148),(173,438348),(177,132265),(185,98603),(193,131372),(197,438441)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_43 : K_43.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_44 : List (List ℕ × List (ℕ × ℕ)) := [([7,31,482,3652,4070,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(62,131241),(73,131148),(74,131241),(78,131241),(81,131241),(82,131241),(85,131241),(86,131241),(98,131241),(102,131241),(105,131241),(106,131241),(109,131241),(110,131241),(113,131241),(114,131241),(117,131241),(118,131241),(137,131241),(138,131241),(141,131241),(145,131241),(149,131241),(153,131241),(157,131241),(177,98603),(181,131276),(185,98603),(189,131241),(193,98603),(197,98603)]),([7,31,482,3652,5871,13448],[(1,98603),(3,98603),(5,98603),(7,98603),(9,98603),(11,98603),(13,98603),(15,98603),(17,172161),(19,172161),(59,98603),(63,98603),(75,98603),(79,98603),(83,98603),(87,98603),(99,98603),(103,98603),(107,98603),(111,98603),(115,98603),(119,98603),(131,172161),(135,440619),(139,172161),(143,98603),(147,172161),(151,172161),(155,98603),(159,172161)]),([7,31,482,3652,5871,13448,26896],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,98603),(16,98603),(18,305249),(20,98603),(22,98603),(58,98603),(73,98379),(78,98603),(81,98507),(82,98603),(98,98603),(102,438441),(106,98603),(109,98603),(110,131372),(114,98603),(117,98603),(118,131241),(138,98603),(141,98477),(145,437547),(153,98603),(157,131241),(170,98603),(174,98603),(177,98603),(178,98603),(182,98603),(185,98603),(186,98603),(190,98603),(193,131241),(194,98603),(197,131241),(198,98603),(202,110754),(206,98603)]),([7,31,482,3652,8192,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,98603),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(97,131241),(98,131241),(102,131241),(105,131241),(106,131241),(110,131241),(113,131241),(114,131241),(118,131241),(138,131241),(141,131241),(145,131241),(153,131241),(154,131241),(157,131241),(177,132265),(185,98603),(193,98603),(194,131241),(197,131241),(201,98603),(202,131241)]),([7,31,482,3652,13448,13448,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(20,131241),(22,172161),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(98,131241),(102,131241),(106,131241),(109,131241),(110,131241),(113,131241),(114,131241),(118,131241),(121,131241),(122,131241),(125,131241),(126,131241),(177,132265),(185,436425),(193,110754),(197,131241)]),([7,31,482,3652,13448,13471,26896],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,172161),(57,131241),(58,131241),(73,131241),(78,131241),(81,131241),(82,131241),(101,131241),(102,131241),(106,131241),(109,131241),(113,131241),(114,131241),(130,131241),(133,131241),(134,131241),(138,131241),(141,131241),(142,131241),(146,131241),(149,131241),(150,131241),(154,131241),(157,131241),(158,131241),(177,132265),(185,436425),(205,98603)]),([7,31,482,3652,13448,13802,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,172161),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(98,131241),(102,131241),(106,131241),(109,131241),(110,131241),(113,131241),(114,131241),(118,131241),(130,131241),(134,131241),(138,131241),(141,131241),(142,131241),(145,131241),(146,131241),(150,131241),(153,131241),(154,131241),(157,131241),(158,131241),(177,110754),(185,436425),(193,438505),(197,131241),(201,438441),(205,131372)]),([7,31,482,3652,13448,16076,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,172161),(58,131241),(73,131148),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(98,131241),(106,131241),(109,131241),(113,131241),(117,131241),(118,131241),(130,131241),(134,131241),(138,131241),(141,131241),(142,131241),(145,131241),(146,131241),(149,131241),(150,131241),(154,131241),(157,131241),(158,131241),(177,132265),(185,436524),(189,131241),(193,110754),(201,438572),(205,131241)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_44 : K_44.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_45 : List (List ℕ × List (ℕ × ℕ)) := [([7,31,482,3652,13448,19319,26896],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,131241),(20,131241),(22,172161),(58,131241),(73,131148),(78,131241),(81,131241),(82,131241),(98,131241),(102,131241),(106,131241),(109,131241),(110,131241),(113,131241),(114,131241),(118,131241),(130,131241),(134,131241),(137,131241),(138,131241),(142,131241),(146,131241),(149,131241),(150,131241),(153,131241),(154,131241),(157,131241),(158,131241),(177,132265),(185,436425),(193,110754),(197,131241),(201,131241),(205,98603)]),([7,31,482,3652,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98603),(19,98603),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98603),(135,438441),(139,98603),(143,131372),(147,98603),(151,131241),(155,110754),(159,131241)]),([7,31,482,3652,13448,26896,26896],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,305249),(16,98603),(18,98603),(58,98603),(73,98379),(78,98603),(81,98507),(82,98603),(106,98603),(109,98477),(113,437547),(130,98603),(134,438441),(137,98603),(138,98603),(142,131372),(145,98603),(146,98603),(150,131241),(154,110754),(158,131241),(161,98603),(162,98603),(165,98603),(166,98603)]),([7,31,482,3652,13448,26896,26911],[(0,98603),(2,98603),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,305249),(16,98603),(18,98603),(20,98603),(22,98603),(57,98603),(58,98603),(73,131148),(78,98603),(81,98507),(82,98603),(106,98603),(109,98477),(113,437547),(133,110754),(134,438441),(137,98603),(138,98603),(145,98603),(146,98603),(170,98603),(173,98603),(174,131241),(177,98603),(178,131241),(182,131372),(186,131372),(189,98603),(190,131241),(198,131241),(202,98603),(205,98603),(206,98603)]),([7,31,482,3652,13448,26896,27122],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,305249),(16,98603),(18,98603),(20,98603),(22,98603),(58,132265),(62,98603),(73,98379),(78,98603),(81,98603),(82,98603),(85,132265),(105,110754),(106,98603),(109,132265),(113,437547),(130,98603),(137,132265),(141,132271),(142,131372),(145,98603),(146,98603),(154,110754),(170,131241),(174,438441),(177,132265),(178,98603),(181,98603),(182,131241),(185,98603),(186,98603),(190,131241),(194,438441),(198,131241),(202,98603),(205,98603),(206,98603)]),([7,31,482,3652,13448,26896,28500],[(0,98603),(2,164973),(4,98603),(6,98603),(8,98603),(10,98603),(12,98603),(14,305249),(16,98603),(18,98603),(20,98603),(22,98603),(58,98603),(73,98379),(74,98603),(78,436425),(81,98507),(82,98603),(86,436524),(106,98603),(109,98477),(113,436524),(117,110754),(130,98603),(137,98603),(138,98603),(145,436425),(149,436425),(150,131241),(154,110754),(170,131372),(174,438441),(177,98507),(178,98603),(182,131372),(185,436425),(186,98603),(189,98603),(190,131241),(194,438572),(198,131241),(202,98603),(205,98603),(206,98603)]),([7,31,482,3652,13448,26896,29115],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(20,131241),(22,131241),(58,131241),(73,131148),(74,131241),(78,131241),(81,131241),(82,131241),(86,131241),(106,131241),(109,131241),(113,131241),(117,131241),(137,132265),(145,98603),(149,131241),(170,131241),(173,131148),(174,131241),(178,131241),(181,131241),(182,131241),(185,131241),(186,131241),(189,131241),(190,131241),(194,131241),(198,131241),(202,131241),(206,98603)]),([7,31,482,3652,13448,26896,32152],[(0,110754),(2,164973),(4,110754),(6,110754),(8,110754),(10,110754),(12,110754),(14,110754),(16,110754),(18,110754),(20,110754),(22,110754),(58,139425),(73,110754),(78,108706),(81,66795),(82,239682),(106,438505),(109,110753),(113,108706),(114,110754),(137,110754),(138,110754),(145,110754),(146,110754),(157,98603),(158,131241),(174,438441),(178,438441),(181,110753),(182,131372),(185,108706),(186,438572),(190,131241),(194,110754),(197,110754),(198,131241),(202,110754),(205,110754),(206,98603)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_45 : K_45.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_46 : List (List ℕ × List (ℕ × ℕ)) := [([7,31,482,3652,13448,26896,32285],[(0,131241),(2,164973),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(20,131241),(22,131241),(58,131241),(62,131241),(73,131148),(78,131241),(81,131241),(82,131241),(85,131241),(105,131241),(106,131241),(109,131241),(113,131241),(137,98603),(141,131372),(145,436425),(170,131241),(174,131241),(177,131241),(178,131241),(181,131241),(182,131241),(186,131241),(189,131241),(190,131241),(194,131241),(197,131241),(198,131241),(202,131372),(206,98603)]),([7,31,482,3652,13448,26896,32736],[(0,131241),(2,131241),(4,131241),(6,131241),(8,131241),(10,131241),(12,131241),(14,131241),(16,131241),(18,98603),(20,131241),(22,131241),(57,131241),(58,131241),(61,131241),(73,131241),(77,164973),(78,131241),(81,131241),(82,131241),(97,131241),(101,165007),(106,131241),(109,131241),(113,131241),(129,98603),(133,164973),(137,132265),(145,436425),(169,164973),(170,131241),(173,164973),(174,131241),(178,131241),(181,131241),(182,131241),(185,131241),(186,131241),(190,131241),(194,131241),(198,131241),(202,438441),(206,98603)]),([7,31,482,3652,13802,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98603),(19,98603),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98603),(135,438441),(139,98603),(143,131372),(147,98603),(151,131241),(155,438441),(159,131372)]),([7,31,482,3652,19319,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,305249),(19,305249),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,305249),(135,438441),(139,305249),(143,131372),(147,305249),(151,131241),(155,131241),(159,305249)]),([7,31,482,4070,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98603),(19,98603),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98603),(135,438441),(139,98603),(143,131372),(147,98603),(151,98603),(155,239682),(159,131241)]),([7,31,482,13448,16076,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,437547),(19,437547),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,437547),(135,436393),(139,437547),(143,131372),(147,108706),(151,131241),(155,436524),(159,131241)]),([7,31,482,13448,26896,28500],[(1,436425),(3,436425),(5,436425),(7,436425),(9,436425),(11,436425),(13,98603),(15,98603),(17,436425),(19,436425),(59,436425),(63,436425),(75,436425),(79,436425),(83,436425),(87,436425),(99,98603),(103,436425),(107,98603),(111,436524),(115,110754),(119,98603),(131,436425),(135,436425),(139,436425),(143,436425),(147,436425),(151,436425),(155,436425),(159,98603)]),([7,31,482,13448,26896,29115],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,98603),(15,98603),(17,131241),(19,131241),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,98603),(103,438441),(107,98603),(111,131372),(115,110754),(119,131241),(131,131241),(135,131241),(139,131241),(143,131241),(147,131241),(151,131241),(155,131241),(159,98603)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_46 : K_46.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_47 : List (List ℕ × List (ℕ × ℕ)) := [([7,31,511,3652,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98603),(19,98603),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98603),(135,438441),(139,131241),(143,438572),(147,98603),(151,131241),(155,139425),(159,131241)]),([7,31,3652,4070,13448,26896],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,131241),(15,131241),(17,98507),(19,98507),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,131241),(103,131241),(107,131241),(111,131241),(115,131241),(119,131241),(131,98507),(135,438441),(139,98507),(143,131241),(147,98507),(151,98507),(155,66795),(159,131241)]),([7,31,3652,13448,26896,27122],[(1,132265),(3,132265),(5,132265),(7,132265),(9,132265),(11,132265),(13,98603),(15,98603),(17,132265),(19,132265),(59,132265),(63,132265),(75,132265),(79,132265),(83,132265),(87,132265),(99,98603),(103,98603),(107,98603),(111,132265),(115,110754),(119,132265),(131,132265),(135,132265),(139,132265),(143,132265),(147,132265),(151,132265),(155,132265),(159,98603)]),([7,31,3652,13448,26896,32285],[(1,131241),(3,131241),(5,131241),(7,131241),(9,131241),(11,131241),(13,98603),(15,98603),(17,131241),(19,131241),(59,131241),(63,131241),(75,131241),(79,131241),(83,131241),(87,131241),(99,98603),(103,438441),(107,98603),(111,131241),(115,110754),(119,131241),(131,131241),(135,131241),(139,131241),(143,131241),(147,131241),(151,131241),(155,131372),(159,98603)]),([7,482,3652,3679,13448,26896],[(1,131148),(3,131148),(5,131148),(7,131148),(9,131148),(11,131148),(13,131148),(15,131148),(17,98379),(19,98379),(59,131148),(63,131148),(75,131148),(79,131148),(83,131148),(87,131148),(99,131148),(103,131148),(107,131148),(111,131148),(115,131148),(119,131148),(131,98379),(135,131148),(139,98379),(143,131241),(147,131148),(151,438441),(155,110754),(159,131148)]),([7,482,3652,13448,26896,32736],[(1,164973),(3,164973),(5,164973),(7,164973),(9,164973),(11,164973),(13,164973),(15,164973),(17,131241),(19,131241),(59,164973),(63,164973),(75,164973),(79,164973),(83,164973),(87,164973),(99,164973),(103,164973),(107,164973),(111,164973),(115,164973),(119,164973),(131,131241),(135,131241),(139,131241),(143,164973),(147,131241),(151,165007),(155,438441),(159,164973)]),([8,31,482,3652,13448,26896],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_47 : K_47.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hK_cert : T_cert.toList = ((((((K_0 ++ (K_1 ++ K_2)) ++ (K_3 ++ (K_4 ++ K_5))) ++ ((K_6 ++ (K_7 ++ K_8)) ++ (K_9 ++ (K_10 ++ K_11)))) ++ (((K_12 ++ (K_13 ++ K_14)) ++ (K_15 ++ (K_16 ++ K_17))) ++ ((K_18 ++ (K_19 ++ K_20)) ++ (K_21 ++ (K_22 ++ K_23))))) ++ ((((K_24 ++ (K_25 ++ K_26)) ++ (K_27 ++ (K_28 ++ K_29))) ++ ((K_30 ++ (K_31 ++ K_32)) ++ (K_33 ++ (K_34 ++ K_35)))) ++ (((K_36 ++ (K_37 ++ K_38)) ++ (K_39 ++ (K_40 ++ K_41))) ++ ((K_42 ++ (K_43 ++ K_44)) ++ (K_45 ++ (K_46 ++ K_47))))))).map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert (all_app (all_app (all_app (all_app (all_app c_0 (all_app c_1 c_2)) (all_app c_3 (all_app c_4 c_5))) (all_app (all_app c_6 (all_app c_7 c_8)) (all_app c_9 (all_app c_10 c_11)))) (all_app (all_app (all_app c_12 (all_app c_13 c_14)) (all_app c_15 (all_app c_16 c_17))) (all_app (all_app c_18 (all_app c_19 c_20)) (all_app c_21 (all_app c_22 c_23))))) (all_app (all_app (all_app (all_app c_24 (all_app c_25 c_26)) (all_app c_27 (all_app c_28 c_29))) (all_app (all_app c_30 (all_app c_31 c_32)) (all_app c_33 (all_app c_34 c_35)))) (all_app (all_app (all_app c_36 (all_app c_37 c_38)) (all_app c_39 (all_app c_40 c_41))) (all_app (all_app c_42 (all_app c_43 c_44)) (all_app c_45 (all_app c_46 c_47))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_lower : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C,hfan,hsize,hr⟩
  let f6 : BFn 6 := fun x => C.eval (List.ofFn x)
  have rep6 (i j : Fin 6) : f6 (input i j) =
      (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := hr i j
  have yes6 : f6 (input 0 2) = true := (rep6 0 2).trans (by decide)
  have no6 : f6 (input 0 0) = false := (rep6 0 0).trans (by decide)
  have sz6 : HasCircuitSize 6 f6 9 := ⟨C,hfan,hsize,fun _ => rfl⟩
  let f5 : BFn 5 := fun x => f6 (Fin.snoc x false)
  have lift5 : ∀ i j : Fin 5, Fin.snoc (input i j) false = input i.castSucc j.castSucc := by decide +kernel
  have eq5 (i j : Fin 5) : f5 (input i j) = f6 (input i.castSucc j.castSucc) :=
    congrArg f6 (lift5 i j)
  have no5 : f5 (input 0 0) = false := (eq5 0 0).trans no6
  have yes5 : f5 (input 0 2) = true := (eq5 0 2).trans yes6
  have sw5 : Function.update (input (0 : Fin 6) 0) (Fin.last 5) (!(input (0 : Fin 6) 0 (Fin.last 5))) =
      input (0 : Fin 6) (Fin.last 5) := by decide +kernel
  have last5 : f6 (input 0 (Fin.last 5)) = true := (rep6 0 (Fin.last 5)).trans (by decide)
  obtain ⟨b5,dec5,sz5⟩ := PEqualNP.Outside.L_meta_55543.Paid.gate_elim_one 5 f6 false 9
    ⟨input 0 0, by rw [sw5,last5,no6]; decide⟩
    ⟨input 0 2,input 0 0,by change f5 (input 0 2) ≠ f5 (input 0 0); rw [yes5,no5]; decide⟩ sz6
  have source_agrees : ∀ i j : Fin 5,
      (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) = reference (input i j) := by decide +kernel
  have core_rows (i j : Fin 5) : f5 (input i j) = reference (input i j) :=
    (eq5 i j).trans ((rep6 _ _).trans (source_agrees i j))
  have enc_eq : encL f5 points = Y_ := by
    calc
      encL f5 points = encL reference points := by
        apply enc_congr_rows
        intro v hv
        obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hv
        rw [rowCode]
        exact core_rows i j
      _ = Y_ := by decide +kernel
  have nonconst : ∃ x y : Fin 5 → Bool, f5 x ≠ f5 y :=
    ⟨input 0 2,input 0 0,by rw [yes5,no5]; decide⟩
  have cost := lb_cert f5 points M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel)
    enc_eq (by decide +kernel) nonconst (by decide +kernel) (by decide +kernel)
    hT_cert (by decide +kernel) b5 sz5
  omega

end PEqualNP.Outside.L_meta_55543.Core

theorem PEqualNP.Outside.L_meta_55543 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := PEqualNP.Outside.L_meta_55543.Core.exact_lower
