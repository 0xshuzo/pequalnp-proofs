import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53511.Projection
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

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

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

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
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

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

theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]

theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)

theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Sum.inl false) = Sum.inl c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Sum.inl false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

def reads (pin : ℕ) (g : Gate) : Bool := (normGate g).inputs.contains pin

def restrict (bank : List (Option (Fin m))) (x : Fin m → Bool) : List Bool :=
  bank.map fun p => p.elim false x

def layout (bank : List (Option (Fin m))) : List Stat :=
  bank.map (fun p => p.elim (.inl false) (fun k => .inr k.val))

def NotFree (gs : List Gate) : Prop := ∀ g ∈ gs, g.op ≠ GateOp.not
theorem simplify_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

theorem elim_mono (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    NotFree gs → NotFree acc.2 → NotFree (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ h; exact h
  | cons g gs ih =>
    intro acc hgs h
    apply ih (elimStep n acc g) (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · rw [simplify_op _ _ _ g' (by simpa using h1)]
      exact hgs g List.mem_cons_self

theorem eliminate_pin (bank : List (Option (Fin m))) (pin : ℕ) (C : Circuit)
    (hm : Monotone2 C) (absent : bank[pin]? = some none)
    (hasFalse : ∃ x : Fin m → Bool, C.eval (restrict bank x) = false) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + C.gates.countP (reads pin) ≤ C.size ∧
      ∀ x : Fin m → Bool, D.eval (List.ofFn x) = C.eval (restrict bank x) := by
  have fan : FanInTwo C := by
    intro g hg
    obtain ⟨h,a⟩ := hm g hg
    rcases h with h | h
    · exact ⟨Or.inl h,a⟩
    · exact ⟨Or.inr (Or.inl h),a⟩
  let initial := layout bank
  let gs := C.gates.map normGate
  let acc := elim m gs (initial, [])
  let S := Finset.univ.filter (fun i : Fin C.gates.length => reads pin (C.gates.get i))
  have cardS : C.gates.countP (reads pin) = S.card := by
    simpa [S] using List.countP_ofFn (fun i : Fin C.gates.length => C.gates.get i) (reads pin)
  have normOk : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok _ (fan _ hg0)
  have firstNF : NotFree gs := by
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hh,_⟩ := hm t ht
    rcases hh with hh | hh <;> simp [normGate,hh]
  have clean : Monotone2 ⟨acc.2,0⟩ := by
    intro g hg
    have h := elim_ok m gs (initial,[]) (by simp) g hg
    have nf := elim_mono m gs (initial,[]) firstNF (by intro t ht; simp at ht) g hg
    rcases h.1 with h1 | h2 | h3
    · exact ⟨Or.inl h1,h.2⟩
    · exact ⟨Or.inr h2,h.2⟩
    · exact (nf h3).elim
  have hp : pin < bank.length := (List.getElem?_eq_some_iff.mp absent).1
  have constant : initial.getD pin (.inl false) = .inl false := by
    simp [initial, layout, List.getD_eq_getElem?_getD, absent]
  have penalty := elim_count m (initial, []) gs normOk (S.image Fin.val) (by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hr := (Finset.mem_filter.mp hi).2
    have member : pin ∈ (normGate (C.gates.get i)).inputs := by simpa [reads] using hr
    refine ⟨normGate (C.gates.get i), ?_, pin, member, ?_, false, ?_⟩
    · simp [gs, i.isLt]
    · have len : initial.length = bank.length := by simp [initial,layout]
      change pin < initial.length + i.val
      omega
    · rw [elim_getD m pin _ gs _ (by simp [initial,layout,hp])]
      exact constant)
  have count : acc.2.length + C.gates.countP (reads pin) ≤ C.size := by
    rw [cardS]
    simpa [acc, gs, Circuit.size, Finset.card_image_of_injective S Fin.val_injective] using penalty
  have inv (x : Fin m → Bool) :
      Inv m (List.ofFn x) (wiresFrom gs (restrict bank x)) acc := by
    apply inv_elim _ _ (by simp) _ _ _ (fun g hg => (normOk g hg).1)
    refine ⟨by simp [initial,layout,restrict], ?_⟩
    intro k
    by_cases h : k < bank.length
    · have index := List.getElem?_eq_getElem h
      cases val : bank[k] with
      | none =>
        have eq : bank[k]? = some none := index.trans (congrArg some val)
        simp [initial,layout,restrict,Stat.Valid, Stat.val, List.getD_eq_getElem?_getD,eq,wiresFrom]
      | some i =>
        have eq : bank[k]? = some (some i) := index.trans (congrArg some val)
        simp [initial,layout,restrict,Stat.Valid, Stat.val, List.getD_eq_getElem?_getD,eq,
          wiresFrom,i.isLt]
    · have eq : bank[k]? = none := List.getElem?_eq_none (by omega)
      simp [initial,layout,restrict,Stat.Valid, Stat.val, List.getD_eq_getElem?_getD,eq,wiresFrom]
  have eval (x : Fin m → Bool) :
      (acc.1.getD C.output (.inl false)).val (wiresFrom acc.2 (List.ofFn x)) = C.eval (restrict bank x) := by
    rw [((inv x).2 C.output).2, show gs = C.gates.map normGate from rfl, wiresFrom_norm]
    rfl
  cases hout : acc.1.getD C.output (.inl false) with
  | inr k =>
    refine ⟨⟨acc.2, k⟩, clean, count, fun x => ?_⟩
    change (wiresFrom acc.2 (List.ofFn x)).getD k false = _
    simpa only [hout,Stat.val] using eval x
  | inl b =>
    have fixed (x : Fin m → Bool) : b = C.eval (restrict bank x) := by
      simpa only [hout,Stat.val] using eval x
    obtain ⟨x, hx⟩ := hasFalse
    have hb := (fixed x).trans hx
    subst b
    refine ⟨⟨[], m⟩, by simp [Monotone2], by change 0 + _ ≤ _; omega, fun x => ?_⟩
    change (List.ofFn x).getD m false = _
    simpa using fixed x

private def value (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun j => w.getD j false)

private def step (w : List Bool) (g : Gate) : List Bool := w ++ [value g w]

private def AgreeAway (pin : Nat) (a b : List Bool) : Prop :=
  a.length = b.length ∧ pin < b.length ∧
    ∀ j, j ≠ pin → a.getD j false = b.getD j false

private theorem unread_value (g : Gate) (a b : List Bool) (near : AgreeAway pin a b)
    (_legal : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h : reads pin g = false) : value g a = value g b := by
  unfold value
  rw [← normGate_eval g (fun i => a.getD i false), ← normGate_eval g (fun i => b.getD i false)]
  congr 1
  apply List.map_congr_left
  intro j hj
  apply near.2.2 j
  rintro rfl
  have yes : reads pin g = true := List.contains_iff_mem.mpr hj
  simp [h] at yes

private theorem step_agree (a b : List Bool) (g : Gate) (near : AgreeAway pin a b)
    (same : value g a = value g b) : AgreeAway pin (step a g) (step b g) := by
  obtain ⟨length, bound, eq⟩ := near
  refine ⟨by simp [step,length], by simp [step]; omega, ?_⟩
  intro j hj
  by_cases small : j < b.length
  · simpa only [step, List.getD_append _ _ _ _ small,
      List.getD_append _ _ _ _ (by omega : j < a.length)] using eq j hj
  · simp only [step,List.getD_append_right _ _ _ _ (by omega : a.length ≤ j),
      List.getD_append_right _ _ _ _ (by omega : b.length ≤ j),length,same]

private theorem fold_agree (p : List Gate) (a b : List Bool)
    (near : AgreeAway pin a b) (fan : FanInTwo ⟨p, 0⟩) (silent : ∀ g ∈ p, reads pin g = false) :
    AgreeAway pin (p.foldl step a) (p.foldl step b) := by
  induction p generalizing a b with
  | nil => exact near
  | cons g p ih =>
    exact ih _ _ (step_agree a b g near (unread_value g a b near (fan g (by simp)).1 (silent g (by simp))))
      (fun k hk => fan k (by simp [hk])) (fun k hk => silent k (by simp [hk]))


def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem boolD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [boolD_snoc_eq]
          have e2 := boolD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'


theorem apart {p : Nat} (a b : List Bool) (hl : a.length=b.length) (hp : p<b.length)
    (diff : ∀ i : Fin a.length, i.val≠p → a.getD i.val false = b.getD i.val false) : AgreeAway p a b := by
  refine ⟨hl,hp,?_⟩
  intro i h
  by_cases hi : i<a.length
  · exact diff ⟨i,hi⟩ h
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

theorem essential (p : Nat) (C : Circuit) (hm : Monotone2 C) (x z y v : List Bool)
    (hx : C.eval x = true) (hy : C.eval y = false) (hv : C.eval v = true)
    (hp : p<v.length) (hraw : v.getD p false = false)
    (near : AgreeAway p x z) (sames : z.length=y.length)
    (smaller : ∀ i : Fin z.length, z.getD i.val false = true → y.getD i.val false = true) :
    0<C.gates.countP (reads p) := by
  have fan : FanInTwo C := by
    intro g hg
    obtain ⟨h,a⟩ := hm g hg
    rcases h with h | h
    · exact ⟨Or.inl h,a⟩
    · exact ⟨Or.inr (Or.inl h),a⟩
  have raw : C.output≠p := by
    intro e
    obtain ⟨t,ht,_⟩ := wiresFrom_prefix C.gates v
    change (wiresFrom C.gates v).getD C.output false = true at hv
    rw [e,ht,List.getD_append _ _ _ _ hp,hraw] at hv
    contradiction
  by_contra! no
  have silent : ∀ g ∈ C.gates, reads p g=false := by
    intro g hg
    by_contra! nh
    have h : reads p g=true := by cases eq : reads p g <;> simp_all
    have n := List.countP_pos_iff.mpr ⟨g,hg,h⟩
    omega
  have eq := (fold_agree C.gates x z near (fun g hg => fan g hg) silent).2.2 C.output raw
  have yes : C.eval z=true := eq.symm.trans hx
  have impossible := mono2 C.gates (fun g hg => hm g hg) z y sames (by
    intro i hi
    by_cases lt : i<z.length
    · exact smaller ⟨i,lt⟩ hi
    · rw [List.getD_eq_default _ _ (by omega)] at hi
      contradiction) C.output yes
  change C.eval y = true at impossible
  rw [hy] at impossible
  contradiction

open PEqualNP.Represents

def bank0 : List (Option (Fin 9)) := [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6, some 7, some 8]
def embed0 : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
def arr0 (i : Fin 4) (j : Fin 5) (k : Fin 9) : Bool := (oneEach i j).getD k.val false
theorem pairLayout0 : ∀ i j, List.ofFn (arr0 i j)=oneEach i j ∧
    restrict bank0 (arr0 i j) = oneEach i (embed0 j) := by decide +kernel
theorem drop0 (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816751 : ℕ).testBit (6 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  have hp := essential 4 C hm (oneEach (0:Fin 4) (0:Fin 6)) [true, false, false, false, false, false, false, false, false, false] (oneEach (0:Fin 4) (4:Fin 6)) (oneEach (0:Fin 4) (1:Fin 6))
    (by rw [hr]; decide) (by rw [hr]; decide) (by rw [hr]; decide) (by decide) (by decide)
    (apart _ _ (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have first : ∀ i j, C.eval (restrict bank0 (arr0 i j)) =
      (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)) i j := by
    intro i j
    rw [(pairLayout0 i j).2,hr]
    exact (show ∀ (a : Fin 4) (b : Fin 5), (fun (u : Fin 4) (v : Fin 6) => (816751 : ℕ).testBit (6 * u.val + v.val)) a (embed0 b) = (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)) a b by decide +kernel) i j
  obtain ⟨D,md,sm,ev⟩ := eliminate_pin bank0 4 C hm (by decide)
    ⟨arr0 0 3,by rw [first]; decide⟩
  refine ⟨D,md,by omega,?_⟩
  intro i j
  rw [←(pairLayout0 i j).1,ev]
  exact first i j
end PEqualNP.Outside.L_meta_53511.Projection


namespace PEqualNP.Outside.L_meta_53511.Quotient

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 198

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 99 := ((x >>> 99) &&& ~~~x).setWidth 99

def cuts (ws : List W) : BitVec 99 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 99) ++ (0 : BitVec 99)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [(BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat)), (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat)), (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat)), (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat)), (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat)), (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat)), (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 99) (w : W) : Prop :=
  w.getLsbD (99 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 99) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (99 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (99 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 99, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 99) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 198 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 99)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 198 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 198) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 198) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 198, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 198 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 198 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 198 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 198 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 198) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 198 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A : Fin 4 → Fin 5 → Bool := fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)

def posL : List (Fin 4 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 5) :=
  [(0, 3), (1, 0), (1, 1), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]

def samp (k : Fin 198) : Fin 4 × Fin 5 :=
  if k.val < 99 then negL.getD (k.val % 11) (0, 0) else posL.getD ((k.val - 99) / 11) (0, 0)

theorem input_rows : ∀ k : Fin 198,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 198, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 198) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def canon (w : List W) := w.insertionSort (fun x y => x.toNat≤y.toNat)
def beforeL : List W → List W → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::as',b::bs => decide (a.toNat<b.toNat) || ((a==b) && beforeL as' bs)

inductive BankTree where
  | block (rows : List (List W))
  | fork (pivot : List W) (left right : BankTree)
def BankTree.contains : BankTree → List W → Bool
  | .block rows, s => rows.contains s
  | .fork p l r, s => if beforeL s p then l.contains s else r.contains s
def BankTree.rows : BankTree → List (List W)
  | .block xs => xs
  | .fork _ a b => a.rows ++ b.rows
theorem BankTree.sound (tree : BankTree) (s : List W) (h : tree.contains s=true) : s∈tree.rows := by
  induction tree with
  | block xs => simpa [BankTree.contains,BankTree.rows] using h
  | fork p l r il ir =>
    simp only [BankTree.contains] at h
    simp only [BankTree.rows,List.mem_append]
    split at h
    · exact Or.inl (il h)
    · exact Or.inr (ir h)
def Safe (k : Nat) (tree : BankTree) := ∀ ws, tree.contains ws=true → ws.Nodup →
  ¬ live basicOps goal k ws.toFinset
def memoNext (tree : BankTree) (parent : List W) (f : ℕ → List W → Bool) (n : ℕ) : List W → Bool
  | [] => false
  | z::xs => !(parent.contains z) && !(tree.contains (canon (z::xs))) && f n (z::xs)

def memoSearch (T : ℕ → BankTree) : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (memoNext (T k) ws (memoSearch T k)) a b r)

theorem memoSearch_complete (T : ℕ → BankTree) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) (safe : ∀ j < n, Safe j (T j)) :
    memoSearch T n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [memoSearch, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [memoSearch, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (memoNext (T k) ws (memoSearch T k)) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (memoNext (T k) ws (memoSearch T k)) hop hk (by omega) (by omega) (cuts_full hl)
        have hnz : z ∉ ws := fun ht => hout (List.mem_toFinset.mpr ht)
        have hno : ws.contains z = false := by simpa using hnz
        have pp : (canon (z::kept)).Perm (z::kept) := List.perm_insertionSort _ _
        have hset' : (canon (z::kept)).toFinset = (z::kept).toFinset := by
          ext x; simpa only [List.mem_toFinset] using (pp.mem_iff (a:=x))
        have miss : (T k).contains (canon (z::kept)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          exact safe k (by omega) _ hit (pp.nodup_iff.mpr hnd) (hset'.symm ▸ hl)
        simp only [memoNext,hno,miss,Bool.not_false,Bool.true_and]
        apply ih _ _ hnd _ hl (fun j hj => safe j (by omega))
        simp; omega
      simp only [memoSearch, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩


theorem knownSafe (T : ℕ → BankTree) (k : ℕ) (old : ∀ j < k, Safe j (T j))
    (checked : (T k).rows.all (fun z => !(memoSearch T k (k+1-z.length) z)) = true) : Safe k (T k) := by
  intro ws mem nd run
  have hx := List.all_eq_true.mp checked ws (BankTree.sound _ _ mem)
  have card := live_card run
  rw [List.toFinset_card_of_nodup nd] at card
  have yes := memoSearch_complete T k ws (k+1-ws.length) nd (by omega) run old
  simpa [yes] using hx

def v0 : W := 0x0
def v1 : W := (BitVec.ofNat 198 ((0x200400801 * 2^64 + 0x20040080100200) : Nat))
def v2 : W := (BitVec.ofNat 198 ((0x400801002 * 2^64 + 0x40080100200400) : Nat))
def v3 : W := (BitVec.ofNat 198 ((0x3ff800000000 * 2^64 + 0x0) : Nat))
def v4 : W := (BitVec.ofNat 198 ((0x1ffc00000000000 * 2^64 + 0x0) : Nat))
def v5 : W := (BitVec.ofNat 198 (((0xf * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v6 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v7 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v8 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v9 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v10 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v11 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v12 : W := (BitVec.ofNat 198 (((0x3ff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v13 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v14 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v15 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v16 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v17 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfffffff911222444) * 2^64 + 0x8891122244488911) : Nat))
def v18 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v19 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v20 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v21 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v22 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v23 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v24 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v25 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe0000011e23c478) * 2^64 + 0x8f11e23c4788f11e) : Nat))
def v26 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000331662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v27 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v28 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v29 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000055eabd57a) * 2^64 + 0xaf55eabd57aaf55e) : Nat))
def v30 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v31 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v32 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffb31662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v33 : W := (BitVec.ofNat 198 (((0xffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v34 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v35 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v36 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v37 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v38 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00484909212) * 2^64 + 0x4248490921242484) : Nat))
def v39 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc004cc999332) * 2^64 + 0x664cc999332664cc) : Nat))
def v40 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xffffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v41 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v42 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff88510a214) * 2^64 + 0x4288510a21442885) : Nat))
def v43 : W := (BitVec.ofNat 198 (((0x7ff000003ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v44 : W := (BitVec.ofNat 198 (((0x7ff000003ff800f * 2^64 + 0xffffc00194328650) * 2^64 + 0xca194328650ca194) : Nat))
def v45 : W := (BitVec.ofNat 198 (((0x7ff000003ffffff * 2^64 + 0xffffc005dcbb9772) * 2^64 + 0xee5dcbb9772ee5dc) : Nat))
def v46 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v47 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v48 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v49 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v50 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v51 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xffffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v52 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v53 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0048e91d23a) * 2^64 + 0x4748e91d23a4748e) : Nat))
def v54 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc004ce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v55 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xffffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v56 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v57 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v58 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v59 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v60 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc004fc9f93f2) * 2^64 + 0x7e4fc9f93f27e4fc) : Nat))
def v61 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v62 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v63 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v64 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v65 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v66 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v67 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfffffff9712e25c4) * 2^64 + 0xb89712e25c4b8971) : Nat))
def v68 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v69 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v70 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v71 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v72 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v73 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v74 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v75 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v76 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000003706e0dc1) * 2^64 + 0xb83706e0dc1b8370) : Nat))
def v77 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000003716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v78 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x47e8fd1fa) * 2^64 + 0x3f47e8fd1fa3f47e) : Nat))
def v79 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v80 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v81 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe0000057eafd5fa) * 2^64 + 0xbf57eafd5fabf57e) : Nat))
def v82 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfffffffb716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v83 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v84 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x200400801) * 2^64 + 0x20040080100200) : Nat))
def v85 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v86 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v87 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v88 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v89 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v90 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v91 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v92 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3ffc00801002) * 2^64 + 0x40080100200400) : Nat))
def v93 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe000007c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v94 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v95 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffff81f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v96 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffffc9f93f27) * 2^64 + 0xe4fc9f93f27e4fc9) : Nat))
def v97 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v98 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v99 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v100 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v101 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v102 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v103 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe000007d0fa1f43) * 2^64 + 0xe87d0fa1f43e87d0) : Nat))
def v104 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe000007d8fb1f63) * 2^64 + 0xec7d8fb1f63ec7d8) : Nat))
def v105 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe003ffd10a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v106 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xffffffff91f23e47) * 2^64 + 0xc8f91f23e47c8f91) : Nat))
def v107 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v108 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v109 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x321642c85) * 2^64 + 0x90b21642c8590b21) : Nat))
def v110 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v111 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v112 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v113 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v114 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v115 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x3ffc00801002) * 2^64 + 0x40080100200400) : Nat))
def v116 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v117 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v118 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffffa1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v119 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v120 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v121 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000331662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v122 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v123 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007b1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v124 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v125 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x7cef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v126 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v127 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xffffffffb1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v128 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v129 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v130 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe00000000f) * 2^64 + 0xfe003ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v131 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v132 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3ffc4a89512a) * 2^64 + 0x2544a89512a2544a) : Nat))
def v133 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3fffcaf95f2b) * 2^64 + 0xe57caf95f2be57ca) : Nat))
def v134 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfe003ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v135 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfffffff80300600c) * 2^64 + 0x180300600c01803) : Nat))
def v136 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v137 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe003ff912224448) * 2^64 + 0x8911222444889112) : Nat))
def v138 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfe003ffd5aab556a) * 2^64 + 0xad55aab556aad55a) : Nat))
def v139 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v140 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x3ffa2344688d) * 2^64 + 0x11a2344688d11a23) : Nat))
def v141 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v142 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v143 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v144 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3ffc4e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v145 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v146 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003ffd5eabd57a) * 2^64 + 0xaf55eabd57aaf55e) : Nat))
def v147 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v148 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v149 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc007ccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v150 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v151 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffffff85f0be17) * 2^64 + 0xc2f85f0be17c2f85) : Nat))
def v152 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v153 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff800f) * 2^64 + 0xffffc00794f29e53) * 2^64 + 0xca794f29e53ca794) : Nat))
def v154 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ffffff) * 2^64 + 0xffffc007dcfb9f73) * 2^64 + 0xee7dcfb9f73ee7dc) : Nat))
def v155 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v156 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc007a5f4be97) * 2^64 + 0xd2fa5f4be97d2fa5) : Nat))
def v157 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc007fff) * 2^64 + 0xffffffffa5f4be97) * 2^64 + 0xd2fa5f4be97d2fa5) : Nat))
def v158 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v159 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v160 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v161 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x2704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v162 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v163 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x7f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v164 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v165 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff8720e41c8) * 2^64 + 0x390720e41c839072) : Nat))
def v166 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v167 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v168 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff88610c218) * 2^64 + 0x4308610c21843086) : Nat))
def v169 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffffff86f0de1b) * 2^64 + 0xc3786f0de1bc3786) : Nat))
def v170 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v171 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x7f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v172 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x3ffc7a8f51ea) * 2^64 + 0x3d47a8f51ea3d47a) : Nat))
def v173 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1ffc007fcff9ff3) * 2^64 + 0xfe7fcff9ff3fe7fc) : Nat))
def v174 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1fffff88610c218) * 2^64 + 0x4308610c21843086) : Nat))
def v175 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1fffffcce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v176 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v177 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v178 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v179 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v180 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v181 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v182 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe003ff9722e45c8) * 2^64 + 0xb91722e45c8b9172) : Nat))
def v183 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v184 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v185 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v186 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000007f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v187 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe003ffd70ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v188 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe003ffd7aaf55ea) * 2^64 + 0xbd57aaf55eabd57a) : Nat))
def v189 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xffffc007fcff9ff3) * 2^64 + 0xfe7fcff9ff3fe7fc) : Nat))
def v190 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v191 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v192 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v193 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v194 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x7f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v195 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v196 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v197 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v198 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v199 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v200 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1fffff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v201 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v202 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v203 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v204 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000003716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v205 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v206 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000007f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v207 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x3ffc7e8fd1fa) * 2^64 + 0x3f47e8fd1fa3f47e) : Nat))
def v208 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v209 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x1fffffcce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v210 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v211 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe003ffd7eafd5fa) * 2^64 + 0xbf57eafd5fabf57e) : Nat))
def v212 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
noncomputable def t0_0 : BankTree := .block []
noncomputable def t1_0 : BankTree := .block []
noncomputable def t2_0 : BankTree := .block [[v11,v201,v210],[v11,v202,v209],[v11,v203,v208],[v13,v195,v209],[v13,v196,v209],[v21,v179,v209],[v63,v117,v209],[v64,v116,v208],[v65,v116,v201],[v72,v98,v209]]
noncomputable def t3_3 : BankTree := .block [[v8,v11,v201,v203],[v8,v13,v196,v201],[v8,v20,v180,v201],[v8,v21,v179,v201],[v8,v63,v117,v201],[v8,v64,v116,v201],[v8,v72,v98,v201],[v8,v75,v94,v201],[v11,v13,v191,v209]]
noncomputable def t3_4 : BankTree := .block [[v11,v13,v192,v208],[v11,v14,v192,v201],[v11,v15,v201,v204],[v11,v19,v179,v209],[v11,v19,v180,v208],[v11,v19,v183,v201],[v11,v19,v187,v201],[v11,v22,v168,v184],[v11,v48,v129,v189]]
noncomputable def t3_2 : BankTree := .fork [v11,v13,v192,v208] t3_3 t3_4
noncomputable def t3_6 : BankTree := .block [[v11,v49,v129,v186],[v11,v63,v108,v209],[v11,v64,v107,v208],[v11,v64,v108,v208],[v11,v64,v115,v201],[v11,v65,v108,v201],[v11,v66,v119,v168],[v11,v66,v201,v204],[v11,v70,v98,v208]]
noncomputable def t3_7 : BankTree := .block [[v11,v70,v100,v201],[v11,v70,v105,v201],[v11,v101,v201,v204],[v11,v201,v206,v211],[v13,v19,v176,v209],[v13,v21,v28,v166],[v13,v21,v158,v209],[v13,v21,v159,v208],[v13,v23,v175,v196],[v13,v28,v168,v196]]
noncomputable def t3_5 : BankTree := .fork [v11,v70,v100,v201] t3_6 t3_7
noncomputable def t3_1 : BankTree := .fork [v11,v49,v129,v186] t3_2 t3_5
noncomputable def t3_10 : BankTree := .block [[v13,v56,v117,v209],[v13,v57,v117,v208],[v13,v61,v108,v209],[v13,v70,v94,v208],[v13,v72,v83,v209],[v14,v21,v159,v201],[v14,v57,v117,v201],[v14,v70,v94,v201],[v15,v21,v180,v201]]
noncomputable def t3_11 : BankTree := .block [[v15,v64,v117,v201],[v15,v77,v94,v201],[v19,v64,v94,v208],[v19,v65,v94,v201],[v21,v23,v175,v179],[v21,v28,v168,v179],[v21,v56,v98,v209],[v21,v57,v98,v208],[v21,v57,v100,v201],[v21,v57,v105,v201]]
noncomputable def t3_9 : BankTree := .fork [v15,v64,v117,v201] t3_10 t3_11
noncomputable def t3_13 : BankTree := .block [[v21,v63,v83,v209],[v21,v101,v180,v201],[v22,v62,v129,v150],[v22,v66,v94,v168],[v23,v63,v117,v175],[v23,v72,v98,v175],[v28,v63,v117,v168],[v28,v72,v98,v168],[v36,v62,v123,v145]]
noncomputable def t3_14 : BankTree := .block [[v36,v67,v111,v145],[v36,v73,v99,v145],[v36,v82,v86,v145],[v40,v62,v123,v142],[v40,v67,v111,v142],[v40,v73,v99,v142],[v40,v82,v86,v142],[v50,v82,v86,v134],[v55,v82,v86,v129],[v66,v77,v94,v201]]
noncomputable def t3_12 : BankTree := .fork [v36,v67,v111,v145] t3_13 t3_14
noncomputable def t3_8 : BankTree := .fork [v21,v63,v83,v209] t3_9 t3_12
noncomputable def t3_0 : BankTree := .fork [v13,v56,v117,v209] t3_1 t3_8
noncomputable def t4_5 : BankTree := .block [[v6,v11,v19,v180,v201],[v6,v13,v57,v117,v201],[v6,v19,v64,v94,v201],[v8,v11,v13,v190,v201],[v8,v11,v13,v192,v201],[v8,v11,v13,v193,v201],[v8,v11,v13,v194,v200],[v8,v11,v13,v197,v201],[v8,v11,v13,v198,v200],[v8,v11,v13,v201,v204],[v8,v11,v18,v180,v201],[v8,v11,v19,v180,v201]]
noncomputable def t4_7 : BankTree := .block [[v8,v11,v19,v181,v200],[v8,v11,v21,v180,v201],[v8,v11,v23,v168,v203],[v8,v11,v26,v180,v201],[v8,v11,v36,v142,v203],[v8,v11,v50,v129,v203]]
noncomputable def t4_8 : BankTree := .block [[v8,v11,v57,v120,v201],[v8,v11,v64,v107,v201],[v8,v11,v64,v108,v201],[v8,v11,v64,v109,v201],[v8,v11,v64,v111,v200],[v8,v11,v64,v117,v201],[v8,v11,v64,v121,v201]]
noncomputable def t4_6 : BankTree := .fork [v8,v11,v57,v120,v201] t4_7 t4_8
noncomputable def t4_4 : BankTree := .fork [v8,v11,v19,v181,v200] t4_5 t4_6
noncomputable def t4_11 : BankTree := .block [[v8,v11,v64,v192,v201],[v8,v11,v70,v98,v201],[v8,v11,v70,v99,v200],[v8,v11,v70,v180,v201],[v8,v11,v73,v98,v201],[v8,v11,v75,v83,v201]]
noncomputable def t4_12 : BankTree := .block [[v8,v11,v77,v98,v201],[v8,v11,v98,v192,v201],[v8,v11,v108,v180,v201],[v8,v13,v21,v23,v166],[v8,v13,v21,v159,v201],[v8,v13,v21,v160,v201],[v8,v13,v21,v161,v201]]
noncomputable def t4_10 : BankTree := .fork [v8,v11,v77,v98,v201] t4_11 t4_12
noncomputable def t4_14 : BankTree := .block [[v8,v13,v21,v163,v200],[v8,v13,v21,v177,v201],[v8,v13,v21,v180,v201],[v8,v13,v21,v192,v201],[v8,v13,v57,v116,v201],[v8,v13,v57,v117,v201]]
noncomputable def t4_15 : BankTree := .block [[v8,v13,v62,v117,v201],[v8,v13,v62,v118,v200],[v8,v13,v64,v117,v201],[v8,v13,v70,v94,v201],[v8,v13,v70,v117,v201],[v8,v13,v73,v94,v201],[v8,v13,v77,v94,v201]]
noncomputable def t4_13 : BankTree := .fork [v8,v13,v62,v117,v201] t4_14 t4_15
noncomputable def t4_9 : BankTree := .fork [v8,v13,v21,v163,v200] t4_10 t4_13
noncomputable def t4_3 : BankTree := .fork [v8,v11,v64,v192,v201] t4_4 t4_9
noncomputable def t4_19 : BankTree := .block [[v8,v13,v94,v192,v201],[v8,v13,v117,v159,v201],[v8,v18,v64,v94,v201],[v8,v19,v64,v94,v201],[v8,v19,v94,v180,v201],[v8,v20,v64,v83,v201]]
noncomputable def t4_20 : BankTree := .block [[v8,v21,v57,v98,v201],[v8,v21,v62,v98,v201],[v8,v21,v64,v94,v201],[v8,v21,v64,v98,v201],[v8,v21,v70,v98,v201],[v8,v21,v98,v159,v201],[v8,v26,v64,v94,v201]]
noncomputable def t4_18 : BankTree := .fork [v8,v21,v57,v98,v201] t4_19 t4_20
noncomputable def t4_22 : BankTree := .block [[v8,v36,v64,v116,v142],[v8,v57,v98,v117,v201],[v8,v64,v70,v94,v201],[v8,v64,v94,v108,v201],[v8,v64,v118,v147,v201],[v8,v70,v94,v98,v201]]
noncomputable def t4_23 : BankTree := .block [[v8,v73,v99,v147,v201],[v10,v22,v62,v129,v148],[v10,v36,v62,v123,v142],[v10,v36,v67,v111,v142],[v10,v36,v73,v99,v142],[v10,v36,v82,v86,v142],[v10,v50,v82,v86,v129]]
noncomputable def t4_21 : BankTree := .fork [v8,v73,v99,v147,v201] t4_22 t4_23
noncomputable def t4_17 : BankTree := .fork [v8,v36,v64,v116,v142] t4_18 t4_21
noncomputable def t4_26 : BankTree := .block [[v11,v13,v15,v192,v201],[v11,v13,v28,v192,v201],[v11,v13,v39,v192,v201],[v11,v13,v39,v194,v199],[v11,v13,v56,v107,v209],[v11,v13,v59,v192,v201]]
noncomputable def t4_27 : BankTree := .block [[v11,v13,v68,v83,v209],[v11,v13,v70,v83,v208],[v11,v13,v70,v88,v201],[v11,v13,v70,v92,v201],[v11,v13,v89,v192,v201],[v11,v13,v91,v192,v201],[v11,v13,v132,v192,v201]]
noncomputable def t4_25 : BankTree := .fork [v11,v13,v68,v83,v209] t4_26 t4_27
noncomputable def t4_29 : BankTree := .block [[v11,v13,v194,v201,v207],[v11,v15,v19,v180,v201],[v11,v15,v23,v168,v204],[v11,v15,v26,v159,v201],[v11,v15,v36,v142,v204],[v11,v15,v50,v129,v204]]
noncomputable def t4_30 : BankTree := .block [[v11,v15,v57,v119,v201],[v11,v15,v57,v121,v201],[v11,v15,v64,v107,v201],[v11,v15,v64,v108,v201],[v11,v15,v70,v98,v201],[v11,v15,v77,v83,v201],[v11,v19,v23,v168,v183]]
noncomputable def t4_28 : BankTree := .fork [v11,v15,v57,v119,v201] t4_29 t4_30
noncomputable def t4_24 : BankTree := .fork [v11,v13,v194,v201,v207] t4_25 t4_28
noncomputable def t4_16 : BankTree := .fork [v11,v13,v15,v192,v201] t4_17 t4_24
noncomputable def t4_2 : BankTree := .fork [v8,v13,v94,v192,v201] t4_3 t4_16
noncomputable def t4_35 : BankTree := .block [[v11,v19,v28,v180,v201],[v11,v19,v36,v142,v183],[v11,v19,v39,v180,v201],[v11,v19,v39,v181,v199],[v11,v19,v50,v129,v183],[v11,v19,v59,v180,v201]]
noncomputable def t4_36 : BankTree := .block [[v11,v19,v64,v83,v208],[v11,v19,v64,v88,v201],[v11,v19,v64,v92,v201],[v11,v19,v65,v83,v201],[v11,v19,v89,v180,v201],[v11,v19,v91,v180,v201],[v11,v19,v132,v180,v201]]
noncomputable def t4_34 : BankTree := .fork [v11,v19,v64,v83,v208] t4_35 t4_36
noncomputable def t4_38 : BankTree := .block [[v11,v19,v181,v188,v201],[v11,v19,v181,v201,v207],[v11,v19,v182,v186,v201],[v11,v22,v36,v129,v184],[v11,v22,v66,v83,v168],[v11,v23,v26,v168,v184]]
noncomputable def t4_39 : BankTree := .block [[v11,v23,v59,v120,v168],[v11,v23,v66,v121,v168],[v11,v23,v77,v101,v168],[v11,v23,v168,v188,v206],[v11,v26,v28,v168,v180],[v11,v28,v64,v107,v201],[v11,v28,v64,v108,v201]]
noncomputable def t4_37 : BankTree := .fork [v11,v23,v59,v120,v168] t4_38 t4_39
noncomputable def t4_33 : BankTree := .fork [v11,v19,v181,v188,v201] t4_34 t4_37
noncomputable def t4_42 : BankTree := .block [[v11,v28,v64,v121,v168],[v11,v28,v70,v98,v201],[v11,v36,v57,v126,v142],[v11,v36,v59,v142,v205],[v11,v36,v64,v111,v143],[v11,v36,v64,v112,v142]]
noncomputable def t4_43 : BankTree := .block [[v11,v36,v64,v113,v143],[v11,v36,v64,v118,v143],[v11,v36,v64,v123,v143],[v11,v36,v64,v143,v194],[v11,v36,v65,v111,v142],[v11,v36,v65,v111,v143],[v11,v36,v65,v113,v142]]
noncomputable def t4_41 : BankTree := .fork [v11,v36,v64,v113,v143] t4_42 t4_43
noncomputable def t4_45 : BankTree := .block [[v11,v36,v65,v118,v142],[v11,v36,v65,v123,v142],[v11,v36,v65,v142,v194],[v11,v36,v66,v111,v141],[v11,v36,v66,v119,v129],[v11,v36,v66,v123,v141]]
noncomputable def t4_46 : BankTree := .block [[v11,v36,v66,v142,v206],[v11,v36,v66,v142,v212],[v11,v36,v70,v99,v143],[v11,v36,v70,v102,v142],[v11,v36,v70,v102,v143],[v11,v36,v70,v103,v142],[v11,v36,v70,v142,v185]]
noncomputable def t4_44 : BankTree := .fork [v11,v36,v66,v142,v206] t4_45 t4_46
noncomputable def t4_40 : BankTree := .fork [v11,v36,v65,v118,v142] t4_41 t4_44
noncomputable def t4_32 : BankTree := .fork [v11,v28,v64,v121,v168] t4_33 t4_40
noncomputable def t4_50 : BankTree := .block [[v11,v36,v70,v143,v181],[v11,v36,v71,v99,v143],[v11,v36,v71,v102,v142],[v11,v36,v73,v99,v143],[v11,v36,v73,v102,v142],[v11,v36,v77,v99,v143]]
noncomputable def t4_51 : BankTree := .block [[v11,v36,v77,v102,v142],[v11,v36,v79,v86,v142],[v11,v36,v81,v142,v206],[v11,v36,v142,v188,v206],[v11,v37,v64,v111,v142],[v11,v37,v64,v111,v143],[v11,v37,v64,v113,v142]]
noncomputable def t4_49 : BankTree := .fork [v11,v36,v77,v102,v142] t4_50 t4_51
noncomputable def t4_53 : BankTree := .block [[v11,v37,v64,v118,v142],[v11,v37,v64,v123,v142],[v11,v37,v64,v142,v194],[v11,v37,v65,v111,v142],[v11,v37,v70,v99,v142],[v11,v37,v70,v99,v143]]
noncomputable def t4_54 : BankTree := .block [[v11,v37,v70,v102,v142],[v11,v37,v70,v142,v181],[v11,v37,v71,v99,v142],[v11,v37,v73,v99,v142],[v11,v37,v77,v99,v142],[v11,v38,v70,v99,v142],[v11,v39,v43,v142,v194]]
noncomputable def t4_52 : BankTree := .fork [v11,v37,v70,v102,v142] t4_53 t4_54
noncomputable def t4_48 : BankTree := .fork [v11,v37,v64,v118,v142] t4_49 t4_52
noncomputable def t4_57 : BankTree := .block [[v11,v39,v46,v142,v181],[v11,v39,v64,v107,v201],[v11,v39,v64,v108,v201],[v11,v39,v64,v111,v199],[v11,v39,v64,v142,v155],[v11,v39,v70,v98,v201]]
noncomputable def t4_58 : BankTree := .block [[v11,v39,v70,v99,v199],[v11,v39,v70,v142,v152],[v11,v50,v64,v111,v143],[v11,v50,v64,v114,v139],[v11,v50,v65,v111,v142],[v11,v50,v66,v142,v206],[v11,v50,v70,v99,v143]]
noncomputable def t4_56 : BankTree := .fork [v11,v39,v70,v99,v199] t4_57 t4_58
noncomputable def t4_60 : BankTree := .block [[v11,v50,v70,v102,v142],[v11,v50,v70,v104,v136],[v11,v50,v74,v104,v129],[v11,v50,v75,v91,v129],[v11,v50,v75,v91,v139],[v11,v50,v75,v104,v129]]
noncomputable def t4_61 : BankTree := .block [[v11,v50,v75,v114,v129],[v11,v50,v75,v129,v149],[v11,v50,v75,v129,v171],[v11,v50,v76,v91,v129],[v11,v50,v77,v91,v130],[v11,v50,v77,v93,v129],[v11,v50,v77,v99,v131]]
noncomputable def t4_59 : BankTree := .fork [v11,v50,v75,v114,v129] t4_60 t4_61
noncomputable def t4_55 : BankTree := .fork [v11,v50,v70,v102,v142] t4_56 t4_59
noncomputable def t4_47 : BankTree := .fork [v11,v39,v46,v142,v181] t4_48 t4_55
noncomputable def t4_31 : BankTree := .fork [v11,v36,v70,v143,v181] t4_32 t4_47
noncomputable def t4_1 : BankTree := .fork [v11,v19,v28,v180,v201] t4_2 t4_31
noncomputable def t4_67 : BankTree := .block [[v11,v50,v77,v101,v129],[v11,v50,v77,v102,v129],[v11,v50,v77,v104,v129],[v11,v50,v77,v129,v154],[v11,v50,v77,v129,v186],[v11,v50,v77,v129,v189]]
noncomputable def t4_68 : BankTree := .block [[v11,v50,v79,v86,v129],[v11,v50,v81,v129,v206],[v11,v50,v82,v104,v129],[v11,v50,v82,v129,v186],[v11,v51,v77,v91,v129],[v11,v52,v64,v111,v142],[v11,v52,v70,v99,v142]]
noncomputable def t4_66 : BankTree := .fork [v11,v50,v79,v86,v129] t4_67 t4_68
noncomputable def t4_70 : BankTree := .block [[v11,v52,v75,v86,v129],[v11,v52,v77,v99,v129],[v11,v57,v123,v146,v201],[v11,v59,v64,v107,v201],[v11,v59,v64,v108,v201],[v11,v59,v70,v98,v201]]
noncomputable def t4_71 : BankTree := .block [[v11,v59,v122,v142,v168],[v11,v64,v89,v108,v201],[v11,v64,v91,v107,v201],[v11,v64,v91,v108,v201],[v11,v64,v107,v132,v201],[v11,v64,v108,v132,v201],[v11,v64,v111,v142,v174]]
noncomputable def t4_69 : BankTree := .fork [v11,v59,v122,v142,v168] t4_70 t4_71
noncomputable def t4_65 : BankTree := .fork [v11,v52,v75,v86,v129] t4_66 t4_69
noncomputable def t4_74 : BankTree := .block [[v11,v64,v111,v143,v168],[v11,v64,v111,v144,v201],[v11,v64,v111,v146,v201],[v11,v64,v111,v201,v207],[v11,v64,v118,v144,v201],[v11,v64,v123,v144,v201]]
noncomputable def t4_75 : BankTree := .block [[v11,v64,v144,v194,v201],[v11,v65,v111,v142,v168],[v11,v66,v77,v83,v201],[v11,v66,v123,v142,v168],[v11,v66,v142,v168,v206],[v11,v70,v89,v98,v201],[v11,v70,v91,v98,v201]]
noncomputable def t4_73 : BankTree := .fork [v11,v64,v144,v194,v201] t4_74 t4_75
noncomputable def t4_77 : BankTree := .block [[v11,v70,v98,v132,v201],[v11,v70,v99,v138,v201],[v11,v70,v99,v142,v174],[v11,v70,v99,v143,v168],[v11,v70,v99,v144,v201],[v11,v70,v99,v146,v201]]
noncomputable def t4_78 : BankTree := .block [[v11,v70,v99,v201,v207],[v11,v70,v102,v142,v168],[v11,v70,v104,v137,v201],[v11,v70,v144,v181,v201],[v11,v73,v99,v144,v201],[v11,v75,v86,v132,v201],[v11,v75,v91,v129,v201]]
noncomputable def t4_76 : BankTree := .fork [v11,v70,v99,v201,v207] t4_77 t4_78
noncomputable def t4_72 : BankTree := .fork [v11,v70,v98,v132,v201] t4_73 t4_76
noncomputable def t4_64 : BankTree := .fork [v11,v64,v111,v143,v168] t4_65 t4_72
noncomputable def t4_82 : BankTree := .block [[v11,v75,v91,v142,v168],[v11,v77,v86,v138,v201],[v11,v77,v86,v146,v201],[v11,v77,v86,v188,v201],[v11,v77,v91,v137,v201],[v11,v77,v91,v182,v201]]
noncomputable def t4_83 : BankTree := .block [[v11,v77,v99,v132,v201],[v11,v77,v99,v144,v201],[v11,v77,v104,v129,v201],[v11,v77,v104,v142,v168],[v11,v77,v129,v186,v201],[v11,v77,v132,v181,v201],[v11,v77,v142,v168,v186]]
noncomputable def t4_81 : BankTree := .fork [v11,v77,v99,v132,v201] t4_82 t4_83
noncomputable def t4_85 : BankTree := .block [[v13,v15,v21,v159,v201],[v13,v15,v57,v117,v201],[v13,v21,v28,v159,v168],[v13,v21,v28,v159,v201],[v13,v21,v28,v161,v168],[v13,v21,v28,v162,v168]]
noncomputable def t4_86 : BankTree := .block [[v13,v21,v28,v163,v167],[v13,v21,v28,v168,v170],[v13,v21,v28,v168,v177],[v13,v21,v28,v168,v180],[v13,v21,v28,v168,v192],[v13,v21,v39,v159,v201],[v13,v21,v39,v163,v199]]
noncomputable def t4_84 : BankTree := .fork [v13,v21,v28,v163,v167] t4_85 t4_86
noncomputable def t4_80 : BankTree := .fork [v13,v15,v21,v159,v201] t4_81 t4_84
noncomputable def t4_89 : BankTree := .block [[v13,v21,v54,v159,v168],[v13,v21,v54,v163,v164],[v13,v21,v56,v83,v209],[v13,v21,v57,v83,v208],[v13,v21,v57,v88,v201],[v13,v21,v57,v92,v201]]
noncomputable def t4_90 : BankTree := .block [[v13,v21,v89,v159,v201],[v13,v21,v124,v159,v168],[v13,v21,v132,v159,v201],[v13,v21,v144,v159,v168],[v13,v23,v59,v116,v168],[v13,v28,v57,v117,v168],[v13,v28,v57,v117,v201]]
noncomputable def t4_88 : BankTree := .fork [v13,v21,v89,v159,v201] t4_89 t4_90
noncomputable def t4_92 : BankTree := .block [[v13,v28,v59,v117,v168],[v13,v28,v62,v117,v168],[v13,v28,v64,v117,v168],[v13,v28,v70,v94,v201],[v13,v28,v70,v117,v168],[v13,v28,v117,v159,v168]]
noncomputable def t4_93 : BankTree := .block [[v13,v36,v62,v118,v143],[v13,v36,v73,v95,v143],[v13,v37,v62,v118,v142],[v13,v37,v73,v95,v142],[v13,v39,v41,v142,v194],[v13,v39,v47,v142,v163],[v13,v39,v57,v117,v201]]
noncomputable def t4_91 : BankTree := .fork [v13,v36,v62,v118,v143] t4_92 t4_93
noncomputable def t4_87 : BankTree := .fork [v13,v28,v59,v117,v168] t4_88 t4_91
noncomputable def t4_79 : BankTree := .fork [v13,v21,v54,v159,v168] t4_80 t4_87
noncomputable def t4_63 : BankTree := .fork [v11,v75,v91,v142,v168] t4_64 t4_79
noncomputable def t4_98 : BankTree := .block [[v13,v39,v70,v94,v201],[v13,v47,v54,v129,v163],[v13,v50,v73,v95,v131],[v13,v52,v73,v95,v129],[v13,v53,v73,v95,v129],[v13,v54,v57,v117,v168]]
noncomputable def t4_99 : BankTree := .block [[v13,v54,v72,v86,v129],[v13,v54,v73,v129,v157],[v13,v57,v89,v117,v201],[v13,v57,v117,v124,v168],[v13,v57,v117,v132,v201],[v13,v57,v117,v144,v168],[v13,v59,v70,v94,v201]]
noncomputable def t4_97 : BankTree := .fork [v13,v54,v72,v86,v129] t4_98 t4_99
noncomputable def t4_101 : BankTree := .block [[v13,v62,v118,v144,v201],[v13,v70,v89,v94,v201],[v13,v70,v91,v94,v201],[v13,v70,v94,v132,v201],[v13,v73,v91,v135,v201],[v13,v73,v95,v132,v201]]
noncomputable def t4_102 : BankTree := .block [[v13,v73,v95,v144,v201],[v13,v73,v118,v132,v201],[v13,v73,v118,v144,v168],[v14,v21,v57,v83,v201],[v14,v36,v62,v118,v142],[v14,v36,v73,v95,v142],[v14,v50,v73,v95,v129]]
noncomputable def t4_100 : BankTree := .fork [v13,v73,v95,v144,v201] t4_101 t4_102
noncomputable def t4_96 : BankTree := .fork [v13,v62,v118,v144,v201] t4_97 t4_100
noncomputable def t4_105 : BankTree := .block [[v15,v19,v64,v94,v201],[v15,v21,v23,v168,v180],[v15,v21,v36,v142,v180],[v15,v21,v50,v129,v180],[v15,v21,v57,v98,v201],[v15,v21,v64,v83,v201]]
noncomputable def t4_106 : BankTree := .block [[v15,v23,v64,v117,v168],[v15,v23,v77,v94,v168],[v15,v26,v57,v94,v201],[v15,v36,v64,v117,v142],[v15,v36,v77,v94,v142],[v15,v50,v64,v117,v129],[v15,v50,v77,v94,v129]]
noncomputable def t4_104 : BankTree := .fork [v15,v23,v64,v117,v168] t4_105 t4_106
noncomputable def t4_108 : BankTree := .block [[v16,v50,v70,v104,v129],[v19,v28,v64,v94,v201],[v19,v39,v41,v142,v181],[v19,v39,v64,v94,v201],[v19,v59,v64,v94,v201],[v19,v64,v89,v94,v201]]
noncomputable def t4_109 : BankTree := .block [[v19,v64,v91,v94,v201],[v19,v64,v94,v132,v201],[v20,v36,v59,v142,v181],[v20,v50,v64,v91,v129],[v20,v50,v64,v91,v139],[v20,v50,v64,v104,v129],[v20,v50,v64,v114,v129]]
noncomputable def t4_107 : BankTree := .fork [v19,v64,v91,v94,v201] t4_108 t4_109
noncomputable def t4_103 : BankTree := .fork [v16,v50,v70,v104,v129] t4_104 t4_107
noncomputable def t4_95 : BankTree := .fork [v15,v19,v64,v94,v201] t4_96 t4_103
noncomputable def t4_113 : BankTree := .block [[v20,v50,v64,v129,v149],[v20,v50,v64,v129,v171],[v20,v50,v75,v91,v129],[v20,v59,v99,v142,v168],[v20,v64,v86,v132,v201],[v20,v64,v91,v129,v201]]
noncomputable def t4_114 : BankTree := .block [[v20,v64,v91,v142,v168],[v21,v23,v64,v101,v168],[v21,v28,v57,v98,v168],[v21,v28,v57,v98,v201],[v21,v28,v59,v98,v168],[v21,v28,v64,v98,v168],[v21,v28,v70,v98,v168]]
noncomputable def t4_112 : BankTree := .fork [v20,v64,v91,v142,v168] t4_113 t4_114
noncomputable def t4_116 : BankTree := .block [[v21,v36,v62,v99,v143],[v21,v36,v62,v102,v142],[v21,v36,v64,v95,v143],[v21,v36,v64,v99,v143],[v21,v36,v65,v95,v142],[v21,v37,v64,v95,v142]]
noncomputable def t4_117 : BankTree := .block [[v21,v37,v64,v99,v142],[v21,v39,v43,v142,v163],[v21,v39,v57,v98,v201],[v21,v43,v54,v129,v163],[v21,v50,v64,v99,v131],[v21,v50,v64,v101,v129],[v21,v50,v65,v95,v129]]
noncomputable def t4_115 : BankTree := .fork [v21,v37,v64,v99,v142] t4_116 t4_117
noncomputable def t4_111 : BankTree := .fork [v21,v36,v62,v99,v143] t4_112 t4_115
noncomputable def t4_120 : BankTree := .block [[v21,v50,v67,v104,v129],[v21,v52,v64,v95,v129],[v21,v52,v64,v99,v129],[v21,v54,v57,v98,v168],[v21,v54,v64,v129,v153],[v21,v57,v89,v98,v201]]
noncomputable def t4_121 : BankTree := .block [[v21,v57,v98,v124,v168],[v21,v57,v98,v132,v201],[v21,v57,v98,v144,v168],[v21,v57,v99,v138,v201],[v21,v57,v99,v146,v201],[v21,v64,v86,v138,v201],[v21,v64,v86,v146,v201]]
noncomputable def t4_119 : BankTree := .fork [v21,v57,v98,v124,v168] t4_120 t4_121
noncomputable def t4_123 : BankTree := .block [[v21,v64,v91,v135,v201],[v21,v64,v95,v132,v201],[v21,v64,v99,v132,v201],[v21,v64,v99,v144,v168],[v23,v26,v66,v94,v168],[v26,v28,v64,v94,v168]]
noncomputable def t4_124 : BankTree := .block [[v28,v57,v98,v117,v168],[v29,v30,v57,v129,v148],[v36,v64,v118,v144,v147],[v36,v73,v99,v144,v147],[v39,v41,v64,v111,v142],[v39,v41,v70,v99,v142],[v39,v42,v73,v99,v142]]
noncomputable def t4_122 : BankTree := .fork [v28,v57,v98,v117,v168] t4_123 t4_124
noncomputable def t4_118 : BankTree := .fork [v21,v64,v91,v135,v201] t4_119 t4_122
noncomputable def t4_110 : BankTree := .fork [v21,v50,v67,v104,v129] t4_111 t4_118
noncomputable def t4_94 : BankTree := .fork [v20,v50,v64,v129,v149] t4_95 t4_110
noncomputable def t4_62 : BankTree := .fork [v13,v39,v70,v94,v201] t4_63 t4_94
noncomputable def t4_0 : BankTree := .fork [v11,v50,v77,v101,v129] t4_1 t4_62
noncomputable def t5_5 : BankTree := .block [[v6,v11,v13,v57,v107,v201],[v6,v11,v36,v64,v111,v142],[v6,v11,v36,v70,v99,v142],[v6,v13,v36,v62,v118,v142],[v6,v13,v36,v73,v95,v142],[v6,v13,v36,v73,v118,v142],[v6,v13,v50,v73,v95,v129],[v6,v13,v50,v73,v118,v129],[v6,v20,v50,v64,v86,v129],[v6,v21,v36,v62,v99,v142]]
noncomputable def t5_6 : BankTree := .block [[v6,v21,v50,v64,v95,v129],[v7,v11,v36,v64,v111,v142],[v8,v11,v13,v23,v168,v192],[v8,v11,v13,v36,v142,v192],[v8,v11,v13,v50,v129,v192],[v8,v11,v13,v57,v108,v201],[v8,v11,v13,v70,v83,v201],[v8,v11,v13,v70,v84,v201],[v8,v11,v13,v70,v85,v201],[v8,v11,v13,v70,v87,v201],[v8,v11,v13,v70,v128,v201]]
noncomputable def t5_4 : BankTree := .fork [v6,v21,v50,v64,v95,v129] t5_5 t5_6
noncomputable def t5_8 : BankTree := .block [[v8,v11,v13,v192,v201],[v8,v11,v18,v64,v83,v201],[v8,v11,v19,v36,v142,v180],[v8,v11,v19,v57,v98,v201],[v8,v11,v19,v64,v83,v201],[v8,v11,v19,v64,v84,v201],[v8,v11,v19,v64,v85,v201],[v8,v11,v19,v64,v87,v201],[v8,v11,v19,v64,v128,v201],[v8,v11,v22,v64,v83,v168]]
noncomputable def t5_9 : BankTree := .block [[v8,v11,v36,v57,v122,v142],[v8,v11,v36,v64,v108,v142],[v8,v11,v36,v64,v110,v142],[v8,v11,v36,v64,v111,v142],[v8,v11,v36,v64,v127,v142],[v8,v11,v36,v64,v142,v194],[v8,v11,v36,v64,v142,v198],[v8,v11,v36,v64,v142,v206],[v8,v11,v36,v64,v142,v212],[v8,v11,v36,v70,v99,v142],[v8,v11,v36,v73,v142,v181]]
noncomputable def t5_7 : BankTree := .fork [v8,v11,v36,v57,v122,v142] t5_8 t5_9
noncomputable def t5_3 : BankTree := .fork [v8,v11,v13,v192,v201] t5_4 t5_7
noncomputable def t5_12 : BankTree := .block [[v8,v11,v36,v75,v86,v142],[v8,v11,v36,v77,v142,v181],[v8,v11,v36,v82,v99,v142],[v8,v11,v50,v70,v142,v181],[v8,v11,v50,v75,v86,v129],[v8,v11,v50,v77,v104,v129],[v8,v11,v50,v77,v129,v153],[v8,v11,v50,v77,v129,v181],[v8,v11,v50,v82,v99,v129],[v8,v11,v64,v70,v83,v201]]
noncomputable def t5_13 : BankTree := .block [[v8,v11,v64,v111,v140,v201],[v8,v11,v64,v123,v142,v168],[v8,v11,v70,v98,v201],[v8,v13,v21,v57,v83,v201],[v8,v13,v21,v57,v84,v201],[v8,v13,v21,v57,v85,v201],[v8,v13,v21,v57,v87,v201],[v8,v13,v21,v57,v128,v201],[v8,v13,v21,v70,v83,v201],[v8,v13,v21,v73,v83,v201],[v8,v13,v23,v57,v117,v168]]
noncomputable def t5_11 : BankTree := .fork [v8,v11,v64,v111,v140,v201] t5_12 t5_13
noncomputable def t5_15 : BankTree := .block [[v8,v13,v36,v57,v117,v142],[v8,v13,v36,v73,v118,v142],[v8,v13,v50,v73,v118,v129],[v8,v13,v50,v73,v129,v151],[v8,v13,v62,v118,v142,v148],[v8,v13,v70,v94,v201],[v8,v21,v50,v64,v96,v129],[v8,v21,v50,v64,v104,v129],[v8,v21,v50,v64,v129,v151],[v8,v36,v62,v99,v118,v142],[v8,v36,v64,v73,v95,v142]]
noncomputable def t5_16 : BankTree := .block [[v8,v50,v64,v73,v95,v129],[v10,v23,v36,v62,v123,v129],[v10,v23,v36,v67,v111,v129],[v10,v23,v36,v73,v99,v129],[v10,v23,v36,v82,v86,v129],[v11,v12,v50,v70,v104,v129],[v11,v13,v19,v23,v168,v170],[v11,v13,v19,v56,v83,v209],[v11,v13,v19,v57,v83,v208],[v11,v13,v19,v57,v92,v201],[v11,v13,v19,v58,v83,v201]]
noncomputable def t5_14 : BankTree := .fork [v8,v50,v64,v73,v95,v129] t5_15 t5_16
noncomputable def t5_10 : BankTree := .fork [v8,v13,v36,v57,v117,v142] t5_11 t5_14
noncomputable def t5_2 : BankTree := .fork [v8,v11,v36,v75,v86,v142] t5_3 t5_10
noncomputable def t5_20 : BankTree := .block [[v11,v13,v19,v163,v172,v201],[v11,v13,v19,v165,v171,v201],[v11,v13,v23,v168,v172,v194],[v11,v13,v28,v70,v83,v201],[v11,v13,v34,v39,v142,v194],[v11,v13,v36,v57,v111,v143],[v11,v13,v36,v59,v142,v194],[v11,v13,v36,v59,v142,v198],[v11,v13,v36,v59,v142,v206],[v11,v13,v36,v66,v142,v194]]
noncomputable def t5_21 : BankTree := .block [[v11,v13,v36,v78,v142,v194],[v11,v13,v36,v142,v172,v194],[v11,v13,v39,v56,v111,v142],[v11,v13,v39,v70,v83,v201],[v11,v13,v50,v70,v91,v129],[v11,v13,v50,v70,v128,v132],[v11,v13,v50,v70,v129,v149],[v11,v13,v50,v70,v129,v154],[v11,v13,v50,v70,v129,v171],[v11,v13,v50,v70,v129,v173],[v11,v13,v50,v70,v129,v186]]
noncomputable def t5_19 : BankTree := .fork [v11,v13,v36,v78,v142,v194] t5_20 t5_21
noncomputable def t5_23 : BankTree := .block [[v11,v13,v50,v73,v129,v149],[v11,v13,v50,v73,v129,v171],[v11,v13,v50,v77,v129,v149],[v11,v13,v50,v77,v129,v171],[v11,v13,v50,v78,v129,v194],[v11,v13,v50,v82,v91,v129],[v11,v13,v54,v70,v129,v156],[v11,v13,v57,v111,v144,v201],[v11,v13,v57,v118,v144,v201],[v11,v13,v59,v70,v83,v201]]
noncomputable def t5_24 : BankTree := .block [[v11,v13,v59,v123,v142,v168],[v11,v13,v70,v83,v91,v201],[v11,v13,v70,v86,v144,v201],[v11,v13,v70,v86,v172,v201],[v11,v13,v70,v91,v140,v201],[v11,v13,v70,v91,v165,v201],[v11,v13,v70,v111,v132,v201],[v11,v13,v70,v111,v144,v168],[v11,v13,v70,v129,v149,v201],[v11,v13,v70,v129,v171,v201],[v11,v13,v70,v132,v148,v201]]
noncomputable def t5_22 : BankTree := .fork [v11,v13,v59,v123,v142,v168] t5_23 t5_24
noncomputable def t5_18 : BankTree := .fork [v11,v13,v50,v73,v129,v149] t5_19 t5_22
noncomputable def t5_27 : BankTree := .block [[v11,v13,v70,v142,v148,v172],[v11,v15,v19,v57,v97,v201],[v11,v15,v22,v57,v129,v148],[v11,v15,v36,v57,v127,v142],[v11,v15,v36,v57,v142,v206],[v11,v15,v36,v70,v123,v142],[v11,v15,v36,v77,v111,v142],[v11,v15,v36,v82,v86,v142],[v11,v15,v50,v70,v123,v129],[v11,v15,v50,v70,v129,v153]]
noncomputable def t5_28 : BankTree := .block [[v11,v15,v50,v77,v91,v129],[v11,v15,v50,v77,v111,v129],[v11,v15,v50,v82,v86,v129],[v11,v15,v57,v123,v142,v148],[v11,v15,v57,v123,v142,v168],[v11,v18,v36,v57,v99,v143],[v11,v18,v36,v59,v142,v181],[v11,v18,v36,v64,v86,v143],[v11,v18,v50,v64,v91,v129],[v11,v18,v50,v64,v129,v149],[v11,v18,v50,v64,v129,v171]]
noncomputable def t5_26 : BankTree := .fork [v11,v15,v50,v77,v91,v129] t5_27 t5_28
noncomputable def t5_30 : BankTree := .block [[v11,v18,v57,v99,v144,v201],[v11,v18,v64,v86,v144,v201],[v11,v19,v23,v168,v172,v181],[v11,v19,v28,v64,v83,v201],[v11,v19,v34,v39,v142,v181],[v11,v19,v36,v64,v83,v143],[v11,v19,v36,v66,v142,v181],[v11,v19,v36,v78,v142,v181],[v11,v19,v36,v142,v172,v181],[v11,v19,v39,v56,v99,v142],[v11,v19,v39,v64,v83,v201]]
noncomputable def t5_31 : BankTree := .block [[v11,v19,v50,v64,v91,v129],[v11,v19,v50,v64,v128,v132],[v11,v19,v50,v64,v129,v149],[v11,v19,v50,v64,v129,v154],[v11,v19,v50,v64,v129,v171],[v11,v19,v50,v64,v129,v173],[v11,v19,v50,v64,v129,v186],[v11,v19,v50,v66,v129,v153],[v11,v19,v50,v66,v129,v181],[v11,v19,v50,v67,v104,v129],[v11,v19,v50,v77,v104,v129]]
noncomputable def t5_29 : BankTree := .fork [v11,v19,v50,v64,v91,v129] t5_30 t5_31
noncomputable def t5_25 : BankTree := .fork [v11,v18,v57,v99,v144,v201] t5_26 t5_29
noncomputable def t5_17 : BankTree := .fork [v11,v13,v70,v142,v148,v172] t5_18 t5_25
noncomputable def t5_1 : BankTree := .fork [v11,v13,v19,v163,v172,v201] t5_2 t5_17
noncomputable def t5_36 : BankTree := .block [[v11,v19,v50,v78,v129,v181],[v11,v19,v54,v64,v129,v153],[v11,v19,v57,v99,v144,v201],[v11,v19,v57,v104,v137,v201],[v11,v19,v59,v64,v83,v201],[v11,v19,v64,v83,v91,v201],[v11,v19,v64,v86,v144,v201],[v11,v19,v64,v86,v172,v201],[v11,v19,v64,v91,v165,v201],[v11,v19,v64,v129,v149,v201]]
noncomputable def t5_37 : BankTree := .block [[v11,v19,v64,v129,v171,v201],[v11,v19,v64,v132,v148,v201],[v11,v19,v64,v142,v148,v172],[v11,v22,v36,v57,v104,v129],[v11,v22,v36,v57,v129,v186],[v11,v22,v36,v59,v99,v129],[v11,v22,v36,v64,v91,v129],[v11,v22,v36,v66,v86,v129],[v11,v22,v36,v66,v111,v129],[v11,v22,v36,v70,v104,v129],[v11,v22,v36,v77,v104,v129]]
noncomputable def t5_35 : BankTree := .fork [v11,v19,v64,v129,v171,v201] t5_36 t5_37
noncomputable def t5_39 : BankTree := .block [[v11,v22,v36,v80,v86,v129],[v11,v22,v50,v57,v104,v129],[v11,v22,v50,v64,v91,v129],[v11,v23,v36,v59,v122,v129],[v11,v23,v36,v66,v123,v129],[v11,v23,v36,v66,v127,v129],[v11,v23,v36,v66,v129,v206],[v11,v23,v36,v75,v91,v129],[v11,v23,v36,v77,v104,v129],[v11,v23,v36,v77,v129,v154]]
noncomputable def t5_40 : BankTree := .block [[v11,v23,v36,v77,v129,v186],[v11,v23,v36,v82,v104,v129],[v11,v23,v39,v77,v129,v153],[v11,v23,v57,v123,v138,v168],[v11,v23,v59,v123,v137,v168],[v11,v23,v66,v111,v137,v168],[v11,v23,v66,v123,v129,v168],[v11,v23,v77,v86,v138,v168],[v11,v24,v28,v57,v129,v148],[v11,v25,v50,v77,v91,v129],[v11,v26,v50,v57,v129,v154]]
noncomputable def t5_38 : BankTree := .fork [v11,v23,v36,v77,v129,v186] t5_39 t5_40
noncomputable def t5_34 : BankTree := .fork [v11,v22,v36,v80,v86,v129] t5_35 t5_38
noncomputable def t5_43 : BankTree := .block [[v11,v26,v50,v57,v129,v186],[v11,v26,v50,v59,v129,v153],[v11,v26,v50,v66,v129,v148],[v11,v26,v50,v70,v104,v129],[v11,v26,v54,v57,v129,v153],[v11,v26,v57,v104,v142,v148],[v11,v26,v57,v137,v144,v148],[v11,v28,v36,v64,v142,v194],[v11,v28,v36,v70,v142,v181],[v11,v28,v50,v64,v129,v194]]
noncomputable def t5_44 : BankTree := .block [[v11,v28,v50,v70,v129,v181],[v11,v29,v36,v57,v123,v142],[v11,v29,v36,v70,v99,v142],[v11,v29,v36,v77,v86,v142],[v11,v29,v50,v57,v123,v129],[v11,v29,v50,v64,v111,v129],[v11,v29,v50,v70,v99,v129],[v11,v29,v50,v77,v86,v129],[v11,v34,v39,v64,v111,v142],[v11,v34,v39,v70,v99,v142],[v11,v36,v45,v57,v123,v142]]
noncomputable def t5_42 : BankTree := .fork [v11,v28,v50,v70,v129,v181] t5_43 t5_44
noncomputable def t5_46 : BankTree := .block [[v11,v36,v50,v77,v104,v129],[v11,v36,v54,v70,v99,v142],[v11,v36,v57,v66,v123,v142],[v11,v36,v57,v104,v123,v142],[v11,v36,v57,v123,v138,v142],[v11,v36,v59,v64,v142,v194],[v11,v36,v59,v70,v142,v181],[v11,v36,v59,v99,v142,v194],[v11,v36,v59,v111,v142,v181],[v11,v36,v59,v123,v137,v142],[v11,v36,v64,v78,v111,v142]]
noncomputable def t5_47 : BankTree := .block [[v11,v36,v64,v91,v118,v142],[v11,v36,v64,v91,v123,v142],[v11,v36,v64,v91,v142,v194],[v11,v36,v64,v104,v111,v142],[v11,v36,v64,v111,v125,v142],[v11,v36,v64,v111,v133,v142],[v11,v36,v64,v111,v142,v149],[v11,v36,v64,v111,v142,v171],[v11,v36,v65,v111,v142],[v11,v36,v66,v77,v86,v142],[v11,v36,v66,v111,v137,v142]]
noncomputable def t5_45 : BankTree := .fork [v11,v36,v64,v91,v118,v142] t5_46 t5_47
noncomputable def t5_41 : BankTree := .fork [v11,v36,v50,v77,v104,v129] t5_42 t5_45
noncomputable def t5_33 : BankTree := .fork [v11,v26,v50,v57,v129,v186] t5_34 t5_41
noncomputable def t5_51 : BankTree := .block [[v11,v36,v66,v123,v129,v142],[v11,v36,v70,v78,v99,v142],[v11,v36,v70,v91,v142,v181],[v11,v36,v70,v99,v104,v142],[v11,v36,v70,v99,v125,v142],[v11,v36,v70,v99,v133,v142],[v11,v36,v70,v99,v142,v149],[v11,v36,v70,v99,v142,v171],[v11,v36,v73,v91,v99,v142],[v11,v36,v77,v86,v104,v142]]
noncomputable def t5_52 : BankTree := .block [[v11,v36,v77,v86,v138,v142],[v11,v36,v77,v91,v99,v142],[v11,v44,v50,v77,v91,v129],[v11,v45,v50,v77,v86,v129],[v11,v50,v57,v77,v104,v129],[v11,v50,v64,v70,v129,v149],[v11,v50,v64,v70,v129,v171],[v11,v50,v64,v77,v91,v129],[v11,v50,v64,v78,v111,v129],[v11,v50,v66,v77,v86,v129],[v11,v50,v70,v78,v99,v129]]
noncomputable def t5_50 : BankTree := .fork [v11,v36,v77,v86,v138,v142] t5_51 t5_52
noncomputable def t5_54 : BankTree := .block [[v11,v50,v77,v86,v104,v129],[v11,v50,v77,v91,v99,v129],[v13,v19,v54,v62,v129,v151],[v13,v19,v62,v135,v144,v148],[v13,v21,v28,v35,v129,v163],[v13,v21,v28,v57,v83,v168],[v13,v21,v28,v57,v83,v201],[v13,v21,v28,v57,v85,v168],[v13,v21,v28,v57,v87,v168],[v13,v21,v28,v59,v83,v168],[v13,v21,v28,v62,v83,v168]]
noncomputable def t5_55 : BankTree := .block [[v13,v21,v28,v70,v83,v168],[v13,v21,v34,v54,v129,v163],[v13,v21,v36,v57,v83,v143],[v13,v21,v36,v57,v86,v143],[v13,v21,v36,v57,v128,v144],[v13,v21,v39,v56,v86,v142],[v13,v21,v39,v57,v83,v201],[v13,v21,v50,v59,v129,v151],[v13,v21,v50,v62,v129,v149],[v13,v21,v52,v57,v86,v129],[v13,v21,v54,v56,v86,v129]]
noncomputable def t5_53 : BankTree := .fork [v13,v21,v28,v70,v83,v168] t5_54 t5_55
noncomputable def t5_49 : BankTree := .fork [v11,v50,v77,v86,v104,v129] t5_50 t5_53
noncomputable def t5_58 : BankTree := .block [[v13,v21,v54,v57,v83,v168],[v13,v21,v54,v57,v129,v148],[v13,v21,v54,v57,v129,v151],[v13,v21,v54,v57,v129,v153],[v13,v21,v54,v57,v129,v156],[v13,v21,v54,v62,v129,v148],[v13,v21,v54,v70,v129,v148],[v13,v21,v57,v83,v144,v168],[v13,v21,v57,v86,v144,v201],[v13,v21,v57,v91,v144,v168]]
noncomputable def t5_59 : BankTree := .block [[v13,v21,v57,v111,v132,v201],[v13,v21,v57,v111,v144,v168],[v13,v21,v57,v129,v148,v209],[v13,v21,v57,v132,v148,v201],[v13,v21,v57,v135,v144,v148],[v13,v21,v59,v86,v144,v168],[v13,v21,v70,v86,v132,v201],[v13,v21,v70,v86,v144,v168],[v13,v23,v39,v73,v129,v151],[v13,v23,v42,v73,v129,v149],[v13,v23,v59,v118,v135,v168]]
noncomputable def t5_57 : BankTree := .fork [v13,v21,v57,v111,v132,v201] t5_58 t5_59
noncomputable def t5_61 : BankTree := .block [[v13,v28,v36,v57,v117,v129],[v13,v28,v36,v73,v118,v129],[v13,v31,v50,v73,v91,v129],[v13,v36,v59,v73,v95,v142],[v13,v36,v59,v118,v135,v142],[v13,v36,v62,v91,v118,v142],[v13,v39,v50,v73,v95,v129],[v13,v42,v50,v73,v91,v129],[v13,v50,v59,v73,v95,v129],[v15,v21,v36,v57,v123,v142],[v15,v21,v36,v77,v86,v142]]
noncomputable def t5_62 : BankTree := .block [[v15,v21,v50,v57,v123,v129],[v15,v21,v50,v57,v129,v153],[v15,v21,v50,v77,v86,v129],[v20,v23,v36,v59,v99,v129],[v21,v23,v36,v66,v106,v129],[v21,v23,v36,v67,v104,v129],[v21,v23,v39,v64,v129,v151],[v21,v29,v36,v57,v99,v142],[v21,v29,v36,v64,v86,v142],[v21,v29,v50,v57,v99,v129],[v21,v29,v50,v64,v86,v129]]
noncomputable def t5_60 : BankTree := .fork [v15,v21,v50,v57,v123,v129] t5_61 t5_62
noncomputable def t5_56 : BankTree := .fork [v13,v28,v36,v57,v117,v129] t5_57 t5_60
noncomputable def t5_48 : BankTree := .fork [v13,v21,v54,v57,v83,v168] t5_49 t5_56
noncomputable def t5_32 : BankTree := .fork [v11,v36,v66,v123,v129,v142] t5_33 t5_48
noncomputable def t5_0 : BankTree := .fork [v11,v19,v50,v78,v129,v181] t5_1 t5_32
noncomputable def t6_4 : BankTree := .block [[v0,v8,v11,v36,v64,v111,v142],[v0,v8,v11,v36,v70,v99,v142],[v0,v11,v13,v50,v70,v91,v129],[v0,v11,v19,v50,v64,v91,v129],[v1,v8,v11,v36,v64,v111,v142],[v4,v13,v21,v28,v57,v129,v148],[v5,v11,v23,v36,v59,v123,v129],[v6,v11,v13,v19,v57,v83,v201]]
noncomputable def t6_5 : BankTree := .block [[v6,v11,v13,v23,v70,v83,v168],[v6,v11,v13,v36,v57,v107,v142],[v6,v11,v13,v36,v70,v83,v142],[v6,v11,v13,v36,v70,v86,v142],[v6,v11,v13,v50,v70,v83,v129],[v6,v11,v13,v50,v70,v86,v129],[v6,v11,v18,v36,v57,v99,v142],[v6,v11,v18,v36,v64,v86,v142],[v6,v11,v19,v36,v57,v99,v142]]
noncomputable def t6_3 : BankTree := .fork [v6,v11,v13,v23,v70,v83,v168] t6_4 t6_5
noncomputable def t6_7 : BankTree := .block [[v6,v11,v19,v36,v64,v83,v142],[v6,v11,v19,v36,v64,v86,v142],[v6,v11,v19,v50,v64,v86,v129],[v6,v11,v23,v36,v64,v111,v129],[v6,v11,v23,v36,v70,v99,v129],[v6,v11,v36,v64,v111,v142],[v6,v13,v19,v23,v57,v94,v168],[v6,v13,v19,v36,v57,v94,v142]]
noncomputable def t6_8 : BankTree := .block [[v6,v13,v19,v50,v57,v94,v129],[v6,v13,v20,v36,v57,v86,v142],[v6,v13,v21,v23,v36,v129,v159],[v6,v13,v21,v23,v57,v83,v168],[v6,v13,v21,v36,v57,v83,v142],[v6,v13,v21,v50,v57,v83,v129],[v6,v13,v23,v36,v57,v117,v129],[v6,v13,v23,v36,v70,v94,v129],[v6,v13,v23,v36,v73,v118,v129]]
noncomputable def t6_6 : BankTree := .fork [v6,v13,v19,v50,v57,v94,v129] t6_7 t6_8
noncomputable def t6_2 : BankTree := .fork [v6,v11,v19,v36,v64,v83,v142] t6_3 t6_6
noncomputable def t6_11 : BankTree := .block [[v6,v19,v23,v36,v64,v94,v129],[v6,v21,v23,v36,v57,v98,v129],[v8,v11,v13,v18,v57,v83,v201],[v8,v11,v13,v19,v56,v83,v201],[v8,v11,v13,v19,v57,v83,v201],[v8,v11,v13,v19,v57,v84,v201],[v8,v11,v13,v19,v57,v85,v201],[v8,v11,v13,v19,v57,v87,v201]]
noncomputable def t6_12 : BankTree := .block [[v8,v11,v13,v19,v57,v128,v201],[v8,v11,v13,v19,v64,v83,v201],[v8,v11,v13,v19,v159,v201],[v8,v11,v13,v21,v57,v83,v201],[v8,v11,v13,v23,v70,v83,v168],[v8,v11,v13,v26,v57,v83,v201],[v8,v11,v13,v57,v107,v201],[v8,v11,v13,v57,v108,v201],[v8,v11,v13,v70,v83,v201]]
noncomputable def t6_10 : BankTree := .fork [v8,v11,v13,v19,v57,v128,v201] t6_11 t6_12
noncomputable def t6_14 : BankTree := .block [[v8,v11,v18,v36,v57,v99,v142],[v8,v11,v18,v36,v64,v111,v142],[v8,v11,v18,v36,v70,v99,v142],[v8,v11,v18,v50,v64,v83,v129],[v8,v11,v18,v50,v64,v111,v129],[v8,v11,v19,v23,v64,v83,v168],[v8,v11,v19,v50,v64,v83,v129],[v8,v11,v19,v57,v98,v201]]
noncomputable def t6_15 : BankTree := .block [[v8,v11,v19,v64,v83,v201],[v8,v11,v36,v64,v107,v142],[v8,v11,v36,v64,v129,v142,v206],[v8,v11,v36,v64,v142,v194],[v8,v11,v36,v64,v142,v206],[v8,v11,v36,v70,v83,v99,v142],[v8,v11,v64,v111,v142,v201],[v8,v13,v19,v57,v94,v201],[v8,v13,v21,v23,v56,v83,v168]]
noncomputable def t6_13 : BankTree := .fork [v8,v11,v19,v64,v83,v201] t6_14 t6_15
noncomputable def t6_9 : BankTree := .fork [v8,v11,v18,v36,v57,v99,v142] t6_10 t6_13
noncomputable def t6_1 : BankTree := .fork [v6,v19,v23,v36,v64,v94,v129] t6_2 t6_9
noncomputable def t6_19 : BankTree := .block [[v8,v13,v21,v23,v57,v83,v168],[v8,v13,v21,v50,v57,v83,v129],[v8,v13,v21,v57,v83,v201],[v8,v13,v23,v57,v117,v168],[v10,v13,v23,v36,v73,v86,v129],[v10,v19,v23,v36,v67,v86,v129],[v10,v21,v23,v36,v64,v86,v129],[v10,v23,v26,v36,v62,v86,v129]]
noncomputable def t6_20 : BankTree := .block [[v10,v23,v32,v36,v57,v86,v129],[v11,v12,v19,v50,v57,v104,v129],[v11,v13,v15,v19,v57,v83,v201],[v11,v13,v18,v28,v57,v83,v168],[v11,v13,v18,v28,v57,v129,v148],[v11,v13,v18,v36,v57,v86,v143],[v11,v13,v18,v36,v57,v90,v142],[v11,v13,v18,v37,v57,v86,v142],[v11,v13,v18,v50,v57,v91,v129]]
noncomputable def t6_18 : BankTree := .fork [v10,v23,v32,v36,v57,v86,v129] t6_19 t6_20
noncomputable def t6_22 : BankTree := .block [[v11,v13,v18,v50,v57,v129,v149],[v11,v13,v18,v50,v70,v91,v129],[v11,v13,v19,v23,v34,v129,v173],[v11,v13,v19,v23,v56,v83,v175],[v11,v13,v19,v23,v57,v83,v174],[v11,v13,v19,v23,v59,v83,v168],[v11,v13,v19,v28,v56,v83,v168],[v11,v13,v19,v28,v57,v83,v168]]
noncomputable def t6_23 : BankTree := .block [[v11,v13,v19,v28,v57,v83,v169],[v11,v13,v19,v28,v57,v83,v201],[v11,v13,v19,v34,v50,v129,v171],[v11,v13,v19,v36,v57,v83,v143],[v11,v13,v19,v37,v57,v83,v142],[v11,v13,v19,v39,v56,v86,v142],[v11,v13,v19,v39,v57,v83,v201],[v11,v13,v19,v50,v57,v83,v131],[v11,v13,v19,v54,v57,v83,v201]]
noncomputable def t6_21 : BankTree := .fork [v11,v13,v19,v28,v57,v83,v169] t6_22 t6_23
noncomputable def t6_17 : BankTree := .fork [v11,v13,v18,v50,v57,v129,v149] t6_18 t6_21
noncomputable def t6_26 : BankTree := .block [[v11,v13,v19,v56,v86,v129,v209],[v11,v13,v19,v57,v83,v91,v201],[v11,v13,v19,v57,v83,v132,v201],[v11,v13,v19,v57,v83,v144,v201],[v11,v13,v19,v57,v83,v168,v209],[v11,v13,v19,v57,v85,v132,v201],[v11,v13,v19,v57,v86,v144,v201],[v11,v13,v19,v57,v91,v135,v201]]
noncomputable def t6_27 : BankTree := .block [[v11,v13,v23,v34,v70,v129,v149],[v11,v13,v23,v36,v70,v83,v131],[v11,v13,v23,v59,v83,v111,v168],[v11,v13,v33,v36,v59,v111,v142],[v11,v13,v34,v50,v70,v91,v129],[v11,v13,v36,v57,v111,v143],[v11,v13,v36,v57,v118,v142,v144],[v11,v13,v36,v58,v111,v142],[v11,v13,v37,v57,v111,v142]]
noncomputable def t6_25 : BankTree := .fork [v11,v13,v23,v34,v70,v129,v149] t6_26 t6_27
noncomputable def t6_29 : BankTree := .block [[v11,v14,v19,v23,v57,v83,v168],[v11,v14,v19,v36,v57,v83,v142],[v11,v14,v36,v57,v111,v142],[v11,v19,v23,v34,v64,v129,v149],[v11,v19,v23,v36,v64,v83,v131],[v11,v19,v23,v59,v83,v99,v168],[v11,v19,v28,v57,v98,v168],[v11,v19,v33,v36,v59,v99,v142]]
noncomputable def t6_30 : BankTree := .block [[v11,v19,v34,v50,v64,v91,v129],[v11,v22,v36,v57,v104,v129],[v11,v22,v36,v59,v99,v129],[v11,v22,v36,v64,v91,v129],[v11,v22,v36,v66,v86,v129],[v13,v19,v28,v57,v94,v168],[v13,v21,v23,v36,v57,v83,v131],[v13,v21,v28,v36,v57,v83,v129],[v13,v21,v28,v57,v83,v168]]
noncomputable def t6_28 : BankTree := .fork [v11,v19,v34,v50,v64,v91,v129] t6_29 t6_30
noncomputable def t6_24 : BankTree := .fork [v11,v14,v19,v23,v57,v83,v168] t6_25 t6_28
noncomputable def t6_16 : BankTree := .fork [v11,v13,v19,v56,v86,v129,v209] t6_17 t6_24
noncomputable def t6_0 : BankTree := .fork [v8,v13,v21,v23,v57,v83,v168] t6_1 t6_16
noncomputable def t7_6 : BankTree := .block [[v2,v11,v13,v19,v50,v57,v91,v129],[v4,v11,v13,v19,v50,v57,v91,v129],[v5,v8,v11,v19,v36,v57,v99,v142],[v5,v8,v11,v19,v36,v64,v86,v142],[v5,v8,v11,v19,v50,v64,v86,v129],[v5,v8,v11,v23,v36,v77,v86,v129],[v5,v8,v21,v23,v36,v64,v86,v129]]
noncomputable def t7_7 : BankTree := .block [[v5,v8,v23,v32,v36,v57,v86,v129],[v6,v11,v13,v18,v36,v57,v86,v142],[v6,v11,v13,v18,v50,v57,v86,v129],[v6,v11,v13,v19,v23,v36,v129,v159],[v6,v11,v13,v19,v23,v57,v83,v168],[v6,v11,v13,v19,v36,v57,v83,v142],[v6,v11,v13,v19,v36,v57,v86,v142]]
noncomputable def t7_5 : BankTree := .fork [v5,v8,v23,v32,v36,v57,v86,v129] t7_6 t7_7
noncomputable def t7_9 : BankTree := .block [[v6,v11,v13,v19,v36,v57,v86,v143],[v6,v11,v13,v19,v36,v57,v95,v142],[v6,v11,v13,v19,v36,v57,v99,v142],[v6,v11,v13,v19,v36,v57,v142,v163],[v6,v11,v13,v19,v36,v62,v86,v142],[v6,v11,v13,v19,v36,v64,v86,v142],[v6,v11,v13,v19,v50,v57,v83,v129]]
noncomputable def t7_10 : BankTree := .block [[v6,v11,v13,v19,v50,v57,v86,v129],[v6,v11,v13,v19,v50,v57,v86,v142],[v6,v11,v13,v19,v50,v57,v91,v129],[v6,v11,v13,v19,v57,v86,v129,v201],[v6,v11,v13,v19,v57,v86,v142,v168],[v6,v11,v13,v19,v57,v86,v142,v201],[v6,v11,v13,v21,v36,v57,v86,v142]]
noncomputable def t7_8 : BankTree := .fork [v6,v11,v13,v19,v50,v57,v86,v129] t7_9 t7_10
noncomputable def t7_4 : BankTree := .fork [v6,v11,v13,v19,v36,v57,v86,v143] t7_5 t7_8
noncomputable def t7_13 : BankTree := .block [[v6,v11,v13,v21,v50,v57,v86,v129],[v6,v11,v13,v23,v36,v57,v108,v129],[v6,v11,v13,v23,v36,v57,v111,v129],[v6,v11,v13,v23,v36,v57,v118,v129],[v6,v11,v13,v23,v36,v69,v86,v129],[v6,v11,v13,v23,v36,v70,v83,v129],[v6,v11,v13,v23,v36,v70,v86,v129]]
noncomputable def t7_14 : BankTree := .block [[v6,v11,v13,v23,v36,v73,v86,v129],[v6,v11,v13,v23,v36,v77,v86,v129],[v6,v11,v13,v23,v70,v86,v129,v168],[v6,v11,v13,v36,v57,v70,v86,v142],[v6,v11,v13,v36,v57,v111,v142],[v6,v11,v13,v36,v70,v86,v129,v142],[v6,v11,v13,v36,v70,v86,v142]]
noncomputable def t7_12 : BankTree := .fork [v6,v11,v13,v23,v36,v73,v86,v129] t7_13 t7_14
noncomputable def t7_16 : BankTree := .block [[v6,v11,v13,v50,v70,v86,v129],[v6,v11,v18,v23,v36,v57,v99,v129],[v6,v11,v18,v23,v36,v64,v86,v129],[v6,v11,v19,v23,v36,v57,v98,v129],[v6,v11,v19,v23,v36,v57,v99,v129],[v6,v11,v19,v23,v36,v64,v83,v129],[v6,v11,v19,v23,v36,v64,v86,v129]]
noncomputable def t7_17 : BankTree := .block [[v6,v11,v19,v23,v36,v64,v99,v129],[v6,v11,v19,v23,v36,v64,v129,v181],[v6,v11,v19,v23,v50,v64,v86,v129],[v6,v11,v19,v23,v64,v86,v129,v168],[v6,v11,v19,v36,v57,v99,v142],[v6,v11,v19,v36,v64,v86,v129,v142],[v6,v11,v19,v36,v64,v86,v142],[v6,v11,v19,v50,v64,v86,v129]]
noncomputable def t7_15 : BankTree := .fork [v6,v11,v19,v23,v36,v64,v99,v129] t7_16 t7_17
noncomputable def t7_11 : BankTree := .fork [v6,v11,v13,v50,v70,v86,v129] t7_12 t7_15
noncomputable def t7_3 : BankTree := .fork [v6,v11,v13,v21,v50,v57,v86,v129] t7_4 t7_11
noncomputable def t7_21 : BankTree := .block [[v6,v11,v21,v23,v36,v57,v99,v129],[v6,v11,v21,v23,v36,v64,v86,v129],[v6,v11,v23,v24,v36,v57,v86,v129],[v6,v11,v23,v36,v64,v70,v86,v129],[v6,v11,v23,v36,v64,v77,v86,v129],[v6,v11,v23,v36,v64,v111,v129],[v6,v11,v23,v36,v70,v99,v129]]
noncomputable def t7_22 : BankTree := .block [[v6,v13,v19,v23,v36,v57,v94,v129],[v6,v13,v19,v23,v36,v62,v95,v129],[v6,v13,v20,v23,v36,v57,v86,v129],[v6,v13,v21,v23,v36,v57,v83,v129],[v6,v13,v21,v23,v36,v57,v86,v129],[v6,v13,v21,v23,v36,v57,v95,v129],[v6,v13,v21,v23,v36,v62,v86,v129]]
noncomputable def t7_20 : BankTree := .fork [v6,v13,v19,v23,v36,v57,v94,v129] t7_21 t7_22
noncomputable def t7_24 : BankTree := .block [[v6,v13,v21,v23,v57,v86,v129,v168],[v6,v13,v21,v36,v57,v86,v142],[v6,v13,v21,v50,v57,v86,v129],[v7,v11,v13,v19,v36,v57,v95,v142],[v7,v11,v13,v23,v36,v57,v118,v129],[v8,v11,v12,v13,v50,v70,v86,v129],[v8,v11,v13,v18,v23,v36,v129,v159]]
noncomputable def t7_25 : BankTree := .block [[v8,v11,v13,v18,v23,v57,v83,v168],[v8,v11,v13,v18,v36,v57,v83,v142],[v8,v11,v13,v18,v36,v57,v86,v142],[v8,v11,v13,v18,v50,v57,v83,v129],[v8,v11,v13,v18,v50,v57,v86,v129],[v8,v11,v13,v18,v50,v57,v86,v142],[v8,v11,v13,v18,v57,v86,v129,v201],[v8,v11,v13,v18,v57,v86,v142,v148]]
noncomputable def t7_23 : BankTree := .fork [v8,v11,v13,v18,v23,v57,v83,v168] t7_24 t7_25
noncomputable def t7_19 : BankTree := .fork [v6,v13,v21,v23,v57,v86,v129,v168] t7_20 t7_23
noncomputable def t7_28 : BankTree := .block [[v8,v11,v13,v18,v57,v86,v142,v168],[v8,v11,v13,v18,v57,v86,v142,v201],[v8,v11,v13,v19,v23,v36,v129,v180],[v8,v11,v13,v19,v23,v56,v83,v168],[v8,v11,v13,v19,v23,v57,v83,v168],[v8,v11,v13,v19,v23,v57,v83,v201],[v8,v11,v13,v19,v23,v62,v83,v168]]
noncomputable def t7_29 : BankTree := .block [[v8,v11,v13,v19,v23,v64,v83,v168],[v8,v11,v13,v19,v23,v159,v168],[v8,v11,v13,v19,v34,v50,v129,v163],[v8,v11,v13,v19,v36,v57,v83,v142],[v8,v11,v13,v19,v36,v57,v83,v201],[v8,v11,v13,v19,v36,v57,v84,v142],[v8,v11,v13,v19,v36,v57,v85,v142]]
noncomputable def t7_27 : BankTree := .fork [v8,v11,v13,v19,v23,v64,v83,v168] t7_28 t7_29
noncomputable def t7_31 : BankTree := .block [[v8,v11,v13,v19,v36,v57,v87,v142],[v8,v11,v13,v19,v36,v57,v128,v142],[v8,v11,v13,v19,v36,v62,v83,v142],[v8,v11,v13,v19,v36,v64,v83,v142],[v8,v11,v13,v19,v36,v142,v159],[v8,v11,v13,v19,v50,v57,v83,v129],[v8,v11,v13,v19,v50,v57,v83,v168]]
noncomputable def t7_32 : BankTree := .block [[v8,v11,v13,v19,v50,v57,v85,v129],[v8,v11,v13,v19,v50,v64,v83,v129],[v8,v11,v13,v19,v50,v129,v159],[v8,v11,v13,v19,v56,v86,v129,v201],[v8,v11,v13,v19,v56,v86,v142,v168],[v8,v11,v13,v19,v57,v83,v86,v201],[v8,v11,v13,v19,v57,v83,v129,v201],[v8,v11,v13,v19,v57,v83,v142,v168]]
noncomputable def t7_30 : BankTree := .fork [v8,v11,v13,v19,v50,v57,v85,v129] t7_31 t7_32
noncomputable def t7_26 : BankTree := .fork [v8,v11,v13,v19,v36,v57,v87,v142] t7_27 t7_30
noncomputable def t7_18 : BankTree := .fork [v8,v11,v13,v18,v57,v86,v142,v168] t7_19 t7_26
noncomputable def t7_2 : BankTree := .fork [v6,v11,v21,v23,v36,v57,v99,v129] t7_3 t7_18
noncomputable def t7_37 : BankTree := .block [[v8,v11,v13,v19,v57,v83,v142,v201],[v8,v11,v13,v19,v57,v83,v168,v201],[v8,v11,v13,v19,v57,v83,v201],[v8,v11,v13,v19,v57,v86,v137,v201],[v8,v11,v13,v19,v57,v99,v129,v201],[v8,v11,v13,v19,v57,v99,v142,v201],[v8,v11,v13,v19,v64,v86,v129,v201]]
noncomputable def t7_38 : BankTree := .block [[v8,v11,v13,v21,v23,v57,v83,v168],[v8,v11,v13,v21,v36,v57,v83,v142],[v8,v11,v13,v21,v50,v57,v83,v129],[v8,v11,v13,v21,v57,v86,v129,v201],[v8,v11,v13,v22,v36,v57,v83,v129],[v8,v11,v13,v22,v57,v129,v148],[v8,v11,v13,v23,v26,v57,v83,v168]]
noncomputable def t7_36 : BankTree := .fork [v8,v11,v13,v21,v23,v57,v83,v168] t7_37 t7_38
noncomputable def t7_40 : BankTree := .block [[v8,v11,v13,v23,v34,v36,v129,v194],[v8,v11,v13,v23,v35,v73,v86,v129],[v8,v11,v13,v23,v36,v70,v83,v129],[v8,v11,v13,v23,v36,v70,v84,v129],[v8,v11,v13,v23,v36,v70,v128,v129],[v8,v11,v13,v23,v36,v73,v83,v129],[v8,v11,v13,v23,v36,v77,v83,v129]]
noncomputable def t7_41 : BankTree := .block [[v8,v11,v13,v23,v36,v129,v192],[v8,v11,v13,v23,v57,v108,v168],[v8,v11,v13,v23,v70,v83,v168],[v8,v11,v13,v23,v73,v86,v129,v168],[v8,v11,v13,v23,v77,v86,v129,v168],[v8,v11,v13,v26,v36,v57,v83,v142],[v8,v11,v13,v26,v57,v86,v129,v201]]
noncomputable def t7_39 : BankTree := .fork [v8,v11,v13,v23,v36,v129,v192] t7_40 t7_41
noncomputable def t7_35 : BankTree := .fork [v8,v11,v13,v23,v34,v36,v129,v194] t7_36 t7_39
noncomputable def t7_44 : BankTree := .block [[v8,v11,v13,v34,v36,v70,v86,v142],[v8,v11,v13,v36,v57,v108,v142],[v8,v11,v13,v36,v57,v110,v142],[v8,v11,v13,v36,v57,v118,v142],[v8,v11,v13,v36,v57,v123,v142],[v8,v11,v13,v36,v57,v142,v194],[v8,v11,v13,v36,v62,v111,v142]]
noncomputable def t7_45 : BankTree := .block [[v8,v11,v13,v36,v64,v111,v142],[v8,v11,v13,v36,v69,v86,v142],[v8,v11,v13,v36,v70,v83,v129,v142],[v8,v11,v13,v36,v70,v83,v142],[v8,v11,v13,v36,v70,v95,v142],[v8,v11,v13,v36,v70,v99,v142],[v8,v11,v13,v36,v73,v86,v129,v142]]
noncomputable def t7_43 : BankTree := .fork [v8,v11,v13,v36,v64,v111,v142] t7_44 t7_45
noncomputable def t7_47 : BankTree := .block [[v8,v11,v13,v36,v73,v86,v142],[v8,v11,v13,v36,v77,v86,v129,v142],[v8,v11,v13,v36,v77,v86,v142],[v8,v11,v13,v50,v57,v108,v129],[v8,v11,v13,v50,v57,v111,v142],[v8,v11,v13,v50,v69,v86,v129],[v8,v11,v13,v50,v70,v83,v129]]
noncomputable def t7_48 : BankTree := .block [[v8,v11,v13,v50,v70,v95,v129],[v8,v11,v13,v50,v70,v99,v129],[v8,v11,v13,v50,v70,v129,v163],[v8,v11,v13,v50,v73,v86,v129],[v8,v11,v13,v50,v77,v86,v129],[v8,v11,v13,v57,v111,v142,v168],[v8,v11,v13,v57,v111,v142,v201],[v8,v11,v13,v70,v86,v129,v201]]
noncomputable def t7_46 : BankTree := .fork [v8,v11,v13,v50,v70,v95,v129] t7_47 t7_48
noncomputable def t7_42 : BankTree := .fork [v8,v11,v13,v36,v73,v86,v142] t7_43 t7_46
noncomputable def t7_34 : BankTree := .fork [v8,v11,v13,v34,v36,v70,v86,v142] t7_35 t7_42
noncomputable def t7_52 : BankTree := .block [[v8,v11,v13,v70,v86,v142,v168],[v8,v11,v13,v70,v86,v142,v201],[v8,v11,v18,v23,v36,v57,v98,v129],[v8,v11,v18,v23,v36,v64,v83,v129],[v8,v11,v18,v23,v36,v64,v86,v129],[v8,v11,v18,v23,v64,v86,v129,v168],[v8,v11,v18,v36,v57,v99,v142]]
noncomputable def t7_53 : BankTree := .block [[v8,v11,v18,v36,v64,v86,v129,v142],[v8,v11,v18,v36,v64,v86,v142],[v8,v11,v18,v50,v64,v86,v129],[v8,v11,v19,v23,v34,v36,v129,v181],[v8,v11,v19,v23,v36,v64,v83,v129],[v8,v11,v19,v23,v36,v64,v83,v142],[v8,v11,v19,v23,v36,v64,v128,v129]]
noncomputable def t7_51 : BankTree := .fork [v8,v11,v18,v36,v64,v86,v129,v142] t7_52 t7_53
noncomputable def t7_55 : BankTree := .block [[v8,v11,v19,v23,v36,v129,v180],[v8,v11,v19,v23,v57,v98,v168],[v8,v11,v19,v23,v64,v83,v168],[v8,v11,v19,v34,v36,v64,v86,v142],[v8,v11,v19,v36,v57,v98,v142],[v8,v11,v19,v36,v57,v142,v181],[v8,v11,v19,v36,v62,v99,v142]]
noncomputable def t7_56 : BankTree := .block [[v8,v11,v19,v36,v64,v83,v129,v142],[v8,v11,v19,v36,v64,v83,v142],[v8,v11,v19,v36,v64,v95,v142],[v8,v11,v19,v36,v64,v99,v142],[v8,v11,v19,v36,v64,v142,v181],[v8,v11,v19,v50,v57,v98,v129],[v8,v11,v19,v50,v64,v83,v129],[v8,v11,v19,v50,v64,v86,v142]]
noncomputable def t7_54 : BankTree := .fork [v8,v11,v19,v36,v64,v83,v129,v142] t7_55 t7_56
noncomputable def t7_50 : BankTree := .fork [v8,v11,v19,v23,v36,v129,v180] t7_51 t7_54
noncomputable def t7_59 : BankTree := .block [[v8,v11,v19,v50,v64,v95,v129],[v8,v11,v19,v50,v64,v99,v129],[v8,v11,v19,v50,v64,v129,v181],[v8,v11,v19,v57,v99,v142,v168],[v8,v11,v19,v57,v99,v142,v201],[v8,v11,v19,v64,v86,v129,v201],[v8,v11,v19,v64,v86,v142,v168]]
noncomputable def t7_60 : BankTree := .block [[v8,v11,v19,v64,v86,v142,v201],[v8,v11,v21,v36,v57,v99,v142],[v8,v11,v21,v36,v64,v86,v142],[v8,v11,v21,v50,v64,v86,v129],[v8,v11,v22,v24,v36,v57,v86,v129],[v8,v11,v22,v36,v57,v99,v129],[v8,v11,v22,v36,v64,v86,v129]]
noncomputable def t7_58 : BankTree := .fork [v8,v11,v19,v64,v86,v142,v201] t7_59 t7_60
noncomputable def t7_62 : BankTree := .block [[v8,v11,v23,v24,v36,v57,v83,v129],[v8,v11,v23,v26,v36,v64,v83,v129],[v8,v11,v23,v36,v57,v122,v129],[v8,v11,v23,v36,v64,v77,v83,v129],[v8,v11,v23,v36,v64,v108,v129],[v8,v11,v23,v36,v64,v111,v142],[v8,v11,v23,v36,v64,v118,v129]]
noncomputable def t7_63 : BankTree := .block [[v8,v11,v23,v36,v64,v123,v129],[v8,v11,v23,v36,v64,v129,v206],[v8,v11,v23,v36,v70,v98,v129],[v8,v11,v23,v36,v70,v99,v142],[v8,v11,v23,v36,v73,v99,v129],[v8,v11,v23,v36,v75,v86,v129],[v8,v11,v23,v36,v77,v99,v129],[v8,v11,v23,v36,v77,v129,v181]]
noncomputable def t7_61 : BankTree := .fork [v8,v11,v23,v36,v64,v123,v129] t7_62 t7_63
noncomputable def t7_57 : BankTree := .fork [v8,v11,v23,v24,v36,v57,v83,v129] t7_58 t7_61
noncomputable def t7_49 : BankTree := .fork [v8,v11,v19,v50,v64,v95,v129] t7_50 t7_57
noncomputable def t7_33 : BankTree := .fork [v8,v11,v13,v70,v86,v142,v168] t7_34 t7_49
noncomputable def t7_1 : BankTree := .fork [v8,v11,v13,v19,v57,v83,v142,v201] t7_2 t7_33
noncomputable def t7_69 : BankTree := .block [[v8,v11,v23,v50,v64,v111,v129],[v8,v11,v23,v50,v70,v99,v129],[v8,v11,v23,v64,v111,v129,v168],[v8,v11,v23,v70,v99,v129,v168],[v8,v11,v24,v36,v57,v86,v142],[v8,v11,v24,v50,v57,v86,v129],[v8,v11,v26,v50,v57,v99,v129]]
noncomputable def t7_70 : BankTree := .block [[v8,v11,v36,v57,v64,v111,v142],[v8,v11,v36,v57,v70,v99,v142],[v8,v11,v36,v57,v99,v123,v142],[v8,v11,v36,v64,v70,v86,v142],[v8,v11,v36,v64,v77,v86,v142],[v8,v11,v36,v64,v86,v111,v142],[v8,v11,v36,v64,v111,v129,v142]]
noncomputable def t7_68 : BankTree := .fork [v8,v11,v36,v57,v64,v111,v142] t7_69 t7_70
noncomputable def t7_72 : BankTree := .block [[v8,v11,v36,v64,v111,v142],[v8,v11,v36,v70,v99,v129,v142],[v8,v11,v36,v70,v99,v142],[v8,v11,v50,v64,v77,v86,v129],[v8,v13,v18,v23,v36,v57,v94,v129],[v8,v13,v19,v23,v57,v94,v168],[v8,v13,v19,v36,v57,v94,v142]]
noncomputable def t7_73 : BankTree := .block [[v8,v13,v19,v36,v62,v95,v142],[v8,v13,v19,v50,v57,v94,v129],[v8,v13,v20,v23,v36,v57,v83,v129],[v8,v13,v20,v36,v57,v86,v142],[v8,v13,v20,v50,v57,v86,v129],[v8,v13,v21,v23,v36,v57,v83,v129],[v8,v13,v21,v23,v36,v57,v83,v142]]
noncomputable def t7_71 : BankTree := .fork [v8,v13,v19,v36,v62,v95,v142] t7_72 t7_73
noncomputable def t7_67 : BankTree := .fork [v8,v11,v36,v64,v111,v142] t7_68 t7_71
noncomputable def t7_76 : BankTree := .block [[v8,v13,v21,v23,v36,v57,v87,v129],[v8,v13,v21,v23,v36,v64,v83,v129],[v8,v13,v21,v23,v36,v129,v159],[v8,v13,v21,v23,v56,v86,v129,v168],[v8,v13,v21,v23,v57,v83,v168],[v8,v13,v21,v36,v57,v83,v129,v142],[v8,v13,v21,v36,v57,v83,v142]]
noncomputable def t7_77 : BankTree := .block [[v8,v13,v21,v36,v57,v95,v142],[v8,v13,v21,v36,v57,v99,v142],[v8,v13,v21,v36,v62,v86,v142],[v8,v13,v21,v36,v64,v86,v142],[v8,v13,v21,v50,v57,v83,v129],[v8,v13,v21,v50,v57,v95,v129],[v8,v13,v21,v50,v64,v86,v129]]
noncomputable def t7_75 : BankTree := .fork [v8,v13,v21,v36,v57,v95,v142] t7_76 t7_77
noncomputable def t7_79 : BankTree := .block [[v8,v13,v21,v57,v86,v129,v201],[v8,v13,v21,v57,v86,v142,v168],[v8,v13,v21,v57,v86,v142,v201],[v8,v13,v23,v36,v57,v117,v129],[v8,v13,v23,v36,v62,v118,v129],[v8,v13,v23,v36,v70,v94,v129],[v8,v13,v23,v36,v73,v95,v129]]
noncomputable def t7_80 : BankTree := .block [[v8,v13,v23,v36,v73,v118,v129],[v8,v19,v23,v36,v64,v94,v129],[v8,v20,v23,v36,v64,v86,v129],[v8,v21,v23,v36,v57,v98,v129],[v8,v21,v23,v36,v62,v99,v129],[v8,v21,v23,v36,v64,v95,v129],[v8,v21,v23,v36,v64,v99,v129],[v9,v11,v13,v19,v36,v57,v86,v142]]
noncomputable def t7_78 : BankTree := .fork [v8,v13,v23,v36,v73,v118,v129] t7_79 t7_80
noncomputable def t7_74 : BankTree := .fork [v8,v13,v21,v57,v86,v129,v201] t7_75 t7_78
noncomputable def t7_66 : BankTree := .fork [v8,v13,v21,v23,v36,v57,v87,v129] t7_67 t7_74
noncomputable def t7_84 : BankTree := .block [[v10,v11,v13,v19,v36,v57,v86,v142],[v10,v11,v13,v19,v50,v57,v86,v129],[v10,v11,v13,v23,v36,v57,v111,v129],[v10,v11,v13,v23,v36,v70,v86,v129],[v10,v11,v19,v23,v36,v57,v99,v129],[v10,v11,v19,v23,v36,v64,v86,v129],[v10,v11,v23,v26,v36,v57,v86,v129]]
noncomputable def t7_85 : BankTree := .block [[v10,v13,v19,v23,v36,v62,v86,v129],[v10,v13,v21,v23,v36,v57,v86,v129],[v10,v17,v19,v23,v36,v57,v86,v129],[v11,v12,v15,v19,v36,v57,v86,v142],[v11,v12,v19,v23,v36,v57,v104,v129],[v11,v13,v15,v19,v23,v57,v83,v168],[v11,v13,v15,v19,v36,v57,v83,v142]]
noncomputable def t7_83 : BankTree := .fork [v10,v13,v19,v23,v36,v62,v86,v129] t7_84 t7_85
noncomputable def t7_87 : BankTree := .block [[v11,v13,v15,v19,v36,v62,v86,v142],[v11,v13,v15,v19,v50,v57,v83,v129],[v11,v13,v15,v19,v50,v62,v86,v129],[v11,v13,v15,v19,v57,v86,v129,v201],[v11,v13,v15,v21,v36,v57,v86,v142],[v11,v13,v15,v21,v50,v57,v86,v129],[v11,v13,v15,v23,v36,v70,v83,v129]]
noncomputable def t7_88 : BankTree := .block [[v11,v13,v15,v36,v57,v111,v142],[v11,v13,v15,v36,v70,v86,v142],[v11,v13,v15,v50,v70,v86,v129],[v11,v13,v18,v23,v36,v57,v91,v129],[v11,v13,v18,v23,v36,v59,v83,v129],[v11,v13,v18,v27,v36,v57,v86,v129],[v11,v13,v18,v28,v36,v57,v83,v129],[v11,v13,v18,v28,v36,v57,v86,v142]]
noncomputable def t7_86 : BankTree := .fork [v11,v13,v15,v36,v57,v111,v142] t7_87 t7_88
noncomputable def t7_82 : BankTree := .fork [v11,v13,v15,v19,v36,v62,v86,v142] t7_83 t7_86
noncomputable def t7_91 : BankTree := .block [[v11,v13,v18,v28,v50,v57,v86,v129],[v11,v13,v18,v28,v57,v129,v148],[v11,v13,v18,v36,v57,v86,v91,v142],[v11,v13,v18,v36,v57,v86,v132,v142],[v11,v13,v18,v36,v57,v86,v142,v144],[v11,v13,v18,v36,v57,v91,v129,v142],[v11,v13,v18,v50,v57,v91,v129]]
noncomputable def t7_92 : BankTree := .block [[v11,v13,v19,v23,v34,v39,v129,v163],[v11,v13,v19,v23,v36,v57,v83,v131],[v11,v13,v19,v23,v36,v57,v88,v129],[v11,v13,v19,v23,v36,v58,v83,v129],[v11,v13,v19,v23,v36,v59,v83,v129],[v11,v13,v19,v23,v36,v66,v83,v129],[v11,v13,v19,v23,v37,v57,v83,v129]]
noncomputable def t7_90 : BankTree := .fork [v11,v13,v19,v23,v34,v39,v129,v163] t7_91 t7_92
noncomputable def t7_94 : BankTree := .block [[v11,v13,v19,v23,v56,v86,v129,v175],[v11,v13,v19,v23,v57,v83,v91,v168],[v11,v13,v19,v23,v57,v83,v132,v168],[v11,v13,v19,v23,v57,v83,v168,v175],[v11,v13,v19,v23,v57,v89,v168],[v11,v13,v19,v23,v57,v95,v132,v168],[v11,v13,v19,v23,v59,v83,v168]]
noncomputable def t7_95 : BankTree := .block [[v11,v13,v19,v27,v36,v57,v83,v129],[v11,v13,v19,v28,v36,v57,v83,v129],[v11,v13,v19,v28,v56,v86,v129,v168],[v11,v13,v19,v28,v57,v83,v168],[v11,v13,v19,v34,v39,v57,v86,v142],[v11,v13,v19,v34,v54,v57,v86,v129],[v11,v13,v19,v36,v39,v57,v83,v142],[v11,v13,v19,v36,v57,v83,v91,v142]]
noncomputable def t7_93 : BankTree := .fork [v11,v13,v19,v27,v36,v57,v83,v129] t7_94 t7_95
noncomputable def t7_89 : BankTree := .fork [v11,v13,v19,v23,v56,v86,v129,v175] t7_90 t7_93
noncomputable def t7_81 : BankTree := .fork [v11,v13,v18,v28,v50,v57,v86,v129] t7_82 t7_89
noncomputable def t7_65 : BankTree := .fork [v10,v11,v13,v19,v36,v57,v86,v142] t7_66 t7_81
noncomputable def t7_100 : BankTree := .block [[v11,v13,v19,v36,v57,v83,v129,v144],[v11,v13,v19,v36,v57,v83,v132,v142],[v11,v13,v19,v36,v57,v83,v142,v144],[v11,v13,v19,v36,v57,v86,v143],[v11,v13,v19,v36,v58,v86,v142],[v11,v13,v19,v37,v57,v86,v142],[v11,v13,v19,v50,v57,v86,v131]]
noncomputable def t7_101 : BankTree := .block [[v11,v13,v19,v50,v57,v104,v129],[v11,v13,v19,v50,v64,v91,v129],[v11,v13,v19,v52,v57,v86,v129],[v11,v13,v19,v57,v86,v132,v201],[v11,v13,v19,v57,v86,v144,v168],[v11,v13,v19,v57,v86,v144,v201],[v11,v13,v19,v57,v91,v129,v201]]
noncomputable def t7_99 : BankTree := .fork [v11,v13,v19,v50,v57,v104,v129] t7_100 t7_101
noncomputable def t7_103 : BankTree := .block [[v11,v13,v21,v50,v57,v91,v129],[v11,v13,v22,v36,v57,v91,v129],[v11,v13,v22,v36,v59,v86,v129],[v11,v13,v23,v26,v36,v59,v83,v129],[v11,v13,v23,v34,v39,v70,v86,v129],[v11,v13,v23,v36,v70,v83,v91,v129],[v11,v13,v23,v36,v70,v104,v129]]
noncomputable def t7_104 : BankTree := .block [[v11,v13,v23,v36,v77,v91,v129],[v11,v13,v23,v37,v70,v86,v129],[v11,v13,v23,v70,v86,v132,v168],[v11,v13,v23,v70,v91,v129,v168],[v11,v13,v26,v50,v57,v91,v129],[v11,v13,v27,v36,v70,v86,v129],[v11,v13,v28,v36,v57,v111,v142]]
noncomputable def t7_102 : BankTree := .fork [v11,v13,v23,v36,v77,v91,v129] t7_103 t7_104
noncomputable def t7_98 : BankTree := .fork [v11,v13,v21,v50,v57,v91,v129] t7_99 t7_102
noncomputable def t7_107 : BankTree := .block [[v11,v13,v36,v39,v57,v111,v142],[v11,v13,v36,v39,v70,v86,v142],[v11,v13,v36,v57,v59,v111,v142],[v11,v13,v36,v57,v91,v111,v142],[v11,v13,v36,v57,v111,v132,v142],[v11,v13,v36,v57,v111,v142,v144],[v11,v13,v36,v59,v70,v86,v142]]
noncomputable def t7_108 : BankTree := .block [[v11,v13,v36,v70,v86,v132,v142],[v11,v13,v36,v70,v86,v142,v144],[v11,v13,v36,v70,v91,v129,v142],[v11,v13,v50,v57,v70,v91,v129],[v11,v13,v50,v70,v86,v129,v132],[v11,v13,v50,v70,v91,v129],[v11,v14,v19,v23,v36,v57,v83,v129]]
noncomputable def t7_106 : BankTree := .fork [v11,v13,v36,v70,v86,v132,v142] t7_107 t7_108
noncomputable def t7_110 : BankTree := .block [[v11,v14,v19,v36,v57,v86,v142],[v11,v14,v19,v50,v57,v86,v129],[v11,v14,v23,v36,v70,v86,v129],[v11,v15,v17,v19,v36,v57,v86,v142],[v11,v15,v17,v19,v50,v57,v86,v129],[v11,v15,v19,v23,v36,v64,v83,v129],[v11,v15,v19,v36,v57,v99,v142]]
noncomputable def t7_111 : BankTree := .block [[v11,v15,v19,v36,v64,v86,v142],[v11,v15,v19,v50,v64,v86,v129],[v11,v15,v22,v36,v57,v86,v129],[v11,v15,v23,v26,v36,v57,v83,v129],[v11,v15,v23,v26,v57,v86,v129,v168],[v11,v15,v23,v26,v57,v129,v148],[v11,v15,v23,v36,v57,v123,v129],[v11,v15,v23,v36,v64,v111,v129]]
noncomputable def t7_109 : BankTree := .fork [v11,v15,v19,v36,v64,v86,v142] t7_110 t7_111
noncomputable def t7_105 : BankTree := .fork [v11,v14,v19,v36,v57,v86,v142] t7_106 t7_109
noncomputable def t7_97 : BankTree := .fork [v11,v13,v36,v39,v57,v111,v142] t7_98 t7_105
noncomputable def t7_115 : BankTree := .block [[v11,v15,v23,v36,v70,v99,v129],[v11,v15,v23,v36,v77,v86,v129],[v11,v15,v26,v36,v57,v86,v142],[v11,v15,v26,v50,v57,v86,v129],[v11,v18,v23,v36,v59,v99,v129],[v11,v18,v23,v36,v64,v91,v129],[v11,v19,v23,v34,v39,v64,v86,v129]]
noncomputable def t7_116 : BankTree := .block [[v11,v19,v23,v36,v57,v102,v129],[v11,v19,v23,v36,v64,v66,v83,v129],[v11,v19,v23,v36,v64,v83,v91,v129],[v11,v19,v23,v36,v64,v86,v131],[v11,v19,v23,v36,v64,v95,v129,v132],[v11,v19,v23,v36,v64,v104,v129],[v11,v19,v23,v36,v64,v129,v186]]
noncomputable def t7_114 : BankTree := .fork [v11,v19,v23,v36,v57,v102,v129] t7_115 t7_116
noncomputable def t7_118 : BankTree := .block [[v11,v19,v23,v36,v65,v86,v129],[v11,v19,v23,v36,v66,v129,v181],[v11,v19,v23,v37,v64,v86,v129],[v11,v19,v23,v50,v64,v91,v129],[v11,v19,v23,v64,v86,v132,v168],[v11,v19,v23,v64,v91,v129,v168],[v11,v19,v27,v36,v64,v86,v129]]
noncomputable def t7_119 : BankTree := .block [[v11,v19,v28,v36,v64,v86,v142],[v11,v19,v36,v39,v57,v99,v142],[v11,v19,v36,v39,v64,v86,v142],[v11,v19,v36,v57,v59,v99,v142],[v11,v19,v36,v57,v99,v104,v142],[v11,v19,v36,v57,v99,v142,v144],[v11,v19,v36,v59,v64,v86,v142],[v11,v19,v36,v64,v66,v86,v142]]
noncomputable def t7_117 : BankTree := .fork [v11,v19,v28,v36,v64,v86,v142] t7_118 t7_119
noncomputable def t7_113 : BankTree := .fork [v11,v19,v23,v36,v65,v86,v129] t7_114 t7_117
noncomputable def t7_122 : BankTree := .block [[v11,v19,v36,v64,v86,v132,v142],[v11,v19,v36,v64,v86,v142,v144],[v11,v19,v36,v64,v91,v129,v142],[v11,v19,v50,v64,v66,v86,v129],[v11,v19,v50,v64,v86,v129,v132],[v11,v19,v50,v64,v91,v129],[v11,v23,v26,v36,v57,v104,v129]]
noncomputable def t7_123 : BankTree := .block [[v11,v23,v26,v36,v66,v86,v129],[v11,v23,v28,v36,v64,v111,v129],[v11,v23,v36,v39,v64,v111,v129],[v11,v23,v36,v39,v70,v99,v129],[v11,v23,v36,v64,v66,v111,v129],[v11,v23,v36,v64,v111,v129,v132],[v11,v23,v36,v66,v77,v86,v129]]
noncomputable def t7_121 : BankTree := .fork [v11,v23,v26,v36,v66,v86,v129] t7_122 t7_123
noncomputable def t7_125 : BankTree := .block [[v11,v23,v36,v70,v99,v129,v132],[v13,v15,v21,v23,v36,v57,v83,v129],[v13,v15,v21,v36,v57,v86,v142],[v13,v15,v21,v50,v57,v86,v129],[v13,v21,v23,v37,v57,v86,v129],[v13,v21,v23,v57,v86,v132,v168],[v13,v21,v28,v36,v57,v83,v129]]
noncomputable def t7_126 : BankTree := .block [[v13,v21,v28,v57,v86,v129,v168],[v13,v21,v36,v54,v57,v86,v129],[v13,v21,v36,v57,v86,v129,v144],[v13,v21,v36,v57,v86,v132,v142],[v13,v21,v50,v57,v86,v129,v132],[v14,v21,v23,v36,v57,v86,v129],[v15,v21,v23,v36,v57,v99,v129],[v15,v21,v23,v36,v64,v86,v129]]
noncomputable def t7_124 : BankTree := .fork [v13,v21,v28,v57,v86,v129,v168] t7_125 t7_126
noncomputable def t7_120 : BankTree := .fork [v11,v23,v36,v70,v99,v129,v132] t7_121 t7_124
noncomputable def t7_112 : BankTree := .fork [v11,v19,v36,v64,v86,v132,v142] t7_113 t7_120
noncomputable def t7_96 : BankTree := .fork [v11,v15,v23,v36,v70,v99,v129] t7_97 t7_112
noncomputable def t7_64 : BankTree := .fork [v11,v13,v19,v36,v57,v83,v129,v144] t7_65 t7_96
noncomputable def t7_0 : BankTree := .fork [v8,v11,v23,v50,v64,v111,v129] t7_1 t7_64
noncomputable def t8_6 : BankTree := .block [[v3,v8,v11,v13,v19,v36,v57,v86,v142],[v3,v8,v11,v13,v19,v50,v57,v86,v129],[v3,v8,v11,v13,v23,v36,v70,v86,v129],[v3,v8,v11,v19,v23,v36,v57,v99,v129],[v3,v8,v11,v19,v23,v36,v64,v86,v129],[v3,v8,v13,v19,v23,v36,v57,v86,v135],[v3,v11,v13,v19,v23,v36,v57,v91,v129],[v4,v8,v11,v13,v19,v36,v57,v86,v142]]
noncomputable def t8_7 : BankTree := .block [[v4,v8,v11,v13,v19,v50,v57,v86,v129],[v4,v8,v11,v13,v23,v36,v57,v111,v129],[v4,v8,v11,v13,v23,v36,v70,v86,v129],[v4,v8,v11,v19,v23,v36,v64,v86,v129],[v4,v8,v13,v21,v23,v36,v57,v86,v129],[v5,v8,v11,v13,v19,v36,v57,v86,v142],[v5,v8,v11,v13,v19,v50,v57,v86,v129],[v5,v8,v11,v13,v23,v36,v57,v111,v129],[v5,v8,v11,v13,v23,v36,v70,v86,v129]]
noncomputable def t8_5 : BankTree := .fork [v4,v8,v11,v13,v19,v50,v57,v86,v129] t8_6 t8_7
noncomputable def t8_9 : BankTree := .block [[v5,v8,v11,v19,v23,v36,v57,v99,v129],[v5,v8,v11,v19,v23,v36,v64,v86,v129],[v5,v8,v11,v23,v26,v36,v57,v86,v129],[v5,v8,v13,v21,v23,v36,v57,v86,v129],[v5,v8,v17,v19,v23,v36,v57,v86,v129],[v5,v11,v13,v19,v23,v36,v57,v91,v129],[v5,v11,v13,v19,v28,v36,v57,v86,v129],[v6,v8,v11,v13,v19,v36,v57,v86,v142],[v6,v8,v11,v13,v19,v50,v57,v86,v129]]
noncomputable def t8_10 : BankTree := .block [[v6,v8,v11,v13,v23,v36,v70,v86,v129],[v6,v8,v11,v19,v23,v36,v64,v86,v129],[v6,v8,v13,v21,v23,v36,v57,v86,v129],[v6,v11,v13,v18,v23,v36,v57,v86,v129],[v6,v11,v13,v19,v23,v36,v57,v83,v129],[v6,v11,v13,v19,v23,v36,v57,v86,v129],[v6,v11,v13,v19,v23,v36,v57,v86,v142],[v6,v11,v13,v19,v23,v36,v57,v91,v129],[v6,v11,v13,v19,v23,v36,v57,v95,v129]]
noncomputable def t8_8 : BankTree := .fork [v6,v8,v11,v13,v23,v36,v70,v86,v129] t8_9 t8_10
noncomputable def t8_4 : BankTree := .fork [v5,v8,v11,v19,v23,v36,v57,v99,v129] t8_5 t8_8
noncomputable def t8_13 : BankTree := .block [[v6,v11,v13,v19,v23,v36,v57,v99,v129],[v6,v11,v13,v19,v23,v36,v57,v111,v129],[v6,v11,v13,v19,v23,v36,v57,v129,v148],[v6,v11,v13,v19,v23,v36,v57,v129,v163],[v6,v11,v13,v19,v23,v36,v62,v86,v129],[v6,v11,v13,v19,v23,v36,v64,v86,v129],[v6,v11,v13,v19,v23,v36,v70,v86,v129],[v6,v11,v13,v19,v23,v50,v57,v86,v129]]
noncomputable def t8_14 : BankTree := .block [[v6,v11,v13,v19,v23,v57,v86,v129,v148],[v6,v11,v13,v19,v23,v57,v86,v129,v168],[v6,v11,v13,v19,v23,v57,v129,v148],[v6,v11,v13,v19,v36,v50,v57,v86,v129],[v6,v11,v13,v19,v36,v57,v86,v129,v142],[v6,v11,v13,v19,v36,v57,v86,v142],[v6,v11,v13,v19,v50,v57,v86,v129],[v6,v11,v13,v21,v23,v36,v57,v86,v129],[v6,v11,v13,v23,v26,v36,v57,v86,v129]]
noncomputable def t8_12 : BankTree := .fork [v6,v11,v13,v19,v23,v57,v86,v129,v148] t8_13 t8_14
noncomputable def t8_16 : BankTree := .block [[v6,v11,v13,v23,v36,v57,v70,v86,v129],[v6,v11,v13,v23,v36,v57,v86,v111,v129],[v6,v11,v13,v23,v36,v57,v111,v129],[v6,v11,v13,v23,v36,v70,v86,v129],[v6,v11,v19,v23,v36,v57,v64,v86,v129],[v6,v11,v19,v23,v36,v57,v86,v99,v129],[v6,v11,v19,v23,v36,v57,v99,v129],[v6,v11,v19,v23,v36,v64,v86,v129],[v6,v13,v19,v21,v23,v36,v57,v86,v129]]
noncomputable def t8_17 : BankTree := .block [[v6,v13,v21,v23,v36,v57,v86,v129],[v8,v11,v12,v13,v18,v36,v57,v86,v129],[v8,v11,v12,v13,v19,v36,v57,v86,v142],[v8,v11,v12,v13,v19,v50,v57,v86,v129],[v8,v11,v12,v13,v23,v36,v57,v111,v129],[v8,v11,v12,v13,v23,v36,v70,v86,v129],[v8,v11,v12,v19,v23,v36,v57,v99,v129],[v8,v11,v12,v19,v23,v36,v64,v86,v129],[v8,v11,v13,v17,v19,v36,v57,v86,v142]]
noncomputable def t8_15 : BankTree := .fork [v6,v13,v21,v23,v36,v57,v86,v129] t8_16 t8_17
noncomputable def t8_11 : BankTree := .fork [v6,v11,v13,v23,v36,v57,v70,v86,v129] t8_12 t8_15
noncomputable def t8_3 : BankTree := .fork [v6,v11,v13,v19,v23,v36,v57,v99,v129] t8_4 t8_11
noncomputable def t8_21 : BankTree := .block [[v8,v11,v13,v17,v19,v50,v57,v86,v129],[v8,v11,v13,v17,v23,v36,v70,v86,v129],[v8,v11,v13,v18,v19,v36,v57,v86,v142],[v8,v11,v13,v18,v19,v50,v57,v86,v129],[v8,v11,v13,v18,v23,v36,v57,v83,v129],[v8,v11,v13,v18,v23,v36,v57,v86,v129],[v8,v11,v13,v18,v23,v36,v57,v86,v142],[v8,v11,v13,v18,v23,v36,v57,v95,v129]]
noncomputable def t8_22 : BankTree := .block [[v8,v11,v13,v18,v23,v36,v57,v99,v129],[v8,v11,v13,v18,v23,v36,v57,v111,v129],[v8,v11,v13,v18,v23,v36,v57,v129,v148],[v8,v11,v13,v18,v23,v36,v57,v129,v163],[v8,v11,v13,v18,v23,v36,v62,v86,v129],[v8,v11,v13,v18,v23,v36,v64,v86,v129],[v8,v11,v13,v18,v23,v36,v70,v86,v129],[v8,v11,v13,v18,v23,v50,v57,v86,v129],[v8,v11,v13,v18,v23,v57,v86,v129,v168]]
noncomputable def t8_20 : BankTree := .fork [v8,v11,v13,v18,v23,v36,v57,v99,v129] t8_21 t8_22
noncomputable def t8_24 : BankTree := .block [[v8,v11,v13,v18,v23,v57,v129,v148],[v8,v11,v13,v18,v31,v36,v57,v86,v129],[v8,v11,v13,v18,v36,v50,v57,v86,v129],[v8,v11,v13,v18,v36,v57,v86,v129,v142],[v8,v11,v13,v18,v36,v57,v86,v142],[v8,v11,v13,v18,v50,v57,v86,v129],[v8,v11,v13,v19,v23,v34,v36,v129,v163],[v8,v11,v13,v19,v23,v34,v57,v129,v148],[v8,v11,v13,v19,v23,v36,v57,v83,v129]]
noncomputable def t8_25 : BankTree := .block [[v8,v11,v13,v19,v23,v36,v57,v83,v142],[v8,v11,v13,v19,v23,v36,v57,v83,v168],[v8,v11,v13,v19,v23,v36,v57,v95,v142],[v8,v11,v13,v19,v23,v36,v57,v99,v142],[v8,v11,v13,v19,v23,v36,v57,v106,v129],[v8,v11,v13,v19,v23,v36,v57,v129,v153],[v8,v11,v13,v19,v23,v36,v57,v129,v178],[v8,v11,v13,v19,v23,v36,v57,v129,v181],[v8,v11,v13,v19,v23,v36,v57,v142,v163]]
noncomputable def t8_23 : BankTree := .fork [v8,v11,v13,v19,v23,v36,v57,v83,v142] t8_24 t8_25
noncomputable def t8_19 : BankTree := .fork [v8,v11,v13,v18,v23,v57,v129,v148] t8_20 t8_23
noncomputable def t8_28 : BankTree := .block [[v8,v11,v13,v19,v23,v36,v59,v83,v129],[v8,v11,v13,v19,v23,v36,v62,v83,v129],[v8,v11,v13,v19,v23,v36,v62,v86,v142],[v8,v11,v13,v19,v23,v36,v62,v99,v129],[v8,v11,v13,v19,v23,v36,v64,v83,v129],[v8,v11,v13,v19,v23,v36,v64,v86,v142],[v8,v11,v13,v19,v23,v36,v64,v95,v129],[v8,v11,v13,v19,v23,v36,v64,v99,v129]]
noncomputable def t8_29 : BankTree := .block [[v8,v11,v13,v19,v23,v36,v64,v129,v148],[v8,v11,v13,v19,v23,v36,v64,v129,v163],[v8,v11,v13,v19,v23,v36,v67,v86,v129],[v8,v11,v13,v19,v23,v36,v70,v83,v129],[v8,v11,v13,v19,v23,v36,v77,v86,v129],[v8,v11,v13,v19,v23,v36,v129,v163,v165],[v8,v11,v13,v19,v23,v50,v57,v83,v129],[v8,v11,v13,v19,v23,v50,v57,v95,v129],[v8,v11,v13,v19,v23,v50,v57,v99,v129]]
noncomputable def t8_27 : BankTree := .fork [v8,v11,v13,v19,v23,v36,v64,v129,v148] t8_28 t8_29
noncomputable def t8_31 : BankTree := .block [[v8,v11,v13,v19,v23,v50,v57,v129,v163],[v8,v11,v13,v19,v23,v50,v62,v86,v129],[v8,v11,v13,v19,v23,v50,v64,v86,v129],[v8,v11,v13,v19,v23,v57,v83,v86,v168],[v8,v11,v13,v19,v23,v57,v83,v129,v168],[v8,v11,v13,v19,v23,v57,v83,v168],[v8,v11,v13,v19,v23,v57,v86,v129,v201],[v8,v11,v13,v19,v23,v57,v86,v132,v168],[v8,v11,v13,v19,v23,v57,v86,v135,v168]]
noncomputable def t8_32 : BankTree := .block [[v8,v11,v13,v19,v23,v57,v86,v137,v168],[v8,v11,v13,v19,v23,v57,v86,v140,v168],[v8,v11,v13,v19,v23,v57,v86,v142,v168],[v8,v11,v13,v19,v23,v57,v86,v165,v168],[v8,v11,v13,v19,v23,v57,v95,v129,v168],[v8,v11,v13,v19,v23,v57,v99,v129,v168],[v8,v11,v13,v19,v23,v57,v129,v163,v168],[v8,v11,v13,v19,v23,v62,v86,v129,v168],[v8,v11,v13,v19,v23,v62,v129,v148]]
noncomputable def t8_30 : BankTree := .fork [v8,v11,v13,v19,v23,v57,v86,v137,v168] t8_31 t8_32
noncomputable def t8_26 : BankTree := .fork [v8,v11,v13,v19,v23,v50,v57,v129,v163] t8_27 t8_30
noncomputable def t8_18 : BankTree := .fork [v8,v11,v13,v19,v23,v36,v59,v83,v129] t8_19 t8_26
noncomputable def t8_2 : BankTree := .fork [v8,v11,v13,v17,v19,v50,v57,v86,v129] t8_3 t8_18
noncomputable def t8_37 : BankTree := .block [[v8,v11,v13,v19,v23,v64,v86,v129,v168],[v8,v11,v13,v19,v23,v70,v86,v129,v168],[v8,v11,v13,v19,v28,v36,v57,v83,v129],[v8,v11,v13,v19,v31,v36,v57,v86,v142],[v8,v11,v13,v19,v31,v50,v57,v86,v129],[v8,v11,v13,v19,v33,v36,v57,v86,v142],[v8,v11,v13,v19,v33,v50,v57,v86,v129],[v8,v11,v13,v19,v34,v36,v57,v86,v142]]
noncomputable def t8_38 : BankTree := .block [[v8,v11,v13,v19,v34,v50,v57,v86,v129],[v8,v11,v13,v19,v36,v42,v57,v86,v142],[v8,v11,v13,v19,v36,v44,v57,v86,v142],[v8,v11,v13,v19,v36,v50,v57,v83,v129],[v8,v11,v13,v19,v36,v50,v64,v86,v129],[v8,v11,v13,v19,v36,v57,v62,v86,v142],[v8,v11,v13,v19,v36,v57,v64,v86,v142],[v8,v11,v13,v19,v36,v57,v83,v86,v142],[v8,v11,v13,v19,v36,v57,v83,v129,v142]]
noncomputable def t8_36 : BankTree := .fork [v8,v11,v13,v19,v34,v50,v57,v86,v129] t8_37 t8_38
noncomputable def t8_40 : BankTree := .block [[v8,v11,v13,v19,v36,v57,v83,v142],[v8,v11,v13,v19,v36,v57,v86,v95,v142],[v8,v11,v13,v19,v36,v57,v86,v129,v201],[v8,v11,v13,v19,v36,v57,v86,v135,v142],[v8,v11,v13,v19,v36,v57,v86,v137,v142],[v8,v11,v13,v19,v36,v57,v86,v142,v165],[v8,v11,v13,v19,v36,v57,v86,v142,v168],[v8,v11,v13,v19,v36,v57,v95,v129,v142],[v8,v11,v13,v19,v36,v57,v95,v142]]
noncomputable def t8_41 : BankTree := .block [[v8,v11,v13,v19,v36,v57,v99,v129,v142],[v8,v11,v13,v19,v36,v57,v99,v142],[v8,v11,v13,v19,v36,v57,v111,v142],[v8,v11,v13,v19,v36,v57,v129,v142,v163],[v8,v11,v13,v19,v36,v57,v142,v163],[v8,v11,v13,v19,v36,v62,v86,v129,v142],[v8,v11,v13,v19,v36,v62,v86,v142],[v8,v11,v13,v19,v36,v64,v86,v129,v142],[v8,v11,v13,v19,v36,v64,v86,v142]]
noncomputable def t8_39 : BankTree := .fork [v8,v11,v13,v19,v36,v57,v99,v129,v142] t8_40 t8_41
noncomputable def t8_35 : BankTree := .fork [v8,v11,v13,v19,v36,v57,v83,v142] t8_36 t8_39
noncomputable def t8_44 : BankTree := .block [[v8,v11,v13,v19,v36,v70,v86,v142],[v8,v11,v13,v19,v50,v57,v64,v86,v129],[v8,v11,v13,v19,v50,v57,v83,v86,v129],[v8,v11,v13,v19,v50,v57,v83,v129],[v8,v11,v13,v19,v50,v57,v86,v129,v135],[v8,v11,v13,v19,v50,v57,v86,v129,v137],[v8,v11,v13,v19,v50,v57,v86,v129,v140],[v8,v11,v13,v19,v50,v57,v86,v129,v142]]
noncomputable def t8_45 : BankTree := .block [[v8,v11,v13,v19,v50,v57,v86,v129,v168],[v8,v11,v13,v19,v50,v57,v86,v142],[v8,v11,v13,v19,v50,v57,v91,v129],[v8,v11,v13,v19,v50,v57,v95,v129],[v8,v11,v13,v19,v50,v57,v99,v129],[v8,v11,v13,v19,v50,v57,v111,v129],[v8,v11,v13,v19,v50,v57,v129,v148],[v8,v11,v13,v19,v50,v57,v129,v163],[v8,v11,v13,v19,v50,v62,v86,v129]]
noncomputable def t8_43 : BankTree := .fork [v8,v11,v13,v19,v50,v57,v86,v129,v168] t8_44 t8_45
noncomputable def t8_47 : BankTree := .block [[v8,v11,v13,v19,v50,v64,v86,v129],[v8,v11,v13,v19,v50,v70,v86,v129],[v8,v11,v13,v19,v57,v86,v129,v142,v168],[v8,v11,v13,v19,v57,v86,v129,v201],[v8,v11,v13,v19,v57,v86,v142,v148],[v8,v11,v13,v19,v57,v86,v142,v168],[v8,v11,v13,v19,v57,v129,v142,v148],[v8,v11,v13,v21,v23,v36,v57,v83,v129],[v8,v11,v13,v21,v23,v36,v57,v86,v142]]
noncomputable def t8_48 : BankTree := .block [[v8,v11,v13,v21,v23,v36,v57,v99,v129],[v8,v11,v13,v21,v23,v36,v57,v129,v148],[v8,v11,v13,v21,v23,v36,v57,v129,v163],[v8,v11,v13,v21,v23,v36,v64,v86,v129],[v8,v11,v13,v21,v23,v50,v57,v86,v129],[v8,v11,v13,v21,v23,v57,v86,v129,v168],[v8,v11,v13,v21,v23,v57,v129,v148],[v8,v11,v13,v21,v36,v50,v57,v86,v129],[v8,v11,v13,v21,v36,v57,v86,v129,v142]]
noncomputable def t8_46 : BankTree := .fork [v8,v11,v13,v21,v23,v36,v57,v99,v129] t8_47 t8_48
noncomputable def t8_42 : BankTree := .fork [v8,v11,v13,v19,v50,v64,v86,v129] t8_43 t8_46
noncomputable def t8_34 : BankTree := .fork [v8,v11,v13,v19,v36,v70,v86,v142] t8_35 t8_42
noncomputable def t8_52 : BankTree := .block [[v8,v11,v13,v21,v36,v57,v86,v142],[v8,v11,v13,v21,v50,v57,v86,v129],[v8,v11,v13,v23,v26,v36,v57,v83,v129],[v8,v11,v13,v23,v26,v36,v57,v86,v142],[v8,v11,v13,v23,v26,v36,v57,v99,v129],[v8,v11,v13,v23,v26,v36,v57,v129,v148],[v8,v11,v13,v23,v26,v36,v57,v129,v163],[v8,v11,v13,v23,v26,v36,v62,v86,v129]]
noncomputable def t8_53 : BankTree := .block [[v8,v11,v13,v23,v26,v36,v64,v86,v129],[v8,v11,v13,v23,v26,v36,v70,v86,v129],[v8,v11,v13,v23,v26,v50,v57,v86,v129],[v8,v11,v13,v23,v26,v57,v86,v129,v168],[v8,v11,v13,v23,v26,v57,v129,v148],[v8,v11,v13,v23,v31,v36,v70,v86,v129],[v8,v11,v13,v23,v32,v36,v57,v86,v129],[v8,v11,v13,v23,v33,v36,v70,v86,v129],[v8,v11,v13,v23,v34,v36,v57,v111,v129]]
noncomputable def t8_51 : BankTree := .fork [v8,v11,v13,v23,v26,v36,v64,v86,v129] t8_52 t8_53
noncomputable def t8_55 : BankTree := .block [[v8,v11,v13,v23,v34,v36,v70,v86,v129],[v8,v11,v13,v23,v36,v57,v70,v83,v129],[v8,v11,v13,v23,v36,v57,v70,v99,v129],[v8,v11,v13,v23,v36,v57,v73,v86,v129],[v8,v11,v13,v23,v36,v57,v77,v86,v129],[v8,v11,v13,v23,v36,v57,v83,v111,v129],[v8,v11,v13,v23,v36,v57,v111,v129,v142],[v8,v11,v13,v23,v36,v57,v111,v142],[v8,v11,v13,v23,v36,v57,v118,v129]]
noncomputable def t8_56 : BankTree := .block [[v8,v11,v13,v23,v36,v57,v123,v129],[v8,v11,v13,v23,v36,v57,v129,v194],[v8,v11,v13,v23,v36,v62,v70,v86,v129],[v8,v11,v13,v23,v36,v62,v111,v129],[v8,v11,v13,v23,v36,v64,v70,v86,v129],[v8,v11,v13,v23,v36,v64,v111,v129],[v8,v11,v13,v23,v36,v70,v83,v86,v129],[v8,v11,v13,v23,v36,v70,v83,v129],[v8,v11,v13,v23,v36,v70,v86,v129,v135]]
noncomputable def t8_54 : BankTree := .fork [v8,v11,v13,v23,v36,v57,v123,v129] t8_55 t8_56
noncomputable def t8_50 : BankTree := .fork [v8,v11,v13,v23,v34,v36,v70,v86,v129] t8_51 t8_54
noncomputable def t8_59 : BankTree := .block [[v8,v11,v13,v23,v36,v70,v86,v129,v137],[v8,v11,v13,v23,v36,v70,v86,v129,v142],[v8,v11,v13,v23,v36,v70,v86,v129,v168],[v8,v11,v13,v23,v36,v70,v86,v142],[v8,v11,v13,v23,v36,v70,v91,v129],[v8,v11,v13,v23,v36,v70,v95,v129],[v8,v11,v13,v23,v36,v70,v99,v129],[v8,v11,v13,v23,v36,v70,v111,v129],[v8,v11,v13,v23,v36,v70,v129,v148]]
noncomputable def t8_60 : BankTree := .block [[v8,v11,v13,v23,v36,v70,v129,v163],[v8,v11,v13,v23,v36,v73,v86,v129],[v8,v11,v13,v23,v36,v77,v86,v129],[v8,v11,v13,v23,v50,v57,v111,v129],[v8,v11,v13,v23,v50,v70,v86,v129],[v8,v11,v13,v23,v57,v70,v86,v129,v168],[v8,v11,v13,v23,v57,v111,v129,v168],[v8,v11,v13,v23,v70,v86,v129,v168],[v8,v11,v13,v26,v36,v50,v57,v86,v129]]
noncomputable def t8_58 : BankTree := .fork [v8,v11,v13,v23,v36,v70,v129,v163] t8_59 t8_60
noncomputable def t8_62 : BankTree := .block [[v8,v11,v13,v26,v36,v57,v86,v129,v142],[v8,v11,v13,v26,v36,v57,v86,v142],[v8,v11,v13,v26,v50,v57,v86,v129],[v8,v11,v13,v36,v50,v70,v86,v129],[v8,v11,v13,v36,v57,v70,v86,v129,v142],[v8,v11,v13,v36,v57,v70,v86,v142],[v8,v11,v13,v36,v57,v86,v111,v142],[v8,v11,v13,v36,v57,v111,v129,v142],[v8,v11,v13,v36,v57,v111,v142]]
noncomputable def t8_63 : BankTree := .block [[v8,v11,v13,v36,v70,v86,v129,v142],[v8,v11,v13,v36,v70,v86,v142],[v8,v11,v13,v50,v57,v70,v86,v129],[v8,v11,v13,v50,v70,v86,v129],[v8,v11,v18,v19,v23,v36,v64,v86,v129],[v8,v11,v18,v23,v36,v57,v64,v86,v129],[v8,v11,v18,v23,v36,v57,v99,v129],[v8,v11,v18,v23,v36,v64,v86,v129],[v8,v11,v19,v23,v31,v36,v57,v99,v129]]
noncomputable def t8_61 : BankTree := .fork [v8,v11,v13,v36,v70,v86,v129,v142] t8_62 t8_63
noncomputable def t8_57 : BankTree := .fork [v8,v11,v13,v26,v36,v57,v86,v129,v142] t8_58 t8_61
noncomputable def t8_49 : BankTree := .fork [v8,v11,v13,v23,v36,v70,v86,v129,v137] t8_50 t8_57
noncomputable def t8_33 : BankTree := .fork [v8,v11,v13,v21,v36,v57,v86,v142] t8_34 t8_49
noncomputable def t8_1 : BankTree := .fork [v8,v11,v13,v19,v23,v64,v86,v129,v168] t8_2 t8_33
noncomputable def t8_69 : BankTree := .block [[v8,v11,v19,v23,v31,v36,v64,v86,v129],[v8,v11,v19,v23,v33,v36,v64,v86,v129],[v8,v11,v19,v23,v34,v36,v57,v99,v129],[v8,v11,v19,v23,v34,v36,v64,v86,v129],[v8,v11,v19,v23,v36,v42,v64,v86,v129],[v8,v11,v19,v23,v36,v44,v64,v86,v129],[v8,v11,v19,v23,v36,v57,v62,v99,v129],[v8,v11,v19,v23,v36,v57,v64,v83,v129]]
noncomputable def t8_70 : BankTree := .block [[v8,v11,v19,v23,v36,v57,v64,v86,v142],[v8,v11,v19,v23,v36,v57,v64,v99,v129],[v8,v11,v19,v23,v36,v57,v83,v99,v129],[v8,v11,v19,v23,v36,v57,v99,v129,v135],[v8,v11,v19,v23,v36,v57,v99,v129,v137],[v8,v11,v19,v23,v36,v57,v99,v129,v142],[v8,v11,v19,v23,v36,v57,v99,v142],[v8,v11,v19,v23,v36,v57,v129,v181],[v8,v11,v19,v23,v36,v62,v64,v86,v129]]
noncomputable def t8_68 : BankTree := .fork [v8,v11,v19,v23,v36,v57,v64,v86,v142] t8_69 t8_70
noncomputable def t8_72 : BankTree := .block [[v8,v11,v19,v23,v36,v62,v99,v129],[v8,v11,v19,v23,v36,v64,v83,v86,v129],[v8,v11,v19,v23,v36,v64,v83,v129],[v8,v11,v19,v23,v36,v64,v86,v129,v135],[v8,v11,v19,v23,v36,v64,v86,v129,v137],[v8,v11,v19,v23,v36,v64,v86,v129,v140],[v8,v11,v19,v23,v36,v64,v86,v129,v142],[v8,v11,v19,v23,v36,v64,v86,v129,v168],[v8,v11,v19,v23,v36,v64,v86,v142]]
noncomputable def t8_73 : BankTree := .block [[v8,v11,v19,v23,v36,v64,v91,v129],[v8,v11,v19,v23,v36,v64,v95,v129],[v8,v11,v19,v23,v36,v64,v99,v129],[v8,v11,v19,v23,v36,v64,v111,v129],[v8,v11,v19,v23,v36,v64,v129,v148],[v8,v11,v19,v23,v36,v64,v129,v163],[v8,v11,v19,v23,v36,v70,v99,v129],[v8,v11,v19,v23,v50,v57,v64,v86,v129],[v8,v11,v19,v23,v50,v57,v99,v129]]
noncomputable def t8_71 : BankTree := .fork [v8,v11,v19,v23,v36,v64,v91,v129] t8_72 t8_73
noncomputable def t8_67 : BankTree := .fork [v8,v11,v19,v23,v36,v62,v99,v129] t8_68 t8_71
noncomputable def t8_76 : BankTree := .block [[v8,v11,v19,v23,v50,v64,v86,v129],[v8,v11,v19,v23,v57,v64,v86,v129,v168],[v8,v11,v19,v23,v57,v64,v129,v148],[v8,v11,v19,v23,v57,v99,v129,v148],[v8,v11,v19,v23,v57,v99,v129,v168],[v8,v11,v19,v23,v64,v86,v129,v168],[v8,v11,v19,v36,v50,v64,v86,v129],[v8,v11,v19,v36,v57,v64,v86,v129,v142]]
noncomputable def t8_77 : BankTree := .block [[v8,v11,v19,v36,v57,v64,v86,v142],[v8,v11,v19,v36,v57,v86,v99,v142],[v8,v11,v19,v36,v57,v99,v129,v142],[v8,v11,v19,v36,v57,v99,v142],[v8,v11,v19,v36,v64,v86,v129,v142],[v8,v11,v19,v36,v64,v86,v142],[v8,v11,v19,v50,v57,v64,v86,v129],[v8,v11,v19,v50,v64,v86,v129],[v8,v11,v21,v23,v36,v57,v99,v129]]
noncomputable def t8_75 : BankTree := .fork [v8,v11,v19,v36,v57,v64,v86,v142] t8_76 t8_77
noncomputable def t8_79 : BankTree := .block [[v8,v11,v21,v23,v36,v64,v86,v129],[v8,v11,v23,v26,v36,v44,v57,v86,v129],[v8,v11,v23,v26,v36,v57,v64,v86,v129],[v8,v11,v23,v26,v36,v57,v86,v129,v137],[v8,v11,v23,v26,v36,v57,v99,v129],[v8,v11,v23,v26,v36,v64,v86,v129],[v8,v11,v23,v36,v57,v64,v111,v129],[v8,v11,v23,v36,v57,v70,v99,v129],[v8,v11,v23,v36,v57,v99,v111,v129]]
noncomputable def t8_80 : BankTree := .block [[v8,v11,v23,v36,v64,v70,v86,v129],[v8,v11,v23,v36,v64,v86,v111,v129],[v8,v11,v23,v36,v64,v111,v129],[v8,v11,v23,v36,v70,v86,v99,v129],[v8,v11,v23,v36,v70,v99,v129],[v8,v12,v13,v21,v23,v36,v57,v86,v129],[v8,v13,v17,v21,v23,v36,v57,v86,v129],[v8,v13,v19,v21,v23,v36,v57,v83,v129],[v8,v13,v19,v21,v23,v57,v86,v129,v168]]
noncomputable def t8_78 : BankTree := .fork [v8,v11,v23,v36,v64,v70,v86,v129] t8_79 t8_80
noncomputable def t8_74 : BankTree := .fork [v8,v11,v21,v23,v36,v64,v86,v129] t8_75 t8_78
noncomputable def t8_66 : BankTree := .fork [v8,v11,v19,v23,v50,v64,v86,v129] t8_67 t8_74
noncomputable def t8_84 : BankTree := .block [[v8,v13,v19,v21,v36,v57,v86,v142],[v8,v13,v19,v21,v50,v57,v86,v129],[v8,v13,v19,v23,v36,v57,v95,v129,v135],[v8,v13,v19,v23,v36,v62,v86,v129,v135],[v8,v13,v19,v23,v36,v62,v95,v129],[v8,v13,v21,v23,v31,v36,v57,v86,v129],[v8,v13,v21,v23,v34,v36,v57,v86,v129],[v8,v13,v21,v23,v36,v42,v57,v86,v129]]
noncomputable def t8_85 : BankTree := .block [[v8,v13,v21,v23,v36,v44,v57,v86,v129],[v8,v13,v21,v23,v36,v57,v83,v86,v129],[v8,v13,v21,v23,v36,v57,v83,v129],[v8,v13,v21,v23,v36,v57,v86,v129,v135],[v8,v13,v21,v23,v36,v57,v86,v129,v137],[v8,v13,v21,v23,v36,v57,v86,v129,v168],[v8,v13,v21,v23,v36,v57,v86,v142],[v8,v13,v21,v23,v36,v57,v91,v129],[v8,v13,v21,v23,v36,v57,v95,v129]]
noncomputable def t8_83 : BankTree := .fork [v8,v13,v21,v23,v36,v44,v57,v86,v129] t8_84 t8_85
noncomputable def t8_87 : BankTree := .block [[v8,v13,v21,v23,v36,v57,v99,v129],[v8,v13,v21,v23,v36,v57,v111,v129],[v8,v13,v21,v23,v36,v57,v129,v148],[v8,v13,v21,v23,v36,v57,v129,v163],[v8,v13,v21,v23,v36,v59,v86,v129],[v8,v13,v21,v23,v36,v62,v86,v129],[v8,v13,v21,v23,v36,v64,v86,v129],[v8,v13,v21,v23,v36,v70,v86,v129],[v8,v13,v21,v23,v50,v57,v86,v129]]
noncomputable def t8_88 : BankTree := .block [[v8,v13,v21,v23,v57,v86,v129,v168],[v8,v13,v21,v28,v36,v57,v86,v129],[v8,v13,v21,v36,v50,v57,v86,v129],[v8,v13,v21,v36,v57,v86,v129,v142],[v8,v13,v21,v36,v57,v86,v142],[v8,v13,v21,v50,v57,v86,v129],[v11,v12,v13,v19,v23,v36,v57,v91,v129],[v11,v12,v13,v19,v23,v36,v59,v86,v129],[v11,v12,v13,v19,v28,v36,v57,v86,v129]]
noncomputable def t8_86 : BankTree := .fork [v8,v13,v21,v23,v57,v86,v129,v168] t8_87 t8_88
noncomputable def t8_82 : BankTree := .fork [v8,v13,v21,v23,v36,v57,v99,v129] t8_83 t8_86
noncomputable def t8_91 : BankTree := .block [[v11,v12,v15,v19,v23,v36,v57,v86,v129],[v11,v13,v15,v18,v23,v36,v57,v86,v129],[v11,v13,v15,v19,v23,v36,v57,v83,v129],[v11,v13,v15,v19,v23,v36,v57,v86,v142],[v11,v13,v15,v19,v23,v36,v57,v95,v129],[v11,v13,v15,v19,v23,v36,v57,v99,v129],[v11,v13,v15,v19,v23,v36,v57,v129,v163],[v11,v13,v15,v19,v23,v36,v62,v86,v129]]
noncomputable def t8_92 : BankTree := .block [[v11,v13,v15,v19,v23,v36,v64,v86,v129],[v11,v13,v15,v19,v23,v50,v57,v86,v129],[v11,v13,v15,v19,v23,v57,v86,v129,v168],[v11,v13,v15,v19,v23,v57,v129,v148],[v11,v13,v15,v19,v36,v57,v86,v129,v142],[v11,v13,v15,v19,v36,v57,v86,v142],[v11,v13,v15,v19,v50,v57,v86,v129],[v11,v13,v15,v21,v23,v36,v57,v86,v129],[v11,v13,v15,v23,v26,v36,v57,v86,v129]]
noncomputable def t8_90 : BankTree := .fork [v11,v13,v15,v19,v23,v36,v64,v86,v129] t8_91 t8_92
noncomputable def t8_94 : BankTree := .block [[v11,v13,v15,v23,v36,v57,v70,v86,v129],[v11,v13,v15,v23,v36,v57,v111,v129],[v11,v13,v15,v23,v36,v70,v86,v129],[v11,v13,v18,v19,v28,v36,v57,v86,v129],[v11,v13,v18,v23,v28,v36,v57,v86,v129],[v11,v13,v18,v23,v36,v39,v57,v86,v129],[v11,v13,v18,v23,v36,v57,v59,v86,v129],[v11,v13,v18,v23,v36,v57,v86,v129,v132],[v11,v13,v18,v23,v36,v57,v91,v129]]
noncomputable def t8_95 : BankTree := .block [[v11,v13,v18,v23,v36,v59,v86,v129],[v11,v13,v18,v28,v36,v57,v86,v129],[v11,v13,v19,v23,v28,v36,v57,v83,v129],[v11,v13,v19,v23,v28,v36,v57,v95,v129],[v11,v13,v19,v23,v28,v36,v57,v99,v129],[v11,v13,v19,v23,v28,v36,v62,v86,v129],[v11,v13,v19,v23,v28,v36,v64,v86,v129],[v11,v13,v19,v23,v28,v57,v86,v129,v168],[v11,v13,v19,v23,v29,v36,v57,v86,v129]]
noncomputable def t8_93 : BankTree := .fork [v11,v13,v18,v23,v36,v59,v86,v129] t8_94 t8_95
noncomputable def t8_89 : BankTree := .fork [v11,v13,v15,v23,v36,v57,v70,v86,v129] t8_90 t8_93
noncomputable def t8_81 : BankTree := .fork [v11,v12,v15,v19,v23,v36,v57,v86,v129] t8_82 t8_89
noncomputable def t8_65 : BankTree := .fork [v8,v13,v19,v21,v36,v57,v86,v142] t8_66 t8_81
noncomputable def t8_100 : BankTree := .block [[v11,v13,v19,v23,v33,v36,v57,v91,v129],[v11,v13,v19,v23,v33,v36,v59,v86,v129],[v11,v13,v19,v23,v34,v36,v57,v91,v129],[v11,v13,v19,v23,v34,v36,v59,v86,v129],[v11,v13,v19,v23,v34,v39,v57,v86,v129],[v11,v13,v19,v23,v36,v39,v57,v83,v129],[v11,v13,v19,v23,v36,v39,v57,v99,v129],[v11,v13,v19,v23,v36,v39,v62,v86,v129]]
noncomputable def t8_101 : BankTree := .block [[v11,v13,v19,v23,v36,v39,v64,v86,v129],[v11,v13,v19,v23,v36,v45,v57,v86,v129],[v11,v13,v19,v23,v36,v54,v57,v86,v129],[v11,v13,v19,v23,v36,v57,v59,v83,v129],[v11,v13,v19,v23,v36,v57,v59,v86,v142],[v11,v13,v19,v23,v36,v57,v59,v99,v129],[v11,v13,v19,v23,v36,v57,v60,v86,v129],[v11,v13,v19,v23,v36,v57,v66,v86,v129],[v11,v13,v19,v23,v36,v57,v78,v86,v129]]
noncomputable def t8_99 : BankTree := .fork [v11,v13,v19,v23,v36,v39,v64,v86,v129] t8_100 t8_101
noncomputable def t8_103 : BankTree := .block [[v11,v13,v19,v23,v36,v57,v83,v91,v129],[v11,v13,v19,v23,v36,v57,v83,v129,v132],[v11,v13,v19,v23,v36,v57,v86,v104,v129],[v11,v13,v19,v23,v36,v57,v86,v129,v138],[v11,v13,v19,v23,v36,v57,v86,v129,v144],[v11,v13,v19,v23,v36,v57,v86,v129,v172],[v11,v13,v19,v23,v36,v57,v86,v129,v175],[v11,v13,v19,v23,v36,v57,v86,v132,v135],[v11,v13,v19,v23,v36,v57,v86,v132,v142]]
noncomputable def t8_104 : BankTree := .block [[v11,v13,v19,v23,v36,v57,v91,v129,v135],[v11,v13,v19,v23,v36,v57,v91,v129,v137],[v11,v13,v19,v23,v36,v57,v95,v129,v132],[v11,v13,v19,v23,v36,v57,v99,v129,v132],[v11,v13,v19,v23,v36,v57,v104,v129],[v11,v13,v19,v23,v36,v57,v129,v132,v163],[v11,v13,v19,v23,v36,v57,v129,v149],[v11,v13,v19,v23,v36,v57,v129,v171],[v11,v13,v19,v23,v36,v59,v64,v86,v129]]
noncomputable def t8_102 : BankTree := .fork [v11,v13,v19,v23,v36,v57,v91,v129,v135] t8_103 t8_104
noncomputable def t8_98 : BankTree := .fork [v11,v13,v19,v23,v36,v57,v83,v91,v129] t8_99 t8_102
noncomputable def t8_107 : BankTree := .block [[v11,v13,v19,v23,v36,v59,v83,v129],[v11,v13,v19,v23,v36,v59,v95,v129],[v11,v13,v19,v23,v36,v59,v99,v129],[v11,v13,v19,v23,v36,v59,v129,v163],[v11,v13,v19,v23,v36,v62,v86,v129,v132],[v11,v13,v19,v23,v36,v62,v91,v129],[v11,v13,v19,v23,v36,v64,v86,v129,v132],[v11,v13,v19,v23,v36,v64,v91,v129]]
noncomputable def t8_108 : BankTree := .block [[v11,v13,v19,v23,v36,v66,v86,v129],[v11,v13,v19,v23,v39,v42,v57,v86,v129],[v11,v13,v19,v23,v39,v44,v57,v86,v129],[v11,v13,v19,v23,v39,v57,v86,v129,v168],[v11,v13,v19,v23,v39,v57,v129,v148],[v11,v13,v19,v23,v50,v57,v59,v86,v129],[v11,v13,v19,v23,v50,v57,v86,v129,v132],[v11,v13,v19,v23,v50,v57,v91,v129],[v11,v13,v19,v23,v57,v59,v86,v129,v168]]
noncomputable def t8_106 : BankTree := .fork [v11,v13,v19,v23,v36,v66,v86,v129] t8_107 t8_108
noncomputable def t8_110 : BankTree := .block [[v11,v13,v19,v23,v57,v86,v132,v168],[v11,v13,v19,v23,v57,v91,v129,v168],[v11,v13,v19,v23,v57,v129,v132,v148],[v11,v13,v19,v23,v59,v86,v129,v168],[v11,v13,v19,v28,v31,v36,v57,v86,v129],[v11,v13,v19,v28,v34,v36,v57,v86,v129],[v11,v13,v19,v28,v36,v57,v83,v129],[v11,v13,v19,v28,v36,v57,v86,v129,v137],[v11,v13,v19,v28,v36,v57,v86,v129,v142]]
noncomputable def t8_111 : BankTree := .block [[v11,v13,v19,v28,v36,v57,v86,v142],[v11,v13,v19,v28,v36,v57,v95,v129],[v11,v13,v19,v28,v36,v57,v99,v129],[v11,v13,v19,v28,v36,v57,v129,v148],[v11,v13,v19,v28,v36,v57,v129,v163],[v11,v13,v19,v28,v36,v62,v86,v129],[v11,v13,v19,v28,v36,v64,v86,v129],[v11,v13,v19,v28,v36,v70,v86,v129],[v11,v13,v19,v28,v50,v57,v86,v129]]
noncomputable def t8_109 : BankTree := .fork [v11,v13,v19,v28,v36,v57,v86,v142] t8_110 t8_111
noncomputable def t8_105 : BankTree := .fork [v11,v13,v19,v23,v57,v86,v132,v168] t8_106 t8_109
noncomputable def t8_97 : BankTree := .fork [v11,v13,v19,v23,v36,v59,v83,v129] t8_98 t8_105
noncomputable def t8_115 : BankTree := .block [[v11,v13,v19,v28,v57,v86,v129,v168],[v11,v13,v19,v28,v57,v129,v148],[v11,v13,v19,v36,v39,v57,v86,v142],[v11,v13,v19,v36,v50,v57,v91,v129],[v11,v13,v19,v36,v54,v57,v86,v129],[v11,v13,v19,v36,v57,v59,v86,v129,v142],[v11,v13,v19,v36,v57,v59,v86,v142],[v11,v13,v19,v36,v57,v86,v91,v142]]
noncomputable def t8_116 : BankTree := .block [[v11,v13,v19,v36,v57,v86,v129,v144],[v11,v13,v19,v36,v57,v86,v132,v142],[v11,v13,v19,v36,v57,v91,v129,v142],[v11,v13,v19,v36,v59,v86,v129,v142],[v11,v13,v19,v39,v50,v57,v86,v129],[v11,v13,v19,v50,v57,v59,v86,v129],[v11,v13,v19,v50,v57,v86,v91,v129],[v11,v13,v19,v50,v57,v86,v129,v132],[v11,v13,v19,v50,v57,v91,v129]]
noncomputable def t8_114 : BankTree := .fork [v11,v13,v19,v36,v57,v86,v129,v144] t8_115 t8_116
noncomputable def t8_118 : BankTree := .block [[v11,v13,v21,v23,v28,v36,v57,v86,v129],[v11,v13,v21,v23,v36,v39,v57,v86,v129],[v11,v13,v21,v23,v36,v57,v59,v86,v129],[v11,v13,v21,v23,v36,v57,v86,v129,v132],[v11,v13,v21,v23,v36,v57,v91,v129],[v11,v13,v21,v23,v36,v59,v86,v129],[v11,v13,v21,v28,v36,v57,v86,v129],[v11,v13,v23,v26,v28,v36,v57,v86,v129],[v11,v13,v23,v26,v36,v39,v57,v86,v129]]
noncomputable def t8_119 : BankTree := .block [[v11,v13,v23,v26,v36,v57,v59,v86,v129],[v11,v13,v23,v26,v36,v57,v86,v129,v132],[v11,v13,v23,v26,v36,v57,v91,v129],[v11,v13,v23,v26,v36,v59,v86,v129],[v11,v13,v23,v28,v36,v57,v111,v129],[v11,v13,v23,v28,v36,v70,v86,v129],[v11,v13,v23,v36,v39,v57,v111,v129],[v11,v13,v23,v36,v39,v70,v86,v129],[v11,v13,v23,v36,v57,v59,v111,v129]]
noncomputable def t8_117 : BankTree := .fork [v11,v13,v23,v26,v36,v57,v59,v86,v129] t8_118 t8_119
noncomputable def t8_113 : BankTree := .fork [v11,v13,v21,v23,v28,v36,v57,v86,v129] t8_114 t8_117
noncomputable def t8_122 : BankTree := .block [[v11,v13,v23,v36,v57,v70,v86,v129,v132],[v11,v13,v23,v36,v57,v70,v91,v129],[v11,v13,v23,v36,v57,v91,v111,v129],[v11,v13,v23,v36,v57,v111,v129,v132],[v11,v13,v23,v36,v59,v70,v86,v129],[v11,v13,v23,v36,v59,v111,v129],[v11,v13,v23,v36,v70,v86,v91,v129],[v11,v13,v23,v36,v70,v86,v129,v132],[v11,v13,v23,v36,v70,v91,v129]]
noncomputable def t8_123 : BankTree := .block [[v11,v13,v26,v28,v36,v57,v86,v129],[v11,v15,v17,v19,v23,v36,v57,v86,v129],[v11,v15,v19,v23,v26,v36,v57,v86,v129],[v11,v15,v19,v23,v36,v57,v64,v86,v129],[v11,v15,v19,v23,v36,v57,v99,v129],[v11,v15,v19,v23,v36,v64,v86,v129],[v11,v15,v23,v26,v36,v57,v86,v129],[v11,v19,v23,v28,v36,v57,v99,v129],[v11,v19,v23,v28,v36,v64,v86,v129]]
noncomputable def t8_121 : BankTree := .fork [v11,v13,v26,v28,v36,v57,v86,v129] t8_122 t8_123
noncomputable def t8_125 : BankTree := .block [[v11,v19,v23,v36,v39,v57,v99,v129],[v11,v19,v23,v36,v39,v64,v86,v129],[v11,v19,v23,v36,v57,v59,v99,v129],[v11,v19,v23,v36,v57,v64,v86,v129,v132],[v11,v19,v23,v36,v57,v64,v91,v129],[v11,v19,v23,v36,v57,v91,v99,v129],[v11,v19,v23,v36,v57,v99,v129,v132],[v11,v19,v23,v36,v59,v64,v86,v129],[v11,v19,v23,v36,v59,v99,v129]]
noncomputable def t8_126 : BankTree := .block [[v11,v19,v23,v36,v64,v86,v91,v129],[v11,v19,v23,v36,v64,v86,v129,v132],[v11,v19,v23,v36,v64,v91,v129],[v13,v15,v21,v23,v36,v57,v86,v129],[v13,v19,v21,v28,v36,v57,v86,v129],[v13,v21,v23,v28,v36,v57,v86,v129],[v13,v21,v23,v36,v39,v57,v86,v129],[v13,v21,v23,v36,v57,v86,v129,v132],[v13,v21,v28,v36,v57,v86,v129]]
noncomputable def t8_124 : BankTree := .fork [v11,v19,v23,v36,v64,v86,v91,v129] t8_125 t8_126
noncomputable def t8_120 : BankTree := .fork [v11,v19,v23,v36,v39,v57,v99,v129] t8_121 t8_124
noncomputable def t8_112 : BankTree := .fork [v11,v13,v23,v36,v57,v70,v86,v129,v132] t8_113 t8_120
noncomputable def t8_96 : BankTree := .fork [v11,v13,v19,v28,v57,v86,v129,v168] t8_97 t8_112
noncomputable def t8_64 : BankTree := .fork [v11,v13,v19,v23,v33,v36,v57,v91,v129] t8_65 t8_96
noncomputable def t8_0 : BankTree := .fork [v8,v11,v19,v23,v31,v36,v64,v86,v129] t8_1 t8_64
noncomputable def t9_0 : BankTree := .block [[v0,v8,v11,v13,v19,v23,v36,v57,v86,v129]]
noncomputable def trees : ℕ → BankTree
  | 0 => t0_0
  | 1 => t1_0
  | 2 => t2_0
  | 3 => t3_0
  | 4 => t4_0
  | 5 => t5_0
  | 6 => t6_0
  | 7 => t7_0
  | 8 => t8_0
  | 9 => t9_0
  | _ => .block []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t0_0 : t0_0.rows.all (fun z => !(memoSearch trees 0 (1-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t1_0 : t1_0.rows.all (fun z => !(memoSearch trees 1 (2-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t2_0 : t2_0.rows.all (fun z => !(memoSearch trees 2 (3-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_3 : t3_3.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_4 : t3_4.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_2 : t3_2.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_2,BankTree.rows,List.all_append,ok_t3_3,ok_t3_4,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_6 : t3_6.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_7 : t3_7.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_5 : t3_5.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_5,BankTree.rows,List.all_append,ok_t3_6,ok_t3_7,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_1 : t3_1.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_1,BankTree.rows,List.all_append,ok_t3_2,ok_t3_5,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_10 : t3_10.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_11 : t3_11.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_9 : t3_9.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_9,BankTree.rows,List.all_append,ok_t3_10,ok_t3_11,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_13 : t3_13.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_14 : t3_14.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_12 : t3_12.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_12,BankTree.rows,List.all_append,ok_t3_13,ok_t3_14,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_8 : t3_8.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_8,BankTree.rows,List.all_append,ok_t3_9,ok_t3_12,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t3_0 : t3_0.rows.all (fun z => !(memoSearch trees 3 (4-z.length) z)) = true := by simp only [t3_0,BankTree.rows,List.all_append,ok_t3_1,ok_t3_8,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_5 : t4_5.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_7 : t4_7.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_8 : t4_8.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_6 : t4_6.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_6,BankTree.rows,List.all_append,ok_t4_7,ok_t4_8,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_4 : t4_4.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_4,BankTree.rows,List.all_append,ok_t4_5,ok_t4_6,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_11 : t4_11.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_12 : t4_12.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_10 : t4_10.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_10,BankTree.rows,List.all_append,ok_t4_11,ok_t4_12,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_14 : t4_14.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_15 : t4_15.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_13 : t4_13.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_13,BankTree.rows,List.all_append,ok_t4_14,ok_t4_15,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_9 : t4_9.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_9,BankTree.rows,List.all_append,ok_t4_10,ok_t4_13,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_3 : t4_3.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_3,BankTree.rows,List.all_append,ok_t4_4,ok_t4_9,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_19 : t4_19.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_20 : t4_20.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_18 : t4_18.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_18,BankTree.rows,List.all_append,ok_t4_19,ok_t4_20,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_22 : t4_22.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_23 : t4_23.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_21 : t4_21.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_21,BankTree.rows,List.all_append,ok_t4_22,ok_t4_23,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_17 : t4_17.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_17,BankTree.rows,List.all_append,ok_t4_18,ok_t4_21,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_26 : t4_26.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_27 : t4_27.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_25 : t4_25.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_25,BankTree.rows,List.all_append,ok_t4_26,ok_t4_27,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_29 : t4_29.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_30 : t4_30.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_28 : t4_28.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_28,BankTree.rows,List.all_append,ok_t4_29,ok_t4_30,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_24 : t4_24.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_24,BankTree.rows,List.all_append,ok_t4_25,ok_t4_28,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_16 : t4_16.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_16,BankTree.rows,List.all_append,ok_t4_17,ok_t4_24,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_2 : t4_2.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_2,BankTree.rows,List.all_append,ok_t4_3,ok_t4_16,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_35 : t4_35.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_36 : t4_36.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_34 : t4_34.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_34,BankTree.rows,List.all_append,ok_t4_35,ok_t4_36,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_38 : t4_38.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_39 : t4_39.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_37 : t4_37.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_37,BankTree.rows,List.all_append,ok_t4_38,ok_t4_39,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_33 : t4_33.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_33,BankTree.rows,List.all_append,ok_t4_34,ok_t4_37,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_42 : t4_42.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_43 : t4_43.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_41 : t4_41.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_41,BankTree.rows,List.all_append,ok_t4_42,ok_t4_43,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_45 : t4_45.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_46 : t4_46.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_44 : t4_44.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_44,BankTree.rows,List.all_append,ok_t4_45,ok_t4_46,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_40 : t4_40.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_40,BankTree.rows,List.all_append,ok_t4_41,ok_t4_44,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_32 : t4_32.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_32,BankTree.rows,List.all_append,ok_t4_33,ok_t4_40,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_50 : t4_50.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_51 : t4_51.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_49 : t4_49.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_49,BankTree.rows,List.all_append,ok_t4_50,ok_t4_51,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_53 : t4_53.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_54 : t4_54.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_52 : t4_52.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_52,BankTree.rows,List.all_append,ok_t4_53,ok_t4_54,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_48 : t4_48.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_48,BankTree.rows,List.all_append,ok_t4_49,ok_t4_52,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_57 : t4_57.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_58 : t4_58.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_56 : t4_56.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_56,BankTree.rows,List.all_append,ok_t4_57,ok_t4_58,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_60 : t4_60.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_61 : t4_61.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_59 : t4_59.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_59,BankTree.rows,List.all_append,ok_t4_60,ok_t4_61,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_55 : t4_55.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_55,BankTree.rows,List.all_append,ok_t4_56,ok_t4_59,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_47 : t4_47.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_47,BankTree.rows,List.all_append,ok_t4_48,ok_t4_55,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_31 : t4_31.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_31,BankTree.rows,List.all_append,ok_t4_32,ok_t4_47,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_1 : t4_1.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_1,BankTree.rows,List.all_append,ok_t4_2,ok_t4_31,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_67 : t4_67.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_68 : t4_68.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_66 : t4_66.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_66,BankTree.rows,List.all_append,ok_t4_67,ok_t4_68,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_70 : t4_70.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_71 : t4_71.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_69 : t4_69.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_69,BankTree.rows,List.all_append,ok_t4_70,ok_t4_71,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_65 : t4_65.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_65,BankTree.rows,List.all_append,ok_t4_66,ok_t4_69,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_74 : t4_74.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_75 : t4_75.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_73 : t4_73.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_73,BankTree.rows,List.all_append,ok_t4_74,ok_t4_75,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_77 : t4_77.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_78 : t4_78.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_76 : t4_76.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_76,BankTree.rows,List.all_append,ok_t4_77,ok_t4_78,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_72 : t4_72.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_72,BankTree.rows,List.all_append,ok_t4_73,ok_t4_76,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_64 : t4_64.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_64,BankTree.rows,List.all_append,ok_t4_65,ok_t4_72,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_82 : t4_82.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_83 : t4_83.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_81 : t4_81.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_81,BankTree.rows,List.all_append,ok_t4_82,ok_t4_83,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_85 : t4_85.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_86 : t4_86.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_84 : t4_84.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_84,BankTree.rows,List.all_append,ok_t4_85,ok_t4_86,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_80 : t4_80.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_80,BankTree.rows,List.all_append,ok_t4_81,ok_t4_84,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_89 : t4_89.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_90 : t4_90.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_88 : t4_88.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_88,BankTree.rows,List.all_append,ok_t4_89,ok_t4_90,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_92 : t4_92.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_93 : t4_93.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_91 : t4_91.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_91,BankTree.rows,List.all_append,ok_t4_92,ok_t4_93,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_87 : t4_87.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_87,BankTree.rows,List.all_append,ok_t4_88,ok_t4_91,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_79 : t4_79.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_79,BankTree.rows,List.all_append,ok_t4_80,ok_t4_87,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_63 : t4_63.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_63,BankTree.rows,List.all_append,ok_t4_64,ok_t4_79,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_98 : t4_98.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_99 : t4_99.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_97 : t4_97.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_97,BankTree.rows,List.all_append,ok_t4_98,ok_t4_99,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_101 : t4_101.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_102 : t4_102.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_100 : t4_100.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_100,BankTree.rows,List.all_append,ok_t4_101,ok_t4_102,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_96 : t4_96.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_96,BankTree.rows,List.all_append,ok_t4_97,ok_t4_100,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_105 : t4_105.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_106 : t4_106.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_104 : t4_104.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_104,BankTree.rows,List.all_append,ok_t4_105,ok_t4_106,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_108 : t4_108.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_109 : t4_109.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_107 : t4_107.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_107,BankTree.rows,List.all_append,ok_t4_108,ok_t4_109,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_103 : t4_103.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_103,BankTree.rows,List.all_append,ok_t4_104,ok_t4_107,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_95 : t4_95.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_95,BankTree.rows,List.all_append,ok_t4_96,ok_t4_103,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_113 : t4_113.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_114 : t4_114.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_112 : t4_112.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_112,BankTree.rows,List.all_append,ok_t4_113,ok_t4_114,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_116 : t4_116.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_117 : t4_117.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_115 : t4_115.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_115,BankTree.rows,List.all_append,ok_t4_116,ok_t4_117,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_111 : t4_111.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_111,BankTree.rows,List.all_append,ok_t4_112,ok_t4_115,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_120 : t4_120.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_121 : t4_121.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_119 : t4_119.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_119,BankTree.rows,List.all_append,ok_t4_120,ok_t4_121,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_123 : t4_123.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_124 : t4_124.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_122 : t4_122.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_122,BankTree.rows,List.all_append,ok_t4_123,ok_t4_124,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_118 : t4_118.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_118,BankTree.rows,List.all_append,ok_t4_119,ok_t4_122,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_110 : t4_110.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_110,BankTree.rows,List.all_append,ok_t4_111,ok_t4_118,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_94 : t4_94.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_94,BankTree.rows,List.all_append,ok_t4_95,ok_t4_110,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_62 : t4_62.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_62,BankTree.rows,List.all_append,ok_t4_63,ok_t4_94,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t4_0 : t4_0.rows.all (fun z => !(memoSearch trees 4 (5-z.length) z)) = true := by simp only [t4_0,BankTree.rows,List.all_append,ok_t4_1,ok_t4_62,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_5 : t5_5.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_6 : t5_6.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_4 : t5_4.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_4,BankTree.rows,List.all_append,ok_t5_5,ok_t5_6,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_8 : t5_8.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_9 : t5_9.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_7 : t5_7.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_7,BankTree.rows,List.all_append,ok_t5_8,ok_t5_9,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_3 : t5_3.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_3,BankTree.rows,List.all_append,ok_t5_4,ok_t5_7,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_12 : t5_12.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_13 : t5_13.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_11 : t5_11.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_11,BankTree.rows,List.all_append,ok_t5_12,ok_t5_13,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_15 : t5_15.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_16 : t5_16.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_14 : t5_14.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_14,BankTree.rows,List.all_append,ok_t5_15,ok_t5_16,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_10 : t5_10.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_10,BankTree.rows,List.all_append,ok_t5_11,ok_t5_14,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_2 : t5_2.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_2,BankTree.rows,List.all_append,ok_t5_3,ok_t5_10,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_20 : t5_20.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_21 : t5_21.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_19 : t5_19.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_19,BankTree.rows,List.all_append,ok_t5_20,ok_t5_21,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_23 : t5_23.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_24 : t5_24.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_22 : t5_22.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_22,BankTree.rows,List.all_append,ok_t5_23,ok_t5_24,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_18 : t5_18.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_18,BankTree.rows,List.all_append,ok_t5_19,ok_t5_22,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_27 : t5_27.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_28 : t5_28.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_26 : t5_26.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_26,BankTree.rows,List.all_append,ok_t5_27,ok_t5_28,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_30 : t5_30.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_31 : t5_31.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_29 : t5_29.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_29,BankTree.rows,List.all_append,ok_t5_30,ok_t5_31,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_25 : t5_25.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_25,BankTree.rows,List.all_append,ok_t5_26,ok_t5_29,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_17 : t5_17.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_17,BankTree.rows,List.all_append,ok_t5_18,ok_t5_25,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_1 : t5_1.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_1,BankTree.rows,List.all_append,ok_t5_2,ok_t5_17,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_36 : t5_36.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_37 : t5_37.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_35 : t5_35.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_35,BankTree.rows,List.all_append,ok_t5_36,ok_t5_37,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_39 : t5_39.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_40 : t5_40.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_38 : t5_38.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_38,BankTree.rows,List.all_append,ok_t5_39,ok_t5_40,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_34 : t5_34.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_34,BankTree.rows,List.all_append,ok_t5_35,ok_t5_38,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_43 : t5_43.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_44 : t5_44.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_42 : t5_42.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_42,BankTree.rows,List.all_append,ok_t5_43,ok_t5_44,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_46 : t5_46.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_47 : t5_47.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_45 : t5_45.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_45,BankTree.rows,List.all_append,ok_t5_46,ok_t5_47,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_41 : t5_41.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_41,BankTree.rows,List.all_append,ok_t5_42,ok_t5_45,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_33 : t5_33.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_33,BankTree.rows,List.all_append,ok_t5_34,ok_t5_41,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_51 : t5_51.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_52 : t5_52.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_50 : t5_50.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_50,BankTree.rows,List.all_append,ok_t5_51,ok_t5_52,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_54 : t5_54.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_55 : t5_55.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_53 : t5_53.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_53,BankTree.rows,List.all_append,ok_t5_54,ok_t5_55,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_49 : t5_49.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_49,BankTree.rows,List.all_append,ok_t5_50,ok_t5_53,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_58 : t5_58.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_59 : t5_59.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_57 : t5_57.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_57,BankTree.rows,List.all_append,ok_t5_58,ok_t5_59,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_61 : t5_61.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_62 : t5_62.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_60 : t5_60.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_60,BankTree.rows,List.all_append,ok_t5_61,ok_t5_62,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_56 : t5_56.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_56,BankTree.rows,List.all_append,ok_t5_57,ok_t5_60,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_48 : t5_48.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_48,BankTree.rows,List.all_append,ok_t5_49,ok_t5_56,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_32 : t5_32.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_32,BankTree.rows,List.all_append,ok_t5_33,ok_t5_48,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t5_0 : t5_0.rows.all (fun z => !(memoSearch trees 5 (6-z.length) z)) = true := by simp only [t5_0,BankTree.rows,List.all_append,ok_t5_1,ok_t5_32,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_4 : t6_4.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_5 : t6_5.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_3 : t6_3.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_3,BankTree.rows,List.all_append,ok_t6_4,ok_t6_5,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_7 : t6_7.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_8 : t6_8.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_6 : t6_6.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_6,BankTree.rows,List.all_append,ok_t6_7,ok_t6_8,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_2 : t6_2.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_2,BankTree.rows,List.all_append,ok_t6_3,ok_t6_6,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_11 : t6_11.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_12 : t6_12.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_10 : t6_10.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_10,BankTree.rows,List.all_append,ok_t6_11,ok_t6_12,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_14 : t6_14.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_15 : t6_15.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_13 : t6_13.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_13,BankTree.rows,List.all_append,ok_t6_14,ok_t6_15,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_9 : t6_9.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_9,BankTree.rows,List.all_append,ok_t6_10,ok_t6_13,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_1 : t6_1.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_1,BankTree.rows,List.all_append,ok_t6_2,ok_t6_9,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_19 : t6_19.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_20 : t6_20.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_18 : t6_18.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_18,BankTree.rows,List.all_append,ok_t6_19,ok_t6_20,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_22 : t6_22.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_23 : t6_23.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_21 : t6_21.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_21,BankTree.rows,List.all_append,ok_t6_22,ok_t6_23,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_17 : t6_17.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_17,BankTree.rows,List.all_append,ok_t6_18,ok_t6_21,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_26 : t6_26.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_27 : t6_27.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_25 : t6_25.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_25,BankTree.rows,List.all_append,ok_t6_26,ok_t6_27,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_29 : t6_29.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_30 : t6_30.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_28 : t6_28.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_28,BankTree.rows,List.all_append,ok_t6_29,ok_t6_30,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_24 : t6_24.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_24,BankTree.rows,List.all_append,ok_t6_25,ok_t6_28,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_16 : t6_16.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_16,BankTree.rows,List.all_append,ok_t6_17,ok_t6_24,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t6_0 : t6_0.rows.all (fun z => !(memoSearch trees 6 (7-z.length) z)) = true := by simp only [t6_0,BankTree.rows,List.all_append,ok_t6_1,ok_t6_16,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_6 : t7_6.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_7 : t7_7.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_5 : t7_5.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_5,BankTree.rows,List.all_append,ok_t7_6,ok_t7_7,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_9 : t7_9.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_10 : t7_10.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_8 : t7_8.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_8,BankTree.rows,List.all_append,ok_t7_9,ok_t7_10,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_4 : t7_4.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_4,BankTree.rows,List.all_append,ok_t7_5,ok_t7_8,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_13 : t7_13.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_14 : t7_14.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_12 : t7_12.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_12,BankTree.rows,List.all_append,ok_t7_13,ok_t7_14,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_16 : t7_16.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_17 : t7_17.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_15 : t7_15.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_15,BankTree.rows,List.all_append,ok_t7_16,ok_t7_17,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_11 : t7_11.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_11,BankTree.rows,List.all_append,ok_t7_12,ok_t7_15,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_3 : t7_3.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_3,BankTree.rows,List.all_append,ok_t7_4,ok_t7_11,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_21 : t7_21.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_22 : t7_22.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_20 : t7_20.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_20,BankTree.rows,List.all_append,ok_t7_21,ok_t7_22,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_24 : t7_24.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_25 : t7_25.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_23 : t7_23.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_23,BankTree.rows,List.all_append,ok_t7_24,ok_t7_25,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_19 : t7_19.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_19,BankTree.rows,List.all_append,ok_t7_20,ok_t7_23,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_28 : t7_28.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_29 : t7_29.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_27 : t7_27.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_27,BankTree.rows,List.all_append,ok_t7_28,ok_t7_29,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_31 : t7_31.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_32 : t7_32.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_30 : t7_30.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_30,BankTree.rows,List.all_append,ok_t7_31,ok_t7_32,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_26 : t7_26.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_26,BankTree.rows,List.all_append,ok_t7_27,ok_t7_30,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_18 : t7_18.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_18,BankTree.rows,List.all_append,ok_t7_19,ok_t7_26,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_2 : t7_2.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_2,BankTree.rows,List.all_append,ok_t7_3,ok_t7_18,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_37 : t7_37.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_38 : t7_38.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_36 : t7_36.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_36,BankTree.rows,List.all_append,ok_t7_37,ok_t7_38,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_40 : t7_40.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_41 : t7_41.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_39 : t7_39.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_39,BankTree.rows,List.all_append,ok_t7_40,ok_t7_41,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_35 : t7_35.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_35,BankTree.rows,List.all_append,ok_t7_36,ok_t7_39,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_44 : t7_44.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_45 : t7_45.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_43 : t7_43.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_43,BankTree.rows,List.all_append,ok_t7_44,ok_t7_45,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_47 : t7_47.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_48 : t7_48.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_46 : t7_46.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_46,BankTree.rows,List.all_append,ok_t7_47,ok_t7_48,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_42 : t7_42.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_42,BankTree.rows,List.all_append,ok_t7_43,ok_t7_46,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_34 : t7_34.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_34,BankTree.rows,List.all_append,ok_t7_35,ok_t7_42,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_52 : t7_52.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_53 : t7_53.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_51 : t7_51.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_51,BankTree.rows,List.all_append,ok_t7_52,ok_t7_53,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_55 : t7_55.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_56 : t7_56.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_54 : t7_54.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_54,BankTree.rows,List.all_append,ok_t7_55,ok_t7_56,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_50 : t7_50.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_50,BankTree.rows,List.all_append,ok_t7_51,ok_t7_54,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_59 : t7_59.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_60 : t7_60.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_58 : t7_58.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_58,BankTree.rows,List.all_append,ok_t7_59,ok_t7_60,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_62 : t7_62.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_63 : t7_63.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_61 : t7_61.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_61,BankTree.rows,List.all_append,ok_t7_62,ok_t7_63,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_57 : t7_57.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_57,BankTree.rows,List.all_append,ok_t7_58,ok_t7_61,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_49 : t7_49.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_49,BankTree.rows,List.all_append,ok_t7_50,ok_t7_57,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_33 : t7_33.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_33,BankTree.rows,List.all_append,ok_t7_34,ok_t7_49,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_1 : t7_1.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_1,BankTree.rows,List.all_append,ok_t7_2,ok_t7_33,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_69 : t7_69.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_70 : t7_70.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_68 : t7_68.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_68,BankTree.rows,List.all_append,ok_t7_69,ok_t7_70,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_72 : t7_72.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_73 : t7_73.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_71 : t7_71.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_71,BankTree.rows,List.all_append,ok_t7_72,ok_t7_73,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_67 : t7_67.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_67,BankTree.rows,List.all_append,ok_t7_68,ok_t7_71,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_76 : t7_76.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_77 : t7_77.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_75 : t7_75.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_75,BankTree.rows,List.all_append,ok_t7_76,ok_t7_77,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_79 : t7_79.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_80 : t7_80.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_78 : t7_78.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_78,BankTree.rows,List.all_append,ok_t7_79,ok_t7_80,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_74 : t7_74.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_74,BankTree.rows,List.all_append,ok_t7_75,ok_t7_78,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_66 : t7_66.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_66,BankTree.rows,List.all_append,ok_t7_67,ok_t7_74,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_84 : t7_84.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_85 : t7_85.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_83 : t7_83.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_83,BankTree.rows,List.all_append,ok_t7_84,ok_t7_85,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_87 : t7_87.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_88 : t7_88.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_86 : t7_86.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_86,BankTree.rows,List.all_append,ok_t7_87,ok_t7_88,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_82 : t7_82.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_82,BankTree.rows,List.all_append,ok_t7_83,ok_t7_86,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_91 : t7_91.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_92 : t7_92.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_90 : t7_90.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_90,BankTree.rows,List.all_append,ok_t7_91,ok_t7_92,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_94 : t7_94.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_95 : t7_95.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_93 : t7_93.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_93,BankTree.rows,List.all_append,ok_t7_94,ok_t7_95,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_89 : t7_89.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_89,BankTree.rows,List.all_append,ok_t7_90,ok_t7_93,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_81 : t7_81.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_81,BankTree.rows,List.all_append,ok_t7_82,ok_t7_89,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_65 : t7_65.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_65,BankTree.rows,List.all_append,ok_t7_66,ok_t7_81,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_100 : t7_100.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_101 : t7_101.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_99 : t7_99.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_99,BankTree.rows,List.all_append,ok_t7_100,ok_t7_101,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_103 : t7_103.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_104 : t7_104.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_102 : t7_102.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_102,BankTree.rows,List.all_append,ok_t7_103,ok_t7_104,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_98 : t7_98.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_98,BankTree.rows,List.all_append,ok_t7_99,ok_t7_102,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_107 : t7_107.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_108 : t7_108.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_106 : t7_106.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_106,BankTree.rows,List.all_append,ok_t7_107,ok_t7_108,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_110 : t7_110.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_111 : t7_111.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_109 : t7_109.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_109,BankTree.rows,List.all_append,ok_t7_110,ok_t7_111,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_105 : t7_105.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_105,BankTree.rows,List.all_append,ok_t7_106,ok_t7_109,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_97 : t7_97.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_97,BankTree.rows,List.all_append,ok_t7_98,ok_t7_105,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_115 : t7_115.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_116 : t7_116.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_114 : t7_114.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_114,BankTree.rows,List.all_append,ok_t7_115,ok_t7_116,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_118 : t7_118.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_119 : t7_119.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_117 : t7_117.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_117,BankTree.rows,List.all_append,ok_t7_118,ok_t7_119,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_113 : t7_113.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_113,BankTree.rows,List.all_append,ok_t7_114,ok_t7_117,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_122 : t7_122.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_123 : t7_123.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_121 : t7_121.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_121,BankTree.rows,List.all_append,ok_t7_122,ok_t7_123,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_125 : t7_125.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_126 : t7_126.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_124 : t7_124.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_124,BankTree.rows,List.all_append,ok_t7_125,ok_t7_126,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_120 : t7_120.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_120,BankTree.rows,List.all_append,ok_t7_121,ok_t7_124,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_112 : t7_112.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_112,BankTree.rows,List.all_append,ok_t7_113,ok_t7_120,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_96 : t7_96.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_96,BankTree.rows,List.all_append,ok_t7_97,ok_t7_112,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_64 : t7_64.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_64,BankTree.rows,List.all_append,ok_t7_65,ok_t7_96,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t7_0 : t7_0.rows.all (fun z => !(memoSearch trees 7 (8-z.length) z)) = true := by simp only [t7_0,BankTree.rows,List.all_append,ok_t7_1,ok_t7_64,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_6 : t8_6.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_7 : t8_7.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_5 : t8_5.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_5,BankTree.rows,List.all_append,ok_t8_6,ok_t8_7,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_9 : t8_9.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_10 : t8_10.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_8 : t8_8.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_8,BankTree.rows,List.all_append,ok_t8_9,ok_t8_10,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_4 : t8_4.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_4,BankTree.rows,List.all_append,ok_t8_5,ok_t8_8,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_13 : t8_13.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_14 : t8_14.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_12 : t8_12.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_12,BankTree.rows,List.all_append,ok_t8_13,ok_t8_14,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_16 : t8_16.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_17 : t8_17.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_15 : t8_15.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_15,BankTree.rows,List.all_append,ok_t8_16,ok_t8_17,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_11 : t8_11.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_11,BankTree.rows,List.all_append,ok_t8_12,ok_t8_15,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_3 : t8_3.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_3,BankTree.rows,List.all_append,ok_t8_4,ok_t8_11,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_21 : t8_21.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_22 : t8_22.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_20 : t8_20.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_20,BankTree.rows,List.all_append,ok_t8_21,ok_t8_22,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_24 : t8_24.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_25 : t8_25.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_23 : t8_23.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_23,BankTree.rows,List.all_append,ok_t8_24,ok_t8_25,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_19 : t8_19.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_19,BankTree.rows,List.all_append,ok_t8_20,ok_t8_23,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_28 : t8_28.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_29 : t8_29.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_27 : t8_27.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_27,BankTree.rows,List.all_append,ok_t8_28,ok_t8_29,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_31 : t8_31.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_32 : t8_32.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_30 : t8_30.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_30,BankTree.rows,List.all_append,ok_t8_31,ok_t8_32,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_26 : t8_26.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_26,BankTree.rows,List.all_append,ok_t8_27,ok_t8_30,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_18 : t8_18.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_18,BankTree.rows,List.all_append,ok_t8_19,ok_t8_26,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_2 : t8_2.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_2,BankTree.rows,List.all_append,ok_t8_3,ok_t8_18,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_37 : t8_37.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_38 : t8_38.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_36 : t8_36.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_36,BankTree.rows,List.all_append,ok_t8_37,ok_t8_38,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_40 : t8_40.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_41 : t8_41.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_39 : t8_39.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_39,BankTree.rows,List.all_append,ok_t8_40,ok_t8_41,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_35 : t8_35.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_35,BankTree.rows,List.all_append,ok_t8_36,ok_t8_39,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_44 : t8_44.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_45 : t8_45.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_43 : t8_43.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_43,BankTree.rows,List.all_append,ok_t8_44,ok_t8_45,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_47 : t8_47.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_48 : t8_48.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_46 : t8_46.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_46,BankTree.rows,List.all_append,ok_t8_47,ok_t8_48,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_42 : t8_42.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_42,BankTree.rows,List.all_append,ok_t8_43,ok_t8_46,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_34 : t8_34.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_34,BankTree.rows,List.all_append,ok_t8_35,ok_t8_42,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_52 : t8_52.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_53 : t8_53.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_51 : t8_51.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_51,BankTree.rows,List.all_append,ok_t8_52,ok_t8_53,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_55 : t8_55.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_56 : t8_56.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_54 : t8_54.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_54,BankTree.rows,List.all_append,ok_t8_55,ok_t8_56,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_50 : t8_50.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_50,BankTree.rows,List.all_append,ok_t8_51,ok_t8_54,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_59 : t8_59.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_60 : t8_60.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_58 : t8_58.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_58,BankTree.rows,List.all_append,ok_t8_59,ok_t8_60,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_62 : t8_62.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_63 : t8_63.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_61 : t8_61.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_61,BankTree.rows,List.all_append,ok_t8_62,ok_t8_63,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_57 : t8_57.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_57,BankTree.rows,List.all_append,ok_t8_58,ok_t8_61,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_49 : t8_49.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_49,BankTree.rows,List.all_append,ok_t8_50,ok_t8_57,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_33 : t8_33.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_33,BankTree.rows,List.all_append,ok_t8_34,ok_t8_49,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_1 : t8_1.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_1,BankTree.rows,List.all_append,ok_t8_2,ok_t8_33,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_69 : t8_69.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_70 : t8_70.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_68 : t8_68.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_68,BankTree.rows,List.all_append,ok_t8_69,ok_t8_70,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_72 : t8_72.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_73 : t8_73.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_71 : t8_71.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_71,BankTree.rows,List.all_append,ok_t8_72,ok_t8_73,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_67 : t8_67.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_67,BankTree.rows,List.all_append,ok_t8_68,ok_t8_71,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_76 : t8_76.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_77 : t8_77.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_75 : t8_75.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_75,BankTree.rows,List.all_append,ok_t8_76,ok_t8_77,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_79 : t8_79.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_80 : t8_80.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_78 : t8_78.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_78,BankTree.rows,List.all_append,ok_t8_79,ok_t8_80,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_74 : t8_74.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_74,BankTree.rows,List.all_append,ok_t8_75,ok_t8_78,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_66 : t8_66.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_66,BankTree.rows,List.all_append,ok_t8_67,ok_t8_74,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_84 : t8_84.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_85 : t8_85.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_83 : t8_83.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_83,BankTree.rows,List.all_append,ok_t8_84,ok_t8_85,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_87 : t8_87.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_88 : t8_88.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_86 : t8_86.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_86,BankTree.rows,List.all_append,ok_t8_87,ok_t8_88,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_82 : t8_82.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_82,BankTree.rows,List.all_append,ok_t8_83,ok_t8_86,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_91 : t8_91.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_92 : t8_92.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_90 : t8_90.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_90,BankTree.rows,List.all_append,ok_t8_91,ok_t8_92,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_94 : t8_94.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_95 : t8_95.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_93 : t8_93.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_93,BankTree.rows,List.all_append,ok_t8_94,ok_t8_95,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_89 : t8_89.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_89,BankTree.rows,List.all_append,ok_t8_90,ok_t8_93,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_81 : t8_81.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_81,BankTree.rows,List.all_append,ok_t8_82,ok_t8_89,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_65 : t8_65.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_65,BankTree.rows,List.all_append,ok_t8_66,ok_t8_81,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_100 : t8_100.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_101 : t8_101.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_99 : t8_99.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_99,BankTree.rows,List.all_append,ok_t8_100,ok_t8_101,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_103 : t8_103.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_104 : t8_104.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_102 : t8_102.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_102,BankTree.rows,List.all_append,ok_t8_103,ok_t8_104,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_98 : t8_98.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_98,BankTree.rows,List.all_append,ok_t8_99,ok_t8_102,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_107 : t8_107.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_108 : t8_108.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_106 : t8_106.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_106,BankTree.rows,List.all_append,ok_t8_107,ok_t8_108,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_110 : t8_110.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_111 : t8_111.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_109 : t8_109.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_109,BankTree.rows,List.all_append,ok_t8_110,ok_t8_111,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_105 : t8_105.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_105,BankTree.rows,List.all_append,ok_t8_106,ok_t8_109,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_97 : t8_97.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_97,BankTree.rows,List.all_append,ok_t8_98,ok_t8_105,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_115 : t8_115.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_116 : t8_116.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_114 : t8_114.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_114,BankTree.rows,List.all_append,ok_t8_115,ok_t8_116,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_118 : t8_118.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_119 : t8_119.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_117 : t8_117.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_117,BankTree.rows,List.all_append,ok_t8_118,ok_t8_119,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_113 : t8_113.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_113,BankTree.rows,List.all_append,ok_t8_114,ok_t8_117,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_122 : t8_122.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_123 : t8_123.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_121 : t8_121.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_121,BankTree.rows,List.all_append,ok_t8_122,ok_t8_123,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_125 : t8_125.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_126 : t8_126.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_124 : t8_124.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_124,BankTree.rows,List.all_append,ok_t8_125,ok_t8_126,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_120 : t8_120.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_120,BankTree.rows,List.all_append,ok_t8_121,ok_t8_124,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_112 : t8_112.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_112,BankTree.rows,List.all_append,ok_t8_113,ok_t8_120,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_96 : t8_96.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_96,BankTree.rows,List.all_append,ok_t8_97,ok_t8_112,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_64 : t8_64.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_64,BankTree.rows,List.all_append,ok_t8_65,ok_t8_96,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t8_0 : t8_0.rows.all (fun z => !(memoSearch trees 8 (9-z.length) z)) = true := by simp only [t8_0,BankTree.rows,List.all_append,ok_t8_1,ok_t8_64,Bool.true_and]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem ok_t9_0 : t9_0.rows.all (fun z => !(memoSearch trees 9 (10-z.length) z)) = true := by decide +kernel
theorem known0 : Safe 0 (trees 0) := knownSafe trees 0 (by intro j hj; omega) ok_t0_0
theorem known1 : Safe 1 (trees 1) := knownSafe trees 1 (by
    intro j hj
    interval_cases j
    · exact known0) ok_t1_0
theorem known2 : Safe 2 (trees 2) := knownSafe trees 2 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1) ok_t2_0
theorem known3 : Safe 3 (trees 3) := knownSafe trees 3 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2) ok_t3_0
theorem known4 : Safe 4 (trees 4) := knownSafe trees 4 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3) ok_t4_0
theorem known5 : Safe 5 (trees 5) := knownSafe trees 5 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4) ok_t5_0
theorem known6 : Safe 6 (trees 6) := knownSafe trees 6 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4
    · exact known5) ok_t6_0
theorem known7 : Safe 7 (trees 7) := knownSafe trees 7 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4
    · exact known5
    · exact known6) ok_t7_0
theorem known8 : Safe 8 (trees 8) := knownSafe trees 8 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4
    · exact known5
    · exact known6
    · exact known7) ok_t8_0
theorem known9 : Safe 9 (trees 9) := knownSafe trees 9 (by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4
    · exact known5
    · exact known6
    · exact known7
    · exact known8) ok_t9_0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rootCheck : inputs.sublists.all
    (fun z => decide (11 < z.length) || (!(cuts z == -1) || !(memoSearch trees 10 (11-z.length) z))) = true := by decide +kernel
theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 10 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hp : ∀ j < 10, Safe j (trees j) := by
    intro j hj
    interval_cases j
    · exact known0
    · exact known1
    · exact known2
    · exact known3
    · exact known4
    · exact known5
    · exact known6
    · exact known7
    · exact known8
    · exact known9
  have hs := memoSearch_complete trees 10 l (11-l.length) hnd (by omega) (hlS ▸ hl3) hp
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hroot := List.all_eq_true.mp rootCheck l hmem
  have hcov := cuts_full (hlS ▸ hl3)
  have hsize : ¬11 < l.length := by omega
  simpa [hs,hcov,hsize] using hroot

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)) 10) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_53511.Quotient

open PEqualNP.Outside.L_meta_53511.Projection in
theorem PEqualNP.Outside.L_meta_53511 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816751 : ℕ).testBit (6 * u.val + v.val)) 11) := fun h => PEqualNP.Outside.L_meta_53511.Quotient.result (drop0 10 h)

