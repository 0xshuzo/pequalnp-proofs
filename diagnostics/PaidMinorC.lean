import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.Baer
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

def anyRead (pins : Finset (Fin n)) (g : Gate) : Bool :=
  decide (∃ i ∈ pins, reads i.val g = true)

def OnlyAO (gs : List Gate) := ∀ g∈gs,g.op=.and ∨ g.op=.or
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
    OnlyAO gs → OnlyAO acc.2 → OnlyAO (elim n gs acc).2 := by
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

theorem eliminateSet (pins : Finset (Fin n)) (bank : List (Option (Fin m))) (C : Circuit)
    (mono : Monotone2 C) (absent : ∀ i ∈ pins, bank[i.val]? = some none)
    (hasFalse : ∃ x : Fin m → Bool, C.eval (restrict bank x) = false) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + C.gates.countP (anyRead pins) ≤ C.size ∧
      ∀ x : Fin m → Bool, D.eval (List.ofFn x) = C.eval (restrict bank x) := by
  have fan : FanInTwo C := by
    intro g hg; obtain ⟨h,l⟩ := mono g hg
    exact ⟨h.imp_right Or.inl,l⟩
  let initial := layout bank
  let gs := C.gates.map normGate
  let acc := elim m gs (initial, [])
  let S := Finset.univ.filter (fun i : Fin C.gates.length => anyRead pins (C.gates.get i))
  have cardS : C.gates.countP (anyRead pins) = S.card := by
    simpa [S] using List.countP_ofFn (fun i : Fin C.gates.length => C.gates.get i) (anyRead pins)
  have normOk : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok _ (fan _ hg0)
  have penalty := elim_count m (initial, []) gs normOk (S.image Fin.val) (by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hr := (Finset.mem_filter.mp hi).2
    obtain ⟨pin, hip, hread⟩ := of_decide_eq_true hr
    have hab := absent pin hip
    have hp : pin.val < bank.length := (List.getElem?_eq_some_iff.mp hab).1
    have constant : initial.getD pin.val (.inl false) = .inl false := by
      simp [initial,layout,List.getD_eq_getElem?_getD,hab]
    have member : pin.val ∈ (normGate (C.gates.get i)).inputs := by simpa [reads] using hread
    refine ⟨normGate (C.gates.get i), ?_, pin.val, member, ?_, false, ?_⟩
    · simp [gs, i.isLt]
    · have len : initial.length = bank.length := by simp [initial,layout]
      change pin.val < initial.length + i.val
      omega
    · rw [elim_getD m pin.val _ gs _ (by simp [initial,layout,hp])]
      exact constant)
  have count : acc.2.length + C.gates.countP (anyRead pins) ≤ C.size := by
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
  have ao : OnlyAO acc.2 := by
    apply elim_mono m gs _ _ (by simp [OnlyAO])
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    rcases (mono t ht).1 with e|e <;> cases t with | mk op inputs => cases e <;> simp [normGate]
  cases hout : acc.1.getD C.output (.inl false) with
  | inr k =>
    refine ⟨⟨acc.2, k⟩, (fun g hg => ⟨ao g hg,(elim_ok m gs _ (by simp) g hg).2⟩), count, fun x => ?_⟩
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


theorem same_without (pins : Finset (Fin n)) (gs : List Gate)
    (avoid : ∀ g∈gs,∀ i∈pins,i.val∉g.inputs)
    (x y : List Bool) (lx : n≤x.length) (len : x.length=y.length)
    (hx : ∀ i, (∀ p∈pins,p.val≠i) → x.getD i false=y.getD i false) :
    ∀ i, (∀ p∈pins,p.val≠i) → (wiresFrom gs x).getD i false=(wiresFrom gs y).getD i false := by
  induction gs generalizing x y with
  | nil => exact hx
  | cons g gs ih =>
    have sig : (g.inputs.map fun i => x.getD i false)=g.inputs.map fun i => y.getD i false := by
      apply List.map_congr_left; intro i hi
      apply hx; intro p hp eq; exact avoid g (by simp) p hp (eq ▸ hi)
    let z := g.op.eval (g.inputs.map fun i => x.getD i false)
    change ∀ i, _ → (wiresFrom gs (x++[z])).getD i false=(wiresFrom gs (y++[_])).getD i false
    rw [←sig]
    apply ih (fun t ht => avoid t (by simp [ht])) _ _ (by simp;omega) (by simp [len])
    intro i hi
    by_cases eq : i=x.length
    · simp [eq,len,z,List.getD_eq_getElem?_getD]
    · rw [getD_snoc_ne _ _ _ _ eq,getD_snoc_ne _ _ _ _ (by omega)]; exact hx i hi

/-- A paid gate is lost when two physical inputs distinguish the cut, and a surviving
positive input has zero on every bank port selected for pinning. -/
theorem mustRead (pins : Finset (Fin n)) (C : Circuit) (mono : Monotone2 C)
    (x y z : Fin n → Bool) (eq : ∀ i, i∉pins → x i=y i)
    (sep : C.eval (List.ofFn x)≠C.eval (List.ofFn y))
    (nilOn : ∀ i∈pins,z i=false) (yes : C.eval (List.ofFn z)=true) :
    0<C.gates.countP (anyRead pins) := by
  by_contra! none
  have noRead (g : Gate) (hg : g∈C.gates) : anyRead pins g=false := by
    by_contra! h
    have pos := (List.countP_pos_iff.mpr ⟨g,hg,by simpa using h⟩ : 0<C.gates.countP (anyRead pins))
    omega
  have avoid : ∀ g∈C.gates,∀ i∈pins,i.val∉g.inputs := by
    intro g hg i hi mem
    have norm : normGate g=g := by rcases (mono g hg).1 with e|e <;> cases g with | mk op ins => cases e <;> rfl
    have r : reads i.val g=true := by simpa [reads,norm] using mem
    have rhs : anyRead pins g=true := decide_eq_true (show ∃ p∈pins, reads p.val g=true from ⟨i,hi,r⟩)
    rw [noRead g hg] at rhs; contradiction
  by_cases raw : ∃ p∈pins,p.val=C.output
  · obtain ⟨p,hp,out⟩ := raw
    have pre := wiresFrom_prefix C.gates (List.ofFn z)
    obtain ⟨t,ht,_⟩ := pre
    change (wiresFrom C.gates (List.ofFn z)).getD C.output false=true at yes
    rw [ht,←out,List.getD_append _ _ _ _ (by simp),List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn] at yes
    exact Bool.noConfusion ((nilOn p hp).symm.trans yes)
  · apply sep
    apply same_without pins C.gates avoid _ _ (by simp) (by simp) _ C.output (fun p hp e => raw ⟨p,hp,e⟩)
    intro i hi
    by_cases h : i<n
    · rw [List.getD_eq_getElem _ _ (by simpa using h),List.getD_eq_getElem _ _ (by simpa using h)]
      simpa only [List.getElem_ofFn] using eq ⟨i,h⟩ (fun m => hi ⟨i,h⟩ m rfl)
    · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
end PEqualNP.Outside.L_meta_9743.Baer




namespace PEqualNP.Outside.L_meta_9743.LocalCables
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev R := Fin 28
abbrev K := Fin 14
def nbr (p j : Nat) : Bool :=
  decide ((7≤j ∧ j<14 ∧ ((p+14-(j-7))%7=0 ∨ (p+14-(j-7))%7=1 ∨ (p+14-(j-7))%7=3)) ∨
    (14≤j ∧ j<28 ∧ (j-14)/2=p))
def paid (o : Bool) (a b : R) : Bool :=
  decide (a.val<7 ∨ b.val<7 ∨ (a.val<14 ∧ b.val<14)) ||
     (!o && (List.finRange 7).any (fun p => nbr p.val a.val && nbr p.val b.val))
def flag (o a b : Bool) := if o then a && b else a || b
def pinned (n : Nat) (a : R) := decide (14≤a.val ∧ a.val<14+n)
def lo (k : K) (a : R) := if a.val<7 then decide (a.val=k.val/2) else
  !(pinned k.val a) && !(nbr (k.val/2) a.val)
def hi (k : K) (a : R) := lo k a || decide (a.val=14+k.val)
inductive W where
  | zero
  | raw (a : R)
  | gate (o : Bool) (a b : R)
  deriving DecidableEq, Repr
def W.ev (v : R→Bool) : W → Bool
  | .zero => false
  | .raw i => v i
  | .gate o a b => flag o (v a) (v b)
def W.old (n : Nat) : W → Bool
  | .zero => true
  | .raw i => pinned n i
  | .gate o a b => if o then pinned n a || pinned n b else pinned n a && pinned n b
def W.free : W → Bool
  | .gate o a b => !(paid o a b)
  | _ => true
def clean (n : Nat) (x : R→Bool) := ∀ i, pinned n i=true → x i=false
theorem muted {x : R→Bool} {w : W} (h : clean n x) (d : w.old n=true) : w.ev x=false := by
  cases w with
  | zero => rfl
  | raw i => exact h i d
  | gate o a b =>
    have da := h a
    have db := h b
    cases o <;> cases ha : pinned n a <;> cases hb : pinned n b <;> simp_all [W.old,W.ev,flag]
def stepOK (k : K) (w : W) : Bool := !w.free || w.old (k.val+1) || decide (w.ev (lo k)=w.ev (hi k))
def live (x : R→Bool) := ∃ p : Fin 7, ∃ a : R,nbr p.val a.val=true ∧ x ⟨p.val,by omega⟩=true ∧ x a=true
instance (x : R→Bool) : Decidable (live x) := by unfold live; infer_instance
def witness (i : R) := decide (i.val=0 ∨ i.val=7)
def test (k : K) := clean k.val (lo k) ∧ clean k.val (hi k) ∧ ¬live (lo k) ∧ live (hi k)
instance (k : K) : Decidable (test k) := by unfold test clean; infer_instance
set_option maxRecDepth 80000
set_option maxHeartbeats 1600000
theorem data : ∀ k : K,test k := by decide +kernel
theorem survivor : live witness ∧ ∀ k : K,clean (k.val+1) witness := by unfold clean; decide +kernel
theorem rawOK : ∀ (k : K) (a : R),stepOK k (.raw a)=true := by decide +kernel
theorem table0true : ∀ a b : R, stepOK 0 (.gate true a b)=true := by decide +kernel
theorem table0false : ∀ a b : R, stepOK 0 (.gate false a b)=true := by decide +kernel
theorem table1true : ∀ a b : R, stepOK 1 (.gate true a b)=true := by decide +kernel
theorem table1false : ∀ a b : R, stepOK 1 (.gate false a b)=true := by decide +kernel
theorem table2true : ∀ a b : R, stepOK 2 (.gate true a b)=true := by decide +kernel
theorem table2false : ∀ a b : R, stepOK 2 (.gate false a b)=true := by decide +kernel
theorem table3true : ∀ a b : R, stepOK 3 (.gate true a b)=true := by decide +kernel
theorem table3false : ∀ a b : R, stepOK 3 (.gate false a b)=true := by decide +kernel
theorem table4true : ∀ a b : R, stepOK 4 (.gate true a b)=true := by decide +kernel
theorem table4false : ∀ a b : R, stepOK 4 (.gate false a b)=true := by decide +kernel
theorem table5true : ∀ a b : R, stepOK 5 (.gate true a b)=true := by decide +kernel
theorem table5false : ∀ a b : R, stepOK 5 (.gate false a b)=true := by decide +kernel
theorem table6true : ∀ a b : R, stepOK 6 (.gate true a b)=true := by decide +kernel
theorem table6false : ∀ a b : R, stepOK 6 (.gate false a b)=true := by decide +kernel
theorem table7true : ∀ a b : R, stepOK 7 (.gate true a b)=true := by decide +kernel
theorem table7false : ∀ a b : R, stepOK 7 (.gate false a b)=true := by decide +kernel
theorem table8true : ∀ a b : R, stepOK 8 (.gate true a b)=true := by decide +kernel
theorem table8false : ∀ a b : R, stepOK 8 (.gate false a b)=true := by decide +kernel
theorem table9true : ∀ a b : R, stepOK 9 (.gate true a b)=true := by decide +kernel
theorem table9false : ∀ a b : R, stepOK 9 (.gate false a b)=true := by decide +kernel
theorem table10true : ∀ a b : R, stepOK 10 (.gate true a b)=true := by decide +kernel
theorem table10false : ∀ a b : R, stepOK 10 (.gate false a b)=true := by decide +kernel
theorem table11true : ∀ a b : R, stepOK 11 (.gate true a b)=true := by decide +kernel
theorem table11false : ∀ a b : R, stepOK 11 (.gate false a b)=true := by decide +kernel
theorem table12true : ∀ a b : R, stepOK 12 (.gate true a b)=true := by decide +kernel
theorem table12false : ∀ a b : R, stepOK 12 (.gate false a b)=true := by decide +kernel
theorem table13true : ∀ a b : R, stepOK 13 (.gate true a b)=true := by decide +kernel
theorem table13false : ∀ a b : R, stepOK 13 (.gate false a b)=true := by decide +kernel
theorem table (k : K) (w : W) : stepOK k w=true := by
  cases w with
  | zero => rfl
  | raw a => exact rawOK k a
  | gate o a b =>
    fin_cases k <;> cases o
    · exact table0false a b
    · exact table0true a b
    · exact table1false a b
    · exact table1true a b
    · exact table2false a b
    · exact table2true a b
    · exact table3false a b
    · exact table3true a b
    · exact table4false a b
    · exact table4true a b
    · exact table5false a b
    · exact table5true a b
    · exact table6false a b
    · exact table6true a b
    · exact table7false a b
    · exact table7true a b
    · exact table8false a b
    · exact table8true a b
    · exact table9false a b
    · exact table9true a b
    · exact table10false a b
    · exact table10true a b
    · exact table11false a b
    · exact table11true a b
    · exact table12false a b
    · exact table12true a b
    · exact table13false a b
    · exact table13true a b

theorem agrees {w : W} (free : w.free=true) {k : K} (outside : w.old (k.val+1)≠true) :
    w.ev (lo k)=w.ev (hi k) := by
  have got := table k w
  simpa [stepOK,free,Bool.eq_false_iff.mpr outside] using got
end PEqualNP.Outside.L_meta_9743.LocalCables
namespace PEqualNP.Outside.L_meta_9743.LocalCables
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9743.Baer
def Fano (x : Fin 14→Bool) := ∃ p l : Fin 7,(p=l ∨ p=l+1 ∨ p=l+3) ∧
  x (Fin.castAdd 7 p)=true ∧ x (Fin.natAdd 7 l)=true
def want (n : Nat) (x : R→Bool) :=
  ∃ p : Fin 7, ∃ a : R,a.val<14+n ∧ nbr p.val a.val=true ∧ x ⟨p.val,by omega⟩=true ∧ x a=true
instance (n : Nat) (x : R→Bool) : Decidable (want n x) := by unfold want; infer_instance
theorem tests : ∀ (n : Fin 15) (k : K), k.val<n.val →
    ¬want n.val (lo k) ∧ want n.val (hi k) := by decide +kernel
theorem retained : ∀ n : Fin 15,want n.val witness := by decide +kernel
def board (stock : Fin m → W) (x : R→Bool) (j : Fin m) := (stock j).ev x
def Good (stock : Fin m → W) (n k : Nat) (C : Circuit) :=
  ∀ x, clean k x → (C.eval (List.ofFn (board stock x))=true ↔ want n x)
def cut (a : R) : Option (Fin 14) := if h : a.val<14 then some ⟨a.val,h⟩ else none
def lift (x : Fin 14→Bool) (a : R) := (cut a).elim false x
def tailPort : W → Option (Fin 14)
  | .zero => none
  | .raw a => cut a
  | .gate o a b => if o then none else match cut a with
      | some i => some i
      | none => cut b
theorem corePort {w : W} (h : w.free=true) (x : Fin 14→Bool) :
    w.ev (lift x) = (tailPort w).elim false x := by
  cases w with
  | zero => rfl
  | raw a => rfl
  | gate o a b =>
    by_cases ha : a.val<14
    · by_cases hb : b.val<14
      · simp [W.free,paid,ha,hb] at h
      · cases o <;> simp [W.ev,lift,flag,tailPort,cut,ha,hb]
    · by_cases hb : b.val<14 <;> cases o <;> simp [W.ev,lift,flag,tailPort,cut,ha,hb]
theorem cleanLift (n : Nat) (x : Fin 14→Bool) : clean n (lift x) := by
  intro i h
  have d : (14 ≤ i.val) ∧ (i.val < 14+n) := of_decide_eq_true h
  simp [lift,cut,not_lt.mpr d.1]
theorem form : ∀ (p : Fin 7) (b : Fin 14),nbr p.val b.val=true ↔
    ∃ i : Fin 7,b=Fin.natAdd 7 i ∧ (p=i ∨ p=i+1 ∨ p=i+3) := by decide +kernel
theorem coreTarget (n : Nat) (x : Fin 14→Bool) : want n (lift x) ↔ Fano x := by
  have pointValue (p : Fin 7) : lift x ⟨p.val,by omega⟩ = x (Fin.castAdd 7 p) := by
    have h : p.val < 14 := by omega
    have e : (⟨p.val,h⟩ : Fin 14) = Fin.castAdd 7 p := Fin.ext (by simp)
    change (if ht : p.val<14 then some (⟨p.val,ht⟩ : Fin 14) else none).elim false x = _
    rw [dif_pos h]; exact congrArg x e
  constructor
  · rintro ⟨p,a,_,arc,on,ay⟩
    by_cases h : a.val<14
    · let i : Fin 14 := ⟨a.val,h⟩
      obtain ⟨l,eq,edge⟩ := (form p i).mp arc
      refine ⟨p,l,edge,?_,?_⟩
      · exact (pointValue p).symm.trans on
      · have av : x i=true := by simpa [lift,cut,h,i] using ay
        exact eq ▸ av
    · simp [lift,cut,h] at ay
  · rintro ⟨p,l,e,pa,lb⟩
    let i := Fin.natAdd 7 l
    let a : R := ⟨i.val,by have := i.isLt; omega⟩
    refine ⟨p,a,(by have := i.isLt; dsimp [a]; omega), (form p i).mpr ⟨l,rfl,e⟩,?_,?_⟩
    · exact (pointValue p).trans pa
    · have eq : lift x a=x i := by
        change (if h : i.val<14 then some (⟨i.val,h⟩ : Fin 14) else none).elim false x = _
        rw [dif_pos i.isLt]; rfl
      exact eq.trans lb
def clear {m} (S : Finset (Fin m)) (i : Fin m) : Option (Fin m) := if i∈S then none else some i
lemma restricted {m d} (r : Fin m→Option (Fin d)) (y : Fin d→Bool) :
    restrict (List.ofFn r) y=List.ofFn (fun i => (r i).elim false y) := by
  simp [restrict,List.map_ofFn,Function.comp_def]
lemma fixed {m} (S : Finset (Fin m)) (y : Fin m→Bool) (h : ∀i∈S,y i=false) :
    restrict (List.ofFn (clear S)) y=List.ofFn y := by
  rw [restricted]; apply congrArg List.ofFn; funext i
  by_cases hi : i∈S
  · simpa [clear,hi] using (h i hi).symm
  · simp [clear,hi]
theorem step (stock : Fin m→W) (free : ∀ i,(stock i).free=true) (n : Fin 15)
    (k : K) (before : k.val<n.val) (C : Circuit) (hm : Monotone2 C) (good : Good stock n.val k.val C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1≤C.size ∧ Good stock n.val (k.val+1) D := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => (stock i).old (k.val+1)=true)
  have silent (x) (hx : clean (k.val+1) x) (i) (hi : i∈S) : board stock x i=false :=
    muted hx (Finset.mem_filter.mp hi).2
  have sep : C.eval (List.ofFn (board stock (lo k)))≠C.eval (List.ofFn (board stock (hi k))) :=
    fun e => (tests n k before).1 ((good _ (data k).1).mp (e.trans ((good _ (data k).2.1).mpr (tests n k before).2)))
  have old {x} (h : clean (k.val+1) x) : clean k.val x := by
    intro i hi
    apply h
    have a : (14 ≤ i.val) ∧ (i.val < 14+k.val) := of_decide_eq_true hi
    apply decide_eq_true; omega
  have read := mustRead S C hm (board stock (lo k)) (board stock (hi k)) (board stock witness)
    (by intro i h; apply agrees (free i); intro d; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩))
    sep (silent witness (survivor.2 k)) ((good _ (old (survivor.2 k))).mpr (retained n))
  let zero : R→Bool := fun _ => false
  have h0 : clean (k.val+1) zero := by intro j _; rfl
  have off : C.eval (List.ofFn (board stock zero))=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,_,_,_,v,_⟩ := (good _ (old h0)).mp yes
    exact Bool.noConfusion v
  have absent (i) (hi : i∈S) : (List.ofFn (clear S))[i.val]?=some none := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
    change some (clear S i)=some none
    exact congrArg some (if_pos hi)
  obtain ⟨D,hmD,sz,ev⟩ := eliminateSet S (List.ofFn (clear S)) C hm absent
    ⟨board stock zero,by rw [fixed _ _ (silent _ h0)];exact off⟩
  refine ⟨D,hmD,by omega,?_⟩
  intro x hx
  rw [ev,fixed _ _ (silent _ hx)]
  exact good _ (old hx)
theorem project (stock : Fin m → W) (free : ∀ i,(stock i).free=true) (n : Fin 15) (C : Circuit)
    (hm : Monotone2 C) (right : Good stock n.val 0 C) :
    ∃ D : Circuit,Monotone2 D ∧ D.size+n.val≤C.size ∧
      ∀ x : Fin 14→Bool,D.eval (List.ofFn x)=true ↔ Fano x := by
  have descend (i : Nat) (hi : i≤n.val) : ∃ A : Circuit, Monotone2 A ∧ A.size+i≤C.size ∧ Good stock n.val i A := by
    induction i with
    | zero => exact ⟨C,hm,by simp,right⟩
    | succ i ih =>
      obtain ⟨A,hmA,sz,ok⟩ := ih (by omega)
      obtain ⟨B,hmB,szB,comp⟩ := step stock free n ⟨i,by have := n.isLt;omega⟩ (by change i<n.val;omega) A hmA ok
      exact ⟨B,hmB,by omega,comp⟩
  obtain ⟨A,hmA,sz,ok⟩ := descend n.val le_rfl
  have eq (x : Fin 14→Bool) : restrict (List.ofFn (fun i => tailPort (stock i))) x=List.ofFn (board stock (lift x)) := by
    rw [restricted];apply congrArg List.ofFn;funext i;exact (corePort (free i) x).symm
  let blank : Fin 14→Bool := fun _ => false
  have off : A.eval (restrict (List.ofFn fun i => tailPort (stock i)) blank)=false := by
    rw [eq];apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,_,_,h,_⟩ := (coreTarget _ _).mp ((ok _ (cleanLift _ _)).mp yes)
    exact Bool.noConfusion h
  obtain ⟨D,hmD,szD,ev⟩ := eliminateSet (∅ : Finset (Fin m)) (List.ofFn fun i => tailPort (stock i)) A hmA
    (fun i hi => (Finset.notMem_empty i hi).elim) ⟨blank,off⟩
  refine ⟨D,hmD,by omega,?_⟩
  intro x
  rw [ev,eq];exact (ok _ (cleanLift _ _)).trans (coreTarget _ _)
end PEqualNP.Outside.L_meta_9743.LocalCables
namespace PEqualNP.Outside.L_meta_9743.Baer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem oneInsert {n} (j a b : Fin n) (op : Bool) (C : Circuit) (hm : Monotone2 C) :
    ∃ D : Circuit,Monotone2 D ∧ D.size≤C.size+1 ∧ ∀ x : Fin n→Bool,
      D.eval (List.ofFn x)=C.eval (List.ofFn (fun i =>
        if i=j then (if op then x a && x b else x a || x b) else x i)) := by
  let route : Fin n → Option (Fin (n+1)) := fun i =>
    some (if i=j then Fin.last n else Fin.castSucc i)
  have index (x : Fin (n+1)→Bool) :
      restrict (List.ofFn route) x=List.ofFn (fun i : Fin n =>
        if i=j then x (Fin.last n) else x (Fin.castSucc i)) := by
    simp only [restrict,List.map_ofFn]
    apply congrArg List.ofFn; funext i
    by_cases eq : i=j <;> simp [Function.comp_def,route,eq]
  -- If the suffix is constant true, its original tape is already a representation.
  by_cases hf : ∃ y : Fin (n+1)→Bool, C.eval (restrict (List.ofFn route) y)=false
  · obtain ⟨B,mb,sz,ev⟩ := eliminateSet (∅ : Finset (Fin n)) (List.ofFn route) C hm
        (fun _ mem => (Finset.notMem_empty _ mem).elim) hf
    let g : Gate := ⟨if op then .and else .or,[a.val,b.val]⟩
    let D : Circuit := ⟨g::B.gates,B.output⟩
    refine ⟨D,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|later
      · cases op <;> simp [g]
      · exact mb w later
    · change B.gates.length+1≤C.size+1
      have bound : B.gates.length≤C.size := by change B.gates.length+_≤C.size at sz; omega
      omega
    · intro x
      let h := if op then x a && x b else x a || x b
      let vals : List Bool := List.ofFn x ++ [h]
      let z : Fin (n+1)→Bool := fun i => vals.getD i.val false
      have zeq : List.ofFn z=vals := by
        apply List.ext_getElem
        · simp [vals]
        · intro i hi hj
          rw [List.getElem_ofFn]; exact List.getD_eq_getElem vals false hj
      have early (i : Fin n) : z (Fin.castSucc i)=x i := by
        change (List.ofFn x ++ [h]).getD i.val false=x i
        rw [List.getD_append _ _ _ _ (by simpa using i.isLt),List.getD_eq_getElem (List.ofFn x) false (by simpa using i.isLt),List.getElem_ofFn]
      have atLast : z (Fin.last n)=h := by
        change (List.ofFn x ++ [h]).getD n false=h
        have pos := getD_snoc_eq (List.ofFn x) h false
        simpa using pos
      have rd (t : Fin n) : (List.ofFn x).getD t.val false=x t := by
        rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using t.isLt),List.getElem_ofFn]
      have gate : g.op.eval (g.inputs.map (fun i => (List.ofFn x).getD i false))=h := by
        cases op <;> simp [g,h,GateOp.eval,rd a,rd b]
      have result := ev z
      rw [index] at result
      change (wiresFrom B.gates (List.ofFn x ++ [g.op.eval (g.inputs.map (fun i => (List.ofFn x).getD i false))])).getD B.output false=_
      rw [gate]
      change (wiresFrom B.gates vals).getD B.output false=_
      rw [←zeq]
      change B.eval (List.ofFn z)=_
      simpa only [early,atLast,h] using result
  · have constant (u : Fin n→Bool) : C.eval (List.ofFn u)=true := by
      let z : Fin (n+1)→Bool := fun i => if h : i.val<n then u ⟨i.val,h⟩ else u j
      have same : restrict (List.ofFn route) z=List.ofFn u := by
        rw [index]; apply congrArg List.ofFn; funext i
        by_cases eq : i=j <;> simp [z,eq,i.isLt]
      cases no : C.eval (List.ofFn u) with
      | true => rfl
      | false => exact (hf ⟨z,by rwa [same]⟩).elim
    exact ⟨C,hm,by omega,fun x => (constant x).trans (constant _).symm⟩
end PEqualNP.Outside.L_meta_9743.Baer
namespace PEqualNP.Outside.L_meta_9743.LocalCables
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9743.Baer
def badSet (stock : Fin m→W) := Finset.univ.filter (fun i => (stock i).free=false)
def routed (stock : Fin m→W) := ∀ j o a b, stock j=.gate o a b →
   ∃ u v, stock u=.raw a ∧ stock v=.raw b
theorem buyAll (stock : Fin m→W) (route : routed stock) (n : Fin 15)
    (C : Circuit) (mono : Monotone2 C) (good : Good stock n.val 0 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+n.val≤C.size+(badSet stock).card ∧
      ∀ x : Fin 14→Bool,D.eval (List.ofFn x)=true ↔ Fano x := by
  classical
  generalize he : (badSet stock).card=k
  induction k generalizing stock C with
  | zero =>
    have empty : badSet stock=∅ := Finset.card_eq_zero.mp he
    have free (i : Fin m) : (stock i).free=true := by
      cases h : (stock i).free with
      | true => rfl
      | false =>
        have mem : i∈badSet stock := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [empty] at mem; exact (Finset.notMem_empty i mem).elim
    simpa using project stock free n C mono good
  | succ k ih =>
    have pos : 0<(badSet stock).card := by omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    have unf : (stock j).free=false := (Finset.mem_filter.mp hj).2
    have isGate : ∃ o a b,stock j=.gate o a b := by
      cases e : stock j with
      | zero => simp [e,W.free] at unf
      | raw a => simp [e,W.free] at unf
      | gate o a b => exact ⟨o,a,b,rfl⟩
    obtain ⟨op,a,b,wire⟩ := isGate
    obtain ⟨u,v,hu,hv⟩ := route j op a b wire
    let fresh : Fin m → W := fun i => if i=j then .zero else stock i
    have unchanged {i : Fin m} {z : R} (raw : stock i=.raw z) : fresh i=.raw z := by
      have ne : i≠j := by rintro rfl; rw [wire] at raw; contradiction
      simpa [fresh,ne] using raw
    have hr : routed fresh := by
      intro i o l r h
      by_cases eq : i=j
      · simp [fresh,eq] at h
      · obtain ⟨z,w,hz,hw⟩ := route i o l r (by simpa [fresh,eq] using h)
        exact ⟨z,w,unchanged hz,unchanged hw⟩
    have eqs : badSet fresh=(badSet stock).erase j := by
      ext i; by_cases h : i=j
      · subst i
        constructor
        · intro hjf
          have hh : (fresh j).free = false := (Finset.mem_filter.mp hjf).2
          have zero : fresh j = W.zero := by simp [fresh]
          rw [zero] at hh
          exact Bool.noConfusion hh
        · intro h
          exact (Finset.ne_of_mem_erase h rfl).elim
      · simp [h,badSet,fresh]
    have dec : (badSet fresh).card=k := by rw [eqs,Finset.card_erase_of_mem hj,he]; omega
    obtain ⟨A,hm,sz,ev⟩ := oneInsert j u v op C mono
    have comp : Good fresh n.val 0 A := by
      intro x hx
      rw [ev]
      have same : (fun i : Fin m => if i=j then (if op then board fresh x u && board fresh x v else board fresh x u || board fresh x v) else board fresh x i)=board stock x := by
        funext i
        by_cases eq : i=j
        · subst i
          simp [board,unchanged hu,unchanged hv,wire,W.ev,flag]
        · simp [eq,board,fresh]
      rw [same]; exact good _ hx
    obtain ⟨D,hmD,szD,val⟩ := ih fresh hr A hm comp dec
    exact ⟨D,hmD,by omega,val⟩
end PEqualNP.Outside.L_meta_9743.LocalCables
