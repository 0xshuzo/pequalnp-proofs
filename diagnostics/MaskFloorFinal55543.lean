import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55543.Packed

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




def A : Nat := 110
def U : Nat := 2^A-1
def M : Nat := 2^(2*A)-1
def Y : Nat := U <<< A
def samplePairs : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 0), (0, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 5), (4, 4), (4, 5), (5, 5), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 3), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (1, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (2, 5), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4)]
def pairCode (p : Fin 6 × Fin 6) : Nat := 2^p.1.val ||| 2^p.2.val
def points := samplePairs.map pairCode
def xs : List Nat := [((67108863 * 2^62 + 4611405368890491648) * 2^62 + 3462145515300326403),(((15 * 2^62 + 4611686018360279040) * 2^62 + 1650879628801) * 2^62 + 2312605012173264902),(((16777200 * 2^62 + 70300024700928) * 2^62 + 287955504693516294) * 2^62 + 27048011838283800),(((17163091968 * 2^62 + 71987225293750335) * 2^62 + 4323484257522575386) * 2^62 + 117208051299229800),(((17163091968 * 2^62 + 65472) * 2^62 + 111159228339301) * 2^62 + 455308199277777300),(((16760847 * 2^62 + 4539628424456503296) * 2^62 + 228921975193808) * 2^62 + 937664410393838400)]
def input (i j : Fin 6) : Fin 6→Bool := fun a => decide (a=i ∨ a=j)
def reference (x : Fin 6→Bool) : Bool := decide (∃ i j : Fin 6,x=input i j ∧ (4344764:Nat).testBit (6*min i.val j.val+max i.val j.val)=true)
theorem rowCode : ∀i j : Fin 6,pt 6 (pairCode (i,j))=input i j := by decide +kernel
theorem correctRow : ∀i j : Fin 6,reference (input i j)=(4344764:Nat).testBit (6*min i.val j.val+max i.val j.val) := by decide +kernel

theorem agree {f g : BFn 6} (ps : List Nat) (h : ∀v∈ps, f (pt 6 v)=g (pt 6 v)) : encL f ps=encL g ps := by
  induction ps with
  | nil => rfl
  | cons a r ih =>
    simp only [encL]
    rw [h a (by simp),ih (fun v hv=>h v (by simp [hv]))]

def fd (w:Nat) := (w ^^^ (w >>> A)) &&& U
def ff (w:Nat) := (w >>> A) &&& (w ^^^ U) &&& U
def counts (ws:List Nat) : Nat×Nat := ws.foldl (fun (a:Nat×Nat) w=>
  let d:=fd w
  (a.1 ||| d, a.2 ||| (a.1 &&& d))) (0,0)
def monoCuts (ws:List Nat) := ws.foldl (fun a w=>a ||| ff w) 0
def guardOne (t : Nat) (ws : List Nat) (pd pm : List (Nat×Nat)) :=
  !(prsOK M Y pd pm) || via Y pd pm t ws
theorem guardOne_sound {t ws} (h:NatRun M Y t ws) (pd pm) : guardOne t ws pd pm=true := by
  by_cases ok : prsOK M Y pd pm=true
  · simp [guardOne,ok,via_sound ok h]
  · simp [guardOne,ok]

def guardFour (t : Nat) (ws : List Nat) (u v:Nat) : Bool :=
  let b:=probe (A+u) u (A+v) v
  if b M=(true,true,true,true) ∧ b Y=(true,false,true,false) then
    Nat.ble (ws.length+ucost (ucalc (ws.map b))) (t+1)
  else true
theorem guardFour_sound {t ws} (h:NatRun M Y t ws) (u v) : guardFour t ws u v=true := by
  unfold guardFour
  dsimp only
  split
  · rename_i hh
    exact Nat.ble_eq.mpr (probe_run h _ _ _ _ hh.1 hh.2)
  · rfl

def pairTest (t : Nat) (ws : List Nat) : Bool :=
  if ws.length>t+1 then false else
  let c:=counts ws
  if c.1≠U then guardOne t ws [(A,2^Nat.log2 (c.1 ^^^ U))] []
  else if ws.length=t+1 then
    let miss:=monoCuts ws ^^^ U
    if miss=0 then true else
    let i:=Nat.log2 miss
    guardOne t ws [] [(i,2^(A+i))]
  else if ws.length=t then
    ws.all fun w=>
      let ttl:=fd w &&& (c.2 ^^^ U)
      let y:=ttl &&& ff w
      let n:=ttl ^^^ y
      if y=0 ∨ n=0 then true else guardFour t ws (Nat.log2 y) (Nat.log2 n)
  else true
theorem pairTest_sound {t ws} (h:NatRun M Y t ws) : pairTest t ws=true := by
  have room:=run_len h
  unfold pairTest
  simp only [show ¬ws.length>t+1 by omega, if_false]
  try dsimp only
  split
  · exact guardOne_sound h _ _
  · split
    · try dsimp only
      split
      · rfl
      · exact guardOne_sound h _ _
    · split
      · apply List.all_eq_true.mpr
        intro w _
        try dsimp only
        split
        · rfl
        · exact guardFour_sound h _ _
      · rfl

def search : Nat→List Nat→Bool
  | 0, ws=>ws==[Y]
  | k+1,ws=>pairTest (k+1) ws && next M (k+2-ws.length) ws (fun _ t=>search k t)
theorem search_sound {k ws} (h : NatRun M Y k ws) : search k ws=true := by
  induction k generalizing ws with
  | zero => rw [zero_done h rfl]; simp [search]
  | succ k ih =>
    simp only [search,Bool.and_eq_true]
    refine ⟨pairTest_sound h,?_⟩
    apply next_complete h k rfl ws (List.Perm.refl _)
    intro _ b hb
    exact ih hb

theorem obligation (cap : Nat) (check : xs.sublists.all (fun u => !(search cap u))=true) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size≤cap ∧
    ∀i j : Fin 6,C.eval (List.ofFn (input i j))=(4344764:Nat).testBit (6*min i.val j.val+max i.val j.val)) := by
  rintro ⟨C,fan,cost,hr⟩
  let f : BFn 6 := fun x=>C.eval (List.ofFn x)
  have rep (i j : Fin 6) : f (input i j)=reference (input i j) := (hr i j).trans (correctRow i j).symm
  have ev : encL f points=Y := by
    calc
      encL f points=encL reference points := by
        apply agree
        intro v hv
        obtain ⟨⟨i,j⟩,_,rfl⟩:=List.mem_map.mp hv
        rw [rowCode,rep]
      _=Y := by decide +kernel
  have nonc : ∃x y : Fin 6→Bool, f x≠f y := ⟨input 0 0,input 0 2,by rw [rep,rep]; decide +kernel⟩
  have sz : HasCircuitSize 6 f cap := ⟨C,fan,cost,fun _=>rfl⟩
  obtain ⟨length,le,ws,hsub,hrun⟩:=exists_run f nonc cap sz
  have ms : M=2^points.length-1 := by decide +kernel
  have raw : (List.ofFn fun (i:Fin 6) => (fun x:Fin 6→Bool=>x i)).map (fun a=>encL a points)=xs := by decide +kernel
  have hr' : NatRun M (encL f points) length (ws.map (fun a=>encL a points)) :=
    Run.map (fun a=>encL a points) (fun a=>by rw [ms]; exact encL_inv a points)
      (fun a b=>encL_and a b points) (fun a b=>encL_or a b points) hrun
  rw [ev] at hr'
  have sub : (ws.map (fun a=>encL a points)).Sublist xs := by rw [←raw]; exact hsub.map _
  have hr0:=List.all_eq_true.mp check _ (List.mem_sublists.mpr sub)
  cases eq : ws.map (fun a=>encL a points) with
  | nil => rw [eq] at hr'; exact run_nil hr'
  | cons a tl =>
    rw [eq] at hr' hr0
    have h:=search_sound (extend_run hr' le)
    simp [h] at hr0


def directions : List Nat → Nat
  | [] => 0
  | w::r => ((w >>> A) &&& (w ^^^ U)) ||| directions r

theorem directions_on (i : Nat) (hu : U.testBit i=true) :
    ∀ (ws : List Nat) (w : Nat),w∈ws → w.testBit (A+i)=true →
    w.testBit i=false → (directions ws).testBit i=true := by
  intro ws
  induction ws with
  | nil => simp
  | cons v r ih =>
    intro w hw hp hn
    rcases List.mem_cons.mp hw with h | h
    · subst v
      simp [directions,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hu,hp,hn]
    · simp [directions,Nat.testBit_or,ih w h hp hn]

theorem topBits (i : Nat) (hi:U.testBit i=true) : Y.testBit (A+i)=true ∧ Y.testBit i=false := by
  by_cases h : i<A
  · exact (show ∀j : Fin A,Y.testBit (A+j.val)=true ∧ Y.testBit j.val=false by decide +kernel) ⟨i,h⟩
  · have bound : U < 2^i := lt_of_lt_of_le (show U < 2^A by decide +kernel)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
    have hh := Nat.testBit_eq_false_of_lt bound
    simp_all

theorem directions_ok {t ws} (h : NatRun M Y t ws) (size : ws.length=t+1) :
    Nat.beq (U &&& directions ws) U=true := by
  apply land_of
  intro i hi
  obtain ⟨hp,hn⟩:=topBits i hi
  by_contra hc
  have ord (w) (hw:w∈ws) : w.testBit (A+i) ≤ w.testBit i := by
    cases x:w.testBit (A+i)
    · exact Bool.false_le _
    · cases y:w.testBit i
      · exact absurd (directions_on i hi ws w hw x y) hc
      · exact le_refl _
  have contra:=bits_le h size (A+i) i ord
  rw [hp,hn] at contra
  exact absurd contra (by decide)

def cheaper (t : Nat) (ws : List Nat) : Bool :=
  if ws.length>t+1 then false else
  if ws.length=t+1 then Nat.beq (U &&& directions ws) U else
  if !(distOK [(A,U)] ws) then false else
  if ws.length=t then
    let twice := (counts ws).2
    ws.all fun w =>
      let unique := fd w &&& (twice ^^^ U)
      let y := unique &&& ff w
      let n := unique ^^^ y
      if y=0 ∨ n=0 then true else guardFour t ws (Nat.log2 y) (Nat.log2 n)
  else true

theorem cheaper_sound {t ws} (h:NatRun M Y t ws) : cheaper t ws=true := by
  have room:=run_len h
  have test:=via_sound (m:=M) (y:=Y) (pD:=[(A,U)]) (pM:=[]) (by decide +kernel) h
  simp only [via,Bool.and_eq_true] at test
  have dd : distOK [(A,U)] ws=true := test.1.2
  unfold cheaper
  simp only [show ¬ws.length>t+1 by omega,if_false,dd]
  split
  · exact directions_ok h (by assumption)
  · try simp only [Bool.not_true, Bool.false_eq_true,if_false]
    split
    · apply List.all_eq_true.mpr
      intro w _
      try dsimp only
      split
      · rfl
      · exact guardFour_sound h _ _
    · rfl

def expand (T : BT) : Nat → List Nat → Bool
  | 0,ws => ws==[Y]
  | k+1,ws => next M (k+2-ws.length) ws (fun _ u =>
    cheaper k u && !T.mem (k :: isort u) && expand T k u)

def tableTest (T : BT) : List Nat → Bool
  | [] => false
  | k::ws => !(expand T k ws)

theorem expand_both (T : BT)
    (closed : ∀x,T.mem x=true → tableTest T x=true) :
    ∀ k ws,NatRun M Y k ws → expand T k ws=true ∧ T.mem (k::isort ws)=false := by
  intro k
  induction k with
  | zero =>
    have yes : ∀ ws,NatRun M Y 0 ws → expand T 0 ws=true := by
      intro ws h
      rw [zero_done h rfl]
      simp [expand]
    intro ws h
    refine ⟨yes _ h,?_⟩
    cases eq : T.mem (0::isort ws) with
    | false => rfl
    | true =>
      have p : (isort ws).Perm ws := List.perm_insertionSort _ _
      have e:=yes _ (Run.perm p.symm h)
      have c:=closed _ eq
      change (!(expand T _ (isort ws))) = true at c
      rw [e] at c
      cases c
  | succ k ih =>
    have yes : ∀ws,NatRun M Y (k+1) ws → expand T (k+1) ws=true := by
      intro ws h
      apply next_complete h k rfl ws (List.Perm.refl _)
      intro _ b hb
      obtain ⟨yesB,noB⟩:=ih _ hb
      simp [cheaper_sound hb,yesB,noB]
    intro ws h
    refine ⟨yes _ h,?_⟩
    cases eq : T.mem ((k+1)::isort ws) with
    | false => rfl
    | true =>
      have p : (isort ws).Perm ws := List.perm_insertionSort _ _
      have e:=yes _ (Run.perm p.symm h)
      have c:=closed _ eq
      change (!(expand T _ (isort ws))) = true at c
      rw [e] at c
      cases c

def Good (T S : BT) := S.toList.all (tableTest T)=true
theorem good_node {T l r k} (a : Good T l) (b : Good T r) (c : tableTest T k=true) :
    Good T (.nd l k r) := by
  unfold Good at *
  simp only [BT.toList,List.all_append,List.all_cons,a,b,c] <;> rfl

theorem good_mem {T} (h : Good T T) (x) (hx:T.mem x=true) : tableTest T x=true :=
  List.all_eq_true.mp h x (BT.mem_toList _ _ hx)
theorem cachedObligation (T : BT) (checks : Good T T) (cap : Nat) (check : xs.sublists.all (fun u => !(cheaper cap u && expand T cap u))=true) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size≤cap ∧
    ∀i j : Fin 6,C.eval (List.ofFn (input i j))=(4344764:Nat).testBit (6*min i.val j.val+max i.val j.val)) := by
  rintro ⟨C,fan,cost,hr⟩
  let f : BFn 6 := fun x=>C.eval (List.ofFn x)
  have rep (i j : Fin 6) : f (input i j)=reference (input i j) := (hr i j).trans (correctRow i j).symm
  have ev : encL f points=Y := by
    calc
      encL f points=encL reference points := by
        apply agree
        intro v hv
        obtain ⟨⟨i,j⟩,_,rfl⟩:=List.mem_map.mp hv
        rw [rowCode,rep]
      _=Y := by decide +kernel
  have nonc : ∃x y : Fin 6→Bool, f x≠f y := ⟨input 0 0,input 0 2,by rw [rep,rep]; decide +kernel⟩
  have sz : HasCircuitSize 6 f cap := ⟨C,fan,cost,fun _=>rfl⟩
  obtain ⟨length,le,ws,hsub,hrun⟩:=exists_run f nonc cap sz
  have ms : M=2^points.length-1 := by decide +kernel
  have raw : (List.ofFn fun (i:Fin 6) => (fun x:Fin 6→Bool=>x i)).map (fun a=>encL a points)=xs := by decide +kernel
  have hr' : NatRun M (encL f points) length (ws.map (fun a=>encL a points)) :=
    Run.map (fun a=>encL a points) (fun a=>by rw [ms]; exact encL_inv a points)
      (fun a b=>encL_and a b points) (fun a b=>encL_or a b points) hrun
  rw [ev] at hr'
  have sub : (ws.map (fun a=>encL a points)).Sublist xs := by rw [←raw]; exact hsub.map _
  have hr0:=List.all_eq_true.mp check _ (List.mem_sublists.mpr sub)
  cases eq : ws.map (fun a=>encL a points) with
  | nil => rw [eq] at hr'; exact run_nil hr'
  | cons a tl =>
    rw [eq] at hr' hr0
    have h:=extend_run hr' le
    have e:=(expand_both T (good_mem checks) cap _ h).1
    simp [cheaper_sound h,e] at hr0

def zm : Nat := ((67108863*2^62+4611405368890491648)*2^62+3462145515300326403)
def zE : Nat := (((15*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zac : Nat := (((16777200*2^62+70300024700928)*2^62+287955504693516294)*2^62+27048011838283800)
def zaU : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323484257522575386)*2^62+117208051299229800)
def zbU : Nat := (((17163091968*2^62+65472)*2^62+111159228339301)*2^62+455308199277777300)
def zcY : Nat := (((16760847*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zem : Nat := (((17179869183*2^62+4611686018360279040)*2^62+280649536896255)*2^62+1149540503127061500)
def zeh : Nat := (((17179869168*2^62+67108863)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zK : Nat := (((15*2^62+4611686018427387903)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zdY : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zak : Nat := (((16777200*2^62+70300091809791)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zdq : Nat := (((16777215*2^62+4539698724481204224)*2^62+288184426668710102)*2^62+964712422232122200)
def zaw : Nat := (((16777215*2^62+4611686018360279040)*2^62+287957155573145095)*2^62+2339653024011548702)
def zdh : Nat := (((16760847*2^62+4611686018427322368)*2^62+230572854822609)*2^62+3250269422567103302)
def zdM : Nat := (((16777215*2^62+4539698793133637568)*2^62+288201760904812517)*2^62+4494477967128158103)
def zbk : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zbr : Nat := (((17179869168*2^62+72057525318451263)*2^62+4611437561043253278)*2^62+135240059191419000)
def zcS : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zcj : Nat := (((17163091983*2^62+4611686018360344512)*2^62+111709521548901)*2^62+2763405209477994902)
def zcr : Nat := (((17179869168*2^62+70300024766400)*2^62+288062261576178791)*2^62+464324203223871900)
def zbD : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zg : Nat := ((67043328*2^62+0)*2^62+0)
def zag : Nat := (((16777200*2^62+70300091744256)*2^62+287955504693516294)*2^62+27048011838283800)
def zaZ : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323484257522575386)*2^62+117208051299229800)
def zbY : Nat := (((17163091968*2^62+67108800)*2^62+111159228339301)*2^62+455308199277777300)
def zdD : Nat := (((17179852815*2^62+4611615649750253631)*2^62+4323695570115061978)*2^62+982744430124311400)
def zdQ : Nat := (((17179852815*2^62+4539628424456568768)*2^62+269643672704245)*2^62+1104460483396588500)
def zD : Nat := (((15*2^62+4611686018360279040)*2^62+1100586419201)*2^62+4508001973047300)
def zen : Nat := (((17179869183*2^62+4611686018360279040)*2^62+288229550711897343)*2^62+1149540503127061500)
def zep : Nat := (((17179869183*2^62+4611686018427322368)*2^62+280649536896255)*2^62+1149540503127061500)
def zdC : Nat := (((17179852800*2^62+67043391)*2^62+4323695570115061978)*2^62+982744430124311400)
def zei : Nat := (((17179869168*2^62+67108863)*2^62+4611684917840968702)*2^62+4607178016454340603)
def zab : Nat := (((16777200*2^62+0)*2^62+287955504693516294)*2^62+27048011838283800)
def zej : Nat := (((17179869168*2^62+70300091809791)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zaT : Nat := (((17163091968*2^62+63)*2^62+4323484257522575386)*2^62+117208051299229800)
def zcX : Nat := (((16760832*2^62+67043328)*2^62+228921975193808)*2^62+937664410393838400)
def zek : Nat := (((17179869168*2^62+67108863)*2^62+4611685468134178303)*2^62+2303589008227170301)
def zb : Nat := (550293209600*2^62+2308097010200217602)
def zad : Nat := (((16777200*2^62+70300024700928)*2^62+287956054986725894)*2^62+2335145022038501402)
def zaV : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323484807815784986)*2^62+2425305061499447402)
def zbV : Nat := (((17163091968*2^62+65472)*2^62+111709521548901)*2^62+2763405209477994902)
def zcZ : Nat := (((16760847*2^62+4539628424456503296)*2^62+229472268403408)*2^62+3245761420594056002)
def zef : Nat := (((17179869168*2^62+0)*2^62+279548950477054)*2^62+1145032501154014200)
def zaA : Nat := (((16777215*2^62+4611686018427387903)*2^62+4611413072995426055)*2^62+3493701529111657503)
def zbd : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zcl : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zf : Nat := ((65535*2^62+4611405368890491648)*2^62+3462145515300326403)
def zdd : Nat := (((16760847*2^62+4539628424456568831)*2^62+4611634290865685456)*2^62+4399809925694164803)
def zw : Nat := (((15*2^62+4539628424456503296)*2^62+0)*2^62+0)
def zas : Nat := (((16777215*2^62+4539698724481204224)*2^62+287955504693516294)*2^62+27048011838283800)
def zbj : Nat := (((17163091983*2^62+4611615649750253631)*2^62+4323484257522575386)*2^62+117208051299229800)
def zl : Nat := ((67108863*2^62+4323456467715490560)*2^62+3462145515300326403)
def zcW : Nat := (((15*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zB : Nat := (((15*2^62+4611615718335578112)*2^62+1650879628801)*2^62+2312605012173264902)
def zdZ : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zea : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323732714906710011)*2^62+4593654010535198703)
def zeb : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323734916079548413)*2^62+4602670014481293303)
def zc : Nat := (287948901175001088*2^62+0)
def zF : Nat := (((15*2^62+4611686018360279040)*2^62+287950552054629889)*2^62+2312605012173264902)
def zaW : Nat := (((17163091968*2^62+71987225293750335)*2^62+4611433158697576474)*2^62+117208051299229800)
def zbW : Nat := (((17163091968*2^62+65472)*2^62+288060060403340389)*2^62+455308199277777300)
def zda : Nat := (((16760847*2^62+4539628424456503296)*2^62+288177823150194896)*2^62+937664410393838400)
def zdW : Nat := (((17163091983*2^62+4611615718335578112)*2^62+274046018381049)*2^62+1122492491288777700)
def zbA : Nat := (((17163091968*2^62+71987293946183679)*2^62+4323501591758677801)*2^62+3646973596195265703)
def zT : Nat := (((16760832*2^62+67043328)*2^62+0)*2^62+0)
def zn : Nat := ((70300024700928*2^62+0)*2^62+0)
def zp : Nat := ((70300091809791*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbe : Nat := (((17163091968*2^62+72057525318451263)*2^62+4323484257522575386)*2^62+117208051299229800)
def zcd : Nat := (((17163091968*2^62+70300024766400)*2^62+111159228339301)*2^62+455308199277777300)
def zde : Nat := (((16760847*2^62+4539698724481204224)*2^62+228921975193808)*2^62+937664410393838400)
def zdV : Nat := (((17163091968*2^62+67108863)*2^62+4323728862854242808)*2^62+2272032994415839201)
def zdT : Nat := (((17179869183*2^62+4539698724481269696)*2^62+288220746020543735)*2^62+1113476487342683100)
def zcu : Nat := (((17179869183*2^62+4611686018360344512)*2^62+288062811869388391)*2^62+2772421213424089502)
def zdw : Nat := (((16777215*2^62+4611686018427322368)*2^62+288186077548338903)*2^62+3277317434405387102)
def zbv : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4611439211922882079)*2^62+2447845071364683902)
def zdS : Nat := (((17179852815*2^62+4611686018427387840)*2^62+270193965913845)*2^62+3412557493596806102)
def zJ : Nat := (((15*2^62+4611686018427322368)*2^62+1650879628801)*2^62+2312605012173264902)
def zaz : Nat := (((16777215*2^62+4611686018427322368)*2^62+287957155573145095)*2^62+2339653024011548702)
def zbB : Nat := (((17163108336*2^62+65535)*2^62+4611455445572565294)*2^62+1361416595860284601)
def zdF : Nat := (((17179852815*2^62+4611686018427322431)*2^62+4323697220994690779)*2^62+3295349442297576302)
def zdN : Nat := (((16777215*2^62+4611686018427387840)*2^62+288201760904812517)*2^62+4494477967128158103)
def zaa : Nat := (((16777200*2^62+70300024700928)*2^62+287953303520677892)*2^62+18032007892189200)
def zcU : Nat := (((16760847*2^62+4539628424456503296)*2^62+211312592486592)*2^62+865536378825081600)
def zdP : Nat := (((16777215*2^62+4539698793133637568)*2^62+288219370287519733)*2^62+4566605998696914903)
def zd : Nat := ((63*2^62+4323455642275676160)*2^62+0)
def zG : Nat := (((15*2^62+4611686018360279103)*2^62+4323457293155304961)*2^62+2312605012173264902)
def zae : Nat := (((16777200*2^62+70300024700991)*2^62+4611411146969192454)*2^62+27048011838283800)
def zbX : Nat := (((17163091968*2^62+65535)*2^62+4323566801504015461)*2^62+455308199277777300)
def zdb : Nat := (((16760847*2^62+4539628424456503359)*2^62+4323684564250869968)*2^62+937664410393838400)
def zcc : Nat := (((17163091968*2^62+67108863)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zcz : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323595416750914687)*2^62+572516250577007100)
def zcC : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611545143365730175)*2^62+4034661765877333503)
def zcG : Nat := (((16777215*2^62+4539698793066528768)*2^62+140875061657728)*2^62+577024252550054400)
def zdl : Nat := (((16777215*2^62+4539698793133572096)*2^62+228921975193808)*2^62+937664410393838400)
def zaM : Nat := ((67043328*2^62+17609382707216)*2^62+72128031568756800)
def zaQ : Nat := (((16777200*2^62+70300091744256)*2^62+287973114076223510)*2^62+99176043407040600)
def zq : Nat := ((71987225293750272*2^62+0)*2^62+0)
def zs : Nat := ((71987225360859135*2^62+4611405368890491648)*2^62+3462145515300326403)
def zal : Nat := (((16777200*2^62+72057525318451200)*2^62+287955504693516294)*2^62+27048011838283800)
def zcf : Nat := (((17163091968*2^62+71987225293815744)*2^62+111159228339301)*2^62+455308199277777300)
def zdf : Nat := (((16760847*2^62+4611615649750253568)*2^62+228921975193808)*2^62+937664410393838400)
def zdJ : Nat := (((16777200*2^62+67108800)*2^62+288200110025183716)*2^62+2181872954954893201)
def zbl : Nat := (((17163091983*2^62+4611686018427322431)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zL : Nat := (2201172838402*2^62+9016003946094600)
def zM : Nat := ((67108863*2^62+4611407570063330050)*2^62+3471161519246421003)
def zN : Nat := (((15*2^62+4611686018360279040)*2^62+3852052467203)*2^62+2321621016119359502)
def zcm : Nat := (((17163091968*2^62+65472)*2^62+113360401177703)*2^62+464324203223871900)
def zdm : Nat := (((16760847*2^62+4539628424456503296)*2^62+231123148032210)*2^62+946680414339933000)
def zdI : Nat := (((15*2^62+4539628493108936640)*2^62+248457384134625)*2^62+4476445959235968903)
def zcD : Nat := (((17179869168*2^62+72057525318516735)*2^62+4611544317925915775)*2^62+572516250577007100)
def zbs : Nat := (((17179869168*2^62+72057525385494591)*2^62+4611437561043253278)*2^62+135240059191419000)
def zdG : Nat := (((17179869183*2^62+4611685949774954559)*2^62+4611648873635739870)*2^62+1000776438016500600)
def zA : Nat := (((15*2^62+4611686018360279040)*2^62+550293209600)*2^62+2308097010200217602)
def zY : Nat := (((16777200*2^62+70300024700928)*2^62+287951102347839490)*2^62+9016003946094600)
def zcK : Nat := (((16760847*2^62+4539628424456503296)*2^62+158484444364944)*2^62+649152284118811200)
def zdy : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611645296729877466)*2^62+4444889945424637803)
def ze : Nat := ((65472*2^62+0)*2^62+0)
def zH : Nat := (((15*2^62+4611686018360344512)*2^62+1650879628801)*2^62+2312605012173264902)
def zaf : Nat := (((16777200*2^62+70300024766400)*2^62+287955504693516294)*2^62+27048011838283800)
def zaX : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323484257522575386)*2^62+117208051299229800)
def zdc : Nat := (((16760847*2^62+4539628424456568768)*2^62+228921975193808)*2^62+937664410393838400)
def zbI : Nat := ((67043328*2^62+70437530828864)*2^62+288512126275027200)
def zbO : Nat := (((16777200*2^62+70300091744256)*2^62+288025942224345158)*2^62+315560138113311000)
def zt : Nat := (1100586419201*2^62+4508001973047300)
def zu : Nat := ((67108863*2^62+4611406469476910849)*2^62+3466653517273373703)
def zao : Nat := (((16777200*2^62+70300024700928)*2^62+287956605279935495)*2^62+31556013811331100)
def zbg : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323485358108994587)*2^62+121716053272277100)
def zdg : Nat := (((16760847*2^62+4539628424456503296)*2^62+230022561613009)*2^62+942172412366885700)
def zcP : Nat := (((16777200*2^62+67043391)*2^62+4611574308905839002)*2^62+1848280808949393001)
def zO : Nat := (4402345676804*2^62+18032007892189200)
def zP : Nat := ((67108863*2^62+4611409771236168452)*2^62+3480177523192515603)
def zQ : Nat := (((15*2^62+4611686018360279040)*2^62+6053225305605)*2^62+2330637020065454102)
def zbn : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323488659868252190)*2^62+135240059191419000)
def zdn : Nat := (((16760847*2^62+4539628424456503296)*2^62+233324320870612)*2^62+955696418286027600)
def zcO : Nat := (((15*2^62+4611615718402621503)*2^62+4323623756851209112)*2^62+4147361815203516003)
def zcs : Nat := (((17179869168*2^62+70300091809728)*2^62+288062261576178791)*2^62+464324203223871900)
def zaC : Nat := (((17163091968*2^62+0)*2^62+0)*2^62+0)
def zaE : Nat := (((17163091968*2^62+67108863)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zaF : Nat := (((17163091983*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zaG : Nat := (((17179869168*2^62+70300024700928)*2^62+287955504693516294)*2^62+27048011838283800)
def zdz : Nat := (((17179852815*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zec : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4323736291812572415)*2^62+1149540503127061500)
def zI : Nat := (((15*2^62+4611686018360344575)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zbE : Nat := (((17163108351*2^62+4611686018360344575)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zbF : Nat := (((17179869168*2^62+72057593970884607)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zaK : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323466648139868170)*2^62+45080019730473000)
def zbG : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611474705834901311)*2^62+3746149639602306303)
def zbz : Nat := (((17163091968*2^62+65472)*2^62+40721697510437)*2^62+166796073002750100)
def zcx : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611527533983022959)*2^62+3962533734308576703)
def zeo : Nat := (((17179869183*2^62+4611686018360344575)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zdX : Nat := (((17163091983*2^62+4611615718335643647)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zdL : Nat := (((16777215*2^62+4539698793066594240)*2^62+288201760904812517)*2^62+4494477967128158103)
def zcR : Nat := (((16777215*2^62+4611686018360279103)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zck : Nat := (((17163091983*2^62+4611686018427387840)*2^62+111709521548901)*2^62+2763405209477994902)
def zS : Nat := (((16760832*2^62+0)*2^62+287948901175001088)*2^62+0)
def zv : Nat := (((15*2^62+4539628424389459968)*2^62+0)*2^62+0)
def zx : Nat := (((15*2^62+4539628424456568831)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zar : Nat := (((16777215*2^62+4539698724414160896)*2^62+287955504693516294)*2^62+27048011838283800)
def zbi : Nat := (((17163091983*2^62+4611615649683210303)*2^62+4323484257522575386)*2^62+117208051299229800)
def zch : Nat := (((17163091983*2^62+4539628424389525440)*2^62+111159228339301)*2^62+455308199277777300)
def zh : Nat := ((67043328*2^62+550293209600)*2^62+2308097010200217602)
def zah : Nat := (((16777200*2^62+70300091744256)*2^62+287956054986725894)*2^62+2335145022038501402)
def zba : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323484807815784986)*2^62+2425305061499447402)
def zbZ : Nat := (((17163091968*2^62+67108800)*2^62+111709521548901)*2^62+2763405209477994902)
def zR : Nat := (((16760832*2^62+0)*2^62+0)*2^62+0)
def zU : Nat := (((16760832*2^62+67108863)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zV : Nat := (((16760847*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zbp : Nat := (((17179852800*2^62+71987225293750335)*2^62+4323484257522575386)*2^62+117208051299229800)
def zcp : Nat := (((17179852800*2^62+65472)*2^62+111159228339301)*2^62+455308199277777300)
def zi : Nat := ((67043328*2^62+287948901175001088)*2^62+0)
def zbb : Nat := (((17163091968*2^62+71987225360793663)*2^62+4611433158697576474)*2^62+117208051299229800)
def zca : Nat := (((17163091968*2^62+67108800)*2^62+288060060403340389)*2^62+455308199277777300)
def zaL : Nat := (17609382707216*2^62+72128031568756800)
def zaN : Nat := ((67108863*2^62+4611422978273198864)*2^62+3534273546869083203)
def zaO : Nat := (((15*2^62+4611686018360279040)*2^62+19260262336017)*2^62+2384733043742021702)
def zaP : Nat := (((16777200*2^62+70300024700928)*2^62+287973114076223510)*2^62+99176043407040600)
def zcy : Nat := (((17163091968*2^62+65472)*2^62+128768611046517)*2^62+527436230846534100)
def zbx : Nat := (((16368*2^62+70368677134272)*2^62+287990448312325925)*2^62+3628941588303076503)
def zby : Nat := (((16383*2^62+4611686018360344512)*2^62+287990448312325925)*2^62+3628941588303076503)
def zy : Nat := (((15*2^62+4611615649683210240)*2^62+0)*2^62+0)
def zz : Nat := (((15*2^62+4611615649750319103)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zj : Nat := ((67043391*2^62+4323455642275676160)*2^62+0)
def zai : Nat := (((16777200*2^62+70300091744319)*2^62+4611411146969192454)*2^62+27048011838283800)
def zcb : Nat := (((17163091968*2^62+67108863)*2^62+4323566801504015461)*2^62+455308199277777300)
def zbH : Nat := (70437530828864*2^62+288512126275027200)
def zbJ : Nat := ((67108863*2^62+4611475806421320512)*2^62+3750657641575353603)
def zbK : Nat := (((15*2^62+4611686018360279040)*2^62+72088410457665)*2^62+2601117138448292102)
def zbN : Nat := (((16777200*2^62+70300024700928)*2^62+288025942224345158)*2^62+315560138113311000)
def zbS : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323554695053404250)*2^62+405720177574257000)
def zaB : Nat := (((16368*2^62+72057593970819135)*2^62+4611416374754683658)*2^62+3507225535030799403)
def zk : Nat := ((67108800*2^62+0)*2^62+0)
def zaj : Nat := (((16777200*2^62+70300091809728)*2^62+287955504693516294)*2^62+27048011838283800)
def zbc : Nat := (((17163091968*2^62+71987225360859135)*2^62+4323484257522575386)*2^62+117208051299229800)
def zeg : Nat := (((17179869168*2^62+67043328)*2^62+279548950477054)*2^62+1145032501154014200)
def zeq : Nat := (((17179869183*2^62+4611686018427322368)*2^62+288229550711897343)*2^62+1149540503127061500)
def zer : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4323736291812572415)*2^62+1149540503127061500)
def zcI : Nat := (((16777215*2^62+4539698793133572096)*2^62+288090601676473216)*2^62+4039169767850380803)
def zci : Nat := (((17163091983*2^62+4611686018360344512)*2^62+111159228339301)*2^62+455308199277777300)
def zcH : Nat := (((16777215*2^62+4539698793133572096)*2^62+140875061657728)*2^62+577024252550054400)
def za : Nat := 0
def zes : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zdp : Nat := (((16777200*2^62+70300091744256)*2^62+288184426668710102)*2^62+964712422232122200)
def zbq : Nat := (((17179869168*2^62+63)*2^62+4611437561043253278)*2^62+135240059191419000)
def zcA : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323595967044124287)*2^62+2880613260777224702)
def zC : Nat := (((15*2^62+4611615718402686975)*2^62+4323457568301909761)*2^62+3466653517273373703)
def zo : Nat := ((70300024700928*2^62+287948901175001088)*2^62+0)
def zbt : Nat := (((17179869168*2^62+72057525385560063)*2^62+4611438386483067678)*2^62+3597385574491745403)
def zdt : Nat := (((16777215*2^62+4539698724481269759)*2^62+4611640894384200662)*2^62+4426857937532448603)
def zcw : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611518729291669351)*2^62+3926469718524198303)
def zr : Nat := ((71987225293750335*2^62+4323455642275676160)*2^62+0)
def zdK : Nat := (((16777215*2^62+4539698793066528768)*2^62+252034289997029)*2^62+1032332451827831700)
def zaD : Nat := (((17163091968*2^62+65472)*2^62+0)*2^62+0)
def zcJ : Nat := (((17179869183*2^62+4539698793066594240)*2^62+140875061657728)*2^62+577024252550054400)
def zbu : Nat := (((17179869183*2^62+4611685949774954559)*2^62+4611437561043253278)*2^62+135240059191419000)
def zaY : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zbC : Nat := (((17163108336*2^62+72057593970819072)*2^62+51727561702447)*2^62+211876092733223100)
def zbm : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4611435084723810075)*2^62+3583861568572603503)
def zdk : Nat := (((16760847*2^62+4611686018427387903)*2^62+4611635391452104657)*2^62+4404317927667212103)
def zdu : Nat := (((16777215*2^62+4611685949774954496)*2^62+288184426668710102)*2^62+964712422232122200)
def zan : Nat := (((16777200*2^62+72057525385560063)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zdv : Nat := (((16777215*2^62+4539698724481204224)*2^62+288185527255129303)*2^62+969220424205169500)
def zaq : Nat := (((16777200*2^62+70300091809791)*2^62+4611413072995426055)*2^62+3493701529111657503)
def zdB : Nat := (((17179869183*2^62+4539698724481204224)*2^62+288184426668710102)*2^62+964712422232122200)
def zaI : Nat := (((17179869168*2^62+70300091809791)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zat : Nat := (((16777215*2^62+4539698724481269759)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zaR : Nat := (((16777200*2^62+70300091809791)*2^62+4611429581791714070)*2^62+3561321558707367003)
def zav : Nat := (((16777215*2^62+4611685949775020031)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zbP : Nat := (((16777200*2^62+70300091809791)*2^62+4611482409939835718)*2^62+3777705653413637403)
def zX : Nat := (((16760847*2^62+4611686018427322368)*2^62+1650879628801)*2^62+2312605012173264902)
def zct : Nat := (((17179869168*2^62+70300091809791)*2^62+4611518729291669351)*2^62+3926469718524198303)
def zbf : Nat := (((17163091968*2^62+72057525385494591)*2^62+4323484257522575386)*2^62+117208051299229800)
def zce : Nat := (((17163091968*2^62+70300091809728)*2^62+111159228339301)*2^62+455308199277777300)
def zdr : Nat := (((16777215*2^62+4539698724481204287)*2^62+4611640068944386262)*2^62+964712422232122200)
def zax : Nat := (((16777215*2^62+4611686018360279103)*2^62+4611412797848821255)*2^62+2339653024011548702)
def zZ : Nat := (((16777215*2^62+4611686018360279040)*2^62+287951652641049090)*2^62+2317113014146312202)
def zds : Nat := (((16777215*2^62+4539698724481269696)*2^62+288184426668710102)*2^62+964712422232122200)
def zay : Nat := (((16777215*2^62+4611686018360344512)*2^62+287957155573145095)*2^62+2339653024011548702)
def zaJ : Nat := (((17179869183*2^62+4611686018360279040)*2^62+287957155573145095)*2^62+2339653024011548702)
def zaS : Nat := (((16777215*2^62+4611686018360279040)*2^62+287974764955852311)*2^62+2411781055580305502)
def zau : Nat := (((16777215*2^62+4611685949707911168)*2^62+287955504693516294)*2^62+27048011838283800)
def zbQ : Nat := (((16777215*2^62+4611686018360279040)*2^62+288027593103973959)*2^62+2628165150286575902)
def zdi : Nat := (((16760847*2^62+4611686018427322431)*2^62+4323686215130498769)*2^62+3250269422567103302)
def zcF : Nat := (((17179869183*2^62+4611686018360344575)*2^62+4611544868219125375)*2^62+2880613260777224702)
def zbw : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4611439211922882079)*2^62+2447845071364683902)
def zdj : Nat := (((16760847*2^62+4611686018427387840)*2^62+230572854822609)*2^62+3250269422567103302)
def zdo : Nat := (((16760847*2^62+4611686018427322368)*2^62+234975200499413)*2^62+3268301430459292502)
def zcv : Nat := (((17179869183*2^62+4611686018427387840)*2^62+288062811869388391)*2^62+2772421213424089502)
def zdA : Nat := (((17179852815*2^62+4611686018427322368)*2^62+230572854822609)*2^62+3250269422567103302)
def zW : Nat := (((16760847*2^62+4611686018360279040)*2^62+287950552054629889)*2^62+2312605012173264902)
def zdH : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4611650524515368671)*2^62+3313381450189765502)
def zdU : Nat := (((17179869183*2^62+4611686018427387840)*2^62+288221296313753335)*2^62+3421573497542900702)
def zbT : Nat := ((67108800*2^62+288060885843154789)*2^62+3917453714578103703)
def zcq : Nat := (((17179869168*2^62+70300024766400)*2^62+288060060403340389)*2^62+455308199277777300)
def zcT : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4323625132584233114)*2^62+694232303849284200)
def zcV : Nat := (((16777215*2^62+4539698724481204224)*2^62+288164616113164484)*2^62+883568386717270800)
def zdx : Nat := (((16777215*2^62+4611686018427322368)*2^62+239927839385818)*2^62+982744430124311400)
def zcQ : Nat := (((16777215*2^62+4611686018360279040)*2^62+169490308556954)*2^62+694232303849284200)
def zdO : Nat := (((16777215*2^62+4539698793133572096)*2^62+269643672704245)*2^62+1104460483396588500)
def zcM : Nat := (((16777215*2^62+4539698793133572096)*2^62+158484444364944)*2^62+649152284118811200)
def zcB : Nat := (((17163091968*2^62+71987225360859135)*2^62+4323595416750914687)*2^62+572516250577007100)
def zed : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zdE : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4611645296729877466)*2^62+4444889945424637803)
def zam : Nat := (((16777200*2^62+72057525385494528)*2^62+287955504693516294)*2^62+27048011838283800)
def zcg : Nat := (((17163091968*2^62+71987225360859072)*2^62+111159228339301)*2^62+455308199277777300)
def zee : Nat := (((17179852815*2^62+4611686018427387903)*2^62+4323736842105782015)*2^62+3457637513327279102)
def zco : Nat := (((17163091968*2^62+67108863)*2^62+4611518729291669351)*2^62+3926469718524198303)
def zcn : Nat := (((17163091968*2^62+67108800)*2^62+113360401177703)*2^62+464324203223871900)
def zcE : Nat := (((17179869168*2^62+72057525385560063)*2^62+4611544317925915775)*2^62+572516250577007100)
def zel : Nat := (((17179869183*2^62+4611685949775020031)*2^62+4611685192987573503)*2^62+1149540503127061500)
def zcL : Nat := (((16760847*2^62+4611686018427322368)*2^62+159034737574544)*2^62+2957249294319028802)
def zcN : Nat := (((16777215*2^62+4539698724481204224)*2^62+288109586792204434)*2^62+658168288064905800)
def zbM : Nat := (((16760832*2^62+65472)*2^62+288019338705829952)*2^62+288512126275027200)
def zdR : Nat := (((17179852815*2^62+4539628424456568831)*2^62+4611675012563195893)*2^62+4566605998696914903)
def zap : Nat := (((16777200*2^62+70300091744256)*2^62+287956605279935495)*2^62+31556013811331100)
def zbh : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323485358108994587)*2^62+121716053272277100)
def zbR : Nat := (((17163091983*2^62+4611615649683210240)*2^62+70437530828864)*2^62+288512126275027200)
def zbo : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323488659868252190)*2^62+135240059191419000)
def zbL : Nat := (((16760832*2^62+0)*2^62+70437530828864)*2^62+288512126275027200)
def zaH : Nat := (((17179869168*2^62+70300091744256)*2^62+287955504693516294)*2^62+27048011838283800)
def t8 : BT := (.nd (.nd (.nd (.nd (.nd .lf [3,zK,zcY,zbr,zcJ] .lf) [4,zm,zE,zcY,zcq,zcT] .lf) [4,zK,zcY,zcG,zaD,zbr] (.nd (.nd .lf [4,zK,zac,zcG,zaD,zdD] .lf) [4,zK,zac,zdl,zaD,zaU] .lf)) [5,zbT,zm,zE,zcY,zcq] (.nd (.nd (.nd .lf [5,zm,zE,zcY,zaa,zbU,zcT] .lf) [5,zm,zE,zcY,zcG,zaD,zbr] .lf) [5,zm,zE,zac,zcG,zaD,zdD] (.nd .lf [5,zm,zE,zac,zcG,zbU,zaZ] .lf))) [5,zm,zE,zac,zcG,zbY,zaU] (.nd (.nd (.nd (.nd .lf [5,zm,zE,zac,zcH,zbU,zaU] .lf) [5,zm,zE,zac,zcM,zbU,zaU] .lf) [5,zm,zE,zac,zdl,zbU,zaU] (.nd .lf [5,zm,zE,zcG,zbU,zdD,zbr] .lf)) [5,zm,zE,zcG,zaU,zdQ,zcr] (.nd (.nd (.nd .lf [5,zm,zcY,zac,zcI,zaU,zci] .lf) [5,zm,zcY,zcG,zaU,zcj,zcr] .lf) [5,zm,zcY,zcG,zaU,zcj,zcD] (.nd .lf [5,zm,zcY,zcG,zaU,zcl,zcr] .lf))))
def t9 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zm,zac,zcG,zaU,zcj,zec] .lf) [5,zm,zac,zcG,zaU,zcl,zdQ] .lf) [5,zE,zbM,zcc,zdD] (.nd .lf [5,zE,zac,zcc,zcB,zbd] .lf)) [5,zE,zag,zcc,zcz,zbd] (.nd (.nd (.nd .lf [5,zE,zaQ,zcc,zcz,zbd] .lf) [5,zE,zbO,zcc,zcz,zbd] .lf) [5,zI,zbU,zbd,zbr] (.nd .lf [5,zK,zcY,zac,zcG,zaD,zaU] .lf))) [5,zK,zcY,zcG,zbU,zbd,zbr] (.nd (.nd (.nd (.nd .lf [5,zK,zcY,zaD,zcC,zbr] .lf) [5,zK,zac,zcG,zbU,zbd,zdD] .lf) [5,zK,zac,zaD,zcC,zdD] (.nd .lf [5,zK,zac,zcc,zbc] .lf)) [5,zK,zaj,zcc,zaU] (.nd (.nd (.nd .lf [5,zK,zbU,zaY,zbr] .lf) [5,zK,zbU,zbd,zbs] .lf) [5,zK,zbU,zbd,zbu] (.nd .lf [5,zK,zbY,zbd,zbr] .lf))))
def t7 : BT := .nd t8 [5,zm,zac,zcG,zaU,zcj,zdQ] t9
def t11 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zdp,zak,zaT,zbU] .lf) [5,zak,zaw,zbU,zba] .lf) [5,zak,zaw,zbZ,zaU] (.nd .lf [5,zdq,zav,zbU,zaU] .lf)) [6,zf,zE,zag,zbU,zaU] (.nd (.nd (.nd .lf [6,zf,zE,zbU,zbd,zbr] .lf) [6,zf,zE,zcc,zaU,zcr] .lf) [6,zf,zJ,zac,zbU,zaU] (.nd .lf [6,zf,zK,zac,zdM,zbU] .lf))) [6,zf,zK,zac,zcS,zaU] (.nd (.nd (.nd (.nd .lf [6,zf,zK,zac,zbz,zaU] .lf) [6,zf,zK,zac,zbU,zaK] .lf) [6,zf,zK,zac,zbU,zaU] (.nd .lf [6,zf,zK,zbU,zaU,zdY] .lf)) [6,zf,zK,zbU,zaU,zcr] (.nd (.nd (.nd .lf [6,zf,zK,zbU,zaU,zbr] .lf) [6,zf,zac,zaA,zbU,zaU] .lf) [6,zf,zac,zbU,zaU,zcl] (.nd .lf [6,zg,zE,zac,zcc,zcz,zbd] .lf))))
def t12 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zh,zK,zac,zbU,zbk] .lf) [6,zh,zK,zaw,zbU,zaU] .lf) [6,zh,zak,zaw,zbU,zaU] (.nd .lf [6,zaM,zm,zE,zac,zcG,zbU,zaU] .lf)) [6,zaM,zE,zac,zcc,zcz,zbd] (.nd (.nd (.nd .lf [6,zaM,zK,zbU,zbd,zbr] .lf) [6,zbI,zm,zE,zac,zcG,zbU,zaU] .lf) [6,zbI,zE,zac,zcc,zcz,zbd] (.nd .lf [6,zk,zK,zac,zcc,zaU] .lf))) [6,zk,zac,zcc,zaU,zcj] (.nd (.nd (.nd (.nd .lf [6,zl,zcW,zB,zbU,zaU] .lf) [6,zl,zcW,zE,zdM,zbU] .lf) [6,zl,zcW,zE,zcS,zaU] (.nd .lf [6,zl,zcW,zE,zbU,zaU] .lf)) [6,zl,zcW,zE,zbU,zbk] (.nd (.nd (.nd .lf [6,zl,zcW,zK,zbU,zaU] .lf) [6,zl,zcW,zbU,zaU,zcj] .lf) [6,zl,zE,zbU,zaU,zbF] (.nd .lf [6,zl,zdh,zaw,zbU,zaU] .lf))))
def t10 : BT := .nd t11 [6,zg,zK,zbU,zbd,zbr] t12
def t6 : BT := .nd t7 [5,zac,zcc,zbc,zcj] t10
def t15 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zB,zag,zbU,zaU] .lf) [6,zm,zcO,zaU,zcj,zdQ] .lf) [6,zm,zA,zac,zbY,zaU] (.nd .lf [6,zm,zD,zcY,zac,zcI,zbU,zaU] .lf)) [6,zm,zE,zcY,zaa,zcQ,zbU,zaU] (.nd (.nd (.nd .lf [6,zm,zE,zcY,zac,zcG,zaD,zaU] .lf) [6,zm,zE,zcY,zac,zcG,zbU,zaU] .lf) [6,zm,zE,zcY,zaD,zcC,zbr] (.nd .lf [6,zm,zE,zcY,zcc,zaU,zcq] .lf))) [6,zm,zE,zY,zbY,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zaa,zbU,zaZ] .lf) [6,zm,zE,zac,zdL,zbU] .lf) [6,zm,zE,zac,zdO,zcS,zbU,zaU] (.nd .lf [6,zm,zE,zac,zdM,zdx,zbU,zaU] .lf)) [6,zm,zE,zac,zdM,zbY] (.nd (.nd (.nd .lf [6,zm,zE,zac,zcR,zaU] .lf) [6,zm,zE,zac,zcS,zaZ] .lf) [6,zm,zE,zac,zaD,zcC,zdD] (.nd .lf [6,zm,zE,zac,zbU,zaZ] .lf))))
def t16 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zac,zbU,zba] .lf) [6,zm,zE,zac,zbU,zbh] .lf) [6,zm,zE,zac,zbU,zbo] (.nd .lf [6,zm,zE,zac,zbU,zbb] .lf)) [6,zm,zE,zac,zbU,zbc] (.nd (.nd (.nd .lf [6,zm,zE,zac,zbU,zcB,zbd] .lf) [6,zm,zE,zac,zbU,zbf] .lf) [6,zm,zE,zac,zbU,zbj] (.nd .lf [6,zm,zE,zac,zbU,zbl] .lf))) [6,zm,zE,zac,zbY,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zac,zbY,zaU,zcC] .lf) [6,zm,zE,zac,zbY,zcz,zbd] .lf) [6,zm,zE,zac,zbY,zaZ] (.nd .lf [6,zm,zE,zac,zbY,zbk] .lf)) [6,zm,zE,zac,zbY,zbl] (.nd (.nd (.nd .lf [6,zm,zE,zac,zbZ,zaU] .lf) [6,zm,zE,zac,zbZ,zbk] .lf) [6,zm,zE,zac,zcn,zaU] (.nd .lf [6,zm,zE,zac,zca,zaU] .lf))))
def t14 : BT := .nd t15 [6,zm,zE,zac,zbU,zaZ,zcC] t16
def t18 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zac,zcc,zaU,zcB] .lf) [6,zm,zE,zac,zcc,zcz,zaZ] .lf) [6,zm,zE,zac,zce,zaU] (.nd .lf [6,zm,zE,zac,zaU,zcg] .lf)) [6,zm,zE,zag,zdM,zcS] (.nd (.nd (.nd .lf [6,zm,zE,zag,zdM,zbU] .lf) [6,zm,zE,zag,zdM,zbY] .lf) [6,zm,zE,zag,zcS,zaU] (.nd .lf [6,zm,zE,zag,zcS,zaZ] .lf))) [6,zm,zE,zag,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zag,zbU,zaU,zcC] .lf) [6,zm,zE,zag,zbU,zcz,zbd] .lf) [6,zm,zE,zag,zbU,zaZ] (.nd .lf [6,zm,zE,zag,zbU,zbk] .lf)) [6,zm,zE,zag,zbU,zbl] (.nd (.nd (.nd .lf [6,zm,zE,zag,zbY,zaU] .lf) [6,zm,zE,zag,zbY,zaZ] .lf) [6,zm,zE,zag,zbY,zbk] (.nd .lf [6,zm,zE,zag,zcc,zaU,zcz] .lf))))
def t19 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zap,zbU,zaU] .lf) [6,zm,zE,zaQ,zbU,zaU] .lf) [6,zm,zE,zbO,zbU,zaU] (.nd .lf [6,zm,zE,zbO,zbU,zaU,zcC] .lf)) [6,zm,zE,zai,zbU,zaU] (.nd (.nd (.nd .lf [6,zm,zE,zaj,zbU,zaU] .lf) [6,zm,zE,zam,zbU,zaU] .lf) [6,zm,zE,zas,zbU,zaU] (.nd .lf [6,zm,zE,zcN,zaU,zcr] .lf))) [6,zm,zE,zcV,zbU,zbr] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zdM,zaz,zbU] .lf) [6,zm,zE,zdM,zbU,zcs] .lf) [6,zm,zE,zdM,zbU,zbs] (.nd .lf [6,zm,zE,zdM,zbY,zdY] .lf)) [6,zm,zE,zdM,zbY,zbr] (.nd (.nd (.nd .lf [6,zm,zE,zaw,zbU,zaZ] .lf) [6,zm,zE,zaw,zbU,zbl] .lf) [6,zm,zE,zaw,zbY,zaU] (.nd .lf [6,zm,zE,zaw,zbY,zaZ] .lf))))
def t17 : BT := .nd t18 [6,zm,zE,zah,zbU,zaU] t19
def t13 : BT := .nd t14 [6,zm,zE,zac,zcb,zaU] t17
def t5 : BT := .nd t6 [6,zl,zdq,zaw,zbU,zaU] t13
def t23 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zaz,zbU,zaU] .lf) [6,zm,zE,zaz,zbU,zaZ] .lf) [6,zm,zE,zaz,zbU,zbk] (.nd (.nd .lf [6,zm,zE,zaz,zbY,zaU] .lf) [6,zm,zE,zcS,zaU,zcs] .lf)) [6,zm,zE,zcS,zaU,zbs] (.nd (.nd (.nd .lf [6,zm,zE,zcS,zaZ,zdY] .lf) [6,zm,zE,zcS,zaZ,zcr] .lf) [6,zm,zE,zbU,zaU,zdX] (.nd .lf [6,zm,zE,zbU,zaU,zaH] .lf))) [6,zm,zE,zbU,zaU,zcs] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zbU,zaU,zbs] .lf) [6,zm,zE,zbU,zaU,zcE] .lf) [6,zm,zE,zbU,zaU,zbw] (.nd .lf [6,zm,zE,zbU,zaU,zcv] .lf)) [6,zm,zE,zbU,zaZ,zdY] (.nd (.nd (.nd .lf [6,zm,zE,zbU,zaZ,zea] .lf) [6,zm,zE,zbU,zaZ,zcr] .lf) [6,zm,zE,zbU,zaZ,zcs] (.nd .lf [6,zm,zE,zbU,zaZ,zbr] .lf))))
def t24 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zbU,zaZ,zbs] .lf) [6,zm,zE,zbU,zaZ,zbv] .lf) [6,zm,zE,zbU,zaZ,zcu] (.nd .lf [6,zm,zE,zbU,zbb,zbr] .lf)) [6,zm,zE,zbU,zbd,zbs] (.nd (.nd (.nd .lf [6,zm,zE,zbU,zcC,zdD,zbr] .lf) [6,zm,zE,zbU,zdY,zbl] .lf) [6,zm,zE,zbU,zbk,zcs] (.nd .lf [6,zm,zE,zbU,zbk,zbs] .lf))) [6,zm,zE,zbU,zbl,zcr] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zbU,zbl,zbr] .lf) [6,zm,zE,zbY,zaU,zdY] .lf) [6,zm,zE,zbY,zaU,zeb] (.nd .lf [6,zm,zE,zbY,zaU,zcr] .lf)) [6,zm,zE,zbY,zaU,zcs] (.nd (.nd (.nd .lf [6,zm,zE,zbY,zaU,zbr] .lf) [6,zm,zE,zbY,zaU,zcD] .lf) [6,zm,zE,zbY,zaU,zbs] (.nd .lf [6,zm,zE,zbY,zaU,zbv] .lf))))
def t22 : BT := .nd t23 [6,zm,zE,zbU,zaZ,zcD] t24
def t26 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zE,zbY,zaZ,zdY] .lf) [6,zm,zE,zbY,zaZ,zcr] .lf) [6,zm,zE,zbY,zaZ,zbr] (.nd .lf [6,zm,zE,zbY,zbd,zbr] .lf)) [6,zm,zE,zca,zaU,zcr] (.nd (.nd (.nd .lf [6,zm,zE,zcc,zaU,zcs] .lf) [6,zm,zE,zcc,zaZ,zcr] .lf) [6,zm,zE,zaU,zcC,zdQ,zcr] (.nd .lf [6,zm,zE,zcp,zdD,zbr] .lf))) [6,zm,zE,zbp,zdQ,zcr] (.nd (.nd (.nd (.nd .lf [6,zm,zE,zdQ,zdD,zaG] .lf) [6,zm,zI,zac,zbU,zaU] .lf) [6,zm,zJ,zac,zdM,zbY] (.nd .lf [6,zm,zJ,zac,zcS,zaZ] .lf)) [6,zm,zJ,zac,zbU,zaZ] (.nd (.nd (.nd .lf [6,zm,zJ,zac,zbU,zbk] .lf) [6,zm,zJ,zac,zbY,zaU] .lf) [6,zm,zJ,zac,zbY,zaZ] (.nd .lf [6,zm,zJ,zac,zbY,zbk] .lf))))
def t27 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zJ,zag,zcS,zaU] .lf) [6,zm,zJ,zag,zbU,zaU] .lf) [6,zm,zJ,zag,zbU,zaZ] (.nd .lf [6,zm,zJ,zag,zbU,zbk] .lf)) [6,zm,zJ,zag,zbY,zaU] (.nd (.nd (.nd .lf [6,zm,zJ,zaw,zbU,zaU] .lf) [6,zm,zJ,zaw,zbU,zaZ] .lf) [6,zm,zJ,zaw,zbU,zbk] (.nd .lf [6,zm,zJ,zaw,zbY,zaU] .lf))) [6,zm,zJ,zbU,zaU,zcs] (.nd (.nd (.nd (.nd .lf [6,zm,zJ,zbU,zaU,zbs] .lf) [6,zm,zJ,zbU,zaU,zbv] .lf) [6,zm,zJ,zbU,zaU,zcu] (.nd .lf [6,zm,zJ,zbU,zaZ,zdY] .lf)) [6,zm,zJ,zbU,zaZ,zcr] (.nd (.nd (.nd .lf [6,zm,zJ,zbU,zaZ,zbr] .lf) [6,zm,zJ,zbU,zbk,zbr] .lf) [6,zm,zJ,zbY,zaU,zdY] (.nd .lf [6,zm,zJ,zbY,zaU,zcr] .lf))))
def t25 : BT := .nd t26 [6,zm,zJ,zag,zdM,zbU] t27
def t21 : BT := .nd t22 [6,zm,zE,zbY,zaU,zcu] t25
def t30 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zK,zac,zbU,zaZ] .lf) [6,zm,zK,zac,zbU,zbj] .lf) [6,zm,zK,zac,zbY,zaU] (.nd .lf [6,zm,zK,zac,zbY,zaZ] .lf)) [6,zm,zK,zag,zbU,zaU] (.nd (.nd (.nd .lf [6,zm,zK,zag,zbU,zaZ] .lf) [6,zm,zK,zag,zbY,zaU] .lf) [6,zm,zK,zas,zbU,zaU] (.nd .lf [6,zm,zK,zbU,zaU,zcs] .lf))) [6,zm,zK,zbU,zaU,zbs] (.nd (.nd (.nd (.nd .lf [6,zm,zbx,zdh,zaw,zbU] .lf) [6,zm,zaB,zaU,zcj,zcr] .lf) [6,zm,zby,zcY,zac,zbU] (.nd .lf [6,zm,zby,zac,zbU,zaU] .lf)) [6,zm,zcX,zab,zaT,zbU] (.nd (.nd (.nd .lf [6,zm,zcX,zac,zdN,zbU] .lf) [6,zm,zcX,zac,zaT,zbU] .lf) [6,zm,zcX,zac,zbU,zdC] (.nd .lf [6,zm,zcX,zaT,zbU,zbr] .lf))))
def t31 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zcY,zac,zaV,zcz,zcj] .lf) [6,zm,zcY,zac,zcz,zbR] .lf) [6,zm,zcY,zZ,zaU,zcj] (.nd .lf [6,zm,zcY,zZ,zaU,zcr] .lf)) [6,zm,zcY,zaw,zcm,zbk] (.nd (.nd (.nd .lf [6,zm,zcY,zaw,zcm,zbr] .lf) [6,zm,zcY,zbU,zbk,zbq] .lf) [6,zm,zcY,zaU,zcC,zcj,zcr] (.nd .lf [6,zm,zcY,zaU,zcC,zcj,zcD] .lf))) [6,zm,zcY,zaU,zcC,zcl,zcr] (.nd (.nd (.nd (.nd .lf [6,zm,zcY,zcz,zbd,zcj,zcD] .lf) [6,zm,zcY,zcz,zaF,zbr] .lf) [6,zm,zcY,zbe,zcj,zcr] (.nd .lf [6,zm,zV,zdq,zbU,zdD] .lf)) [6,zm,zV,zdq,zaU,zdQ] (.nd (.nd (.nd .lf [6,zm,zV,zbU,zdD,zbr] .lf) [6,zm,zW,zdh,zbU,zaU] .lf) [6,zm,zX,zaw,zbU,zaU] (.nd .lf [6,zm,zcL,zac,zaU,zcj] .lf))))
def t29 : BT := .nd t30 [6,zm,zcY,zac,zbU,zdC] t31
def t33 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdh,zac,zbU,zdC] .lf) [6,zm,zdh,zac,zcy,zbk] .lf) [6,zm,zdh,zar,zaU,zdQ] (.nd .lf [6,zm,zdh,zdM,zaw,zcS] .lf)) [6,zm,zdh,zdM,zaw,zbU] (.nd (.nd (.nd .lf [6,zm,zdh,zdM,zbU,zcu] .lf) [6,zm,zdh,zdP,zaw,zbU] .lf) [6,zm,zdh,zaw,zcS,zaU] (.nd .lf [6,zm,zdh,zaw,zcS,zbk] .lf))) [6,zm,zdh,zaw,zcS,zdD] (.nd (.nd (.nd (.nd .lf [6,zm,zdh,zaw,zdy,zaU] .lf) [6,zm,zdh,zaw,zdN,zbU] .lf) [6,zm,zdh,zaw,zaT,zbU] (.nd .lf [6,zm,zdh,zaw,zbz,zaU] .lf)) [6,zm,zdh,zaw,zbU,zaK] (.nd (.nd (.nd .lf [6,zm,zdh,zaw,zbU,zaU] .lf) [6,zm,zdh,zaw,zbU,zbg] .lf) [6,zm,zdh,zaw,zbU,zbn] (.nd .lf [6,zm,zdh,zaw,zbU,zbS] .lf))))
def t34 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdh,zaw,zbU,zaX] .lf) [6,zm,zdh,zaw,zbU,zaZ] .lf) [6,zm,zdh,zaw,zbU,zbe] (.nd .lf [6,zm,zdh,zaw,zbU,zbi] .lf)) [6,zm,zdh,zaw,zbU,zbk] (.nd (.nd (.nd .lf [6,zm,zdh,zaw,zbU,zbp] .lf) [6,zm,zdh,zaw,zbU,zdD] .lf) [6,zm,zdh,zaw,zbU,zdF] (.nd .lf [6,zm,zdh,zaw,zcm,zaU] .lf))) [6,zm,zdh,zaw,zcy,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zdh,zaw,zbW,zaU] .lf) [6,zm,zdh,zaw,zbX,zaU] .lf) [6,zm,zdh,zaw,zbY,zaU] (.nd .lf [6,zm,zdh,zaw,zaU,zcf] .lf)) [6,zm,zdh,zaw,zdQ,zdD] (.nd (.nd (.nd .lf [6,zm,zdh,zbQ,zbU,zaU] .lf) [6,zm,zdh,zax,zbU,zaU] .lf) [6,zm,zdh,zay,zbU,zaU] (.nd .lf [6,zm,zdh,zcS,zaU,zcu] .lf))))
def t32 : BT := .nd t33 [6,zm,zdh,zaw,zbU,zaW] t34
def t28 : BT := .nd t29 [6,zm,zdh,zdJ,zaw,zbU] t32
def t20 : BT := .nd t21 [6,zm,zJ,zbY,zaU,zbr] t28
def t4 : BT := .nd t5 [6,zm,zE,zaw,zbZ,zaU] t20
def t39 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdh,zbU,zdV,zbk] .lf) [6,zm,zdh,zbU,zdV,zdD] .lf) [6,zm,zdh,zbU,zaU,zaJ] (.nd (.nd .lf [6,zm,zdh,zbU,zaU,zcu] .lf) [6,zm,zdh,zbU,zbk,zcu] .lf)) [6,zm,zdh,zbU,zdD,zcu] (.nd (.nd (.nd .lf [6,zm,zdh,zbU,zdF,zcu] .lf) [6,zm,zdh,zcc,zaU,zcu] .lf) [6,zm,zdo,zaw,zbU,zaU] (.nd .lf [6,zm,zdi,zaw,zbU,zaU] .lf))) [6,zm,zdj,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zdk,zaw,zbU,zdF] .lf) [6,zm,zcP,zaU,zdQ,zcr] .lf) [6,zm,zac,zaw,zbU,zaZ] (.nd .lf [6,zm,zac,zaw,zbY,zaU] .lf)) [6,zm,zac,zaw,zbY,zaZ] (.nd (.nd (.nd .lf [6,zm,zac,zaz,zbU,zaZ] .lf) [6,zm,zac,zaz,zbY,zaU] .lf) [6,zm,zac,zaA,zbU,zaZ] (.nd .lf [6,zm,zac,zaA,zbY,zaU] .lf))))
def t40 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zac,zaT,zbU,zdC] .lf) [6,zm,zac,zbU,zaU,zdC] .lf) [6,zm,zac,zbU,zaU,zeg] (.nd .lf [6,zm,zac,zbU,zaZ,zcj] .lf)) [6,zm,zac,zbU,zaZ,zck] (.nd (.nd (.nd .lf [6,zm,zac,zbU,zaZ,zcl] .lf) [6,zm,zac,zbU,zaZ,zeh] .lf) [6,zm,zac,zbU,zaZ,zcu] (.nd .lf [6,zm,zac,zbU,zbk,zdC] .lf))) [6,zm,zac,zbU,zbl,zeh] (.nd (.nd (.nd (.nd .lf [6,zm,zac,zbY,zaU,zcj] .lf) [6,zm,zac,zbY,zaU,zck] .lf) [6,zm,zac,zbY,zaU,zcl] (.nd .lf [6,zm,zac,zbY,zaU,zeh] .lf)) [6,zm,zac,zbY,zaU,zcu] (.nd (.nd (.nd .lf [6,zm,zac,zbY,zaZ,zcj] .lf) [6,zm,zac,zaU,zcB,zcj] .lf) [6,zm,zac,zaU,zcC,zcj,zdQ] (.nd .lf [6,zm,zac,zaU,zcC,zcj,zec] .lf))))
def t38 : BT := .nd t39 [6,zm,zac,zaT,zbU,zbE] t40
def t42 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zac,zcz,zaZ,zcj] .lf) [6,zm,zac,zcz,zbd,zcj,zec] .lf) [6,zm,zac,zcz,zaF,zdD] (.nd .lf [6,zm,zac,zbi,zcj,zdQ] .lf)) [6,zm,zac,zaF,zdQ,zdD] (.nd (.nd (.nd .lf [6,zm,zag,zaw,zbU,zaU] .lf) [6,zm,zag,zaw,zbU,zaZ] .lf) [6,zm,zag,zaw,zbY,zaU] (.nd .lf [6,zm,zag,zaz,zbU,zaU] .lf))) [6,zm,zag,zaA,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zag,zbU,zaU,zcj] .lf) [6,zm,zag,zbU,zaU,zck] .lf) [6,zm,zag,zbU,zaU,zcl] (.nd .lf [6,zm,zag,zbU,zaU,zeh] .lf)) [6,zm,zag,zbU,zaU,zcu] (.nd (.nd (.nd .lf [6,zm,zag,zbU,zaZ,zcj] .lf) [6,zm,zag,zbY,zaU,zcj] .lf) [6,zm,zas,zaw,zbU,zaU] (.nd .lf [6,zm,zas,zaA,zbU,zaU] .lf))))
def t43 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdq,zdM,zaw,zbU] .lf) [6,zm,zdq,zdM,zaA,zbU] .lf) [6,zm,zdq,zdM,zbU,zcu] (.nd .lf [6,zm,zdq,zdP,zaw,zbU] .lf)) [6,zm,zdq,zau,zbU,zaU] (.nd (.nd (.nd .lf [6,zm,zdq,zaw,zcS,zaU] .lf) [6,zm,zdq,zaw,zdy,zaU] .lf) [6,zm,zdq,zaw,zdN,zbU] (.nd .lf [6,zm,zdq,zaw,zaT,zbU] .lf))) [6,zm,zdq,zaw,zbz,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zdq,zaw,zbU,zaK] .lf) [6,zm,zdq,zaw,zbU,zaU] .lf) [6,zm,zdq,zaw,zbU,zaV] (.nd .lf [6,zm,zdq,zaw,zbU,zbg] .lf)) [6,zm,zdq,zaw,zbU,zbn] (.nd (.nd (.nd .lf [6,zm,zdq,zaw,zbU,zbS] .lf) [6,zm,zdq,zaw,zbU,zaW] .lf) [6,zm,zdq,zaw,zbU,zaX] (.nd .lf [6,zm,zdq,zaw,zbU,zaZ] .lf))))
def t41 : BT := .nd t42 [6,zm,zdq,zdM,zaw,zcS] t43
def t37 : BT := .nd t38 [6,zm,zac,zaU,zcC,zcl,zdQ] t41
def t46 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdq,zaw,zcm,zaU] .lf) [6,zm,zdq,zaw,zcy,zaU] .lf) [6,zm,zdq,zaw,zbW,zaU] (.nd .lf [6,zm,zdq,zaw,zbX,zaU] .lf)) [6,zm,zdq,zaw,zbY,zaU] (.nd (.nd (.nd .lf [6,zm,zdq,zaw,zaU,zcf] .lf) [6,zm,zdq,zaw,zdQ,zdD] .lf) [6,zm,zdq,zaS,zbU,zaU] (.nd .lf [6,zm,zdq,zbQ,zbU,zaU] .lf))) [6,zm,zdq,zax,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zm,zdq,zay,zbU,zaU] .lf) [6,zm,zdq,zaz,zbU,zaU] .lf) [6,zm,zdq,zcS,zaA,zaU] (.nd .lf [6,zm,zdq,zcS,zaU,zcu] .lf)) [6,zm,zdq,zaA,zbU,zaU] (.nd (.nd (.nd .lf [6,zm,zdq,zbU,zdV,zaU] .lf) [6,zm,zdq,zbU,zaU,zaJ] .lf) [6,zm,zdq,zbU,zaU,zcu] (.nd .lf [6,zm,zdq,zbU,zaU,zcw] .lf))))
def t47 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zdq,zcz,zcj,zbr] .lf) [6,zm,zdv,zaw,zbU,zaU] .lf) [6,zm,zdr,zaw,zbU,zaU] (.nd .lf [6,zm,zds,zaw,zbU,zaU] .lf)) [6,zm,zdM,zaw,zbU,zdS] (.nd (.nd (.nd .lf [6,zm,zdM,zaw,zbU,zdT] .lf) [6,zm,zdM,zbU,zdS,zcu] .lf) [6,zm,zdM,zbU,zdT,zcu] (.nd .lf [6,zm,zdM,zcj,zdQ,zcr] .lf))) [6,zm,zaw,zcS,zaU,zdS] (.nd (.nd (.nd (.nd .lf [6,zm,zaw,zcS,zaU,zdT] .lf) [6,zm,zaw,zbU,zaU,zbA] .lf) [6,zm,zaw,zbU,zaU,zck] (.nd .lf [6,zm,zaw,zbU,zaU,zbB] .lf)) [6,zm,zaw,zbU,zaU,zdA] (.nd (.nd (.nd .lf [6,zm,zaw,zbU,zaU,zdS] .lf) [6,zm,zaw,zbU,zaU,zcs] .lf) [6,zm,zaw,zbU,zaU,zdB] (.nd .lf [6,zm,zaw,zbU,zaU,zdT] .lf))))
def t45 : BT := .nd t46 [6,zm,zdq,zaU,zcz,zcu] t47
def t49 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zaw,zbU,zbk,zdS] .lf) [6,zm,zaw,zbU,zbB,zdD] .lf) [6,zm,zaw,zbU,zbB,zdF] (.nd .lf [6,zm,zaw,zbY,zaU,zcj] .lf)) [6,zm,zaw,zbY,zaU,zcr] (.nd (.nd (.nd .lf [6,zm,zaw,zcc,zaU,zdS] .lf) [6,zm,zaw,zcc,zaU,zdT] .lf) [6,zm,zaz,zbU,zaU,zcj] (.nd .lf [6,zm,zaz,zbU,zaU,zeh] .lf))) [6,zm,zcS,zaU,zdS,zcu] (.nd (.nd (.nd (.nd .lf [6,zm,zcS,zaU,zdT,zcu] .lf) [6,zm,zaA,zbU,zaU,zbA] .lf) [6,zm,zaA,zbU,zaU,zdT] (.nd .lf [6,zm,zbU,zdV,zaU,zdS] .lf)) [6,zm,zbU,zdV,zaU,zdT] (.nd (.nd (.nd .lf [6,zm,zbU,zaU,zbA,zcu] .lf) [6,zm,zbU,zaU,zcj,zcs] .lf) [6,zm,zbU,zaU,zbB,zcu] (.nd .lf [6,zm,zbU,zaU,zdS,zcu] .lf))))
def t50 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zm,zbU,zaU,zdT,zcw] .lf) [6,zm,zbY,zaU,zcj,zcr] .lf) [6,zm,zaU,zcz,zdS,zcu] (.nd .lf [6,zm,zaU,zcj,zdQ,zcr] .lf)) [6,zm,zaU,zcj,zdQ,zcD] (.nd (.nd (.nd .lf [6,zm,zaU,zcj,zec,zcr] .lf) [6,zm,zaU,zcj,zec,zcD] .lf) [6,zm,zaU,zcl,zdQ,zcr] (.nd .lf [6,zm,zcz,zcj,zdD,zbr] .lf))) [6,zu,zcY,zac,zbk,zcj] (.nd (.nd (.nd (.nd .lf [6,zu,zdh,zaw,zbU,zaU] .lf) [6,zu,zdq,zaw,zbU,zaU] .lf) [6,zM,zE,zcY,zcc,zaU,zcr] (.nd .lf [6,zM,zcY,zaw,zbU,zbk] .lf)) [6,zM,zdh,zaw,zbU,zaU] (.nd (.nd (.nd .lf [6,zM,zdq,zaw,zbU,zaU] .lf) [6,zP,zdh,zaw,zbU,zaU] .lf) [6,zP,zdq,zaw,zbU,zaU] (.nd .lf [6,zaN,zdh,zac,zbU,zbk] .lf))))
def t48 : BT := .nd t49 [6,zm,zbU,zaU,zdT,zcu] t50
def t44 : BT := .nd t45 [6,zm,zaw,zbU,zbk,zbB] t48
def t36 : BT := .nd t37 [6,zm,zdq,zaw,zbV,zaU] t44
def t54 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaN,zdq,zaw,zbU,zaU] .lf) [6,zbJ,zdh,zaw,zbU,zaU] .lf) [6,zbJ,zdq,zaw,zbU,zaU] (.nd (.nd .lf [6,zp,zcY,zaU,zcj,zcr] .lf) [6,zp,zdq,zaw,zbU,zaU] .lf)) [6,zs,zdh,zaw,zbU,zaU] (.nd (.nd (.nd .lf [6,zs,zdq,zaw,zbU,zaU] .lf) [6,zw,zK,zbU,zbd,zbr] .lf) [6,zcW,zE,zbU,zaU,zen] (.nd .lf [6,zx,zdh,zac,zaU,zdQ] .lf))) [6,zx,zac,zaU,zcj,zdQ] (.nd (.nd (.nd (.nd .lf [6,zx,zdq,zaw,zbU,zaU] .lf) [6,zdI,zK,zcY,zbU,zbd] .lf) [6,zy,zak,zdq,zbU,zaU] (.nd .lf [6,zz,zcY,zac,zbU,zaU] .lf)) [6,zz,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [6,zz,zac,zbU,zaU,zdD] .lf) [6,zB,zak,zdq,zbU,zaU] .lf) [6,zC,zcY,zak,zbU,zaU] (.nd .lf [6,zA,zak,zdq,zcS,zaU] .lf))))
def t55 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zD,zak,zdq,zbU,zaU] .lf) [6,zE,zK,zac,zbZ,zaU] .lf) [6,zE,zU,zda,zbU,zaU] (.nd .lf [6,zE,zU,zag,zbU,zaU] .lf)) [6,zE,zU,zdq,zbU,zdD] (.nd (.nd (.nd .lf [6,zE,zU,zdq,zaU,zdQ] .lf) [6,zE,zU,zbU,zdD,zbr] .lf) [6,zE,zU,zaU,zdQ,zcr] (.nd .lf [6,zE,zcY,zac,zdK,zcc,zcz] .lf))) [6,zE,zcY,zac,zcI,zcc,zbd] (.nd (.nd (.nd (.nd .lf [6,zE,zcY,zac,zcQ,zcz,zbd] .lf) [6,zE,zcY,zac,zcc,zcz,zbd] .lf) [6,zE,zcY,zac,zcc,zbd,zec] (.nd .lf [6,zE,zcY,zak,zcm,zbr] .lf)) [6,zE,zcY,zak,zbn,zcr] (.nd (.nd (.nd .lf [6,zE,zcY,zaE,zcz,zcr] .lf) [6,zE,zcY,zaE,zcz,zbr] .lf) [6,zE,zcY,zcc,zcz,zbd,zdY] (.nd .lf [6,zE,zcY,zcc,zcz,zbd,zcr] .lf))))
def t53 : BT := .nd t54 [6,zA,zak,zdq,zbU,zaU] t55
def t57 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zE,zcY,zcc,zcz,zbd,zcD] .lf) [6,zE,zcY,zcc,zbd,zcD] .lf) [6,zE,zdd,zcc,zdD,zcr] (.nd .lf [6,zE,zdd,zbd,zdQ,zbr] .lf)) [6,zE,zdJ,zak,zdq,zbU] (.nd (.nd (.nd .lf [6,zE,zac,zak,zdM,zbY] .lf) [6,zE,zac,zak,zcS,zaZ] .lf) [6,zE,zac,zak,zbU,zaZ] (.nd .lf [6,zE,zac,zak,zbU,zbl] .lf))) [6,zE,zac,zak,zbY,zaU] (.nd (.nd (.nd (.nd .lf [6,zE,zac,zak,zbY,zaZ] .lf) [6,zE,zac,zdq,zcc,zcz,zbd] .lf) [6,zE,zac,zbU,zcc,zaZ,zbd] (.nd .lf [6,zE,zac,zbU,zaZ,zem] .lf)) [6,zE,zac,zbY,zcc,zaU,zbd] (.nd (.nd (.nd .lf [6,zE,zac,zbY,zaU,zem] .lf) [6,zE,zac,zaE,zcz,zdQ] .lf) [6,zE,zac,zaE,zcz,zdD] (.nd .lf [6,zE,zac,zaE,zdQ,zdD] .lf))))
def t58 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zE,zac,zcc,zcz,zbd,zdQ] .lf) [6,zE,zac,zcc,zcz,zbd,zdD] .lf) [6,zE,zac,zcc,zcz,zbd,zec] (.nd .lf [6,zE,zac,zcc,zbd,zdQ,zdD] .lf)) [6,zE,zac,zcc,zbd,zec] (.nd (.nd (.nd .lf [6,zE,zag,zak,zdM,zbU] .lf) [6,zE,zag,zak,zcS,zaU] .lf) [6,zE,zag,zak,zbU,zaU] (.nd .lf [6,zE,zag,zak,zbU,zbk] .lf))) [6,zE,zag,zbU,zcc,zaU,zbd] (.nd (.nd (.nd (.nd .lf [6,zE,zag,zbU,zaU,zdW] .lf) [6,zE,zag,zbU,zaU,zem] .lf) [6,zE,zaQ,zak,zbU,zaU] (.nd .lf [6,zE,zbO,zak,zbU,zaU] .lf)) [6,zE,zak,zas,zbU,zaU] (.nd (.nd (.nd .lf [6,zE,zak,zdq,zdM,zcS] .lf) [6,zE,zak,zdq,zdM,zbU] .lf) [6,zE,zak,zdq,zdP,zbU] (.nd .lf [6,zE,zak,zdq,zcS,zaU] .lf))))
def t56 : BT := .nd t57 [6,zE,zac,zcc,zcz,zbd,zbD] t58
def t52 : BT := .nd t53 [6,zE,zcY,zcc,zcz,zbd,zbr] t56
def t61 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zE,zak,zdq,zdy,zaU] .lf) [6,zE,zak,zdq,zdN,zbU] .lf) [6,zE,zak,zdq,zaT,zbU] (.nd .lf [6,zE,zak,zdq,zbz,zaU] .lf)) [6,zE,zak,zdq,zbU,zaK] (.nd (.nd (.nd .lf [6,zE,zak,zdq,zbU,zaU] .lf) [6,zE,zak,zdq,zbU,zaV] .lf) [6,zE,zak,zdq,zbU,zbg] (.nd .lf [6,zE,zak,zdq,zbU,zbn] .lf))) [6,zE,zak,zdq,zbU,zbS] (.nd (.nd (.nd (.nd .lf [6,zE,zak,zdq,zbU,zaX] .lf) [6,zE,zak,zdq,zbU,zbe] .lf) [6,zE,zak,zdq,zbU,zbi] (.nd .lf [6,zE,zak,zdq,zbU,zbk] .lf)) [6,zE,zak,zdq,zbV,zaU] (.nd (.nd (.nd .lf [6,zE,zak,zdq,zcm,zaU] .lf) [6,zE,zak,zdq,zcy,zaU] .lf) [6,zE,zak,zdq,zbX,zaU] (.nd .lf [6,zE,zak,zdq,zcd,zaU] .lf))))
def t62 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zE,zak,zdq,zaU,zch] .lf) [6,zE,zak,zdq,zdQ,zdD] .lf) [6,zE,zak,zdv,zbU,zaU] (.nd .lf [6,zE,zak,zdu,zbU,zaU] .lf)) [6,zE,zak,zbU,zaU,zbA] (.nd (.nd (.nd .lf [6,zE,zak,zbU,zaU,zdB] .lf) [6,zE,zak,zbU,zaU,zeq] .lf) [6,zE,zaq,zdq,zbU,zaU] (.nd .lf [6,zE,zaR,zdq,zbU,zaU] .lf))) [6,zE,zbP,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zE,zan,zdq,zbU,zaU] .lf) [6,zE,zdq,zat,zbU,zaU] .lf) [6,zE,zdq,zbU,zaU,zdW] (.nd .lf [6,zE,zdq,zbU,zaU,zaI] .lf)) [6,zE,zbU,zbd,zbr,zep] (.nd (.nd (.nd .lf [6,zE,zcc,zaU,zcr,zep] .lf) [6,zE,zcc,zbd,zdQ,zbr] .lf) [6,zE,zcc,zbd,zdD,zcr] (.nd .lf [6,zN,zak,zdq,zbU,zaU] .lf))))
def t60 : BT := .nd t61 [6,zE,zak,zdq,zaU,zcf] t62
def t64 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaO,zak,zdq,zbU,zaU] .lf) [6,zbK,zak,zdq,zbU,zaU] .lf) [6,zF,zak,zdq,zbU,zaU] (.nd .lf [6,zG,zak,zdq,zbU,zaU] .lf)) [6,zH,zak,zdq,zbU,zaU] (.nd (.nd (.nd .lf [6,zJ,zac,zak,zbU,zaZ] .lf) [6,zJ,zac,zak,zbY,zaU] .lf) [6,zJ,zag,zak,zbU,zaU] (.nd .lf [6,zJ,zak,zdq,zbU,zaU] .lf))) [6,zK,zbx,zdd,zac,zbU] (.nd (.nd (.nd (.nd .lf [6,zK,zbx,zac,zbU,zbd] .lf) [6,zK,zaB,zdd,zac,zaU] .lf) [6,zK,zS,zdd,zbU,zdD] (.nd .lf [6,zK,zS,zdd,zaU,zdQ] .lf)) [6,zK,zcY,zac,zaD,zaU,zcC] (.nd (.nd (.nd .lf [6,zK,zcY,zac,zbV,zbk] .lf) [6,zK,zcY,zac,zcc,zaX] .lf) [6,zK,zcY,zac,zcc,zcz,zbd] (.nd .lf [6,zK,zcY,zaf,zcc,zaU] .lf))))
def t65 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zK,zcY,zaw,zbV,zaU] .lf) [6,zK,zcY,zcS,zbd,zbr] .lf) [6,zK,zcY,zaD,zbU,zbd,zbr] (.nd .lf [6,zK,zcY,zbU,zbd,zcC,zbr] .lf)) [6,zK,zcY,zbU,zbd,zbr] (.nd (.nd (.nd .lf [6,zK,zcY,zbU,zbd,zcD] .lf) [6,zK,zcY,zbd,zdQ,zbr] .lf) [6,zK,zdc,zac,zcc,zaU] (.nd .lf [6,zK,zdd,zac,zdM,zdQ] .lf))) [6,zK,zdd,zac,zcS,zdD] (.nd (.nd (.nd (.nd .lf [6,zK,zdd,zac,zbU,zdD] .lf) [6,zK,zdd,zac,zaU,zdQ] .lf) [6,zK,zdd,zac,zdQ,zdD] (.nd .lf [6,zK,zdd,zbU,zdY,zdD] .lf)) [6,zK,zdd,zbU,zdD,zcr] (.nd (.nd (.nd .lf [6,zK,zdd,zaU,zdY,zdQ] .lf) [6,zK,zdd,zaU,zdQ,zbr] .lf) [6,zK,zdh,zac,zbV,zaU] (.nd .lf [6,zK,zac,zdK,zbU,zdD] .lf))))
def t63 : BT := .nd t64 [6,zK,zcY,zdK,zbU,zbr] t65
def t59 : BT := .nd t60 [6,zQ,zak,zdq,zbU,zaU] t63
def t51 : BT := .nd t52 [6,zE,zak,zdq,zcS,zbk] t59
def t35 : BT := .nd t36 [6,zaN,zdh,zaw,zbU,zaU] t51
def t3 : BT := .nd t4 [6,zm,zdh,zbU,zdV,zaU] t35
def t71 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zK,zac,zcS,zaU,zep] .lf) [6,zK,zac,zcS,zbd,zdD] .lf) [6,zK,zac,zaD,zbU,zbd,zdD] (.nd (.nd .lf [6,zK,zac,zbU,zaU,zep] .lf) [6,zK,zac,zbU,zaU,zeq] .lf)) [6,zK,zac,zbU,zaU,zer] (.nd (.nd (.nd .lf [6,zK,zac,zbU,zaZ,zbd] .lf) [6,zK,zac,zbU,zbd,zdD] .lf) [6,zK,zac,zbU,zbd,zec] (.nd .lf [6,zK,zac,zbU,zbd,zdG] .lf))) [6,zK,zac,zbU,zbC,zdD] (.nd (.nd (.nd (.nd .lf [6,zK,zac,zaU,zbC,zdQ] .lf) [6,zK,zag,zak,zbU,zaU] .lf) [6,zK,zak,zdq,zdM,zbU] (.nd .lf [6,zK,zak,zdq,zcS,zaU] .lf)) [6,zK,zak,zdq,zbU,zaU] (.nd (.nd (.nd .lf [6,zK,zak,zbU,zaU,zbA] .lf) [6,zK,zak,zbU,zaU,zdT] .lf) [6,zK,zak,zbU,zaU,zdG] (.nd .lf [6,zK,zdq,zbU,zaU,zdW] .lf))))
def t72 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zK,zdq,zbU,zbd,zbr] .lf) [6,zK,zbU,zaU,zdY,zep] .lf) [6,zK,zbU,zaU,zcr,zep] (.nd .lf [6,zK,zbU,zaU,zbr,zep] .lf)) [6,zK,zbU,zaU,zbt,zdG] (.nd (.nd (.nd .lf [6,zK,zbU,zbd,zdY,zdD] .lf) [6,zK,zbU,zbd,zbD,zbr] .lf) [6,zK,zbU,zbd,zdQ,zbr] (.nd .lf [6,zK,zbU,zbd,zdD,zcr] .lf))) [6,zK,zbU,zbd,zdD,zbr] (.nd (.nd (.nd (.nd .lf [6,zU,zdq,zaw,zbU,zaU] .lf) [6,zcY,zac,zcc,zaX,zcj] .lf) [6,zcY,zac,zcc,zcz,zbd,zcj] (.nd .lf [6,zcY,zac,zcc,zcz,zbd,zcl] .lf)) [6,zcY,zac,zcc,zcz,zbd,zeh] (.nd (.nd (.nd .lf [6,zcY,zac,zcz,zbd,zcl] .lf) [6,zcY,zbU,zbd,zcl,zbr] .lf) [6,zcY,zbU,zbd,zef,zbr] (.nd .lf [6,zcY,zcc,zaU,zbd,zcl,zcr] .lf))))
def t70 : BT := .nd t71 [6,zK,zdq,zbU,zaU,zbt] t72
def t74 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zdd,zac,zaA,zaU,zdQ] .lf) [6,zdd,zac,zbU,zcl,zdD] .lf) [6,zdd,zac,zbU,zdD,zef] (.nd .lf [6,zdd,zac,zaU,zdQ,zef] .lf)) [6,zdd,zdq,zaA,zbU,zaU] (.nd (.nd (.nd .lf [6,zV,zak,zdq,zbU,zaU] .lf) [6,zdh,zdM,zaw,zbU,zem] .lf) [6,zdh,zaw,zcS,zaU,zem] (.nd .lf [6,zdh,zaw,zbU,zaE,zaU] .lf))) [6,zdh,zaw,zbU,zaU,zem] (.nd (.nd (.nd (.nd .lf [6,zdh,zaw,zbU,zaU,zen] .lf) [6,zdh,zaw,zbU,zbk,zem] .lf) [6,zdh,zaw,zbU,zdD,zem] (.nd .lf [6,zdh,zbU,zaU,zem,zcu] .lf)) [6,zcP,zak,zdq,zbU,zaU] (.nd (.nd (.nd .lf [6,zac,zaA,zbU,zaU,zep] .lf) [6,zac,zaA,zbU,zbd,zdD] .lf) [6,zac,zbU,zaU,zcl,zep] (.nd .lf [6,zac,zbU,zaU,zef,zep] .lf))))
def t75 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zac,zbU,zbd,zdD,zef] .lf) [6,zac,zcc,zaU,zbd,zcl,zdQ] .lf) [6,zag,zak,zaw,zbU,zaU] (.nd .lf [6,zag,zak,zaA,zbU,zaU] .lf)) [6,zag,zak,zbU,zaU,zcj] (.nd (.nd (.nd .lf [6,zag,zak,zbU,zaU,zeh] .lf) [6,zak,zdq,zdM,zaw,zbU] .lf) [6,zak,zdq,zdM,zbU,zcj] (.nd .lf [6,zak,zdq,zdM,zbU,zeh] .lf))) [6,zak,zdq,zaw,zcS,zaU] (.nd (.nd (.nd (.nd .lf [6,zak,zdq,zaw,zbU,zaU] .lf) [6,zak,zdq,zcS,zaU,zcj] .lf) [6,zak,zdq,zcS,zaU,zeh] (.nd .lf [6,zak,zdq,zaA,zbU,zaU] .lf)) [6,zak,zdq,zbU,zdV,zaU] (.nd (.nd (.nd .lf [6,zak,zdq,zbU,zaU,zaF] .lf) [6,zak,zdq,zbU,zaU,zcj] .lf) [6,zak,zdq,zbU,zaU,zcl] (.nd .lf [6,zak,zdq,zbU,zaU,zef] .lf))))
def t73 : BT := .nd t74 [6,zac,zbU,zbd,zcl,zdD] t75
def t69 : BT := .nd t70 [6,zdd,zac,zaA,zbU,zdD] t73
def t78 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zak,zdq,zbU,zaU,zei] .lf) [6,zak,zdq,zbU,zaU,zej] .lf) [6,zak,zdq,zbU,zaU,zcu] (.nd .lf [6,zak,zdq,zbU,zaU,zcw] .lf)) [6,zak,zdq,zbU,zbk,zeh] (.nd (.nd (.nd .lf [6,zak,zdq,zaU,zcz,zcj] .lf) [6,zak,zaw,zbU,zaU,zbA] .lf) [6,zak,zaw,zbU,zaU,zdT] (.nd .lf [6,zak,zaw,zbU,zaU,zdG] .lf))) [6,zdq,zdt,zaA,zbU,zaU] (.nd (.nd (.nd (.nd .lf [6,zdq,zdM,zaw,zbU,zem] .lf) [6,zdq,zaw,zcS,zaU,zem] .lf) [6,zdq,zaw,zbU,zaE,zaU] (.nd .lf [6,zdq,zaw,zbU,zaU,zdW] .lf)) [6,zdq,zaw,zbU,zaU,zem] (.nd (.nd (.nd .lf [6,zdq,zaw,zbU,zaU,zen] .lf) [6,zdq,zaA,zbU,zaU,zbd] .lf) [6,zdq,zaA,zbU,zaU,zdW] (.nd .lf [6,zdq,zaA,zbU,zaU,zbt] .lf))))
def t79 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zdq,zbU,zaU,zem,zcu] .lf) [6,zaw,zbU,zaU,zdS,zem] .lf) [6,zaw,zbU,zaU,zdT,zem] (.nd .lf [6,zaU,zcj,zdQ,zcr,zem] .lf)) [7,za,zm,zE,zac,zbU,zaZ] (.nd (.nd (.nd .lf [7,za,zm,zE,zac,zbY,zaU] .lf) [7,za,zm,zE,zag,zbU,zaU] .lf) [7,zb,zm,zJ,zac,zbU,zaU] (.nd .lf [7,zb,zm,zcY,zac,zaU,zcz,zcj] .lf))) [7,zb,zm,zdh,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zb,zm,zdq,zaw,zbU,zaU] .lf) [7,zb,zE,zak,zdq,zbU,zaU] .lf) [7,zb,zK,zcY,zac,zbU,zbk] (.nd .lf [7,zb,zcY,zak,zaw,zbU,zaU] .lf)) [7,zt,zm,zE,zac,zbU,zaZ] (.nd (.nd (.nd .lf [7,zt,zm,zE,zac,zbY,zaU] .lf) [7,zt,zm,zE,zag,zbU,zaU] .lf) [7,zt,zm,zdh,zaw,zbU,zaU] (.nd .lf [7,zt,zm,zdq,zaw,zbU,zaU] .lf))))
def t77 : BT := .nd t78 [6,zdq,zaA,zbU,zaU,zem] t79
def t81 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zL,zm,zE,zac,zbY,zaU] .lf) [7,zL,zm,zE,zag,zbU,zaU] .lf) [7,zL,zm,zcY,zaw,zbU,zbk] (.nd .lf [7,zL,zm,zdh,zaw,zbU,zaU] .lf)) [7,zL,zm,zdq,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zL,zE,zak,zdq,zbU,zaU] .lf) [7,zO,zm,zE,zac,zbU,zaZ] .lf) [7,zO,zm,zE,zac,zbY,zaU] (.nd .lf [7,zO,zm,zE,zag,zbU,zaU] .lf))) [7,zO,zm,zdh,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zO,zm,zdq,zaw,zbU,zaU] .lf) [7,zO,zE,zak,zdq,zbU,zaU] .lf) [7,zaL,zm,zdh,zac,zbU,zbk] (.nd .lf [7,zaL,zm,zdh,zaw,zbU,zaU] .lf)) [7,zaL,zm,zdq,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zbH,zm,zdh,zaw,zbU,zaU] .lf) [7,zbH,zm,zdq,zaw,zbU,zaU] .lf) [7,zbH,zE,zak,zdq,zbU,zaU] (.nd .lf [7,zc,zm,zcW,zE,zbU,zaU] .lf))))
def t82 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zc,zm,zcY,zV,zbU,zaU] .lf) [7,zc,zm,zdh,zaw,zbU,zaU] .lf) [7,zc,zm,zdq,zaw,zbU,zaU] (.nd .lf [7,zd,zm,zE,zac,zbU,zaZ] .lf)) [7,zd,zm,zdh,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zd,zE,zak,zdq,zbU,zaU] .lf) [7,ze,zm,zE,zac,zbY,zaU] .lf) [7,ze,zm,zdh,zaw,zbU,zaU] (.nd .lf [7,ze,zE,zak,zdq,zbU,zaU] .lf))) [7,ze,zK,zcY,zac,zcc,zaU] (.nd (.nd (.nd (.nd .lf [7,zf,zg,zE,zac,zbU,zaU] .lf) [7,zf,zm,zE,zac,zbU,zaU] .lf) [7,zf,zE,zac,zbU,zaU,zem] (.nd .lf [7,zf,zK,zac,zbU,zaU] .lf)) [7,zg,zl,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zg,zl,zE,zbU,zaU,zdY] .lf) [7,zg,zm,zB,zac,zbU,zaU] .lf) [7,zg,zm,zA,zac,zbU,zaU] (.nd .lf [7,zg,zm,zD,zac,zbU,zaU] .lf))))
def t80 : BT := .nd t81 [7,zc,zm,zE,zag,zbU,zaU] t82
def t76 : BT := .nd t77 [7,zL,zm,zE,zac,zbU,zaZ] t80
def t68 : BT := .nd t69 [6,zak,zdq,zbU,zaU,zeh] t76
def t86 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zm,zE,zY,zbU,zaU] .lf) [7,zg,zm,zE,zaa,zbU,zaU] .lf) [7,zg,zm,zE,zac,zdM,zcS] (.nd (.nd .lf [7,zg,zm,zE,zac,zdM,zbU] .lf) [7,zg,zm,zE,zac,zcS,zaU] .lf)) [7,zg,zm,zE,zac,zcS,zbk] (.nd (.nd (.nd .lf [7,zg,zm,zE,zac,zbz,zaU] .lf) [7,zg,zm,zE,zac,zbU,zaK] .lf) [7,zg,zm,zE,zac,zbU,zaU] (.nd .lf [7,zg,zm,zE,zac,zbU,zaU,zcC] .lf))) [7,zg,zm,zE,zac,zbU,zaV] (.nd (.nd (.nd (.nd .lf [7,zg,zm,zE,zac,zbU,zbg] .lf) [7,zg,zm,zE,zac,zbU,zbn] .lf) [7,zg,zm,zE,zac,zbU,zcz,zbd] (.nd .lf [7,zg,zm,zE,zac,zbU,zaZ] .lf)) [7,zg,zm,zE,zac,zbU,zbe] (.nd (.nd (.nd .lf [7,zg,zm,zE,zac,zbU,zbk] .lf) [7,zg,zm,zE,zac,zbV,zaU] .lf) [7,zg,zm,zE,zac,zcm,zaU] (.nd .lf [7,zg,zm,zE,zac,zbY,zaU] .lf))))
def t87 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zm,zE,zac,zcd,zaU] .lf) [7,zg,zm,zE,zac,zaU,zcf] .lf) [7,zg,zm,zE,zao,zbU,zaU] (.nd .lf [7,zg,zm,zE,zag,zbU,zaU] .lf)) [7,zg,zm,zE,zal,zbU,zaU] (.nd (.nd (.nd .lf [7,zg,zm,zE,zdM,zaw,zbU] .lf) [7,zg,zm,zE,zdM,zbU,zdY] .lf) [7,zg,zm,zE,zdM,zbU,zcr] (.nd .lf [7,zg,zm,zE,zaw,zcS,zaU] .lf))) [7,zg,zm,zE,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zg,zm,zE,zaw,zbU,zbk] .lf) [7,zg,zm,zE,zcS,zaU,zdY] .lf) [7,zg,zm,zE,zcS,zaU,zbr] (.nd .lf [7,zg,zm,zE,zbU,zdV,zaU] .lf)) [7,zg,zm,zE,zbU,zaU,zdY] (.nd (.nd (.nd .lf [7,zg,zm,zE,zbU,zaU,zaG] .lf) [7,zg,zm,zE,zbU,zaU,zcr] .lf) [7,zg,zm,zE,zbU,zaU,zbr] (.nd .lf [7,zg,zm,zE,zbU,zaU,zcD] .lf))))
def t85 : BT := .nd t86 [7,zg,zm,zE,zac,zcc,zaU,zcz] t87
def t89 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zm,zE,zbU,zaU,zcu] .lf) [7,zg,zm,zE,zbU,zdY,zbk] .lf) [7,zg,zm,zE,zbU,zbk,zcr] (.nd .lf [7,zg,zm,zE,zbU,zbk,zbr] .lf)) [7,zg,zm,zE,zbU,zbk,zbv] (.nd (.nd (.nd .lf [7,zg,zm,zN,zac,zbU,zaU] .lf) [7,zg,zm,zQ,zac,zbU,zaU] .lf) [7,zg,zm,zbK,zac,zbU,zaU] (.nd .lf [7,zg,zm,zF,zac,zbU,zaU] .lf))) [7,zg,zm,zG,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zg,zm,zH,zac,zbU,zaU] .lf) [7,zg,zm,zJ,zac,zbU,zaU] .lf) [7,zg,zm,zK,zac,zdM,zbU] (.nd .lf [7,zg,zm,zK,zac,zcS,zaU] .lf)) [7,zg,zm,zK,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zg,zm,zK,zbU,zaU,zdY] .lf) [7,zg,zm,zK,zbU,zaU,zcr] .lf) [7,zg,zm,zK,zbU,zaU,zbr] (.nd .lf [7,zg,zm,zV,zac,zbU,zaU] .lf))))
def t90 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zm,zcP,zac,zbU,zaU] .lf) [7,zg,zm,zac,zdM,zaw,zbU] .lf) [7,zg,zm,zac,zdM,zbU,zcj] (.nd .lf [7,zg,zm,zac,zdM,zbU,zeh] .lf)) [7,zg,zm,zac,zaw,zcS,zaU] (.nd (.nd (.nd .lf [7,zg,zm,zac,zaw,zbU,zaU] .lf) [7,zg,zm,zac,zcS,zaU,zcj] .lf) [7,zg,zm,zac,zcS,zaU,zeh] (.nd .lf [7,zg,zm,zac,zaA,zbU,zaU] .lf))) [7,zg,zm,zac,zbU,zdV,zaU] (.nd (.nd (.nd (.nd .lf [7,zg,zm,zac,zbU,zaU,zaF] .lf) [7,zg,zm,zac,zbU,zaU,zcj] .lf) [7,zg,zm,zac,zbU,zaU,zcl] (.nd .lf [7,zg,zm,zac,zbU,zaU,zef] .lf)) [7,zg,zm,zac,zbU,zaU,zeh] (.nd (.nd (.nd .lf [7,zg,zm,zac,zbU,zaU,zcu] .lf) [7,zg,zm,zac,zbU,zbk,zeh] .lf) [7,zg,zm,zac,zaU,zcz,zcj] (.nd .lf [7,zg,zm,zdq,zaw,zbU,zaU] .lf))))
def t88 : BT := .nd t89 [7,zg,zm,zdh,zaw,zbU,zaU] t90
def t84 : BT := .nd t85 [7,zg,zm,zE,zbU,zaU,zbv] t88
def t93 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zm,zaw,zbU,zaU,zcj] .lf) [7,zg,zm,zaw,zbU,zaU,zeh] .lf) [7,zg,zm,zaw,zbU,zaU,zcr] (.nd .lf [7,zg,zm,zbU,zaU,zdY,zcj] .lf)) [7,zg,zm,zbU,zaU,zdY,zeh] (.nd (.nd (.nd .lf [7,zg,zm,zbU,zaU,zcj,zcr] .lf) [7,zg,zm,zbU,zaU,zcj,zbr] .lf) [7,zg,zm,zbU,zaU,zcj,zcu] (.nd .lf [7,zg,zm,zbU,zaU,zeh,zcr] .lf))) [7,zg,zm,zbU,zaU,zeh,zbr] (.nd (.nd (.nd (.nd .lf [7,zg,zm,zbU,zaU,zcr,zcu] .lf) [7,zg,zu,zE,zac,zbU,zaU] .lf) [7,zg,zM,zE,zac,zbU,zaU] (.nd .lf [7,zg,zP,zE,zac,zbU,zaU] .lf)) [7,zg,zp,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zg,zs,zE,zac,zbU,zaU] .lf) [7,zg,zD,zac,zbU,zaU,zem] .lf) [7,zg,zE,zac,zak,zdM,zbU] (.nd .lf [7,zg,zE,zac,zak,zcS,zaU] .lf))))
def t94 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zE,zac,zak,zbU,zbk] .lf) [7,zg,zE,zac,zdM,zbU,zem] .lf) [7,zg,zE,zac,zcS,zaU,zem] (.nd .lf [7,zg,zE,zac,zbU,zaE,zaU] .lf)) [7,zg,zE,zac,zbU,zcc,zaU,zbd] (.nd (.nd (.nd .lf [7,zg,zE,zac,zbU,zaU,zem] .lf) [7,zg,zE,zac,zbU,zaU,zep] .lf) [7,zg,zE,zac,zbU,zbk,zem] (.nd .lf [7,zg,zE,zag,zbU,zaU,zem] .lf))) [7,zg,zE,zak,zbU,zaU,zdY] (.nd (.nd (.nd (.nd .lf [7,zg,zE,zaw,zbU,zaU,zem] .lf) [7,zg,zE,zbU,zaU,zdY,zem] .lf) [7,zg,zE,zbU,zaU,zcr,zem] (.nd .lf [7,zg,zE,zbU,zaU,zbr,zem] .lf)) [7,zg,zJ,zac,zbU,zaU,zem] (.nd (.nd (.nd .lf [7,zg,zK,zac,zak,zbU,zaU] .lf) [7,zg,zK,zac,zbU,zaU,zbd] .lf) [7,zg,zK,zac,zbU,zaU,zem] (.nd .lf [7,zg,zac,zak,zaw,zbU,zaU] .lf))))
def t92 : BT := .nd t93 [7,zg,zE,zac,zak,zbU,zaU] t94
def t96 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zg,zac,zak,zbU,zaU,zeh] .lf) [7,zg,zac,zaw,zbU,zaU,zem] .lf) [7,zg,zac,zbU,zaU,zcj,zem] (.nd .lf [7,zg,zac,zbU,zaU,zeh,zem] .lf)) [7,zh,zm,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zh,zm,zE,zac,zbU,zbk] .lf) [7,zh,zm,zE,zaw,zbU,zaU] .lf) [7,zh,zm,zE,zbU,zaU,zcr] (.nd .lf [7,zh,zm,zE,zbU,zaU,zbr] .lf))) [7,zh,zm,zac,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zh,zE,zac,zak,zbU,zaU] .lf) [7,zh,zE,zac,zbU,zaU,zem] .lf) [7,zaM,zm,zE,zac,zbU,zaU] (.nd .lf [7,zaM,zm,zE,zac,zbU,zaU,zcC] .lf)) [7,zaM,zE,zac,zbU,zcc,zaU,zbd] (.nd (.nd (.nd .lf [7,zbI,zm,zE,zac,zbU,zaU] .lf) [7,zbI,zm,zE,zac,zbU,zbk] .lf) [7,zbI,zE,zac,zbU,zcc,zaU,zbd] (.nd .lf [7,zi,zm,zE,zac,zbU,zaU] .lf))))
def t97 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zi,zm,zE,zag,zbU,zaU] .lf) [7,zj,zm,zE,zac,zbU,zaU] .lf) [7,zj,zm,zE,zac,zbU,zaZ] (.nd .lf [7,zj,zm,zE,zaw,zbU,zaU] .lf)) [7,zk,zm,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zk,zm,zE,zac,zbU,zbk] .lf) [7,zk,zm,zE,zac,zbY,zaU] .lf) [7,zk,zm,zE,zaw,zbU,zaU] (.nd .lf [7,zl,zcW,zE,zbU,zaU] .lf))) [7,zl,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zl,zE,zcY,zbU,zaU,zdY] .lf) [7,zm,zn,zE,zac,zbU,zaZ] .lf) [7,zm,zn,zE,zac,zbY,zaU] (.nd .lf [7,zm,zn,zE,zag,zbU,zaU] .lf)) [7,zm,zn,zcY,zaU,zcj,zcr] (.nd (.nd (.nd .lf [7,zm,zn,zdh,zaw,zbU,zaU] .lf) [7,zm,zn,zdq,zaw,zbU,zaU] .lf) [7,zm,zq,zE,zac,zbU,zaZ] (.nd .lf [7,zm,zq,zE,zac,zbY,zaU] .lf))))
def t95 : BT := .nd t96 [7,zi,zm,zE,zac,zbU,zbk] t97
def t91 : BT := .nd t92 [7,zg,zac,zak,zbU,zaU,zcj] t95
def t83 : BT := .nd t84 [7,zg,zm,zaw,zbU,zaU,zdY] t91
def t67 : BT := .nd t68 [7,zg,zm,zE,zdJ,zac,zbU] t83
def t102 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zq,zdh,zaw,zbU,zaU] .lf) [7,zm,zq,zdq,zaw,zbU,zaU] .lf) [7,zm,zv,zdh,zac,zaU,zdQ] (.nd (.nd .lf [7,zm,zv,zdh,zaw,zbU,zaU] .lf) [7,zm,zv,zac,zaU,zcj,zdQ] .lf)) [7,zm,zw,zE,zac,zdM,zbU] (.nd (.nd (.nd .lf [7,zm,zw,zE,zac,zcS,zaU] .lf) [7,zm,zw,zE,zac,zbU,zaU] .lf) [7,zm,zw,zE,zbU,zaU,zdY] (.nd .lf [7,zm,zw,zE,zbU,zaU,zcr] .lf))) [7,zm,zw,zK,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zw,zK,zbU,zaU,zcr] .lf) [7,zm,zw,zK,zbU,zaU,zbr] .lf) [7,zm,zw,zac,zaw,zbU,zaU] (.nd .lf [7,zm,zw,zac,zbU,zaU,zcj] .lf)) [7,zm,zcW,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zcW,zE,zdq,zbU,zaU] .lf) [7,zm,zcW,zE,zbU,zaU,zdY] .lf) [7,zm,zdI,zE,zcY,zbU,zaU] (.nd .lf [7,zm,zy,zcY,zac,zcS,zaU] .lf))))
def t103 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zy,zcY,zac,zbU,zdD] .lf) [7,zm,zy,zcY,zac,zaU,zdQ] .lf) [7,zm,zy,zcY,zbU,zaU,zdY] (.nd .lf [7,zm,zy,zcY,zbU,zaU,zcr] .lf)) [7,zm,zy,zcY,zbU,zaU,zbr] (.nd (.nd (.nd .lf [7,zm,zy,zac,zdq,zbU,zaU] .lf) [7,zm,zy,zac,zbU,zaU,zdD] .lf) [7,zm,zB,zcY,zac,zbU,zaU] (.nd .lf [7,zm,zB,zcY,zaw,zbU,zaU] .lf))) [7,zm,zB,zcY,zbU,zaU,zdY] (.nd (.nd (.nd (.nd .lf [7,zm,zcO,zE,zcY,zbU,zaU] .lf) [7,zm,zA,zcY,zac,zcS,zaU] .lf) [7,zm,zA,zcY,zac,zbU,zaU] (.nd .lf [7,zm,zA,zcY,zac,zaU,zcj] .lf)) [7,zm,zD,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zJ,zac,zcS,zaU] .lf) [7,zm,zE,zJ,zac,zbU,zaU] .lf) [7,zm,zE,zbx,zcY,zac,zbU] (.nd .lf [7,zm,zE,zbx,zac,zdM,zbU] .lf))))
def t101 : BT := .nd t102 [7,zm,zy,zcY,zac,zbU,zaU] t103
def t105 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zbx,zac,zbU,zbD] .lf) [7,zm,zE,zaB,zcY,zac,zaU] .lf) [7,zm,zE,zaB,zac,zbU,zaU] (.nd .lf [7,zm,zE,zR,zdq,zbU,zdD] .lf)) [7,zm,zE,zR,zdq,zaU,zdQ] (.nd (.nd (.nd .lf [7,zm,zE,zR,zbU,zdD,zbr] .lf) [7,zm,zE,zR,zaU,zdQ,zcr] .lf) [7,zm,zE,zbL,zac,zbU,zdD] (.nd .lf [7,zm,zE,zS,zcY,zbU,zaU] .lf))) [7,zm,zE,zT,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zT,zac,zbU,zbk] .lf) [7,zm,zE,zcX,zac,zbU,zaU] .lf) [7,zm,zE,zcK,zac,zcS,zaU] (.nd .lf [7,zm,zE,zcK,zac,zbU,zaU] .lf)) [7,zm,zE,zcU,zac,zdM,zbU] (.nd (.nd (.nd .lf [7,zm,zE,zcU,zac,zbU,zaU] .lf) [7,zm,zE,zcY,zab,zbU,zaU] .lf) [7,zm,zE,zcY,zdJ,zac,zbU] (.nd .lf [7,zm,zE,zcY,zY,zcS,zaU] .lf))))
def t106 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zY,zaU,zcr] .lf) [7,zm,zE,zcY,zaa,zdM,zbU] .lf) [7,zm,zE,zcY,zaa,zdM,zbU,zcc] (.nd .lf [7,zm,zE,zcY,zaa,zbU,zaU] .lf)) [7,zm,zE,zcY,zaa,zbU,zbr] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zdK,zcS,zbU,zaU] .lf) [7,zm,zE,zcY,zac,zdM,zcS] .lf) [7,zm,zE,zcY,zac,zdM,zbU] (.nd .lf [7,zm,zE,zcY,zac,zdM,zdQ] .lf))) [7,zm,zE,zcY,zac,zdP,zbU] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zcS,zaU] .lf) [7,zm,zE,zcY,zac,zcS,zbk] .lf) [7,zm,zE,zcY,zac,zcS,zdD] (.nd .lf [7,zm,zE,zcY,zac,zdy,zaU] .lf)) [7,zm,zE,zcY,zac,zdN,zbU] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zaT,zbU] .lf) [7,zm,zE,zcY,zac,zbz,zaU] .lf) [7,zm,zE,zcY,zac,zbU,zco,zaU] (.nd .lf [7,zm,zE,zcY,zac,zbU,zaK] .lf))))
def t104 : BT := .nd t105 [7,zm,zE,zcY,zY,zbU,zaU] t106
def t100 : BT := .nd t101 [7,zm,zE,zbx,zac,zbU,zaU] t104
def t109 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zbU,zaU,zcA] .lf) [7,zm,zE,zcY,zac,zbU,zaU,zcC] .lf) [7,zm,zE,zcY,zac,zbU,zaU,zed] (.nd .lf [7,zm,zE,zcY,zac,zbU,zaV] .lf)) [7,zm,zE,zcY,zac,zbU,zbg] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zbU,zbn] .lf) [7,zm,zE,zcY,zac,zbU,zbS] .lf) [7,zm,zE,zcY,zac,zbU,zaW] (.nd .lf [7,zm,zE,zcY,zac,zbU,zaX] .lf))) [7,zm,zE,zcY,zac,zbU,zcz,zbd] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zbU,zaZ] .lf) [7,zm,zE,zcY,zac,zbU,zcC,zdD] .lf) [7,zm,zE,zcY,zac,zbU,zcC,zbr] (.nd .lf [7,zm,zE,zcY,zac,zbU,zbe] .lf)) [7,zm,zE,zcY,zac,zbU,zbi] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zbU,zbk] .lf) [7,zm,zE,zcY,zac,zbU,zbp] .lf) [7,zm,zE,zcY,zac,zbU,zdD] (.nd .lf [7,zm,zE,zcY,zac,zbU,zdF] .lf))))
def t110 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zcm,zaU] .lf) [7,zm,zE,zcY,zac,zcy,zaU] .lf) [7,zm,zE,zcY,zac,zbW,zaU] (.nd .lf [7,zm,zE,zcY,zac,zbX,zaU] .lf)) [7,zm,zE,zcY,zac,zbY,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zcc,zaU,zcz] .lf) [7,zm,zE,zcY,zac,zcd,zaU] .lf) [7,zm,zE,zcY,zac,zaU,zcf] (.nd .lf [7,zm,zE,zcY,zac,zaU,zcC,zcj] .lf))) [7,zm,zE,zcY,zac,zaU,zcC,zdQ] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zaU,zcC,zcr] .lf) [7,zm,zE,zcY,zac,zaU,zch] .lf) [7,zm,zE,zcY,zac,zaU,zcp] (.nd .lf [7,zm,zE,zcY,zac,zaU,zdQ] .lf)) [7,zm,zE,zcY,zac,zbk,zdQ] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zac,zdQ,zdD] .lf) [7,zm,zE,zcY,zad,zbU,zaU] .lf) [7,zm,zE,zcY,zao,zbU,zaU] (.nd .lf [7,zm,zE,zcY,zaP,zbU,zaU] .lf))))
def t108 : BT := .nd t109 [7,zm,zE,zcY,zac,zbV,zaU] t110
def t112 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zae,zbU,zaU] .lf) [7,zm,zE,zcY,zaf,zbU,zaU] .lf) [7,zm,zE,zcY,zag,zbU,zaU] (.nd .lf [7,zm,zE,zcY,zak,zbU,zcz,zbr] .lf)) [7,zm,zE,zcY,zal,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zar,zbU,zaU] .lf) [7,zm,zE,zcY,zdM,zaw,zbU] .lf) [7,zm,zE,zcY,zdM,zbU,zdY] (.nd .lf [7,zm,zE,zcY,zdM,zbU,zcr] .lf))) [7,zm,zE,zcY,zdM,zbU,zbr] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zaw,zcS,zaU] .lf) [7,zm,zE,zcY,zaw,zbU,zaU] .lf) [7,zm,zE,zcY,zaw,zbU,zbk] (.nd .lf [7,zm,zE,zcY,zaw,zbU,zdD] .lf)) [7,zm,zE,zcY,zaw,zaU,zdQ] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zcS,zaU,zdY] .lf) [7,zm,zE,zcY,zcS,zaU,zcr] .lf) [7,zm,zE,zcY,zcS,zaU,zbr] (.nd .lf [7,zm,zE,zcY,zaC,zcz,zbr] .lf))))
def t113 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zbU,zaU,zcC,zcr] .lf) [7,zm,zE,zcY,zbU,zaU,zcC,zbr] .lf) [7,zm,zE,zcY,zbU,zaU,zdY] (.nd .lf [7,zm,zE,zcY,zbU,zaU,zea] .lf)) [7,zm,zE,zcY,zbU,zaU,zeb] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zbU,zaU,zdZ] .lf) [7,zm,zE,zcY,zbU,zaU,zaG] .lf) [7,zm,zE,zcY,zbU,zaU,zcr] (.nd .lf [7,zm,zE,zcY,zbU,zaU,zbr] .lf))) [7,zm,zE,zcY,zbU,zaU,zcD] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zbU,zaU,zbv] .lf) [7,zm,zE,zcY,zbU,zaU,zcu] .lf) [7,zm,zE,zcY,zbU,zaU,zcF] (.nd .lf [7,zm,zE,zcY,zbU,zaW,zbr] .lf)) [7,zm,zE,zcY,zbU,zbd,zbr] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zbU,zbe,zbr] .lf) [7,zm,zE,zcY,zbU,zdY,zbk] .lf) [7,zm,zE,zcY,zbU,zdY,zdD] (.nd .lf [7,zm,zE,zcY,zbU,zdY,zdF] .lf))))
def t111 : BT := .nd t112 [7,zm,zE,zcY,zbU,zdV,zaU] t113
def t107 : BT := .nd t108 [7,zm,zE,zcY,zbN,zbU,zaU] t111
def t99 : BT := .nd t100 [7,zm,zE,zcY,zac,zbU,zaU] t107
def t117 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zcY,zbU,zbk,zbr] .lf) [7,zm,zE,zcY,zbU,zbk,zcD] .lf) [7,zm,zE,zcY,zbU,zbk,zbv] (.nd (.nd .lf [7,zm,zE,zcY,zbU,zdD,zcr] .lf) [7,zm,zE,zcY,zbU,zdF,zcr] .lf)) [7,zm,zE,zcY,zbW,zaU,zcr] (.nd (.nd (.nd .lf [7,zm,zE,zcY,zcc,zaU,zcr] .lf) [7,zm,zE,zcY,zaU,zdY,zdQ] .lf) [7,zm,zE,zcY,zaU,zdQ,zbr] (.nd .lf [7,zm,zE,zcY,zaU,zdQ,zbv] .lf))) [7,zm,zE,zcZ,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zdg,zac,zbU,zaU] .lf) [7,zm,zE,zdm,zac,zbU,zaU] .lf) [7,zm,zE,zdn,zac,zbU,zaU] (.nd .lf [7,zm,zE,zda,zac,zbU,zaU] .lf)) [7,zm,zE,zdb,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zdb,zac,zbU,zdD] .lf) [7,zm,zE,zdc,zac,zbU,zaU] .lf) [7,zm,zE,zdc,zac,zaU,zdQ] (.nd .lf [7,zm,zE,zdd,zac,zbU,zaU,zec] .lf))))
def t118 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zdd,zac,zbU,zdD] .lf) [7,zm,zE,zdd,zac,zbU,zdF] .lf) [7,zm,zE,zdd,zac,zaU,zcz,zdQ] (.nd .lf [7,zm,zE,zdd,zac,zaU,zdQ] .lf)) [7,zm,zE,zdd,zac,zdQ,zdD] (.nd (.nd (.nd .lf [7,zm,zE,zdd,zbU,zdD,zcr] .lf) [7,zm,zE,zde,zac,zbU,zaU] .lf) [7,zm,zE,zdf,zac,zbU,zaU] (.nd .lf [7,zm,zE,zdf,zac,zbU,zdD] .lf))) [7,zm,zE,zdh,zac,zdM,zbU] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zdh,zac,zcS,zaU] .lf) [7,zm,zE,zdh,zac,zbU,zaU] .lf) [7,zm,zE,zdh,zac,zbU,zbk] (.nd .lf [7,zm,zE,zdh,zac,zbU,zdD] .lf)) [7,zm,zE,zdh,zac,zbU,zdF] (.nd (.nd (.nd .lf [7,zm,zE,zdh,zac,zdQ,zdD] .lf) [7,zm,zE,zdh,zaw,zbU,zaU] .lf) [7,zm,zE,zdh,zbU,zaU,zdY] (.nd .lf [7,zm,zE,zdh,zbU,zaU,zcr] .lf))))
def t116 : BT := .nd t117 [7,zm,zE,zdd,zac,zbU,zcz,zdD] t118
def t120 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zdk,zac,zbU,zdD] .lf) [7,zm,zE,zac,zag,zbU,zaU] .lf) [7,zm,zE,zac,zdq,zdM,zbU] (.nd .lf [7,zm,zE,zac,zdq,zcS,zaU] .lf)) [7,zm,zE,zac,zdq,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zac,zdq,zbU,zaU,zcC] .lf) [7,zm,zE,zac,zdq,zbU,zbk] .lf) [7,zm,zE,zac,zdq,zdQ,zdD] (.nd .lf [7,zm,zE,zac,zdM,zbU,zbD] .lf))) [7,zm,zE,zac,zdM,zbU,zdQ] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zdM,zbU,zdD] .lf) [7,zm,zE,zac,zdM,zbU,zdG] .lf) [7,zm,zE,zac,zdM,zbY] (.nd .lf [7,zm,zE,zac,zdw,zcS,zaU] .lf)) [7,zm,zE,zac,zdw,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zac,zdw,zbU,zbk] .lf) [7,zm,zE,zac,zcS,zbU,zaZ] .lf) [7,zm,zE,zac,zcS,zaU,zbD] (.nd .lf [7,zm,zE,zac,zcS,zaU,zdQ] .lf))))
def t121 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zcS,zaU,zdG] .lf) [7,zm,zE,zac,zcS,zaZ] .lf) [7,zm,zE,zac,zaC,zbU,zaZ] (.nd .lf [7,zm,zE,zac,zaC,zbY,zaU] .lf)) [7,zm,zE,zac,zaC,zcz,zdD] (.nd (.nd (.nd .lf [7,zm,zE,zac,zaC,zdQ,zdD] .lf) [7,zm,zE,zac,zbz,zaU,zbD] .lf) [7,zm,zE,zac,zbz,zaU,zdQ] (.nd .lf [7,zm,zE,zac,zbU,zbY,zaU] .lf))) [7,zm,zE,zac,zbU,zaK,zbD] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zaZ] .lf) [7,zm,zE,zac,zbU,zaU,zcC,zbD] .lf) [7,zm,zE,zac,zbU,zaU,zcC,zdQ] (.nd .lf [7,zm,zE,zac,zbU,zaU,zcC,zdD] .lf)) [7,zm,zE,zac,zbU,zaU,zbA] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zbB] .lf) [7,zm,zE,zac,zbU,zaU,zbD] .lf) [7,zm,zE,zac,zbU,zaU,zbG] (.nd .lf [7,zm,zE,zac,zbU,zaU,zcx] .lf))))
def t119 : BT := .nd t120 [7,zm,zE,zac,zcS,zaU,zdD] t121
def t115 : BT := .nd t116 [7,zm,zE,zdh,zbU,zaU,zbr] t119
def t124 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zdz] .lf) [7,zm,zE,zac,zbU,zaU,zdQ] .lf) [7,zm,zE,zac,zbU,zaU,zdR,zdD] (.nd .lf [7,zm,zE,zac,zbU,zaU,zdD] .lf)) [7,zm,zE,zac,zbU,zaU,zec] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zdF] .lf) [7,zm,zE,zac,zbU,zaU,zdS] .lf) [7,zm,zE,zac,zbU,zaU,zee] (.nd .lf [7,zm,zE,zac,zbU,zaU,zbF] .lf))) [7,zm,zE,zac,zbU,zaU,zdT] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zdG] .lf) [7,zm,zE,zac,zbU,zaU,zel] .lf) [7,zm,zE,zac,zbU,zaU,zeo] (.nd .lf [7,zm,zE,zac,zbU,zaU,zep] .lf)) [7,zm,zE,zac,zbU,zaU,zdH] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaU,zdU] .lf) [7,zm,zE,zac,zbU,zaZ] .lf) [7,zm,zE,zac,zbU,zaZ,zbd] (.nd .lf [7,zm,zE,zac,zbU,zaZ,zdY] .lf))))
def t125 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zaZ,zeh] .lf) [7,zm,zE,zac,zbU,zbd,zcC,zdD] .lf) [7,zm,zE,zac,zbU,zbd,zdD] (.nd .lf [7,zm,zE,zac,zbU,zbd,zdG] .lf)) [7,zm,zE,zac,zbU,zbi,zdD] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zbk,zbD] .lf) [7,zm,zE,zac,zbU,zbk,zdQ] .lf) [7,zm,zE,zac,zbU,zbk,zdD] (.nd .lf [7,zm,zE,zac,zbU,zbk,zec] .lf))) [7,zm,zE,zac,zbU,zbk,zdF] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbU,zbk,zee] .lf) [7,zm,zE,zac,zbU,zbk,zdT] .lf) [7,zm,zE,zac,zbU,zbk,zdG] (.nd .lf [7,zm,zE,zac,zbU,zbl] .lf)) [7,zm,zE,zac,zbU,zbD,zdD] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbY,zcc,zaU] .lf) [7,zm,zE,zac,zbY,zaU] .lf) [7,zm,zE,zac,zbY,zaU,zdY] (.nd .lf [7,zm,zE,zac,zbY,zaU,zdQ] .lf))))
def t123 : BT := .nd t124 [7,zm,zE,zac,zbU,zaZ,zdD] t125
def t127 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zac,zbY,zaZ] .lf) [7,zm,zE,zac,zbY,zbk] .lf) [7,zm,zE,zac,zcc,zaU,zdQ] (.nd .lf [7,zm,zE,zac,zcc,zaU,zdT] .lf)) [7,zm,zE,zac,zaU,zbD,zdQ] (.nd (.nd (.nd .lf [7,zm,zE,zac,zbD,zdQ,zdD] .lf) [7,zm,zE,zaP,zdq,zbU,zaU] .lf) [7,zm,zE,zbN,zdq,zbU,zaU] (.nd .lf [7,zm,zE,zag,zak,zbU,zaU] .lf))) [7,zm,zE,zag,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zag,zdM,zbU] .lf) [7,zm,zE,zag,zcS,zbU,zaU] .lf) [7,zm,zE,zag,zcS,zaU] (.nd .lf [7,zm,zE,zag,zaC,zbU,zaU] .lf)) [7,zm,zE,zag,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zag,zbU,zaU,zeh] .lf) [7,zm,zE,zag,zbU,zaZ] .lf) [7,zm,zE,zag,zbU,zbk] (.nd .lf [7,zm,zE,zag,zbY,zaU] .lf))))
def t128 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zak,zdw,zbU,zaU] .lf) [7,zm,zE,zar,zdq,zbU,zaU] .lf) [7,zm,zE,zdq,zdM,zbU,zbr] (.nd .lf [7,zm,zE,zdq,zaw,zbU,zaU] .lf)) [7,zm,zE,zdq,zaA,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zE,zdq,zbU,zaU,zdY] .lf) [7,zm,zE,zdq,zbU,zaU,zcr] .lf) [7,zm,zE,zdq,zbU,zaU,zbr] (.nd .lf [7,zm,zE,zdq,zbU,zaU,zcD] .lf))) [7,zm,zE,zdq,zbU,zaU,zbv] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zdM,zbU,zdD,zcr] .lf) [7,zm,zE,zdM,zbU,zdD,zbr] .lf) [7,zm,zE,zaw,zdw,zbU,zaU] (.nd .lf [7,zm,zE,zaw,zbU,zaU,zbD] .lf)) [7,zm,zE,zaw,zbU,zaU,zdQ] (.nd (.nd (.nd .lf [7,zm,zE,zaw,zbU,zaU,zdD] .lf) [7,zm,zE,zaw,zbU,zaU,zec] .lf) [7,zm,zE,zaw,zbU,zaU,zdF] (.nd .lf [7,zm,zE,zaw,zbU,zaU,zdS] .lf))))
def t126 : BT := .nd t127 [7,zm,zE,zak,zdq,zbU,zaU] t128
def t122 : BT := .nd t123 [7,zm,zE,zac,zbY,zaU,zeh] t126
def t114 : BT := .nd t115 [7,zm,zE,zac,zbU,zaU,zbE] t122
def t98 : BT := .nd t99 [7,zm,zE,zcY,zbU,zbk,zcr] t114
def t66 : BT := .nd t67 [7,zm,zq,zE,zag,zbU,zaU] t98
def t2 : BT := .nd t3 [6,zK,zac,zdM,zbU,zep] t66
def t135 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zaw,zbU,zaU,zdG] .lf) [7,zm,zE,zaw,zbU,zaZ] .lf) [7,zm,zE,zaw,zbY,zaU] (.nd (.nd .lf [7,zm,zE,zaz,zbU,zaU] .lf) [7,zm,zE,zdw,zbU,zaU,zcr] .lf)) [7,zm,zE,zdw,zbU,zaU,zbr] (.nd (.nd (.nd .lf [7,zm,zE,zbU,zaU,zdY,zbD] .lf) [7,zm,zE,zbU,zaU,zdY,zdQ] .lf) [7,zm,zE,zbU,zaU,zdY,zdD] (.nd .lf [7,zm,zE,zbU,zaU,zbD,zcr] .lf))) [7,zm,zE,zbU,zaU,zbD,zbr] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zbU,zaU,zdQ,zcr] .lf) [7,zm,zE,zbU,zaU,zdQ,zbr] .lf) [7,zm,zE,zbU,zaU,zdQ,zbv] (.nd .lf [7,zm,zE,zbU,zaU,zdD,zcr] .lf)) [7,zm,zE,zbU,zaU,zdD,zbr] (.nd (.nd (.nd .lf [7,zm,zE,zbU,zaU,zdD,zbv] .lf) [7,zm,zE,zbU,zaU,zdF,zcr] .lf) [7,zm,zE,zbU,zaU,zdF,zbr] (.nd .lf [7,zm,zE,zbU,zaU,zdS,zcr] .lf))))
def t136 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zE,zbU,zaU,zcr,zdG] .lf) [7,zm,zE,zbU,zaU,zcs] .lf) [7,zm,zE,zbU,zaU,zbr,zdT] (.nd .lf [7,zm,zE,zbU,zaU,zbr,zdG] .lf)) [7,zm,zE,zbU,zaU,zbs] (.nd (.nd (.nd .lf [7,zm,zE,zbU,zaZ,zdY] .lf) [7,zm,zE,zbU,zaZ,zcr] .lf) [7,zm,zE,zbU,zaZ,zbr] (.nd .lf [7,zm,zE,zbU,zbd,zbr,zdG] .lf))) [7,zm,zE,zbU,zbk,zdD,zbr] (.nd (.nd (.nd (.nd .lf [7,zm,zE,zbY,zaU,zdY] .lf) [7,zm,zE,zbY,zaU,zcr] .lf) [7,zm,zE,zbY,zaU,zbr] (.nd .lf [7,zm,zE,zcc,zaU,zcr,zdT] .lf)) [7,zm,zE,zaU,zcj,zdQ,zcr] (.nd (.nd (.nd .lf [7,zm,zN,zcY,zac,zbU,zaU] .lf) [7,zm,zQ,zcY,zac,zbU,zaU] .lf) [7,zm,zQ,zcY,zaw,zbU,zaU] (.nd .lf [7,zm,zaO,zcY,zac,zbU,zaU] .lf))))
def t134 : BT := .nd t135 [7,zm,zE,zbU,zaU,zcr,zdT] t136
def t138 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zbK,zdh,zac,zbU,zaU] .lf) [7,zm,zF,zcY,zac,zbU,zaU] .lf) [7,zm,zG,zcY,zac,zbU,zaU] (.nd .lf [7,zm,zH,zcY,zac,zbU,zaU] .lf)) [7,zm,zJ,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zJ,zac,zbU,zaZ] .lf) [7,zm,zJ,zac,zbU,zbk] .lf) [7,zm,zJ,zac,zbY,zaU] (.nd .lf [7,zm,zJ,zag,zbU,zaU] .lf))) [7,zm,zJ,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zK,zcY,zac,zdM,zbU] .lf) [7,zm,zK,zcY,zac,zcS,zaU] .lf) [7,zm,zK,zcY,zac,zbU,zaU] (.nd .lf [7,zm,zK,zcY,zac,zbU,zaU,zcC] .lf)) [7,zm,zK,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [7,zm,zK,zcY,zac,zaU,zdQ] .lf) [7,zm,zK,zcY,zbU,zaU,zdY] .lf) [7,zm,zK,zcY,zbU,zaU,zcr] (.nd .lf [7,zm,zK,zcY,zbU,zaU,zbr] .lf))))
def t139 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zK,zac,zdq,zbU,zaU] .lf) [7,zm,zK,zac,zbU,zaU,zbD] .lf) [7,zm,zK,zac,zbU,zaU,zdQ] (.nd .lf [7,zm,zK,zac,zbU,zaU,zdD] .lf)) [7,zm,zK,zac,zbU,zaZ] (.nd (.nd (.nd .lf [7,zm,zK,zac,zbY,zaU] .lf) [7,zm,zK,zag,zbU,zaU] .lf) [7,zm,zcX,zdh,zac,zbU,zaU] (.nd .lf [7,zm,zcX,zac,zaT,zbU] .lf))) [7,zm,zcX,zac,zbU,zaU,zeh] (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zV,zac,zbU,zaU] .lf) [7,zm,zcY,zV,zaw,zbU,zaU] .lf) [7,zm,zcY,zdh,zaw,zbU,zaU] (.nd .lf [7,zm,zcY,zdh,zbU,zaU,zbv] .lf)) [7,zm,zcY,zdh,zbU,zaU,zcu] (.nd (.nd (.nd .lf [7,zm,zcY,zdh,zbU,zbk,zbr] .lf) [7,zm,zcY,zab,zaw,zbU,zaU] .lf) [7,zm,zcY,zab,zbU,zaU,zeh] (.nd .lf [7,zm,zcY,zcP,zac,zbU,zaU] .lf))))
def t137 : BT := .nd t138 [7,zm,zK,zdh,zac,zbU,zdD] t139
def t133 : BT := .nd t134 [7,zm,zbK,zcY,zac,zbU,zaU] t137
def t142 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zac,zdM,zbU,zcj] .lf) [7,zm,zcY,zac,zdM,zbU,zeh] .lf) [7,zm,zcY,zac,zaw,zcS,zaU] (.nd .lf [7,zm,zcY,zac,zaw,zbU,zaU] .lf)) [7,zm,zcY,zac,zaw,zbU,zdD] (.nd (.nd (.nd .lf [7,zm,zcY,zac,zaw,zaU,zdQ] .lf) [7,zm,zcY,zac,zcS,zaU,zcj] .lf) [7,zm,zcY,zac,zcS,zaU,zeh] (.nd .lf [7,zm,zcY,zac,zaA,zbU,zaU] .lf))) [7,zm,zcY,zac,zaT,zbU,zeh] (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zac,zbU,zdV,zaU] .lf) [7,zm,zcY,zac,zbU,zaU,zcC,zcj] .lf) [7,zm,zcY,zac,zbU,zaU,zaF] (.nd .lf [7,zm,zcY,zac,zbU,zaU,zcj] .lf)) [7,zm,zcY,zac,zbU,zaU,zcl] (.nd (.nd (.nd .lf [7,zm,zcY,zac,zbU,zaU,zef] .lf) [7,zm,zcY,zac,zbU,zaU,zeh] .lf) [7,zm,zcY,zac,zbU,zaU,zei] (.nd .lf [7,zm,zcY,zac,zbU,zaU,zek] .lf))))
def t143 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zac,zbU,zaU,zcu] .lf) [7,zm,zcY,zac,zbU,zaU,zcw] .lf) [7,zm,zcY,zac,zbU,zbk,zeh] (.nd .lf [7,zm,zcY,zac,zbU,zcj,zdD] .lf)) [7,zm,zcY,zac,zbU,zdD,zeh] (.nd (.nd (.nd .lf [7,zm,zcY,zac,zaU,zcf,zcj] .lf) [7,zm,zcY,zac,zaU,zcz,zcj] .lf) [7,zm,zcY,zac,zaU,zdQ,zeh] (.nd .lf [7,zm,zcY,zac,zcz,zbd,zcj] .lf))) [7,zm,zcY,zac,zcz,zcj,zdD] (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zac,zcz,zcj,zbr] .lf) [7,zm,zcY,zao,zaw,zbU,zaU] .lf) [7,zm,zcY,zar,zaw,zbU,zaU] (.nd .lf [7,zm,zcY,zdq,zaw,zbU,zaU] .lf)) [7,zm,zcY,zdq,zaA,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zcY,zdq,zbU,zaU,zcu] .lf) [7,zm,zcY,zaw,zbU,zaU,zdY] .lf) [7,zm,zcY,zaw,zbU,zaU,zcj] (.nd .lf [7,zm,zcY,zaw,zbU,zaU,zdS] .lf))))
def t141 : BT := .nd t142 [7,zm,zcY,zac,zbU,zaU,zej] t143
def t145 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zaw,zbU,zaU,zcr] .lf) [7,zm,zcY,zaw,zbU,zaU,zdT] .lf) [7,zm,zcY,zaw,zaU,zcj,zdQ] (.nd .lf [7,zm,zcY,zaw,zaU,zdQ,zcr] .lf)) [7,zm,zcY,zbU,zaU,zdY,zcj] (.nd (.nd (.nd .lf [7,zm,zcY,zbU,zaU,zdY,zeh] .lf) [7,zm,zcY,zbU,zaU,zcj,zcr] .lf) [7,zm,zcY,zbU,zaU,zcj,zbr] (.nd .lf [7,zm,zcY,zbU,zaU,zcj,zcu] .lf))) [7,zm,zcY,zbU,zaU,zeh,zcr] (.nd (.nd (.nd (.nd .lf [7,zm,zcY,zbU,zaU,zeh,zbr] .lf) [7,zm,zcY,zbU,zaU,zcr,zcu] .lf) [7,zm,zcY,zaU,zcj,zdQ,zcr] (.nd .lf [7,zm,zdd,zac,zbU,zdD,zeh] .lf)) [7,zm,zV,zdh,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zdh,zdh,zaw,zbU,zaU] .lf) [7,zm,zdh,zac,zaw,zbU,zaU] .lf) [7,zm,zdh,zac,zaw,zbU,zbk] (.nd .lf [7,zm,zdh,zac,zaw,zbU,zdD] .lf))))
def t146 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zdh,zac,zbU,zaU,zeh] .lf) [7,zm,zdh,zac,zbU,zaU,zcu] .lf) [7,zm,zdh,zac,zbU,zcj,zdD] (.nd .lf [7,zm,zdh,zac,zbU,zdD,zeh] .lf)) [7,zm,zdh,zac,zaU,zcj,zcr] (.nd (.nd (.nd .lf [7,zm,zdh,zak,zaw,zbU,zaU] .lf) [7,zm,zdh,zdq,zaw,zbU,zaU] .lf) [7,zm,zdh,zdM,zaw,zbU] (.nd .lf [7,zm,zdh,zaw,zaw,zbU,zaU] .lf))) [7,zm,zdh,zaw,zdw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zdh,zaw,zcS,zbU,zaU] .lf) [7,zm,zdh,zaw,zcS,zaU] .lf) [7,zm,zdh,zaw,zaC,zbU,zaU] (.nd .lf [7,zm,zdh,zaw,zbU,zbU,zaU] .lf)) [7,zm,zdh,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zdh,zaw,zbU,zaU,zaU] .lf) [7,zm,zdh,zaw,zbU,zaU,zbd] .lf) [7,zm,zdh,zaw,zbU,zaU,zdY] (.nd .lf [7,zm,zdh,zaw,zbU,zaU,zbD] .lf))))
def t144 : BT := .nd t145 [7,zm,zdh,zac,zbU,zaU,zcj] t146
def t140 : BT := .nd t141 [7,zm,zcY,zaw,zbU,zaU,zeh] t144
def t132 : BT := .nd t133 [7,zm,zcY,zac,zdM,zaw,zbU] t140
def t150 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zdh,zaw,zbU,zaU,zdD] .lf) [7,zm,zdh,zaw,zbU,zaU,zcr] .lf) [7,zm,zdh,zaw,zbU,zaU,zbr] (.nd (.nd .lf [7,zm,zdh,zaw,zbU,zbk] .lf) [7,zm,zdh,zaw,zbU,zdD] .lf)) [7,zm,zdh,zaw,zbU,zdF] (.nd (.nd (.nd .lf [7,zm,zdh,zbU,zdV,zaU] .lf) [7,zm,zdh,zbU,zaU,zcu] .lf) [7,zm,zac,zdq,zaw,zbU,zaU] (.nd .lf [7,zm,zac,zdq,zbU,zaU,zcj] .lf))) [7,zm,zac,zdq,zbU,zaU,zeh] (.nd (.nd (.nd (.nd .lf [7,zm,zac,zdM,zbU,zdD,zeh] .lf) [7,zm,zac,zaw,zdw,zbU,zaU] .lf) [7,zm,zac,zaw,zbU,zaU,zbD] (.nd .lf [7,zm,zac,zaw,zbU,zaU,zdQ] .lf)) [7,zm,zac,zaw,zbU,zaU,zdD] (.nd (.nd (.nd .lf [7,zm,zac,zaw,zbU,zaU,zdF] .lf) [7,zm,zac,zaw,zbU,zaU,zdS] .lf) [7,zm,zac,zaw,zbU,zaU,zdT] (.nd .lf [7,zm,zac,zaw,zbU,zaZ] .lf))))
def t151 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zac,zaw,zbY,zaU] .lf) [7,zm,zac,zdw,zbU,zaU,zcj] .lf) [7,zm,zac,zbU,zaU,zaZ,zcj] (.nd .lf [7,zm,zac,zbU,zaU,zcj,zbD] .lf)) [7,zm,zac,zbU,zaU,zcj,zdQ] (.nd (.nd (.nd .lf [7,zm,zac,zbU,zaU,zcj,zdD] .lf) [7,zm,zac,zbU,zaU,zcj,zdS] .lf) [7,zm,zac,zbU,zaU,zcj,zee] (.nd .lf [7,zm,zac,zbU,zaU,zcj,zdT] .lf))) [7,zm,zac,zbU,zaU,zcj,zdG] (.nd (.nd (.nd (.nd .lf [7,zm,zac,zbU,zaU,zbD,zeh] .lf) [7,zm,zac,zbU,zaU,zdQ,zeh] .lf) [7,zm,zac,zbU,zaU,zdD,zeh] (.nd .lf [7,zm,zac,zbU,zaU,zec,zeh] .lf)) [7,zm,zac,zbU,zaU,zeh,zdG] (.nd (.nd (.nd .lf [7,zm,zac,zbU,zaZ,zcj] .lf) [7,zm,zac,zbU,zaZ,zeh] .lf) [7,zm,zac,zbU,zbD,zdD,zeh] (.nd .lf [7,zm,zac,zbY,zaU,zcj] .lf))))
def t149 : BT := .nd t150 [7,zm,zac,zaw,zbU,zbk,zdD] t151
def t153 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zac,zaU,zcj,zdQ,zcr] .lf) [7,zm,zag,zaw,zbU,zaU] .lf) [7,zm,zag,zbU,zaU,zcj] (.nd .lf [7,zm,zag,zbU,zaU,zeh] .lf)) [7,zm,zdq,zdq,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zm,zdq,zdM,zaw,zbU] .lf) [7,zm,zdq,zaw,zaw,zbU,zaU] .lf) [7,zm,zdq,zaw,zdw,zbU,zaU] (.nd .lf [7,zm,zdq,zaw,zcS,zbU,zaU] .lf))) [7,zm,zdq,zaw,zcS,zaU] (.nd (.nd (.nd (.nd .lf [7,zm,zdq,zaw,zbU,zbU,zaU] .lf) [7,zm,zdq,zaw,zbU,zaU] .lf) [7,zm,zdq,zaw,zbU,zaU,zaU] (.nd .lf [7,zm,zdq,zaw,zbU,zaU,zbd] .lf)) [7,zm,zdq,zaw,zbU,zaU,zbD] (.nd (.nd (.nd .lf [7,zm,zdq,zaw,zbU,zaU,zdQ] .lf) [7,zm,zdq,zaw,zbU,zaU,zeh] .lf) [7,zm,zdq,zaA,zbU,zaU] (.nd .lf [7,zm,zdq,zbU,zdV,zaU] .lf))))
def t154 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zm,zaw,zbU,zaU,zbA] .lf) [7,zm,zaw,zbU,zaU,zbB] .lf) [7,zm,zaw,zbU,zaU,zdS] (.nd .lf [7,zm,zaw,zbU,zaU,zdT] .lf)) [7,zm,zbU,zaU,zdS,zcu] (.nd (.nd (.nd .lf [7,zm,zbU,zaU,zdT,zcu] .lf) [7,zm,zaU,zcj,zdQ,zcr] .lf) [7,zu,zE,zcY,zac,zbU,zaU] (.nd .lf [7,zM,zE,zcY,zac,zbU,zaU] .lf))) [7,zP,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zaN,zE,zcY,zac,zbU,zaU] .lf) [7,zbJ,zE,zcY,zac,zbU,zaU] .lf) [7,zn,zE,zak,zdq,zbU,zaU] (.nd .lf [7,zo,zK,zcY,zak,zbU,zaU] .lf)) [7,zp,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [7,zp,zK,zcY,zac,zbU,zaU] .lf) [7,zr,zK,zcY,zac,zbU,zbd] .lf) [7,zs,zE,zcY,zac,zbU,zaU] (.nd .lf [7,zs,zK,zcY,zac,zbU,zaU] .lf))))
def t152 : BT := .nd t153 [7,zm,zdq,zbU,zaU,zcu] t154
def t148 : BT := .nd t149 [7,zm,zac,zbY,zaU,zeh] t152
def t157 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zw,zx,zE,zac,zbU,zaU] .lf) [7,zw,zE,zac,zak,zbU,zaU] .lf) [7,zw,zE,zac,zbU,zaU,zem] (.nd .lf [7,zw,zK,zdd,zac,zbU,zaU] .lf)) [7,zw,zK,zac,zbU,zaU,zbd] (.nd (.nd (.nd .lf [7,zx,zE,zcY,zac,zbU,zaU] .lf) [7,zx,zK,zcY,zac,zbU,zaU] .lf) [7,zy,zcY,zac,zak,zbU,zaU] (.nd .lf [7,zD,zK,zcY,zac,zbU,zaU] .lf))) [7,zD,zcY,zac,zbU,zaU,zem] (.nd (.nd (.nd (.nd .lf [7,zE,zJ,zac,zbU,zaU,zem] .lf) [7,zE,zK,zcY,zac,zbU,zaU,zcC] .lf) [7,zE,zK,zcY,zcc,zaU,zcr] (.nd .lf [7,zE,zK,zdd,zac,zbU,zdD] .lf)) [7,zE,zK,zdd,zac,zaU,zdQ] (.nd (.nd (.nd .lf [7,zE,zT,zac,zak,zbU,zaU] .lf) [7,zE,zU,zcY,zac,zbU,zaU] .lf) [7,zE,zcY,zdd,zcc,zaU,zcr] (.nd .lf [7,zE,zcY,zac,zak,zdM,zbU] .lf))))
def t158 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zE,zcY,zac,zak,zbU,zaU] .lf) [7,zE,zcY,zac,zak,zbU,zbk] .lf) [7,zE,zcY,zac,zak,zbU,zdD] (.nd .lf [7,zE,zcY,zac,zak,zbU,zdF] .lf)) [7,zE,zcY,zac,zak,zaU,zdQ] (.nd (.nd (.nd .lf [7,zE,zcY,zac,zdM,zbU,zem] .lf) [7,zE,zcY,zac,zcS,zaU,zem] .lf) [7,zE,zcY,zac,zbU,zaE,zaU] (.nd .lf [7,zE,zcY,zac,zbU,zcc,zaU,zbd] .lf))) [7,zE,zcY,zac,zbU,zaU,zdW] (.nd (.nd (.nd (.nd .lf [7,zE,zcY,zac,zbU,zaU,zem] .lf) [7,zE,zcY,zac,zbU,zaU,zen] .lf) [7,zE,zcY,zac,zbU,zbk,zem] (.nd .lf [7,zE,zcY,zac,zbU,zdD,zem] .lf)) [7,zE,zcY,zac,zcc,zcz,zbd] (.nd (.nd (.nd .lf [7,zE,zcY,zac,zaU,zdQ,zem] .lf) [7,zE,zcY,zag,zak,zbU,zaU] .lf) [7,zE,zcY,zak,zdq,zbU,zaU] (.nd .lf [7,zE,zcY,zak,zbU,zaU,zdY] .lf))))
def t156 : BT := .nd t157 [7,zE,zcY,zac,zak,zcS,zaU] t158
def t160 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zE,zcY,zbU,zaU,zdY,zem] .lf) [7,zE,zcY,zbU,zaU,zcr,zem] .lf) [7,zE,zcY,zbU,zaU,zbr,zem] (.nd .lf [7,zE,zdd,zac,zbU,zcc,zdD] .lf)) [7,zE,zdd,zac,zaU,zbd,zdQ] (.nd (.nd (.nd .lf [7,zE,zdd,zak,zdq,zbU,zaU] .lf) [7,zE,zdh,zac,zak,zbU,zaU] .lf) [7,zE,zdh,zac,zbU,zaU,zem] (.nd .lf [7,zE,zdh,zak,zdq,zbU,zaU] .lf))) [7,zE,zac,zag,zak,zbU,zaU] (.nd (.nd (.nd (.nd .lf [7,zE,zac,zak,zdq,zbU,zaU] .lf) [7,zE,zac,zak,zdw,zbU,zaU] .lf) [7,zE,zac,zak,zbU,zaU,zbD] (.nd .lf [7,zE,zac,zak,zbU,zaU,zdQ] .lf)) [7,zE,zac,zak,zbU,zaU,zdD] (.nd (.nd (.nd .lf [7,zE,zac,zak,zbU,zaU,zec] .lf) [7,zE,zac,zak,zbU,zaU,zdF] .lf) [7,zE,zac,zak,zbU,zaU,zdS] (.nd .lf [7,zE,zac,zak,zbU,zaZ] .lf))))
def t161 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zE,zac,zak,zcc,zaU,zdQ] .lf) [7,zE,zac,zdq,zbU,zaU,zem] .lf) [7,zE,zac,zbU,zaU,zbD,zem] (.nd .lf [7,zE,zac,zbU,zaU,zdQ,zem] .lf)) [7,zE,zac,zbU,zaU,zdD,zem] (.nd (.nd (.nd .lf [7,zE,zac,zbU,zaU,zem,zep] .lf) [7,zE,zac,zbU,zaZ,zem] .lf) [7,zE,zac,zbY,zaU,zem] (.nd .lf [7,zE,zag,zak,zbU,zaU] .lf))) [7,zE,zag,zbU,zaU,zem] (.nd (.nd (.nd (.nd .lf [7,zE,zak,zak,zdq,zbU,zaU] .lf) [7,zE,zak,zdq,zdq,zbU,zaU] .lf) [7,zE,zak,zdq,zdt,zbU,zaU] (.nd .lf [7,zE,zak,zdq,zdM,zbU] .lf)) [7,zE,zak,zdq,zaw,zbU,zaU] (.nd (.nd (.nd .lf [7,zE,zak,zdq,zcS,zaU] .lf) [7,zE,zak,zdq,zbU,zbU,zaU] .lf) [7,zE,zak,zdq,zbU,zaU] (.nd .lf [7,zE,zak,zdq,zbU,zaU,zaU] .lf))))
def t159 : BT := .nd t160 [7,zE,zac,zak,zbY,zaU] t161
def t155 : BT := .nd t156 [7,zE,zcY,zaw,zbU,zaU,zem] t159
def t147 : BT := .nd t148 [7,zv,zE,zak,zdq,zbU,zaU] t155
def t131 : BT := .nd t132 [7,zm,zdh,zaw,zbU,zaU,zdQ] t147
def t166 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zE,zak,zdq,zbU,zaU,zdQ] .lf) [7,zE,zak,zdq,zbU,zbk] .lf) [7,zE,zak,zbU,zaU,zbA] (.nd (.nd .lf [7,zE,zdq,zbU,zaU,zdW] .lf) [7,zK,zcY,zdd,zac,zbU,zaU] .lf)) [7,zK,zcY,zdd,zbU,zaU,zdY] (.nd (.nd (.nd .lf [7,zK,zcY,zac,zak,zbU,zaU] .lf) [7,zK,zcY,zac,zdt,zbU,zaU] .lf) [7,zK,zcY,zac,zdK,zbU,zaU] (.nd .lf [7,zK,zcY,zac,zbU,zcc,zaU,zbk] .lf))) [7,zK,zcY,zac,zbU,zaU,zbd] (.nd (.nd (.nd (.nd .lf [7,zK,zcY,zac,zbU,zaU,zbd,zcC] .lf) [7,zK,zcY,zac,zbU,zaU,zbC] .lf) [7,zK,zcY,zac,zbU,zaU,zem] (.nd .lf [7,zK,zcY,zbU,zbd,zbr] .lf)) [7,zK,zdd,zac,zdq,zbU,zaU] (.nd (.nd (.nd .lf [7,zK,zdd,zac,zbU,zdD] .lf) [7,zK,zdd,zac,zaU,zdQ] .lf) [7,zK,zac,zak,zbU,zaU,zbD] (.nd .lf [7,zK,zac,zbU,zaU,zbd,zbD] .lf))))
def t167 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zK,zac,zbU,zbd,zdD] .lf) [7,zK,zak,zdq,zbU,zaU] .lf) [7,zcY,zdd,zac,zbU,zaU,zcl] (.nd .lf [7,zcY,zac,zak,zaw,zbU,zaU] .lf)) [7,zcY,zac,zak,zaA,zbU,zaU] (.nd (.nd (.nd .lf [7,zcY,zac,zak,zbU,zaU,zcj] .lf) [7,zcY,zac,zak,zbU,zaU,zeh] .lf) [7,zcY,zac,zaw,zbU,zaU,zem] (.nd .lf [7,zcY,zac,zbU,zaU,zcj,zem] .lf))) [7,zcY,zac,zbU,zaU,zeh,zem] (.nd (.nd (.nd (.nd .lf [7,zcY,zak,zdq,zaw,zbU,zaU] .lf) [7,zdh,zaw,zbU,zaU,zem] .lf) [7,zak,zdq,zaw,zbU,zaU] (.nd .lf [7,zak,zdq,zaA,zbU,zaU] .lf)) [7,zak,zdq,zbU,zaU,zcj] (.nd (.nd (.nd .lf [7,zak,zdq,zbU,zaU,zeh] .lf) [7,zdq,zaw,zbU,zaU,zem] .lf) [8,za,zg,zm,zE,zac,zbU,zaU] (.nd .lf [8,za,zm,zE,zcY,zac,zbU,zaU] .lf))))
def t165 : BT := .nd t166 [7,zK,zac,zbU,zaU,zep] t167
def t169 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zb,zm,zE,zcY,zac,zcS,zaU] .lf) [8,zb,zm,zE,zcY,zac,zbU,zaU] .lf) [8,zb,zm,zE,zcY,zac,zbU,zbk] (.nd .lf [8,zb,zm,zE,zcY,zac,zbU,zdD] .lf)) [8,zb,zm,zE,zcY,zac,zaU,zdQ] (.nd (.nd (.nd .lf [8,zb,zm,zE,zcY,zaw,zbU,zaU] .lf) [8,zb,zm,zE,zcY,zbU,zaU,zcr] .lf) [8,zb,zm,zE,zcY,zbU,zaU,zbr] (.nd .lf [8,zb,zm,zE,zdh,zac,zbU,zaU] .lf))) [8,zb,zm,zE,zac,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zb,zm,zE,zac,zbU,zaU,zbD] .lf) [8,zb,zm,zE,zac,zbU,zaU,zdQ] .lf) [8,zb,zm,zE,zac,zbU,zaU,zdD] (.nd .lf [8,zb,zm,zcY,zac,zaw,zbU,zaU] .lf)) [8,zb,zm,zcY,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zb,zm,zcY,zac,zbU,zaU,zeh] .lf) [8,zb,zE,zK,zcY,zac,zbU,zaU] .lf) [8,zb,zE,zcY,zac,zak,zbU,zaU] (.nd .lf [8,zb,zE,zcY,zac,zbU,zaU,zem] .lf))))
def t170 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zt,zm,zE,zcY,zac,zdM,zbU] .lf) [8,zt,zm,zE,zcY,zac,zcS,zaU] .lf) [8,zt,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [8,zt,zm,zE,zcY,zac,zbU,zbk] .lf)) [8,zt,zm,zE,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [8,zt,zm,zE,zcY,zac,zaU,zdQ] .lf) [8,zt,zm,zE,zcY,zaw,zbU,zaU] .lf) [8,zt,zm,zE,zcY,zbU,zaU,zdY] (.nd .lf [8,zt,zm,zE,zcY,zbU,zaU,zcr] .lf))) [8,zt,zm,zE,zcY,zbU,zaU,zbr] (.nd (.nd (.nd (.nd .lf [8,zt,zm,zE,zdh,zac,zbU,zaU] .lf) [8,zt,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zt,zm,zE,zac,zbU,zaU,zbD] (.nd .lf [8,zt,zm,zE,zac,zbU,zaU,zdQ] .lf)) [8,zt,zm,zE,zac,zbU,zaU,zdD] (.nd (.nd (.nd .lf [8,zt,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zt,zm,zcY,zac,zaw,zbU,zaU] .lf) [8,zt,zm,zcY,zac,zbU,zaU,zeh] (.nd .lf [8,zt,zE,zcY,zac,zak,zbU,zaU] .lf))))
def t168 : BT := .nd t169 [8,zt,zg,zm,zE,zac,zbU,zaU] t170
def t164 : BT := .nd t165 [8,zb,zg,zm,zE,zac,zbU,zaU] t168
def t173 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zL,zm,zE,zcY,zac,zdM,zbU] .lf) [8,zL,zm,zE,zcY,zac,zcS,zaU] .lf) [8,zL,zm,zE,zcY,zac,zbU,zcc,zaU] (.nd .lf [8,zL,zm,zE,zcY,zac,zbU,zaU] .lf)) [8,zL,zm,zE,zcY,zac,zbU,zbk] (.nd (.nd (.nd .lf [8,zL,zm,zE,zcY,zac,zbU,zdD] .lf) [8,zL,zm,zE,zcY,zac,zbU,zbr] .lf) [8,zL,zm,zE,zcY,zac,zaU,zdQ] (.nd .lf [8,zL,zm,zE,zcY,zaw,zbU,zaU] .lf))) [8,zL,zm,zE,zcY,zbU,zaU,zdY] (.nd (.nd (.nd (.nd .lf [8,zL,zm,zE,zcY,zbU,zaU,zcr] .lf) [8,zL,zm,zE,zdh,zac,zbU,zaU] .lf) [8,zL,zm,zE,zac,zdq,zbU,zaU] (.nd .lf [8,zL,zm,zE,zac,zbU,zaU,zbD] .lf)) [8,zL,zm,zE,zac,zbU,zaU,zdQ] (.nd (.nd (.nd .lf [8,zL,zm,zE,zac,zbU,zaU,zdD] .lf) [8,zL,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zL,zm,zcY,zac,zaw,zbU,zaU] (.nd .lf [8,zL,zm,zcY,zac,zbU,zaU,zcj] .lf))))
def t174 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zO,zg,zm,zE,zac,zbU,zaU] .lf) [8,zO,zm,zE,zcY,zac,zdM,zbU] .lf) [8,zO,zm,zE,zcY,zac,zcS,zaU] (.nd .lf [8,zO,zm,zE,zcY,zac,zbU,zaU] .lf)) [8,zO,zm,zE,zcY,zac,zbU,zbk] (.nd (.nd (.nd .lf [8,zO,zm,zE,zcY,zac,zbU,zdD] .lf) [8,zO,zm,zE,zcY,zac,zaU,zdQ] .lf) [8,zO,zm,zE,zcY,zaw,zbU,zaU] (.nd .lf [8,zO,zm,zE,zcY,zbU,zaU,zdY] .lf))) [8,zO,zm,zE,zcY,zbU,zaU,zbr] (.nd (.nd (.nd (.nd .lf [8,zO,zm,zE,zdh,zac,zbU,zaU] .lf) [8,zO,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zO,zm,zE,zac,zbU,zaU,zbD] (.nd .lf [8,zO,zm,zE,zac,zbU,zaU,zdQ] .lf)) [8,zO,zm,zE,zac,zbU,zaU,zdD] (.nd (.nd (.nd .lf [8,zO,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zO,zm,zcY,zac,zaw,zbU,zaU] .lf) [8,zO,zm,zcY,zac,zbU,zaU,zcj] (.nd .lf [8,zO,zE,zcY,zac,zak,zbU,zaU] .lf))))
def t172 : BT := .nd t173 [8,zL,zE,zcY,zac,zak,zbU,zaU] t174
def t176 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zaL,zm,zE,zcY,zac,zdM,zbU] .lf) [8,zaL,zm,zE,zcY,zac,zcS,zaU] .lf) [8,zaL,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [8,zaL,zm,zE,zcY,zac,zbU,zbk] .lf)) [8,zaL,zm,zE,zcY,zac,zaU,zdQ] (.nd (.nd (.nd .lf [8,zaL,zm,zE,zcY,zaw,zbU,zaU] .lf) [8,zaL,zm,zE,zcY,zbU,zaU,zdY] .lf) [8,zaL,zm,zE,zcY,zbU,zaU,zcr] (.nd .lf [8,zaL,zm,zE,zcY,zbU,zaU,zbr] .lf))) [8,zaL,zm,zE,zdh,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zaL,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zaL,zm,zE,zac,zbU,zaU,zbD] .lf) [8,zaL,zm,zE,zac,zbU,zaU,zdQ] (.nd .lf [8,zaL,zm,zK,zcY,zac,zbU,zaU] .lf)) [8,zaL,zm,zcY,zac,zaw,zbU,zaU] (.nd (.nd (.nd .lf [8,zaL,zm,zcY,zac,zbU,zaU,zcj] .lf) [8,zaL,zE,zcY,zac,zak,zbU,zaU] .lf) [8,zbH,zg,zm,zE,zac,zbU,zaU] (.nd .lf [8,zbH,zm,zE,zcY,zac,zdM,zbU] .lf))))
def t177 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zbH,zm,zE,zcY,zac,zbU,zaU] .lf) [8,zbH,zm,zE,zcY,zac,zbU,zbk] .lf) [8,zbH,zm,zE,zcY,zac,zbU,zdD] (.nd .lf [8,zbH,zm,zE,zcY,zaw,zbU,zaU] .lf)) [8,zbH,zm,zE,zcY,zbU,zaU,zdY] (.nd (.nd (.nd .lf [8,zbH,zm,zE,zcY,zbU,zaU,zcr] .lf) [8,zbH,zm,zE,zcY,zbU,zaU,zbr] .lf) [8,zbH,zm,zE,zdh,zac,zbU,zaU] (.nd .lf [8,zbH,zm,zE,zac,zdq,zbU,zaU] .lf))) [8,zbH,zm,zE,zac,zbU,zaU,zbD] (.nd (.nd (.nd (.nd .lf [8,zbH,zm,zE,zac,zbU,zaU,zdD] .lf) [8,zbH,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zbH,zm,zcY,zac,zaw,zbU,zaU] (.nd .lf [8,zbH,zm,zcY,zac,zbU,zaU,zcj] .lf)) [8,zbH,zE,zcY,zac,zak,zbU,zaU] (.nd (.nd (.nd .lf [8,zc,zg,zm,zE,zac,zbU,zaU] .lf) [8,zc,zm,zE,zR,zcY,zbU,zaU] .lf) [8,zc,zm,zE,zcY,zac,zdM,zbU] (.nd .lf [8,zc,zm,zE,zcY,zac,zcS,zaU] .lf))))
def t175 : BT := .nd t176 [8,zbH,zm,zE,zcY,zac,zcS,zaU] t177
def t171 : BT := .nd t172 [8,zaL,zg,zm,zE,zac,zbU,zaU] t175
def t163 : BT := .nd t164 [8,zL,zg,zm,zE,zac,zbU,zaU] t171
def t181 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zc,zm,zE,zcY,zac,zbU,zbk] .lf) [8,zc,zm,zE,zcY,zac,zbU,zdD] .lf) [8,zc,zm,zE,zcY,zac,zaU,zdQ] (.nd (.nd .lf [8,zc,zm,zE,zcY,zak,zbU,zaU] .lf) [8,zc,zm,zE,zcY,zaw,zbU,zaU] .lf)) [8,zc,zm,zE,zcY,zbU,zaU,zdY] (.nd (.nd (.nd .lf [8,zc,zm,zE,zcY,zbU,zaU,zcr] .lf) [8,zc,zm,zE,zcY,zbU,zaU,zbr] .lf) [8,zc,zm,zE,zdh,zac,zbU,zaU] (.nd .lf [8,zc,zm,zE,zac,zdq,zbU,zaU] .lf))) [8,zc,zm,zE,zac,zbU,zaU,zbD] (.nd (.nd (.nd (.nd .lf [8,zc,zm,zE,zac,zbU,zaU,zdQ] .lf) [8,zc,zm,zE,zac,zbU,zaU,zdD] .lf) [8,zc,zm,zK,zcY,zac,zbU,zaU] (.nd .lf [8,zc,zm,zcY,zac,zaw,zbU,zaU] .lf)) [8,zc,zm,zcY,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zc,zE,zcY,zac,zak,zbU,zaU] .lf) [8,zc,zE,zcY,zac,zbU,zaU,zem] .lf) [8,zd,zg,zm,zE,zac,zbU,zaU] (.nd .lf [8,zd,zm,zE,zcY,zac,zdM,zbU] .lf))))
def t182 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zd,zm,zE,zcY,zac,zbU,zaU] .lf) [8,zd,zm,zE,zcY,zac,zbU,zbd] .lf) [8,zd,zm,zE,zcY,zac,zbU,zbk] (.nd .lf [8,zd,zm,zE,zcY,zac,zbU,zdD] .lf)) [8,zd,zm,zE,zcY,zac,zaU,zdQ] (.nd (.nd (.nd .lf [8,zd,zm,zE,zcY,zaw,zbU,zaU] .lf) [8,zd,zm,zE,zcY,zbU,zaU,zdY] .lf) [8,zd,zm,zE,zcY,zbU,zaU,zcr] (.nd .lf [8,zd,zm,zE,zcY,zbU,zaU,zbr] .lf))) [8,zd,zm,zE,zdh,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zd,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zd,zm,zE,zac,zbU,zaU,zbD] .lf) [8,zd,zm,zE,zac,zbU,zaU,zdQ] (.nd .lf [8,zd,zm,zE,zac,zbU,zaU,zdD] .lf)) [8,zd,zm,zK,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [8,zd,zm,zcY,zac,zaw,zbU,zaU] .lf) [8,zd,zm,zcY,zac,zbU,zaU,zcj] .lf) [8,zd,zE,zcY,zac,zak,zbU,zaU] (.nd .lf [8,zd,zE,zcY,zac,zbU,zaU,zem] .lf))))
def t180 : BT := .nd t181 [8,zd,zm,zE,zcY,zac,zcS,zaU] t182
def t184 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,ze,zm,zE,zcY,zac,zdM,zbU] .lf) [8,ze,zm,zE,zcY,zac,zcS,zaU] .lf) [8,ze,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [8,ze,zm,zE,zcY,zac,zbU,zbk] .lf)) [8,ze,zm,zE,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [8,ze,zm,zE,zcY,zac,zcc,zaU] .lf) [8,ze,zm,zE,zcY,zac,zaU,zdQ] .lf) [8,ze,zm,zE,zcY,zaw,zbU,zaU] (.nd .lf [8,ze,zm,zE,zcY,zbU,zaU,zdY] .lf))) [8,ze,zm,zE,zcY,zbU,zaU,zcr] (.nd (.nd (.nd (.nd .lf [8,ze,zm,zE,zcY,zbU,zaU,zbr] .lf) [8,ze,zm,zE,zdh,zac,zbU,zaU] .lf) [8,ze,zm,zE,zac,zdq,zbU,zaU] (.nd .lf [8,ze,zm,zE,zac,zbU,zaU,zbD] .lf)) [8,ze,zm,zE,zac,zbU,zaU,zdQ] (.nd (.nd (.nd .lf [8,ze,zm,zE,zac,zbU,zaU,zdD] .lf) [8,ze,zm,zK,zcY,zac,zbU,zaU] .lf) [8,ze,zm,zcY,zac,zaw,zbU,zaU] (.nd .lf [8,ze,zm,zcY,zac,zbU,zaU,zcj] .lf))))
def t185 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,ze,zE,zcY,zac,zbU,zaU,zem] .lf) [8,zg,zg,zm,zE,zac,zbU,zaU] .lf) [8,zg,zm,zm,zE,zac,zbU,zaU] (.nd .lf [8,zg,zm,zn,zE,zac,zbU,zaU] .lf)) [8,zg,zm,zq,zE,zac,zbU,zaU] (.nd (.nd (.nd .lf [8,zg,zm,zv,zE,zac,zbU,zaU] .lf) [8,zg,zm,zE,zK,zac,zbU,zaU] .lf) [8,zg,zm,zE,zR,zac,zbU,zaU] (.nd .lf [8,zg,zm,zE,zcY,zac,zdM,zbU] .lf))) [8,zg,zm,zE,zcY,zac,zcS,zaU] (.nd (.nd (.nd (.nd .lf [8,zg,zm,zE,zcY,zac,zbU,zaU] .lf) [8,zg,zm,zE,zcY,zac,zbU,zbk] .lf) [8,zg,zm,zE,zcY,zac,zbU,zdD] (.nd .lf [8,zg,zm,zE,zcY,zac,zaU,zdQ] .lf)) [8,zg,zm,zE,zcY,zaw,zbU,zaU] (.nd (.nd (.nd .lf [8,zg,zm,zE,zcY,zbU,zaU,zdY] .lf) [8,zg,zm,zE,zcY,zbU,zaU,zcr] .lf) [8,zg,zm,zE,zcY,zbU,zaU,zbr] (.nd .lf [8,zg,zm,zE,zdd,zac,zbU,zaU] .lf))))
def t183 : BT := .nd t184 [8,ze,zE,zcY,zac,zak,zbU,zaU] t185
def t179 : BT := .nd t180 [8,ze,zg,zm,zE,zac,zbU,zaU] t183
def t188 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zg,zm,zE,zac,zak,zbU,zaU] .lf) [8,zg,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zg,zm,zE,zac,zdM,zbU] (.nd .lf [8,zg,zm,zE,zac,zdM,zbU,zaU] .lf)) [8,zg,zm,zE,zac,zaw,zbU,zaU] (.nd (.nd (.nd .lf [8,zg,zm,zE,zac,zcS,zbU,zaU] .lf) [8,zg,zm,zE,zac,zcS,zaU] .lf) [8,zg,zm,zE,zac,zaC,zbU,zaU] (.nd .lf [8,zg,zm,zE,zac,zbU,zcc,zaU] .lf))) [8,zg,zm,zE,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zg,zm,zE,zac,zbU,zaU,zcz] .lf) [8,zg,zm,zE,zac,zbU,zaU,zbd] .lf) [8,zg,zm,zE,zac,zbU,zaU,zdY] (.nd .lf [8,zg,zm,zE,zac,zbU,zaU,zbk] .lf)) [8,zg,zm,zE,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zg,zm,zE,zac,zbU,zaU,zbD] .lf) [8,zg,zm,zE,zac,zbU,zaU,zdQ] .lf) [8,zg,zm,zE,zac,zbU,zaU,zdD] (.nd .lf [8,zg,zm,zE,zac,zbU,zaU,zeh] .lf))))
def t189 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zg,zm,zE,zac,zbU,zaU,zbr] .lf) [8,zg,zm,zE,zac,zbU,zaU,zem] .lf) [8,zg,zm,zE,zac,zbU,zaZ] (.nd .lf [8,zg,zm,zE,zac,zbU,zbk] .lf)) [8,zg,zm,zE,zac,zbY,zaU] (.nd (.nd (.nd .lf [8,zg,zm,zE,zag,zbU,zaU] .lf) [8,zg,zm,zE,zaw,zbU,zaU] .lf) [8,zg,zm,zE,zbU,zaU,zdY] (.nd .lf [8,zg,zm,zE,zbU,zaU,zcr] .lf))) [8,zg,zm,zE,zbU,zaU,zbr] (.nd (.nd (.nd (.nd .lf [8,zg,zm,zJ,zac,zbU,zaU] .lf) [8,zg,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zg,zm,zK,zac,zbU,zaU] (.nd .lf [8,zg,zm,zcY,zac,zaw,zbU,zaU] .lf)) [8,zg,zm,zcY,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zg,zm,zac,zaw,zbU,zaU] .lf) [8,zg,zm,zac,zbU,zaU,zcj] .lf) [8,zg,zm,zac,zbU,zaU,zeh] (.nd .lf [8,zg,zE,zcY,zac,zak,zbU,zaU] .lf))))
def t187 : BT := .nd t188 [8,zg,zm,zE,zac,zbU,zaU,zcr] t189
def t191 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zg,zE,zac,zak,zbU,zaU] .lf) [8,zg,zE,zac,zbU,zaU,zem] .lf) [8,zm,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [8,zm,zn,zE,zcY,zac,zdM,zbU] .lf)) [8,zm,zn,zE,zcY,zac,zcS,zaU] (.nd (.nd (.nd .lf [8,zm,zn,zE,zcY,zac,zbU,zaU] .lf) [8,zm,zn,zE,zcY,zac,zbU,zbk] .lf) [8,zm,zn,zE,zcY,zac,zbU,zdD] (.nd .lf [8,zm,zn,zE,zcY,zac,zaU,zdQ] .lf))) [8,zm,zn,zE,zcY,zbU,zaU,zdY] (.nd (.nd (.nd (.nd .lf [8,zm,zn,zE,zcY,zbU,zaU,zcr] .lf) [8,zm,zn,zE,zcY,zbU,zaU,zbr] .lf) [8,zm,zn,zE,zdh,zac,zbU,zaU] (.nd .lf [8,zm,zn,zE,zac,zdq,zbU,zaU] .lf)) [8,zm,zn,zE,zac,zbU,zaU,zbD] (.nd (.nd (.nd .lf [8,zm,zn,zE,zac,zbU,zaU,zdQ] .lf) [8,zm,zn,zE,zac,zbU,zaU,zdD] .lf) [8,zm,zn,zK,zcY,zac,zbU,zaU] (.nd .lf [8,zm,zn,zcY,zac,zaw,zbU,zaU] .lf))))
def t192 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zn,zcY,zac,zbU,zaU,zeh] .lf) [8,zm,zq,zv,zcY,zac,zbU,zaU] .lf) [8,zm,zq,zE,zcY,zac,zdM,zbU] (.nd .lf [8,zm,zq,zE,zcY,zac,zcS,zaU] .lf)) [8,zm,zq,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [8,zm,zq,zE,zcY,zac,zbU,zdD] .lf) [8,zm,zq,zE,zcY,zac,zaU,zdQ] .lf) [8,zm,zq,zE,zcY,zaw,zbU,zaU] (.nd .lf [8,zm,zq,zE,zcY,zbU,zaU,zdY] .lf))) [8,zm,zq,zE,zcY,zbU,zaU,zcr] (.nd (.nd (.nd (.nd .lf [8,zm,zq,zE,zcY,zbU,zaU,zbr] .lf) [8,zm,zq,zE,zdh,zac,zbU,zaU] .lf) [8,zm,zq,zE,zac,zdq,zbU,zaU] (.nd .lf [8,zm,zq,zE,zac,zbU,zaU,zbD] .lf)) [8,zm,zq,zE,zac,zbU,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zq,zE,zac,zbU,zaU,zdD] .lf) [8,zm,zq,zK,zcY,zac,zbU,zaU] .lf) [8,zm,zq,zcY,zac,zaw,zbU,zaU] (.nd .lf [8,zm,zq,zcY,zac,zbU,zaU,zcj] .lf))))
def t190 : BT := .nd t191 [8,zm,zn,zcY,zac,zbU,zaU,zcj] t192
def t186 : BT := .nd t187 [8,zg,zE,zcY,zac,zbU,zaU,zem] t190
def t178 : BT := .nd t179 [8,zg,zm,zE,zdh,zac,zbU,zaU] t186
def t162 : BT := .nd t163 [8,zc,zm,zE,zcY,zac,zbU,zaU] t178
def t130 : BT := .nd t131 [7,zE,zak,zdq,zbU,zaU,zbD] t162
def t198 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zv,zE,zcY,zac,zdM,zbU] .lf) [8,zm,zv,zE,zcY,zac,zcS,zaU] .lf) [8,zm,zv,zE,zcY,zac,zbU,zaU] (.nd (.nd .lf [8,zm,zv,zE,zcY,zac,zbU,zbk] .lf) [8,zm,zv,zE,zcY,zac,zbU,zdD] .lf)) [8,zm,zv,zE,zcY,zac,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zv,zE,zcY,zaw,zbU,zaU] .lf) [8,zm,zv,zE,zcY,zbU,zaU,zdY] .lf) [8,zm,zv,zE,zcY,zbU,zaU,zcr] (.nd .lf [8,zm,zv,zE,zcY,zbU,zaU,zbr] .lf))) [8,zm,zv,zE,zac,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zv,zE,zac,zbU,zaU,zbD] .lf) [8,zm,zv,zE,zac,zbU,zaU,zdQ] .lf) [8,zm,zv,zE,zac,zbU,zaU,zdD] (.nd .lf [8,zm,zv,zK,zcY,zac,zbU,zaU] .lf)) [8,zm,zv,zcY,zac,zaw,zbU,zaU] (.nd (.nd (.nd .lf [8,zm,zv,zcY,zac,zbU,zaU,zcj] .lf) [8,zm,zv,zcY,zac,zbU,zaU,zeh] .lf) [8,zm,zE,zE,zcY,zac,zbU,zaU] (.nd .lf [8,zm,zE,zJ,zac,zbU,zaU] .lf))))
def t199 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zK,zcY,zac,zbU,zaU] .lf) [8,zm,zE,zK,zcY,zac,zbU,zbk] .lf) [8,zm,zE,zK,zcY,zaw,zbU,zaU] (.nd .lf [8,zm,zE,zK,zcY,zbU,zaU,zdY] .lf)) [8,zm,zE,zK,zcY,zbU,zaU,zbr] (.nd (.nd (.nd .lf [8,zm,zE,zK,zdh,zac,zbU,zaU] .lf) [8,zm,zE,zK,zac,zdq,zbU,zaU] .lf) [8,zm,zE,zK,zac,zbU,zaU,zbD] (.nd .lf [8,zm,zE,zK,zac,zbU,zaU,zdQ] .lf))) [8,zm,zE,zK,zac,zbU,zaU,zdD] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zR,zcY,zac,zdM,zbU] .lf) [8,zm,zE,zR,zcY,zac,zcS,zaU] .lf) [8,zm,zE,zR,zcY,zac,zbU,zaU] (.nd .lf [8,zm,zE,zR,zcY,zac,zbU,zbk] .lf)) [8,zm,zE,zR,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [8,zm,zE,zR,zcY,zac,zaU,zdQ] .lf) [8,zm,zE,zR,zcY,zdq,zbU,zaU] .lf) [8,zm,zE,zR,zcY,zaw,zbU,zaU] (.nd .lf [8,zm,zE,zR,zcY,zbU,zaU,zdY] .lf))))
def t197 : BT := .nd t198 [8,zm,zE,zK,zcY,zac,zdM,zbU] t199
def t201 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zR,zcY,zbU,zaU,zbr] .lf) [8,zm,zE,zR,zdh,zac,zbU,zaU] .lf) [8,zm,zE,zR,zac,zdq,zbU,zaU] (.nd .lf [8,zm,zE,zR,zac,zbU,zaU,zbD] .lf)) [8,zm,zE,zR,zac,zbU,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zR,zac,zbU,zaU,zdD] .lf) [8,zm,zE,zcY,zcY,zac,zbU,zaU] .lf) [8,zm,zE,zcY,zdd,zac,zdM,zbU] (.nd .lf [8,zm,zE,zcY,zdd,zac,zcS,zaU] .lf))) [8,zm,zE,zcY,zdd,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zdd,zac,zbU,zbk] .lf) [8,zm,zE,zcY,zdd,zac,zbU,zdD] .lf) [8,zm,zE,zcY,zdd,zac,zaU,zdQ] (.nd .lf [8,zm,zE,zcY,zdd,zaw,zbU,zaU] .lf)) [8,zm,zE,zcY,zdd,zbU,zaU,zdY] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zdd,zbU,zaU,zcr] .lf) [8,zm,zE,zcY,zdd,zbU,zaU,zbr] .lf) [8,zm,zE,zcY,zdh,zac,zdM,zbU] (.nd .lf [8,zm,zE,zcY,zdh,zac,zcS,zaU] .lf))))
def t202 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zdh,zac,zaU,zdQ] .lf) [8,zm,zE,zcY,zdh,zaw,zbU,zaU] .lf) [8,zm,zE,zcY,zdk,zac,zbU,zaU] (.nd .lf [8,zm,zE,zcY,zac,zac,zbU,zaU] .lf)) [8,zm,zE,zcY,zac,zak,zdM,zbU] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zak,zcS,zaU] .lf) [8,zm,zE,zcY,zac,zak,zbU,zaU] .lf) [8,zm,zE,zcY,zac,zak,zbU,zbk] (.nd .lf [8,zm,zE,zcY,zac,zak,zbU,zdD] .lf))) [8,zm,zE,zcY,zac,zak,zaU,zdQ] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zdq,zdM,zbU] .lf) [8,zm,zE,zcY,zac,zdq,zcS,zaU] .lf) [8,zm,zE,zcY,zac,zdq,zbU,zaU] (.nd .lf [8,zm,zE,zcY,zac,zdq,zbU,zdD] .lf)) [8,zm,zE,zcY,zac,zdq,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zdM,zaw,zbU] .lf) [8,zm,zE,zcY,zac,zdM,zcS] .lf) [8,zm,zE,zcY,zac,zdM,zcS,zbU] (.nd .lf [8,zm,zE,zcY,zac,zdM,zcS,zaU] .lf))))
def t200 : BT := .nd t201 [8,zm,zE,zcY,zdh,zac,zbU,zaU] t202
def t196 : BT := .nd t197 [8,zm,zE,zR,zcY,zbU,zaU,zcr] t200
def t205 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zcc] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zcc,zaU] (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU,zaU] .lf)) [8,zm,zE,zcY,zac,zdM,zbU,zcz] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU,zbd] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zdY] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zbk] (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU,zcj] .lf))) [8,zm,zE,zcY,zac,zdM,zbU,zbD] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU,zdD] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zeh] .lf) [8,zm,zE,zcY,zac,zdM,zbU,zcr] (.nd .lf [8,zm,zE,zcY,zac,zdM,zbU,zem] .lf)) [8,zm,zE,zcY,zac,zdM,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zaw,zcS,zaU] .lf) [8,zm,zE,zcY,zac,zaw,zbU,zaU] .lf) [8,zm,zE,zcY,zac,zaw,zbU,zbk] (.nd .lf [8,zm,zE,zcY,zac,zcS,zaC,zaU] .lf))))
def t206 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zcS,zbU,zaU,zbd] .lf) [8,zm,zE,zcY,zac,zcS,zbU,zbk] .lf) [8,zm,zE,zcY,zac,zcS,zbU,zdD] (.nd .lf [8,zm,zE,zcY,zac,zcS,zcc,zaU] .lf)) [8,zm,zE,zcY,zac,zcS,zaU] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zcS,zaU,zcz] .lf) [8,zm,zE,zcY,zac,zcS,zaU,zbd] .lf) [8,zm,zE,zcY,zac,zcS,zaU,zdY] (.nd .lf [8,zm,zE,zcY,zac,zcS,zaU,zbk] .lf))) [8,zm,zE,zcY,zac,zcS,zaU,zcj] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zcS,zaU,zbD] .lf) [8,zm,zE,zcY,zac,zcS,zaU,zdQ] .lf) [8,zm,zE,zcY,zac,zcS,zaU,zdD] (.nd .lf [8,zm,zE,zcY,zac,zcS,zaU,zeh] .lf)) [8,zm,zE,zcY,zac,zcS,zaU,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zcS,zaU,zem] .lf) [8,zm,zE,zcY,zac,zcS,zbk] .lf) [8,zm,zE,zcY,zac,zcS,zdD] (.nd .lf [8,zm,zE,zcY,zac,zaA,zbU,zaU] .lf))))
def t204 : BT := .nd t205 [8,zm,zE,zcY,zac,zcS,zbU,zaU] t206
def t208 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zaC,zbU,zcz] .lf) [8,zm,zE,zcY,zac,zaC,zbU,zbk] .lf) [8,zm,zE,zcY,zac,zaC,zbU,zdD] (.nd .lf [8,zm,zE,zcY,zac,zaC,zaU,zcz] .lf)) [8,zm,zE,zcY,zac,zaC,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zbU,zaU] .lf) [8,zm,zE,zcY,zac,zbU,zcc,zaU] .lf) [8,zm,zE,zcY,zac,zbU,zcc,zaU,zcz] (.nd .lf [8,zm,zE,zcY,zac,zbU,zcc,zaU,zdD] .lf))) [8,zm,zE,zcY,zac,zbU,zcc,zbk] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zcc,zdD] .lf) [8,zm,zE,zcY,zac,zbU,zaU] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zaU] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zcz] .lf)) [8,zm,zE,zcY,zac,zbU,zaU,zcz,zbd] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zcz,zem] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zbd] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zbd,zdQ] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zcC] .lf))))
def t209 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zbk] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zcj] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zbm] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zcl] .lf)) [8,zm,zE,zcY,zac,zbU,zaU,zbD] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zdQ] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zdR] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zdD] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zec] .lf))) [8,zm,zE,zcY,zac,zbU,zaU,zdE] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zeh] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zcr] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zct] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zbr] .lf)) [8,zm,zE,zcY,zac,zbU,zaU,zbt] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zdG] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zem] .lf) [8,zm,zE,zcY,zac,zbU,zaU,zcu] (.nd .lf [8,zm,zE,zcY,zac,zbU,zaU,zes] .lf))))
def t207 : BT := .nd t208 [8,zm,zE,zcY,zac,zbU,zaU,zdY] t209
def t203 : BT := .nd t204 [8,zm,zE,zcY,zac,zaC,zbU,zaU] t207
def t195 : BT := .nd t196 [8,zm,zE,zcY,zac,zdM,zaC,zbU] t203
def t213 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zcz,zbk] .lf) [8,zm,zE,zcY,zac,zbU,zbd,zbk] .lf) [8,zm,zE,zcY,zac,zbU,zbd,zdD] (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zdY,zbk] .lf) [8,zm,zE,zcY,zac,zbU,zdY,zdD] .lf)) [8,zm,zE,zcY,zac,zbU,zbk] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zbk,zcj] .lf) [8,zm,zE,zcY,zac,zbU,zbk,zbD] .lf) [8,zm,zE,zcY,zac,zbU,zbk,zeh] (.nd .lf [8,zm,zE,zcY,zac,zbU,zcj,zdD] .lf))) [8,zm,zE,zcY,zac,zbU,zdD] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbU,zdD,zeh] .lf) [8,zm,zE,zcY,zac,zbU,zdD,zcr] .lf) [8,zm,zE,zcY,zac,zbU,zdD,zem] (.nd .lf [8,zm,zE,zcY,zac,zbU,zdF] .lf)) [8,zm,zE,zcY,zac,zcc,zaU,zcz] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zcc,zaU,zcj] .lf) [8,zm,zE,zcY,zac,zcc,zaU,zdQ] .lf) [8,zm,zE,zcY,zac,zcc,zaU,zcr] (.nd .lf [8,zm,zE,zcY,zac,zaU,zcz,zcj] .lf))))
def t214 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zaU,zbd,zdQ] .lf) [8,zm,zE,zcY,zac,zaU,zdY,zdQ] .lf) [8,zm,zE,zcY,zac,zaU,zdQ] (.nd .lf [8,zm,zE,zcY,zac,zaU,zdQ,zeh] .lf)) [8,zm,zE,zcY,zac,zaU,zdQ,zem] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zac,zbk,zdQ] .lf) [8,zm,zE,zcY,zac,zdQ,zdD] .lf) [8,zm,zE,zcY,zak,zdq,zbU,zaU] (.nd .lf [8,zm,zE,zcY,zak,zbU,zaU,zdY] .lf))) [8,zm,zE,zcY,zak,zbU,zaU,zcr] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zak,zbU,zaU,zbr] .lf) [8,zm,zE,zcY,zdM,zaw,zbU] .lf) [8,zm,zE,zcY,zdM,zaw,zbU,zaU] (.nd .lf [8,zm,zE,zcY,zdM,zbU,zaU,zdY] .lf)) [8,zm,zE,zcY,zdM,zbU,zaU,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zdM,zbU,zdY] .lf) [8,zm,zE,zcY,zdM,zbU,zcr] .lf) [8,zm,zE,zcY,zdM,zbU,zbr] (.nd .lf [8,zm,zE,zcY,zaw,zcS,zbU,zaU] .lf))))
def t212 : BT := .nd t213 [8,zm,zE,zcY,zac,zaU,zcz,zcr] t214
def t216 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zaw,zaC,zbU,zaU] .lf) [8,zm,zE,zcY,zaw,zbU,zcc,zaU] .lf) [8,zm,zE,zcY,zaw,zbU,zaU] (.nd .lf [8,zm,zE,zcY,zaw,zbU,zaU,zcz] .lf)) [8,zm,zE,zcY,zaw,zbU,zaU,zbd] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zaw,zbU,zaU,zdY] .lf) [8,zm,zE,zcY,zaw,zbU,zaU,zbk] .lf) [8,zm,zE,zcY,zaw,zbU,zaU,zcj] (.nd .lf [8,zm,zE,zcY,zaw,zbU,zaU,zbD] .lf))) [8,zm,zE,zcY,zaw,zbU,zaU,zeh] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zaw,zbU,zbk] .lf) [8,zm,zE,zcY,zaw,zbU,zdD] .lf) [8,zm,zE,zcY,zaw,zaU,zdQ] (.nd .lf [8,zm,zE,zcY,zcS,zbU,zaU,zdY] .lf)) [8,zm,zE,zcY,zcS,zbU,zaU,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zcS,zbU,zaU,zbr] .lf) [8,zm,zE,zcY,zcS,zaU,zdY] .lf) [8,zm,zE,zcY,zcS,zaU,zcr] (.nd .lf [8,zm,zE,zcY,zcS,zaU,zbr] .lf))))
def t217 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zaC,zbU,zaU,zcr] .lf) [8,zm,zE,zcY,zaC,zbU,zaU,zbr] .lf) [8,zm,zE,zcY,zbU,zcc,zaU,zdY] (.nd .lf [8,zm,zE,zcY,zbU,zcc,zaU,zcr] .lf)) [8,zm,zE,zcY,zbU,zcc,zaU,zbr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zcz,zdY] .lf) [8,zm,zE,zcY,zbU,zaU,zcz,zcr] .lf) [8,zm,zE,zcY,zbU,zaU,zcz,zbr] (.nd .lf [8,zm,zE,zcY,zbU,zaU,zbd,zdY] .lf))) [8,zm,zE,zcY,zbU,zaU,zbd,zcr] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zbd,zbr] .lf) [8,zm,zE,zcY,zbU,zaU,zdY] .lf) [8,zm,zE,zcY,zbU,zaU,zdY,zbk] (.nd .lf [8,zm,zE,zcY,zbU,zaU,zdY,zcj] .lf)) [8,zm,zE,zcY,zbU,zaU,zdY,zbD] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zdY,zdD] .lf) [8,zm,zE,zcY,zbU,zaU,zdY,zeh] .lf) [8,zm,zE,zcY,zbU,zaU,zdY,zcr] (.nd .lf [8,zm,zE,zcY,zbU,zaU,zdY,zbr] .lf))))
def t215 : BT := .nd t216 [8,zm,zE,zcY,zaC,zbU,zaU,zdY] t217
def t211 : BT := .nd t212 [8,zm,zE,zcY,zaw,zcS,zaU] t215
def t220 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zcj,zcr] .lf) [8,zm,zE,zcY,zbU,zaU,zcj,zbr] .lf) [8,zm,zE,zcY,zbU,zaU,zeh,zcr] (.nd .lf [8,zm,zE,zcY,zbU,zaU,zeh,zbr] .lf)) [8,zm,zE,zcY,zbU,zaU,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zcr,zem] .lf) [8,zm,zE,zcY,zbU,zaU,zbr] .lf) [8,zm,zE,zcY,zbU,zaU,zbr,zem] (.nd .lf [8,zm,zE,zcY,zbU,zaU,zcD] .lf))) [8,zm,zE,zcY,zbU,zaU,zbv] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zaU,zcu] .lf) [8,zm,zE,zcY,zbU,zbd,zbr] .lf) [8,zm,zE,zcY,zbU,zdY,zbk] (.nd .lf [8,zm,zE,zcY,zbU,zdY,zdD] .lf)) [8,zm,zE,zcY,zbU,zbk,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zcY,zbU,zbk,zbr] .lf) [8,zm,zE,zcY,zbU,zdD,zcr] .lf) [8,zm,zE,zcY,zcc,zaU,zcr] (.nd .lf [8,zm,zE,zcY,zaU,zdY,zdQ] .lf))))
def t221 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zdd,zac,zbU,zaU,zdQ] .lf) [8,zm,zE,zdd,zac,zbU,zdD] .lf) [8,zm,zE,zdd,zac,zaU,zdQ] (.nd .lf [8,zm,zE,zdh,zac,zdM,zbU] .lf)) [8,zm,zE,zdh,zac,zdM,zbU,zaU] (.nd (.nd (.nd .lf [8,zm,zE,zdh,zac,zcS,zbU,zaU] .lf) [8,zm,zE,zdh,zac,zcS,zaU] .lf) [8,zm,zE,zdh,zac,zaC,zbU,zaU] (.nd .lf [8,zm,zE,zdh,zac,zbU,zcc,zaU] .lf))) [8,zm,zE,zdh,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zdh,zac,zbU,zaU,zcz] .lf) [8,zm,zE,zdh,zac,zbU,zaU,zbd] .lf) [8,zm,zE,zdh,zac,zbU,zaU,zdY] (.nd .lf [8,zm,zE,zdh,zac,zbU,zaU,zbk] .lf)) [8,zm,zE,zdh,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zm,zE,zdh,zac,zbU,zaU,zbD] .lf) [8,zm,zE,zdh,zac,zbU,zaU,zeh] .lf) [8,zm,zE,zdh,zac,zbU,zbk] (.nd .lf [8,zm,zE,zdh,zac,zbU,zdD] .lf))))
def t219 : BT := .nd t220 [8,zm,zE,zcY,zaU,zdQ,zbr] t221
def t223 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zdh,zbU,zaU,zdY] .lf) [8,zm,zE,zdh,zbU,zaU,zcr] .lf) [8,zm,zE,zdh,zbU,zaU,zbr] (.nd .lf [8,zm,zE,zac,zag,zbU,zaU] .lf)) [8,zm,zE,zac,zak,zdq,zbU,zaU] (.nd (.nd (.nd .lf [8,zm,zE,zac,zak,zbU,zaU,zbD] .lf) [8,zm,zE,zac,zak,zbU,zaU,zdQ] .lf) [8,zm,zE,zac,zak,zbU,zaU,zdD] (.nd .lf [8,zm,zE,zac,zdq,zdq,zbU,zaU] .lf))) [8,zm,zE,zac,zdq,zdM,zbU] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zdq,zdM,zbU,zaU] .lf) [8,zm,zE,zac,zdq,zcS,zbU,zaU] .lf) [8,zm,zE,zac,zdq,zcS,zaU] (.nd .lf [8,zm,zE,zac,zdq,zaC,zbU,zaU] .lf)) [8,zm,zE,zac,zdq,zbU,zcc,zaU] (.nd (.nd (.nd .lf [8,zm,zE,zac,zdq,zbU,zaU] .lf) [8,zm,zE,zac,zdq,zbU,zaU,zcz] .lf) [8,zm,zE,zac,zdq,zbU,zaU,zbd] (.nd .lf [8,zm,zE,zac,zdq,zbU,zaU,zdY] .lf))))
def t224 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zdq,zbU,zaU,zcj] .lf) [8,zm,zE,zac,zdq,zbU,zaU,zbD] .lf) [8,zm,zE,zac,zdq,zbU,zaU,zdD] (.nd .lf [8,zm,zE,zac,zdq,zbU,zaU,zeh] .lf)) [8,zm,zE,zac,zdq,zbU,zaU,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zac,zdq,zbU,zaU,zem] .lf) [8,zm,zE,zac,zdq,zbU,zbk] .lf) [8,zm,zE,zac,zdM,zbU,zaU,zbD] (.nd .lf [8,zm,zE,zac,zdM,zbU,zaU,zdQ] .lf))) [8,zm,zE,zac,zdM,zbU,zbD] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zdM,zbU,zdQ] .lf) [8,zm,zE,zac,zdM,zbU,zdD] .lf) [8,zm,zE,zac,zaw,zbU,zaU,zbD] (.nd .lf [8,zm,zE,zac,zdw,zbU,zaU] .lf)) [8,zm,zE,zac,zcS,zbU,zaU,zbD] (.nd (.nd (.nd .lf [8,zm,zE,zac,zcS,zbU,zaU,zdQ] .lf) [8,zm,zE,zac,zcS,zbU,zaU,zdD] .lf) [8,zm,zE,zac,zcS,zaU,zbD] (.nd .lf [8,zm,zE,zac,zcS,zaU,zdQ] .lf))))
def t222 : BT := .nd t223 [8,zm,zE,zac,zdq,zbU,zaU,zbk] t224
def t218 : BT := .nd t219 [8,zm,zE,zdh,zaw,zbU,zaU] t222
def t210 : BT := .nd t211 [8,zm,zE,zcY,zbU,zaU,zdY,zem] t218
def t194 : BT := .nd t195 [8,zm,zE,zcY,zac,zbU,zcz,zbd] t210
def t229 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zaC,zbU,zaU,zbD] .lf) [8,zm,zE,zac,zaC,zbU,zaU,zdQ] .lf) [8,zm,zE,zac,zaC,zbU,zaU,zdD] (.nd (.nd .lf [8,zm,zE,zac,zbU,zbY,zaU] .lf) [8,zm,zE,zac,zbU,zcc,zaU,zbD] .lf)) [8,zm,zE,zac,zbU,zcc,zaU,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zcc,zaU,zdD] .lf) [8,zm,zE,zac,zbU,zaU,zcz,zbD] .lf) [8,zm,zE,zac,zbU,zaU,zcz,zdQ] (.nd .lf [8,zm,zE,zac,zbU,zaU,zcz,zdD] .lf))) [8,zm,zE,zac,zbU,zaU,zaZ] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zbd,zbD] .lf) [8,zm,zE,zac,zbU,zaU,zbd,zdQ] .lf) [8,zm,zE,zac,zbU,zaU,zbd,zdD] (.nd .lf [8,zm,zE,zac,zbU,zaU,zdY,zbD] .lf)) [8,zm,zE,zac,zbU,zaU,zdY,zdQ] (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zdY,zdD] .lf) [8,zm,zE,zac,zbU,zaU,zbk,zbD] .lf) [8,zm,zE,zac,zbU,zaU,zcj,zbD] (.nd .lf [8,zm,zE,zac,zbU,zaU,zcj,zdQ] .lf))))
def t230 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zbD] .lf) [8,zm,zE,zac,zbU,zaU,zbD,zdQ] .lf) [8,zm,zE,zac,zbU,zaU,zbD,zdD] (.nd .lf [8,zm,zE,zac,zbU,zaU,zbD,zeh] .lf)) [8,zm,zE,zac,zbU,zaU,zbD,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zdQ] .lf) [8,zm,zE,zac,zbU,zaU,zdQ,zdD] .lf) [8,zm,zE,zac,zbU,zaU,zdQ,zeh] (.nd .lf [8,zm,zE,zac,zbU,zaU,zdQ,zcr] .lf))) [8,zm,zE,zac,zbU,zaU,zdQ,zem] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zdD] .lf) [8,zm,zE,zac,zbU,zaU,zdD,zeh] .lf) [8,zm,zE,zac,zbU,zaU,zdD,zcr] (.nd .lf [8,zm,zE,zac,zbU,zaU,zdD,zem] .lf)) [8,zm,zE,zac,zbU,zaU,zec] (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zaU,zdF] .lf) [8,zm,zE,zac,zbU,zaU,zdS] .lf) [8,zm,zE,zac,zbU,zaU,zdT] (.nd .lf [8,zm,zE,zac,zbU,zaU,zdG] .lf))))
def t228 : BT := .nd t229 [8,zm,zE,zac,zbU,zaU,zcj,zdD] t230
def t232 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zac,zbU,zbd,zdD] .lf) [8,zm,zE,zac,zbU,zbk,zbD] .lf) [8,zm,zE,zac,zbU,zbk,zdQ] (.nd .lf [8,zm,zE,zac,zbU,zbk,zdD] .lf)) [8,zm,zE,zac,zbU,zbD,zdD] (.nd (.nd (.nd .lf [8,zm,zE,zac,zbY,zaU] .lf) [8,zm,zE,zac,zcc,zaU,zdQ] .lf) [8,zm,zE,zac,zaU,zbD,zdQ] (.nd .lf [8,zm,zE,zag,zbU,zaU] .lf))) [8,zm,zE,zak,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zE,zdq,zaw,zbU,zaU] .lf) [8,zm,zE,zdq,zbU,zaU,zdY] .lf) [8,zm,zE,zdq,zbU,zaU,zcr] (.nd .lf [8,zm,zE,zdq,zbU,zaU,zbr] .lf)) [8,zm,zE,zaw,zbU,zaU,zbD] (.nd (.nd (.nd .lf [8,zm,zE,zaw,zbU,zaU,zdQ] .lf) [8,zm,zE,zaw,zbU,zaU,zdD] .lf) [8,zm,zE,zbU,zaU,zdY,zbD] (.nd .lf [8,zm,zE,zbU,zaU,zdY,zdQ] .lf))))
def t233 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zE,zbU,zaU,zbD,zcr] .lf) [8,zm,zE,zbU,zaU,zbD,zbr] .lf) [8,zm,zE,zbU,zaU,zdQ,zcr] (.nd .lf [8,zm,zE,zbU,zaU,zdQ,zbr] .lf)) [8,zm,zE,zbU,zaU,zdD,zcr] (.nd (.nd (.nd .lf [8,zm,zE,zbU,zaU,zdD,zbr] .lf) [8,zm,zK,zR,zcY,zac,zbU,zaU] .lf) [8,zm,zK,zcY,zdd,zac,zbU,zaU] (.nd .lf [8,zm,zK,zcY,zac,zdq,zbU,zaU] .lf))) [8,zm,zK,zcY,zac,zdM,zbU] (.nd (.nd (.nd (.nd .lf [8,zm,zK,zcY,zac,zdM,zbU,zaU] .lf) [8,zm,zK,zcY,zac,zcS,zbU,zaU] .lf) [8,zm,zK,zcY,zac,zcS,zaU] (.nd .lf [8,zm,zK,zcY,zac,zaC,zbU,zaU] .lf)) [8,zm,zK,zcY,zac,zbU,zcc,zaU] (.nd (.nd (.nd .lf [8,zm,zK,zcY,zac,zbU,zaU] .lf) [8,zm,zK,zcY,zac,zbU,zaU,zcz] .lf) [8,zm,zK,zcY,zac,zbU,zaU,zbd] (.nd .lf [8,zm,zK,zcY,zac,zbU,zaU,zdY] .lf))))
def t231 : BT := .nd t232 [8,zm,zE,zbU,zaU,zdY,zdD] t233
def t227 : BT := .nd t228 [8,zm,zE,zac,zbU,zaZ] t231
def t236 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zK,zcY,zac,zbU,zaU,zdD] .lf) [8,zm,zK,zcY,zac,zbU,zaU,zeh] .lf) [8,zm,zK,zcY,zac,zbU,zaU,zcr] (.nd .lf [8,zm,zK,zcY,zac,zbU,zaU,zbr] .lf)) [8,zm,zK,zcY,zac,zbU,zdD] (.nd (.nd (.nd .lf [8,zm,zK,zcY,zac,zaU,zdQ] .lf) [8,zm,zK,zcY,zbU,zaU,zdY] .lf) [8,zm,zK,zcY,zbU,zaU,zcr] (.nd .lf [8,zm,zK,zcY,zbU,zaU,zbr] .lf))) [8,zm,zK,zac,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zK,zac,zbU,zaU,zbD] .lf) [8,zm,zK,zac,zbU,zaU,zdQ] .lf) [8,zm,zK,zac,zbU,zaU,zdD] (.nd .lf [8,zm,zR,zcY,zac,zaw,zbU,zaU] .lf)) [8,zm,zR,zcY,zac,zbU,zaU,zcj] (.nd (.nd (.nd .lf [8,zm,zcY,zdd,zac,zaw,zbU,zaU] .lf) [8,zm,zcY,zdd,zac,zbU,zaU,zcj] .lf) [8,zm,zcY,zdh,zaw,zbU,zaU] (.nd .lf [8,zm,zcY,zac,zak,zbU,zaU,zcj] .lf))))
def t237 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zdM,zaw,zbU] .lf) [8,zm,zcY,zac,zdM,zaw,zbU,zaU] .lf) [8,zm,zcY,zac,zdM,zbU,zaU,zcj] (.nd .lf [8,zm,zcY,zac,zdM,zbU,zaU,zeh] .lf)) [8,zm,zcY,zac,zdM,zbU,zcj] (.nd (.nd (.nd .lf [8,zm,zcY,zac,zdM,zbU,zeh] .lf) [8,zm,zcY,zac,zaw,zcS,zbU,zaU] .lf) [8,zm,zcY,zac,zaw,zcS,zaU] (.nd .lf [8,zm,zcY,zac,zaw,zaC,zbU,zaU] .lf))) [8,zm,zcY,zac,zaw,zbU,zcc,zaU] (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zaw,zbU,zaU] .lf) [8,zm,zcY,zac,zaw,zbU,zaU,zcz] .lf) [8,zm,zcY,zac,zaw,zbU,zaU,zbd] (.nd .lf [8,zm,zcY,zac,zaw,zbU,zaU,zdY] .lf)) [8,zm,zcY,zac,zaw,zbU,zaU,zbD] (.nd (.nd (.nd .lf [8,zm,zcY,zac,zaw,zbU,zaU,zdD] .lf) [8,zm,zcY,zac,zaw,zbU,zaU,zeh] .lf) [8,zm,zcY,zac,zaw,zbU,zaU,zcr] (.nd .lf [8,zm,zcY,zac,zaw,zbU,zaU,zbr] .lf))))
def t235 : BT := .nd t236 [8,zm,zcY,zac,zak,zbU,zaU,zeh] t237
def t239 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zaw,zbU,zdD] .lf) [8,zm,zcY,zac,zaw,zaU,zdQ] .lf) [8,zm,zcY,zac,zcS,zbU,zaU,zcj] (.nd .lf [8,zm,zcY,zac,zcS,zbU,zaU,zeh] .lf)) [8,zm,zcY,zac,zcS,zaU,zcj] (.nd (.nd (.nd .lf [8,zm,zcY,zac,zcS,zaU,zeh] .lf) [8,zm,zcY,zac,zaA,zbU,zaU] .lf) [8,zm,zcY,zac,zaC,zbU,zaU,zcj] (.nd .lf [8,zm,zcY,zac,zbU,zcc,zaU,zcj] .lf))) [8,zm,zcY,zac,zbU,zcc,zaU,zeh] (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zbU,zaU,zcz,zcj] .lf) [8,zm,zcY,zac,zbU,zaU,zcz,zeh] .lf) [8,zm,zcY,zac,zbU,zaU,zbd,zcj] (.nd .lf [8,zm,zcY,zac,zbU,zaU,zbd,zeh] .lf)) [8,zm,zcY,zac,zbU,zaU,zdY,zcj] (.nd (.nd (.nd .lf [8,zm,zcY,zac,zbU,zaU,zdY,zeh] .lf) [8,zm,zcY,zac,zbU,zaU,zbk,zcj] .lf) [8,zm,zcY,zac,zbU,zaU,zbk,zeh] (.nd .lf [8,zm,zcY,zac,zbU,zaU,zcj] .lf))))
def t240 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zbU,zaU,zcj,zeh] .lf) [8,zm,zcY,zac,zbU,zaU,zcj,zcr] .lf) [8,zm,zcY,zac,zbU,zaU,zcj,zbr] (.nd .lf [8,zm,zcY,zac,zbU,zaU,zcl] .lf)) [8,zm,zcY,zac,zbU,zaU,zbD,zeh] (.nd (.nd (.nd .lf [8,zm,zcY,zac,zbU,zaU,zeh] .lf) [8,zm,zcY,zac,zbU,zaU,zeh,zcr] .lf) [8,zm,zcY,zac,zbU,zaU,zcu] (.nd .lf [8,zm,zcY,zac,zbU,zbk,zeh] .lf))) [8,zm,zcY,zac,zbU,zcj,zdD] (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zac,zbU,zdD,zeh] .lf) [8,zm,zcY,zac,zaU,zcz,zcj] .lf) [8,zm,zcY,zac,zaU,zdQ,zeh] (.nd .lf [8,zm,zcY,zdq,zaw,zbU,zaU] .lf)) [8,zm,zcY,zaw,zbU,zaU,zdY] (.nd (.nd (.nd .lf [8,zm,zcY,zaw,zbU,zaU,zcj] .lf) [8,zm,zcY,zaw,zbU,zaU,zeh] .lf) [8,zm,zcY,zaw,zbU,zaU,zcr] (.nd .lf [8,zm,zcY,zbU,zaU,zdY,zcj] .lf))))
def t238 : BT := .nd t239 [8,zm,zcY,zac,zbU,zaU,zcj,zdD] t240
def t234 : BT := .nd t235 [8,zm,zcY,zac,zaw,zbU,zaU,zem] t238
def t226 : BT := .nd t227 [8,zm,zK,zcY,zac,zbU,zaU,zbD] t234
def t244 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zcY,zbU,zaU,zcj,zcr] .lf) [8,zm,zcY,zbU,zaU,zcj,zbr] .lf) [8,zm,zcY,zbU,zaU,zeh,zcr] (.nd .lf [8,zm,zcY,zbU,zaU,zeh,zbr] .lf)) [8,zm,zdh,zac,zaw,zbU,zaU] (.nd (.nd (.nd .lf [8,zm,zdh,zac,zbU,zaU,zcj] .lf) [8,zm,zdh,zac,zbU,zaU,zeh] .lf) [8,zm,zdh,zaw,zbU,zaU] (.nd .lf [8,zm,zac,zdq,zaw,zbU,zaU] .lf))) [8,zm,zac,zdq,zbU,zaU,zcj] (.nd (.nd (.nd (.nd .lf [8,zm,zac,zdq,zbU,zaU,zeh] .lf) [8,zm,zac,zaw,zbU,zaU,zbD] .lf) [8,zm,zac,zaw,zbU,zaU,zdQ] (.nd .lf [8,zm,zac,zaw,zbU,zaU,zdD] .lf)) [8,zm,zac,zbU,zaU,zcj,zbD] (.nd (.nd (.nd .lf [8,zm,zac,zbU,zaU,zcj,zdQ] .lf) [8,zm,zac,zbU,zaU,zcj,zdD] .lf) [8,zm,zac,zbU,zaU,zbD,zeh] (.nd .lf [8,zm,zac,zbU,zaU,zdQ,zeh] .lf))))
def t245 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zm,zdq,zaw,zbU,zaU] .lf) [8,zn,zE,zcY,zac,zak,zbU,zaU] .lf) [8,zq,zE,zcY,zac,zak,zbU,zaU] (.nd .lf [8,zv,zE,zcY,zac,zak,zbU,zaU] .lf)) [8,zE,zR,zcY,zac,zak,zbU,zaU] (.nd (.nd (.nd .lf [8,zE,zR,zcY,zac,zbU,zaU,zem] .lf) [8,zE,zcY,zdd,zac,zak,zbU,zaU] .lf) [8,zE,zcY,zdh,zac,zak,zbU,zaU] (.nd .lf [8,zE,zcY,zac,zak,zdM,zbU] .lf))) [8,zE,zcY,zac,zak,zdM,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zE,zcY,zac,zak,zaw,zbU,zaU] .lf) [8,zE,zcY,zac,zak,zcS,zbU,zaU] .lf) [8,zE,zcY,zac,zak,zcS,zaU] (.nd .lf [8,zE,zcY,zac,zak,zaC,zbU,zaU] .lf)) [8,zE,zcY,zac,zak,zbU,zcc,zaU] (.nd (.nd (.nd .lf [8,zE,zcY,zac,zak,zbU,zaU] .lf) [8,zE,zcY,zac,zak,zbU,zaU,zcz] .lf) [8,zE,zcY,zac,zak,zbU,zaU,zbd] (.nd .lf [8,zE,zcY,zac,zak,zbU,zaU,zdY] .lf))))
def t243 : BT := .nd t244 [8,zm,zac,zbU,zaU,zdD,zeh] t245
def t247 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zE,zcY,zac,zak,zbU,zaU,zcj] .lf) [8,zE,zcY,zac,zak,zbU,zaU,zbD] .lf) [8,zE,zcY,zac,zak,zbU,zaU,zeh] (.nd .lf [8,zE,zcY,zac,zak,zbU,zaU,zcr] .lf)) [8,zE,zcY,zac,zak,zbU,zaU,zbr] (.nd (.nd (.nd .lf [8,zE,zcY,zac,zak,zbU,zaU,zem] .lf) [8,zE,zcY,zac,zak,zbU,zbk] .lf) [8,zE,zcY,zac,zak,zbU,zdD] (.nd .lf [8,zE,zcY,zac,zak,zaU,zdQ] .lf))) [8,zE,zcY,zac,zdM,zbU,zaU,zem] (.nd (.nd (.nd (.nd .lf [8,zE,zcY,zac,zdM,zbU,zem] .lf) [8,zE,zcY,zac,zaw,zbU,zaU,zem] .lf) [8,zE,zcY,zac,zcS,zbU,zaU,zem] (.nd .lf [8,zE,zcY,zac,zcS,zaU,zem] .lf)) [8,zE,zcY,zac,zbU,zcc,zaU,zbd] (.nd (.nd (.nd .lf [8,zE,zcY,zac,zbU,zcc,zaU,zem] .lf) [8,zE,zcY,zac,zbU,zaU,zcz,zem] .lf) [8,zE,zcY,zac,zbU,zaU,zbd,zem] (.nd .lf [8,zE,zcY,zac,zbU,zaU,zdY,zem] .lf))))
def t248 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zE,zcY,zac,zbU,zaU,zcj,zem] .lf) [8,zE,zcY,zac,zbU,zaU,zbD,zem] .lf) [8,zE,zcY,zac,zbU,zaU,zeh,zem] (.nd .lf [8,zE,zcY,zac,zbU,zaU,zcr,zem] .lf)) [8,zE,zcY,zac,zbU,zaU,zem] (.nd (.nd (.nd .lf [8,zE,zcY,zac,zbU,zbk,zem] .lf) [8,zE,zcY,zac,zbU,zdD,zem] .lf) [8,zE,zcY,zac,zaU,zdQ,zem] (.nd .lf [8,zE,zcY,zak,zdq,zbU,zaU] .lf))) [8,zE,zcY,zak,zbU,zaU,zdY] (.nd (.nd (.nd (.nd .lf [8,zE,zcY,zaw,zbU,zaU,zem] .lf) [8,zE,zcY,zbU,zaU,zdY,zem] .lf) [8,zE,zcY,zbU,zaU,zcr,zem] (.nd .lf [8,zE,zcY,zbU,zaU,zbr,zem] .lf)) [8,zE,zdh,zac,zak,zbU,zaU] (.nd (.nd (.nd .lf [8,zE,zdh,zac,zbU,zaU,zem] .lf) [8,zE,zac,zak,zdq,zbU,zaU] .lf) [8,zE,zac,zak,zbU,zaU,zbD] (.nd .lf [8,zE,zac,zak,zbU,zaU,zdQ] .lf))))
def t246 : BT := .nd t247 [8,zE,zcY,zac,zbU,zaU,zbk,zem] t248
def t242 : BT := .nd t243 [8,zE,zcY,zac,zak,zbU,zaU,zbk] t246
def t251 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zE,zac,zdq,zbU,zaU,zem] .lf) [8,zE,zac,zbU,zaU,zbD,zem] .lf) [8,zE,zac,zbU,zaU,zdQ,zem] (.nd .lf [8,zE,zac,zbU,zaU,zdD,zem] .lf)) [8,zE,zak,zdq,zbU,zaU] (.nd (.nd (.nd .lf [8,zK,zcY,zdd,zac,zbU,zaU] .lf) [8,zK,zcY,zac,zak,zbU,zaU] .lf) [8,zK,zcY,zac,zbU,zaU,zbd] (.nd .lf [8,zK,zcY,zac,zbU,zaU,zem] .lf))) [8,zcY,zac,zak,zaw,zbU,zaU] (.nd (.nd (.nd (.nd .lf [8,zcY,zac,zak,zbU,zaU,zcj] .lf) [8,zcY,zac,zak,zbU,zaU,zeh] .lf) [8,zcY,zac,zaw,zbU,zaU,zem] (.nd .lf [8,zcY,zac,zbU,zaU,zcj,zem] .lf)) [8,zcY,zac,zbU,zaU,zeh,zem] (.nd (.nd (.nd .lf [9,zb,zm,zE,zcY,zac,zbU,zaU] .lf) [9,zt,zm,zE,zcY,zac,zbU,zaU] .lf) [9,zL,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [9,zO,zm,zE,zcY,zac,zbU,zaU] .lf))))
def t252 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zbH,zm,zE,zcY,zac,zbU,zaU] .lf) [9,zc,zm,zE,zcY,zac,zbU,zaU] .lf) [9,zd,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [9,ze,zm,zE,zcY,zac,zbU,zaU] .lf)) [9,zg,zm,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd .lf [9,zg,zm,zE,zac,zbU,zaU] .lf) [9,zm,zm,zE,zcY,zac,zbU,zaU] .lf) [9,zm,zn,zE,zcY,zac,zbU,zaU] (.nd .lf [9,zm,zq,zE,zcY,zac,zbU,zaU] .lf))) [9,zm,zv,zE,zcY,zac,zbU,zaU] (.nd (.nd (.nd (.nd .lf [9,zm,zE,zE,zcY,zac,zbU,zaU] .lf) [9,zm,zE,zK,zcY,zac,zbU,zaU] .lf) [9,zm,zE,zR,zcY,zac,zbU,zaU] (.nd .lf [9,zm,zE,zcY,zcY,zac,zbU,zaU] .lf)) [9,zm,zE,zcY,zdd,zac,zbU,zaU] (.nd (.nd (.nd .lf [9,zm,zE,zcY,zdh,zac,zbU,zaU] .lf) [9,zm,zE,zcY,zac,zac,zbU,zaU] .lf) [9,zm,zE,zcY,zac,zak,zbU,zaU] (.nd .lf [9,zm,zE,zcY,zac,zdq,zbU,zaU] .lf))))
def t250 : BT := .nd t251 [9,zaL,zm,zE,zcY,zac,zbU,zaU] t252
def t254 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zm,zE,zcY,zac,zdM,zbU,zaU] .lf) [9,zm,zE,zcY,zac,zaw,zbU,zaU] .lf) [9,zm,zE,zcY,zac,zcS,zbU,zaU] (.nd .lf [9,zm,zE,zcY,zac,zcS,zaU] .lf)) [9,zm,zE,zcY,zac,zaC,zbU,zaU] (.nd (.nd (.nd .lf [9,zm,zE,zcY,zac,zbU,zbU,zaU] .lf) [9,zm,zE,zcY,zac,zbU,zcc,zaU] .lf) [9,zm,zE,zcY,zac,zbU,zaU] (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zaU] .lf))) [9,zm,zE,zcY,zac,zbU,zaU,zcz] (.nd (.nd (.nd (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zbd] .lf) [9,zm,zE,zcY,zac,zbU,zaU,zdY] .lf) [9,zm,zE,zcY,zac,zbU,zaU,zbk] (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zcj] .lf)) [9,zm,zE,zcY,zac,zbU,zaU,zbD] (.nd (.nd (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zdQ] .lf) [9,zm,zE,zcY,zac,zbU,zaU,zdD] .lf) [9,zm,zE,zcY,zac,zbU,zaU,zeh] (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zcr] .lf))))
def t255 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zm,zE,zcY,zac,zbU,zaU,zem] .lf) [9,zm,zE,zcY,zac,zbU,zbk] .lf) [9,zm,zE,zcY,zac,zbU,zdD] (.nd .lf [9,zm,zE,zcY,zac,zaU,zdQ] .lf)) [9,zm,zE,zcY,zaw,zbU,zaU] (.nd (.nd (.nd .lf [9,zm,zE,zcY,zbU,zaU,zdY] .lf) [9,zm,zE,zcY,zbU,zaU,zcr] .lf) [9,zm,zE,zcY,zbU,zaU,zbr] (.nd .lf [9,zm,zE,zdh,zac,zbU,zaU] .lf))) [9,zm,zE,zac,zdq,zbU,zaU] (.nd (.nd (.nd (.nd .lf [9,zm,zE,zac,zbU,zaU,zbD] .lf) [9,zm,zE,zac,zbU,zaU,zdQ] .lf) [9,zm,zE,zac,zbU,zaU,zdD] (.nd .lf [9,zm,zK,zcY,zac,zbU,zaU] .lf)) [9,zm,zcY,zac,zaw,zbU,zaU] (.nd (.nd (.nd .lf [9,zm,zcY,zac,zbU,zaU,zcj] .lf) [9,zm,zcY,zac,zbU,zaU,zeh] .lf) [9,zE,zcY,zac,zak,zbU,zaU] (.nd .lf [9,zE,zcY,zac,zbU,zaU,zem] .lf))))
def t253 : BT := .nd t254 [9,zm,zE,zcY,zac,zbU,zaU,zbr] t255
def t249 : BT := .nd t250 [9,zm,zE,zcY,zac,zdM,zbU] t253
def t241 : BT := .nd t242 [8,zE,zac,zak,zbU,zaU,zdD] t249
def t225 : BT := .nd t226 [8,zm,zcY,zbU,zaU,zdY,zeh] t241
def t193 : BT := .nd t194 [8,zm,zE,zac,zcS,zaU,zdD] t225
def t129 : BT := .nd t130 [8,zm,zq,zcY,zac,zbU,zaU,zeh] t193
def t1 : BT := .nd t2 [7,zm,zE,zaw,zbU,zaU,zdT] t129
def forest : BT := t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht8 : Good forest t8 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht9 : Good forest t9 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht7 : Good forest t7 := good_node ht8 ht9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht11 : Good forest t11 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht12 : Good forest t12 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht10 : Good forest t10 := good_node ht11 ht12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht6 : Good forest t6 := good_node ht7 ht10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht15 : Good forest t15 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht16 : Good forest t16 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht14 : Good forest t14 := good_node ht15 ht16 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht18 : Good forest t18 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht19 : Good forest t19 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht17 : Good forest t17 := good_node ht18 ht19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht13 : Good forest t13 := good_node ht14 ht17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht5 : Good forest t5 := good_node ht6 ht13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht23 : Good forest t23 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht24 : Good forest t24 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht22 : Good forest t22 := good_node ht23 ht24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht26 : Good forest t26 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht27 : Good forest t27 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht25 : Good forest t25 := good_node ht26 ht27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht21 : Good forest t21 := good_node ht22 ht25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht30 : Good forest t30 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht31 : Good forest t31 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht29 : Good forest t29 := good_node ht30 ht31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht33 : Good forest t33 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht34 : Good forest t34 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht32 : Good forest t32 := good_node ht33 ht34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht28 : Good forest t28 := good_node ht29 ht32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht20 : Good forest t20 := good_node ht21 ht28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht4 : Good forest t4 := good_node ht5 ht20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht39 : Good forest t39 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht40 : Good forest t40 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht38 : Good forest t38 := good_node ht39 ht40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht42 : Good forest t42 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht43 : Good forest t43 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht41 : Good forest t41 := good_node ht42 ht43 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht37 : Good forest t37 := good_node ht38 ht41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht46 : Good forest t46 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht47 : Good forest t47 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht45 : Good forest t45 := good_node ht46 ht47 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht49 : Good forest t49 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht50 : Good forest t50 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht48 : Good forest t48 := good_node ht49 ht50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht44 : Good forest t44 := good_node ht45 ht48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht36 : Good forest t36 := good_node ht37 ht44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht54 : Good forest t54 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht55 : Good forest t55 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht53 : Good forest t53 := good_node ht54 ht55 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht57 : Good forest t57 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht58 : Good forest t58 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht56 : Good forest t56 := good_node ht57 ht58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht52 : Good forest t52 := good_node ht53 ht56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht61 : Good forest t61 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht62 : Good forest t62 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht60 : Good forest t60 := good_node ht61 ht62 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht64 : Good forest t64 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht65 : Good forest t65 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht63 : Good forest t63 := good_node ht64 ht65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht59 : Good forest t59 := good_node ht60 ht63 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht51 : Good forest t51 := good_node ht52 ht59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht35 : Good forest t35 := good_node ht36 ht51 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht3 : Good forest t3 := good_node ht4 ht35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht71 : Good forest t71 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht72 : Good forest t72 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht70 : Good forest t70 := good_node ht71 ht72 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht74 : Good forest t74 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht75 : Good forest t75 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht73 : Good forest t73 := good_node ht74 ht75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht69 : Good forest t69 := good_node ht70 ht73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht78 : Good forest t78 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht79 : Good forest t79 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht77 : Good forest t77 := good_node ht78 ht79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht81 : Good forest t81 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht82 : Good forest t82 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht80 : Good forest t80 := good_node ht81 ht82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht76 : Good forest t76 := good_node ht77 ht80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht68 : Good forest t68 := good_node ht69 ht76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht86 : Good forest t86 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht87 : Good forest t87 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht85 : Good forest t85 := good_node ht86 ht87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht89 : Good forest t89 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht90 : Good forest t90 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht88 : Good forest t88 := good_node ht89 ht90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht84 : Good forest t84 := good_node ht85 ht88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht93 : Good forest t93 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht94 : Good forest t94 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht92 : Good forest t92 := good_node ht93 ht94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht96 : Good forest t96 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht97 : Good forest t97 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht95 : Good forest t95 := good_node ht96 ht97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht91 : Good forest t91 := good_node ht92 ht95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht83 : Good forest t83 := good_node ht84 ht91 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht67 : Good forest t67 := good_node ht68 ht83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht102 : Good forest t102 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht103 : Good forest t103 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht101 : Good forest t101 := good_node ht102 ht103 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht105 : Good forest t105 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht106 : Good forest t106 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht104 : Good forest t104 := good_node ht105 ht106 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht100 : Good forest t100 := good_node ht101 ht104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht109 : Good forest t109 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht110 : Good forest t110 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht108 : Good forest t108 := good_node ht109 ht110 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht112 : Good forest t112 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht113 : Good forest t113 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht111 : Good forest t111 := good_node ht112 ht113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht107 : Good forest t107 := good_node ht108 ht111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht99 : Good forest t99 := good_node ht100 ht107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht117 : Good forest t117 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht118 : Good forest t118 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht116 : Good forest t116 := good_node ht117 ht118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht120 : Good forest t120 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht121 : Good forest t121 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht119 : Good forest t119 := good_node ht120 ht121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht115 : Good forest t115 := good_node ht116 ht119 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht124 : Good forest t124 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht125 : Good forest t125 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht123 : Good forest t123 := good_node ht124 ht125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht127 : Good forest t127 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht128 : Good forest t128 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht126 : Good forest t126 := good_node ht127 ht128 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht122 : Good forest t122 := good_node ht123 ht126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht114 : Good forest t114 := good_node ht115 ht122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht98 : Good forest t98 := good_node ht99 ht114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht66 : Good forest t66 := good_node ht67 ht98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht2 : Good forest t2 := good_node ht3 ht66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht135 : Good forest t135 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht136 : Good forest t136 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht134 : Good forest t134 := good_node ht135 ht136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht138 : Good forest t138 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht139 : Good forest t139 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht137 : Good forest t137 := good_node ht138 ht139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht133 : Good forest t133 := good_node ht134 ht137 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht142 : Good forest t142 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht143 : Good forest t143 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht141 : Good forest t141 := good_node ht142 ht143 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht145 : Good forest t145 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht146 : Good forest t146 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht144 : Good forest t144 := good_node ht145 ht146 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht140 : Good forest t140 := good_node ht141 ht144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht132 : Good forest t132 := good_node ht133 ht140 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht150 : Good forest t150 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht151 : Good forest t151 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht149 : Good forest t149 := good_node ht150 ht151 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht153 : Good forest t153 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht154 : Good forest t154 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht152 : Good forest t152 := good_node ht153 ht154 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht148 : Good forest t148 := good_node ht149 ht152 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht157 : Good forest t157 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht158 : Good forest t158 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht156 : Good forest t156 := good_node ht157 ht158 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht160 : Good forest t160 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht161 : Good forest t161 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht159 : Good forest t159 := good_node ht160 ht161 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht155 : Good forest t155 := good_node ht156 ht159 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht147 : Good forest t147 := good_node ht148 ht155 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht131 : Good forest t131 := good_node ht132 ht147 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht166 : Good forest t166 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht167 : Good forest t167 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht165 : Good forest t165 := good_node ht166 ht167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht169 : Good forest t169 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht170 : Good forest t170 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht168 : Good forest t168 := good_node ht169 ht170 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht164 : Good forest t164 := good_node ht165 ht168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht173 : Good forest t173 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht174 : Good forest t174 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht172 : Good forest t172 := good_node ht173 ht174 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht176 : Good forest t176 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht177 : Good forest t177 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht175 : Good forest t175 := good_node ht176 ht177 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht171 : Good forest t171 := good_node ht172 ht175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht163 : Good forest t163 := good_node ht164 ht171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht181 : Good forest t181 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht182 : Good forest t182 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht180 : Good forest t180 := good_node ht181 ht182 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht184 : Good forest t184 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht185 : Good forest t185 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht183 : Good forest t183 := good_node ht184 ht185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht179 : Good forest t179 := good_node ht180 ht183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht188 : Good forest t188 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht189 : Good forest t189 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht187 : Good forest t187 := good_node ht188 ht189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht191 : Good forest t191 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht192 : Good forest t192 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht190 : Good forest t190 := good_node ht191 ht192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht186 : Good forest t186 := good_node ht187 ht190 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht178 : Good forest t178 := good_node ht179 ht186 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht162 : Good forest t162 := good_node ht163 ht178 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht130 : Good forest t130 := good_node ht131 ht162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht198 : Good forest t198 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht199 : Good forest t199 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht197 : Good forest t197 := good_node ht198 ht199 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht201 : Good forest t201 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht202 : Good forest t202 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht200 : Good forest t200 := good_node ht201 ht202 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht196 : Good forest t196 := good_node ht197 ht200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht205 : Good forest t205 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht206 : Good forest t206 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht204 : Good forest t204 := good_node ht205 ht206 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht208 : Good forest t208 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht209 : Good forest t209 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht207 : Good forest t207 := good_node ht208 ht209 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht203 : Good forest t203 := good_node ht204 ht207 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht195 : Good forest t195 := good_node ht196 ht203 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht213 : Good forest t213 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht214 : Good forest t214 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht212 : Good forest t212 := good_node ht213 ht214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht216 : Good forest t216 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht217 : Good forest t217 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht215 : Good forest t215 := good_node ht216 ht217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht211 : Good forest t211 := good_node ht212 ht215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht220 : Good forest t220 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht221 : Good forest t221 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht219 : Good forest t219 := good_node ht220 ht221 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht223 : Good forest t223 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht224 : Good forest t224 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht222 : Good forest t222 := good_node ht223 ht224 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht218 : Good forest t218 := good_node ht219 ht222 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht210 : Good forest t210 := good_node ht211 ht218 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht194 : Good forest t194 := good_node ht195 ht210 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht229 : Good forest t229 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht230 : Good forest t230 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht228 : Good forest t228 := good_node ht229 ht230 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht232 : Good forest t232 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht233 : Good forest t233 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht231 : Good forest t231 := good_node ht232 ht233 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht227 : Good forest t227 := good_node ht228 ht231 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht236 : Good forest t236 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht237 : Good forest t237 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht235 : Good forest t235 := good_node ht236 ht237 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht239 : Good forest t239 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht240 : Good forest t240 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht238 : Good forest t238 := good_node ht239 ht240 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht234 : Good forest t234 := good_node ht235 ht238 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht226 : Good forest t226 := good_node ht227 ht234 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht244 : Good forest t244 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht245 : Good forest t245 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht243 : Good forest t243 := good_node ht244 ht245 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht247 : Good forest t247 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht248 : Good forest t248 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht246 : Good forest t246 := good_node ht247 ht248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht242 : Good forest t242 := good_node ht243 ht246 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht251 : Good forest t251 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht252 : Good forest t252 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht250 : Good forest t250 := good_node ht251 ht252 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht254 : Good forest t254 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht255 : Good forest t255 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht253 : Good forest t253 := good_node ht254 ht255 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht249 : Good forest t249 := good_node ht250 ht253 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht241 : Good forest t241 := good_node ht242 ht249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht225 : Good forest t225 := good_node ht226 ht241 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht193 : Good forest t193 := good_node ht194 ht225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht129 : Good forest t129 := good_node ht130 ht193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht1 : Good forest t1 := good_node ht2 ht129 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRoots : xs.sublists.all (fun u=> !(cheaper 10 u && expand forest 10 u))=true := by decide +kernel
end PEqualNP.Outside.L_meta_55543.Packed
theorem PEqualNP.Outside.L_meta_55543 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := PEqualNP.Outside.L_meta_55543.Packed.cachedObligation PEqualNP.Outside.L_meta_55543.Packed.forest PEqualNP.Outside.L_meta_55543.Packed.ht1 10 PEqualNP.Outside.L_meta_55543.Packed.allRoots
