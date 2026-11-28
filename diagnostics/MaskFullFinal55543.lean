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

def zF : Nat := ((67108863*2^62+4611405368890491648)*2^62+3462145515300326403)
def zas : Nat := (((15*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zbB : Nat := (((16777200*2^62+70300024700928)*2^62+287955504693516294)*2^62+27048011838283800)
def zdu : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323484257522575386)*2^62+117208051299229800)
def zfJ : Nat := (((17163091968*2^62+65472)*2^62+111159228339301)*2^62+455308199277777300)
def zhX : Nat := (((16760847*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zkm : Nat := (((17179869183*2^62+4611686018360279040)*2^62+280649536896255)*2^62+1149540503127061500)
def zkb : Nat := (((17179869168*2^62+67108863)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zaD : Nat := (((15*2^62+4611686018427387903)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zjK : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zbK : Nat := (((16777200*2^62+70300091809791)*2^62+4611411972409006854)*2^62+3489193527138610203)
def ziz : Nat := (((16777215*2^62+4539698724481204224)*2^62+288184426668710102)*2^62+964712422232122200)
def zcb : Nat := (((16777215*2^62+4611686018360279040)*2^62+287957155573145095)*2^62+2339653024011548702)
def zil : Nat := (((16760847*2^62+4611686018427322368)*2^62+230572854822609)*2^62+3250269422567103302)
def zjk : Nat := (((16777215*2^62+4539698793133637568)*2^62+288201760904812517)*2^62+4494477967128158103)
def zdS : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zem : Nat := (((17179869168*2^62+72057525318451263)*2^62+4611437561043253278)*2^62+135240059191419000)
def zhA : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zgh : Nat := (((17163091983*2^62+4611686018360344512)*2^62+111709521548901)*2^62+2763405209477994902)
def zgz : Nat := (((17179869168*2^62+70300024766400)*2^62+288062261576178791)*2^62+464324203223871900)
def zeF : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zo : Nat := ((67043328*2^62+0)*2^62+0)
def zbF : Nat := (((16777200*2^62+70300091744256)*2^62+287955504693516294)*2^62+27048011838283800)
def zdA : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323484257522575386)*2^62+117208051299229800)
def zfN : Nat := (((17163091968*2^62+67108800)*2^62+111159228339301)*2^62+455308199277777300)
def ziT : Nat := (((17179852815*2^62+4611615649750253631)*2^62+4323695570115061978)*2^62+982744430124311400)
def zjx : Nat := (((17179852815*2^62+4539628424456568768)*2^62+269643672704245)*2^62+1104460483396588500)
def zar : Nat := (((15*2^62+4611686018360279040)*2^62+1100586419201)*2^62+4508001973047300)
def zko : Nat := (((17179869183*2^62+4611686018360279040)*2^62+288229550711897343)*2^62+1149540503127061500)
def zks : Nat := (((17179869183*2^62+4611686018427322368)*2^62+280649536896255)*2^62+1149540503127061500)
def ziS : Nat := (((17179852800*2^62+67043391)*2^62+4323695570115061978)*2^62+982744430124311400)
def zkc : Nat := (((17179869168*2^62+67108863)*2^62+4611684917840968702)*2^62+4607178016454340603)
def zbx : Nat := (((16777200*2^62+0)*2^62+287955504693516294)*2^62+27048011838283800)
def zkf : Nat := (((17179869168*2^62+70300091809791)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zdr : Nat := (((17163091968*2^62+63)*2^62+4323484257522575386)*2^62+117208051299229800)
def zhV : Nat := (((16760832*2^62+67043328)*2^62+228921975193808)*2^62+937664410393838400)
def zki : Nat := (((17179869168*2^62+67108863)*2^62+4611685468134178303)*2^62+2303589008227170301)
def zb : Nat := (550293209600*2^62+2308097010200217602)
def zbC : Nat := (((16777200*2^62+70300024700928)*2^62+287956054986725894)*2^62+2335145022038501402)
def zdv : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323484807815784986)*2^62+2425305061499447402)
def zfK : Nat := (((17163091968*2^62+65472)*2^62+111709521548901)*2^62+2763405209477994902)
def zhY : Nat := (((16760847*2^62+4539628424456503296)*2^62+229472268403408)*2^62+3245761420594056002)
def zjZ : Nat := (((17179869168*2^62+0)*2^62+279548950477054)*2^62+1145032501154014200)
def zcj : Nat := (((16777215*2^62+4611686018427387903)*2^62+4611413072995426055)*2^62+3493701529111657503)
def zdF : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zgl : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zn : Nat := ((65535*2^62+4611405368890491648)*2^62+3462145515300326403)
def zic : Nat := (((16760847*2^62+4539628424456568831)*2^62+4611634290865685456)*2^62+4399809925694164803)
def zY : Nat := (((15*2^62+4539628424456503296)*2^62+0)*2^62+0)
def zbS : Nat := (((16777215*2^62+4539698724481204224)*2^62+287955504693516294)*2^62+27048011838283800)
def zdM : Nat := (((17163091983*2^62+4611615649750253631)*2^62+4323484257522575386)*2^62+117208051299229800)
def zC : Nat := ((67108863*2^62+4323456467715490560)*2^62+3462145515300326403)
def zhR : Nat := (((15*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zap : Nat := (((15*2^62+4611615718335578112)*2^62+1650879628801)*2^62+2312605012173264902)
def zjM : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zjN : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323732714906710011)*2^62+4593654010535198703)
def zjQ : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4323734916079548413)*2^62+4602670014481293303)
def zc : Nat := (287948901175001088*2^62+0)
def zat : Nat := (((15*2^62+4611686018360279040)*2^62+287950552054629889)*2^62+2312605012173264902)
def zdw : Nat := (((17163091968*2^62+71987225293750335)*2^62+4611433158697576474)*2^62+117208051299229800)
def zfL : Nat := (((17163091968*2^62+65472)*2^62+288060060403340389)*2^62+455308199277777300)
def zhZ : Nat := (((16760847*2^62+4539628424456503296)*2^62+288177823150194896)*2^62+937664410393838400)
def zjI : Nat := (((17163091983*2^62+4611615718335578112)*2^62+274046018381049)*2^62+1122492491288777700)
def zeA : Nat := (((17163091968*2^62+71987293946183679)*2^62+4323501591758677801)*2^62+3646973596195265703)
def zba : Nat := (((16760832*2^62+67043328)*2^62+0)*2^62+0)
def zG : Nat := ((70300024700928*2^62+0)*2^62+0)
def zJ : Nat := ((70300091809791*2^62+4611405368890491648)*2^62+3462145515300326403)
def zdG : Nat := (((17163091968*2^62+72057525318451263)*2^62+4323484257522575386)*2^62+117208051299229800)
def zfT : Nat := (((17163091968*2^62+70300024766400)*2^62+111159228339301)*2^62+455308199277777300)
def zid : Nat := (((16760847*2^62+4539698724481204224)*2^62+228921975193808)*2^62+937664410393838400)
def zjH : Nat := (((17163091968*2^62+67108863)*2^62+4323728862854242808)*2^62+2272032994415839201)
def zjE : Nat := (((17179869183*2^62+4539698724481269696)*2^62+288220746020543735)*2^62+1113476487342683100)
def zgG : Nat := (((17179869183*2^62+4611686018360344512)*2^62+288062811869388391)*2^62+2772421213424089502)
def ziG : Nat := (((16777215*2^62+4611686018427322368)*2^62+288186077548338903)*2^62+3277317434405387102)
def zeu : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4611439211922882079)*2^62+2447845071364683902)
def zjC : Nat := (((17179852815*2^62+4611686018427387840)*2^62+270193965913845)*2^62+3412557493596806102)
def zay : Nat := (((15*2^62+4611686018427322368)*2^62+1650879628801)*2^62+2312605012173264902)
def zcg : Nat := (((16777215*2^62+4611686018427322368)*2^62+287957155573145095)*2^62+2339653024011548702)
def zeD : Nat := (((17163108336*2^62+65535)*2^62+4611455445572565294)*2^62+1361416595860284601)
def zja : Nat := (((17179852815*2^62+4611686018427322431)*2^62+4323697220994690779)*2^62+3295349442297576302)
def zjm : Nat := (((16777215*2^62+4611686018427387840)*2^62+288201760904812517)*2^62+4494477967128158103)
def zbt : Nat := (((16777200*2^62+70300024700928)*2^62+287953303520677892)*2^62+18032007892189200)
def zhM : Nat := (((16760847*2^62+4539628424456503296)*2^62+211312592486592)*2^62+865536378825081600)
def zjq : Nat := (((16777215*2^62+4539698793133637568)*2^62+288219370287519733)*2^62+4566605998696914903)
def ze : Nat := ((63*2^62+4323455642275676160)*2^62+0)
def zau : Nat := (((15*2^62+4611686018360279103)*2^62+4323457293155304961)*2^62+2312605012173264902)
def zbD : Nat := (((16777200*2^62+70300024700991)*2^62+4611411146969192454)*2^62+27048011838283800)
def zfM : Nat := (((17163091968*2^62+65535)*2^62+4323566801504015461)*2^62+455308199277777300)
def zia : Nat := (((16760847*2^62+4539628424456503359)*2^62+4323684564250869968)*2^62+937664410393838400)
def zfS : Nat := (((17163091968*2^62+67108863)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zgU : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323595416750914687)*2^62+572516250577007100)
def zha : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611545143365730175)*2^62+4034661765877333503)
def zhh : Nat := (((16777215*2^62+4539698793066528768)*2^62+140875061657728)*2^62+577024252550054400)
def zip : Nat := (((16777215*2^62+4539698793133572096)*2^62+228921975193808)*2^62+937664410393838400)
def zcT : Nat := ((67043328*2^62+17609382707216)*2^62+72128031568756800)
def zdh : Nat := (((16777200*2^62+70300091744256)*2^62+287973114076223510)*2^62+99176043407040600)
def zK : Nat := ((71987225293750272*2^62+0)*2^62+0)
def zN : Nat := ((71987225360859135*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbL : Nat := (((16777200*2^62+72057525318451200)*2^62+287955504693516294)*2^62+27048011838283800)
def zfV : Nat := (((17163091968*2^62+71987225293815744)*2^62+111159228339301)*2^62+455308199277777300)
def zie : Nat := (((16760847*2^62+4611615649750253568)*2^62+228921975193808)*2^62+937664410393838400)
def zjh : Nat := (((16777200*2^62+67108800)*2^62+288200110025183716)*2^62+2181872954954893201)
def zdU : Nat := (((17163091983*2^62+4611686018427322431)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zaF : Nat := (2201172838402*2^62+9016003946094600)
def zaI : Nat := ((67108863*2^62+4611407570063330050)*2^62+3471161519246421003)
def zaL : Nat := (((15*2^62+4611686018360279040)*2^62+3852052467203)*2^62+2321621016119359502)
def zgn : Nat := (((17163091968*2^62+65472)*2^62+113360401177703)*2^62+464324203223871900)
def ziq : Nat := (((16760847*2^62+4539628424456503296)*2^62+231123148032210)*2^62+946680414339933000)
def zjf : Nat := (((15*2^62+4539628493108936640)*2^62+248457384134625)*2^62+4476445959235968903)
def zhc : Nat := (((17179869168*2^62+72057525318516735)*2^62+4611544317925915775)*2^62+572516250577007100)
def zeo : Nat := (((17179869168*2^62+72057525385494591)*2^62+4611437561043253278)*2^62+135240059191419000)
def zjd : Nat := (((17179869183*2^62+4611685949774954559)*2^62+4611648873635739870)*2^62+1000776438016500600)
def zaj : Nat := (((15*2^62+4611686018360279040)*2^62+550293209600)*2^62+2308097010200217602)
def zbm : Nat := (((16777200*2^62+70300024700928)*2^62+287951102347839490)*2^62+9016003946094600)
def zhn : Nat := (((16760847*2^62+4539628424456503296)*2^62+158484444364944)*2^62+649152284118811200)
def ziJ : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611645296729877466)*2^62+4444889945424637803)
def zh : Nat := ((65472*2^62+0)*2^62+0)
def zav : Nat := (((15*2^62+4611686018360344512)*2^62+1650879628801)*2^62+2312605012173264902)
def zbE : Nat := (((16777200*2^62+70300024766400)*2^62+287955504693516294)*2^62+27048011838283800)
def zdx : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323484257522575386)*2^62+117208051299229800)
def zib : Nat := (((16760847*2^62+4539628424456568768)*2^62+228921975193808)*2^62+937664410393838400)
def zeS : Nat := ((67043328*2^62+70437530828864)*2^62+288512126275027200)
def zfk : Nat := (((16777200*2^62+70300091744256)*2^62+288025942224345158)*2^62+315560138113311000)
def zP : Nat := (1100586419201*2^62+4508001973047300)
def zS : Nat := ((67108863*2^62+4611406469476910849)*2^62+3466653517273373703)
def zbO : Nat := (((16777200*2^62+70300024700928)*2^62+287956605279935495)*2^62+31556013811331100)
def zdJ : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323485358108994587)*2^62+121716053272277100)
def zii : Nat := (((16760847*2^62+4539628424456503296)*2^62+230022561613009)*2^62+942172412366885700)
def zhw : Nat := (((16777200*2^62+67043391)*2^62+4611574308905839002)*2^62+1848280808949393001)
def zaM : Nat := (4402345676804*2^62+18032007892189200)
def zaP : Nat := ((67108863*2^62+4611409771236168452)*2^62+3480177523192515603)
def zaT : Nat := (((15*2^62+4611686018360279040)*2^62+6053225305605)*2^62+2330637020065454102)
def zdY : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323488659868252190)*2^62+135240059191419000)
def ziu : Nat := (((16760847*2^62+4539628424456503296)*2^62+233324320870612)*2^62+955696418286027600)
def zhu : Nat := (((15*2^62+4611615718402621503)*2^62+4323623756851209112)*2^62+4147361815203516003)
def zgA : Nat := (((17179869168*2^62+70300091809728)*2^62+288062261576178791)*2^62+464324203223871900)
def zcn : Nat := (((17163091968*2^62+0)*2^62+0)*2^62+0)
def zcs : Nat := (((17163091968*2^62+67108863)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zcy : Nat := (((17163091983*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zcI : Nat := (((17179869168*2^62+70300024700928)*2^62+287955504693516294)*2^62+27048011838283800)
def ziK : Nat := (((17179852815*2^62+4539628424456503296)*2^62+228921975193808)*2^62+937664410393838400)
def zjW : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4323736291812572415)*2^62+1149540503127061500)
def zaw : Nat := (((15*2^62+4611686018360344575)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zeH : Nat := (((17163108351*2^62+4611686018360344575)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zeK : Nat := (((17179869168*2^62+72057593970884607)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zcO : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323466648139868170)*2^62+45080019730473000)
def zeN : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611474705834901311)*2^62+3746149639602306303)
def zez : Nat := (((17163091968*2^62+65472)*2^62+40721697510437)*2^62+166796073002750100)
def zgL : Nat := (((17163108336*2^62+72057593970884607)*2^62+4611527533983022959)*2^62+3962533734308576703)
def zkr : Nat := (((17179869183*2^62+4611686018360344575)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zjJ : Nat := (((17163091983*2^62+4611615718335643647)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zjj : Nat := (((16777215*2^62+4539698793066594240)*2^62+288201760904812517)*2^62+4494477967128158103)
def zhy : Nat := (((16777215*2^62+4611686018360279103)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zgk : Nat := (((17163091983*2^62+4611686018427387840)*2^62+111709521548901)*2^62+2763405209477994902)
def zaZ : Nat := (((16760832*2^62+0)*2^62+287948901175001088)*2^62+0)
def zW : Nat := (((15*2^62+4539628424389459968)*2^62+0)*2^62+0)
def zZ : Nat := (((15*2^62+4539628424456568831)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbR : Nat := (((16777215*2^62+4539698724414160896)*2^62+287955504693516294)*2^62+27048011838283800)
def zdL : Nat := (((17163091983*2^62+4611615649683210303)*2^62+4323484257522575386)*2^62+117208051299229800)
def zga : Nat := (((17163091983*2^62+4539628424389525440)*2^62+111159228339301)*2^62+455308199277777300)
def zp : Nat := ((67043328*2^62+550293209600)*2^62+2308097010200217602)
def zbG : Nat := (((16777200*2^62+70300091744256)*2^62+287956054986725894)*2^62+2335145022038501402)
def zdB : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323484807815784986)*2^62+2425305061499447402)
def zfO : Nat := (((17163091968*2^62+67108800)*2^62+111709521548901)*2^62+2763405209477994902)
def zaY : Nat := (((16760832*2^62+0)*2^62+0)*2^62+0)
def zbb : Nat := (((16760832*2^62+67108863)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbf : Nat := (((16760847*2^62+4611686018360279040)*2^62+1650879628801)*2^62+2312605012173264902)
def zed : Nat := (((17179852800*2^62+71987225293750335)*2^62+4323484257522575386)*2^62+117208051299229800)
def zgs : Nat := (((17179852800*2^62+65472)*2^62+111159228339301)*2^62+455308199277777300)
def zq : Nat := ((67043328*2^62+287948901175001088)*2^62+0)
def zdC : Nat := (((17163091968*2^62+71987225360793663)*2^62+4611433158697576474)*2^62+117208051299229800)
def zfP : Nat := (((17163091968*2^62+67108800)*2^62+288060060403340389)*2^62+455308199277777300)
def zcR : Nat := (17609382707216*2^62+72128031568756800)
def zcU : Nat := ((67108863*2^62+4611422978273198864)*2^62+3534273546869083203)
def zcY : Nat := (((15*2^62+4611686018360279040)*2^62+19260262336017)*2^62+2384733043742021702)
def zdg : Nat := (((16777200*2^62+70300024700928)*2^62+287973114076223510)*2^62+99176043407040600)
def zgO : Nat := (((17163091968*2^62+65472)*2^62+128768611046517)*2^62+527436230846534100)
def zew : Nat := (((16368*2^62+70368677134272)*2^62+287990448312325925)*2^62+3628941588303076503)
def zex : Nat := (((16383*2^62+4611686018360344512)*2^62+287990448312325925)*2^62+3628941588303076503)
def zad : Nat := (((15*2^62+4611615649683210240)*2^62+0)*2^62+0)
def zaf : Nat := (((15*2^62+4611615649750319103)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zs : Nat := ((67043391*2^62+4323455642275676160)*2^62+0)
def zbH : Nat := (((16777200*2^62+70300091744319)*2^62+4611411146969192454)*2^62+27048011838283800)
def zfQ : Nat := (((17163091968*2^62+67108863)*2^62+4323566801504015461)*2^62+455308199277777300)
def zeQ : Nat := (70437530828864*2^62+288512126275027200)
def zeT : Nat := ((67108863*2^62+4611475806421320512)*2^62+3750657641575353603)
def zeY : Nat := (((15*2^62+4611686018360279040)*2^62+72088410457665)*2^62+2601117138448292102)
def zfj : Nat := (((16777200*2^62+70300024700928)*2^62+288025942224345158)*2^62+315560138113311000)
def zfy : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323554695053404250)*2^62+405720177574257000)
def zcm : Nat := (((16368*2^62+72057593970819135)*2^62+4611416374754683658)*2^62+3507225535030799403)
def zw : Nat := ((67108800*2^62+0)*2^62+0)
def zbI : Nat := (((16777200*2^62+70300091809728)*2^62+287955504693516294)*2^62+27048011838283800)
def zdD : Nat := (((17163091968*2^62+71987225360859135)*2^62+4323484257522575386)*2^62+117208051299229800)
def zbY : Nat := (((16777215*2^62+4611686018360279040)*2^62+7704104934407)*2^62+31556013811331100)
def zgg : Nat := (((17163091983*2^62+4611686018360344512)*2^62+111159228339301)*2^62+455308199277777300)
def zkt : Nat := (((17179869183*2^62+4611686018427322368)*2^62+281199830105855)*2^62+3457637513327279102)
def zca : Nat := (((16777215*2^62+4611686018360279040)*2^62+287956605279935495)*2^62+31556013811331100)
def zbZ : Nat := (((16777215*2^62+4611686018360279040)*2^62+8254398144007)*2^62+2339653024011548702)
def zkw : Nat := (((17179869183*2^62+4611686018427387840)*2^62+280649536896255)*2^62+1149540503127061500)
def zbA : Nat := (((16777200*2^62+70300024700928)*2^62+6603518515206)*2^62+27048011838283800)
def zdt : Nat := (((17163091968*2^62+71987225293750272)*2^62+28615246899226)*2^62+117208051299229800)
def zfI : Nat := (((17163091968*2^62+0)*2^62+111159228339301)*2^62+455308199277777300)
def zhW : Nat := (((16760847*2^62+4539628424389459968)*2^62+228921975193808)*2^62+937664410393838400)
def zka : Nat := (((17179869168*2^62+67043328)*2^62+279548950477054)*2^62+1145032501154014200)
def zku : Nat := (((17179869183*2^62+4611686018427322368)*2^62+288229550711897343)*2^62+1149540503127061500)
def zkv : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4323736291812572415)*2^62+1149540503127061500)
def zdR : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323485358108994587)*2^62+121716053272277100)
def zik : Nat := (((16760847*2^62+4611686018427322368)*2^62+230022561613009)*2^62+942172412366885700)
def zax : Nat := (((15*2^62+4611686018427322368)*2^62+1100586419201)*2^62+4508001973047300)
def zcf : Nat := (((16777215*2^62+4611686018427322368)*2^62+287956605279935495)*2^62+31556013811331100)
def zdT : Nat := (((17163091983*2^62+4611686018427322431)*2^62+4323485358108994587)*2^62+121716053272277100)
def zhj : Nat := (((16777215*2^62+4539698793133572096)*2^62+288090601676473216)*2^62+4039169767850380803)
def zhi : Nat := (((16777215*2^62+4539698793133572096)*2^62+140875061657728)*2^62+577024252550054400)
def za : Nat := 0
def zky : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zkg : Nat := (((17179869168*2^62+70300091809791)*2^62+4611684917840968702)*2^62+4607178016454340603)
def zix : Nat := (((16777200*2^62+70300091744256)*2^62+288184426668710102)*2^62+964712422232122200)
def zjc : Nat := (((17179869168*2^62+67043391)*2^62+4611648873635739870)*2^62+1000776438016500600)
def zek : Nat := (((17179869168*2^62+63)*2^62+4611437561043253278)*2^62+135240059191419000)
def zkj : Nat := (((17179869168*2^62+70300091809791)*2^62+4611685468134178303)*2^62+2303589008227170301)
def zjV : Nat := (((17179852800*2^62+67108863)*2^62+4323735191226153214)*2^62+1145032501154014200)
def zbz : Nat := (((16777200*2^62+67108863)*2^62+4611411972409006854)*2^62+3489193527138610203)
def ziw : Nat := (((16777200*2^62+67043328)*2^62+288184426668710102)*2^62+964712422232122200)
def zjv : Nat := (((17179852800*2^62+67108800)*2^62+268543086285044)*2^62+1099952481423541200)
def zel : Nat := (((17179869168*2^62+70300024700991)*2^62+4611437561043253278)*2^62+135240059191419000)
def zjw : Nat := (((17179852800*2^62+67108800)*2^62+269643672704245)*2^62+1104460483396588500)
def ziy : Nat := (((16777215*2^62+4539628424456503296)*2^62+288184426668710102)*2^62+964712422232122200)
def zgy : Nat := (((17179869168*2^62+65472)*2^62+288062261576178791)*2^62+464324203223871900)
def zby : Nat := (((16777200*2^62+67043328)*2^62+287955504693516294)*2^62+27048011838283800)
def zds : Nat := (((17163091968*2^62+67043391)*2^62+4323484257522575386)*2^62+117208051299229800)
def ziA : Nat := (((16777215*2^62+4539698724481204224)*2^62+288184976961919702)*2^62+3272809432432339802)
def zgV : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323595967044124287)*2^62+2880613260777224702)
def zkd : Nat := (((17179869168*2^62+70300024700928)*2^62+288228450125478142)*2^62+1145032501154014200)
def zhS : Nat := (((15*2^62+4539628424456568831)*2^62+4323685389690684368)*2^62+4399809925694164803)
def zaq : Nat := (((15*2^62+4611615718402686975)*2^62+4323457568301909761)*2^62+3466653517273373703)
def zI : Nat := ((70300024700928*2^62+287948901175001088)*2^62+0)
def zer : Nat := (((17179869168*2^62+72057525385560063)*2^62+4611438386483067678)*2^62+3597385574491745403)
def zaX : Nat := (((16368*2^62+70300024766463)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zab : Nat := (((15*2^62+4539698724481204224)*2^62+287948901175001088)*2^62+0)
def zdP : Nat := (((17163091983*2^62+4611685949774954559)*2^62+4611433158697576474)*2^62+117208051299229800)
def ziD : Nat := (((16777215*2^62+4539698724481269759)*2^62+4611640894384200662)*2^62+4426857937532448603)
def zjG : Nat := (((17163091968*2^62+0)*2^62+272945431961848)*2^62+1117984489315730400)
def zgI : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611518729291669351)*2^62+3926469718524198303)
def zM : Nat := ((71987225293750335*2^62+4323455642275676160)*2^62+0)
def zji : Nat := (((16777215*2^62+4539698793066528768)*2^62+252034289997029)*2^62+1032332451827831700)
def zcp : Nat := (((17163091968*2^62+65472)*2^62+0)*2^62+0)
def zhl : Nat := (((17179869183*2^62+4539698793066594240)*2^62+140875061657728)*2^62+577024252550054400)
def zet : Nat := (((17179869183*2^62+4611685949774954559)*2^62+4611437561043253278)*2^62+135240059191419000)
def zcP : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611416374754683658)*2^62+3507225535030799403)
def zae : Nat := (((15*2^62+4611615649750253631)*2^62+4323455642275676160)*2^62+0)
def zbV : Nat := (((16777215*2^62+4611685949774954559)*2^62+4611411146969192454)*2^62+27048011838283800)
def zdX : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4611435084723810075)*2^62+3583861568572603503)
def zdz : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zeX : Nat := (((15*2^62+4539628424456503296)*2^62+70437530828864)*2^62+288512126275027200)
def zaU : Nat := (((15*2^62+4611686018427387903)*2^62+4611410871822587653)*2^62+3484685525165562903)
def zgF : Nat := (((17179869183*2^62+4539698724481269696)*2^62+288062261576178791)*2^62+464324203223871900)
def zeE : Nat := (((17163108336*2^62+72057593970819072)*2^62+51727561702447)*2^62+211876092733223100)
def zeJ : Nat := (((17179869168*2^62+72057593970819072)*2^62+288000628736703535)*2^62+211876092733223100)
def zdN : Nat := (((17163091983*2^62+4611615649750319103)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zgb : Nat := (((17163091983*2^62+4539628424456568768)*2^62+111159228339301)*2^62+455308199277777300)
def zio : Nat := (((16760847*2^62+4611686018427387903)*2^62+4611635391452104657)*2^62+4404317927667212103)
def zm : Nat := ((65535*2^62+4323456467715490560)*2^62+3462145515300326403)
def zda : Nat := (((15*2^62+4611686018427387903)*2^62+4611424078859618065)*2^62+3538781548842130503)
def zk : Nat := ((65472*2^62+287949726614815488)*2^62+3462145515300326403)
def zfa : Nat := (((15*2^62+4611686018427387903)*2^62+4611476907007739713)*2^62+3755165643548400903)
def zdj : Nat := (((16777215*2^62+4539698724481204224)*2^62+287973114076223510)*2^62+99176043407040600)
def zfm : Nat := (((16777215*2^62+4539698724481204224)*2^62+288025942224345158)*2^62+315560138113311000)
def zam : Nat := (((15*2^62+4539628424456568768)*2^62+1100586419201)*2^62+4508001973047300)
def zjO : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4323732714906710011)*2^62+4593654010535198703)
def zjR : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4323734916079548413)*2^62+4602670014481293303)
def zhT : Nat := (((15*2^62+4611615718402621440)*2^62+230572854822609)*2^62+3250269422567103302)
def ziQ : Nat := (((17163091983*2^62+4611615649750253631)*2^62+4323693368942223576)*2^62+973728426178216800)
def zjt : Nat := (((17163091983*2^62+4539628424456568768)*2^62+265241327027441)*2^62+1086428475504399300)
def zaC : Nat := (((15*2^62+4611686018427387903)*2^62+4323457568301909761)*2^62+3466653517273373703)
def ziR : Nat := (((17163091983*2^62+4611615649750253631)*2^62+4323695570115061978)*2^62+982744430124311400)
def zju : Nat := (((17163091983*2^62+4539628424456568768)*2^62+269643672704245)*2^62+1104460483396588500)
def zjT : Nat := (((17179852815*2^62+4611615718402686975)*2^62+4323730513733871609)*2^62+4584638006589104103)
def zij : Nat := (((16760847*2^62+4611615718402621440)*2^62+230572854822609)*2^62+3250269422567103302)
def zhU : Nat := (((15*2^62+4611686018427322368)*2^62+230572854822609)*2^62+3250269422567103302)
def zgf : Nat := (((17163091983*2^62+4611615718335643584)*2^62+111709521548901)*2^62+2763405209477994902)
def zjL : Nat := (((17163091983*2^62+4611615718402686975)*2^62+4611679414908872697)*2^62+4584638006589104103)
def ziU : Nat := (((17179852815*2^62+4611615649750253631)*2^62+4611644471290063066)*2^62+982744430124311400)
def zbg : Nat := (((16760847*2^62+4611686018360279040)*2^62+287950552054629889)*2^62+2312605012173264902)
def zao : Nat := (((15*2^62+4611615718335578112)*2^62+1100586419201)*2^62+4508001973047300)
def zjS : Nat := (((17179852815*2^62+4611615718402621440)*2^62+274046018381049)*2^62+1122492491288777700)
def zH : Nat := ((70300024700928*2^62+550293209600)*2^62+2308097010200217602)
def zhQ : Nat := (((16777215*2^62+4539698724481204224)*2^62+288166817286002886)*2^62+892584390663365400)
def ziE : Nat := (((16777215*2^62+4611685949774954496)*2^62+288184426668710102)*2^62+964712422232122200)
def zbN : Nat := (((16777200*2^62+72057525385560063)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zbh : Nat := (((16760847*2^62+4611686018427322368)*2^62+1650879628801)*2^62+2312605012173264902)
def zaH : Nat := ((63*2^62+4323457843448514562)*2^62+9016003946094600)
def zhs : Nat := (((16777215*2^62+4539698724481204224)*2^62+288113989137881238)*2^62+676200295957095000)
def ziF : Nat := (((16777215*2^62+4539698724481204224)*2^62+288185527255129303)*2^62+969220424205169500)
def zbQ : Nat := (((16777200*2^62+70300091809791)*2^62+4611413072995426055)*2^62+3493701529111657503)
def zgu : Nat := (((17179852800*2^62+67108800)*2^62+111159228339301)*2^62+455308199277777300)
def zaO : Nat := ((65472*2^62+4402345676804)*2^62+18032007892189200)
def zgD : Nat := (((17179869168*2^62+70300091809791)*2^62+4611518729291669351)*2^62+3926469718524198303)
def zcD : Nat := (((17163091968*2^62+63)*2^62+4323457843448514562)*2^62+9016003946094600)
def ziO : Nat := (((17179869183*2^62+4539698724481204224)*2^62+288184426668710102)*2^62+964712422232122200)
def zcL : Nat := (((17179869168*2^62+70300091809791)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zbT : Nat := (((16777215*2^62+4539698724481269759)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zdO : Nat := (((17163091983*2^62+4611685949707911231)*2^62+4323484257522575386)*2^62+117208051299229800)
def zgc : Nat := (((17163091983*2^62+4539698724414226368)*2^62+111159228339301)*2^62+455308199277777300)
def zde : Nat := (((15*2^62+4611686018360279040)*2^62+21461435174419)*2^62+2393749047688116302)
def zdi : Nat := (((16777200*2^62+70300091809791)*2^62+4611429581791714070)*2^62+3561321558707367003)
def zgQ : Nat := (((17163091968*2^62+65472)*2^62+130969783884919)*2^62+536452234792628700)
def zag : Nat := (((15*2^62+4611685949707911168)*2^62+0)*2^62+0)
def zbW : Nat := (((16777215*2^62+4611685949775020031)*2^62+4611411972409006854)*2^62+3489193527138610203)
def zfc : Nat := (((15*2^62+4611686018360279040)*2^62+76490756134469)*2^62+2619149146340481302)
def zfl : Nat := (((16777200*2^62+70300091809791)*2^62+4611482409939835718)*2^62+3777705653413637403)
def zfA : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323559097399081054)*2^62+423752185466446200)
def zbU : Nat := (((16777215*2^62+4611685949707911168)*2^62+287955504693516294)*2^62+27048011838283800)
def zbs : Nat := (((16760832*2^62+67108800)*2^62+4402345676804)*2^62+18032007892189200)
def zaz : Nat := (((15*2^62+4611686018427322368)*2^62+287950552054629889)*2^62+2312605012173264902)
def zef : Nat := (((17179852800*2^62+71987225360793663)*2^62+4323484257522575386)*2^62+117208051299229800)
def zdH : Nat := (((17163091968*2^62+72057525385494591)*2^62+4323484257522575386)*2^62+117208051299229800)
def ziY : Nat := (((17179852815*2^62+4611685949774954559)*2^62+4323695570115061978)*2^62+982744430124311400)
def zfU : Nat := (((17163091968*2^62+70300091809728)*2^62+111159228339301)*2^62+455308199277777300)
def zjA : Nat := (((17179852815*2^62+4539698724481269696)*2^62+269643672704245)*2^62+1104460483396588500)
def zjP : Nat := (((17163091968*2^62+67108863)*2^62+4323734365786338813)*2^62+2294573004281075701)
def ziP : Nat := (((17163091968*2^62+67043391)*2^62+4323693368942223576)*2^62+973728426178216800)
def zd : Nat := (287949451468210688*2^62+2308097010200217602)
def ziB : Nat := (((16777215*2^62+4539698724481204287)*2^62+4611640068944386262)*2^62+964712422232122200)
def zcc : Nat := (((16777215*2^62+4611686018360279103)*2^62+4611412797848821255)*2^62+2339653024011548702)
def zaG : Nat := (287951102347839490*2^62+9016003946094600)
def zgo : Nat := (((17163091968*2^62+65472)*2^62+288062261576178791)*2^62+464324203223871900)
def zir : Nat := (((16760847*2^62+4539628424456503296)*2^62+288180024323033298)*2^62+946680414339933000)
def zdc : Nat := ((67043328*2^62+287968711730546706)*2^62+81144035514851400)
def zaK : Nat := ((71987225293750272*2^62+2201172838402)*2^62+9016003946094600)
def zje : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4611650524515368671)*2^62+3313381450189765502)
def zit : Nat := (((16777215*2^62+4539698724481204224)*2^62+288180024323033298)*2^62+946680414339933000)
def zbp : Nat := (((16777215*2^62+4611686018360279040)*2^62+287951652641049090)*2^62+2317113014146312202)
def zhr : Nat := (((16777215*2^62+4539698724481204224)*2^62+288109586792204434)*2^62+658168288064905800)
def ziC : Nat := (((16777215*2^62+4539698724481269696)*2^62+288184426668710102)*2^62+964712422232122200)
def zcd : Nat := (((16777215*2^62+4611686018360344512)*2^62+287957155573145095)*2^62+2339653024011548702)
def zec : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323489760454671391)*2^62+139748061164466300)
def zck : Nat := ((71987293946118207*2^62+4323465272406844168)*2^62+3498209531084704803)
def zaR : Nat := (5502932096005*2^62+22540009865236500)
def zht : Nat := ((67043391*2^62+4323623206557999512)*2^62+1839264805003298401)
def zjF : Nat := (((17179869183*2^62+4611686018427387840)*2^62+288221296313753335)*2^62+3421573497542900702)
def zcM : Nat := (((17179869183*2^62+4611686018360279040)*2^62+287957155573145095)*2^62+2339653024011548702)
def zce : Nat := (((16777215*2^62+4611686018360344575)*2^62+4611413072995426055)*2^62+3493701529111657503)
def zgH : Nat := (((17179869183*2^62+4611686018427387840)*2^62+288062811869388391)*2^62+2772421213424089502)
def zdd : Nat := ((67108863*2^62+4611425179446037266)*2^62+3543289550815177803)
def zdk : Nat := (((16777215*2^62+4611686018360279040)*2^62+287974764955852311)*2^62+2411781055580305502)
def zfb : Nat := (74839876505668*2^62+306544134167216400)
def zfn : Nat := (((16777215*2^62+4611686018360279040)*2^62+288027593103973959)*2^62+2628165150286575902)
def zbe : Nat := (((16760847*2^62+4539628424456568831)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbd : Nat := (((16760847*2^62+4539628424389459968)*2^62+0)*2^62+0)
def zeI : Nat := (((17179869168*2^62+70300024766463)*2^62+4611455445572565294)*2^62+1361416595860284601)
def zey : Nat := (((16777215*2^62+4611686018360344512)*2^62+287992649485164327)*2^62+3637957592249171103)
def zbl : Nat := (((16760847*2^62+4611615649750319103)*2^62+4611407570063330050)*2^62+3471161519246421003)
def zjr : Nat := (((16777215*2^62+4611686018427387840)*2^62+288219370287519733)*2^62+4566605998696914903)
def zhN : Nat := (((16760847*2^62+4611686018427322368)*2^62+212963472115393)*2^62+3178141390998346502)
def zim : Nat := (((16760847*2^62+4611686018427322431)*2^62+4323686215130498769)*2^62+3250269422567103302)
def zL : Nat := ((71987225293750272*2^62+550293209600)*2^62+2308097010200217602)
def zfW : Nat := (((17163091968*2^62+71987225293815744)*2^62+111709521548901)*2^62+2763405209477994902)
def zif : Nat := (((16760847*2^62+4611615649750253568)*2^62+229472268403408)*2^62+3245761420594056002)
def zcW : Nat := ((71987225360793600*2^62+18159675916816)*2^62+2380225041768974402)
def zcZ : Nat := (((15*2^62+4611686018427322368)*2^62+19260262336017)*2^62+2384733043742021702)
def zdl : Nat := (((16777215*2^62+4611686018427322368)*2^62+287974764955852311)*2^62+2411781055580305502)
def zhf : Nat := (((17179869183*2^62+4611686018360344575)*2^62+4611544868219125375)*2^62+2880613260777224702)
def zev : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4611439211922882079)*2^62+2447845071364683902)
def zih : Nat := (((16760847*2^62+4611686018427322368)*2^62+229472268403408)*2^62+3245761420594056002)
def zho : Nat := (((16760847*2^62+4611686018427322368)*2^62+159034737574544)*2^62+2957249294319028802)
def zhp : Nat := (((16760847*2^62+4611686018427322368)*2^62+160135323993745)*2^62+2961757296292076102)
def zin : Nat := (((16760847*2^62+4611686018427387840)*2^62+230572854822609)*2^62+3250269422567103302)
def zeZ : Nat := (((15*2^62+4611686018427322368)*2^62+72088410457665)*2^62+2601117138448292102)
def zfo : Nat := (((16777215*2^62+4611686018427322368)*2^62+288027593103973959)*2^62+2628165150286575902)
def zaS : Nat := ((67108863*2^62+4611410871822587653)*2^62+3484685525165562903)
def ziv : Nat := (((16760847*2^62+4611686018427322368)*2^62+234975200499413)*2^62+3268301430459292502)
def zcl : Nat := (((16368*2^62+63)*2^62+4611415824461474058)*2^62+1199128524830581801)
def ziM : Nat := (((17179852815*2^62+4611686018427322368)*2^62+230572854822609)*2^62+3250269422567103302)
def zcN : Nat := (((17163091968*2^62+63)*2^62+4323466648139868170)*2^62+45080019730473000)
def zei : Nat := (((17179852815*2^62+4611686018360279103)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zcV : Nat := ((71987225293750272*2^62+17609382707216)*2^62+72128031568756800)
def zeU : Nat := (71538117248065*2^62+293020128248074500)
def zeh : Nat := (((17179852815*2^62+4611615649683210303)*2^62+4323484257522575386)*2^62+117208051299229800)
def zeB : Nat := (((17163091983*2^62+4611686018360344575)*2^62+4323501591758677801)*2^62+3646973596195265703)
def zaA : Nat := (((15*2^62+4611686018427322431)*2^62+4323457293155304961)*2^62+2312605012173264902)
def zch : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611412797848821255)*2^62+2339653024011548702)
def zaB : Nat := (((15*2^62+4611686018427387840)*2^62+1650879628801)*2^62+2312605012173264902)
def zci : Nat := (((16777215*2^62+4611686018427387840)*2^62+287957155573145095)*2^62+2339653024011548702)
def zeL : Nat := (((17179869183*2^62+4611686018360344575)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zeg : Nat := (((17179852800*2^62+72057525318451263)*2^62+4323484257522575386)*2^62+117208051299229800)
def zac : Nat := (((15*2^62+4539698724481269759)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zr : Nat := ((67043328*2^62+287949451468210688)*2^62+2308097010200217602)
def zgw : Nat := (((17179869168*2^62+70300024766400)*2^62+288060060403340389)*2^62+455308199277777300)
def zfE : Nat := ((67108800*2^62+288060885843154789)*2^62+3917453714578103703)
def zhH : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4323625132584233114)*2^62+694232303849284200)
def zbu : Nat := (((16777200*2^62+70300091744256)*2^62+287953303520677892)*2^62+18032007892189200)
def zbw : Nat := (((16777215*2^62+4611686018360279040)*2^62+287954954400306693)*2^62+2330637020065454102)
def zfD : Nat := ((65472*2^62+111159228339301)*2^62+455308199277777300)
def zhP : Nat := (((16777215*2^62+4539698724481204224)*2^62+288164616113164484)*2^62+883568386717270800)
def zbv : Nat := (((16777200*2^62+70300091809791)*2^62+4611409771236168452)*2^62+3480177523192515603)
def ziI : Nat := (((16777215*2^62+4611686018427322368)*2^62+239927839385818)*2^62+982744430124311400)
def zhO : Nat := (((16777215*2^62+4539698793133572096)*2^62+211312592486592)*2^62+865536378825081600)
def zhx : Nat := (((16777215*2^62+4611686018360279040)*2^62+169490308556954)*2^62+694232303849284200)
def zfF : Nat := (((16777200*2^62+70300024766400)*2^62+288060060403340389)*2^62+455308199277777300)
def zjy : Nat := (((17179852815*2^62+4539628424456568831)*2^62+4323725285948380405)*2^62+1104460483396588500)
def zg : Nat := ((63*2^62+4611404543450677248)*2^62+0)
def zu : Nat := ((67043391*2^62+4611404543450677248)*2^62+0)
def zfR : Nat := (((17163091968*2^62+67108863)*2^62+4611515702679016549)*2^62+455308199277777300)
def zjo : Nat := (((17179869183*2^62+4539698793066594240)*2^62+252034289997029)*2^62+1032332451827831700)
def zhq : Nat := (((16777215*2^62+4539698793133572096)*2^62+158484444364944)*2^62+649152284118811200)
def zgY : Nat := (((17163091968*2^62+71987225360859135)*2^62+4323595416750914687)*2^62+572516250577007100)
def zgP : Nat := (((17163091968*2^62+67108800)*2^62+128768611046517)*2^62+527436230846534100)
def zfz : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323554695053404250)*2^62+405720177574257000)
def zgR : Nat := (((17179869168*2^62+70300091809728)*2^62+288079870958886007)*2^62+536452234792628700)
def zfx : Nat := (((16777200*2^62+70300091744256)*2^62+288043551607052374)*2^62+387688169682067800)
def zeC : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zfw : Nat := ((67043328*2^62+88046913536080)*2^62+360640157843784000)
def zjX : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4611686018427387903)*2^62+4611686018427387903)
def zaE : Nat := (((16368*2^62+70368677068800)*2^62+0)*2^62+0)
def ziX : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4611645296729877466)*2^62+4444889945424637803)
def zbM : Nat := (((16777200*2^62+72057525385494528)*2^62+287955504693516294)*2^62+27048011838283800)
def zfX : Nat := (((17163091968*2^62+71987225360859072)*2^62+111159228339301)*2^62+455308199277777300)
def zjB : Nat := (((17179852815*2^62+4611615649750319040)*2^62+269643672704245)*2^62+1104460483396588500)
def zhL : Nat := (((16760832*2^62+67043328)*2^62+211312592486592)*2^62+865536378825081600)
def zjg : Nat := (((15*2^62+4611686018427387840)*2^62+248457384134625)*2^62+4476445959235968903)
def zcv : Nat := (((17163091968*2^62+0)*2^62+1100586419201)*2^62+4508001973047300)
def zcw : Nat := (((17163091968*2^62+67108863)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zhb : Nat := (((17163091983*2^62+4611686018360344575)*2^62+4323595967044124287)*2^62+2880613260777224702)
def zjY : Nat := (((17179852815*2^62+4611686018427387903)*2^62+4323736842105782015)*2^62+3457637513327279102)
def zdV : Nat := (((17163091983*2^62+4611686018427322431)*2^62+4611434809577205275)*2^62+2429813063472494702)
def zdW : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4323485908402204187)*2^62+2429813063472494702)
def zO : Nat := ((72057525318451200*2^62+0)*2^62+0)
def zB : Nat := ((67108863*2^62+4323456192568885760)*2^62+2308097010200217602)
def zeO : Nat := (((17163108351*2^62+4611686018360344575)*2^62+4611474705834901311)*2^62+3746149639602306303)
def zt : Nat := ((67043391*2^62+4323456192568885760)*2^62+2308097010200217602)
def zgr : Nat := (((17163091968*2^62+67108863)*2^62+4611518729291669351)*2^62+3926469718524198303)
def ziH : Nat := (((16777215*2^62+4611686018427322368)*2^62+237726666547416)*2^62+973728426178216800)
def zis : Nat := (((16760847*2^62+4611686018427322368)*2^62+232774027661011)*2^62+3259285426513197902)
def zgp : Nat := (((17163091968*2^62+67108800)*2^62+113360401177703)*2^62+464324203223871900)
def zjD : Nat := (((17179852815*2^62+4539628424456568768)*2^62+271844845542647)*2^62+1113476487342683100)
def zfC : Nat := (((17179869168*2^62+72057525385494591)*2^62+4611507998574082142)*2^62+423752185466446200)
def zhd : Nat := (((17179869168*2^62+72057525385560063)*2^62+4611544317925915775)*2^62+572516250577007100)
def zkl : Nat := (((17179869183*2^62+4611685949775020031)*2^62+4611685192987573503)*2^62+1149540503127061500)
def zes : Nat := (((17179869183*2^62+4611685949707911231)*2^62+4611437561043253278)*2^62+135240059191419000)
def zep : Nat := (((17179869168*2^62+72057525385494591)*2^62+4611438111336462878)*2^62+2443337069391636602)
def zeM : Nat := (((17163091968*2^62+71987293946183679)*2^62+4323521402314223419)*2^62+3728117631710117103)
def zfB : Nat := (((17179869168*2^62+72057525318451263)*2^62+4611507998574082142)*2^62+423752185466446200)
def zeq : Nat := (((17179869168*2^62+72057525385560063)*2^62+4611437561043253278)*2^62+135240059191419000)
def zeP : Nat := (((17179869168*2^62+72057593970884607)*2^62+4611474705834901311)*2^62+3746149639602306303)
def zah : Nat := (((15*2^62+4611685949775020031)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zbX : Nat := (((16777215*2^62+4611686018360279040)*2^62+287956054986725894)*2^62+2335145022038501402)
def zbq : Nat := (((16777215*2^62+4611686018360279040)*2^62+287952753227468291)*2^62+2321621016119359502)
def zbn : Nat := (((16777200*2^62+70300091744256)*2^62+287951102347839490)*2^62+9016003946094600)
def zdQ : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323484807815784986)*2^62+2425305061499447402)
def zbo : Nat := (((16777200*2^62+70300091809791)*2^62+4611407570063330050)*2^62+3471161519246421003)
def ziV : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4323695570115061978)*2^62+982744430124311400)
def zdy : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611433158697576474)*2^62+117208051299229800)
def zfe : Nat := (((16760832*2^62+65472)*2^62+288019338705829952)*2^62+288512126275027200)
def zy : Nat := ((67108800*2^62+287948901175001088)*2^62+0)
def zdE : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611433158697576474)*2^62+117208051299229800)
def zjz : Nat := (((17179852815*2^62+4539628424456568831)*2^62+4611675012563195893)*2^62+4566605998696914903)
def zbP : Nat := (((16777200*2^62+70300091744256)*2^62+287956605279935495)*2^62+31556013811331100)
def zdK : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323485358108994587)*2^62+121716053272277100)
def ziZ : Nat := (((17179852815*2^62+4611615649750253631)*2^62+4323696670701481179)*2^62+987252432097358700)
def zcu : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zfs : Nat := (((17163091983*2^62+4611615649683210240)*2^62+70437530828864)*2^62+288512126275027200)
def zft : Nat := (((17163091983*2^62+4611615649750319103)*2^62+4611475806421320512)*2^62+3750657641575353603)
def zA : Nat := ((67108863*2^62+4323455642275676160)*2^62+0)
def zhv : Nat := (((16760832*2^62+67043391)*2^62+4323625132584233114)*2^62+694232303849284200)
def zct : Nat := (((17163091968*2^62+71987225293750272)*2^62+0)*2^62+0)
def zgi : Nat := (((17163091983*2^62+4611686018360344575)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zgt : Nat := (((17179852800*2^62+65472)*2^62+288060060403340389)*2^62+455308199277777300)
def zgv : Nat := (((17179852815*2^62+4611686018360344512)*2^62+111709521548901)*2^62+2763405209477994902)
def zgm : Nat := (((17163108351*2^62+4611686018360344512)*2^62+288060885843154789)*2^62+3917453714578103703)
def zgK : Nat := (((17163108336*2^62+65535)*2^62+4611526983689813359)*2^62+1654436724108359101)
def zgM : Nat := (((17163108351*2^62+4611686018360344575)*2^62+4611527533983022959)*2^62+3962533734308576703)
def zeV : Nat := ((67108863*2^62+4611476907007739713)*2^62+3755165643548400903)
def zx : Nat := ((67108800*2^62+550293209600)*2^62+2308097010200217602)
def zea : Nat := (((17163091968*2^62+71987225360793663)*2^62+4323488659868252190)*2^62+135240059191419000)
def zjb : Nat := (((17179852815*2^62+4611615649750253631)*2^62+4323699972460738782)*2^62+1000776438016500600)
def zj : Nat := ((65472*2^62+287948901175001088)*2^62+0)
def zcC : Nat := (((17163091968*2^62+0)*2^62+2201172838402)*2^62+9016003946094600)
def zgE : Nat := (((17179869183*2^62+4539698724414226368)*2^62+288062261576178791)*2^62+464324203223871900)
def zgB : Nat := (((17179869168*2^62+70300091809728)*2^62+288062811869388391)*2^62+2772421213424089502)
def zfd : Nat := (((16760832*2^62+0)*2^62+70437530828864)*2^62+288512126275027200)
def zgC : Nat := (((17179869168*2^62+70300091809791)*2^62+4611517903851854951)*2^62+464324203223871900)
def zgd : Nat := (((17163091983*2^62+4611615649683275712)*2^62+111159228339301)*2^62+455308199277777300)
def zgJ : Nat := (((17163091968*2^62+71987293946183679)*2^62+4323576431635183469)*2^62+3953517730362482103)
def zcE : Nat := (((17163091968*2^62+67108863)*2^62+4611407570063330050)*2^62+3471161519246421003)
def zcF : Nat := (((17163091983*2^62+4611686018360279040)*2^62+3852052467203)*2^62+2321621016119359502)
def zgN : Nat := (((17179869168*2^62+72057593970884607)*2^62+4611527533983022959)*2^62+3962533734308576703)
def zff : Nat := (((16760832*2^62+67108863)*2^62+4611475806421320512)*2^62+3750657641575353603)
def zfg : Nat := (((16760847*2^62+4611686018360279040)*2^62+72088410457665)*2^62+2601117138448292102)
def zcK : Nat := (((17179869168*2^62+70300091744256)*2^62+287955504693516294)*2^62+27048011838283800)
def zgX : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611545143365730175)*2^62+4034661765877333503)
def zbJ : Nat := (((16777200*2^62+70300091809791)*2^62+4611411146969192454)*2^62+27048011838283800)
def zV : Nat := ((72057593970819072*2^62+1650879628801)*2^62+2312605012173264902)
def zaW : Nat := (((16368*2^62+70300024700928)*2^62+287955504693516294)*2^62+27048011838283800)
def zeG : Nat := (((17163108336*2^62+72057594037927935)*2^62+4611457096452194095)*2^62+3674021608033549503)
def zcQ : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323468299019496971)*2^62+2357685031903737902)
def zee : Nat := (((17179852800*2^62+71987225293750335)*2^62+4611433158697576474)*2^62+117208051299229800)
def zbc : Nat := (((16760832*2^62+70300024700928)*2^62+0)*2^62+0)
def zaa : Nat := (((15*2^62+4539698724414160896)*2^62+0)*2^62+0)
def zdb : Nat := (19810555545618*2^62+81144035514851400)
def zkn : Nat := (((17179869183*2^62+4611686018360279040)*2^62+281199830105855)*2^62+3457637513327279102)
def zkp : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4323736291812572415)*2^62+1149540503127061500)
def zkq : Nat := (((17179869183*2^62+4611686018360344512)*2^62+280649536896255)*2^62+1149540503127061500)
def zke : Nat := (((17179869168*2^62+70300091744256)*2^62+288228450125478142)*2^62+1145032501154014200)
def zhk : Nat := (((16777215*2^62+4539698793133637631)*2^62+4611546243952149376)*2^62+4039169767850380803)
def zgj : Nat := (((17163091983*2^62+4611686018427387840)*2^62+111159228339301)*2^62+455308199277777300)
def zgT : Nat := (((17163091968*2^62+71987225293750272)*2^62+139774475238527)*2^62+572516250577007100)
def zhz : Nat := (((16777215*2^62+4611686018427322368)*2^62+169490308556954)*2^62+694232303849284200)
def zhI : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4323625132584233114)*2^62+694232303849284200)
def zE : Nat := ((67108863*2^62+4611404818597282048)*2^62+1154048505100108801)
def zkh : Nat := (((17179869168*2^62+71987225360859135)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zfH : Nat := (((17163091968*2^62+65472)*2^62+110058641920100)*2^62+450800197304730000)
def zkk : Nat := (((17179869183*2^62+4539628424456568831)*2^62+4611684367547759102)*2^62+2299081006254123001)
def zdI : Nat := (((17163091968*2^62+72057525385560063)*2^62+4611433984137390874)*2^62+3579353566599556203)
def zjs : Nat := (((16777215*2^62+4539698793133572096)*2^62+288220746020543735)*2^62+1113476487342683100)
def zdm : Nat := (((16777215*2^62+4611686018427387903)*2^62+4611430682378133271)*2^62+3565829560680414303)
def zfp : Nat := (((16777215*2^62+4611686018427387903)*2^62+4611483510526254919)*2^62+3782213655386684703)
def zhK : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zcB : Nat := (((17163091983*2^62+4611686018427387903)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zen : Nat := (((17179869168*2^62+72057525318516735)*2^62+4611437561043253278)*2^62+135240059191419000)
def ziL : Nat := (((17179852815*2^62+4539628424456568768)*2^62+228921975193808)*2^62+937664410393838400)
def zhm : Nat := (((17179869183*2^62+4539698793133637568)*2^62+140875061657728)*2^62+577024252550054400)
def zcq : Nat := (((17163091968*2^62+67108800)*2^62+0)*2^62+0)
def zfr : Nat := (((17163091968*2^62+65472)*2^62+70437530828864)*2^62+288512126275027200)
def zdp : Nat := (((17163091968*2^62+67108800)*2^62+17609382707216)*2^62+72128031568756800)
def zhe : Nat := (((17179869183*2^62+4611685949775020031)*2^62+4611544317925915775)*2^62+572516250577007100)
def zig : Nat := (((16760847*2^62+4611615649750319103)*2^62+4611634290865685456)*2^62+4399809925694164803)
def zcH : Nat := (((17163091968*2^62+65472)*2^62+4402345676804)*2^62+18032007892189200)
def zcJ : Nat := (((17179869168*2^62+70300024766400)*2^62+287955504693516294)*2^62+27048011838283800)
def ziN : Nat := (((17179869183*2^62+4539698793133637568)*2^62+228921975193808)*2^62+937664410393838400)
def zak : Nat := (((15*2^62+4611686018427387903)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zR : Nat := ((65472*2^62+1100586419201)*2^62+4508001973047300)
def zbi : Nat := (((16760847*2^62+4611686018427387903)*2^62+4611406469476910849)*2^62+3466653517273373703)
def zfZ : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zdq : Nat := (((17163091968*2^62+71987225293750335)*2^62+4323482056349736984)*2^62+108192047353135200)
def zfG : Nat := (((17163091968*2^62+65472)*2^62+106756882662497)*2^62+437276191385588100)
def zhG : Nat := (((17179869183*2^62+4611686018360279103)*2^62+4323622931411394712)*2^62+685216299903189600)
def zgW : Nat := (((17163091968*2^62+71987225293815807)*2^62+4611544317925915775)*2^62+572516250577007100)
def zfu : Nat := (((17179869183*2^62+4611685949775020031)*2^62+4611482409939835718)*2^62+3777705653413637403)
def zdZ : Nat := (((17163091968*2^62+71987225293815807)*2^62+4323488659868252190)*2^62+135240059191419000)
def zeb : Nat := (((17163091968*2^62+71987225360859135)*2^62+4323488659868252190)*2^62+135240059191419000)
def zgq : Nat := (((17163091968*2^62+67108800)*2^62+288062261576178791)*2^62+464324203223871900)
def zbj : Nat := (((16777215*2^62+4611686018360279040)*2^62+0)*2^62+0)
def zgS : Nat := (((17179869183*2^62+4611686018360344512)*2^62+288080421252095607)*2^62+2844549244992846302)
def zfY : Nat := (((17163091968*2^62+71987225360859072)*2^62+111709521548901)*2^62+2763405209477994902)
def zhg : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611544868219125375)*2^62+2880613260777224702)
def zfh : Nat := (((16760847*2^62+4611686018360344512)*2^62+288020989585458753)*2^62+2601117138448292102)
def zkx : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611685743280783103)*2^62+3457637513327279102)
def zgx : Nat := (((17179869168*2^62+70300091809728)*2^62+288060060403340389)*2^62+455308199277777300)
def zfi : Nat := (((16777200*2^62+70300091744256)*2^62+288023741051506756)*2^62+306544134167216400)
def zai : Nat := (((15*2^62+4611686018360279040)*2^62+0)*2^62+0)
def zz : Nat := ((67108800*2^62+287949726614815488)*2^62+3462145515300326403)
def zjl : Nat := (((16777215*2^62+4539698793133637631)*2^62+4611657403180488677)*2^62+4494477967128158103)
def zan : Nat := (((15*2^62+4539698793066528768)*2^62+1650879628801)*2^62+2312605012173264902)
def zjn : Nat := (((16777215*2^62+4539698793133637568)*2^62+288203962077650919)*2^62+4503493971074252703)
def zjp : Nat := (((17179869183*2^62+4539698793133637568)*2^62+288201760904812517)*2^62+4494477967128158103)
def zcA : Nat := (((17163091983*2^62+4611686018360344512)*2^62+1650879628801)*2^62+2312605012173264902)
def zgZ : Nat := (((17163091968*2^62+71987225360859135)*2^62+4611544317925915775)*2^62+572516250577007100)
def zej : Nat := (((17179869168*2^62+72057525318451263)*2^62+4611433158697576474)*2^62+117208051299229800)
def zcr : Nat := (((17163091968*2^62+67108863)*2^62+4323455642275676160)*2^62+0)
def zf : Nat := ((63*2^62+4323456192568885760)*2^62+2308097010200217602)
def zaJ : Nat := ((70300024700928*2^62+2201172838402)*2^62+9016003946094600)
def zcX : Nat := (((15*2^62+4539628424389459968)*2^62+17609382707216)*2^62+72128031568756800)
def zjU : Nat := (((17179869183*2^62+4611686018427387903)*2^62+4611683817254549501)*2^62+4602670014481293303)
def zcz : Nat := (((17163091983*2^62+4611686018360279103)*2^62+4323457293155304961)*2^62+2312605012173264902)
def zcG : Nat := (((17163091968*2^62+0)*2^62+4402345676804)*2^62+18032007892189200)
def zdf : Nat := (((16760832*2^62+0)*2^62+17609382707216)*2^62+72128031568756800)
def zv : Nat := ((67043391*2^62+4611405368890491648)*2^62+3462145515300326403)
def zhB : Nat := (((16777215*2^62+4611686018427387903)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zhC : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611575959785467803)*2^62+4160885821122657903)
def zhD : Nat := (((16777215*2^62+4611686018427322431)*2^62+4611579261544725406)*2^62+4174409827041799803)
def zdn : Nat := ((71987225293750335*2^62+4323484257522575386)*2^62+117208051299229800)
def zhJ : Nat := (((17179869183*2^62+4611686018427322431)*2^62+4611574859199048602)*2^62+4156377819149610603)
def zco : Nat := (((17163091968*2^62+63)*2^62+4323455642275676160)*2^62+0)
def zhE : Nat := (((17163091983*2^62+4611615649750319103)*2^62+4611574033759234202)*2^62+694232303849284200)
def ziW : Nat := (((17179852815*2^62+4611615649750319103)*2^62+4611644471290063066)*2^62+982744430124311400)
def zge : Nat := (((17163091983*2^62+4611615649750319103)*2^62+4611516528118830949)*2^62+3917453714578103703)
def zQ : Nat := (1650879628801*2^62+2312605012173264902)
def zaN : Nat := (287953303520677892*2^62+18032007892189200)
def zhF : Nat := (((17163091983*2^62+4611615718402621503)*2^62+4323625958024047514)*2^62+4156377819149610603)
def zD : Nat := ((67108863*2^62+4611404543450677248)*2^62+0)
def zi : Nat := ((65472*2^62+550293209600)*2^62+2308097010200217602)
def zaQ : Nat := ((70300024700928*2^62+4402345676804)*2^62+18032007892189200)
def zeW : Nat := (((15*2^62+4539628424389459968)*2^62+70437530828864)*2^62+288512126275027200)
def zcx : Nat := (((17163091983*2^62+4611615649750319103)*2^62+4611405368890491648)*2^62+3462145515300326403)
def zT : Nat := ((70300024700928*2^62+1100586419201)*2^62+4508001973047300)
def zl : Nat := ((65535*2^62+4323455642275676160)*2^62+0)
def zU : Nat := ((71987225293750272*2^62+1100586419201)*2^62+4508001973047300)
def zaV : Nat := (6603518515206*2^62+27048011838283800)
def zfv : Nat := (88046913536080*2^62+360640157843784000)
def zX : Nat := (((15*2^62+4539628424389459968)*2^62+550293209600)*2^62+2308097010200217602)
def zcS : Nat := ((63*2^62+4323473251658383376)*2^62+72128031568756800)
def zeR : Nat := ((65472*2^62+70437530828864)*2^62+288512126275027200)
def zbk : Nat := (((16760832*2^62+0)*2^62+2201172838402)*2^62+9016003946094600)
def zfq : Nat := (((17163091968*2^62+0)*2^62+70437530828864)*2^62+288512126275027200)
def zal : Nat := (((15*2^62+4539628424389459968)*2^62+1100586419201)*2^62+4508001973047300)
def zbr : Nat := (((16760832*2^62+0)*2^62+4402345676804)*2^62+18032007892189200)
def zdo : Nat := (((17163091968*2^62+0)*2^62+17609382707216)*2^62+72128031568756800)
def t9 : BT := (.nd (.nd (.nd (.nd (.nd .lf [2,zaD,zem,zhm] .lf) [2,zaD,zeo,zhl] (.nd .lf [2,zaD,zfC,zhl] .lf)) [3,zF,zas,zgw,zhI] (.nd (.nd .lf [3,zF,zas,zgx,zhH] .lf) [3,zak,zhX,zej,zjo] (.nd .lf [3,zaD,zhX,zem,zhl] .lf))) [3,zaD,ziz,zem,zhl] (.nd (.nd (.nd .lf [3,zaD,zhh,zcp,zeo] .lf) [3,zaD,zhh,zcp,zfC] (.nd .lf [3,zaD,zhh,zcp,zet] .lf)) [3,zaD,zhh,zcq,zem] (.nd (.nd .lf [3,zaD,zhi,zcp,zem] .lf) [3,zaD,zdu,zcJ,ziN] .lf))) [3,zaD,ziT,zem,zhl] (.nd (.nd (.nd (.nd .lf [3,zhX,zhh,zcB,zen] .lf) [3,zbB,zhh,zcB,ziV] (.nd .lf [3,zbB,zip,zdx,zcB] .lf)) [3,zbB,zhk,zdu,zgj] (.nd (.nd .lf [3,zbB,zhk,zdA,zgg] .lf) [3,zbB,zdu,zcB,ziN] (.nd .lf [3,zbB,zcB,ziT,zhl] .lf))) [3,zbF,zhk,zdu,zgg] (.nd (.nd (.nd .lf [3,zhh,zcB,ziL,zem] .lf) [3,zhh,zcB,ziT,zcJ] (.nd .lf [3,zip,zdu,zcB,zcJ] .lf)) [4,zo,zaD,zhh,zcp,zem] (.nd (.nd .lf [4,zcT,zF,zas,zem,zhl] .lf) [4,zcT,zaD,zhh,zcp,zem] .lf))))
def t10 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,zy,zbB,zhh,zdu,zgl] .lf) [4,zfE,zF,zas,zgx] (.nd .lf [4,zD,zbB,zhh,zdu,zgh] .lf)) [4,zF,zaj,zhX,zej,zjo] (.nd (.nd .lf [4,zF,zas,zhM,zgw,zhH] .lf) [4,zF,zas,zhX,zgw,zhH] (.nd .lf [4,zF,zas,zhX,zgz,zhG] .lf))) [4,zF,zas,zhX,zem,zhl] (.nd (.nd (.nd .lf [4,zF,zas,zbt,zfJ,zhI] .lf) [4,zF,zas,zbt,zfN,zhH] (.nd .lf [4,zF,zas,zbB,zdA,zhl] .lf)) [4,zF,zas,zbu,zfJ,zhH] (.nd (.nd .lf [4,zF,zas,zfi,zfJ,zhH] .lf) [4,zF,zas,zhh,zcp,zeo] .lf))) [4,zF,zas,zhh,zcp,zfC] (.nd (.nd (.nd (.nd .lf [4,zF,zas,zhh,zcq,zem] .lf) [4,zF,zas,zhx,zdu,zgx] (.nd .lf [4,zF,zas,zhz,zdu,zgw] .lf)) [4,zF,zas,ziT,zgw,zhH] (.nd (.nd .lf [4,zF,zaD,zhX,zgw,zhH] .lf) [4,zF,zhX,zfF,zgh,zhH] (.nd .lf [4,zF,zhX,zfF,zgl,zhH] .lf))) [4,zF,zbt,zgh,zjx,zhH] (.nd (.nd (.nd .lf [4,zF,zbt,zgl,zjx,zhH] .lf) [4,zF,zbB,zhh,zdD,zgh] (.nd .lf [4,zF,zbB,zhj,zdu,zgj] .lf)) [4,zF,ziz,zbj,zfJ,zdu] (.nd (.nd .lf [4,zF,zhh,zdu,zgh,zgA] .lf) [4,zF,zhh,zdu,zgh,zgR] .lf))))
def t8 : BT := .nd t9 [4,zfw,zaD,zhh,zcp,zem] t10
def t12 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,zF,zhh,zdu,zgl,zgA] .lf) [4,zF,zhh,zdu,zgl,zgR] (.nd .lf [4,zF,zhh,zdA,zgh,zgz] .lf)) [4,zF,zhh,zdA,zgh,zhc] (.nd (.nd .lf [4,zF,zhh,zdA,zgl,zgz] .lf) [4,zF,zhh,zcy,zjx,zem] (.nd .lf [4,zF,zhh,zcy,ziT,zgz] .lf))) [4,zF,zhh,zcy,ziT,zhc] (.nd (.nd (.nd .lf [4,zF,zhh,zcy,zjW,zem] .lf) [4,zF,zhh,zcz,zjx,zem] (.nd .lf [4,zF,zhh,zcz,ziT,zgz] .lf)) [4,zF,zhh,zcA,zjx,zem] (.nd (.nd .lf [4,zF,zhh,zcA,ziT,zgz] .lf) [4,zF,zhi,zdu,zgh,zgz] .lf))) [4,zF,zhi,zdu,zgh,zhc] (.nd (.nd (.nd (.nd .lf [4,zF,zhq,zdu,zgh,zgz] .lf) [4,zF,zhj,zgg,ziT,zem] (.nd .lf [4,zY,zaD,zhh,zcp,zem] .lf)) [4,zas,zhh,zcs,zjx,zem] (.nd (.nd .lf [4,zas,zhh,zcs,ziT,zgz] .lf) [4,zas,zhh,zcs,ziT,zhc] (.nd .lf [4,zas,zhh,zcs,zjW,zem] .lf))) [4,zas,zfS,zhE] (.nd (.nd (.nd .lf [4,zax,zbB,zhk,zfJ,zdu] .lf) [4,zak,zhX,zbm,zdu,zjo] (.nd .lf [4,zaD,zhX,zbB,zdu,zhl] .lf)) [4,zaD,zhX,zhh,zcp,zem] (.nd (.nd .lf [4,zaD,zhX,zhh,zcp,zen] .lf) [4,zaD,zhX,zhh,zfr,zem] .lf))))
def t13 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,zaD,zbB,zhh,zcp,zdA] .lf) [4,zaD,zbB,zhh,zcp,zfz] (.nd .lf [4,zaD,zbB,zhh,zcp,ziT] .lf)) [4,zaD,zbB,zhh,zcp,zjd] (.nd (.nd .lf [4,zaD,zbB,zhh,zcH,ziT] .lf) [4,zaD,zbB,zhh,zfJ,zdD] (.nd .lf [4,zaD,zbB,zhh,zcq,zdu] .lf))) [4,zaD,zbB,zhq,zcp,zdu] (.nd (.nd (.nd .lf [4,zaD,zbB,zip,zcp,zdu] .lf) [4,zaD,zbB,zip,zfJ,zdx] (.nd .lf [4,zaD,zbF,zhh,zcp,zdu] .lf)) [4,zaD,zdh,zhh,zcp,zdu] (.nd (.nd .lf [4,zaD,ziz,zhh,zcp,zem] .lf) [4,zaD,zhh,zcp,ziT,zem] .lf))) [4,zaD,zhh,zfJ,zdp,zem] (.nd (.nd (.nd (.nd .lf [4,zaD,zhh,zfJ,zdF,zeo] .lf) [4,zaD,zhh,zfJ,zdF,zfC] (.nd .lf [4,zaD,zhh,zfN,zdF,zem] .lf)) [4,zaD,zcp,zha,zeo] (.nd (.nd .lf [4,zaD,zcq,zha,zem] .lf) [4,zfe,zfS,ziS] .lf)) [4,zfe,zge,ziT] (.nd (.nd (.nd .lf [4,zhX,zhh,zdF,zgl,zhc] .lf) [4,zhX,zha,zcB,zen] (.nd .lf [4,zfg,zfS,ziW] .lf)) [4,zfh,zfS,zja] (.nd (.nd .lf [4,zbB,zhh,zdF,zgl,zjW] .lf) [4,zbB,zgT,zdu,zgj] .lf))))
def t11 : BT := .nd t12 [4,zaD,zhX,zem,zjo,zhK] t13
def t7 : BT := .nd t8 [4,zF,zhh,zdu,zgh,zhd] t11
def t16 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,zbB,zha,zcB,ziV] .lf) [4,ziz,zgU,zfu] (.nd .lf [4,zhh,zdF,zgl,zjx,zem] .lf)) [4,zhh,zdF,zgl,ziT,zgz] (.nd (.nd .lf [4,zha,zcB,ziL,zem] .lf) [4,zha,zcB,ziT,zcJ] (.nd .lf [5,zo,zF,zas,zhh,zcp,zem] .lf))) [5,zo,zar,zbB,zhk,zfJ,zdu] (.nd (.nd (.nd .lf [5,zo,zaD,zbB,zhh,zcp,zdu] .lf) [5,zcT,zaD,zbB,zhh,zcp,zdu] (.nd .lf [5,zeS,zF,zas,zbt,zfJ,zhH] .lf)) [5,zfw,zaD,zbB,zhh,zcp,zdu] (.nd (.nd .lf [5,zfE,zF,zas,zhX,zgw] .lf) [5,zF,zai,zhX,zbt,zfJ,zhH] .lf))) [5,zF,zas,zhX,zbt,zfJ,zhH] (.nd (.nd (.nd (.nd .lf [5,zF,zas,zhX,zhh,zcp,zem] .lf) [5,zF,zas,zhX,zhx,zdu,zgw] (.nd .lf [5,zF,zas,zbt,ziz,zfJ,zhH] .lf)) [5,zF,zas,zbt,ziI,zfJ,zdu] (.nd (.nd .lf [5,zF,zas,zbB,zhh,zcp,ziT] .lf) [5,zF,zas,zbB,zhh,zfJ,zdA] (.nd .lf [5,zF,zas,zbB,zhh,zfN,zdu] .lf))) [5,zF,zas,zbB,zhi,zfJ,zdu] (.nd (.nd (.nd .lf [5,zF,zas,zbB,zhq,zfJ,zdu] .lf) [5,zF,zas,zbB,zhO,zfJ,zdu] (.nd .lf [5,zF,zas,zbB,zip,zfJ,zdu] .lf)) [5,zF,zas,zbB,zip,zfJ,zhH] (.nd (.nd .lf [5,zF,zas,zbB,zip,zdu,zjo] .lf) [5,zF,zas,zbB,zjk,zfN,zhH] .lf))))
def t17 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zF,zas,zbB,zhA,zdA,zjo] .lf) [5,zF,zas,zbF,zhh,zfJ,zdu] (.nd .lf [5,zF,zas,zdh,zhh,zfJ,zdu] .lf)) [5,zF,zas,zfk,zhh,zfJ,zdu] (.nd (.nd .lf [5,zF,zas,zfx,zhh,zfJ,zdu] .lf) [5,zF,zas,zhh,zcn,zjx,zem] (.nd .lf [5,zF,zas,zhh,zcn,ziT,zgz] .lf))) [5,zF,zas,zhh,zcn,ziT,zhc] (.nd (.nd (.nd .lf [5,zF,zas,zhh,zcn,zjW,zem] .lf) [5,zF,zas,zhh,zcp,ziT,zem] (.nd .lf [5,zF,zas,zhh,zfJ,ziT,zem] .lf)) [5,zF,zas,zhh,zdu,zjx,zgz] (.nd (.nd .lf [5,zF,zas,zhA,ziT,zem,zjo] .lf) [5,zF,zas,zcp,zha,zeo] .lf))) [5,zF,zaD,zbB,zip,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [5,zF,zhX,zbB,zhj,zdu,zgg] .lf) [5,zF,zhX,zhh,zdu,zgh,zgz] (.nd .lf [5,zF,zhX,zhh,zdu,zgh,zhc] .lf)) [5,zF,zhX,zhh,zdu,zgl,zgz] (.nd (.nd .lf [5,zF,zhX,zhh,zdu,zgl,zhc] .lf) [5,zF,zbB,zhh,zdu,zgh,zjx] (.nd .lf [5,zF,zbB,zhh,zdu,zgh,zjW] .lf))) [5,zF,zbB,zhh,zdu,zgl,zjx] (.nd (.nd (.nd .lf [5,zF,zbB,zhh,zdu,zgl,zjW] .lf) [5,zF,zbB,zhj,zdu,zgh,zkw] (.nd .lf [5,zF,zbB,zgU,zdD,zgl] .lf)) [5,zF,zbB,zdD,zha,zgh] (.nd (.nd .lf [5,zF,zfF,zgh,zjW] .lf) [5,zF,zbI,zdu,zha,zgh] .lf))))
def t15 : BT := .nd t16 [5,zF,zas,zbB,ziH,zfJ,zdu] t17
def t19 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zF,zcb,zgo,zdA] .lf) [5,zF,zcb,zgp,zem] (.nd .lf [5,zF,zcb,zgq,zdu] .lf)) [5,zF,zcb,zdu,zfY] (.nd (.nd .lf [5,zF,zdu,zha,zgh,zgA] .lf) [5,zF,zdu,zha,zgk,zgA] (.nd .lf [5,zF,zdu,zha,zgl,zgA] .lf))) [5,zF,zgU,zdF,zgh,zhd] (.nd (.nd (.nd .lf [5,zF,zgU,zcy,zeo] .lf) [5,zF,zdA,zha,zgh,zgz] (.nd .lf [5,zF,zgY,zcy,zem] .lf)) [5,zF,zha,zcy,zjx,zem] (.nd (.nd .lf [5,zF,zha,zcy,ziT,zgz] .lf) [5,zF,zdG,zgh,zgA] .lf))) [5,zF,zhF,zgh,zjW] (.nd (.nd (.nd (.nd .lf [5,zS,zbB,zdS,zgk] .lf) [5,zS,zbB,zgh,zdU] (.nd .lf [5,zS,zbF,zdS,zgh] .lf)) [5,zaI,zas,zfS,zdu,zgA] (.nd (.nd .lf [5,zaI,zcb,zfJ,zdU] .lf) [5,zaI,zcg,zfJ,zdS] (.nd .lf [5,zeT,zas,zgt,ziT] .lf))) [5,zJ,zdu,zgh,zgA] (.nd (.nd (.nd .lf [5,zM,zaD,zhX,zbB,zhh,zcp] .lf) [5,zas,zfe,zfS,ziT] (.nd .lf [5,zas,zhX,zhh,zfS,zdF,zhc] .lf)) [5,zas,zbB,zhh,zfS,zdF,zjW] (.nd (.nd .lf [5,zas,zbB,zji,zfS,zgY] .lf) [5,zas,zbB,zhx,zgY,zdF] .lf))))
def t20 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zas,zbB,zfS,zeb] .lf) [5,zas,zbB,zfS,zgY,zdF] (.nd .lf [5,zas,zbB,zfS,zdE] .lf)) [5,zas,zbB,zfS,zdF,zgZ] (.nd (.nd .lf [5,zas,zbF,zfS,zdZ] .lf) [5,zas,zbF,zfS,zgU,zdF] (.nd .lf [5,zas,zbF,zfS,zgY,zdF] .lf))) [5,zas,zdh,zfS,zgU,zdF] (.nd (.nd (.nd .lf [5,zas,zfk,zfS,zgU,zdF] .lf) [5,zas,zbo,zdu,zgA] (.nd .lf [5,zas,zbK,zgn,zeo] .lf)) [5,zas,zbK,zgp,zem] (.nd (.nd .lf [5,zas,zbK,zdY,zgA] .lf) [5,zas,zbK,zea,zgz] .lf))) [5,zas,zcs,zgU,zgA] (.nd (.nd (.nd (.nd .lf [5,zas,zcs,zgU,zeo] .lf) [5,zas,zcs,zgY,zgz] (.nd .lf [5,zas,zcs,zgY,zem] .lf)) [5,zas,zcs,zha,zjx,zem] (.nd (.nd .lf [5,zas,zcs,zha,ziT,zgz] .lf) [5,zas,zfR,zdF,zem] .lf)) [5,zas,zfS,zgU,zdF,zgA] (.nd (.nd (.nd .lf [5,zas,zfS,zgU,zdF,zeo] .lf) [5,zas,zfS,zgU,zdF,zhd] (.nd .lf [5,zas,zfS,zgY,zdF,zjK] .lf)) [5,zas,zfS,zgY,zdF,zgz] (.nd (.nd .lf [5,zas,zfS,zgY,zdF,zem] .lf) [5,zas,zfS,zdE,zgz] .lf))))
def t18 : BT := .nd t19 [5,zas,zbB,zcr,zfS,zgU] t20
def t14 : BT := .nd t15 [5,zF,zcb,zgn,zeo] t18
def t6 : BT := .nd t7 [4,zbB,zdE,zha,zgl] t14
def t24 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zas,zfS,zdF,zhd] .lf) [5,zaw,zfJ,zdF,zem] (.nd .lf [5,zax,zbB,zfJ,zgT,zdu] .lf)) [5,zay,zbB,zfS,zgY,zdF] (.nd (.nd .lf [5,zay,zbF,zfS,zgU,zdF] .lf) [5,zak,zhX,zbB,zhh,zfJ,zdu] (.nd .lf [5,zaD,zaE,zhX,zbB,zcp,zdu] .lf))) [5,zaD,zhX,zbB,zhh,zcp,zdu] (.nd (.nd (.nd .lf [5,zaD,zhX,zbB,zhh,zfr,zdu] .lf) [5,zaD,zhX,zbB,zhh,zfH,zdu] (.nd .lf [5,zaD,zhX,zbB,zhh,zfJ,zdx] .lf)) [5,zaD,zhX,zhh,zcp,zem] (.nd (.nd .lf [5,zaD,zhX,zhh,zfJ,zdF,zem] .lf) [5,zaD,zhX,zcp,zha,zem] .lf))) [5,zaD,zbB,zhh,zcp,ziT] (.nd (.nd (.nd (.nd .lf [5,zaD,zbB,zhh,zfJ,zdF,ziT] .lf) [5,zaD,zbB,zip,zfJ,zdu,zdF] (.nd .lf [5,zaD,zbB,zcp,zha,ziT] .lf)) [5,zaD,zbB,zfJ,zdD,zha] (.nd (.nd .lf [5,zaD,zbB,zfJ,zdT] .lf) [5,zaD,zbB,zfK,zdU] (.nd .lf [5,zaD,zbB,zfO,zdS] .lf))) [5,zaD,zbB,zfS,zdD] (.nd (.nd (.nd .lf [5,zaD,zbB,zfS,zgY,zdF] .lf) [5,zaD,zbF,zfS,zgU,zdF] (.nd .lf [5,zaD,zbI,zfS,zdu] .lf)) [5,zaD,zbK,zfJ,zdP] (.nd (.nd .lf [5,zaD,zji,zfJ,zeo] .lf) [5,zaD,zbV,zfJ,zdF] .lf))))
def t25 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zaD,zcf,zfJ,zdu] .lf) [5,zaD,zcg,zfK,zdu] (.nd .lf [5,zaD,zhA,zdF,zeo] .lf)) [5,zaD,zcp,zfJ,zdF,zeo] (.nd (.nd .lf [5,zaD,zfJ,zdz,zem] .lf) [5,zaD,zfJ,zdF,zeo] (.nd .lf [5,zaD,zfJ,zdF,zfC] .lf))) [5,zaD,zfJ,zdF,zhd] (.nd (.nd (.nd .lf [5,zaD,zfJ,zdF,zet] .lf) [5,zaD,zfJ,zdF,zhe] (.nd .lf [5,zaD,zfJ,zdN,zet] .lf)) [5,zaD,zfN,zdF,zem] (.nd (.nd .lf [5,zaD,zfN,zdF,zhc] .lf) [5,zaD,zfN,zdF,zeo] .lf))) [5,zhX,zbB,zhh,zgU,zdF,zgl] (.nd (.nd (.nd (.nd .lf [5,zhX,zbB,zgU,zcx] .lf) [5,zhX,zbB,zgU,zft] (.nd .lf [5,zhX,zdF,zha,zgl,zhc] .lf)) [5,zio,zfS,zja,zgG] (.nd (.nd .lf [5,zbB,zfJ,zdD,zdF,zgl] .lf) [5,zbB,zfS,zdD,zgh] (.nd .lf [5,zbB,zfS,zgY,zdF,zgh] .lf))) [5,zbB,zfS,zgY,zdF,zgl] (.nd (.nd (.nd .lf [5,zbB,zfS,zgY,zdF,zkb] .lf) [5,zbB,zgY,zdF,zgl] (.nd .lf [5,zbB,zdF,zha,zgl,zjW] .lf)) [5,zbF,zfS,zgU,zdF,zgh] (.nd (.nd .lf [5,zbF,zfS,zgU,zdF,zkb] .lf) [5,zbF,zgU,zdF,zgl] .lf))))
def t23 : BT := .nd t24 [5,zaD,zcb,zfO,zdu] t25
def t27 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zbK,ziz,zgU,zfs] .lf) [5,zbK,ziz,zdQ,zgh] (.nd .lf [5,zbK,zcb,zfJ,zdB] .lf)) [5,zbK,zcb,zfO,zdu] (.nd (.nd .lf [5,zbK,zcf,zfJ,zdu] .lf) [5,zbK,zcg,zfJ,zdv] (.nd .lf [5,zbK,zcg,zfK,zdu] .lf))) [5,zbK,zfJ,zdu,zke] (.nd (.nd (.nd .lf [5,zbQ,ziz,zdS,zgh] .lf) [5,ziz,zbT,zjm,zfJ] (.nd .lf [5,ziz,zbT,zdr,zfJ] .lf)) [5,ziz,zbT,zdu,zfV] (.nd (.nd .lf [5,ziz,zjk,zbW,zfJ] .lf) [5,ziz,zbW,zhA,zdu] .lf))) [5,ziz,zbW,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [5,ziz,zgU,zdF,zgI] .lf) [5,ziz,zgU,zgl,zer] (.nd .lf [5,ziz,zgU,zer,zgI] .lf)) [5,zjs,zcj,zfJ,zdu] (.nd (.nd .lf [5,zcb,zfJ,zcE,zja] .lf) [5,zcb,zcs,zgU,zjE] (.nd .lf [5,zfJ,zdF,zgl,zeo] .lf))) [5,zfJ,zdF,zka,zem] (.nd (.nd (.nd .lf [5,zfN,zdF,zgl,zem] .lf) [5,zfS,zdu,zdF,zgl,zgA] (.nd .lf [5,zfS,zdA,zdF,zgl,zgz] .lf)) [5,zdF,zha,zgl,zjx,zem] (.nd (.nd .lf [5,zdF,zha,zgl,ziT,zgz] .lf) [5,zdF,zgl,zjx,zhc] .lf))))
def t28 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,zdF,zgl,zjW,zhc] .lf) [6,zh,zaD,zhX,zbB,zhh,zfS,zdu] (.nd .lf [6,zk,zaD,zbB,zfJ,zdu] .lf)) [6,zm,zas,zbK,zfJ,zdu] (.nd (.nd .lf [6,zm,zaD,zbB,zfJ,zdu] .lf) [6,zn,zas,zbF,zfJ,zdu] (.nd .lf [6,zn,zas,zfJ,zdF,zem] .lf))) [6,zn,zas,zfS,zdu,zgz] (.nd (.nd (.nd .lf [6,zn,zay,zbB,zfJ,zdu] .lf) [6,zn,zaD,zbB,zjk,zfJ] (.nd .lf [6,zn,zaD,zbB,zhA,zdu] .lf)) [6,zn,zaD,zbB,zez,zdu] (.nd (.nd .lf [6,zn,zaD,zbB,zfJ,zcO] .lf) [6,zn,zaD,zbB,zfJ,zdu] .lf))) [6,zn,zaD,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [6,zn,zaD,zfJ,zdu,zgz] .lf) [6,zn,zaD,zfJ,zdu,zem] (.nd .lf [6,zn,zbB,zcj,zfJ,zdu] .lf)) [6,zn,zbB,zfJ,zdu,zgl] (.nd (.nd .lf [6,zn,zbB,zfJ,zdu,zjZ] .lf) [6,zo,zF,zar,zbB,zhj,zfJ,zdu] .lf)) [6,zo,zF,zas,zbB,zhh,zcp,zdu] (.nd (.nd (.nd .lf [6,zo,zas,zbB,zfS,zgU,zdF] .lf) [6,zo,zaD,zfJ,zdF,zem] (.nd .lf [6,zp,zaD,zbB,zfJ,zdS] .lf)) [6,zp,zaD,zcb,zfJ,zdu] (.nd (.nd .lf [6,zp,zbK,zcb,zfJ,zdu] .lf) [6,zcT,zF,zas,zbB,zhh,zcp,zdu] .lf))))
def t26 : BT := .nd t27 [5,zdF,zgl,zjW,zgz] t28
def t22 : BT := .nd t23 [5,zix,zbK,zdr,zfJ] t26
def t31 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zcT,zaD,zfJ,zdF,zem] .lf) [6,zeS,zF,zas,zbB,zhh,zfJ,zdu] (.nd .lf [6,zeS,zas,zbB,zfS,zgU,zdF] .lf)) [6,zfw,zF,zas,zbB,zhh,zcp,zdu] (.nd (.nd .lf [6,zdc,zF,zcb,zfJ,zdu] .lf) [6,zht,zF,ziz,zfJ,zdu] (.nd .lf [6,zu,zas,zfJ,zdF,zem] .lf))) [6,zw,zaD,zbB,zfJ,zdu,zha] (.nd (.nd (.nd .lf [6,zw,zaD,zbB,zfS,zdu] .lf) [6,zw,zbB,zfS,zdu,zgh] (.nd .lf [6,zy,zas,zbB,zfS,zdu] .lf)) [6,zy,zas,zfS,zdu,zgz] (.nd (.nd .lf [6,zfE,zF,zas,zhX,zbt,zfJ] .lf) [6,zA,zF,zbB,zdu,zgU,zgh] .lf))) [6,zB,zas,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zC,zhR,zap,zfJ,zdu] .lf) [6,zC,zhR,zas,zjk,zfJ] (.nd .lf [6,zC,zhR,zas,zhA,zdu] .lf)) [6,zC,zhR,zas,zfJ,zdu] (.nd (.nd .lf [6,zC,zhR,zas,zfJ,ziR] .lf) [6,zC,zhR,zas,zfJ,zdS] (.nd .lf [6,zC,zhR,zas,zdu,zju] .lf))) [6,zC,zhR,zaC,zfJ,zdu] (.nd (.nd (.nd .lf [6,zC,zhR,zaD,zfJ,zdu] .lf) [6,zC,zhR,zfJ,zdu,zgh] (.nd .lf [6,zC,zhR,zfJ,zdu,zkb] .lf)) [6,zC,zhT,zas,zfJ,zdu] (.nd (.nd .lf [6,zC,zas,zbB,zfJ,zdA] .lf) [6,zC,zas,zbB,zfN,zdu] .lf))))
def t32 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zC,zas,zfJ,zdu,zjt] .lf) [6,zC,zas,zfJ,zdu,ziQ] (.nd .lf [6,zC,zas,zfJ,zdu,zeK] .lf)) [6,zC,zhX,zbf,zfJ,zdu] (.nd (.nd .lf [6,zC,zil,zcb,zfJ,zdu] .lf) [6,zC,ziz,zcb,zfJ,zdu] (.nd .lf [6,zF,zcW,zcb,zfJ,zdu] .lf))) [6,zF,zck,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zhR,zaq,zfJ,zdu] .lf) [6,zF,zhR,zas,zfJ,zdw] (.nd .lf [6,zF,zhR,zas,zfL,zdu] .lf)) [6,zF,zhR,zaC,zfJ,zdu] (.nd (.nd .lf [6,zF,zap,zbB,zfJ,zdA] .lf) [6,zF,zap,zbB,zfN,zdu] .lf))) [6,zF,zap,zbF,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zhT,zcb,zfJ,zdu] .lf) [6,zF,zhu,zdu,zgh,zjx] (.nd .lf [6,zF,zaj,zhX,zbm,zji,zfJ,zdu] .lf)) [6,zF,zaj,zbB,zfJ,zdA] (.nd (.nd .lf [6,zF,zaj,zbB,zfN,zdu] .lf) [6,zF,zaj,zbF,zhA,zdu] (.nd .lf [6,zF,zaj,zbF,zfJ,zdu] .lf))) [6,zF,zar,zhX,zbt,zhA,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zar,zhX,zbB,zhj,zfJ,zdu] .lf) [6,zF,zar,zbB,zfJ,zdA] (.nd .lf [6,zF,zar,zbB,zfN,zdu] .lf)) [6,zF,zar,zbF,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zaE,zhX,zbB,zfJ,zdu] .lf) [6,zF,zas,zfd,zfL,ziT] .lf))))
def t30 : BT := .nd t31 [6,zC,zas,zbF,zfJ,zdu] t32
def t34 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zhX,zbt,zhx,zfJ,zdu] .lf) [6,zF,zas,zhX,zbt,zfJ,zhH] (.nd .lf [6,zF,zas,zhX,zbB,zhh,zcp,zdu] .lf)) [6,zF,zas,zhX,zbB,zhh,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zhX,zbB,zjk,zfJ,zhH] .lf) [6,zF,zas,zhX,zbB,zhA,zdu,zjo] (.nd .lf [6,zF,zas,zhX,zhh,zcp,zem] .lf))) [6,zF,zas,zhX,zhh,zfJ,zdu,zem] (.nd (.nd (.nd .lf [6,zF,zas,zhX,zhh,zfJ,zdu,zhc] .lf) [6,zF,zas,zhX,zhh,zfS,zdu,zgz] (.nd .lf [6,zF,zas,zhX,zjk,zfS,zgw] .lf)) [6,zF,zas,zhX,zcp,zha,zem] (.nd (.nd .lf [6,zF,zas,zhX,zfS,zdu,zgw] .lf) [6,zF,zas,zbx,zfJ,zdA] .lf))) [6,zF,zas,zbx,zfN,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zby,zfJ,zdu] .lf) [6,zF,zas,zbm,zhA,zdA] (.nd .lf [6,zF,zas,zbm,zfJ,zdA] .lf)) [6,zF,zas,zbm,zfN,zdu] (.nd (.nd .lf [6,zF,zas,zbt,zjk,zfN] .lf) [6,zF,zas,zbt,zfJ,zdA] (.nd .lf [6,zF,zas,zbt,zfN,zdu] .lf))) [6,zF,zas,zbB,ziz,zhh,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zas,zbB,zhh,zfJ,zdu,ziT] .lf) [6,zF,zas,zbB,zhh,zfJ,zdu,zjW] (.nd .lf [6,zF,zas,zbB,zhh,zfJ,zdF,ziT] .lf)) [6,zF,zas,zbB,zhh,zfS,zdu,zjx] (.nd (.nd .lf [6,zF,zas,zbB,zjj,zfJ] .lf) [6,zF,zas,zbB,zhj,zfJ,zdu,zks] .lf))))
def t35 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbB,zjq,zfN] .lf) [6,zF,zas,zbB,zhy,zdu] (.nd .lf [6,zF,zas,zbB,zhA,zdA] .lf)) [6,zF,zas,zbB,zhA,zdC] (.nd (.nd .lf [6,zF,zas,zbB,zhA,zdU] .lf) [6,zF,zas,zbB,ziJ,zdA] (.nd .lf [6,zF,zas,zbB,zdr,zfN] .lf))) [6,zF,zas,zbB,zcp,zha,ziT] (.nd (.nd (.nd .lf [6,zF,zas,zbB,zez,zdA] .lf) [6,zF,zas,zbB,zfJ,zds] (.nd .lf [6,zF,zas,zbB,zfJ,zdu,zeC] .lf)) [6,zF,zas,zbB,zfJ,zdu,zgX] (.nd (.nd .lf [6,zF,zas,zbB,zfJ,zdA] .lf) [6,zF,zas,zbB,zfJ,zdA,zha] .lf))) [6,zF,zas,zbB,zfJ,zdB] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfJ,zdK] .lf) [6,zF,zas,zbB,zfJ,zea] (.nd .lf [6,zF,zas,zbB,zfJ,zdC] .lf)) [6,zF,zas,zbB,zfJ,zdD] (.nd (.nd .lf [6,zF,zas,zbB,zfJ,zgY,zdF] .lf) [6,zF,zas,zbB,zfJ,zdE] .lf)) [6,zF,zas,zbB,zfJ,zdH] (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfJ,zdM] .lf) [6,zF,zas,zbB,zfJ,zdU] (.nd .lf [6,zF,zas,zbB,zfJ,zdV] .lf)) [6,zF,zas,zbB,zfJ,zdW] (.nd (.nd .lf [6,zF,zas,zbB,zfL,zdA] .lf) [6,zF,zas,zbB,zfM,zdA] .lf))))
def t33 : BT := .nd t34 [6,zF,zas,zbB,zjk,zfN] t35
def t29 : BT := .nd t30 [6,zF,zas,zfe,zfJ,ziT] t33
def t21 : BT := .nd t22 [6,zcT,zas,zbB,zfS,zgU,zdF] t29
def t5 : BT := .nd t6 [5,zas,zfS,zdF,zgC] t21
def t40 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfN,zdu] .lf) [6,zF,zas,zbB,zfN,zdu,zha] (.nd .lf [6,zF,zas,zbB,zfN,zdJ] .lf)) [6,zF,zas,zbB,zfN,zdY] (.nd (.nd .lf [6,zF,zas,zbB,zfN,zdw] .lf) [6,zF,zas,zbB,zfN,zdx] (.nd .lf [6,zF,zas,zbB,zfN,zgU,zdF] .lf))) [6,zF,zas,zbB,zfN,zdA] (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfN,zdA,zha] .lf) [6,zF,zas,zbB,zfN,zgY,zdF] (.nd .lf [6,zF,zas,zbB,zfN,zdG] .lf)) [6,zF,zas,zbB,zfN,zdL] (.nd (.nd .lf [6,zF,zas,zbB,zfN,zdS] .lf) [6,zF,zas,zbB,zfN,zdU] .lf))) [6,zF,zas,zbB,zfO,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfO,zdS] .lf) [6,zF,zas,zbB,zgp,zdu] (.nd .lf [6,zF,zas,zbB,zfP,zdu] .lf)) [6,zF,zas,zbB,zfP,zdS] (.nd (.nd .lf [6,zF,zas,zbB,zfQ,zdu] .lf) [6,zF,zas,zbB,zfR,zdu] (.nd .lf [6,zF,zas,zbB,zfS,zdu,zgY] .lf))) [6,zF,zas,zbB,zfS,zgU,zdA] (.nd (.nd (.nd .lf [6,zF,zas,zbB,zfS,zdA,zgY] .lf) [6,zF,zas,zbB,zfT,zdA] (.nd .lf [6,zF,zas,zbB,zfU,zdu] .lf)) [6,zF,zas,zbB,zdu,zfX] (.nd (.nd .lf [6,zF,zas,zbB,zfV,zdA] .lf) [6,zF,zas,zbO,zfJ,zdA] .lf))))
def t41 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zdg,zfJ,zdA] .lf) [6,zF,zas,zdg,zfN,zdu] (.nd .lf [6,zF,zas,zfj,zfJ,zdA] .lf)) [6,zF,zas,zfj,zfN,zdu] (.nd (.nd .lf [6,zF,zas,zbD,zfJ,zdA] .lf) [6,zF,zas,zbD,zfN,zdu] (.nd .lf [6,zF,zas,zbE,zfJ,zdA] .lf))) [6,zF,zas,zbE,zfN,zdu] (.nd (.nd (.nd .lf [6,zF,zas,zfF,zfJ,ziT] .lf) [6,zF,zas,zbn,zhA,zdu] (.nd .lf [6,zF,zas,zbn,zfJ,zdu] .lf)) [6,zF,zas,zbu,zjk,zfJ] (.nd (.nd .lf [6,zF,zas,zbu,zfJ,zdu] .lf) [6,zF,zas,zbF,zjk,zhA] .lf))) [6,zF,zas,zbF,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbF,zjk,zfN] .lf) [6,zF,zas,zbF,zjq,zfJ] (.nd .lf [6,zF,zas,zbF,zhA,zdu] .lf)) [6,zF,zas,zbF,zhA,zdA] (.nd (.nd .lf [6,zF,zas,zbF,zhA,zdS] .lf) [6,zF,zas,zbF,ziJ,zdu] (.nd .lf [6,zF,zas,zbF,zdr,zfJ] .lf))) [6,zF,zas,zbF,zez,zdu] (.nd (.nd (.nd .lf [6,zF,zas,zbF,zfJ,zcO] .lf) [6,zF,zas,zbF,zfJ,zdu] (.nd .lf [6,zF,zas,zbF,zfJ,zdu,zha] .lf)) [6,zF,zas,zbF,zfJ,zdJ] (.nd (.nd .lf [6,zF,zas,zbF,zfJ,zdY] .lf) [6,zF,zas,zbF,zfJ,zdw] .lf))))
def t39 : BT := .nd t40 [6,zF,zas,zbO,zfN,zdu] t41
def t43 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbF,zfJ,zgU,zdF] .lf) [6,zF,zas,zbF,zfJ,zdA] (.nd .lf [6,zF,zas,zbF,zfJ,zdG] .lf)) [6,zF,zas,zbF,zfJ,zdL] (.nd (.nd .lf [6,zF,zas,zbF,zfJ,zdS] .lf) [6,zF,zas,zbF,zfJ,zdU] (.nd .lf [6,zF,zas,zbF,zgn,zdu] .lf))) [6,zF,zas,zbF,zfL,zdu] (.nd (.nd (.nd .lf [6,zF,zas,zbF,zfM,zdu] .lf) [6,zF,zas,zbF,zfN,zdu] (.nd .lf [6,zF,zas,zbF,zfN,zdA] .lf)) [6,zF,zas,zbF,zfN,zdS] (.nd (.nd .lf [6,zF,zas,zbF,zfS,zdu,zgU] .lf) [6,zF,zas,zbF,zfT,zdu] .lf))) [6,zF,zas,zbF,zdu,zfV] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbG,zjk,zfJ] .lf) [6,zF,zas,zbG,zfJ,zdu] (.nd .lf [6,zF,zas,zbG,zfJ,zdS] .lf)) [6,zF,zas,zbP,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zdh,zjk,zfJ] .lf) [6,zF,zas,zdh,zhA,zdu] (.nd .lf [6,zF,zas,zdh,zfJ,zdu] .lf))) [6,zF,zas,zdh,zfJ,zdu,zha] (.nd (.nd (.nd .lf [6,zF,zas,zdh,zfJ,zgU,zdF] .lf) [6,zF,zas,zdh,zfJ,zdA] (.nd .lf [6,zF,zas,zdh,zfJ,zdS] .lf)) [6,zF,zas,zfk,zjk,zfJ] (.nd (.nd .lf [6,zF,zas,zfk,zhA,zdu] .lf) [6,zF,zas,zfk,zfJ,zdu] .lf))))
def t44 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfk,zfS,zdu,zgU] .lf) [6,zF,zas,zfx,zfJ,zdu] (.nd .lf [6,zF,zas,zbH,zhA,zdu] .lf)) [6,zF,zas,zbH,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zbI,zjk,zfJ] .lf) [6,zF,zas,zbI,zfJ,zdu] (.nd .lf [6,zF,zas,zbI,zfJ,zdS] .lf))) [6,zF,zas,zbJ,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zas,zbL,zfJ,zdA] .lf) [6,zF,zas,zbL,zfN,zdu] (.nd .lf [6,zF,zas,zbM,zfJ,zdu] .lf)) [6,zF,zas,zbR,zfJ,zdA] (.nd (.nd .lf [6,zF,zas,zbR,zfN,zdu] .lf) [6,zF,zas,zbS,zjk,zfJ] .lf))) [6,zF,zas,zbS,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zbS,zfJ,zdS] .lf) [6,zF,zas,zdj,zfJ,zdu] (.nd .lf [6,zF,zas,zfm,zfJ,zdu] .lf)) [6,zF,zas,zhr,zdu,zgz] (.nd (.nd .lf [6,zF,zas,zhP,zfJ,zem] .lf) [6,zF,zas,ziz,zfJ,ziR] .lf)) [6,zF,zas,ziz,zgQ,zem] (.nd (.nd (.nd .lf [6,zF,zas,ziz,zdu,zju] .lf) [6,zF,zas,ziz,zfA,zgz] (.nd .lf [6,zF,zas,ziD,zgU,zjx,zem] .lf)) [6,zF,zas,ziD,zgU,ziT,zgz] (.nd (.nd .lf [6,zF,zas,zjk,zcb,zfN] .lf) [6,zF,zas,zjk,zcg,zfJ] .lf))))
def t42 : BT := .nd t43 [6,zF,zas,zfk,zfJ,zdu,zha] t44
def t38 : BT := .nd t39 [6,zF,zas,zbF,zfJ,zdx] t42
def t47 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zjk,zfJ,zeo] .lf) [6,zF,zas,zjk,zfN,zgz] (.nd .lf [6,zF,zas,zjk,zfN,zem] .lf)) [6,zF,zas,zcb,zhA,zdA] (.nd (.nd .lf [6,zF,zas,zcb,zfJ,zdA] .lf) [6,zF,zas,zcb,zfJ,zdD] (.nd .lf [6,zF,zas,zcb,zfJ,zdM] .lf))) [6,zF,zas,zcb,zfJ,zdU] (.nd (.nd (.nd .lf [6,zF,zas,zcb,zfN,zdu] .lf) [6,zF,zas,zcb,zfN,zdA] (.nd .lf [6,zF,zas,zcb,zfN,zdS] .lf)) [6,zF,zas,zcb,zfQ,zdu] (.nd (.nd .lf [6,zF,zas,zcg,zhA,zdu] .lf) [6,zF,zas,zcg,zfJ,zdu] .lf))) [6,zF,zas,zcg,zfJ,zdA] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zcg,zfJ,zdS] .lf) [6,zF,zas,zcg,zfJ,zdU] (.nd .lf [6,zF,zas,zcg,zfN,zdu] .lf)) [6,zF,zas,zdl,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zfo,zfJ,zdu] .lf) [6,zF,zas,zch,zfJ,zdu] (.nd .lf [6,zF,zas,zhA,zdu,zgA] .lf))) [6,zF,zas,zhA,zdu,zeo] (.nd (.nd (.nd .lf [6,zF,zas,zhA,zdA,zjK] .lf) [6,zF,zas,zhA,zdA,zgz] (.nd .lf [6,zF,zas,zhA,zdA,zem] .lf)) [6,zF,zas,zci,zfJ,zdu] (.nd (.nd .lf [6,zF,zas,zfJ,zdu,zha,zeo] .lf) [6,zF,zas,zfJ,zdu,zjJ] .lf))))
def t48 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdu,zgA] .lf) [6,zF,zas,zfJ,zdu,zgB] (.nd .lf [6,zF,zas,zfJ,zdu,zgR] .lf)) [6,zF,zas,zfJ,zdu,zgC] (.nd (.nd .lf [6,zF,zas,zfJ,zdu,zeo] .lf) [6,zF,zas,zfJ,zdu,zep] (.nd .lf [6,zF,zas,zfJ,zdu,zfC] .lf))) [6,zF,zas,zfJ,zdu,zeq] (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdu,zhd] .lf) [6,zF,zas,zfJ,zdu,zgF] (.nd .lf [6,zF,zas,zfJ,zdu,zet] .lf)) [6,zF,zas,zfJ,zdu,zev] (.nd (.nd .lf [6,zF,zas,zfJ,zdu,zgH] .lf) [6,zF,zas,zfJ,zdu,zhg] .lf))) [6,zF,zas,zfJ,zdw,zeK] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdA,zha,zem] .lf) [6,zF,zas,zfJ,zdA,zjK] (.nd .lf [6,zF,zas,zfJ,zdA,zjN] .lf)) [6,zF,zas,zfJ,zdA,zjQ] (.nd (.nd .lf [6,zF,zas,zfJ,zdA,zcI] .lf) [6,zF,zas,zfJ,zdA,zgz] (.nd .lf [6,zF,zas,zfJ,zdA,zgA] .lf))) [6,zF,zas,zfJ,zdA,zem] (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdA,zhc] .lf) [6,zF,zas,zfJ,zdA,zeo] (.nd .lf [6,zF,zas,zfJ,zdA,zhd] .lf)) [6,zF,zas,zfJ,zdA,zeu] (.nd (.nd .lf [6,zF,zas,zfJ,zdA,zgG] .lf) [6,zF,zas,zfJ,zdA,zev] .lf))))
def t46 : BT := .nd t47 [6,zF,zas,zfJ,zdu,zcK] t48
def t50 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdB,zem] .lf) [6,zF,zas,zfJ,zfz,zem] (.nd .lf [6,zF,zas,zfJ,zdC,zgz] .lf)) [6,zF,zas,zfJ,zdC,zem] (.nd (.nd .lf [6,zF,zas,zfJ,zdD,zgz] .lf) [6,zF,zas,zfJ,zdD,zem] (.nd .lf [6,zF,zas,zfJ,zdF,zeo] .lf))) [6,zF,zas,zfJ,zha,ziT,zem] (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zeM,zem] .lf) [6,zF,zas,zfJ,zdM,zjK] (.nd .lf [6,zF,zas,zfJ,zdM,zem] .lf)) [6,zF,zas,zfJ,ziR,zem] (.nd (.nd .lf [6,zF,zas,zfJ,zjK,zdU] .lf) [6,zF,zas,zfJ,zdS,zgA] .lf))) [6,zF,zas,zfJ,zdS,zeo] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfJ,zdS,zev] .lf) [6,zF,zas,zfJ,zdU,zgz] (.nd .lf [6,zF,zas,zfJ,zdU,zem] .lf)) [6,zF,zas,zfJ,zdU,zeo] (.nd (.nd .lf [6,zF,zas,zfJ,zdU,zeu] .lf) [6,zF,zas,zfJ,zdU,zev] (.nd .lf [6,zF,zas,zfL,zdu,zeK] .lf))) [6,zF,zas,zfN,zdu,zjK] (.nd (.nd (.nd .lf [6,zF,zas,zfN,zdu,zjN] .lf) [6,zF,zas,zfN,zdu,zjQ] (.nd .lf [6,zF,zas,zfN,zdu,zcI] .lf)) [6,zF,zas,zfN,zdu,zgz] (.nd (.nd .lf [6,zF,zas,zfN,zdu,zgA] .lf) [6,zF,zas,zfN,zdu,zem] .lf))))
def t51 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfN,zdu,zeo] .lf) [6,zF,zas,zfN,zdu,zhd] (.nd .lf [6,zF,zas,zfN,zdu,zeu] .lf)) [6,zF,zas,zfN,zdu,zgG] (.nd (.nd .lf [6,zF,zas,zfN,zdu,zgH] .lf) [6,zF,zas,zfN,zdA,zjK] (.nd .lf [6,zF,zas,zfN,zdA,zgz] .lf))) [6,zF,zas,zfN,zdA,zgA] (.nd (.nd (.nd .lf [6,zF,zas,zfN,zdA,zem] .lf) [6,zF,zas,zfN,zdA,zeo] (.nd .lf [6,zF,zas,zfN,zdF,zem] .lf)) [6,zF,zas,zfN,zjK,zdS] (.nd (.nd .lf [6,zF,zas,zfN,zdS,zgz] .lf) [6,zF,zas,zfN,zdS,zem] .lf))) [6,zF,zas,zfN,zdS,zeu] (.nd (.nd (.nd (.nd .lf [6,zF,zas,zfO,zdu,zgz] .lf) [6,zF,zas,zfO,zdu,zem] (.nd .lf [6,zF,zas,zgP,zdu,zgz] .lf)) [6,zF,zas,zfP,zdu,zgz] (.nd (.nd .lf [6,zF,zas,zfP,zdu,zem] .lf) [6,zF,zas,zfQ,zdu,zjK] .lf)) [6,zF,zas,zfQ,zdu,zgz] (.nd (.nd (.nd .lf [6,zF,zas,zfQ,zdu,zem] .lf) [6,zF,zas,zfS,zdu,zgA] (.nd .lf [6,zF,zas,zfS,zdA,zgz] .lf)) [6,zF,zas,zgr,zdu,zjx,zgz] (.nd (.nd .lf [6,zF,zas,zdu,zha,zjx,zgz] .lf) [6,zF,zas,zdu,zgJ,zgz] .lf))))
def t49 : BT := .nd t50 [6,zF,zas,zfN,zdu,zhc] t51
def t45 : BT := .nd t46 [6,zF,zas,zfJ,zdB,zgz] t49
def t37 : BT := .nd t38 [6,zF,zas,zjk,zfJ,zgA] t45
def t55 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zas,zdu,zju,zgz] .lf) [6,zF,zas,zgs,ziT,zem] (.nd .lf [6,zF,zas,zed,zjx,zgz] .lf)) [6,zF,zas,zjx,ziT,zcI] (.nd (.nd .lf [6,zF,zaT,zbB,zfJ,zdA] .lf) [6,zF,zeY,zbB,zfJ,zdA] (.nd .lf [6,zF,zeY,zbB,zfN,zdu] .lf))) [6,zF,zeY,zbF,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zat,zbB,zfJ,zdA] .lf) [6,zF,zat,zbB,zfN,zdu] (.nd .lf [6,zF,zau,zbB,zfN,zdu] .lf)) [6,zF,zau,zbF,zfJ,zdu] (.nd (.nd .lf [6,zF,zav,zbB,zfJ,zdA] .lf) [6,zF,zav,zbF,zfJ,zdu] .lf))) [6,zF,zaw,zbB,zez,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zaw,zbB,zfJ,zcO] .lf) [6,zF,zaw,zbB,zfJ,zdu] (.nd .lf [6,zF,zay,zbB,zjk,zfN] .lf)) [6,zF,zay,zbB,zhA,zdA] (.nd (.nd .lf [6,zF,zay,zbB,zhA,zdS] .lf) [6,zF,zay,zbB,zfJ,zdA] (.nd .lf [6,zF,zay,zbB,zfJ,zdS] .lf))) [6,zF,zay,zbB,zfN,zdu] (.nd (.nd (.nd .lf [6,zF,zay,zbB,zfN,zdA] .lf) [6,zF,zay,zbB,zfN,zdS] (.nd .lf [6,zF,zay,zbB,zfN,zdU] .lf)) [6,zF,zay,zbF,zjk,zfJ] (.nd (.nd .lf [6,zF,zay,zbF,zhA,zdu] .lf) [6,zF,zay,zbF,zfJ,zdu] .lf))))
def t56 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zay,zbF,zfJ,zdS] .lf) [6,zF,zay,zbF,zfJ,zdU] (.nd .lf [6,zF,zay,zbF,zfN,zdu] .lf)) [6,zF,zay,zjk,zcb,zfJ] (.nd (.nd .lf [6,zF,zay,zcb,zhA,zdu] .lf) [6,zF,zay,zcb,zfJ,zdu] (.nd .lf [6,zF,zay,zcb,zfJ,zdA] .lf))) [6,zF,zay,zcb,zfJ,zdS] (.nd (.nd (.nd .lf [6,zF,zay,zcb,zfJ,zdU] .lf) [6,zF,zay,zcb,zfN,zdu] (.nd .lf [6,zF,zay,zcg,zfJ,zdA] .lf)) [6,zF,zay,zcg,zfJ,zdS] (.nd (.nd .lf [6,zF,zay,zcg,zfN,zdu] .lf) [6,zF,zay,zfJ,zdu,zgA] .lf))) [6,zF,zay,zfJ,zdu,zeo] (.nd (.nd (.nd (.nd .lf [6,zF,zay,zfJ,zdu,zeu] .lf) [6,zF,zay,zfJ,zdu,zgG] (.nd .lf [6,zF,zay,zfJ,zdA,zjK] .lf)) [6,zF,zay,zfJ,zdA,zgz] (.nd (.nd .lf [6,zF,zay,zfJ,zdA,zem] .lf) [6,zF,zay,zfJ,zdA,zeo] (.nd .lf [6,zF,zay,zfJ,zjK,zdS] .lf))) [6,zF,zay,zfJ,zdS,zgz] (.nd (.nd (.nd .lf [6,zF,zay,zfJ,zdS,zem] .lf) [6,zF,zay,zfJ,zdS,zeu] (.nd .lf [6,zF,zay,zfN,zdu,zjK] .lf)) [6,zF,zay,zfN,zdu,zgz] (.nd (.nd .lf [6,zF,zay,zfN,zdu,zgA] .lf) [6,zF,zay,zfN,zdu,zem] .lf))))
def t54 : BT := .nd t55 [6,zF,zay,zbF,zfJ,zdA] t56
def t58 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zeZ,zbB,zfJ,zdS] .lf) [6,zF,zeZ,zcb,zfJ,zdu] (.nd .lf [6,zF,zhU,zcb,zfJ,zdu] .lf)) [6,zF,zaz,zbB,zfJ,zdS] (.nd (.nd .lf [6,zF,zaA,zcb,zfJ,zdu] .lf) [6,zF,zaB,zbB,zfJ,zdS] (.nd .lf [6,zF,zaB,zcb,zfJ,zdu] .lf))) [6,zF,zjg,zhX,zfJ,zdS] (.nd (.nd (.nd .lf [6,zF,zaD,zhX,zbB,zhh,zfJ,zdu] .lf) [6,zF,zaD,zbB,zjk,zfN] (.nd .lf [6,zF,zaD,zbB,zhA,zdA] .lf)) [6,zF,zaD,zbB,zfJ,zdA] (.nd (.nd .lf [6,zF,zaD,zbB,zfJ,zdM] .lf) [6,zF,zaD,zbB,zfN,zdu] .lf))) [6,zF,zaD,zbB,zfN,zdA] (.nd (.nd (.nd (.nd .lf [6,zF,zaD,zbF,zjk,zfJ] .lf) [6,zF,zaD,zbF,zhA,zdu] (.nd .lf [6,zF,zaD,zbF,zfJ,zdu] .lf)) [6,zF,zaD,zbF,zfJ,zdA] (.nd (.nd .lf [6,zF,zaD,zbF,zfN,zdu] .lf) [6,zF,zaD,zdh,zfJ,zdu] (.nd .lf [6,zF,zaD,zfk,zfJ,zdu] .lf))) [6,zF,zaD,zbS,zjk,zfJ] (.nd (.nd (.nd .lf [6,zF,zaD,zbS,zfJ,zdu] .lf) [6,zF,zaD,zfJ,zdu,zgA] (.nd .lf [6,zF,zaD,zfJ,zdu,zeo] .lf)) [6,zF,zaD,zfJ,zdu,zgF] (.nd (.nd .lf [6,zF,zaD,zfJ,zdu,zet] .lf) [6,zF,zaD,zfJ,zdA,zgz] .lf))))
def t59 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zaD,zfJ,zha,ziT,zem] .lf) [6,zF,zaD,zfJ,zdM,zjK] (.nd .lf [6,zF,zaD,zfJ,zdM,zem] .lf)) [6,zF,zaD,zfN,zdu,zgz] (.nd (.nd .lf [6,zF,zaD,zfN,zdu,zem] .lf) [6,zF,zaD,zdu,zha,zjx,zgz] (.nd .lf [6,zF,zcl,zcb,zfJ,zdu] .lf))) [6,zF,zew,zil,zcb,zfJ] (.nd (.nd (.nd .lf [6,zF,zcm,zdu,zgh,zgz] .lf) [6,zF,zex,zhX,zbB,zfJ] (.nd .lf [6,zF,zex,zhX,zbB,zjx] .lf)) [6,zF,zex,zil,zbB,zfJ] (.nd (.nd .lf [6,zF,zex,zbB,zfJ,zdu] .lf) [6,zF,zex,zbB,zfJ,zdS] .lf))) [6,zF,zex,zfJ,zdu,zem] (.nd (.nd (.nd (.nd .lf [6,zF,zhL,zbB,zjm,zfJ] .lf) [6,zF,zhV,zbx,zdr,zfJ] (.nd .lf [6,zF,zhV,zbB,zhA,zdr] .lf)) [6,zF,zhV,zbB,zjm,zfJ] (.nd (.nd .lf [6,zF,zhV,zbB,zdr,zfJ] .lf) [6,zF,zhV,zbB,zdr,zjw] .lf)) [6,zF,zhV,zbB,zfJ,ziS] (.nd (.nd (.nd .lf [6,zF,zhV,zbB,zdu,zfV] .lf) [6,zF,zhV,zdr,zfJ,zjK] (.nd .lf [6,zF,zhV,zdr,zfJ,zel] .lf)) [6,zF,zhV,zdr,zfJ,zgz] (.nd (.nd .lf [6,zF,zhV,zdr,zfJ,zem] .lf) [6,zF,zhV,zfJ,zdu,zek] .lf))))
def t57 : BT := .nd t58 [6,zF,zaD,zfJ,zdA,zem] t59
def t53 : BT := .nd t54 [6,zF,zcZ,zcb,zfJ,zdu] t57
def t62 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zhv,zbB,zfJ,zdu] .lf) [6,zF,zhX,zbf,zfJ,zdw] (.nd .lf [6,zF,zhX,zbf,zfL,zdu] .lf)) [6,zF,zhX,zbg,zfJ,zdS] (.nd (.nd .lf [6,zF,zhX,zbx,zfJ,ziS] .lf) [6,zF,zhX,zbB,zhh,zfJ,zdu,zgl] (.nd .lf [6,zF,zhX,zbB,zhA,ziS] .lf))) [6,zF,zhX,zbB,zdr,zjw] (.nd (.nd (.nd .lf [6,zF,zhX,zbB,zfJ,ziS] .lf) [6,zF,zhX,zbB,zdu,zgU,zgg] (.nd .lf [6,zF,zhX,zbB,zdv,zgU,zgh] .lf)) [6,zF,zhX,zbB,zdx,zgU,zgl] (.nd (.nd .lf [6,zF,zhX,zbB,zdx,zha,zgh] .lf) [6,zF,zhX,zbB,zgU,zfs] .lf))) [6,zF,zhX,zbB,zdQ,zgh] (.nd (.nd (.nd (.nd .lf [6,zF,zhX,zbB,ziS,zjx] .lf) [6,zF,zhX,zbR,zjm,zfJ] (.nd .lf [6,zF,zhX,zbR,zdr,zfJ] .lf)) [6,zF,zhX,zbR,zdu,zfV] (.nd (.nd .lf [6,zF,zhX,zbp,zdu,zgh] .lf) [6,zF,zhX,zbp,zdu,zgz] (.nd .lf [6,zF,zhX,zbw,zfJ,zdS] .lf))) [6,zF,zhX,zbw,zfJ,zem] (.nd (.nd (.nd .lf [6,zF,zhX,zcb,zgn,zdS] .lf) [6,zF,zhX,zcb,zgn,zem] (.nd .lf [6,zF,zhX,zcb,zgo,zdu] .lf)) [6,zF,zhX,zcb,zdu,zfW] (.nd (.nd .lf [6,zF,zhX,zcb,zec,zgz] .lf) [6,zF,zhX,zfJ,zjK,ziS] .lf))))
def t63 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zhX,zfJ,ziS,zgz] .lf) [6,zF,zhX,zjP,zdu,zgh] (.nd .lf [6,zF,zhX,zjP,zdu,zgz] .lf)) [6,zF,zhX,zgr,zdu,zgh,zgz] (.nd (.nd .lf [6,zF,zhX,zdu,zgV,zgh,zgz] .lf) [6,zF,zhX,zdu,zha,zgh,zgz] (.nd .lf [6,zF,zhX,zdu,zha,zgh,zhc] .lf))) [6,zF,zhX,zdu,zha,zgl,zgz] (.nd (.nd (.nd .lf [6,zF,zhX,zdu,zgd,zgz] .lf) [6,zF,zhX,zdu,zgf,zgz] (.nd .lf [6,zF,zhX,zdu,zgh,zgt] .lf)) [6,zF,zhX,zdu,zgh,zgy] (.nd (.nd .lf [6,zF,zhX,zgU,zdF,zgh,zhc] .lf) [6,zF,zhX,zgU,zcy,zem] .lf))) [6,zF,zhX,zdG,zgh,zgz] (.nd (.nd (.nd (.nd .lf [6,zF,zhZ,zbf,zfJ,zdu] .lf) [6,zF,zhZ,zbg,zfJ,zdu] (.nd .lf [6,zF,zir,zcb,zfJ,zdu] .lf)) [6,zF,zic,zbB,zfJ,ziS] (.nd (.nd .lf [6,zF,zif,zcb,zfJ,zdu] .lf) [6,zF,zij,zcb,zfJ,zdu] (.nd .lf [6,zF,zbf,zbB,zfJ,zdA] .lf))) [6,zF,zbf,zbB,zfN,zdu] (.nd (.nd (.nd .lf [6,zF,zbf,zbF,zfJ,zdu] .lf) [6,zF,zbf,ziz,zfJ,ziT] (.nd .lf [6,zF,zbf,ziz,zfJ,zja] .lf)) [6,zF,zbf,ziz,zdu,zjx] (.nd (.nd .lf [6,zF,zbf,ziG,zfJ,ziT] .lf) [6,zF,zbf,zfJ,ziT,zem] .lf))))
def t61 : BT := .nd t62 [6,zF,zhX,zfJ,zdS,zek] t63
def t65 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zfg,zbB,zfJ,ziT] .lf) [6,zF,zbg,zil,zfJ,zdu] (.nd .lf [6,zF,zbh,zbB,zfJ,zdS] .lf)) [6,zF,zbh,zbF,zfJ,zdu] (.nd (.nd .lf [6,zF,zbh,zcb,zfJ,zdu] .lf) [6,zF,zho,zbB,zdu,zgh] (.nd .lf [6,zF,zho,zcb,zhA,zdu] .lf))) [6,zF,zho,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,zhp,zcb,zhA,zdu] .lf) [6,zF,zhp,zcb,zfJ,zdu] (.nd .lf [6,zF,zhN,zbB,zfJ,zdS] .lf)) [6,zF,zhN,zjk,zcb,zfJ] (.nd (.nd .lf [6,zF,zhN,zcb,zfJ,zdu] .lf) [6,zF,zih,zcb,zhA,zdu] .lf))) [6,zF,zih,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zil,zjh,zcb,zfJ] .lf) [6,zF,zil,zbB,zfJ,zcQ] (.nd .lf [6,zF,zil,zbB,zfJ,ziS] .lf)) [6,zF,zil,zbB,zgO,zdS] (.nd (.nd .lf [6,zF,zil,zbB,zdu,zjw] .lf) [6,zF,zil,zbR,zdu,zjx] (.nd .lf [6,zF,zil,zjk,zbw,zfJ] .lf))) [6,zF,zil,zjk,zcb,zhA] (.nd (.nd (.nd .lf [6,zF,zil,zjk,zcb,zfJ] .lf) [6,zF,zil,zjk,zfJ,zgG] (.nd .lf [6,zF,zil,zjq,zcb,zfJ] .lf)) [6,zF,zil,zbp,zhA,zdu] (.nd (.nd .lf [6,zF,zil,zbp,zfJ,zdu] .lf) [6,zF,zil,zbq,zhA,zdu] .lf))))
def t66 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zil,zbw,zfJ,zdu] .lf) [6,zF,zil,zbX,zhA,zdu] (.nd .lf [6,zF,zil,zbX,zfJ,zdu] .lf)) [6,zF,zil,zcb,zhA,zdu] (.nd (.nd .lf [6,zF,zil,zcb,zhA,zdS] .lf) [6,zF,zil,zcb,zhA,ziT] (.nd .lf [6,zF,zil,zcb,zhA,zja] .lf))) [6,zF,zil,zcb,ziJ,zdu] (.nd (.nd (.nd .lf [6,zF,zil,zcb,zjm,zfJ] .lf) [6,zF,zil,zcb,zjr,zfJ] (.nd .lf [6,zF,zil,zcb,zcN,zfJ] .lf)) [6,zF,zil,zcb,zdr,zfJ] (.nd (.nd .lf [6,zF,zil,zcb,zez,zdu] .lf) [6,zF,zil,zcb,zfJ,zcO] .lf))) [6,zF,zil,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zil,zcb,zfJ,zdv] .lf) [6,zF,zil,zcb,zfJ,zdJ] (.nd .lf [6,zF,zil,zcb,zfJ,zdY] .lf)) [6,zF,zil,zcb,zfJ,zfy] (.nd (.nd .lf [6,zF,zil,zcb,zfJ,zdw] .lf) [6,zF,zil,zcb,zfJ,zdx] .lf)) [6,zF,zil,zcb,zfJ,zdA] (.nd (.nd (.nd .lf [6,zF,zil,zcb,zfJ,zdG] .lf) [6,zF,zil,zcb,zfJ,zdL] (.nd .lf [6,zF,zil,zcb,zfJ,zdS] .lf)) [6,zF,zil,zcb,zfJ,zed] (.nd (.nd .lf [6,zF,zil,zcb,zfJ,zeg] .lf) [6,zF,zil,zcb,zfJ,zeh] .lf))))
def t64 : BT := .nd t65 [6,zF,zil,zbq,zfJ,zdu] t66
def t60 : BT := .nd t61 [6,zF,zbf,zfJ,zja,zem] t64
def t52 : BT := .nd t53 [6,zF,zhV,zfJ,zdu,zel] t60
def t36 : BT := .nd t37 [6,zF,zas,zdu,zgb,zgz] t52
def t4 : BT := .nd t5 [6,zF,zas,zbB,zfN,zcO] t36
def t72 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zil,zcb,zfJ,ziY] .lf) [6,zF,zil,zcb,zfJ,zei] (.nd .lf [6,zF,zil,zcb,zfJ,zja] .lf)) [6,zF,zil,zcb,zfK,zdu] (.nd (.nd .lf [6,zF,zil,zcb,zgn,zdu] .lf) [6,zF,zil,zcb,zgO,zdu] (.nd .lf [6,zF,zil,zcb,zfL,zdu] .lf))) [6,zF,zil,zcb,zfM,zdu] (.nd (.nd (.nd .lf [6,zF,zil,zcb,zfN,zdu] .lf) [6,zF,zil,zcb,zdu,zfV] (.nd .lf [6,zF,zil,zcb,zjx,ziT] .lf)) [6,zF,zil,zfn,zfJ,zdu] (.nd (.nd .lf [6,zF,zil,zcc,zfJ,zdu] .lf) [6,zF,zil,zcd,zfJ,zdu] .lf))) [6,zF,zil,zhA,zdu,zgG] (.nd (.nd (.nd (.nd .lf [6,zF,zil,zfJ,zjH,zdu] .lf) [6,zF,zil,zfJ,zjH,zdS] (.nd .lf [6,zF,zil,zfJ,zjH,ziT] .lf)) [6,zF,zil,zfJ,zjH,zja] (.nd (.nd .lf [6,zF,zil,zfJ,zdu,zcM] .lf) [6,zF,zil,zfJ,zdu,zgG] (.nd .lf [6,zF,zil,zfJ,zdS,zgG] .lf))) [6,zF,zil,zfJ,ziT,zgG] (.nd (.nd (.nd .lf [6,zF,zil,zfJ,zja,zgG] .lf) [6,zF,zil,zfS,zdu,zgG] (.nd .lf [6,zF,ziv,zcb,zfJ,zdu] .lf)) [6,zF,ziv,zfJ,zdu,zgG] (.nd (.nd .lf [6,zF,zim,zcb,zfJ,zdu] .lf) [6,zF,zim,zcc,zfJ,zdu] .lf))))
def t73 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zin,zcd,zfJ,zdu] .lf) [6,zF,zin,zfJ,zdu,zgG] (.nd .lf [6,zF,zio,zcb,zfJ,zja] .lf)) [6,zF,zbx,zfJ,zdu,ziS] (.nd (.nd .lf [6,zF,ziw,zbB,zdr,zfJ] .lf) [6,zF,ziw,zcb,zfJ,zdu] (.nd .lf [6,zF,zhw,zdu,zjx,zgz] .lf))) [6,zF,zbB,zhj,zdu,zgh,zjW,zkm] (.nd (.nd (.nd .lf [6,zF,zbB,zjk,zcb,zfN] .lf) [6,zF,zbB,zjk,zfN,zgh] (.nd .lf [6,zF,zbB,zcb,zhA,zdA] .lf)) [6,zF,zbB,zcb,zfJ,zdA] (.nd (.nd .lf [6,zF,zbB,zcb,zfJ,zdD] .lf) [6,zF,zbB,zcb,zfJ,zdM] .lf))) [6,zF,zbB,zcb,zfN,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,zbB,zcb,zfN,zdA] .lf) [6,zF,zbB,zcb,zfQ,zdu] (.nd .lf [6,zF,zbB,zey,zfJ,zdu] .lf)) [6,zF,zbB,zce,zfJ,zdu] (.nd (.nd .lf [6,zF,zbB,zcg,zfJ,zdA] .lf) [6,zF,zbB,zcg,zfN,zdu] (.nd .lf [6,zF,zbB,zhA,zdA,zgh] .lf))) [6,zF,zbB,zjm,zfJ,zeH] (.nd (.nd (.nd .lf [6,zF,zbB,zcj,zfJ,zdA] .lf) [6,zF,zbB,zcj,zfJ,zdM] (.nd .lf [6,zF,zbB,zcj,zfN,zdu] .lf)) [6,zF,zbB,zcN,zfJ,zeH] (.nd (.nd .lf [6,zF,zbB,zdr,zfJ,zeH] .lf) [6,zF,zbB,zdr,zfJ,ziS] .lf))))
def t71 : BT := .nd t72 [6,zF,zin,zcb,zfJ,zdu] t73
def t75 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zbB,zfJ,ziP,zdu] .lf) [6,zF,zbB,zfJ,zdu,zgi] (.nd .lf [6,zF,zbB,zfJ,zdu,zgm] .lf)) [6,zF,zbB,zfJ,zdu,ziS] (.nd (.nd .lf [6,zF,zbB,zfJ,zdu,zjV] .lf) [6,zF,zbB,zfJ,zdu,zka] (.nd .lf [6,zF,zbB,zfJ,zdu,zjc] .lf))) [6,zF,zbB,zfJ,zdA,zgh] (.nd (.nd (.nd .lf [6,zF,zbB,zfJ,zdA,zgk] .lf) [6,zF,zbB,zfJ,zdA,zgl] (.nd .lf [6,zF,zbB,zfJ,zdA,zkb] .lf)) [6,zF,zbB,zfJ,zdA,zgG] (.nd (.nd .lf [6,zF,zbB,zfJ,zdB,zgh] .lf) [6,zF,zbB,zfJ,zdC,zgh] .lf))) [6,zF,zbB,zfJ,zdF,ziS] (.nd (.nd (.nd (.nd .lf [6,zF,zbB,zfJ,zcF,ziT] .lf) [6,zF,zbB,zfJ,zdS,ziS] (.nd .lf [6,zF,zbB,zfJ,zdU,zkb] .lf)) [6,zF,zbB,zfJ,zeF,ziS] (.nd (.nd .lf [6,zF,zbB,zfN,zdu,zgh] .lf) [6,zF,zbB,zfN,zdu,zgk] (.nd .lf [6,zF,zbB,zfN,zdu,zgl] .lf))) [6,zF,zbB,zfN,zdu,zkb] (.nd (.nd (.nd .lf [6,zF,zbB,zfN,zdu,zki] .lf) [6,zF,zbB,zfN,zdu,zgG] (.nd .lf [6,zF,zbB,zfN,zdu,zgH] .lf)) [6,zF,zbB,zfN,zdu,zgI] (.nd (.nd .lf [6,zF,zbB,zfN,zdA,zgh] .lf) [6,zF,zbB,zfN,zdA,zgk] .lf))))
def t76 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zbB,zfN,zdS,zkb] .lf) [6,zF,zbB,zgP,zdu,zgh] (.nd .lf [6,zF,zbB,zfP,zdu,zgh] .lf)) [6,zF,zbB,zfQ,zdu,zgh] (.nd (.nd .lf [6,zF,zbB,zdu,zfV,zeH] .lf) [6,zF,zbB,zdu,zgV,zgh,zjx] (.nd .lf [6,zF,zbB,zdu,zgY,zgh] .lf))) [6,zF,zbB,zdu,zgY,zgk] (.nd (.nd (.nd .lf [6,zF,zbB,zdu,zha,zgh,zjx] .lf) [6,zF,zbB,zdu,zha,zgh,zjW] (.nd .lf [6,zF,zbB,zdu,zha,zgh,zjE] .lf)) [6,zF,zbB,zdu,zha,zgl,zjx] (.nd (.nd .lf [6,zF,zbB,zdu,zgh,zgK] .lf) [6,zF,zbB,zdu,zgh,zgu] .lf))) [6,zF,zbB,zdu,zgh,zjw] (.nd (.nd (.nd (.nd .lf [6,zF,zbB,zgU,zdA,zgh] .lf) [6,zF,zbB,zgU,zdF,zgh,zjW] (.nd .lf [6,zF,zbB,zgU,zcy,ziT] .lf)) [6,zF,zbB,zdA,zgY,zgh] (.nd (.nd .lf [6,zF,zbB,zdL,zgh,zjx] .lf) [6,zF,zbB,zcy,zjx,ziT] .lf)) [6,zF,zbF,zjk,zcb,zfJ] (.nd (.nd (.nd .lf [6,zF,zbF,zjk,zfJ,zgh] .lf) [6,zF,zbF,zjk,zfJ,zkb] (.nd .lf [6,zF,zbF,zcb,zhA,zdu] .lf)) [6,zF,zbF,zcb,zfJ,zdu] (.nd (.nd .lf [6,zF,zbF,zcb,zfJ,zdA] .lf) [6,zF,zbF,zcb,zfN,zdu] .lf))))
def t74 : BT := .nd t75 [6,zF,zbB,zfN,zdA,zkb] t76
def t70 : BT := .nd t71 [6,zF,zbB,zdr,zfJ,zjv] t74
def t79 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zbF,zcg,zfJ,zdA] .lf) [6,zF,zbF,zcg,zfN,zdu] (.nd .lf [6,zF,zbF,zhA,zdu,zgh] .lf)) [6,zF,zbF,zhA,zdu,zkb] (.nd (.nd .lf [6,zF,zbF,zcj,zfJ,zdu] .lf) [6,zF,zbF,zfJ,zdu,zgh] (.nd .lf [6,zF,zbF,zfJ,zdu,zgk] .lf))) [6,zF,zbF,zfJ,zdu,zgl] (.nd (.nd (.nd .lf [6,zF,zbF,zfJ,zdu,zkb] .lf) [6,zF,zbF,zfJ,zdu,zkf] (.nd .lf [6,zF,zbF,zfJ,zdu,zgG] .lf)) [6,zF,zbF,zfJ,zdu,zgH] (.nd (.nd .lf [6,zF,zbF,zfJ,zdu,zgI] .lf) [6,zF,zbF,zfJ,zdA,zgh] .lf))) [6,zF,zbF,zfJ,zdA,zkb] (.nd (.nd (.nd (.nd .lf [6,zF,zbF,zfJ,zdS,zkb] .lf) [6,zF,zbF,zfN,zdu,zgh] (.nd .lf [6,zF,zbF,zfN,zdu,zgk] .lf)) [6,zF,zbF,zfN,zdu,zkb] (.nd (.nd .lf [6,zF,zbF,zdu,zgU,zgh] .lf) [6,zF,zbG,zfJ,zdu,zgh] (.nd .lf [6,zF,zdh,zcb,zfJ,zdu] .lf))) [6,zF,zdh,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [6,zF,zdh,zfJ,zdu,zkb] .lf) [6,zF,zfk,zcb,zfJ,zdu] (.nd .lf [6,zF,zfk,zfJ,zdu,zgh] .lf)) [6,zF,zfk,zfJ,zdu,zgl] (.nd (.nd .lf [6,zF,zfk,zfJ,zdu,zkb] .lf) [6,zF,zix,zcb,zfJ,zdu] .lf))))
def t80 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zbH,zfJ,zdu,zgh] .lf) [6,zF,zbI,zcb,zfJ,zdu] (.nd .lf [6,zF,ziy,zcb,zfJ,zdu] .lf)) [6,zF,zbS,zcb,zfJ,zdu] (.nd (.nd .lf [6,zF,zbS,zcj,zfJ,zdu] .lf) [6,zF,zhr,zcb,zhA,zdu] (.nd .lf [6,zF,zhr,zcb,zfJ,zdu] .lf))) [6,zF,zhs,zcb,zhA,zdu] (.nd (.nd (.nd .lf [6,zF,zhs,zcb,zfJ,zdu] .lf) [6,zF,zhQ,zjk,zcb,zfJ] (.nd .lf [6,zF,zhQ,zcb,zfJ,zdu] .lf)) [6,zF,zit,zcb,zhA,zdu] (.nd (.nd .lf [6,zF,zit,zcb,zfJ,zdu] .lf) [6,zF,ziz,zjk,zcb,zhA] .lf))) [6,zF,ziz,zjk,zcb,zfJ] (.nd (.nd (.nd (.nd .lf [6,zF,ziz,zjk,zcj,zfJ] .lf) [6,zF,ziz,zjk,zfJ,zgG] (.nd .lf [6,zF,ziz,zjq,zcb,zfJ] .lf)) [6,zF,ziz,zbU,zfJ,zdu] (.nd (.nd .lf [6,zF,ziz,zbY,zfJ,zdu] .lf) [6,zF,ziz,zbZ,zfJ,zdu] (.nd .lf [6,zF,ziz,zbp,zhA,zdu] .lf))) [6,zF,ziz,zbp,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,ziz,zbX,zhA,zdu] .lf) [6,zF,ziz,zbX,zfJ,zdu] (.nd .lf [6,zF,ziz,zca,zfJ,zdu] .lf)) [6,zF,ziz,zcb,zhA,zdu] (.nd (.nd .lf [6,zF,ziz,zcb,ziJ,zdu] .lf) [6,zF,ziz,zcb,zjm,zfJ] .lf))))
def t78 : BT := .nd t79 [6,zF,zbH,zcb,zfJ,zdu] t80
def t82 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,ziz,zcb,zez,zdu] .lf) [6,zF,ziz,zcb,zfJ,zcO] (.nd .lf [6,zF,ziz,zcb,zfJ,zdu] .lf)) [6,zF,ziz,zcb,zfJ,zdv] (.nd (.nd .lf [6,zF,ziz,zcb,zfJ,zdJ] .lf) [6,zF,ziz,zcb,zfJ,zdY] (.nd .lf [6,zF,ziz,zcb,zfJ,zfy] .lf))) [6,zF,ziz,zcb,zfJ,zdw] (.nd (.nd (.nd .lf [6,zF,ziz,zcb,zfJ,zdx] .lf) [6,zF,ziz,zcb,zfJ,zdA] (.nd .lf [6,zF,ziz,zcb,zfJ,zdC] .lf)) [6,zF,ziz,zcb,zfK,zdu] (.nd (.nd .lf [6,zF,ziz,zcb,zgn,zdu] .lf) [6,zF,ziz,zcb,zgO,zdu] .lf))) [6,zF,ziz,zcb,zgQ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,ziz,zcb,zfL,zdu] .lf) [6,zF,ziz,zcb,zfM,zdu] (.nd .lf [6,zF,ziz,zcb,zfN,zdu] .lf)) [6,zF,ziz,zcb,zfP,zdu] (.nd (.nd .lf [6,zF,ziz,zcb,zdu,zfV] .lf) [6,zF,ziz,zcb,zjx,ziT] (.nd .lf [6,zF,ziz,zdk,zfJ,zdu] .lf))) [6,zF,ziz,zfn,zfJ,zdu] (.nd (.nd (.nd .lf [6,zF,ziz,zcc,zfJ,zdu] .lf) [6,zF,ziz,zcd,zfJ,zdu] (.nd .lf [6,zF,ziz,zcg,zfJ,zdu] .lf)) [6,zF,ziz,zhA,zcj,zdu] (.nd (.nd .lf [6,zF,ziz,zhA,zdu,zgG] .lf) [6,zF,ziz,zhA,zdu,zgI] .lf))))
def t83 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,ziz,zdm,zfJ,zdu] .lf) [6,zF,ziz,zfp,zfJ,zdu] (.nd .lf [6,zF,ziz,zjG,zfJ,zdu] .lf)) [6,zF,ziz,zfJ,zjH,zdu] (.nd (.nd .lf [6,zF,ziz,zfJ,zdu,zcM] .lf) [6,zF,ziz,zfJ,zdu,zgG] (.nd .lf [6,zF,ziz,zfJ,zdu,zgS] .lf))) [6,zF,ziz,zfJ,zdu,zgH] (.nd (.nd (.nd .lf [6,zF,ziz,zfJ,zdu,zgI] .lf) [6,zF,ziz,zdu,zgU,zgG] (.nd .lf [6,zF,ziz,zdu,zha,zgh,zgz] .lf)) [6,zF,ziz,zgU,zgh,zem] (.nd (.nd .lf [6,zF,ziF,zcb,zfJ,zdu] .lf) [6,zF,ziF,zfJ,zdu,zgG] .lf))) [6,zF,ziB,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zF,ziB,zcc,zfJ,zdu] .lf) [6,zF,ziC,zcb,zfJ,zdu] (.nd .lf [6,zF,ziC,zcd,zfJ,zdu] .lf)) [6,zF,zjk,zcb,zfJ,zjC] (.nd (.nd .lf [6,zF,zjk,zcb,zfJ,zjE] .lf) [6,zF,zjk,zfJ,zjC,zgG] .lf)) [6,zF,zjk,zfJ,zjE,zgG] (.nd (.nd (.nd .lf [6,zF,zjk,zgh,zjx,zgz] .lf) [6,zF,zcb,zhA,zdu,zjC] (.nd .lf [6,zF,zcb,zhA,zdu,zjE] .lf)) [6,zF,zcb,zcN,zfJ,zeD] (.nd (.nd .lf [6,zF,zcb,zfJ,zdu,zeA] .lf) [6,zF,zcb,zfJ,zdu,zeB] .lf))))
def t81 : BT := .nd t82 [6,zF,ziz,zcj,zfJ,zdu] t83
def t77 : BT := .nd t78 [6,zF,ziz,zcb,zdr,zfJ] t81
def t69 : BT := .nd t70 [6,zF,zbF,zcg,zfJ,zdu] t77
def t87 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zcb,zfJ,zdu,zeD] .lf) [6,zF,zcb,zfJ,zdu,ziM] (.nd .lf [6,zF,zcb,zfJ,zdu,zjC] .lf)) [6,zF,zcb,zfJ,zdu,zeI] (.nd (.nd .lf [6,zF,zcb,zfJ,zdu,zgA] .lf) [6,zF,zcb,zfJ,zdu,ziO] (.nd .lf [6,zF,zcb,zfJ,zdu,zjE] .lf))) [6,zF,zcb,zfJ,zdA,zjK] (.nd (.nd (.nd .lf [6,zF,zcb,zfJ,zdA,zgh] .lf) [6,zF,zcb,zfJ,zdA,zkb] (.nd .lf [6,zF,zcb,zfJ,zdA,zgz] .lf)) [6,zF,zcb,zfJ,zdS,zeD] (.nd (.nd .lf [6,zF,zcb,zfJ,zdS,zjC] .lf) [6,zF,zcb,zfJ,zeD,ziT] .lf))) [6,zF,zcb,zfJ,zeD,zja] (.nd (.nd (.nd (.nd .lf [6,zF,zcb,zfN,zdu,zjK] .lf) [6,zF,zcb,zfN,zdu,zgh] (.nd .lf [6,zF,zcb,zfN,zdu,zgk] .lf)) [6,zF,zcb,zfN,zdu,zkb] (.nd (.nd .lf [6,zF,zcb,zfN,zdu,zgz] .lf) [6,zF,zcb,zfN,zdu,zgA] (.nd .lf [6,zF,zcb,zfS,zdu,zjC] .lf))) [6,zF,zcb,zfS,zdu,zjE] (.nd (.nd (.nd .lf [6,zF,zdk,zfJ,zdu,zjE] .lf) [6,zF,zfn,zfJ,zdu,zjC] (.nd .lf [6,zF,zfn,zfJ,zdu,zjE] .lf)) [6,zF,zcd,zfJ,zdu,zjC] (.nd (.nd .lf [6,zF,zcd,zfJ,zdu,zjE] .lf) [6,zF,zcg,zfJ,zdu,zgh] .lf))))
def t88 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zcg,zfJ,zdu,zgA] .lf) [6,zF,zhA,zdu,zjC,zgG] (.nd .lf [6,zF,zhA,zdu,zjE,zgG] .lf)) [6,zF,zcj,zfJ,zdu,zeA] (.nd (.nd .lf [6,zF,zcj,zfJ,zdu,zjE] .lf) [6,zF,zfJ,zjH,zdu,zjC] (.nd .lf [6,zF,zfJ,zjH,zdu,zjE] .lf))) [6,zF,zfJ,zdu,zeA,zgG] (.nd (.nd (.nd .lf [6,zF,zfJ,zdu,zgh,zgA] .lf) [6,zF,zfJ,zdu,zgh,zeo] (.nd .lf [6,zF,zfJ,zdu,zgh,zgH] .lf)) [6,zF,zfJ,zdu,zgk,zgA] (.nd (.nd .lf [6,zF,zfJ,zdu,zgk,zgG] .lf) [6,zF,zfJ,zdu,zeD,zgG] .lf))) [6,zF,zfJ,zdu,ziS,zgz] (.nd (.nd (.nd (.nd .lf [6,zF,zfJ,zdu,ziS,zem] .lf) [6,zF,zfJ,zdu,ziM,zcM] (.nd .lf [6,zF,zfJ,zdu,ziM,zgG] .lf)) [6,zF,zfJ,zdu,zjC,zcM] (.nd (.nd .lf [6,zF,zfJ,zdu,zjC,zgG] .lf) [6,zF,zfJ,zdu,zjc,zem] (.nd .lf [6,zF,zfJ,zdu,zkb,zgA] .lf))) [6,zF,zfJ,zdu,zkb,zeo] (.nd (.nd (.nd .lf [6,zF,zfJ,zdu,zgA,zgG] .lf) [6,zF,zfJ,zdu,ziO,zcM] (.nd .lf [6,zF,zfJ,zdu,zjE,zgG] .lf)) [6,zF,zfJ,zdu,zjE,zgI] (.nd (.nd .lf [6,zF,zfJ,zdA,zjK,zgh] .lf) [6,zF,zfJ,zdA,zgh,zgz] .lf))))
def t86 : BT := .nd t87 [6,zF,zcg,zfJ,zdu,zkb] t88
def t90 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zF,zfJ,zdA,zgh,zgG] .lf) [6,zF,zfJ,zdA,zkb,zgz] (.nd .lf [6,zF,zfJ,zdA,zkb,zem] .lf)) [6,zF,zfJ,zdA,zgz,zgG] (.nd (.nd .lf [6,zF,zfJ,zha,zgh,ziT,zem] .lf) [6,zF,zfN,zdu,zjK,zgh] (.nd .lf [6,zF,zfN,zdu,zgh,zgz] .lf))) [6,zF,zfN,zdu,zgh,zgA] (.nd (.nd (.nd .lf [6,zF,zfN,zdu,zgh,zem] .lf) [6,zF,zfN,zdu,zgh,zgG] (.nd .lf [6,zF,zfN,zdu,zgk,zgz] .lf)) [6,zF,zfN,zdu,zkb,zgz] (.nd (.nd .lf [6,zF,zfN,zdu,zkb,zem] .lf) [6,zF,zfN,zdu,zgz,zgG] .lf))) [6,zF,zfS,zdu,zjE,zgG] (.nd (.nd (.nd (.nd .lf [6,zF,zdu,zgU,zjC,zgG] .lf) [6,zF,zdu,zha,zgh,zjx,zgz] (.nd .lf [6,zF,zdu,zha,zgh,zjx,zem] .lf)) [6,zF,zdu,zha,zgh,ziT,zgz] (.nd (.nd .lf [6,zF,zdu,zgh,zjx,zgz] .lf) [6,zF,zdu,zgh,zjx,zhc] (.nd .lf [6,zF,zdu,zgh,zjW,zgz] .lf))) [6,zF,zdu,zgh,zjW,zhc] (.nd (.nd (.nd .lf [6,zF,zdu,zgl,zjx,zgz] .lf) [6,zF,zgU,zgh,ziT,zem] (.nd .lf [6,zS,zas,zbB,zfJ,zdA] .lf)) [6,zS,zas,zbB,zfN,zdu] (.nd (.nd .lf [6,zS,zas,zbF,zfJ,zdu] .lf) [6,zS,zhX,zbB,zdS,zgh] .lf))))
def t91 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zS,ziz,zcb,zfJ,zdu] .lf) [6,zaI,zas,zhX,zfS,zdu,zgz] (.nd .lf [6,zaI,zas,zbB,zfJ,zdA] .lf)) [6,zaI,zas,zbB,zfN,zdu] (.nd (.nd .lf [6,zaI,zas,zbF,zfJ,zdu] .lf) [6,zaI,zhX,zcb,zfJ,zdS] (.nd .lf [6,zaI,zil,zcb,zfJ,zdu] .lf))) [6,zaI,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [6,zaP,zas,zbB,zfJ,zdA] .lf) [6,zaP,zas,zbB,zfN,zdu] (.nd .lf [6,zaP,zas,zbF,zfJ,zdu] .lf)) [6,zaP,zil,zcb,zfJ,zdu] (.nd (.nd .lf [6,zaP,ziz,zcb,zfJ,zdu] .lf) [6,zaS,zhX,zcb,zdu,zgh] .lf))) [6,zcU,zil,zbB,zfJ,zdS] (.nd (.nd (.nd (.nd .lf [6,zcU,zil,zcb,zfJ,zdu] .lf) [6,zcU,ziz,zcb,zfJ,zdu] (.nd .lf [6,zdd,ziz,zcb,zfJ,zdu] .lf)) [6,zeT,zil,zcb,zfJ,zdu] (.nd (.nd .lf [6,zeT,ziz,zcb,zfJ,zdu] .lf) [6,zeV,zil,zbB,zdu,zgh] .lf)) [6,zJ,zas,zbB,zfJ,zdA] (.nd (.nd (.nd .lf [6,zJ,zas,zbB,zfN,zdu] .lf) [6,zJ,zas,zbF,zfJ,zdu] (.nd .lf [6,zJ,zhX,zdu,zgh,zgz] .lf)) [6,zJ,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [6,zJ,ziz,zcj,zfJ,zdu] .lf) [6,zN,zas,zbB,zfJ,zdA] .lf))))
def t89 : BT := .nd t90 [6,zS,zil,zcb,zfJ,zdu] t91
def t85 : BT := .nd t86 [6,zF,zfJ,zdA,zgh,zem] t89
def t94 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zN,zas,zbF,zfJ,zdu] .lf) [6,zN,zhV,zbB,zfJ,zdu] (.nd .lf [6,zN,zhX,zbR,zfJ,zdu] .lf)) [6,zN,zil,zcb,zfJ,zdu] (.nd (.nd .lf [6,zN,zbB,zfJ,zdu,zeH] .lf) [6,zN,ziz,zcb,zfJ,zdu] (.nd .lf [6,zY,zaD,zbB,zcp,zdu,zha] .lf))) [6,zY,zaD,zfJ,zdF,zem] (.nd (.nd (.nd .lf [6,zhR,zas,zfJ,zdu,zko] .lf) [6,zhS,zaD,zhX,zfJ,zdu] (.nd .lf [6,zZ,zhX,zbB,zjm,zfJ] .lf)) [6,zZ,zhX,zbB,zdr,zfJ] (.nd (.nd .lf [6,zZ,zhX,zbB,zdu,zfV] .lf) [6,zZ,zil,zbB,zdu,zjx] .lf))) [6,zZ,zio,zbB,zdu,zjx] (.nd (.nd (.nd (.nd .lf [6,zZ,zbB,zdu,zgh,zjx] .lf) [6,zZ,ziz,zcb,zfJ,zdu] (.nd .lf [6,zjf,zaD,zhX,zfJ,zdF] .lf)) [6,zab,zaD,zbK,zfJ,zdu] (.nd (.nd .lf [6,zac,ziz,zcb,zfJ,zdu] .lf) [6,zad,zbK,ziz,zfJ,zdu] (.nd .lf [6,zae,zaD,zbB,zfJ,zdF] .lf))) [6,zae,zic,zbB,zfJ,ziT] (.nd (.nd (.nd .lf [6,zae,zbB,zfJ,zdF,ziT] .lf) [6,zaf,zhX,zbB,zjk,zfJ] (.nd .lf [6,zaf,zhX,zbB,zhA,zdu] .lf)) [6,zaf,zhX,zbB,zhA,ziT] (.nd (.nd .lf [6,zaf,zhX,zbB,zfJ,zdu] .lf) [6,zaf,zhX,zbB,zfJ,ziT] .lf))))
def t95 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaf,zhX,zbB,zjx,ziT] .lf) [6,zaf,zhX,zfJ,zdu,zjK] (.nd .lf [6,zaf,zhX,zfJ,zdu,zgz] .lf)) [6,zaf,zhX,zfJ,zdu,zem] (.nd (.nd .lf [6,zaf,zhX,zfJ,zjK,ziT] .lf) [6,zaf,zic,zbB,zfJ,ziT] (.nd .lf [6,zaf,zbB,ziz,zfJ,zdu] .lf))) [6,zaf,zbB,zhA,zdu,ziT] (.nd (.nd (.nd .lf [6,zaf,zbB,zfJ,zdu,zeF] .lf) [6,zaf,zbB,zfJ,zdu,zjx] (.nd .lf [6,zaf,zbB,zfJ,zdu,ziT] .lf)) [6,zaf,zbB,zfJ,zdu,zjW] (.nd (.nd .lf [6,zaf,zbB,zfJ,zdu,zjd] .lf) [6,zaf,zbB,zfJ,zdF,ziT] .lf))) [6,zaf,zbB,zfJ,zeF,ziT] (.nd (.nd (.nd (.nd .lf [6,zaf,zfJ,zdu,zjK,ziT] .lf) [6,zaf,zfJ,zdu,ziT,zem] (.nd .lf [6,zao,zbK,ziz,zfJ,zdu] .lf)) [6,zao,ziz,zfJ,zdu,zjI] (.nd (.nd .lf [6,zap,zbK,ziz,zfJ,zdu] .lf) [6,zaq,zhX,zbK,zfJ,zdu] (.nd .lf [6,zag,zbK,ziz,zfJ,zdu] .lf))) [6,zah,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [6,zaj,zbK,ziz,zhA,zdu] .lf) [6,zaj,zbK,ziz,zfJ,zdu] (.nd .lf [6,zar,zbK,ziz,zfJ,zdu] .lf)) [6,zas,zaD,zbB,zfO,zdu] (.nd (.nd .lf [6,zas,zfe,zhX,zfS,zdu] .lf) [6,zas,zbs,zbB,zfS,zdu] .lf))))
def t93 : BT := .nd t94 [6,zaf,zhX,zbB,zdu,zjx] t95
def t97 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,zbb,zhX,zfL,zdu] .lf) [6,zas,zbb,zhZ,zfJ,zdu] (.nd .lf [6,zas,zbb,zbB,zfJ,zdA] .lf)) [6,zas,zbb,zbB,zfN,zdu] (.nd (.nd .lf [6,zas,zbb,zbF,zfJ,zdu] .lf) [6,zas,zbb,ziz,zfJ,ziT] (.nd .lf [6,zas,zbb,ziz,zdu,zjx] .lf))) [6,zas,zbb,zfJ,ziT,zem] (.nd (.nd (.nd .lf [6,zas,zbb,zdu,zjx,zgz] .lf) [6,zas,zff,zbB,zfJ,ziT] (.nd .lf [6,zas,zhX,zbB,zji,zfS,zgU] .lf)) [6,zas,zhX,zbB,zhj,zfS,zdF] (.nd (.nd .lf [6,zas,zhX,zbB,zhx,zgU,zdF] .lf) [6,zas,zhX,zbB,zcw,zgU] .lf))) [6,zas,zhX,zbB,zcw,zhb] (.nd (.nd (.nd (.nd .lf [6,zas,zhX,zbB,zfS,zgU,zdF] .lf) [6,zas,zhX,zbB,zfS,zgW,zdF] (.nd .lf [6,zas,zhX,zbB,zfS,zgY,zdF] .lf)) [6,zas,zhX,zbB,zfS,zdF,zjW] (.nd (.nd .lf [6,zas,zhX,zbB,zgU,zcu] .lf) [6,zas,zhX,zbB,zgU,zdF,zfZ] (.nd .lf [6,zas,zhX,zbo,zdu,zgz] .lf))) [6,zas,zhX,zbv,zfJ,zem] (.nd (.nd (.nd .lf [6,zas,zhX,zbK,zgn,zem] .lf) [6,zas,zhX,zbK,zdY,zgz] (.nd .lf [6,zas,zhX,zfJ,zcs,zha,zem] .lf)) [6,zas,zhX,zcs,zdu,zha,zgz] (.nd (.nd .lf [6,zas,zhX,zcs,zgU,zgz] .lf) [6,zas,zhX,zcs,zgU,zem] .lf))))
def t98 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,zhX,zfS,zgU,zdF,zgz] .lf) [6,zas,zhX,zfS,zgU,zdF,zem] (.nd .lf [6,zas,zhX,zfS,zgU,zdF,zhc] .lf)) [6,zas,zhX,zfS,zdy,zgz] (.nd (.nd .lf [6,zas,zhX,zfS,zdF,zhc] .lf) [6,zas,zhX,zfS,zdF,zhf] (.nd .lf [6,zas,zhX,zfS,zdX,zhc] .lf))) [6,zas,zic,zfS,ziT,zgz] (.nd (.nd (.nd .lf [6,zas,zic,zfS,ziT,zgG] .lf) [6,zas,zic,zfS,zja,zgz] (.nd .lf [6,zas,zic,zdF,zjx,zem] .lf)) [6,zas,zic,zdF,zjx,zeu] (.nd (.nd .lf [6,zas,zio,zfS,ziT,zgz] .lf) [6,zas,zjh,zbK,ziz,zfJ] .lf))) [6,zas,zbz,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zas,zbB,zbK,zjk,zfN] .lf) [6,zas,zbB,zbK,zhA,zdA] (.nd .lf [6,zas,zbB,zbK,zfJ,zdA] .lf)) [6,zas,zbB,zbK,zfJ,zdD] (.nd (.nd .lf [6,zas,zbB,zbK,zfJ,zdM] .lf) [6,zas,zbB,zbK,zfJ,zdU] .lf)) [6,zas,zbB,zbK,zfN,zdu] (.nd (.nd (.nd .lf [6,zas,zbB,zbK,zfN,zdA] .lf) [6,zas,zbB,zbK,zfN,zdS] (.nd .lf [6,zas,zbB,zbK,zfQ,zdu] .lf)) [6,zas,zbB,ziz,zfS,zgU,zdF] (.nd (.nd .lf [6,zas,zbB,zfJ,zcs,zha,ziT] .lf) [6,zas,zbB,zfJ,zcE,ziT] .lf))))
def t96 : BT := .nd t97 [6,zas,zhX,zfS,zgU,zdF,zjK] t98
def t92 : BT := .nd t93 [6,zas,zbb,zhX,zfJ,zdw] t96
def t84 : BT := .nd t85 [6,zN,zas,zbB,zfN,zdu] t92
def t68 : BT := .nd t69 [6,zF,zcb,zfJ,zdu,zgk] t84
def t103 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,zbB,zfJ,zfS,zfz,zdF] .lf) [6,zas,zbB,zfJ,zfS,zdD] (.nd .lf [6,zas,zbB,zfJ,zdA,zkm] .lf)) [6,zas,zbB,zfJ,zdU,zkm] (.nd (.nd .lf [6,zas,zbB,zfN,zcs,zdu] .lf) [6,zas,zbB,zfN,zfS,zdu,zdF] (.nd .lf [6,zas,zbB,zfN,zdu,zkm] .lf))) [6,zas,zbB,zgP,zfS,zdu,zdF] (.nd (.nd (.nd .lf [6,zas,zbB,zfQ,zdu,zdF] .lf) [6,zas,zbB,zcs,zdu,zha,zjx] (.nd .lf [6,zas,zbB,zcs,zgU,zjx] .lf)) [6,zas,zbB,zcs,zgU,ziT] (.nd (.nd .lf [6,zas,zbB,zcs,zjx,ziT] .lf) [6,zas,zbB,zfS,zgU,zdF,zeF] .lf))) [6,zas,zbB,zfS,zgU,zdF,zjx] (.nd (.nd (.nd (.nd .lf [6,zas,zbB,zfS,zgU,zdF,ziT] .lf) [6,zas,zbB,zfS,zgU,zdF,zjW] (.nd .lf [6,zas,zbB,zfS,zdD,zjx] .lf)) [6,zas,zbB,zfS,zgY,zdF] (.nd (.nd .lf [6,zas,zbB,zfS,zdF,zjx,ziT] .lf) [6,zas,zbB,zfS,zdF,zjW] (.nd .lf [6,zas,zbB,zfS,zdF,zjY] .lf))) [6,zas,zbB,zfS,zdF,zkl] (.nd (.nd (.nd .lf [6,zas,zbF,zbK,zjk,zfJ] .lf) [6,zas,zbF,zbK,zhA,zdu] (.nd .lf [6,zas,zbF,zbK,zfJ,zdu] .lf)) [6,zas,zbF,zbK,zfJ,zdS] (.nd (.nd .lf [6,zas,zbF,zfJ,zfS,zdu,zdF] .lf) [6,zas,zbF,zfJ,zdu,zjI] .lf))))
def t104 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,zbF,zfJ,zdu,zks] .lf) [6,zas,zbF,zfJ,zdu,zku] (.nd .lf [6,zas,zbF,zfJ,zdS,zkm] .lf)) [6,zas,zdh,zbK,zfJ,zdu] (.nd (.nd .lf [6,zas,zfk,zbK,zfJ,zdu] .lf) [6,zas,zfk,zfJ,zfS,zdu,zdF] (.nd .lf [6,zas,zix,zbK,zfJ,zdu] .lf))) [6,zas,zbK,zbS,zfJ,zdu] (.nd (.nd (.nd .lf [6,zas,zbK,zhs,zhA,zdu] .lf) [6,zas,zbK,zhs,zfJ,zdu] (.nd .lf [6,zas,zbK,zhQ,zjk,zfJ] .lf)) [6,zas,zbK,zhQ,zfJ,zdu] (.nd (.nd .lf [6,zas,zbK,ziz,zjk,zhA] .lf) [6,zas,zbK,ziz,zjk,zfJ] .lf))) [6,zas,zbK,ziz,zjq,zfJ] (.nd (.nd (.nd (.nd .lf [6,zas,zbK,ziz,zhA,zdu] .lf) [6,zas,zbK,ziz,zhA,zdS] (.nd .lf [6,zas,zbK,ziz,ziJ,zdu] .lf)) [6,zas,zbK,ziz,zjm,zfJ] (.nd (.nd .lf [6,zas,zbK,ziz,zcD,zfJ] .lf) [6,zas,zbK,ziz,zdr,zfJ] (.nd .lf [6,zas,zbK,ziz,zez,zdu] .lf))) [6,zas,zbK,ziz,zfJ,zcO] (.nd (.nd (.nd .lf [6,zas,zbK,ziz,zfJ,zdu] .lf) [6,zas,zbK,ziz,zfJ,zdv] (.nd .lf [6,zas,zbK,ziz,zfJ,zdJ] .lf)) [6,zas,zbK,ziz,zfJ,zdY] (.nd (.nd .lf [6,zas,zbK,ziz,zfJ,zfy] .lf) [6,zas,zbK,ziz,zfJ,zfA] .lf))))
def t102 : BT := .nd t103 [6,zas,zbF,zfJ,zdu,zkm] t104
def t106 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,zbK,ziz,zfJ,zdG] .lf) [6,zas,zbK,ziz,zfJ,zdL] (.nd .lf [6,zas,zbK,ziz,zfJ,zdO] .lf)) [6,zas,zbK,ziz,zfJ,zdS] (.nd (.nd .lf [6,zas,zbK,ziz,zfK,zdu] .lf) [6,zas,zbK,ziz,zgn,zdu] (.nd .lf [6,zas,zbK,ziz,zgO,zdu] .lf))) [6,zas,zbK,ziz,zgQ,zdu] (.nd (.nd (.nd .lf [6,zas,zbK,ziz,zfM,zdu] .lf) [6,zas,zbK,ziz,zfT,zdu] (.nd .lf [6,zas,zbK,ziz,zdu,zfV] .lf)) [6,zas,zbK,ziz,zdu,zga] (.nd (.nd .lf [6,zas,zbK,ziz,zdu,zgc] .lf) [6,zas,zbK,ziz,zjx,ziT] .lf))) [6,zas,zbK,ziF,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zas,zbK,ziE,zfJ,zdu] .lf) [6,zas,zbK,zfJ,zdu,zeA] (.nd .lf [6,zas,zbK,zfJ,zdu,zjJ] .lf)) [6,zas,zbK,zfJ,zdu,ziO] (.nd (.nd .lf [6,zas,zbK,zfJ,zdu,zku] .lf) [6,zas,zbK,zfJ,zdA,zjK] (.nd .lf [6,zas,zbK,zfJ,zeA,zdS] .lf))) [6,zas,zbK,zfN,zdu,zjK] (.nd (.nd (.nd .lf [6,zas,zbQ,ziz,zfJ,zdu] .lf) [6,zas,zbQ,ziF,zfJ,zdu] (.nd .lf [6,zas,zdi,ziz,zfJ,zdu] .lf)) [6,zas,zfl,ziz,zfJ,zdu] (.nd (.nd .lf [6,zas,zbN,ziz,zfJ,zdu] .lf) [6,zas,zbN,ziE,zfJ,zdu] .lf))))
def t107 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zas,ziz,zfJ,zdu,zjI] .lf) [6,zas,ziz,zfJ,zdu,zcL] (.nd .lf [6,zas,ziz,zfJ,zjI,zdS] .lf)) [6,zas,zcb,zfJ,zdA,zkm] (.nd (.nd .lf [6,zas,zcg,zfJ,zdu,zkm] .lf) [6,zas,zfJ,zdu,zjI,zku] (.nd .lf [6,zas,zfJ,zdu,zgA,zkm] .lf))) [6,zas,zfJ,zdu,zcL,ziO] (.nd (.nd (.nd .lf [6,zas,zfJ,zdu,zeo,zkm] .lf) [6,zas,zfJ,zdu,zeK,zko] (.nd .lf [6,zas,zfJ,zdA,zgz,zkm] .lf)) [6,zas,zfJ,zdA,zem,zkm] (.nd (.nd .lf [6,zas,zfJ,zdF,zem,zks] .lf) [6,zas,zfN,zdu,zgz,zkm] .lf))) [6,zas,zfN,zdu,zem,zkm] (.nd (.nd (.nd (.nd .lf [6,zas,zfS,zdu,zgz,zks] .lf) [6,zas,zfS,zdF,zjx,zem] (.nd .lf [6,zas,zfS,zdF,ziT,zgz] .lf)) [6,zaL,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [6,zaT,zbK,ziz,zfJ,zdu] .lf) [6,zcY,zbK,ziz,zfJ,zdu] .lf)) [6,zde,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [6,zeY,zbK,ziz,zfJ,zdu] .lf) [6,zfc,zbK,ziz,zfJ,zdu] (.nd .lf [6,zat,zbK,ziz,zfJ,zdu] .lf)) [6,zau,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [6,zav,zbK,ziz,zfJ,zdu] .lf) [6,zaw,zbB,zbK,zfJ,zdu] .lf))))
def t105 : BT := .nd t106 [6,zas,ziz,zbT,zfJ,zdu] t107
def t101 : BT := .nd t102 [6,zas,zbK,ziz,zfJ,zdx] t105
def t110 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaw,zbB,zfJ,zdu,zkm] .lf) [6,zax,zaD,zbB,zfJ,zdu] (.nd .lf [6,zay,zbB,zbK,zfJ,zdA] .lf)) [6,zay,zbB,zbK,zfJ,zdS] (.nd (.nd .lf [6,zay,zbB,zbK,zfN,zdu] .lf) [6,zay,zbB,zfJ,zdu,zks] (.nd .lf [6,zay,zbF,zbK,zfJ,zdu] .lf))) [6,zay,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [6,zay,zcb,zfJ,zdu,zkm] .lf) [6,zaz,zbK,ziz,zfJ,zdu] (.nd .lf [6,zaD,zaX,zbB,zfJ,zdu] .lf)) [6,zaD,zew,zic,zbB,zfJ] (.nd (.nd .lf [6,zaD,zew,zbB,zfJ,zdF] .lf) [6,zaD,zcm,zic,zbB,zdu] .lf))) [6,zaD,zaZ,zic,zfJ,ziT] (.nd (.nd (.nd (.nd .lf [6,zaD,zaZ,zic,zdu,zjx] .lf) [6,zaD,zhX,zbB,zhh,zcp,zdu] (.nd .lf [6,zaD,zhX,zbB,zhh,zcp,zdu,zdF] .lf)) [6,zaD,zhX,zbB,zcp,zdu,zha] (.nd (.nd .lf [6,zaD,zhX,zbB,zfJ,zdR] .lf) [6,zaD,zhX,zbB,zfK,zdS] (.nd .lf [6,zaD,zhX,zbB,zfS,zdx] .lf))) [6,zaD,zhX,zbB,zfS,zgU,zdF] (.nd (.nd (.nd .lf [6,zaD,zhX,zbE,zfS,zdu] .lf) [6,zaD,zhX,zji,zfJ,zem] (.nd .lf [6,zaD,zhX,zca,zfJ,zdu] .lf)) [6,zaD,zhX,zcb,zfK,zdu] (.nd (.nd .lf [6,zaD,zhX,zhA,zdF,zem] .lf) [6,zaD,zhX,zcp,zfJ,zdF,zem] .lf))))
def t111 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaD,zhX,zfJ,zdF,zha,zem] .lf) [6,zaD,zhX,zfJ,zdF,zem] (.nd .lf [6,zaD,zhX,zfJ,zdF,zhc] .lf)) [6,zaD,zhX,zfJ,zdI,zem] (.nd (.nd .lf [6,zaD,zhX,zdF,zjx,zem] .lf) [6,zaD,zib,zbB,zfS,zdu] (.nd .lf [6,zaD,zib,zbB,zdu,zjz] .lf))) [6,zaD,zic,zbB,zjk,zjx] (.nd (.nd (.nd .lf [6,zaD,zic,zbB,zhA,ziT] .lf) [6,zaD,zic,zbB,zfJ,ziT] (.nd .lf [6,zaD,zic,zbB,zdu,zjx] .lf)) [6,zaD,zic,zbB,zjx,ziT] (.nd (.nd .lf [6,zaD,zic,zfJ,zjK,ziT] .lf) [6,zaD,zic,zfJ,ziT,zgz] .lf))) [6,zaD,zic,zdu,zjK,zjx] (.nd (.nd (.nd (.nd .lf [6,zaD,zic,zdu,zjx,zem] .lf) [6,zaD,zig,zbB,zfJ,ziT] (.nd .lf [6,zaD,zik,zbB,zfJ,zdu] .lf)) [6,zaD,zil,zbB,zfK,zdu] (.nd (.nd .lf [6,zaD,zbB,zbK,zfJ,zdA] .lf) [6,zaD,zbB,zbK,zfJ,zdM] (.nd .lf [6,zaD,zbB,zbK,zfN,zdu] .lf))) [6,zaD,zbB,zji,zfJ,ziT] (.nd (.nd (.nd .lf [6,zaD,zbB,zjk,zfJ,zks] .lf) [6,zaD,zbB,zhA,zdu,zks] (.nd .lf [6,zaD,zbB,zhA,zdF,ziT] .lf)) [6,zaD,zbB,zcp,zfJ,zdF,ziT] (.nd (.nd .lf [6,zaD,zbB,zfJ,zdu,zcP] .lf) [6,zaD,zbB,zfJ,zdu,zks] .lf))))
def t109 : BT := .nd t110 [6,zaD,zhX,zfJ,zdu,zeJ] t111
def t113 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaD,zbB,zfJ,zdu,zkv] .lf) [6,zaD,zbB,zfJ,zdA,zdF] (.nd .lf [6,zaD,zbB,zfJ,zdA,zkm] .lf)) [6,zaD,zbB,zfJ,zdF,zha,ziT] (.nd (.nd .lf [6,zaD,zbB,zfJ,zdF,zdM] .lf) [6,zaD,zbB,zfJ,zdF,ziT] (.nd .lf [6,zaD,zbB,zfJ,zdF,zjW] .lf))) [6,zaD,zbB,zfJ,zdF,zjd] (.nd (.nd (.nd .lf [6,zaD,zbB,zfJ,zdF,zkl] .lf) [6,zaD,zbB,zfJ,zdN,ziT] (.nd .lf [6,zaD,zbB,zfJ,zeE,ziT] .lf)) [6,zaD,zbB,zfN,zdu,zdF] (.nd (.nd .lf [6,zaD,zbB,zfN,zdu,zkm] .lf) [6,zaD,zbB,zdu,zeE,zjx] .lf))) [6,zaD,zbF,zbK,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,zaD,zbF,zfJ,zdu,zdF] .lf) [6,zaD,zbF,zfJ,zdu,zkm] (.nd .lf [6,zaD,zdh,zfJ,zdu,zdF] .lf)) [6,zaD,zbK,zbS,zfJ,zdu] (.nd (.nd .lf [6,zaD,zbK,ziz,zjk,zfJ] .lf) [6,zaD,zbK,ziz,zhA,zdu] (.nd .lf [6,zaD,zbK,ziz,zfJ,zdu] .lf))) [6,zaD,zbK,ziz,zfJ,zdu,zha] (.nd (.nd (.nd .lf [6,zaD,zbK,zfJ,zdu,zeA] .lf) [6,zaD,zbK,zfJ,zdu,zjE] (.nd .lf [6,zaD,zbK,zfJ,zdu,zjd] .lf)) [6,zaD,zbK,zfJ,zdu,zkl] (.nd (.nd .lf [6,zaD,ziz,zbT,zfJ,zdu] .lf) [6,zaD,ziz,zfJ,zdu,zjI] .lf))))
def t114 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zaD,ziz,zfJ,zdF,zem] .lf) [6,zaD,zcb,zfJ,zdF,zjd] (.nd .lf [6,zaD,zfJ,zdu,zjK,zks] .lf)) [6,zaD,zfJ,zdu,zgz,zks] (.nd (.nd .lf [6,zaD,zfJ,zdu,zem,zks] .lf) [6,zaD,zfJ,zdu,zer,zjd] (.nd .lf [6,zaD,zfJ,zdF,zjK,ziT] .lf))) [6,zaD,zfJ,zdF,zeF,zem] (.nd (.nd (.nd .lf [6,zaD,zfJ,zdF,zjx,zem] .lf) [6,zaD,zfJ,zdF,ziT,zgz] (.nd .lf [6,zaD,zfJ,zdF,ziT,zem] .lf)) [6,zaD,zfJ,zdF,zem,zjd] (.nd (.nd .lf [6,zaX,zbB,zcj,zfJ,zdu] .lf) [6,zhV,zbB,zbK,zdr,zfJ] .lf))) [6,zhV,zbB,zdr,zfJ,zkm] (.nd (.nd (.nd (.nd .lf [6,zbb,ziz,zcb,zfJ,zdu] .lf) [6,zhX,zbl,zbB,zfJ,zdu] (.nd .lf [6,zhX,zbf,zfJ,zdu,zko] .lf)) [6,zhX,zbB,zbK,zfJ,ziS] (.nd (.nd .lf [6,zhX,zbB,zbW,zfJ,zdu] .lf) [6,zhX,zbB,zbW,zfJ,ziT] .lf)) [6,zhX,zbB,zcp,zdu,zha,zcB] (.nd (.nd (.nd .lf [6,zhX,zbB,zfJ,ziS,zkm] .lf) [6,zhX,zbB,zfS,zdx,zgh] (.nd .lf [6,zhX,zbB,zfS,zgU,zdF,zgh] .lf)) [6,zhX,zbB,zfS,zgU,zdF,zgl] (.nd (.nd .lf [6,zhX,zbB,zfS,zgU,zdF,zkb] .lf) [6,zhX,zbB,zdu,zgU,zgg,zkm] .lf))))
def t112 : BT := .nd t113 [6,zaD,ziz,zfJ,zdu,zer] t114
def t108 : BT := .nd t109 [6,zaD,zbB,zfJ,zdu,zku] t112
def t100 : BT := .nd t101 [6,zaw,zbB,zfJ,zdu,zdF] t108
def t118 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zhX,zbB,zgU,zdF,zgl] .lf) [6,zhX,zbB,zgU,zdF,zgI] (.nd .lf [6,zhX,zbK,zbU,zfJ,zdu] .lf)) [6,zhX,zbK,zbU,zfJ,ziT] (.nd (.nd .lf [6,zhX,zbK,zca,zfJ,zdu] .lf) [6,zhX,zbK,zcb,zfJ,zdv] (.nd .lf [6,zhX,zbK,zcb,zfK,zdu] .lf))) [6,zhX,zbK,zfJ,zdu,zkd] (.nd (.nd (.nd .lf [6,zhX,zfJ,zdF,zgl,zem] .lf) [6,zhX,zfJ,zdF,zjZ,zem] (.nd .lf [6,zhX,zfS,zdu,zdF,zgl,zgz] .lf)) [6,zbe,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [6,zic,zbB,zcj,zfJ,ziT] .lf) [6,zic,zbB,zcj,zdu,zjx] .lf))) [6,zic,zbB,zfJ,zgl,ziT] (.nd (.nd (.nd (.nd .lf [6,zic,zbB,zfJ,ziT,zjZ] .lf) [6,zic,zbB,zfJ,ziT,zgI] (.nd .lf [6,zic,zbB,zdu,zjx,zjZ] .lf)) [6,zic,ziz,zcj,zfJ,zdu] (.nd (.nd .lf [6,zic,ziz,zfJ,zdu,zgI] .lf) [6,zic,zfS,ziT,zkb,zgz] (.nd .lf [6,zbf,zbK,ziz,zfJ,zdu] .lf))) [6,zbh,zbB,zbK,zfJ,zdS] (.nd (.nd (.nd .lf [6,zbh,zbF,zbK,zfJ,zdu] .lf) [6,zbh,zbK,ziz,zfJ,zdu] (.nd .lf [6,zil,zjk,zcb,zfJ,zkm] .lf)) [6,zil,zcb,zhA,zdu,zkm] (.nd (.nd .lf [6,zil,zcb,zfJ,zcs,zdu] .lf) [6,zil,zcb,zfJ,zdu,zkm] .lf))))
def t119 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zil,zcb,zfJ,zdS,zkm] .lf) [6,zil,zcb,zfJ,ziT,zkm] (.nd .lf [6,zil,zcb,zfJ,zja,zkm] .lf)) [6,zil,zfJ,zdu,zkm,zgG] (.nd (.nd .lf [6,zhw,zbK,ziz,zfJ,zdu] .lf) [6,zbz,ziz,zfJ,zdu,zkb] (.nd .lf [6,zbB,zbK,zcb,zfJ,zdA] .lf))) [6,zbB,zbK,zcb,zfN,zdu] (.nd (.nd (.nd .lf [6,zbB,zbK,zcj,zfJ,zdA] .lf) [6,zbB,zbK,zcj,zfN,zdu] (.nd .lf [6,zbB,zbK,zfJ,zdu,ziS] .lf)) [6,zbB,zbK,zfJ,zdA,zgh] (.nd (.nd .lf [6,zbB,zbK,zfJ,zdA,zkb] .lf) [6,zbB,zbK,zfN,zdu,zgh] .lf))) [6,zbB,zbK,zfN,zdu,zgk] (.nd (.nd (.nd (.nd .lf [6,zbB,zbK,zfN,zdu,zkb] .lf) [6,zbB,zbK,zdu,zgh,zgu] (.nd .lf [6,zbB,zbW,zfJ,zdu,ziT] .lf)) [6,zbB,zcb,zfJ,zdA,zkm] (.nd (.nd .lf [6,zbB,zcb,zfN,zdu,zkm] .lf) [6,zbB,zcj,zfJ,zdu,zjS] (.nd .lf [6,zbB,zcj,zfJ,zdu,zks] .lf))) [6,zbB,zcj,zfJ,zdF,ziT] (.nd (.nd (.nd .lf [6,zbB,zfJ,zdu,zgl,zks] .lf) [6,zbB,zfJ,zdu,ziS,zkm] (.nd .lf [6,zbB,zfJ,zdu,zjZ,zks] .lf)) [6,zbB,zfJ,zdF,zgl,ziT] (.nd (.nd .lf [6,zbB,zfJ,zdF,ziT,zjZ] .lf) [6,zbB,zfJ,zdF,ziT,zgI] .lf))))
def t117 : BT := .nd t118 [6,zil,zcb,zfJ,zdu,zko] t119
def t121 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zbB,zfS,zdu,zdF,zgl,zjx] .lf) [6,zbF,zbK,zcb,zfJ,zdu] (.nd .lf [6,zbF,zbK,zcg,zfJ,zdu] .lf)) [6,zbF,zbK,zcj,zfJ,zdu] (.nd (.nd .lf [6,zbF,zbK,zfJ,zdu,zgh] .lf) [6,zbF,zbK,zfJ,zdu,zkb] (.nd .lf [6,zbF,zcb,zfJ,zdu,zkm] .lf))) [6,zbF,zfJ,zdu,zgh,zkm] (.nd (.nd (.nd .lf [6,zix,zbK,zfJ,zdu,zkb] .lf) [6,zbK,zbS,zcj,zfJ,zdu] (.nd .lf [6,zbK,ziz,zjk,zcb,zfJ] .lf)) [6,zbK,ziz,zjk,zcj,zfJ] (.nd (.nd .lf [6,zbK,ziz,zjk,zfJ,zgh] .lf) [6,zbK,ziz,zjk,zfJ,zkb] .lf))) [6,zbK,ziz,zcb,zhA,zdu] (.nd (.nd (.nd (.nd .lf [6,zbK,ziz,zcb,zfJ,zdu] .lf) [6,zbK,ziz,zcg,zfJ,zdu] (.nd .lf [6,zbK,ziz,zhA,zcj,zdu] .lf)) [6,zbK,ziz,zhA,zdu,zgh] (.nd (.nd .lf [6,zbK,ziz,zhA,zdu,zkb] .lf) [6,zbK,ziz,zcj,zfJ,zdu] (.nd .lf [6,zbK,ziz,zdr,zfJ,zkb] .lf))) [6,zbK,ziz,zfJ,zjH,zdu] (.nd (.nd (.nd .lf [6,zbK,ziz,zfJ,zdu,zcy] .lf) [6,zbK,ziz,zfJ,zdu,zgh] (.nd .lf [6,zbK,ziz,zfJ,zdu,zgl] .lf)) [6,zbK,ziz,zfJ,zdu,zjZ] (.nd (.nd .lf [6,zbK,ziz,zfJ,zdu,zkb] .lf) [6,zbK,ziz,zfJ,zdu,zkc] .lf))))
def t122 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,zbK,ziz,zfJ,zdu,zkf] .lf) [6,zbK,ziz,zfJ,zdu,zkg] (.nd .lf [6,zbK,ziz,zfJ,zdu,zgG] .lf)) [6,zbK,ziz,zfJ,zdu,zgI] (.nd (.nd .lf [6,zbK,ziz,zfJ,zdS,zkb] .lf) [6,zbK,ziz,zdu,zgU,zgh] (.nd .lf [6,zbK,zbU,zfJ,zdu,ziT] .lf))) [6,zbK,zcb,zfJ,zdu,zeA] (.nd (.nd (.nd .lf [6,zbK,zcb,zfJ,zdu,zjE] .lf) [6,zbK,zcb,zfJ,zdu,zjd] (.nd .lf [6,zbK,zcb,zfJ,zdu,zkl] .lf)) [6,zbK,zcb,zfJ,zdF,zja] (.nd (.nd .lf [6,zbK,zfJ,zdu,zeA,zgh] .lf) [6,ziz,zbT,zcb,zfJ,zdu] .lf))) [6,ziz,ziD,zcj,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [6,ziz,zjk,zcb,zfJ,zkm] .lf) [6,ziz,zbY,zfJ,zdu,zkm] (.nd .lf [6,ziz,zbZ,zfJ,zdu,zkm] .lf)) [6,ziz,zca,zfJ,zdu,zkm] (.nd (.nd .lf [6,ziz,zcb,zhA,zdu,zkm] .lf) [6,ziz,zcb,zfJ,zcs,zdu] .lf)) [6,ziz,zcb,zfJ,zdu,zjI] (.nd (.nd (.nd .lf [6,ziz,zcb,zfJ,zdu,zkm] .lf) [6,ziz,zcb,zfJ,zdu,zko] (.nd .lf [6,ziz,zcj,zfJ,zdu,zdF] .lf)) [6,ziz,zcj,zfJ,zdu,zjI] (.nd (.nd .lf [6,ziz,zcj,zfJ,zdu,ziX] .lf) [6,ziz,zcj,zfJ,zdu,zer] .lf))))
def t120 : BT := .nd t121 [6,zbK,ziz,zfJ,zdu,zki] t122
def t116 : BT := .nd t117 [6,zbB,zfN,zdu,zgh,zkm] t120
def t125 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,ziz,zfJ,zdu,zjI,zgh] .lf) [6,ziz,zfJ,zdu,zkm,zgG] (.nd .lf [6,ziz,zfJ,zdu,zkm,zgI] .lf)) [6,zcb,zfJ,zdu,zjC,zkm] (.nd (.nd .lf [6,zcb,zfJ,zdu,zjE,zkm] .lf) [6,zcb,zfS,zdu,zdF,zjE] (.nd .lf [6,zfJ,zdu,zjC,zkm,zgG] .lf))) [6,zfJ,zdu,zjE,zkm,zgG] (.nd (.nd (.nd .lf [6,zdu,zgh,zjx,zgz,zkm] .lf) [7,za,zF,zas,zbB,zfJ,zdA] (.nd .lf [7,za,zF,zas,zbB,zfN,zdu] .lf)) [7,za,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [7,za,zF,zil,zcb,zfJ,zdu] .lf) [7,za,zF,ziz,zcb,zfJ,zdu] .lf))) [7,za,zas,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zb,zo,zbK,zcb,zfJ,zdu] .lf) [7,zb,zF,zas,zbB,zfJ,zdA] (.nd .lf [7,zb,zF,zas,zbB,zfN,zdu] .lf)) [7,zb,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [7,zb,zF,zay,zbB,zfJ,zdu] .lf) [7,zP,zF,zas,zbB,zfN,zdu] (.nd .lf [7,zaF,zo,zF,zcb,zfJ,zdS] .lf))) [7,zaF,zF,zas,zbB,zfJ,zdA] (.nd (.nd (.nd .lf [7,zaF,zF,zas,zbB,zfN,zdu] .lf) [7,zaF,zF,zas,zbF,zfJ,zdu] (.nd .lf [7,zaM,zF,zas,zbB,zfN,zdu] .lf)) [7,zaM,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [7,zaR,zF,zil,zcb,zfJ,zdu] .lf) [7,zaR,zF,ziz,zcb,zfJ,zdu] .lf))))
def t126 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zeU,zF,zil,zcb,zfJ,zdu] .lf) [7,zfb,zF,ziz,zcb,zfJ,zdu] (.nd .lf [7,zc,zF,zhR,zas,zfJ,zdu] .lf)) [7,zc,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [7,zc,zF,zas,zfJ,zdu,zeK] .lf) [7,zc,zas,zbb,zhX,zfJ,zdu] (.nd .lf [7,zd,zF,zil,zcb,zfJ,zdu] .lf))) [7,zd,zF,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [7,zaG,zF,zhX,zcb,zfJ,zdu] .lf) [7,ze,zF,zas,zbB,zfJ,zdA] (.nd .lf [7,zaH,zas,zbK,ziz,zfJ,zdu] .lf)) [7,zg,zas,zhX,zfJ,zdF,zem] (.nd (.nd .lf [7,zh,zF,zas,zbB,zfN,zdu] .lf) [7,zh,zF,zhX,zbB,zdu,zha,zgh] .lf))) [7,zh,zaD,zhX,zbB,zfJ,zdu,zha] (.nd (.nd (.nd (.nd .lf [7,zh,zaD,zhX,zbB,zfS,zdu] .lf) [7,zaO,zas,zbK,ziz,zfJ,zdu] (.nd .lf [7,zn,zF,zas,zbB,zfJ,zdu] .lf)) [7,zn,zF,zas,zfJ,zdu,zgz] (.nd (.nd .lf [7,zn,zF,zas,zfJ,zdu,zem] .lf) [7,zn,zaD,zbB,zfJ,zdu] .lf)) [7,zo,zC,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zo,zC,zas,zfJ,zdu,zjK] .lf) [7,zo,zF,zG,zdu,zgh,zgz] (.nd .lf [7,zo,zF,zap,zbB,zfJ,zdu] .lf)) [7,zo,zF,zap,zfJ,zdu,zjK] (.nd (.nd .lf [7,zo,zF,zaj,zbB,zhA,zdu] .lf) [7,zo,zF,zaj,zbB,zfJ,zdu] .lf))))
def t124 : BT := .nd t125 [7,zcR,zF,zil,zbB,zfJ,zdS] t126
def t128 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zo,zF,zas,zbx,zfJ,zdu] .lf) [7,zo,zF,zas,zjh,zbB,zfJ] (.nd .lf [7,zo,zF,zas,zbm,zfJ,zdu] .lf)) [7,zo,zF,zas,zbt,zfJ,zem] (.nd (.nd .lf [7,zo,zF,zas,zbB,zhh,zfJ,zdu] .lf) [7,zo,zF,zas,zbB,zjk,zfJ] (.nd .lf [7,zo,zF,zas,zbB,zjq,zfJ] .lf))) [7,zo,zF,zas,zbB,zhA,zdu] (.nd (.nd (.nd .lf [7,zo,zF,zas,zbB,ziJ,zdu] .lf) [7,zo,zF,zas,zbB,zjm,zfJ] (.nd .lf [7,zo,zF,zas,zbB,zdr,zfJ] .lf)) [7,zo,zF,zas,zbB,zcp,zdu,zha] (.nd (.nd .lf [7,zo,zF,zas,zbB,zez,zdu] .lf) [7,zo,zF,zas,zbB,zfJ,zcO] .lf))) [7,zo,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zo,zF,zas,zbB,zfJ,zdu,zha] .lf) [7,zo,zF,zas,zbB,zfJ,zdv] (.nd .lf [7,zo,zF,zas,zbB,zfJ,zdY] .lf)) [7,zo,zF,zas,zbB,zfJ,zdA] (.nd (.nd .lf [7,zo,zF,zas,zbB,zfJ,zdA,zha] .lf) [7,zo,zF,zas,zbB,zfJ,zdS] (.nd .lf [7,zo,zF,zas,zbB,zfK,zdu] .lf))) [7,zo,zF,zas,zbB,zgn,zdu] (.nd (.nd (.nd .lf [7,zo,zF,zas,zbB,zfN,zdu] .lf) [7,zo,zF,zas,zbB,zfN,zdu,zha] (.nd .lf [7,zo,zF,zas,zbC,zfJ,zdu] .lf)) [7,zo,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [7,zo,zF,zas,zcb,zfJ,zdu] .lf) [7,zo,zF,zas,zfJ,zjH,zdu] .lf))))
def t129 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zo,zF,zas,zfJ,zdu,zjM] .lf) [7,zo,zF,zas,zfJ,zdu,zgz] (.nd .lf [7,zo,zF,zas,zfJ,zdu,zem] .lf)) [7,zo,zF,zas,zfJ,zdu,zeu] (.nd (.nd .lf [7,zo,zF,zas,zfJ,zdS,zgz] .lf) [7,zo,zF,zas,zfJ,zdS,zem] (.nd .lf [7,zo,zF,zas,zfJ,zdS,zeu] .lf))) [7,zo,zF,zaL,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zo,zF,zaT,zbB,zfJ,zdu] .lf) [7,zo,zF,zat,zbB,zfJ,zdu] (.nd .lf [7,zo,zF,zau,zbB,zfJ,zdu] .lf)) [7,zo,zF,zav,zbB,zfJ,zdu] (.nd (.nd .lf [7,zo,zF,zay,zbB,zfJ,zdu] .lf) [7,zo,zF,zaD,zbB,zfJ,zdu] .lf))) [7,zo,zF,zaD,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [7,zo,zF,zbx,zfJ,zdu,zkb] .lf) [7,zo,zF,zhw,zbB,zfJ,zdu] (.nd .lf [7,zo,zF,zbB,zcb,zfJ,zdu] .lf)) [7,zo,zF,zbB,zcj,zfJ,zdu] (.nd (.nd .lf [7,zo,zF,zbB,zdr,zfJ,zkb] .lf) [7,zo,zF,zbB,zfJ,zjH,zdu] .lf)) [7,zo,zF,zbB,zfJ,zdu,zcy] (.nd (.nd (.nd .lf [7,zo,zF,zbB,zfJ,zdu,zgh] .lf) [7,zo,zF,zbB,zfJ,zdu,zgl] (.nd .lf [7,zo,zF,zbB,zfJ,zdu,zjZ] .lf)) [7,zo,zF,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [7,zo,zF,zbB,zfJ,zdu,zkc] .lf) [7,zo,zF,zbB,zfJ,zdu,zki] .lf))))
def t127 : BT := .nd t128 [7,zo,zF,zas,zfJ,zdu,zjK] t129
def t123 : BT := .nd t124 [7,zo,zF,zar,zbB,zfJ,zdu] t127
def t115 : BT := .nd t116 [6,ziz,zcj,zfJ,zdu,zkm] t123
def t99 : BT := .nd t100 [6,zhX,zbB,zgU,zcu,zgh] t115
def t67 : BT := .nd t68 [6,zas,zbB,zfJ,zfS,zdA,zdF] t99
def t3 : BT := .nd t4 [6,zF,zil,zcb,zfJ,ziT] t67
def t136 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zo,zF,zbB,zfJ,zdu,zgG] .lf) [7,zo,zF,zfJ,zdu,zjK,zkb] (.nd .lf [7,zo,zF,zfJ,zdu,zgh,zgG] .lf)) [7,zo,zF,zfJ,zdu,zgz,zgG] (.nd (.nd .lf [7,zo,zS,zas,zbB,zfJ,zdu] .lf) [7,zo,zaI,zas,zbB,zfJ,zdu] (.nd .lf [7,zo,zaP,zas,zbB,zfJ,zdu] .lf))) [7,zo,zJ,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zo,zN,zas,zbB,zfJ,zdu] .lf) [7,zo,zar,zaD,zbB,zfJ,zdu] (.nd .lf [7,zo,zar,zbB,zfJ,zdu,zgU,zkm] .lf)) [7,zo,zar,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [7,zo,zas,zbb,zbB,zfJ,zdu] .lf) [7,zo,zas,zbB,zbK,zfJ,zdu] .lf))) [7,zo,zas,zbB,zjk,zfJ,zkm] (.nd (.nd (.nd (.nd .lf [7,zo,zas,zbB,zhA,zdu,zkm] .lf) [7,zo,zas,zbB,zfJ,zcs,zdu] (.nd .lf [7,zo,zas,zbB,zfJ,zdu,zkm] .lf)) [7,zo,zas,zbB,zfJ,zdu,zko] (.nd (.nd .lf [7,zo,zas,zbB,zfJ,zdS,zkm] .lf) [7,zo,zas,zbB,zfS,zgU,zdF] (.nd .lf [7,zo,zas,zcb,zfJ,zdu,zkm] .lf))) [7,zo,zas,zfJ,zdu,zjK,zkm] (.nd (.nd (.nd .lf [7,zo,zaD,zbB,zbK,zfJ,zdu] .lf) [7,zo,zaD,zbB,zfJ,zdu,zkm] (.nd .lf [7,zo,zaD,zfJ,zdF,zem] .lf)) [7,zo,zbB,zbK,zcj,zfJ,zdu] (.nd (.nd .lf [7,zo,zbB,zfJ,zdu,zgh,zkm] .lf) [7,zo,zbB,zfJ,zdu,zkb,zkm] .lf))))
def t137 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zp,zF,zas,zbB,zfJ,zdu] .lf) [7,zp,zF,zas,zcb,zfJ,zdu] (.nd .lf [7,zp,zF,zas,zfJ,zdu,zjK] .lf)) [7,zp,zF,zil,zcb,zfJ,zdu] (.nd (.nd .lf [7,zp,zF,zbB,zcb,zfJ,zdu] .lf) [7,zp,zF,zbB,zfJ,zdu,zkb] (.nd .lf [7,zp,zas,zbB,zbK,zfJ,zdu] .lf))) [7,zp,zas,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [7,zcT,zF,zas,zbB,zfJ,zdu] .lf) [7,zcT,zF,zas,zbB,zgP,zdu] (.nd .lf [7,zcT,zF,zas,zdh,zfJ,zdu] .lf)) [7,zcT,zcU,zas,zbB,zfJ,zdu] (.nd (.nd .lf [7,zcT,zas,zbB,zfJ,zfS,zdu,zdF] .lf) [7,zeS,zF,zas,zbB,zfJ,zdu] .lf))) [7,zeS,zF,zas,zbB,zfJ,zfz] (.nd (.nd (.nd (.nd .lf [7,zeS,zF,zas,zbB,zfJ,zdS] .lf) [7,zeS,zF,zas,zbB,zfN,zdu] (.nd .lf [7,zeS,zF,zas,zfk,zfJ,zdu] .lf)) [7,zeS,zF,zeZ,zbB,zfJ,zdu] (.nd (.nd .lf [7,zeS,zeT,zas,zbB,zfJ,zdu] .lf) [7,zeS,zas,zbB,zfJ,zfS,zdu,zdF] (.nd .lf [7,zfw,zF,zas,zbB,zfJ,zdu,zha] .lf))) [7,zq,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zq,zF,zas,zbB,zfJ,zdC] .lf) [7,zq,zF,zas,zbB,zfP,zdu] (.nd .lf [7,zq,zF,zas,zbF,zfJ,zdu] .lf)) [7,zq,zF,zas,zbK,zfJ,zdu] (.nd (.nd .lf [7,zq,zF,zas,zcb,zfJ,zdu] .lf) [7,zq,zF,zaz,zbB,zfJ,zdu] .lf))))
def t135 : BT := .nd t136 [7,zp,zF,zas,zbB,zhA,zdu] t137
def t139 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zq,zF,zbB,zcb,zfJ,zdu] .lf) [7,zq,zF,zbB,zfJ,zdu,zkb] (.nd .lf [7,zr,zF,zas,zbB,zfJ,zdu] .lf)) [7,zs,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [7,zs,zF,zas,zbB,zfJ,zdA] .lf) [7,zs,zF,zas,zbB,zfJ,zdF] (.nd .lf [7,zs,zF,zas,zbB,zfJ,zdS] .lf))) [7,zs,zF,zas,zbB,zfQ,zdu] (.nd (.nd (.nd .lf [7,zs,zF,zas,zbH,zfJ,zdu] .lf) [7,zs,zF,zaA,zbB,zfJ,zdu] (.nd .lf [7,zs,zF,zaD,zbB,zfJ,zdu] .lf)) [7,zs,zF,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [7,zs,zas,zic,zbB,zfJ,ziT] .lf) [7,zs,zas,zbB,zfJ,zdF,ziT] .lf))) [7,zt,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zw,zF,zas,zbB,zfJ,zdu] .lf) [7,zw,zF,zas,zbB,zfJ,zdu,zha] (.nd .lf [7,zw,zF,zas,zbB,zfJ,zdD] .lf)) [7,zw,zF,zas,zbB,zfN,zdu] (.nd (.nd .lf [7,zw,zF,zas,zbB,zfS,zdu] .lf) [7,zw,zF,zas,zbI,zfJ,zdu] (.nd .lf [7,zw,zF,zaB,zbB,zfJ,zdu] .lf))) [7,zw,zF,zaD,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zw,zF,zbB,zfJ,zdu,zgh] .lf) [7,zw,zF,zbB,zfJ,zdu,zkb] (.nd .lf [7,zw,zas,zic,zbB,zdu,zjx] .lf)) [7,zw,zaD,zbB,zfS,zdu] (.nd (.nd .lf [7,zx,zF,zas,zbB,zfJ,zdu] .lf) [7,zy,zas,zfS,zdu,zgz] .lf))))
def t140 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zC,zhR,zas,zhX,zfJ,zdu] .lf) [7,zC,zhR,zas,zfJ,zdu] (.nd .lf [7,zC,zas,zaY,zhX,zfJ,zdu] .lf)) [7,zC,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zC,zas,zhX,zbK,zfJ,zdu] .lf) [7,zC,zas,zhX,zfJ,zdu,zjK] (.nd .lf [7,zF,zF,zil,zcb,zfJ,zdu] .lf))) [7,zF,zF,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zG,zas,zbF,zfJ,zdu] .lf) [7,zF,zK,zas,zbB,zfJ,zdA] (.nd .lf [7,zF,zK,zbB,zfJ,zdu,zeH] .lf)) [7,zF,zL,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [7,zF,zaK,zil,zcb,zfJ,zdu] .lf) [7,zF,zaK,ziz,zcb,zfJ,zdu] .lf))) [7,zF,zcV,zil,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zO,zhX,zfJ,zdS,zem] .lf) [7,zF,zW,zhX,zbB,zjm,zfJ] (.nd .lf [7,zF,zW,zhX,zbB,zdr,zfJ] .lf)) [7,zF,zW,zil,zbB,zdu,zjx] (.nd (.nd .lf [7,zF,zW,zbB,zdu,zgh,zjx] .lf) [7,zF,zY,zas,zbB,zhA,zdu] .lf)) [7,zF,zY,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zY,zas,zbB,zfJ,zdu,zha] .lf) [7,zF,zY,zas,zbB,zfJ,zdM] (.nd .lf [7,zF,zY,zas,zbB,zdu,zgb] .lf)) [7,zF,zY,zas,zbS,zfJ,zdu] (.nd (.nd .lf [7,zF,zY,zas,zfJ,zdu,zgz] .lf) [7,zF,zY,zay,zbB,zfJ,zdu] .lf))))
def t138 : BT := .nd t139 [7,zfE,zF,zas,zhX,zbt,zfJ] t140
def t134 : BT := .nd t135 [7,zq,zF,zaD,zbB,zfJ,zdu] t138
def t143 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zY,zaD,zbB,zfJ,zdu] .lf) [7,zF,zY,zaD,zbB,zfJ,zdM] (.nd .lf [7,zF,zY,zaD,zbB,zdu,zgb] .lf)) [7,zF,zY,zaD,zbS,zfJ,zdu] (.nd (.nd .lf [7,zF,zY,zaD,zfJ,zdu,zgz] .lf) [7,zF,zY,zbB,zcj,zfJ,zdu] (.nd .lf [7,zF,zY,zbB,zfJ,zdu,zgh] .lf))) [7,zF,zY,zbB,zfJ,zdu,zgl] (.nd (.nd (.nd .lf [7,zF,zeX,zas,zbB,zfJ,zdu] .lf) [7,zF,zeX,zaD,zbB,zfJ,zdu] (.nd .lf [7,zF,zeX,zbB,zfJ,zdu,zgh] .lf)) [7,zF,zeX,zbB,zfJ,zdu,zgl] (.nd (.nd .lf [7,zF,zhR,zas,zbB,zfJ,zdu] .lf) [7,zF,zhR,zas,ziz,zfJ,zdu] .lf))) [7,zF,zhR,zas,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [7,zF,zam,zas,zbB,zfJ,zdu] .lf) [7,zF,zjf,zas,zhX,zfJ,zdu] (.nd .lf [7,zF,zad,zhX,zbB,zfJ,zdu] .lf)) [7,zF,zad,zhX,zbB,zfJ,zdL] (.nd (.nd .lf [7,zF,zad,zhX,zbB,zfJ,ziT] .lf) [7,zF,zad,zhX,zbB,zdu,zgd] (.nd .lf [7,zF,zad,zhX,zbU,zfJ,zdu] .lf))) [7,zF,zad,zhX,zbU,zfJ,ziT] (.nd (.nd (.nd .lf [7,zF,zad,zhX,zfJ,zdu,zgz] .lf) [7,zF,zad,zhX,zfJ,ziT,zgz] (.nd .lf [7,zF,zad,zie,zbB,zfJ,zdu] .lf)) [7,zF,zad,zie,zbB,zfJ,ziT] (.nd (.nd .lf [7,zF,zad,zil,zbB,zfJ,ziT] .lf) [7,zF,zad,zbB,zfJ,zdu,ziT] .lf))))
def t144 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zad,zbB,zfJ,zdu,zjd] .lf) [7,zF,zad,zbB,zfJ,zdL,ziT] (.nd .lf [7,zF,zad,zbB,zfJ,zdS,ziT] .lf)) [7,zF,zad,zbB,zdu,zgd,ziT] (.nd (.nd .lf [7,zF,zad,zfJ,zdu,ziT,zgz] .lf) [7,zF,zap,zhX,zbB,zfJ,zdu] (.nd .lf [7,zF,zap,zhX,zfJ,zdu,zjK] .lf))) [7,zF,zhu,zas,zhX,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zag,zhX,zbB,zfJ,ziT] .lf) [7,zF,zag,zhX,zfJ,zdu,zem] (.nd .lf [7,zF,zag,zbB,zfJ,zdu,ziT] .lf)) [7,zF,zag,zbB,zfJ,zdu,zjd] (.nd (.nd .lf [7,zF,zaj,zhX,zbm,zhA,zdu,zdF] .lf) [7,zF,zaj,zhX,zbB,zhA,zdu] .lf))) [7,zF,zaj,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zar,zhX,zbB,zfJ,zdu] .lf) [7,zF,zas,zay,zbB,zfJ,zdu] (.nd .lf [7,zF,zas,zew,zhX,zbB,zfJ] .lf)) [7,zF,zas,zew,zbB,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,zcm,zhX,zbB,zdu] .lf) [7,zF,zas,zcm,zbB,zfJ,zdu] (.nd .lf [7,zF,zas,zaY,ziz,zdu,zjx] .lf))) [7,zF,zas,zaY,zfJ,ziT,zem] (.nd (.nd (.nd .lf [7,zF,zas,zaY,zdu,zjx,zgz] .lf) [7,zF,zas,zfd,zbB,zfJ,ziT] (.nd .lf [7,zF,zas,zfd,zfJ,ziT,zgz] .lf)) [7,zF,zas,zaZ,zhX,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,zaZ,zhX,zfJ,zee] .lf) [7,zF,zas,zaZ,zhX,zdu,zgt] .lf))))
def t142 : BT := .nd t143 [7,zF,zad,zbB,zfJ,zdu,zjW] t144
def t146 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zba,zbB,zfJ,zef] .lf) [7,zF,zas,zba,zbB,zdu,zgu] (.nd .lf [7,zF,zas,zhV,zbB,zfJ,zdu] .lf)) [7,zF,zas,zhn,zbB,zhA,zdu] (.nd (.nd .lf [7,zF,zas,zhn,zbB,zfJ,zdu] .lf) [7,zF,zas,zhn,zbB,zdu,zjx] (.nd .lf [7,zF,zas,zhM,zbt,zfJ,zdu] .lf))) [7,zF,zas,zhM,zbB,zjk,zfJ] (.nd (.nd (.nd .lf [7,zF,zas,zhM,zbB,zfJ,zdu] .lf) [7,zF,zas,zhM,zbB,zfJ,ziT] (.nd .lf [7,zF,zas,zhX,zbx,zfJ,zdu] .lf)) [7,zF,zas,zhX,zjh,zbB,zfJ] (.nd (.nd .lf [7,zF,zas,zhX,zbm,zhA,zdu] .lf) [7,zF,zas,zhX,zbm,zfJ,zdu] .lf))) [7,zF,zas,zhX,zbt,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbt,zhx,zfJ,zdu] .lf) [7,zF,zas,zhX,zbt,zfJ,zdu] (.nd .lf [7,zF,zas,zhX,zbt,zfJ,zem] .lf)) [7,zF,zas,zhX,zbB,zhh,zcp,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zhh,zcp,zdu] .lf) [7,zF,zas,zhX,zbB,zhh,zcp,zdu,zha] (.nd .lf [7,zF,zas,zhX,zbB,zhh,zfJ,zfJ,zdu] .lf))) [7,zF,zas,zhX,zbB,zhh,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zhh,zfJ,zdu,zdF] .lf) [7,zF,zas,zhX,zbB,zhh,zfJ,zdu,zha] (.nd .lf [7,zF,zas,zhX,zbB,zjk,zhA] .lf)) [7,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zjk,zfJ,zha] .lf) [7,zF,zas,zhX,zbB,zjk,zfJ,zhH] .lf))))
def t147 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zjq,zfJ] .lf) [7,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [7,zF,zas,zhX,zbB,zhA,zdu,zha] .lf)) [7,zF,zas,zhX,zbB,zhA,zdS] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zhA,ziT] .lf) [7,zF,zas,zhX,zbB,zhA,zja] (.nd .lf [7,zF,zas,zhX,zbB,ziJ,zdu] .lf))) [7,zF,zas,zhX,zbB,zjm,zfJ] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zjr,zfJ] .lf) [7,zF,zas,zhX,zbB,zdr,zfJ] (.nd .lf [7,zF,zas,zhX,zbB,zcp,zdx,zha] .lf)) [7,zF,zas,zhX,zbB,zez,zcO] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zez,zdu] .lf) [7,zF,zas,zhX,zbB,zfJ,zgr,zdu] .lf))) [7,zF,zas,zhX,zbB,zfJ,zcO] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdu] .lf) [7,zF,zas,zhX,zbB,zfJ,zdu,zgV] (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdu,zha] .lf)) [7,zF,zas,zhX,zbB,zfJ,zdu,zjX] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdv] .lf) [7,zF,zas,zhX,zbB,zfJ,zdJ] .lf)) [7,zF,zas,zhX,zbB,zfJ,zdY] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zfy] .lf) [7,zF,zas,zhX,zbB,zfJ,zdw] (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdx] .lf)) [7,zF,zas,zhX,zbB,zfJ,zgU,zdF] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdA] .lf) [7,zF,zas,zhX,zbB,zfJ,zdF,zjW] .lf))))
def t145 : BT := .nd t146 [7,zF,zas,zhX,zbB,zjk,zjx] t147
def t141 : BT := .nd t142 [7,zF,zas,zba,zbB,zfJ,zdu] t145
def t133 : BT := .nd t134 [7,zF,zY,zaD,zbB,zhA,zdu] t141
def t151 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zha,zem] .lf) [7,zF,zas,zhX,zbB,zfJ,zdG] (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zdL] .lf)) [7,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,zed] .lf) [7,zF,zas,zhX,zbB,zfJ,ziT] (.nd .lf [7,zF,zas,zhX,zbB,zfJ,ziZ] .lf))) [7,zF,zas,zhX,zbB,zfJ,zjb] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfJ,ziV] .lf) [7,zF,zas,zhX,zbB,zfJ,zja] (.nd .lf [7,zF,zas,zhX,zbB,zfK,zdu] .lf)) [7,zF,zas,zhX,zbB,zgn,zdu] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zgO,zdu] .lf) [7,zF,zas,zhX,zbB,zfL,zdu] .lf))) [7,zF,zas,zhX,zbB,zfM,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfN,zdu] .lf) [7,zF,zas,zhX,zbB,zfS,zdu,zgU] (.nd .lf [7,zF,zas,zhX,zbB,zfS,zdu,zjW] .lf)) [7,zF,zas,zhX,zbB,zfS,zgU,ziT] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zfT,zdu] .lf) [7,zF,zas,zhX,zbB,zdu,zfV] (.nd .lf [7,zF,zas,zhX,zbB,zdu,zha,zgh] .lf))) [7,zF,zas,zhX,zbB,zdu,zha,zjx] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zdu,zha,zgz] .lf) [7,zF,zas,zhX,zbB,zdu,zga] (.nd .lf [7,zF,zas,zhX,zbB,zdu,zgs] .lf)) [7,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd .lf [7,zF,zas,zhX,zbB,zdu,zjD] .lf) [7,zF,zas,zhX,zbB,zdu,zjy] .lf))))
def t152 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbB,zgU,zdF,zjx] .lf) [7,zF,zas,zhX,zbB,zdS,zjx] (.nd .lf [7,zF,zas,zhX,zbB,zjx,ziT] .lf)) [7,zF,zas,zhX,zbB,zjx,zja] (.nd (.nd .lf [7,zF,zas,zhX,zbC,zfJ,zdu] .lf) [7,zF,zas,zhX,zbO,zfJ,zdu] (.nd .lf [7,zF,zas,zhX,zdg,zfJ,zdu] .lf))) [7,zF,zas,zhX,zfj,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zbD,zfJ,zdu] .lf) [7,zF,zas,zhX,zbE,zfJ,zdu] (.nd .lf [7,zF,zas,zhX,zbF,zfJ,zdu] .lf)) [7,zF,zas,zhX,zbK,zfJ,zgU,zem] (.nd (.nd .lf [7,zF,zas,zhX,zbK,zdu,zgU,zgz] .lf) [7,zF,zas,zhX,zbL,zfJ,zdu] .lf))) [7,zF,zas,zhX,zbR,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zhh,zfJ,zdF,zem] .lf) [7,zF,zas,zhX,zhh,zfS,zdu,zgz] (.nd .lf [7,zF,zas,zhX,zjk,zcb,zfJ] .lf)) [7,zF,zas,zhX,zjk,zfJ,zjK] (.nd (.nd .lf [7,zF,zas,zhX,zjk,zfJ,zgz] .lf) [7,zF,zas,zhX,zjk,zfJ,zem] (.nd .lf [7,zF,zas,zhX,zjk,zfJ,zeu] .lf))) [7,zF,zas,zhX,zjk,zfS,zgw] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zcb,zhA,zdu] .lf) [7,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [7,zF,zas,zhX,zcb,zfJ,zdS] .lf)) [7,zF,zas,zhX,zcb,zfJ,ziT] (.nd (.nd .lf [7,zF,zas,zhX,zcb,zfJ,zja] .lf) [7,zF,zas,zhX,zcb,zdu,zjx] .lf))))
def t150 : BT := .nd t151 [7,zF,zas,zhX,zbB,zdu,zjB] t152
def t154 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zhA,zdu,zjK] .lf) [7,zF,zas,zhX,zhA,zdu,zgz] (.nd .lf [7,zF,zas,zhX,zhA,zdu,zem] .lf)) [7,zF,zas,zhX,zhA,zdu,zeu] (.nd (.nd .lf [7,zF,zas,zhX,zcn,zfJ,zha,zem] .lf) [7,zF,zas,zhX,zcn,zdu,zha,zgz] (.nd .lf [7,zF,zas,zhX,zcn,zgU,zem] .lf))) [7,zF,zas,zhX,zcp,zdu,zha,zcJ] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zcp,zha,zem] .lf) [7,zF,zas,zhX,zfJ,zjH,zdu] (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zha,zjK] .lf)) [7,zF,zas,zhX,zfJ,zdu,zha,zgz] (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zha,zem] .lf) [7,zF,zas,zhX,zfJ,zdu,zjK] .lf))) [7,zF,zas,zhX,zfJ,zdu,zjN] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zjQ] .lf) [7,zF,zas,zhX,zfJ,zdu,zjM] (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zjO] .lf)) [7,zF,zas,zhX,zfJ,zdu,zjR] (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zcI] .lf) [7,zF,zas,zhX,zfJ,zdu,zgz] (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zem] .lf))) [7,zF,zas,zhX,zfJ,zdu,zfB] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zhc] .lf) [7,zF,zas,zhX,zfJ,zdu,zeo] (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zgE] .lf)) [7,zF,zas,zhX,zfJ,zdu,zes] (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdu,zeu] .lf) [7,zF,zas,zhX,zfJ,zdu,zgG] .lf))))
def t155 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdw,zem] .lf) [7,zF,zas,zhX,zfJ,zdF,zha,zem] (.nd .lf [7,zF,zas,zhX,zfJ,zdF,zem] .lf)) [7,zF,zas,zhX,zfJ,zdG,zem] (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zjK,zdS] .lf) [7,zF,zas,zhX,zfJ,zjK,ziT] (.nd .lf [7,zF,zas,zhX,zfJ,zjK,zja] .lf))) [7,zF,zas,zhX,zfJ,zdS,zgz] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdS,zem] .lf) [7,zF,zas,zhX,zfJ,zdS,zhc] (.nd .lf [7,zF,zas,zhX,zfJ,zdS,zeu] .lf)) [7,zF,zas,zhX,zfJ,zdS,zgG] (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zdS,zhf] .lf) [7,zF,zas,zhX,zfJ,ziT,zgz] .lf))) [7,zF,zas,zhX,zfJ,ziT,zgG] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zhX,zfJ,zja,zgz] .lf) [7,zF,zas,zhX,zfS,zdu,zha,zgz] (.nd .lf [7,zF,zas,zhX,zfS,zdu,zgw] .lf)) [7,zF,zas,zhX,zfS,zdu,zgz] (.nd (.nd .lf [7,zF,zas,zhX,zdu,zjK,zjx] .lf) [7,zF,zas,zhX,zdu,zjx,zem] .lf)) [7,zF,zas,zhX,zdu,zjx,zeu] (.nd (.nd (.nd .lf [7,zF,zas,zhX,zdS,zjx,zem] .lf) [7,zF,zas,zhY,zbB,zfJ,zdu] (.nd .lf [7,zF,zas,zii,zbB,zfJ,zdu] .lf)) [7,zF,zas,ziq,zbB,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,ziu,zbB,zfJ,zdu] .lf) [7,zF,zas,zhZ,zbB,zfJ,zdu] .lf))))
def t153 : BT := .nd t154 [7,zF,zas,zhX,zfJ,zdu,zhf] t155
def t149 : BT := .nd t150 [7,zF,zas,zhX,zdk,zfJ,zdu] t153
def t158 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zia,zbB,zfJ,ziT] .lf) [7,zF,zas,zib,zbB,zfJ,zdu] (.nd .lf [7,zF,zas,zib,zbB,zdu,zjx] .lf)) [7,zF,zas,zic,zbB,zfJ,zdu,zjW] (.nd (.nd .lf [7,zF,zas,zic,zbB,zfJ,zgU,ziT] .lf) [7,zF,zas,zic,zbB,zfJ,ziT] (.nd .lf [7,zF,zas,zic,zbB,zfJ,zja] .lf))) [7,zF,zas,zic,zbB,zdu,zgU,zjx] (.nd (.nd (.nd .lf [7,zF,zas,zic,zbB,zdu,zjx] .lf) [7,zF,zas,zid,zbB,zfJ,zdu] (.nd .lf [7,zF,zas,zie,zbB,zfJ,zdu] .lf)) [7,zF,zas,zie,zbB,zfJ,ziT] (.nd (.nd .lf [7,zF,zas,zil,zbB,zjk,zfJ] .lf) [7,zF,zas,zil,zbB,zhA,zdu] .lf))) [7,zF,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zil,zbB,zfJ,zdS] .lf) [7,zF,zas,zil,zbB,zfJ,ziT] (.nd .lf [7,zF,zas,zil,zbB,zfJ,zja] .lf)) [7,zF,zas,zil,zbB,zjx,ziT] (.nd (.nd .lf [7,zF,zas,zil,zcb,zfJ,zdu] .lf) [7,zF,zas,zil,zcb,zfJ,zdS] (.nd .lf [7,zF,zas,zil,zfJ,zdu,zjK] .lf))) [7,zF,zas,zil,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [7,zF,zas,zil,zfJ,zdu,zem] .lf) [7,zF,zas,zil,zfJ,zdu,zhc] (.nd .lf [7,zF,zas,zil,zfJ,zdu,zeu] .lf)) [7,zF,zas,zil,zfJ,zdu,zgG] (.nd (.nd .lf [7,zF,zas,zil,zfJ,zdS,zem] .lf) [7,zF,zas,zis,zbB,zfJ,zdu] .lf))))
def t159 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbm,ziz,zhA,zdu] .lf) [7,zF,zas,zbm,ziz,zfJ,zdu] (.nd .lf [7,zF,zas,zbt,ziz,zjk,zfJ] .lf)) [7,zF,zas,zbt,ziz,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,zbB,zbF,zfJ,zdu] .lf) [7,zF,zas,zbB,ziz,zjk,zfJ] (.nd .lf [7,zF,zas,zbB,ziz,zhA,zdu] .lf))) [7,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zbB,ziz,zfJ,zdu,zha] .lf) [7,zF,zas,zbB,ziz,zfJ,zdS] (.nd .lf [7,zF,zas,zbB,ziA,zfJ,zdu] .lf)) [7,zF,zas,zbB,zhh,zfJ,zdF,ziT] (.nd (.nd .lf [7,zF,zas,zbB,zhh,zfS,zdu,zjx] .lf) [7,zF,zas,zbB,zjj,zfJ] .lf))) [7,zF,zas,zbB,zjk,ziG,zfJ] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zjk,zfJ,zeF] .lf) [7,zF,zas,zbB,zjk,zfJ,zjx] (.nd .lf [7,zF,zas,zbB,zjk,zfJ,ziT] .lf)) [7,zF,zas,zbB,zjk,zfJ,zja] (.nd (.nd .lf [7,zF,zas,zbB,zjk,zfN] .lf) [7,zF,zas,zbB,zjq,zfJ,ziT] (.nd .lf [7,zF,zas,zbB,zhy,zdu] .lf))) [7,zF,zas,zbB,ziG,zhA,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zbB,ziG,zfJ,zdu] .lf) [7,zF,zas,zbB,ziG,zfJ,zdS] (.nd .lf [7,zF,zas,zbB,zhA,zdu,zeF] .lf)) [7,zF,zas,zbB,zhA,zdu,zjx] (.nd (.nd .lf [7,zF,zas,zbB,zhA,zdu,ziT] .lf) [7,zF,zas,zbB,zhA,zdu,zja] .lf))))
def t157 : BT := .nd t158 [7,zF,zas,zio,zbB,zfJ,ziT] t159
def t161 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,ziJ,zdu,zjx] .lf) [7,zF,zas,zbB,zcn,zfJ,zdA] (.nd .lf [7,zF,zas,zbB,zcn,zfJ,zha,ziT] .lf)) [7,zF,zas,zbB,zcn,zfN,zdu] (.nd (.nd .lf [7,zF,zas,zbB,zcn,zdu,zha,zjx] .lf) [7,zF,zas,zbB,zcn,zgU,ziT] (.nd .lf [7,zF,zas,zbB,zcn,zjx,ziT] .lf))) [7,zF,zas,zbB,zcC,zfJ,ziT] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zcp,zdu,zha,ziL] .lf) [7,zF,zas,zbB,zcp,zha,ziT] (.nd .lf [7,zF,zas,zbB,zez,zdu,zeF] .lf)) [7,zF,zas,zbB,zez,zdu,zjx] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zfN,zdu] .lf) [7,zF,zas,zbB,zfJ,zfN,zdu,zha] .lf))) [7,zF,zas,zbB,zfJ,zcO,zeF] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zcO,ziT] .lf) [7,zF,zas,zbB,zfJ,zdu,zdA] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zha,zeF] .lf)) [7,zF,zas,zbB,zfJ,zdu,zha,zjx] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zha,ziT] .lf) [7,zF,zas,zbB,zfJ,zdu,zeA] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zeD] .lf))) [7,zF,zas,zbB,zfJ,zdu,zeF] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zeN] .lf) [7,zF,zas,zbB,zfJ,zdu,zgL] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zeH] .lf)) [7,zF,zas,zbB,zfJ,zdu,zeO] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zgM] .lf) [7,zF,zas,zbB,zfJ,zdu,ziK] .lf))))
def t162 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjx,ziX] .lf) [7,zF,zas,zbB,zfJ,zdu,zjz,ziT] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjA] .lf)) [7,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjb] .lf) [7,zF,zas,zbB,zfJ,zdu,ziU] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjW] .lf))) [7,zF,zas,zbB,zfJ,zdu,ziY] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zja] .lf) [7,zF,zas,zbB,zfJ,zdu,zjC] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjY] .lf)) [7,zF,zas,zbB,zfJ,zdu,zeK] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zeP] .lf) [7,zF,zas,zbB,zfJ,zdu,zgN] .lf))) [7,zF,zas,zbB,zfJ,zdu,zjE] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zjd] .lf) [7,zF,zas,zbB,zfJ,zdu,zkl] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zeL] .lf)) [7,zF,zas,zbB,zfJ,zdu,zkr] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zks] .lf) [7,zF,zas,zbB,zfJ,zdu,zkt] .lf)) [7,zF,zas,zbB,zfJ,zdu,zje] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zkw] .lf) [7,zF,zas,zbB,zfJ,zdu,zjF] (.nd .lf [7,zF,zas,zbB,zfJ,zdu,zkx] .lf)) [7,zF,zas,zbB,zfJ,zdA] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdA,zha] .lf) [7,zF,zas,zbB,zfJ,zdA,ziT] .lf))))
def t160 : BT := .nd t161 [7,zF,zas,zbB,zfJ,zdu,zjx] t162
def t156 : BT := .nd t157 [7,zF,zas,zbB,zhA,zdA] t160
def t148 : BT := .nd t149 [7,zF,zas,zia,zbB,zfJ,zdu] t156
def t132 : BT := .nd t133 [7,zF,zas,zhX,zbB,zfJ,zha,ziT] t148
def t167 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdC] .lf) [7,zF,zas,zbB,zfJ,zdD] (.nd .lf [7,zF,zas,zbB,zfJ,zgY,zdF] .lf)) [7,zF,zas,zbB,zfJ,zdF,zjx,ziT] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdF,ziT] .lf) [7,zF,zas,zbB,zfJ,zdL,ziT] (.nd .lf [7,zF,zas,zbB,zfJ,zdM] .lf))) [7,zF,zas,zbB,zfJ,zdS,zeF] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdS,zjx] .lf) [7,zF,zas,zbB,zfJ,zdS,ziT] (.nd .lf [7,zF,zas,zbB,zfJ,zdS,zjW] .lf)) [7,zF,zas,zbB,zfJ,zdS,zja] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdS,zjC] .lf) [7,zF,zas,zbB,zfJ,zdS,zjY] .lf))) [7,zF,zas,zbB,zfJ,zdS,zjE] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zdS,zjd] .lf) [7,zF,zas,zbB,zfJ,zdS,zje] (.nd .lf [7,zF,zas,zbB,zfJ,zdU] .lf)) [7,zF,zas,zbB,zfJ,zeF,ziT] (.nd (.nd .lf [7,zF,zas,zbB,zfJ,zeF,zja] .lf) [7,zF,zas,zbB,zfJ,zeN,ziT] (.nd .lf [7,zF,zas,zbB,zfJ,zeG,ziT] .lf))) [7,zF,zas,zbB,zfN,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfN,zdu,zha] .lf) [7,zF,zas,zbB,zfN,zdS] (.nd .lf [7,zF,zas,zbB,zfO,zdu] .lf)) [7,zF,zas,zbB,zfP,zdu] (.nd (.nd .lf [7,zF,zas,zbB,zfQ,zdu] .lf) [7,zF,zas,zbB,zfS,zdu,zgY] .lf))))
def t168 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbB,zfS,zdu,zjx] .lf) [7,zF,zas,zbB,zfS,zdu,zjx,ziT] (.nd .lf [7,zF,zas,zbB,zdu,zeF,zjx] .lf)) [7,zF,zas,zbB,zdu,zgL,zjx] (.nd (.nd .lf [7,zF,zas,zbB,zdu,zeG,zjx] .lf) [7,zF,zas,zbB,zeF,zjx,ziT] (.nd .lf [7,zF,zas,zbF,zbK,zfJ,zdu] .lf))) [7,zF,zas,zbF,zcn,zfJ,zdu] (.nd (.nd (.nd .lf [7,zF,zas,zbF,zfJ,zdu] .lf) [7,zF,zas,zdh,zfJ,zdu] (.nd .lf [7,zF,zas,zfk,zfJ,zdu] .lf)) [7,zF,zas,zbH,zfJ,zdu] (.nd (.nd .lf [7,zF,zas,zbI,zfJ,zdu] .lf) [7,zF,zas,zbK,ziz,zfJ,zdu] .lf))) [7,zF,zas,zbR,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zbS,zfJ,zdu] .lf) [7,zF,zas,ziz,zcb,zfJ,zdu] (.nd .lf [7,zF,zas,ziz,zcb,zfJ,zdS] .lf)) [7,zF,zas,ziz,zfJ,zdu,zjK] (.nd (.nd .lf [7,zF,zas,ziz,zfJ,zdu,zjL] .lf) [7,zF,zas,ziz,zfJ,zdu,zgz] (.nd .lf [7,zF,zas,ziz,zfJ,zdu,zem] .lf))) [7,zF,zas,ziz,zfJ,zdu,zhc] (.nd (.nd (.nd .lf [7,zF,zas,ziz,zfJ,zdu,zeu] .lf) [7,zF,zas,ziz,zfJ,zdu,zgG] (.nd .lf [7,zF,zas,ziz,zfJ,zdS,zem] .lf)) [7,zF,zas,ziz,zfJ,zdS,zeu] (.nd (.nd .lf [7,zF,zas,ziz,zdu,zgh,zgz] .lf) [7,zF,zas,zjk,zfJ,ziT,zem] .lf))))
def t166 : BT := .nd t167 [7,zF,zas,zbB,zfS,zdu,zha,zjE] t168
def t170 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zcb,zfJ,zdu,zeF] .lf) [7,zF,zas,zcb,zfJ,zdu,zjx] (.nd .lf [7,zF,zas,zcb,zfJ,zdu,ziT] .lf)) [7,zF,zas,zcb,zfJ,zdu,zjW] (.nd (.nd .lf [7,zF,zas,zcb,zfJ,zdu,zja] .lf) [7,zF,zas,zcb,zfJ,zdu,zjC] (.nd .lf [7,zF,zas,zcb,zfJ,zdu,zjE] .lf))) [7,zF,zas,zcb,zfJ,zdu,zjd] (.nd (.nd (.nd .lf [7,zF,zas,zcb,zfJ,zdu,zje] .lf) [7,zF,zas,zcb,zfJ,zdu,zjF] (.nd .lf [7,zF,zas,zcb,zfJ,zdS,ziT] .lf)) [7,zF,zas,zcb,zfN,zdu] (.nd (.nd .lf [7,zF,zas,ziG,zfJ,zdu,zgz] .lf) [7,zF,zas,ziG,zfJ,zdu,zem] .lf))) [7,zF,zas,ziG,zfJ,zdu,zeu] (.nd (.nd (.nd (.nd .lf [7,zF,zas,ziG,zfJ,zdu,zgG] .lf) [7,zF,zas,zcC,zfJ,ziT,zgz] (.nd .lf [7,zF,zas,zfJ,zdu,zjJ] .lf)) [7,zF,zas,zfJ,zdu,zjK,zeF] (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zjK,zjx] .lf) [7,zF,zas,zfJ,zdu,zjK,ziT] (.nd .lf [7,zF,zas,zfJ,zdu,zeF,zgz] .lf))) [7,zF,zas,zfJ,zdu,zeF,zem] (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zeF,zeu] .lf) [7,zF,zas,zfJ,zdu,zeF,zgG] (.nd .lf [7,zF,zas,zfJ,zdu,zjx,zgz] .lf)) [7,zF,zas,zfJ,zdu,zjx,zem] (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zjx,zeu] .lf) [7,zF,zas,zfJ,zdu,zjx,zgG] .lf))))
def t171 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdu,ziT,zem] .lf) [7,zF,zas,zfJ,zdu,ziT,zhc] (.nd .lf [7,zF,zas,zfJ,zdu,ziT,zeu] .lf)) [7,zF,zas,zfJ,zdu,ziT,zgG] (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zjW,zem] .lf) [7,zF,zas,zfJ,zdu,zja,zgz] (.nd .lf [7,zF,zas,zfJ,zdu,zja,zem] .lf))) [7,zF,zas,zfJ,zdu,zja,zeu] (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zjC,zgz] .lf) [7,zF,zas,zfJ,zdu,zjC,zem] (.nd .lf [7,zF,zas,zfJ,zdu,zjC,zgG] .lf)) [7,zF,zas,zfJ,zdu,zgz,zjE] (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zgz,zjd] .lf) [7,zF,zas,zfJ,zdu,zgz,zkl] .lf))) [7,zF,zas,zfJ,zdu,zgz,zjF] (.nd (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zgA] .lf) [7,zF,zas,zfJ,zdu,zem,zjE] (.nd .lf [7,zF,zas,zfJ,zdu,zem,zjd] .lf)) [7,zF,zas,zfJ,zdu,zem,zkl] (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zem,zje] .lf) [7,zF,zas,zfJ,zdu,zhc,zjE] .lf)) [7,zF,zas,zfJ,zdu,zhc,zjd] (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdu,zeo] .lf) [7,zF,zas,zfJ,zdu,zjE,zgG] (.nd .lf [7,zF,zas,zfJ,zdu,zjd,zeu] .lf)) [7,zF,zas,zfJ,zdu,zeu,zje] (.nd (.nd .lf [7,zF,zas,zfJ,zdA,zjK] .lf) [7,zF,zas,zfJ,zdA,zgz] .lf))))
def t169 : BT := .nd t170 [7,zF,zas,zfJ,zdu,ziT,zgz] t171
def t165 : BT := .nd t166 [7,zF,zas,zcb,ziG,zfJ,zdu] t169
def t174 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zas,zfJ,zdF,zeo] .lf) [7,zF,zas,zfJ,zdS,ziT,zem] (.nd .lf [7,zF,zas,zfJ,zdS,ziT,zeu] .lf)) [7,zF,zas,zfJ,zdS,zja,zem] (.nd (.nd .lf [7,zF,zas,zfJ,zdS,zja,zeu] .lf) [7,zF,zas,zfN,zdu,zjK] (.nd .lf [7,zF,zas,zfN,zdu,zgz] .lf))) [7,zF,zas,zfN,zdu,zgA] (.nd (.nd (.nd .lf [7,zF,zas,zfN,zdu,zem] .lf) [7,zF,zas,zfS,zdu,zgA] (.nd .lf [7,zF,zas,zdu,zgh,zjx,zgz] .lf)) [7,zF,zaL,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zF,zaT,zhX,zbB,zfJ,zdu] .lf) [7,zF,zcY,zhX,zbB,zfJ,zdu] .lf))) [7,zF,zeY,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zat,zhX,zbB,zfJ,zdu] .lf) [7,zF,zau,zhX,zbB,zfJ,zdu] (.nd .lf [7,zF,zav,zhX,zbB,zfJ,zdu] .lf)) [7,zF,zaw,zbB,zfJ,zdu] (.nd (.nd .lf [7,zF,zay,zhX,zbB,zfJ,zdu] .lf) [7,zF,zay,zbB,zfJ,zdS] (.nd .lf [7,zF,zaD,zhX,zbB,zjk,zfJ] .lf))) [7,zF,zaD,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [7,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [7,zF,zaD,zhX,zbB,zfJ,ziT] (.nd .lf [7,zF,zaD,zhX,zbB,zdu,zjx] .lf)) [7,zF,zaD,zhX,zfJ,zdu,zjK] (.nd (.nd .lf [7,zF,zaD,zhX,zfJ,zdu,zgz] .lf) [7,zF,zaD,zhX,zfJ,zdu,zem] .lf))))
def t175 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zaD,zio,zbB,zfJ,ziT] .lf) [7,zF,zaD,zbB,ziz,zfJ,zdu] (.nd .lf [7,zF,zaD,zbB,zfJ,zdu,zeF] .lf)) [7,zF,zaD,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [7,zF,zaD,zbB,zfJ,zdu,ziT] .lf) [7,zF,zaD,zbB,zfJ,zdu,zks] (.nd .lf [7,zF,zaD,zbB,zfJ,zdA] .lf))) [7,zF,zaD,zbB,zfJ,zdM] (.nd (.nd (.nd .lf [7,zF,zaD,zbB,zfN,zdu] .lf) [7,zF,zaD,zbF,zfJ,zdu] (.nd .lf [7,zF,zaD,zbS,zfJ,zdu] .lf)) [7,zF,zaU,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zF,zda,zhX,zbB,zfJ,zdu] .lf) [7,zF,zfa,zhX,zbB,zfJ,zdu] .lf))) [7,zF,zex,zhX,zbB,zfJ] (.nd (.nd (.nd (.nd .lf [7,zF,zex,zbB,zfJ,zdu] .lf) [7,zF,zba,zbB,zcj,zfJ,zdu] (.nd .lf [7,zF,zhV,zbB,zdr,zfJ] .lf)) [7,zF,zhV,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [7,zF,zhX,zbf,zbB,zfJ,zdu] .lf) [7,zF,zhX,zil,zcb,zfJ,zdu] (.nd .lf [7,zF,zhX,zil,zcb,zfJ,zja] .lf))) [7,zF,zhX,zil,zcb,zdu,zjx] (.nd (.nd (.nd .lf [7,zF,zhX,zil,zfJ,zdu,zeu] .lf) [7,zF,zhX,zil,zfJ,zdu,zgG] (.nd .lf [7,zF,zhX,zil,zfJ,zdS,zem] .lf)) [7,zF,zhX,zbx,zfJ,zdu,zkb] (.nd (.nd .lf [7,zF,zhX,zhw,zbB,zfJ,zdu] .lf) [7,zF,zhX,zbB,zhh,zfJ,zdu,zgl] .lf))))
def t173 : BT := .nd t174 [7,zF,zaD,zil,zbB,zfJ,ziT] t175
def t177 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zjk,zcb,zfJ] .lf) [7,zF,zhX,zbB,zjk,zfJ,zgh] (.nd .lf [7,zF,zhX,zbB,zjk,zfJ,zkb] .lf)) [7,zF,zhX,zbB,zcb,zhA,zdu] (.nd (.nd .lf [7,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [7,zF,zhX,zbB,zcb,zfJ,ziT] (.nd .lf [7,zF,zhX,zbB,zcb,zdu,zjx] .lf))) [7,zF,zhX,zbB,zhA,zdu,zgh] (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zhA,zdu,zkb] .lf) [7,zF,zhX,zbB,zjm,zfJ,zdS] (.nd .lf [7,zF,zhX,zbB,zcj,zfJ,zdu] .lf)) [7,zF,zhX,zbB,zcj,zfJ,ziT] (.nd (.nd .lf [7,zF,zhX,zbB,zcj,zdu,zjx] .lf) [7,zF,zhX,zbB,zdr,zfJ,zkb] .lf))) [7,zF,zhX,zbB,zcp,zdu,zha,zcA] (.nd (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,zjH,zdu] .lf) [7,zF,zhX,zbB,zfJ,zdu,zha,zcy] (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zha,zgh] .lf)) [7,zF,zhX,zbB,zfJ,zdu,zcy] (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [7,zF,zhX,zbB,zfJ,zdu,zgl] (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zgv] .lf))) [7,zF,zhX,zbB,zfJ,zdu,zjZ] (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [7,zF,zhX,zbB,zfJ,zdu,zkc] (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zki] .lf)) [7,zF,zhX,zbB,zfJ,zdu,zkf] (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,zdu,zkj] .lf) [7,zF,zhX,zbB,zfJ,zdu,zgG] .lf))))
def t178 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,zdS,zkb] .lf) [7,zF,zhX,zbB,zfJ,zgh,ziT] (.nd .lf [7,zF,zhX,zbB,zfJ,zgl,ziT] .lf)) [7,zF,zhX,zbB,zfJ,ziS] (.nd (.nd .lf [7,zF,zhX,zbB,zfJ,ziT,zkb] .lf) [7,zF,zhX,zbB,zfJ,ziT,zgG] (.nd .lf [7,zF,zhX,zbB,zfJ,zja,zkb] .lf))) [7,zF,zhX,zbB,zfS,zdu,zdS,zgh] (.nd (.nd (.nd .lf [7,zF,zhX,zbB,zdu,zgU,zha,zgh] .lf) [7,zF,zhX,zbB,zdu,zgU,zgh] (.nd .lf [7,zF,zhX,zbB,zdu,zgU,zgG] .lf)) [7,zF,zhX,zbB,zdu,zjx,zkb] (.nd (.nd .lf [7,zF,zhX,zbR,zcb,zfJ,zdu] .lf) [7,zF,zhX,ziz,zcb,zfJ,zdu] .lf))) [7,zF,zhX,ziz,zcj,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,zF,zhX,ziz,zfJ,zdu,zgG] .lf) [7,zF,zhX,zcb,zfJ,zdu,zjK] (.nd .lf [7,zF,zhX,zcb,zfJ,zdu,zgh] .lf)) [7,zF,zhX,zcb,zfJ,zdu,zjC] (.nd (.nd .lf [7,zF,zhX,zcb,zfJ,zdu,zkb] .lf) [7,zF,zhX,zcb,zfJ,zdu,zgz] .lf)) [7,zF,zhX,zcb,zfJ,zdu,zjE] (.nd (.nd (.nd .lf [7,zF,zhX,zcb,zdu,zgU,zgz] .lf) [7,zF,zhX,zcb,zdu,zgh,zjx] (.nd .lf [7,zF,zhX,zcb,zdu,zjx,zjC] .lf)) [7,zF,zhX,zcb,zdu,zjx,zgz] (.nd (.nd .lf [7,zF,zhX,zfJ,zdu,zjK,zgh] .lf) [7,zF,zhX,zfJ,zdu,zjK,zkb] .lf))))
def t176 : BT := .nd t177 [7,zF,zhX,zbB,zfJ,zdu,zgI] t178
def t172 : BT := .nd t173 [7,zF,zhX,zbB,zhh,zdu,zgU,zgh] t176
def t164 : BT := .nd t165 [7,zF,zas,zfJ,zdA,zeo] t172
def t182 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zhX,zfJ,zdu,zgh,zem] .lf) [7,zF,zhX,zfJ,zdu,zgh,zeu] (.nd .lf [7,zF,zhX,zfJ,zdu,zgh,zgG] .lf)) [7,zF,zhX,zfJ,zdu,zgh,zhf] (.nd (.nd .lf [7,zF,zhX,zfJ,zdu,zjC,zgG] .lf) [7,zF,zhX,zfJ,zdu,zkb,zgz] (.nd .lf [7,zF,zhX,zfJ,zdu,zkb,zem] .lf))) [7,zF,zhX,zfJ,zdu,zgz,zgG] (.nd (.nd (.nd .lf [7,zF,zhX,zfJ,zdu,zgz,zgI] .lf) [7,zF,zhX,zfJ,zdu,zjE,zgG] (.nd .lf [7,zF,zhX,zfJ,zdS,zgh,zem] .lf)) [7,zF,zhX,zdu,zha,zgh,zgz] (.nd (.nd .lf [7,zF,zhX,zdu,zha,zgh,zhc] .lf) [7,zF,zhX,zdu,zha,zgl,zgz] .lf))) [7,zF,zhX,zdu,zgh,zjx,zgz] (.nd (.nd (.nd (.nd .lf [7,zF,zil,zil,zcb,zfJ,zdu] .lf) [7,zF,zil,zbB,zcb,zfJ,zdu] (.nd .lf [7,zF,zil,zbB,zcb,zfJ,zdS] .lf)) [7,zF,zil,zbB,zcb,zfJ,ziT] (.nd (.nd .lf [7,zF,zil,zbB,zfJ,zdu,zgh] .lf) [7,zF,zil,zbB,zfJ,zdu,zeH] (.nd .lf [7,zF,zil,zbB,zfJ,zdu,zkb] .lf))) [7,zF,zil,zbB,zfJ,zdu,zgG] (.nd (.nd (.nd .lf [7,zF,zil,zbB,zfJ,zgh,ziT] .lf) [7,zF,zil,zbB,zdu,zgh,zgz] (.nd .lf [7,zF,zil,ziz,zcb,zfJ,zdu] .lf)) [7,zF,zil,zcb,zcb,zfJ,zdu] (.nd (.nd .lf [7,zF,zil,zcb,ziG,zfJ,zdu] .lf) [7,zF,zil,zcb,zfJ,zfJ,zdu] .lf))))
def t183 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zil,zcb,zfJ,zdu,zdu] .lf) [7,zF,zil,zcb,zfJ,zdu,zdS] (.nd .lf [7,zF,zil,zcb,zfJ,zdu,zjx] .lf)) [7,zF,zil,zcb,zfJ,zdu,zem] (.nd (.nd .lf [7,zF,zil,zcb,zfJ,zdu,zeu] .lf) [7,zF,zil,zcb,zfJ,zdu,zgG] (.nd .lf [7,zF,zil,zfJ,zdu,zgh,zgz] .lf))) [7,zF,zil,zfJ,zdu,zgh,zgG] (.nd (.nd (.nd .lf [7,zF,zil,zfJ,zdu,zgG] .lf) [7,zF,zbB,ziz,zcb,zfJ,zdu] (.nd .lf [7,zF,zbB,ziz,zfJ,zdu,zgh] .lf)) [7,zF,zbB,ziz,zfJ,zdu,zkb] (.nd (.nd .lf [7,zF,zbB,ziz,zfJ,zdu,zgG] .lf) [7,zF,zbB,zcb,ziG,zfJ,zdu] .lf))) [7,zF,zbB,zcb,zfJ,zdu,zeF] (.nd (.nd (.nd (.nd .lf [7,zF,zbB,zcb,zfJ,zdu,zjx] .lf) [7,zF,zbB,zcb,zfJ,zdu,ziT] (.nd .lf [7,zF,zbB,zcb,zfJ,zdu,zjW] .lf)) [7,zF,zbB,zcb,zfJ,zdu,zja] (.nd (.nd .lf [7,zF,zbB,zcb,zfJ,zdu,zjC] .lf) [7,zF,zbB,zcb,zfJ,zdu,zjE] (.nd .lf [7,zF,zbB,zcb,zfJ,zdu,zjd] .lf))) [7,zF,zbB,zcb,zfJ,zdu,zje] (.nd (.nd (.nd .lf [7,zF,zbB,zcb,zfJ,zdu,zjF] .lf) [7,zF,zbB,zcb,zfN,zdu] (.nd .lf [7,zF,zbB,ziG,zfJ,zdu,zgh] .lf)) [7,zF,zbB,ziG,zfJ,zdu,zgG] (.nd (.nd .lf [7,zF,zbB,zfJ,zdu,zgh,zeF] .lf) [7,zF,zbB,zfJ,zdu,zgh,zjx] .lf))))
def t181 : BT := .nd t182 [7,zF,zil,zcb,zfJ,zdu] t183
def t185 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,zbB,zfJ,zdu,zgh,zja] .lf) [7,zF,zbB,zfJ,zdu,zgh,zjC] (.nd .lf [7,zF,zbB,zfJ,zdu,zgh,zjY] .lf)) [7,zF,zbB,zfJ,zdu,zgh,zjE] (.nd (.nd .lf [7,zF,zbB,zfJ,zdu,zgh,zjd] .lf) [7,zF,zbB,zfJ,zdu,zgh,zjF] (.nd .lf [7,zF,zbB,zfJ,zdu,zeF,zkb] .lf))) [7,zF,zbB,zfJ,zdu,zeF,zgG] (.nd (.nd (.nd .lf [7,zF,zbB,zfJ,zdu,ziS] .lf) [7,zF,zbB,zfJ,zdu,zjx,zkb] (.nd .lf [7,zF,zbB,zfJ,zdu,zjx,zgG] .lf)) [7,zF,zbB,zfJ,zdu,ziT,zkb] (.nd (.nd .lf [7,zF,zbB,zfJ,zdu,ziT,zgG] .lf) [7,zF,zbB,zfJ,zdu,zjC,zgG] .lf))) [7,zF,zbB,zfJ,zdu,zjE,zgG] (.nd (.nd (.nd (.nd .lf [7,zF,zbB,zfJ,zdA,zgh] .lf) [7,zF,zbB,zfJ,zdA,zkb] (.nd .lf [7,zF,zbB,zfJ,zdS,zgh,ziT] .lf)) [7,zF,zbB,zfN,zdu,zgk] (.nd (.nd .lf [7,zF,zbB,zfN,zdu,zkb] .lf) [7,zF,zbB,zdu,zha,zgh,zjx] (.nd .lf [7,zF,zbB,zdu,zha,zgh,zjW] .lf))) [7,zF,zbB,zdu,zha,zgl,zjx] (.nd (.nd (.nd .lf [7,zF,zbB,zdu,zgh,zjx,zgz] .lf) [7,zF,zbF,zcg,zfJ,zdu] (.nd .lf [7,zF,zbF,zfJ,zdu,zkb] .lf)) [7,zF,zbK,ziz,zcj,zfJ,zdu] (.nd (.nd .lf [7,zF,ziz,ziz,zcb,zfJ,zdu] .lf) [7,zF,ziz,zcb,zcb,zfJ,zdu] .lf))))
def t186 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zF,ziz,zcb,zcj,zfJ,zdu] .lf) [7,zF,ziz,zcb,zfJ,zfJ,zdu] (.nd .lf [7,zF,ziz,zcb,zfJ,zdu] .lf)) [7,zF,ziz,zcb,zfJ,zdu,zdu] (.nd (.nd .lf [7,zF,ziz,zcb,zfJ,zdu,zjx] .lf) [7,zF,ziz,zcb,zfJ,zdu,ziT] (.nd .lf [7,zF,ziz,zcb,zfJ,zdu,zeu] .lf))) [7,zF,ziz,zcb,zfJ,zdu,zgG] (.nd (.nd (.nd .lf [7,zF,ziz,zfJ,zdu,zgh,zgz] .lf) [7,zF,ziz,zfJ,zdu,zgz,zgG] (.nd .lf [7,zF,zcb,zfJ,zdu,zgh,zjx] .lf)) [7,zF,zcb,zfJ,zdu,zgh,zjC] (.nd (.nd .lf [7,zF,zcb,zfJ,zdu,zjx,zjC] .lf) [7,zF,zcb,zfJ,zdu,zjx,zgz] .lf))) [7,zF,zcb,zfJ,zdu,zjx,zjE] (.nd (.nd (.nd (.nd .lf [7,zF,zcb,zfJ,zdu,zgz,zjE] .lf) [7,zF,zfJ,zdu,zgh,zjC,zgG] (.nd .lf [7,zF,zfJ,zdu,zjC,zgG] .lf)) [7,zF,zfJ,zdu,zkb,zem,zjd] (.nd (.nd .lf [7,zF,zfJ,zdu,zgz,zjE,zgG] .lf) [7,zF,zfJ,zdu,zjE,zgG] .lf)) [7,zS,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [7,zaI,zas,zhX,zbB,zfJ,zdu] .lf) [7,zaP,zas,zhX,zbB,zfJ,zdu] (.nd .lf [7,zcU,zas,zhX,zbB,zfJ,zdu] .lf)) [7,zeT,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zH,zas,zbK,ziz,zfJ,zdu] .lf) [7,zI,zaD,zhX,zbK,zfJ,zdu] .lf))))
def t184 : BT := .nd t185 [7,zF,ziz,zcb,ziG,zfJ,zdu] t186
def t180 : BT := .nd t181 [7,zF,zbB,zfJ,zdu,zgh,ziT] t184
def t189 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zJ,zaD,zhX,zbB,zfJ,zdu] .lf) [7,zM,zaD,zhX,zbB,zfJ,zdF] (.nd .lf [7,zN,zas,zhX,zbB,zfJ,zdu] .lf)) [7,zY,zZ,zas,zbB,zfJ,zdu] (.nd (.nd .lf [7,zY,zZ,zaD,zbB,zfJ,zdu] .lf) [7,zY,zas,zbB,zfJ,zdu,zkm] (.nd .lf [7,zY,zaD,zic,zbB,zfJ,zdu] .lf))) [7,zY,zaD,zbB,zfJ,zdu,zdF,zha] (.nd (.nd (.nd .lf [7,zY,zaD,zbB,zfJ,zdu,zkm] .lf) [7,zY,zaD,zfJ,zdF,zem] (.nd .lf [7,zZ,zas,zhX,zbB,zfJ,zdu] .lf)) [7,zZ,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zad,zaf,zhX,zbB,zfJ,zdu] .lf) [7,zad,zaf,zhX,zbB,zfJ,ziT] .lf))) [7,zad,zaf,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd (.nd .lf [7,zae,zaD,zbB,zfJ,zdF] .lf) [7,zaf,zhX,zbB,zfJ,ziT] (.nd .lf [7,zaf,zbB,zfJ,zdu,ziT] .lf)) [7,zar,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zar,zhX,zbB,zfJ,zdu,zkm] .lf) [7,zas,zas,zbK,ziz,zfJ,zdu] (.nd .lf [7,zas,zaD,zhX,zbB,zfJ,zdu,zha] .lf))) [7,zas,zaD,zic,zbB,zfJ,ziT] (.nd (.nd (.nd .lf [7,zas,zaZ,zbb,zhX,zfJ,zdu] .lf) [7,zas,zba,zbb,zbB,zfJ,zdu] (.nd .lf [7,zas,zba,zbB,zbK,zfJ,zdu] .lf)) [7,zas,zbb,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [7,zas,zhX,zbB,zbK,zjk,zfJ] .lf) [7,zas,zhX,zbB,zbK,zhA,zdu] .lf))))
def t190 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zas,zhX,zbB,zbK,zfJ,zdS] .lf) [7,zas,zhX,zbB,zbK,zfJ,ziT] (.nd .lf [7,zas,zhX,zbB,zbK,zfJ,zja] .lf)) [7,zas,zhX,zbB,zbK,zdu,zjx] (.nd (.nd .lf [7,zas,zhX,zbB,zjk,zfJ,zkm] .lf) [7,zas,zhX,zbB,zhA,zdu,zkm] (.nd .lf [7,zas,zhX,zbB,zcp,zcs,zdu,zha] .lf))) [7,zas,zhX,zbB,zfJ,zcs,zdu] (.nd (.nd (.nd .lf [7,zas,zhX,zbB,zfJ,zcs,zdu,zha] .lf) [7,zas,zhX,zbB,zfJ,zfS,zdu,zdF] (.nd .lf [7,zas,zhX,zbB,zfJ,zfS,zdF,ziT] .lf)) [7,zas,zhX,zbB,zfJ,zdu,zjI] (.nd (.nd .lf [7,zas,zhX,zbB,zfJ,zdu,zkm] .lf) [7,zas,zhX,zbB,zfJ,zdu,zko] .lf))) [7,zas,zhX,zbB,zfJ,zdS,zkm] (.nd (.nd (.nd (.nd .lf [7,zas,zhX,zbB,zfJ,ziT,zkm] .lf) [7,zas,zhX,zbB,zfJ,zja,zkm] (.nd .lf [7,zas,zhX,zbB,zfS,zdu,zdF,zjx] .lf)) [7,zas,zhX,zbB,zfS,zgU,zdF] (.nd (.nd .lf [7,zas,zhX,zbB,zdu,zjx,zkm] .lf) [7,zas,zhX,zbK,ziz,zfJ,zdu] .lf)) [7,zas,zhX,zbK,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [7,zas,zhX,zbK,zfJ,zdu,zjT] .lf) [7,zas,zhX,zcb,zfJ,zdu,zkm] (.nd .lf [7,zas,zhX,zfJ,zdu,zjK,zkm] .lf)) [7,zas,zhX,zfJ,zdu,zgz,zkm] (.nd (.nd .lf [7,zas,zhX,zfJ,zdu,zem,zkm] .lf) [7,zas,zhX,zfJ,zdu,zhc,zkm] .lf))))
def t188 : BT := .nd t189 [7,zas,zhX,zbB,zbK,zfJ,zdu] t190
def t192 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zas,zic,zfS,ziT,zgz] .lf) [7,zas,zil,zbB,zbK,zfJ,zdu] (.nd .lf [7,zas,zil,zbB,zfJ,zdu,zkm] .lf)) [7,zas,zil,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [7,zas,zbB,zbK,ziz,zfJ,zdu] .lf) [7,zas,zbB,zbK,ziG,zfJ,zdu] (.nd .lf [7,zas,zbB,zbK,zfJ,zdu,zeF] .lf))) [7,zas,zbB,zbK,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [7,zas,zbB,zbK,zfJ,zdu,ziT] .lf) [7,zas,zbB,zbK,zfJ,zdu,zjW] (.nd .lf [7,zas,zbB,zbK,zfJ,zdu,zja] .lf)) [7,zas,zbB,zbK,zfJ,zdu,zjC] (.nd (.nd .lf [7,zas,zbB,zbK,zfN,zdu] .lf) [7,zas,zbB,ziz,zfJ,zdu,zkm] .lf))) [7,zas,zbB,ziG,zfJ,zdu,zkm] (.nd (.nd (.nd (.nd .lf [7,zas,zbB,zfJ,zfS,zdA,zdF] .lf) [7,zas,zbB,zfJ,zdu,zeF,zkm] (.nd .lf [7,zas,zbB,zfJ,zdu,zjx,zkm] .lf)) [7,zas,zbB,zfJ,zdu,ziT,zkm] (.nd (.nd .lf [7,zas,zbB,zfJ,zdu,zja,zkm] .lf) [7,zas,zbB,zfJ,zdu,zjd,zkm] (.nd .lf [7,zas,zbB,zfJ,zdu,zkm,zks] .lf))) [7,zas,zbB,zfJ,zdu,zkm,zkt] (.nd (.nd (.nd .lf [7,zas,zbB,zfJ,zdu,zkm,zkw] .lf) [7,zas,zbB,zfJ,zdA,zkm] (.nd .lf [7,zas,zbB,zfN,zfS,zdu,zdF] .lf)) [7,zas,zbB,zfN,zdu,zkm] (.nd (.nd .lf [7,zas,zbB,zfS,zdF,zjW] .lf) [7,zas,zbF,zfJ,zdu,zkm] .lf))))
def t193 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zas,zbK,ziz,ziz,zfJ,zdu] .lf) [7,zas,zbK,ziz,ziD,zfJ,zdu] (.nd .lf [7,zas,zbK,ziz,zcb,zfJ,zdu] .lf)) [7,zas,zbK,ziz,ziG,zfJ,zdu] (.nd (.nd .lf [7,zas,zbK,ziz,zfJ,zfJ,zdu] .lf) [7,zas,zbK,ziz,zfJ,zdu] (.nd .lf [7,zas,zbK,ziz,zfJ,zdu,zdu] .lf))) [7,zas,zbK,ziz,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [7,zas,zfl,ziz,zfJ,zdu] .lf) [7,zaD,zhX,zic,zbB,zfJ,zdu] (.nd .lf [7,zaD,zhX,zbB,zbK,zfJ,zdu] .lf)) [7,zaD,zhX,zbB,ziD,zfJ,zdu] (.nd (.nd .lf [7,zaD,zhX,zbB,zhh,zfJ,zdu,zdF] .lf) [7,zaD,zhX,zbB,zcp,zfJ,zdu,zha] .lf))) [7,zaD,zhX,zbB,zcp,zdu,zha] (.nd (.nd (.nd (.nd .lf [7,zaD,zhX,zbB,zfJ,zfS,zdu,zdS] .lf) [7,zaD,zhX,zbB,zfJ,zdu,zdF] (.nd .lf [7,zaD,zhX,zbB,zfJ,zdu,zdF,zha] .lf)) [7,zaD,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [7,zaD,zhX,zhA,zfJ,zdF,zem] .lf) [7,zaD,zhX,zcp,zfJ,zdF,zem] .lf)) [7,zaD,zhX,zfJ,zdF,zha,zem] (.nd (.nd (.nd .lf [7,zaD,zbB,zhA,zfJ,zdF,ziT] .lf) [7,zaD,zbB,zcp,zfJ,zdF,ziT] (.nd .lf [7,zaD,zbB,zfJ,zdu,zkm,zks] .lf)) [7,zaD,zbB,zfJ,zdu,zks] (.nd (.nd .lf [7,zaD,zbB,zfJ,zdA,zdF] .lf) [7,zaD,zbB,zfJ,zdF,zha,ziT] .lf))))
def t191 : BT := .nd t192 [7,zas,zbK,zbK,ziz,zfJ,zdu] t193
def t187 : BT := .nd t188 [7,zas,zhX,zfJ,zdu,zkm,zeu] t191
def t179 : BT := .nd t180 [7,zJ,zas,zhX,zbB,zfJ,zdu] t187
def t163 : BT := .nd t164 [7,zF,zhX,zfJ,zdu,zgh,zgz] t179
def t131 : BT := .nd t132 [7,zF,zas,zbB,zfJ,zdB] t163
def t199 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,zhX,zic,zbB,zfJ,zdu,zgl] .lf) [7,zhX,zbB,zbK,zcb,zfJ,zdu] (.nd .lf [7,zhX,zbB,zbK,zcj,zfJ,zdu] .lf)) [7,zhX,zbB,zbK,zfJ,zdu,zgh] (.nd (.nd .lf [7,zhX,zbB,zbK,zfJ,zdu,zkb] .lf) [7,zhX,zbB,ziD,zcj,zfJ,zdu] (.nd .lf [7,zhX,zbB,zcb,zfJ,zdu,zkm] .lf))) [7,zhX,zbB,zfJ,zdu,zdF,zha,zgl] (.nd (.nd (.nd .lf [7,zhX,zbB,zfJ,zdu,zgh,zkm] .lf) [7,zhX,zbB,zfJ,zdu,zkb,zkm] (.nd .lf [7,zhX,zbB,zgU,zdF,zgl] .lf)) [7,zhX,zbK,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [7,zil,zbB,zbK,zcb,zfJ,zdu] .lf) [7,zbB,zbK,ziz,zcb,zfJ,zdu] .lf))) [7,zbK,ziz,zcj,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [7,ziz,ziD,zcj,zfJ,zdu] .lf) [8,za,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,za,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [8,za,zF,zas,zhX,zbB,zhA,zdu] (.nd (.nd .lf [8,za,zF,zas,zhX,zbB,zfJ,zdu] .lf) [8,za,zF,zas,zhX,zbB,zfJ,zdS] (.nd .lf [8,za,zF,zas,zhX,zbB,zfJ,ziT] .lf))) [8,za,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd (.nd .lf [8,za,zF,zas,zhX,zcb,zfJ,zdu] .lf) [8,za,zF,zas,zhX,zfJ,zdu,zjK] (.nd .lf [8,za,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [8,za,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd .lf [8,za,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,za,zF,zas,zbB,ziz,zfJ,zdu] .lf))))
def t200 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,za,zF,zas,zbB,zfJ,zdu,zjx] .lf) [8,za,zF,zas,zbB,zfJ,zdu,ziT] (.nd .lf [8,za,zF,zaD,zhX,zbB,zfJ,zdu] .lf)) [8,za,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [8,za,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [8,za,zF,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [8,za,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [8,za,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [8,zb,zaF,zF,zhX,zcb,zfJ,zdu] .lf) [8,zb,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,zb,zo,zF,zas,zbB,zfJ,zdu,zgU] .lf)) [8,zb,zo,zF,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [8,zb,zo,zas,zaD,zbB,zfJ,zdu] .lf) [8,zb,zo,zas,zbB,zfJ,zdu,zkm] .lf))) [8,zb,zp,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zb,zF,zas,zhX,zbB,zfJ,zdu] .lf) [8,zb,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd .lf [8,zb,zF,zas,zhX,zbB,zfJ,zdS] .lf)) [8,zb,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [8,zb,zF,zas,zhX,zbB,zdu,zjx] .lf) [8,zb,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [8,zb,zF,zas,zhX,zfJ,zdu,zgz] .lf))) [8,zb,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd (.nd .lf [8,zb,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,zb,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [8,zb,zF,zas,zbB,zfJ,zdu,zjx] .lf)) [8,zb,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [8,zb,zF,zas,zbB,zfJ,zdA] .lf) [8,zb,zF,zas,zbB,zfN,zdu] .lf))))
def t198 : BT := .nd t199 [8,za,zF,zas,zbB,zfJ,zdu,zeF] t200
def t202 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zb,zF,zay,zbB,zfJ,zdu] .lf) [8,zb,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,zb,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [8,zb,zF,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [8,zb,zF,zhX,zbB,zdu,zgU,zgh] .lf) [8,zb,zF,zil,zcb,zfJ,zdu] (.nd .lf [8,zb,zF,ziz,zcb,zfJ,zdu] .lf))) [8,zb,zas,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zb,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [8,zb,zas,zbK,ziz,zfJ,zdu] (.nd .lf [8,zb,zaD,zhX,zbB,zfJ,zdS] .lf)) [8,zb,zaD,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zb,zaD,zil,zbB,zfJ,zdu] .lf) [8,zb,zhX,zbK,zcb,zfJ,zdu] .lf))) [8,zP,zo,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zP,zF,zas,zhX,zbB,zhA,zdu] .lf) [8,zP,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zP,zF,zas,zhX,zbB,zfJ,zdS] .lf)) [8,zP,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [8,zP,zF,zas,zhX,zbB,zdu,zjx] .lf) [8,zP,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [8,zP,zF,zas,zhX,zfJ,zdu,zgz] .lf))) [8,zP,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd (.nd .lf [8,zP,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,zP,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [8,zP,zF,zas,zbB,zfJ,zdu,zjx] .lf)) [8,zP,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [8,zP,zF,zas,zbB,zfJ,zdA] .lf) [8,zP,zF,zas,zbB,zfN,zdu] .lf))))
def t203 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zP,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zP,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,zP,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [8,zP,zF,zhX,zbB,zdS,zgh] (.nd (.nd .lf [8,zP,zF,zil,zcb,zfJ,zdu] .lf) [8,zP,zF,ziz,zcb,zfJ,zdu] (.nd .lf [8,zP,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [8,zP,zas,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [8,zaF,zo,zF,zas,zbB,zfJ,zfS,zdu] .lf) [8,zaF,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,zaF,zo,zF,zas,zbB,zfJ,zdS] .lf)) [8,zaF,zo,zF,zas,zcb,zfJ,zdu] (.nd (.nd .lf [8,zaF,zF,zas,zhX,zbB,zjk,zfJ] .lf) [8,zaF,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf))) [8,zaF,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zaF,zF,zas,zhX,zbB,zfJ,zdS] .lf) [8,zaF,zF,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zaF,zF,zas,zhX,zbB,zfJ,zem] .lf)) [8,zaF,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd .lf [8,zaF,zF,zas,zhX,zcb,zfJ,zdu] .lf) [8,zaF,zF,zas,zhX,zfJ,zdu,zjK] .lf)) [8,zaF,zF,zas,zhX,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [8,zaF,zF,zas,zhX,zfS,zdu,zgz] .lf) [8,zaF,zF,zas,zil,zbB,zfJ,zdu] (.nd .lf [8,zaF,zF,zas,zbB,ziz,zfJ,zdu] .lf)) [8,zaF,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [8,zaF,zF,zas,zbB,zfJ,zdu,ziT] .lf) [8,zaF,zF,zas,zbB,zfJ,zdA] .lf))))
def t201 : BT := .nd t202 [8,zP,zF,zas,zbF,zfJ,zdu] t203
def t197 : BT := .nd t198 [8,zb,zF,zas,zbF,zfJ,zdu] t201
def t206 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zaF,zF,zas,zbF,zfJ,zdu] .lf) [8,zaF,zF,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [8,zaF,zF,zhX,zbB,zcb,zfJ,zdu] .lf)) [8,zaF,zF,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [8,zaF,zF,zhX,zcb,zfJ,zdS] .lf) [8,zaF,zF,zhX,zcb,zfJ,zem] (.nd .lf [8,zaF,zF,zil,zcb,zfJ,zdu] .lf))) [8,zaF,zF,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zaF,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [8,zaF,zas,zhX,zbK,zfJ,zem] (.nd .lf [8,zaF,zas,zbK,ziz,zfJ,zdu] .lf)) [8,zaM,zo,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zaM,zF,zas,zhX,zbB,zhA,zdu] .lf) [8,zaM,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [8,zaM,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd (.nd (.nd .lf [8,zaM,zF,zas,zhX,zbB,zfJ,ziT] .lf) [8,zaM,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [8,zaM,zF,zas,zhX,zcb,zfJ,zdu] .lf)) [8,zaM,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd .lf [8,zaM,zF,zas,zhX,zfJ,zdu,zem] .lf) [8,zaM,zF,zas,zil,zbB,zfJ,zdu] (.nd .lf [8,zaM,zF,zas,zbB,ziz,zfJ,zdu] .lf))) [8,zaM,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [8,zaM,zF,zas,zbB,zfJ,zdu,ziT] .lf) [8,zaM,zF,zas,zbB,zfJ,zdA] (.nd .lf [8,zaM,zF,zas,zbB,zfN,zdu] .lf)) [8,zaM,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [8,zaM,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zaM,zF,zhX,zbB,zcb,zfJ,zdu] .lf))))
def t207 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zaM,zF,zil,zcb,zfJ,zdu] .lf) [8,zaM,zF,ziz,zcb,zfJ,zdu] (.nd .lf [8,zaM,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [8,zaM,zas,zhX,zbK,zdu,zgz] (.nd (.nd .lf [8,zaM,zas,zbK,ziz,zfJ,zdu] .lf) [8,zaR,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [8,zaR,zF,zhX,zbB,zcb,zfJ,zdu] .lf))) [8,zaR,zF,zil,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zaR,zF,ziz,zcb,zfJ,zdu] .lf) [8,zcR,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,zcR,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [8,zcR,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zcR,zF,zas,zhX,zbB,zfJ,zdS] .lf) [8,zcR,zF,zas,zhX,zbB,zdu,zjx] .lf))) [8,zcR,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zcR,zF,zas,zhX,zfJ,zdu,zgz] .lf) [8,zcR,zF,zas,zhX,zfJ,zdu,zem] (.nd .lf [8,zcR,zF,zas,zil,zbB,zfJ,zdu] .lf)) [8,zcR,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [8,zcR,zF,zas,zbB,zfJ,zdu,zeF] .lf) [8,zcR,zF,zas,zbB,zfJ,zdu,zjx] (.nd .lf [8,zcR,zF,zaD,zhX,zbB,zfJ,zdu] .lf))) [8,zcR,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zcR,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [8,zcR,zF,zil,zbB,zfJ,zdS] (.nd .lf [8,zcR,zF,zil,zcb,zfJ,zdu] .lf)) [8,zcR,zF,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zcR,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [8,zcR,zas,zbK,ziz,zfJ,zdu] .lf))))
def t205 : BT := .nd t206 [8,zaM,zF,zhX,zbB,zfJ,zdu,zgh] t207
def t209 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zdb,zF,ziz,zcb,zfJ,zdu] .lf) [8,zdb,zas,zbK,ziz,zfJ,zdu] (.nd .lf [8,zeQ,zo,zF,zas,zbB,zfJ,zdu] .lf)) [8,zeQ,zF,zas,zhX,zbB,zhA,zdu] (.nd (.nd .lf [8,zeQ,zF,zas,zhX,zbB,zfJ,zdu] .lf) [8,zeQ,zF,zas,zhX,zbB,zfJ,zdS] (.nd .lf [8,zeQ,zF,zas,zhX,zbB,zfJ,ziT] .lf))) [8,zeQ,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zeQ,zF,zas,zhX,zfJ,zdu,zgz] .lf) [8,zeQ,zF,zas,zhX,zfJ,zdu,zem] (.nd .lf [8,zeQ,zF,zas,zil,zbB,zfJ,zdu] .lf)) [8,zeQ,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [8,zeQ,zF,zas,zbB,zfJ,zdu,zeF] .lf) [8,zeQ,zF,zas,zbB,zfJ,zdu,zjx] .lf))) [8,zeQ,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd (.nd .lf [8,zeQ,zF,zas,zbB,zfJ,zdA] .lf) [8,zeQ,zF,zas,zbB,zfN,zdu] (.nd .lf [8,zeQ,zF,zaD,zhX,zbB,zfJ,zdu] .lf)) [8,zeQ,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [8,zeQ,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [8,zeQ,zF,zil,zcb,zfJ,zdu] (.nd .lf [8,zeQ,zF,ziz,zcb,zfJ,zdu] .lf))) [8,zeQ,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd .lf [8,zeQ,zas,zbK,ziz,zfJ,zdu] .lf) [8,zeU,zF,zas,zil,zbB,zfJ,zdu] (.nd .lf [8,zfb,zF,zas,zbB,ziz,zfJ,zdu] .lf)) [8,zfb,zF,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zfb,zas,zbK,ziz,zfJ,zdu] .lf) [8,zc,zo,zF,zas,zbB,zfJ,zdu] .lf))))
def t210 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zc,zF,zas,zaY,zhX,zfJ,zdu] .lf) [8,zc,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zc,zF,zas,zhX,zbB,zfJ,zdu,zha] .lf)) [8,zc,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd .lf [8,zc,zF,zas,zhX,zbB,zfJ,ziT] .lf) [8,zc,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [8,zc,zF,zas,zhX,zbK,zfJ,zdu] .lf))) [8,zc,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zc,zF,zas,zhX,zfJ,zdu,zjK] .lf) [8,zc,zF,zas,zhX,zfJ,zdu,zgz] (.nd .lf [8,zc,zF,zas,zhX,zfJ,zdu,zem] .lf)) [8,zc,zF,zas,zil,zbB,zfJ,zdu] (.nd (.nd .lf [8,zc,zF,zas,zbB,ziz,zfJ,zdu] .lf) [8,zc,zF,zas,zbB,zfJ,zdu,zjx] .lf))) [8,zc,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd (.nd .lf [8,zc,zF,zas,zbB,zfJ,zdA] .lf) [8,zc,zF,zas,zbB,zfN,zdu] (.nd .lf [8,zc,zF,zas,zbF,zfJ,zdu] .lf)) [8,zc,zF,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zc,zF,zhX,zbf,zfJ,zdu] .lf) [8,zc,zF,zhX,zbB,zcb,zfJ,zdu] .lf)) [8,zc,zF,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zc,zF,zil,zcb,zfJ,zdu] .lf) [8,zc,zF,ziz,zcb,zfJ,zdu] (.nd .lf [8,zc,zas,zbb,zhX,zfJ,zdu] .lf)) [8,zc,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [8,zc,zas,zbK,ziz,zfJ,zdu] .lf) [8,zd,zF,zas,zhX,zcb,zfJ,zdu] .lf))))
def t208 : BT := .nd t209 [8,zc,zF,zhR,zas,zfJ,zdu] t210
def t204 : BT := .nd t205 [8,zdb,zF,zas,zbB,ziz,zfJ,zdu] t208
def t196 : BT := .nd t197 [8,zaF,zF,zas,zbB,zfN,zdu] t204
def t214 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zd,zF,zil,zcb,zfJ,zdu] .lf) [8,ze,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,ze,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [8,ze,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,ze,zF,zas,zhX,zbB,zfJ,zdu,zha] .lf) [8,ze,zF,zas,zhX,zbB,zfJ,zdF] (.nd .lf [8,ze,zF,zas,zhX,zbB,zfJ,zdS] .lf))) [8,ze,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd (.nd .lf [8,ze,zF,zas,zhX,zbB,zdu,zjx] .lf) [8,ze,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [8,ze,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [8,ze,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd .lf [8,ze,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,ze,zF,zas,zbB,ziz,zfJ,zdu] .lf))) [8,ze,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,ze,zF,zas,zbB,zfJ,zdu,ziT] .lf) [8,ze,zF,zas,zbB,zfJ,zdA] (.nd .lf [8,ze,zF,zas,zbB,zfN,zdu] .lf)) [8,ze,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [8,ze,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [8,ze,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,ze,zF,zhX,zbB,zfJ,zdu,zgh] .lf))) [8,ze,zF,zil,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,ze,zF,ziz,zcb,zfJ,zdu] .lf) [8,ze,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,ze,zas,zbK,ziz,zfJ,zdu] .lf)) [8,zaH,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [8,zaH,zas,zbK,ziz,zfJ,zdu] .lf) [8,zg,zF,zas,zhX,zfJ,zdu,zem] .lf))))
def t215 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zh,zo,zF,zas,zbB,zfJ,zdu] .lf) [8,zh,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [8,zh,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [8,zh,zF,zas,zhX,zbB,zfJ,zdu,zha] (.nd (.nd .lf [8,zh,zF,zas,zhX,zbB,zfJ,zdS] .lf) [8,zh,zF,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zh,zF,zas,zhX,zbB,zfS,zdu] .lf))) [8,zh,zF,zas,zhX,zbB,zfS,zdu,zha] (.nd (.nd (.nd .lf [8,zh,zF,zas,zhX,zbB,zdu,zjx] .lf) [8,zh,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [8,zh,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [8,zh,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd .lf [8,zh,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,zh,zF,zas,zbB,ziz,zfJ,zdu] .lf))) [8,zh,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,zh,zF,zas,zbB,zfJ,zdu,ziT] .lf) [8,zh,zF,zas,zbB,zfJ,zdA] (.nd .lf [8,zh,zF,zas,zbB,zfN,zdu] .lf)) [8,zh,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [8,zh,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zh,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,zh,zF,zhX,zbB,zfJ,zdu,zgh] .lf))) [8,zh,zF,zil,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zh,zF,ziz,zcb,zfJ,zdu] .lf) [8,zh,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,zh,zas,zbK,ziz,zfJ,zdu] .lf)) [8,zh,zaD,zhX,zbB,zfS,zdu] (.nd (.nd .lf [8,zh,zhX,zbB,zfS,zdu,zgh] .lf) [8,zaO,zas,zhX,zbB,zbK,zfJ,zdu] .lf))))
def t213 : BT := .nd t214 [8,zg,zas,zhX,zfJ,zdF,zem] t215
def t217 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zfD,zF,zas,zhX,zbB,zjk,zfJ] .lf) [8,zfD,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zj,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [8,zj,zas,zhX,zfS,zdu,zgz] (.nd (.nd .lf [8,zl,zF,zas,zhX,zbB,zfJ,zdu,zha] .lf) [8,zn,zo,zas,zbB,zfJ,zdu] (.nd .lf [8,zn,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [8,zn,zF,zas,zbB,zjk,zfJ] (.nd (.nd (.nd .lf [8,zn,zF,zas,zbB,zhA,zdu] .lf) [8,zn,zF,zas,zbB,zez,zdu] (.nd .lf [8,zn,zF,zas,zbB,zfJ,zcO] .lf)) [8,zn,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zn,zF,zas,zbB,zfJ,zdu,zgU] .lf) [8,zn,zF,zas,zbB,zfJ,zdu,zeF] .lf))) [8,zn,zF,zas,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [8,zn,zF,zas,zfJ,zdu,zgz] .lf) [8,zn,zF,zas,zfJ,zdu,zem] (.nd .lf [8,zn,zF,zbB,zfJ,zdu,zgh] .lf)) [8,zn,zas,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [8,zn,zas,zbB,zfJ,zdu,zdF] .lf) [8,zn,zas,zbB,zfJ,zdu,zkm] (.nd .lf [8,zn,zaD,zbB,zfJ,zdu] .lf))) [8,zn,zaD,zbB,zfJ,zdu,zeF] (.nd (.nd (.nd .lf [8,zo,zo,zas,zbB,zfJ,zdu,zkm] .lf) [8,zo,zq,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,zo,zs,zF,zas,zbB,zfJ,zdu] .lf)) [8,zo,zw,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zC,zas,zbB,zfJ,zdu] .lf) [8,zo,zC,zas,zfJ,zdu,zjK] .lf))))
def t218 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zaI,zas,zbB,zfJ,zdu] .lf) [8,zo,zF,zG,zas,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zK,zas,zbB,zfJ,zdu] .lf)) [8,zo,zF,zW,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zjf,zas,zfJ,zdu] .lf) [8,zo,zF,zap,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zap,zfJ,zdu,zjK] .lf))) [8,zo,zF,zhu,zas,zfJ,zdu] (.nd (.nd (.nd .lf [8,zo,zF,zaj,zbB,zhA,zdu] .lf) [8,zo,zF,zaj,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zar,zbB,zfJ,zdu] .lf)) [8,zo,zF,zas,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zay,zbB,zfJ,zdu] .lf) [8,zo,zF,zas,zaD,zbB,zfJ,zdu] .lf))) [8,zo,zF,zas,zaY,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zhX,zbB,zfJ,zdu] .lf) [8,zo,zF,zas,zhX,zbB,zfJ,zdu,zha] (.nd .lf [8,zo,zF,zas,zhX,zbB,zfJ,zdS] .lf)) [8,zo,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [8,zo,zF,zas,zhX,zbB,zdu,zjx] .lf) [8,zo,zF,zas,zhX,zcb,zfJ,zdu] .lf)) [8,zo,zF,zas,zhX,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [8,zo,zF,zas,zhX,zfJ,zdu,zem] .lf) [8,zo,zF,zas,zic,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zil,zbB,zfJ,zdu] .lf)) [8,zo,zF,zas,zbx,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zjh,zbB,zfJ] .lf) [8,zo,zF,zas,zbm,zhA,zdu] .lf))))
def t216 : BT := .nd t217 [8,zo,zF,zF,zas,zbB,zfJ,zdu] t218
def t212 : BT := .nd t213 [8,zaO,zas,zbK,ziz,zfJ,zdu] t216
def t221 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zbt,zjk,zfJ] .lf) [8,zo,zF,zas,zbt,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zbB,zbB,zfJ,zdu] .lf)) [8,zo,zF,zas,zbB,zbF,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zbB,zbK,zfJ,zdu] .lf) [8,zo,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zbB,zji,zfJ,zdu] .lf))) [8,zo,zF,zas,zbB,zhj,zfJ,zdu] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zjk,zhA] .lf) [8,zo,zF,zas,zbB,zjk,zfJ] (.nd .lf [8,zo,zF,zas,zbB,zjk,zfJ,zfS] .lf)) [8,zo,zF,zas,zbB,zjk,zfJ,zfS,zdu] (.nd (.nd .lf [8,zo,zF,zas,zbB,zjk,zfJ,zdu] .lf) [8,zo,zF,zas,zbB,zjk,zfN] .lf))) [8,zo,zF,zas,zbB,zhx,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zcb,zfJ,zdu] .lf) [8,zo,zF,zas,zbB,zhA,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zbB,zhA,zdu] .lf)) [8,zo,zF,zas,zbB,zhA,zdu,zgh] (.nd (.nd .lf [8,zo,zF,zas,zbB,zhA,zdA] .lf) [8,zo,zF,zas,zbB,zhA,zdS] (.nd .lf [8,zo,zF,zas,zbB,ziJ,zdu] .lf))) [8,zo,zF,zas,zbB,zjm,zfJ] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zcn,zfJ,zdu] .lf) [8,zo,zF,zas,zbB,zdr,zfJ] (.nd .lf [8,zo,zF,zas,zbB,zez,zdu] .lf)) [8,zo,zF,zas,zbB,zfJ,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zfN,zdu] .lf) [8,zo,zF,zas,zbB,zfJ,zfS,zdu] .lf))))
def t222 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zcO] .lf) [8,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zdu] .lf)) [8,zo,zF,zas,zbB,zfJ,zdu,zgU] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zgU,zha] .lf) [8,zo,zF,zas,zbB,zfJ,zdu,zgU,zkm] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zdA] .lf))) [8,zo,zF,zas,zbB,zfJ,zdu,zdF] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zdF,zha] .lf) [8,zo,zF,zas,zbB,zfJ,zdu,zha] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zjK] .lf)) [8,zo,zF,zas,zbB,zfJ,zdu,zdS] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zgh] .lf) [8,zo,zF,zas,zbB,zfJ,zdu,zeF] .lf))) [8,zo,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,ziT] .lf) [8,zo,zF,zas,zbB,zfJ,zdu,zkb] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zgz] .lf)) [8,zo,zF,zas,zbB,zfJ,zdu,zem] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdu,zkm] .lf) [8,zo,zF,zas,zbB,zfJ,zdu,zkr] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdv] .lf))) [8,zo,zF,zas,zbB,zfJ,zdJ] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdY] .lf) [8,zo,zF,zas,zbB,zfJ,zdw] (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdx] .lf)) [8,zo,zF,zas,zbB,zfJ,zgU,zdF] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdA] .lf) [8,zo,zF,zas,zbB,zfJ,zdG] .lf))))
def t220 : BT := .nd t221 [8,zo,zF,zas,zbB,zfJ,zfS,zdu,zha] t222
def t224 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfJ,zdS] .lf) [8,zo,zF,zas,zbB,zfJ,zdU] (.nd .lf [8,zo,zF,zas,zbB,zfK,zdu] .lf)) [8,zo,zF,zas,zbB,zgn,zdu] (.nd (.nd .lf [8,zo,zF,zas,zbB,zfL,zdu] .lf) [8,zo,zF,zas,zbB,zfM,zdu] (.nd .lf [8,zo,zF,zas,zbB,zfN,zdu] .lf))) [8,zo,zF,zas,zbB,zfN,zdA] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbB,zfN,zdS] .lf) [8,zo,zF,zas,zbB,zfS,zdu,zgU] (.nd .lf [8,zo,zF,zas,zbB,zfT,zdu] .lf)) [8,zo,zF,zas,zbB,zdu,zfV] (.nd (.nd .lf [8,zo,zF,zas,zbB,zdu,zgU,zgh] .lf) [8,zo,zF,zas,zbC,zfJ,zdu] .lf))) [8,zo,zF,zas,zbO,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zdg,zfJ,zdu] .lf) [8,zo,zF,zas,zfj,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zbD,zfJ,zdu] .lf)) [8,zo,zF,zas,zbE,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zbF,zjk,zfJ] .lf) [8,zo,zF,zas,zbF,zhA,zdu] (.nd .lf [8,zo,zF,zas,zbF,zfJ,zdu] .lf))) [8,zo,zF,zas,zbF,zfJ,zdA] (.nd (.nd (.nd .lf [8,zo,zF,zas,zbF,zfJ,zdS] .lf) [8,zo,zF,zas,zbF,zfN,zdu] (.nd .lf [8,zo,zF,zas,zbL,zfJ,zdu] .lf)) [8,zo,zF,zas,zbR,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zjk,zcb,zfJ] .lf) [8,zo,zF,zas,zjk,zfJ,zjK] .lf))))
def t225 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zjk,zfJ,zem] .lf) [8,zo,zF,zas,zcb,zhA,zfJ,zdu] (.nd .lf [8,zo,zF,zas,zcb,zhA,zdu] .lf)) [8,zo,zF,zas,zcb,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zas,zcb,zfJ,zdA] .lf) [8,zo,zF,zas,zcb,zfJ,zdS] (.nd .lf [8,zo,zF,zas,zcb,zfN,zdu] .lf))) [8,zo,zF,zas,zcg,zfJ,zdu] (.nd (.nd (.nd .lf [8,zo,zF,zas,zhA,zdu,zjK] .lf) [8,zo,zF,zas,zhA,zdu,zgz] (.nd .lf [8,zo,zF,zas,zhA,zdu,zem] .lf)) [8,zo,zF,zas,zfJ,zjH,zdu] (.nd (.nd .lf [8,zo,zF,zas,zfJ,zfS,zdu,zgz] .lf) [8,zo,zF,zas,zfJ,zfS,zdu,zem] .lf))) [8,zo,zF,zas,zfJ,zdu,zgU,zgz] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdu,zgU,zem] .lf) [8,zo,zF,zas,zfJ,zdu,zdF,zgz] (.nd .lf [8,zo,zF,zas,zfJ,zdu,zdF,zem] .lf)) [8,zo,zF,zas,zfJ,zdu,zjK] (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdu,zjN] .lf) [8,zo,zF,zas,zfJ,zdu,zjQ] .lf)) [8,zo,zF,zas,zfJ,zdu,zjM] (.nd (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdu,zkb,zem] .lf) [8,zo,zF,zas,zfJ,zdu,zcI] (.nd .lf [8,zo,zF,zas,zfJ,zdu,zgz] .lf)) [8,zo,zF,zas,zfJ,zdu,zgA] (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdu,zem] .lf) [8,zo,zF,zas,zfJ,zdu,zhc] .lf))))
def t223 : BT := .nd t224 [8,zo,zF,zas,zjk,zfJ,zgz] t225
def t219 : BT := .nd t220 [8,zo,zF,zas,zbB,zfJ,zdL] t223
def t211 : BT := .nd t212 [8,zo,zF,zas,zbm,zfJ,zdu] t219
def t195 : BT := .nd t196 [8,zd,zF,zhX,zbB,zcb,zfJ,zdu] t211
def t230 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdu,zeu] .lf) [8,zo,zF,zas,zfJ,zdu,zgG] (.nd .lf [8,zo,zF,zas,zfJ,zdA,zjK] .lf)) [8,zo,zF,zas,zfJ,zdA,zgz] (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdA,zem] .lf) [8,zo,zF,zas,zfJ,zdF,zem] (.nd .lf [8,zo,zF,zas,zfJ,zjK,zdS] .lf))) [8,zo,zF,zas,zfJ,zdS,zgz] (.nd (.nd (.nd .lf [8,zo,zF,zas,zfJ,zdS,zem] .lf) [8,zo,zF,zas,zfJ,zdS,zeu] (.nd .lf [8,zo,zF,zas,zfN,zdu,zjK] .lf)) [8,zo,zF,zas,zfN,zdu,zgz] (.nd (.nd .lf [8,zo,zF,zas,zfN,zdu,zem] .lf) [8,zo,zF,zas,zfS,zdu,zgz] .lf))) [8,zo,zF,zaL,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zaT,zbB,zfJ,zdu] .lf) [8,zo,zF,zeY,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zat,zbB,zfJ,zdu] .lf)) [8,zo,zF,zau,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zav,zbB,zfJ,zdu] .lf) [8,zo,zF,zay,zbB,zfJ,zdu] (.nd .lf [8,zo,zF,zay,zbB,zfJ,zdA] .lf))) [8,zo,zF,zay,zbB,zfN,zdu] (.nd (.nd (.nd .lf [8,zo,zF,zay,zbF,zfJ,zdu] .lf) [8,zo,zF,zay,zfJ,zdu,zgz] (.nd .lf [8,zo,zF,zay,zfJ,zdu,zem] .lf)) [8,zo,zF,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zaD,zbB,zjk,zfJ] .lf) [8,zo,zF,zaD,zbB,zhA,zdu] .lf))))
def t231 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zaD,zbB,zfJ,zdu] .lf) [8,zo,zF,zaD,zbB,zfJ,zdu,zgU] (.nd .lf [8,zo,zF,zaD,zbB,zfJ,zdu,zdF] .lf)) [8,zo,zF,zaD,zbB,zfJ,zdA] (.nd (.nd .lf [8,zo,zF,zaD,zbB,zfN,zdu] .lf) [8,zo,zF,zaD,zbF,zfJ,zdu] (.nd .lf [8,zo,zF,zaD,zfJ,zdu,zjK] .lf))) [8,zo,zF,zaD,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [8,zo,zF,zaD,zfJ,zdu,zem] .lf) [8,zo,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,zo,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [8,zo,zF,zbf,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zil,zcb,zfJ,zdu] .lf) [8,zo,zF,zbx,zfJ,zdu,zkb] .lf))) [8,zo,zF,zhw,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zbB,zjk,zcb,zfJ] .lf) [8,zo,zF,zbB,zjk,zfJ,zgh] (.nd .lf [8,zo,zF,zbB,zjk,zfJ,zkb] .lf)) [8,zo,zF,zbB,zcb,zhA,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zbB,zcb,zhA,zdu] .lf) [8,zo,zF,zbB,zcb,zfJ,zdu] (.nd .lf [8,zo,zF,zbB,zcb,zfJ,zdA] .lf))) [8,zo,zF,zbB,zcb,zfN,zdu] (.nd (.nd (.nd .lf [8,zo,zF,zbB,zcg,zfJ,zdu] .lf) [8,zo,zF,zbB,zhA,zdu,zgh] (.nd .lf [8,zo,zF,zbB,zhA,zdu,zkb] .lf)) [8,zo,zF,zbB,zcj,zfJ,zdu] (.nd (.nd .lf [8,zo,zF,zbB,zdr,zfJ,zkb] .lf) [8,zo,zF,zbB,zfJ,zjH,zdu] .lf))))
def t229 : BT := .nd t230 [8,zo,zF,zaD,zbB,zfJ,zfS,zdu] t231
def t233 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zbB,zfJ,zfS,zdu,zkb] .lf) [8,zo,zF,zbB,zfJ,zdu,zgU,zgh] (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zgU,zkb] .lf)) [8,zo,zF,zbB,zfJ,zdu,zdF,zgh] (.nd (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zcy] .lf) [8,zo,zF,zbB,zfJ,zdu,zgh] (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zgh,zkb] .lf))) [8,zo,zF,zbB,zfJ,zdu,zgk] (.nd (.nd (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zgl] .lf) [8,zo,zF,zbB,zfJ,zdu,zjZ] (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zkb] .lf)) [8,zo,zF,zbB,zfJ,zdu,zkc] (.nd (.nd .lf [8,zo,zF,zbB,zfJ,zdu,zki] .lf) [8,zo,zF,zbB,zfJ,zdu,zkf] .lf))) [8,zo,zF,zbB,zfJ,zdu,zgG] (.nd (.nd (.nd (.nd .lf [8,zo,zF,zbB,zfJ,zdA,zgh] .lf) [8,zo,zF,zbB,zfJ,zdA,zkb] (.nd .lf [8,zo,zF,zbB,zfJ,zdS,zkb] .lf)) [8,zo,zF,zbB,zfN,zdu,zgh] (.nd (.nd .lf [8,zo,zF,zbB,zfN,zdu,zkb] .lf) [8,zo,zF,zbB,zdu,zgU,zgh] (.nd .lf [8,zo,zF,zbF,zcb,zfJ,zdu] .lf))) [8,zo,zF,zbF,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zo,zF,zbF,zfJ,zdu,zkb] .lf) [8,zo,zF,ziz,zcb,zfJ,zdu] (.nd .lf [8,zo,zF,zcb,zfJ,zdu,zjK] .lf)) [8,zo,zF,zcb,zfJ,zdu,zgh] (.nd (.nd .lf [8,zo,zF,zcb,zfJ,zdu,zkb] .lf) [8,zo,zF,zcb,zfJ,zdu,zgz] .lf))))
def t234 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zF,zfJ,zdu,zjK,zkb] .lf) [8,zo,zF,zfJ,zdu,zgh,zgz] (.nd .lf [8,zo,zF,zfJ,zdu,zgh,zem] .lf)) [8,zo,zF,zfJ,zdu,zgh,zgG] (.nd (.nd .lf [8,zo,zF,zfJ,zdu,zkb,zgz] .lf) [8,zo,zF,zfJ,zdu,zkb,zem] (.nd .lf [8,zo,zF,zfJ,zdu,zgz,zgG] .lf))) [8,zo,zS,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zo,zaI,zas,zbB,zfJ,zdu] .lf) [8,zo,zaP,zas,zbB,zfJ,zdu] (.nd .lf [8,zo,zJ,zas,zbB,zfJ,zdu] .lf)) [8,zo,zN,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zo,zar,zbB,zfJ,zdu,zkm] .lf) [8,zo,zas,zbb,zbB,zfJ,zdu] .lf))) [8,zo,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zas,zhX,zbB,zfJ,zdu,zkm] .lf) [8,zo,zas,zbB,zbK,zjk,zfJ] (.nd .lf [8,zo,zas,zbB,zbK,zhA,zdu] .lf)) [8,zo,zas,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [8,zo,zas,zbB,zbK,zfJ,zdA] .lf) [8,zo,zas,zbB,zbK,zfJ,zdS] .lf)) [8,zo,zas,zbB,zbK,zfN,zdu] (.nd (.nd (.nd .lf [8,zo,zas,zbB,zjk,zfJ,zkm] .lf) [8,zo,zas,zbB,zhA,zdu,zkm] (.nd .lf [8,zo,zas,zbB,zfJ,zcs,zdu] .lf)) [8,zo,zas,zbB,zfJ,zfS,zdu,zdF] (.nd (.nd .lf [8,zo,zas,zbB,zfJ,zdu,zgU,zkm] .lf) [8,zo,zas,zbB,zfJ,zdu,zjI] .lf))))
def t232 : BT := .nd t233 [8,zo,zF,zfJ,zdu,zjK,zgh] t234
def t228 : BT := .nd t229 [8,zo,zF,zbB,zfJ,zfS,zdu,zgh] t232
def t237 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zo,zas,zbB,zfJ,zdu,zko] .lf) [8,zo,zas,zbB,zfJ,zdu,zks] (.nd .lf [8,zo,zas,zbB,zfJ,zdA,zkm] .lf)) [8,zo,zas,zbB,zfJ,zdS,zkm] (.nd (.nd .lf [8,zo,zas,zbB,zfN,zdu,zkm] .lf) [8,zo,zas,zbF,zbK,zfJ,zdu] (.nd .lf [8,zo,zas,zbF,zfJ,zdu,zkm] .lf))) [8,zo,zas,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [8,zo,zas,zbK,zfJ,zdu,zjK] .lf) [8,zo,zas,zcb,zfJ,zdu,zkm] (.nd .lf [8,zo,zas,zfJ,zdu,zjK,zkm] .lf)) [8,zo,zas,zfJ,zdu,zgz,zkm] (.nd (.nd .lf [8,zo,zas,zfJ,zdu,zem,zkm] .lf) [8,zo,zay,zbB,zfJ,zdu,zkm] .lf))) [8,zo,zaD,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zo,zaD,zbB,zfJ,zdu,zdF] .lf) [8,zo,zaD,zbB,zfJ,zdu,zkm] (.nd .lf [8,zo,zbB,zbK,zcb,zfJ,zdu] .lf)) [8,zo,zbB,zbK,zfJ,zdu,zgh] (.nd (.nd .lf [8,zo,zbB,zbK,zfJ,zdu,zkb] .lf) [8,zo,zbB,zcb,zfJ,zdu,zkm] (.nd .lf [8,zo,zbB,zfJ,zdu,zgh,zkm] .lf))) [8,zo,zbB,zfJ,zdu,zkb,zkm] (.nd (.nd (.nd .lf [8,zp,zF,zas,zil,zbB,zfJ,zdu] .lf) [8,zp,zF,zas,zbB,zjk,zfJ] (.nd .lf [8,zp,zF,zas,zbB,zhA,zdu] .lf)) [8,zp,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zp,zF,zas,zbB,zfJ,zdB] .lf) [8,zp,zF,zas,zbB,zfJ,zdS] .lf))))
def t238 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zp,zF,zas,zbG,zfJ,zdu] .lf) [8,zp,zF,zas,zcb,zfJ,zdu] (.nd .lf [8,zp,zF,zas,zfJ,zdu,zjK] .lf)) [8,zp,zF,zas,zfJ,zdu,zgz] (.nd (.nd .lf [8,zp,zF,zas,zfJ,zdu,zem] .lf) [8,zp,zF,zil,zcb,zfJ,zdu] (.nd .lf [8,zp,zF,zbB,zcb,zfJ,zdu] .lf))) [8,zp,zF,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zp,zF,zbB,zfJ,zdu,zkb] .lf) [8,zp,zas,zaD,zbB,zfJ,zdu] (.nd .lf [8,zp,zas,zbB,zbK,zfJ,zdu] .lf)) [8,zp,zas,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [8,zcT,zF,zas,zbB,zfJ,zdu] .lf) [8,zcT,zF,zas,zbB,zfJ,zdu,zdF] .lf))) [8,zcT,zF,zas,zbB,zfJ,zdu,zdF,zha] (.nd (.nd (.nd (.nd .lf [8,zcT,zF,zas,zbB,zfJ,zdu,zha] .lf) [8,zcT,zF,zas,zbB,zfJ,zgU,zdF] (.nd .lf [8,zcT,zF,zas,zcb,zfJ,zdu] .lf)) [8,zcT,zF,zas,zfJ,zdu,zdF,zgz] (.nd (.nd .lf [8,zcT,zF,zas,zfJ,zdu,zgz] .lf) [8,zcT,zF,zas,zfJ,zdF,zem] (.nd .lf [8,zcT,zF,zbB,zfJ,zdu,zdF,zgh] .lf))) [8,zcT,zF,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zcT,zcU,zas,zbB,zfJ,zdu] .lf) [8,zcT,zas,zbB,zfJ,zfS,zdu,zdF] (.nd .lf [8,zcT,zas,zbB,zfJ,zdu,zkm] .lf)) [8,zcT,zaD,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [8,zeS,zF,zas,zbB,zfJ,zfS,zdu] .lf) [8,zeS,zF,zas,zbB,zfJ,zdu] .lf))))
def t236 : BT := .nd t237 [8,zp,zF,zas,zbB,zfO,zdu] t238
def t240 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zeS,zF,zas,zbB,zfJ,zdS] .lf) [8,zeS,zF,zas,zbB,zfN,zdu] (.nd .lf [8,zeS,zF,zas,zbB,zfS,zdu,zgU] .lf)) [8,zeS,zF,zas,zfJ,zdu,zem] (.nd (.nd .lf [8,zeS,zF,zas,zfS,zdu,zgz] .lf) [8,zeS,zF,zbB,zfJ,zdu,zgl] (.nd .lf [8,zeS,zeT,zas,zbB,zfJ,zdu] .lf))) [8,zeS,zas,zbB,zfJ,zfS,zdu,zdF] (.nd (.nd (.nd .lf [8,zeS,zas,zbB,zfJ,zdu,zkm] .lf) [8,zq,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [8,zq,zF,zas,zbB,zjk,zfJ] .lf)) [8,zq,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [8,zq,zF,zas,zbB,zfJ,zdC] .lf) [8,zq,zF,zas,zbB,zfJ,zdS] .lf))) [8,zq,zF,zas,zbB,zfP,zdu] (.nd (.nd (.nd (.nd .lf [8,zq,zF,zas,zbF,zfJ,zdu] .lf) [8,zq,zF,zas,zbK,zfJ,zdu] (.nd .lf [8,zq,zF,zas,zcb,zfJ,zdu] .lf)) [8,zq,zF,zas,zfJ,zdu,zjK] (.nd (.nd .lf [8,zq,zF,zas,zfJ,zdu,zgz] .lf) [8,zq,zF,zas,zfJ,zdu,zem] (.nd .lf [8,zq,zF,zaz,zbB,zfJ,zdu] .lf))) [8,zq,zF,zaD,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zq,zF,zbB,zcb,zfJ,zdu] .lf) [8,zq,zF,zbB,zfJ,zdu,zgh] (.nd .lf [8,zq,zF,zbB,zfJ,zdu,zkb] .lf)) [8,zq,zF,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zq,zas,zbB,zfJ,zdu,zkm] .lf) [8,zs,zF,zas,zhX,zbB,zfJ,ziT] .lf))))
def t241 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zs,zF,zas,zbB,zfJ,zdu] .lf) [8,zs,zF,zas,zbB,zfJ,zdu,ziT] (.nd .lf [8,zs,zF,zas,zbB,zfJ,zdA] .lf)) [8,zs,zF,zas,zbB,zfJ,zdF] (.nd (.nd .lf [8,zs,zF,zas,zbB,zfJ,zdS] .lf) [8,zs,zF,zas,zbB,zfQ,zdu] (.nd .lf [8,zs,zF,zas,zbH,zfJ,zdu] .lf))) [8,zs,zF,zas,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zs,zF,zas,zfJ,zdu,zgz] .lf) [8,zs,zF,zas,zfJ,zdu,zem] (.nd .lf [8,zs,zF,zaA,zbB,zfJ,zdu] .lf)) [8,zs,zF,zaD,zbB,zfJ,zdu] (.nd (.nd .lf [8,zs,zF,zbB,zcb,zfJ,zdu] .lf) [8,zs,zF,zbB,zfJ,zdu,zgh] .lf))) [8,zs,zF,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [8,zs,zas,zic,zbB,zfJ,ziT] .lf) [8,zs,zas,zbB,zfJ,zdu,zkm] (.nd .lf [8,zs,zas,zbB,zfJ,zdF,ziT] .lf)) [8,zw,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd .lf [8,zw,zF,zas,zbB,zjk,zfJ] .lf) [8,zw,zF,zas,zbB,zhA,zdu] .lf)) [8,zw,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zw,zF,zas,zbB,zfJ,zdu,zdF] .lf) [8,zw,zF,zas,zbB,zfJ,zdu,zjx] (.nd .lf [8,zw,zF,zas,zbB,zfJ,zdD] .lf)) [8,zw,zF,zas,zbB,zfJ,zdS] (.nd (.nd .lf [8,zw,zF,zas,zbB,zfN,zdu] .lf) [8,zw,zF,zas,zbB,zfS,zdu] .lf))))
def t239 : BT := .nd t240 [8,zs,zF,zas,zbB,zjk,zfJ] t241
def t235 : BT := .nd t236 [8,zeS,zF,zas,zbB,zfJ,zdu,zha] t239
def t227 : BT := .nd t228 [8,zo,zas,zbB,zfJ,zdu,zkm] t235
def t245 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zw,zF,zas,zcb,zfJ,zdu] .lf) [8,zw,zF,zas,zfJ,zdu,zjK] (.nd .lf [8,zw,zF,zas,zfJ,zdu,zgz] .lf)) [8,zw,zF,zas,zfJ,zdu,zem] (.nd (.nd .lf [8,zw,zF,zaB,zbB,zfJ,zdu] .lf) [8,zw,zF,zaD,zbB,zfJ,zdu] (.nd .lf [8,zw,zF,zbB,zcb,zfJ,zdu] .lf))) [8,zw,zF,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zw,zF,zbB,zfJ,zdu,zkb] .lf) [8,zw,zas,zic,zbB,zdu,zjx] (.nd .lf [8,zw,zas,zbB,zfJ,zfS,zdu] .lf)) [8,zw,zas,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [8,zw,zas,zbB,zfS,zdu,zjx] .lf) [8,zC,zF,zhR,zas,zfJ,zdu] .lf))) [8,zC,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [8,zC,zhR,zas,zhX,zfJ,zdu] .lf) [8,zC,zhR,zas,zfJ,zdu] (.nd .lf [8,zC,zas,zaY,zhX,zfJ,zdu] .lf)) [8,zC,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zC,zas,zhX,zbB,zfJ,zdu,zjK] .lf) [8,zC,zas,zhX,zbK,zfJ,zdu] (.nd .lf [8,zC,zas,zhX,zfJ,zdu,zjK] .lf))) [8,zC,zaD,zhX,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [8,zF,zF,zas,zhX,zbB,zfJ,zdu] .lf) [8,zF,zF,zas,zbB,zfJ,zdA] (.nd .lf [8,zF,zF,zas,zbB,zfN,zdu] .lf)) [8,zF,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [8,zF,zaI,zas,zhX,zbB,zfJ,zdu] .lf) [8,zF,zaI,zas,zhX,zfJ,zdu,zgz] .lf))))
def t246 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zG,zas,zhX,zbB,zfJ,zdS] .lf) [8,zF,zG,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zG,zas,zhX,zbB,zdu,zjx] .lf)) [8,zF,zG,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zG,zas,zhX,zfJ,zdu,zjK] .lf) [8,zF,zG,zas,zhX,zfJ,zdu,zgz] (.nd .lf [8,zF,zG,zas,zhX,zfJ,zdu,zem] .lf))) [8,zF,zG,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zG,zas,zbB,ziz,zfJ,zdu] .lf) [8,zF,zG,zas,zbB,zfJ,zdu,zjx] (.nd .lf [8,zF,zG,zas,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zG,zas,zbB,zfJ,zdA] (.nd (.nd .lf [8,zF,zG,zas,zbB,zfN,zdu] .lf) [8,zF,zG,zas,zbF,zfJ,zdu] .lf))) [8,zF,zG,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zG,zhX,zbB,zcb,zfJ,zdu] .lf) [8,zF,zG,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [8,zF,zG,zhX,zbB,zfJ,zdu,zkb] .lf)) [8,zF,zG,zhX,zdu,zgh,zgz] (.nd (.nd .lf [8,zF,zG,zil,zcb,zfJ,zdu] .lf) [8,zF,zG,ziz,zcb,zfJ,zdu] (.nd .lf [8,zF,zI,zaD,zhX,zbB,zfJ,zdu] .lf))) [8,zF,zK,zW,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zK,zas,zhX,zbB,zjk,zfJ] .lf) [8,zF,zK,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zK,zas,zhX,zbB,zfJ,zdu,zha] .lf)) [8,zF,zK,zas,zhX,zbB,zfJ,zdS] (.nd (.nd .lf [8,zF,zK,zas,zhX,zbB,zfJ,ziT] .lf) [8,zF,zK,zas,zhX,zbB,zdu,zjx] .lf))))
def t244 : BT := .nd t245 [8,zF,zG,zas,zhX,zbB,zfJ,zdu] t246
def t248 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zK,zas,zhX,zfJ,zdu,zgz] .lf) [8,zF,zK,zas,zhX,zfJ,zdu,zem] (.nd .lf [8,zF,zK,zas,zil,zbB,zfJ,zdu] .lf)) [8,zF,zK,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [8,zF,zK,zas,zbB,zfJ,zdu,zjx] .lf) [8,zF,zK,zas,zbB,zfJ,zdu,ziT] (.nd .lf [8,zF,zK,zas,zbB,zfJ,zdA] .lf))) [8,zF,zK,zas,zbB,zfN,zdu] (.nd (.nd (.nd .lf [8,zF,zK,zas,zbF,zfJ,zdu] .lf) [8,zF,zK,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zK,zhV,zbB,zfJ,zdu] .lf)) [8,zF,zK,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zK,zhX,zbB,zfJ,zdu,zgh] .lf) [8,zF,zK,zhX,zbB,zfJ,zdu,zkb] .lf))) [8,zF,zK,zhX,zbR,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zK,zil,zcb,zfJ,zdu] .lf) [8,zF,zK,ziz,zcb,zfJ,zdu] (.nd .lf [8,zF,zL,zhX,zcb,zfJ,zdu] .lf)) [8,zF,zaK,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zaK,zhX,zbB,zcb,zfJ,zdu] .lf) [8,zF,zaK,ziz,zcb,zfJ,zdu] (.nd .lf [8,zF,zcV,zas,zil,zbB,zfJ,zdu] .lf))) [8,zF,zM,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zO,zas,zhX,zfJ,zdu,zem] .lf) [8,zF,zO,zhX,zfJ,zdS,zem] (.nd .lf [8,zF,zV,zas,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zV,zas,zbB,zfJ,zdu,zeF] (.nd (.nd .lf [8,zF,zW,zY,zas,zbB,zfJ,zdu] .lf) [8,zF,zW,zas,zhX,zbB,zfJ,zdu] .lf))))
def t249 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zW,zas,zhX,zbB,zfJ,zdS] .lf) [8,zF,zW,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zW,zas,zhX,zbB,zdu,zjx] .lf)) [8,zF,zW,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zW,zas,zhX,zfJ,zdu,zgz] .lf) [8,zF,zW,zas,zhX,zfJ,zdu,zem] (.nd .lf [8,zF,zW,zas,zil,zbB,zfJ,zdu] .lf))) [8,zF,zW,zas,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zW,zas,zbB,zfJ,zdu,zeF] .lf) [8,zF,zW,zas,zbB,zfJ,zdu,zjx] (.nd .lf [8,zF,zW,zas,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zW,zas,zbB,zfN,zdu] (.nd (.nd .lf [8,zF,zW,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zF,zW,zhX,zbB,zcb,zfJ,zdu] .lf))) [8,zF,zW,zhX,zbB,zdr,zfJ] (.nd (.nd (.nd (.nd .lf [8,zF,zW,zhX,zbB,zfJ,zdu,zgh] .lf) [8,zF,zW,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [8,zF,zW,zhX,zbB,zdu,zfV] .lf)) [8,zF,zW,zil,zbB,zdu,zjx] (.nd (.nd .lf [8,zF,zW,zil,zcb,zfJ,zdu] .lf) [8,zF,zW,zbB,zdu,zgh,zjx] .lf)) [8,zF,zW,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zY,zas,zbB,zhA,zdu] .lf) [8,zF,zY,zas,zbB,zfJ,zdu] (.nd .lf [8,zF,zY,zas,zbB,zfJ,zdM] .lf)) [8,zF,zY,zas,zbB,zdu,zgb] (.nd (.nd .lf [8,zF,zY,zas,zbS,zfJ,zdu] .lf) [8,zF,zY,zas,zfJ,zdu,zgz] .lf))))
def t247 : BT := .nd t248 [8,zF,zW,zas,zhX,zbB,zfJ,zdu,zha] t249
def t243 : BT := .nd t244 [8,zF,zK,zas,zhX,zcb,zfJ,zdu] t247
def t252 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zY,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zF,zY,zaD,zbB,zhA,zdu] (.nd .lf [8,zF,zY,zaD,zbB,zfJ,zdu] .lf)) [8,zF,zY,zaD,zbB,zfJ,zdM] (.nd (.nd .lf [8,zF,zY,zaD,zbB,zdu,zgb] .lf) [8,zF,zY,zaD,zbS,zfJ,zdu] (.nd .lf [8,zF,zY,zaD,zfJ,zdu,zgz] .lf))) [8,zF,zY,zaD,zfJ,zdu,zem] (.nd (.nd (.nd .lf [8,zF,zY,zbB,zfJ,zdu,zgh] .lf) [8,zF,zY,zbB,zfJ,zdu,zgl] (.nd .lf [8,zF,zY,zbB,zfJ,zdu,zjZ] .lf)) [8,zF,zY,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [8,zF,zhR,zas,zhX,zfJ,zdu,zjK] .lf) [8,zF,zhR,zas,zbB,zfJ,zdu] .lf))) [8,zF,zhR,zas,zbB,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [8,zF,zhR,zas,ziz,zfJ,zdu] .lf) [8,zF,zhR,zas,zfJ,zdu,zjK] (.nd .lf [8,zF,zhR,zaD,zfJ,zdu,zjK] .lf)) [8,zF,zjf,zas,zhX,zfJ,zdu] (.nd (.nd .lf [8,zF,zaa,zas,zbB,ziz,zfJ,zdu] .lf) [8,zF,zad,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zad,zas,zbB,zfJ,zdu,ziT] .lf))) [8,zF,zad,zew,zhX,zbB,zfJ] (.nd (.nd (.nd .lf [8,zF,zad,zew,zbB,zfJ,zdu] .lf) [8,zF,zad,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zad,zhX,zbB,zfJ,zdL] .lf)) [8,zF,zad,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [8,zF,zad,zhX,zfJ,ziT,zgz] .lf) [8,zF,zad,zic,zbB,zfJ,ziT] .lf))))
def t253 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zad,zbB,ziz,zfJ,zdu] .lf) [8,zF,zad,zbB,zjk,zfJ,ziT] (.nd .lf [8,zF,zad,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zad,zbB,zfJ,zdF,ziT] (.nd (.nd .lf [8,zF,zad,zfJ,zdu,ziT,zgz] .lf) [8,zF,zap,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zap,zas,zhX,zfJ,zdu,zjK] .lf))) [8,zF,zap,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zap,zhX,zbB,zfJ,zdu,zjK] .lf) [8,zF,zap,zhX,zcb,zfJ,zdu] (.nd .lf [8,zF,zap,zhX,zfJ,zdu,zjK] .lf)) [8,zF,zhu,zas,zhX,zfJ,zdu] (.nd (.nd .lf [8,zF,zhu,zas,zhX,zfJ,zdu,zgz] .lf) [8,zF,zhu,zas,zfJ,zdu,ziT] .lf))) [8,zF,zaj,zas,zhX,zbB,zhA,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zaj,zas,zhX,zbB,zfJ,zdu] .lf) [8,zF,zaj,zhX,zbB,zhA,zfJ,zdu] (.nd .lf [8,zF,zaj,zhX,zbB,zhA,zdu] .lf)) [8,zF,zaj,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zaj,zhX,zbB,zdu,zgh] .lf) [8,zF,zar,zas,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zar,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zar,zhX,zbB,zfJ,zdu,zgU] .lf) [8,zF,zar,zbB,zfJ,zdu,zks] (.nd .lf [8,zF,zas,zas,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zas,zaT,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zeY,zhX,zbB,zfJ,zdu] .lf) [8,zF,zas,zat,zhX,zbB,zfJ,zdu] .lf))))
def t251 : BT := .nd t252 [8,zF,zad,zie,zbB,zfJ,zdu] t253
def t255 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zav,zhX,zbB,zfJ,zdu] .lf) [8,zF,zas,zay,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zay,zbB,zhA,zdu] .lf)) [8,zF,zas,zay,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zay,zbB,zfJ,zdA] .lf) [8,zF,zas,zay,zbB,zfN,zdu] (.nd .lf [8,zF,zas,zay,zbF,zfJ,zdu] .lf))) [8,zF,zas,zay,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [8,zF,zas,zay,zfJ,zdu,zem] .lf) [8,zF,zas,zaB,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zaD,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zas,zaD,zhX,zbB,zfJ,zdS] (.nd (.nd .lf [8,zF,zas,zaD,zhX,zcb,zfJ,zdu] .lf) [8,zF,zas,zaD,zhX,zfJ,zdu,zem] .lf))) [8,zF,zas,zaD,zil,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zaD,zbB,ziz,zfJ,zdu] .lf) [8,zF,zas,zaD,zbB,zfJ,zdu,ziT] (.nd .lf [8,zF,zas,zaD,zbB,zfJ,zdA] .lf)) [8,zF,zas,zaD,zbB,zfN,zdu] (.nd (.nd .lf [8,zF,zas,zaD,zbF,zfJ,zdu] .lf) [8,zF,zas,zaW,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zaW,zbB,zfJ,zdu,zeF] .lf))) [8,zF,zas,zew,zhX,zbB,zfJ] (.nd (.nd (.nd .lf [8,zF,zas,zew,zhX,zfJ,zgz] .lf) [8,zF,zas,zew,zic,zbB,zfJ] (.nd .lf [8,zF,zas,zew,zbB,zjk,zfJ] .lf)) [8,zF,zas,zew,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zew,zbB,zfJ,zdF] .lf) [8,zF,zas,zew,zbB,zfJ,zeF] .lf))))
def t256 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zcm,zhX,zbB,zdu] .lf) [8,zF,zas,zcm,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zaY,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zas,zaY,zhX,zbB,zfJ,zdu,zha] (.nd (.nd .lf [8,zF,zas,zaY,zhX,zbB,zfJ,zdS] .lf) [8,zF,zas,zaY,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zas,zaY,zhX,zbB,zdu,zjx] .lf))) [8,zF,zas,zaY,zhX,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zaY,zhX,zcb,zfJ,zdu] .lf) [8,zF,zas,zaY,zhX,zfJ,zdu,zjK] (.nd .lf [8,zF,zas,zaY,zhX,zfJ,zdu,zgz] .lf)) [8,zF,zas,zaY,zhX,zfJ,zdu,zem] (.nd (.nd .lf [8,zF,zas,zaY,zhX,zfJ,zdw] .lf) [8,zF,zas,zaY,zhX,zfL,zdu] .lf))) [8,zF,zas,zaY,zhZ,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zaY,zil,zbB,zfJ,zdu] .lf) [8,zF,zas,zaY,zbB,ziz,zfJ,zdu] (.nd .lf [8,zF,zas,zaY,zbB,zfJ,zdu,zeF] .lf)) [8,zF,zas,zaY,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zaY,zbB,zfJ,zdu,ziT] .lf) [8,zF,zas,zaY,zbB,zfJ,zdA] .lf)) [8,zF,zas,zaY,zbB,zfN,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zaY,zbF,zfJ,zdu] .lf) [8,zF,zas,zaY,ziz,zfJ,ziT] (.nd .lf [8,zF,zas,zaY,ziz,zdu,zjx] .lf)) [8,zF,zas,zaY,zfJ,ziT,zem] (.nd (.nd .lf [8,zF,zas,zaY,zdu,zjx,zgz] .lf) [8,zF,zas,zfd,zhX,zfJ,zdu,zgz] .lf))))
def t254 : BT := .nd t255 [8,zF,zas,zew,zfJ,zdu,zgz] t256
def t250 : BT := .nd t251 [8,zF,zas,zau,zhX,zbB,zfJ,zdu] t254
def t242 : BT := .nd t243 [8,zF,zY,zay,zbB,zfJ,zdu] t250
def t226 : BT := .nd t227 [8,zw,zF,zas,zbI,zfJ,zdu] t242
def t194 : BT := .nd t195 [8,zo,zF,zas,zfJ,zdu,zeo] t226
def t130 : BT := .nd t131 [7,zaD,zbF,zbK,zfJ,zdu] t194
def t2 : BT := .nd t3 [7,zo,zF,zbB,zfJ,zdu,zkf] t130
def t264 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zfd,zfJ,ziT,zgz] .lf) [8,zF,zas,zaZ,zhX,zic,zfJ,zdu] (.nd .lf [8,zF,zas,zaZ,zhX,zfJ,zdu] .lf)) [8,zF,zas,zaZ,zhZ,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zaZ,zic,zfJ,ziT] .lf) [8,zF,zas,zba,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zba,zbF,zfJ,zdu] .lf))) [8,zF,zas,zhV,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhV,zbB,zfJ,zdu] .lf) [8,zF,zas,zhV,zbB,zfJ,zdu,zkb] (.nd .lf [8,zF,zas,zbc,zil,zbB,zfJ,zdu] .lf)) [8,zF,zas,zbd,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhW,zhX,zbB,zfJ,zdu] .lf) [8,zF,zas,zhn,zbB,zhA,zfJ,zdu] .lf))) [8,zF,zas,zhn,zbB,zhA,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhn,zbB,zfJ,zdu] .lf) [8,zF,zas,zhM,zbB,zjk,zfJ] (.nd .lf [8,zF,zas,zhM,zbB,zfJ,zdu] .lf)) [8,zF,zas,zhX,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zhY,zbB,zfJ,zdu] .lf) [8,zF,zas,zhX,zhZ,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf))) [8,zF,zas,zhX,zic,zbB,zfJ,ziT] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zic,zbB,zdu,zjx] .lf) [8,zF,zas,zhX,zic,zcb,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zic,zfJ,zdu,zgz] .lf)) [8,zF,zas,zhX,zic,zfJ,zdu,zem] (.nd (.nd .lf [8,zF,zas,zhX,zid,zbB,zfJ,zdu] .lf) [8,zF,zas,zhX,zbf,zbB,zfJ,zdu] .lf))))
def t265 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zil,zcb,zfJ,zdu] .lf) [8,zF,zas,zhX,zbx,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbx,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbx,zfJ,zdu,zkb] (.nd (.nd .lf [8,zF,zas,zhX,zjh,zbB,zfJ] .lf) [8,zF,zas,zhX,zbA,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbm,zbB,zhA,zdu] .lf))) [8,zF,zas,zhX,zbm,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbm,zhA,zfJ,zdu] .lf) [8,zF,zas,zhX,zbm,zhA,zdu] (.nd .lf [8,zF,zas,zhX,zbm,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbm,zdu,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zbt,zbB,zjk,zfJ] .lf) [8,zF,zas,zhX,zbt,zbB,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbt,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbt,zjk,zfJ,zfS] .lf) [8,zF,zas,zhX,zbt,zjm,zfJ] (.nd .lf [8,zF,zas,zhX,zbt,zfJ,zfS,zdu] .lf)) [8,zF,zas,zhX,zbt,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbt,zfJ,zem] .lf) [8,zF,zas,zhX,zbB,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zbO,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbB,zdg,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfj,zfJ,zdu] .lf) [8,zF,zas,zhX,zbB,zbD,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zbE,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbB,zbF,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zbK,zjk,zfJ] .lf) [8,zF,zas,zhX,zbB,zbK,zhA,zdu] .lf))))
def t263 : BT := .nd t264 [8,zF,zas,zhX,zil,zbB,zfJ,zdu] t265
def t267 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zbK,zfJ,zdu,zha] .lf) [8,zF,zas,zhX,zbB,zbK,zfJ,zdS] (.nd .lf [8,zF,zas,zhX,zbB,zbK,zfJ,ziT] .lf)) [8,zF,zas,zhX,zbB,zbK,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zbL,zfJ,zdu] .lf) [8,zF,zas,zhX,zbB,ziz,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbB,ziz,zfJ,ziT] .lf))) [8,zF,zas,zhX,zbB,ziz,zdu,zjx] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zji,zhA,zfJ,zdu] .lf) [8,zF,zas,zhX,zbB,zji,zhA,zfJ,zdu,zdF] (.nd .lf [8,zF,zas,zhX,zbB,zji,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbB,zji,zfJ,zgU] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zhj,zfJ,zdu,zkm] .lf) [8,zF,zas,zhX,zbB,zjk,zhx,zfJ,zfS,zdu] .lf))) [8,zF,zas,zhX,zbB,zjk,zhx,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zjk,zhA] .lf) [8,zF,zas,zhX,zbB,zjk,zcn,zfJ] (.nd .lf [8,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [8,zF,zas,zhX,zbB,zjk,zfJ,zfS] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zjk,zfJ,zfS,zdu] .lf) [8,zF,zas,zhX,zbB,zjk,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zjk,zfJ,zgU] .lf))) [8,zF,zas,zhX,zbB,zjk,zfJ,zha] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zjk,zfJ,zgh] .lf) [8,zF,zas,zhX,zbB,zjk,zjx] (.nd .lf [8,zF,zas,zhX,zbB,zjq,zfJ] .lf)) [8,zF,zas,zhX,zbB,zhx,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zcb,zfJ,zdu] .lf) [8,zF,zas,zhX,zbB,zhA,zcn,zdu] .lf))))
def t268 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zhA,zfJ,zdu,zdF] .lf) [8,zF,zas,zhX,zbB,zhA,zfJ,zdu,zha] (.nd .lf [8,zF,zas,zhX,zbB,zhA,zfJ,zdS] .lf)) [8,zF,zas,zhX,zbB,zhA,zfJ,ziT] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zhA,zdu] .lf) [8,zF,zas,zhX,zbB,zhA,zdu,zdF] (.nd .lf [8,zF,zas,zhX,zbB,zhA,zdu,zha] .lf))) [8,zF,zas,zhX,zbB,zhA,zdu,zgh] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zhA,zdu,zgz] .lf) [8,zF,zas,zhX,zbB,zhA,zdS] (.nd .lf [8,zF,zas,zhX,zbB,zhA,ziT] .lf)) [8,zF,zas,zhX,zbB,ziJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zjm,zfJ] .lf) [8,zF,zas,zhX,zbB,zcj,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbB,zcn,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zcn,zfJ,zdu,zha] .lf) [8,zF,zas,zhX,zbB,zcn,zfJ,zdS] (.nd .lf [8,zF,zas,zhX,zbB,zcn,zfJ,ziT] .lf)) [8,zF,zas,zhX,zbB,zcn,zdu,zgU,zha] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zcn,zdu,zjx] .lf) [8,zF,zas,zhX,zbB,zcv,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbB,zcv,zfJ,zdS] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zcv,zgU] .lf) [8,zF,zas,zhX,zbB,zcv,zhb] (.nd .lf [8,zF,zas,zhX,zbB,zcC,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbB,zfI,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zco,zfJ,zdu,zha] .lf) [8,zF,zas,zhX,zbB,zdr,zfJ] .lf))))
def t266 : BT := .nd t267 [8,zF,zas,zhX,zbB,zhA,zfJ,zdu] t268
def t262 : BT := .nd t263 [8,zF,zas,zhX,zbB,zbK,zfJ,zdu] t266
def t271 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zdr,zfJ,zkb] .lf) [8,zF,zas,zhX,zbB,zcp,zfJ,zdu,zdF] (.nd .lf [8,zF,zas,zhX,zbB,zcp,zfJ,zdu,zha] .lf)) [8,zF,zas,zhX,zbB,zcp,zdu,zdF,zha] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zcp,zdu,zha] .lf) [8,zF,zas,zhX,zbB,zez,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbB,zfJ,zfK,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zgn,zdu] .lf) [8,zF,zas,zhX,zbB,zfJ,zgO,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfL,zdu] .lf)) [8,zF,zas,zhX,zbB,zfJ,zfM,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfN,zdu] .lf) [8,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf))) [8,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgU] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfS,zdu,zdF] .lf) [8,zF,zas,zhX,zbB,zfJ,zfS,zdu,zha] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfS,ziT] .lf)) [8,zF,zas,zhX,zbB,zfJ,zgr,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zct,zdu] .lf) [8,zF,zas,zhX,zbB,zfJ,zdt,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zcO] .lf))) [8,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zdu] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zdv] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zdJ] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdu,zfV] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zdx] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf))))
def t272 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zgU,zha] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zgU,zkm] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zgV] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zdF,zha] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zha] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zha,zjK] .lf))) [8,zF,zas,zhX,zbB,zfJ,zdu,zha,zeF] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zha,zkb] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zjI] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zjK] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdu,zcy] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zdS] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zgh] .lf))) [8,zF,zas,zhX,zbB,zfJ,zdu,zdX] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zeF] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zjx] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdu,ziX] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zjX] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zcI] .lf))) [8,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zgD] .lf) [8,zF,zas,zhX,zbB,zfJ,zdu,zem] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zer] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdu,zky] .lf) [8,zF,zas,zhX,zbB,zfJ,zdv] .lf))))
def t270 : BT := .nd t271 [8,zF,zas,zhX,zbB,zfJ,zdu,zgU,zdF] t272
def t274 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdJ] .lf) [8,zF,zas,zhX,zbB,zfJ,zdY] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zfy] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdw] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdx] .lf) [8,zF,zas,zhX,zbB,zfJ,zdx,zdF] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zgU,zdF] .lf))) [8,zF,zas,zhX,zbB,zfJ,zgU,zdF,zha] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdA] .lf) [8,zF,zas,zhX,zbB,zfJ,zdF,zha,zem] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdF,zdS] .lf)) [8,zF,zas,zhX,zbB,zfJ,zdF,zjW] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdF,zem] .lf) [8,zF,zas,zhX,zbB,zfJ,zha,ziT] .lf))) [8,zF,zas,zhX,zbB,zfJ,zha,zem] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdG] .lf) [8,zF,zas,zhX,zbB,zfJ,zdL] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zjK,zdS] .lf)) [8,zF,zas,zhX,zbB,zfJ,zjK,ziT] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdS] .lf) [8,zF,zas,zhX,zbB,zfJ,zdS,zgh] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zdS,zdX] .lf))) [8,zF,zas,zhX,zbB,zfJ,zdS,zkb] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,zed] .lf) [8,zF,zas,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zas,zhX,zbB,zfJ,ziT,ziX] .lf)) [8,zF,zas,zhX,zbB,zfJ,ziT,zkb] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfJ,ziT,zkm] .lf) [8,zF,zas,zhX,zbB,zfJ,zja] .lf))))
def t275 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zgn,zdu] .lf) [8,zF,zas,zhX,zbB,zgn,zem] (.nd .lf [8,zF,zas,zhX,zbB,zgO,zdu] .lf)) [8,zF,zas,zhX,zbB,zfL,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfM,zdu] .lf) [8,zF,zas,zhX,zbB,zfN,zdu] (.nd .lf [8,zF,zas,zhX,zbB,zfS,zdu,zgU] .lf))) [8,zF,zas,zhX,zbB,zfS,zdu,zgU,zha] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfS,zdu,zgh] .lf) [8,zF,zas,zhX,zbB,zfS,zdu,zjW] (.nd .lf [8,zF,zas,zhX,zbB,zfS,zdu,zgz] .lf)) [8,zF,zas,zhX,zbB,zfS,zdx] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zfS,zgU,zdF] .lf) [8,zF,zas,zhX,zbB,zfT,zdu] .lf))) [8,zF,zas,zhX,zbB,zct,zgU] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zdu,zfV] .lf) [8,zF,zas,zhX,zbB,zdu,zgU,zha,zgh] (.nd .lf [8,zF,zas,zhX,zbB,zdu,zgU,zgh] .lf)) [8,zF,zas,zhX,zbB,zdu,zdF,zjx] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zdu,zha,zgh] .lf) [8,zF,zas,zhX,zbB,zdu,zha,zjx] .lf)) [8,zF,zas,zhX,zbB,zdu,zha,zgz] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zdu,zga] .lf) [8,zF,zas,zhX,zbB,zdu,zjK,zjx] (.nd .lf [8,zF,zas,zhX,zbB,zdu,zgs] .lf)) [8,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zhX,zbB,zdu,zjx,zkb] .lf) [8,zF,zas,zhX,zbB,zdu,zjx,zkm] .lf))))
def t273 : BT := .nd t274 [8,zF,zas,zhX,zbB,zfK,zdu] t275
def t269 : BT := .nd t270 [8,zF,zas,zhX,zbB,zfJ,zdv,zgU] t273
def t261 : BT := .nd t262 [8,zF,zas,zhX,zbB,zdr,zfJ,zdu] t269
def t279 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbB,zjx,ziT] .lf) [8,zF,zas,zhX,zbC,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbO,zfJ,zdu] .lf)) [8,zF,zas,zhX,zdg,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zfj,zfJ,zdu] .lf) [8,zF,zas,zhX,zbD,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbE,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbE,zfS,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zbF,zfJ,zdu] .lf) [8,zF,zas,zhX,zbK,ziz,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zbK,zcb,zfJ,zdu] .lf)) [8,zF,zas,zhX,zbK,zfJ,zdu,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zbK,zfJ,zdu,zem] .lf) [8,zF,zas,zhX,zbL,zfJ,zdu] .lf))) [8,zF,zas,zhX,zbR,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zji,zfJ,zem] .lf) [8,zF,zas,zhX,zjk,zcb,zhA] (.nd .lf [8,zF,zas,zhX,zjk,zcb,zfJ] .lf)) [8,zF,zas,zhX,zjk,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zjk,zfJ,zfS,zdu,zgz] .lf) [8,zF,zas,zhX,zjk,zfJ,zdu,zgz] (.nd .lf [8,zF,zas,zhX,zjk,zfJ,zjK] .lf))) [8,zF,zas,zhX,zjk,zfJ,zgz] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zjk,zfJ,zem] .lf) [8,zF,zas,zhX,zjk,zfJ,zhc] (.nd .lf [8,zF,zas,zhX,zjk,zfJ,zgG] .lf)) [8,zF,zas,zhX,zjk,zfS,zdu,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zjk,zfS,zgz] .lf) [8,zF,zas,zhX,zcb,zhA,zfJ,zdu] .lf))))
def t280 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zcb,zhA,zdS] .lf) [8,zF,zas,zhX,zcb,zcj,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zcb,zcn,zfJ,zdu] .lf)) [8,zF,zas,zhX,zcb,zfJ,zfS,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zcb,zfJ,zdu] .lf) [8,zF,zas,zhX,zcb,zfJ,zdu,zdF] (.nd .lf [8,zF,zas,zhX,zcb,zfJ,zdu,zjK] .lf))) [8,zF,zas,zhX,zcb,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zcb,zfJ,zdu,zeF] .lf) [8,zF,zas,zhX,zcb,zfJ,zdu,zkb] (.nd .lf [8,zF,zas,zhX,zcb,zfJ,zdS] .lf)) [8,zF,zas,zhX,zcb,zfJ,ziT] (.nd (.nd .lf [8,zF,zas,zhX,zcb,zfK,zdu] .lf) [8,zF,zas,zhX,zcb,zgn,zdu] .lf))) [8,zF,zas,zhX,zcb,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfn,zfJ,zdu] .lf) [8,zF,zas,zhX,zcc,zfJ,zdu] (.nd .lf [8,zF,zas,zhX,zcd,zfJ,zdu] .lf)) [8,zF,zas,zhX,zcg,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zhX,zhA,zfJ,zdu,zgz] .lf) [8,zF,zas,zhX,zhA,zfJ,zdu,zem] (.nd .lf [8,zF,zas,zhX,zhA,zfJ,zdF,zem] .lf))) [8,zF,zas,zhX,zhA,zdu,zjK] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zhA,zdu,zgz] .lf) [8,zF,zas,zhX,zhA,zdu,zem] (.nd .lf [8,zF,zas,zhX,zhA,zdu,zhc] .lf)) [8,zF,zas,zhX,zhA,zdu,zgG] (.nd (.nd .lf [8,zF,zas,zhX,zhA,zdF,zem] .lf) [8,zF,zas,zhX,zcn,zfJ,zdu,zgz] .lf))))
def t278 : BT := .nd t279 [8,zF,zas,zhX,zcb,zhA,zdu] t280
def t282 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zcn,zgU,zgz] .lf) [8,zF,zas,zhX,zcn,zgU,zem] (.nd .lf [8,zF,zas,zhX,zcC,zfJ,zdu,zgz] .lf)) [8,zF,zas,zhX,zco,zfS,zdu,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zcp,zfJ,zdF,zem] .lf) [8,zF,zas,zhX,zfJ,zjH,zdu] (.nd .lf [8,zF,zas,zhX,zfJ,zfS,zdu,zha,zem] .lf))) [8,zF,zas,zhX,zfJ,zfS,zdu,zjK] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zfS,zdu,zgz] .lf) [8,zF,zas,zhX,zfJ,zfS,zdu,zem] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zgU,zjK] .lf)) [8,zF,zas,zhX,zfJ,zdu,zgU,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zgU,zgz,zkm] .lf) [8,zF,zas,zhX,zfJ,zdu,zgU,zem] .lf))) [8,zF,zas,zhX,zfJ,zdu,zgU,zhc] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zdF,zha,zgz] .lf) [8,zF,zas,zhX,zfJ,zdu,zdF,zjK] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zdF,zgz] .lf)) [8,zF,zas,zhX,zfJ,zdu,zdF,zem] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zha,zjK] .lf) [8,zF,zas,zhX,zfJ,zdu,zha,zgz] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zha,zem] .lf))) [8,zF,zas,zhX,zfJ,zdu,zha,zhc] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zjK] .lf) [8,zF,zas,zhX,zfJ,zdu,zjK,zjN] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zjK,zjQ] .lf)) [8,zF,zas,zhX,zfJ,zdu,zjK,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zjK,zem] .lf) [8,zF,zas,zhX,zfJ,zdu,zjN] .lf))))
def t283 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zjM] .lf) [8,zF,zas,zhX,zfJ,zdu,zkb,zgz] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zkb,zem] .lf)) [8,zF,zas,zhX,zfJ,zdu,zcI] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zgz] .lf) [8,zF,zas,zhX,zfJ,zdu,zgz,zgD] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zgz,zkm] .lf))) [8,zF,zas,zhX,zfJ,zdu,zgA] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zem] .lf) [8,zF,zas,zhX,zfJ,zdu,zem,zer] (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zem,zkm] .lf)) [8,zF,zas,zhX,zfJ,zdu,zhc] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zcM] .lf) [8,zF,zas,zhX,zfJ,zdu,zeu] .lf))) [8,zF,zas,zhX,zfJ,zdu,zgG] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdu,zhf] .lf) [8,zF,zas,zhX,zfJ,zdw,zem] (.nd .lf [8,zF,zas,zhX,zfJ,zgU,zdF,zjK] .lf)) [8,zF,zas,zhX,zfJ,zgU,zdF,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zgU,zdF,zem] .lf) [8,zF,zas,zhX,zfJ,zgU,zdF,zhc] .lf)) [8,zF,zas,zhX,zfJ,zdF,zha,zem] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdF,zem] .lf) [8,zF,zas,zhX,zfJ,zdF,zhc] (.nd .lf [8,zF,zas,zhX,zfJ,zdF,zeu] .lf)) [8,zF,zas,zhX,zfJ,zdG,zem] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zjK,zdS] .lf) [8,zF,zas,zhX,zfJ,zjK,ziT] .lf))))
def t281 : BT := .nd t282 [8,zF,zas,zhX,zfJ,zdu,zjQ] t283
def t277 : BT := .nd t278 [8,zF,zas,zhX,zcn,zfJ,zdu,zem] t281
def t286 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfJ,zdS,zem] .lf) [8,zF,zas,zhX,zfJ,zdS,zeu] (.nd .lf [8,zF,zas,zhX,zfJ,zdS,zgG] .lf)) [8,zF,zas,zhX,zfJ,zdX,zem] (.nd (.nd .lf [8,zF,zas,zhX,zfJ,ziT,zgz] .lf) [8,zF,zas,zhX,zfJ,ziT,zgG] (.nd .lf [8,zF,zas,zhX,zfL,zdu,zgz] .lf))) [8,zF,zas,zhX,zfS,zdu,zgU,zjK] (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfS,zdu,zgU,zgz] .lf) [8,zF,zas,zhX,zfS,zdu,zgU,zem] (.nd .lf [8,zF,zas,zhX,zfS,zdu,zgU,zhc] .lf)) [8,zF,zas,zhX,zfS,zdu,zha,zgz] (.nd (.nd .lf [8,zF,zas,zhX,zfS,zdu,zgz] .lf) [8,zF,zas,zhX,zfS,zdu,zhc] .lf))) [8,zF,zas,zhX,zfS,zdu,zgG] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zhX,zfS,zdS,zgz] .lf) [8,zF,zas,zhX,zfS,ziT,zgz] (.nd .lf [8,zF,zas,zhX,zdu,zjK,zjx] .lf)) [8,zF,zas,zhX,zdu,zjx,zem] (.nd (.nd .lf [8,zF,zas,zhX,zdF,zjx,zem] .lf) [8,zF,zas,zhY,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zii,zbB,zfJ,zdu] .lf))) [8,zF,zas,ziq,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,ziu,zbB,zfJ,zdu] .lf) [8,zF,zas,zhZ,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zia,zbB,zfJ,zdu] .lf)) [8,zF,zas,zia,zbB,zfJ,ziT] (.nd (.nd .lf [8,zF,zas,zib,zbB,zfJ,zdu] .lf) [8,zF,zas,zib,zbB,zfS,zdu] .lf))))
def t287 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zic,zbB,zjk,zjx] .lf) [8,zF,zas,zic,zbB,zhA,ziT] (.nd .lf [8,zF,zas,zic,zbB,zfJ,ziT] .lf)) [8,zF,zas,zic,zbB,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zic,zbB,zjx,ziT] .lf) [8,zF,zas,zic,zfJ,zjK,ziT] (.nd .lf [8,zF,zas,zic,zfJ,ziT,zgz] .lf))) [8,zF,zas,zic,zdu,zjK,zjx] (.nd (.nd (.nd .lf [8,zF,zas,zic,zdu,zjx,zem] .lf) [8,zF,zas,zid,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zie,zbB,zfJ,zdu] .lf)) [8,zF,zas,zil,zio,zbB,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zil,zbB,zbK,zfJ,zdu] .lf) [8,zF,zas,zil,zbB,zjk,zfJ] .lf))) [8,zF,zas,zil,zbB,zjk,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zil,zbB,zhA,zfJ,zdu] .lf) [8,zF,zas,zil,zbB,zhA,zdu] (.nd .lf [8,zF,zas,zil,zbB,zhA,zdS] .lf)) [8,zF,zas,zil,zbB,zcn,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zil,zbB,zfJ,zfS,zdu] .lf) [8,zF,zas,zil,zbB,zfJ,zdu] (.nd .lf [8,zF,zas,zil,zbB,zfJ,zdu,zdF] .lf))) [8,zF,zas,zil,zbB,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [8,zF,zas,zil,zbB,zfJ,zdu,zgh] .lf) [8,zF,zas,zil,zbB,zfJ,zdu,zkb] (.nd .lf [8,zF,zas,zil,zbB,zfJ,zdS] .lf)) [8,zF,zas,zil,zbB,zfJ,ziT] (.nd (.nd .lf [8,zF,zas,zil,zbB,zfJ,zja] .lf) [8,zF,zas,zil,zbB,zfK,zdu] .lf))))
def t285 : BT := .nd t286 [8,zF,zas,zic,zbB,ziz,zfJ,zdu] t287
def t289 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zil,zjk,zfJ,zgz] .lf) [8,zF,zas,zil,zcb,zhA,zdu] (.nd .lf [8,zF,zas,zil,zcb,zfJ,zdu] .lf)) [8,zF,zas,zil,zcb,zfJ,zdS] (.nd (.nd .lf [8,zF,zas,zil,zhA,zdu,zgz] .lf) [8,zF,zas,zil,zfJ,zdu,zjK] (.nd .lf [8,zF,zas,zil,zfJ,zdu,zgz] .lf))) [8,zF,zas,zil,zfJ,zdu,zem] (.nd (.nd (.nd .lf [8,zF,zas,zil,zfJ,zdu,zgG] .lf) [8,zF,zas,zil,zfJ,zdF,zem] (.nd .lf [8,zF,zas,zil,zfJ,zdS,zgz] .lf)) [8,zF,zas,zil,zfJ,ziT,zgz] (.nd (.nd .lf [8,zF,zas,zil,zfS,zdu,zgz] .lf) [8,zF,zas,zim,zbB,zfJ,zdu] .lf))) [8,zF,zas,zbt,ziz,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbt,ziz,zfJ,zdu] .lf) [8,zF,zas,zbB,zbF,zjk,zfJ] (.nd .lf [8,zF,zas,zbB,zbF,zhA,zdu] .lf)) [8,zF,zas,zbB,zbF,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbB,zbF,zfJ,zdA] .lf) [8,zF,zas,zbB,zbF,zfN,zdu] (.nd .lf [8,zF,zas,zbB,zbI,zfJ,zdu] .lf))) [8,zF,zas,zbB,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zbK,zfJ,zdu,zeF] .lf) [8,zF,zas,zbB,zbK,zfJ,zdu,zjx] (.nd .lf [8,zF,zas,zbB,zbK,zfJ,zdu,ziT] .lf)) [8,zF,zas,zbB,zbK,zfJ,zdA] (.nd (.nd .lf [8,zF,zas,zbB,zbK,zfN,zdu] .lf) [8,zF,zas,zbB,ziz,zjk,zhA] .lf))))
def t290 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,ziz,zjk,zfJ,zfS] .lf) [8,zF,zas,zbB,ziz,zjk,zfJ,zdu] (.nd .lf [8,zF,zas,zbB,ziz,zhA,zfJ,zdu] .lf)) [8,zF,zas,zbB,ziz,zhA,zdu] (.nd (.nd .lf [8,zF,zas,zbB,ziz,zcn,zfJ,zdu] .lf) [8,zF,zas,zbB,ziz,zfJ,zfS,zdu] (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zdu] .lf))) [8,zF,zas,zbB,ziz,zfJ,zdu,zgU] (.nd (.nd (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zdu,zdF] .lf) [8,zF,zas,zbB,ziz,zfJ,zdu,zdF,zha] (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zdu,zha] .lf)) [8,zF,zas,zbB,ziz,zfJ,zdu,zjK] (.nd (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zdu,zeF] .lf) [8,zF,zas,zbB,ziz,zfJ,zdu,zkb] .lf))) [8,zF,zas,zbB,ziz,zfJ,zdu,zgz] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zdu,zjd] .lf) [8,zF,zas,zbB,ziz,zfJ,zdu,zkm] (.nd .lf [8,zF,zas,zbB,ziz,zfJ,zgU,zdF] .lf)) [8,zF,zas,zbB,ziz,zfJ,zdS] (.nd (.nd .lf [8,zF,zas,zbB,ziz,zgn,zdu] .lf) [8,zF,zas,zbB,ziz,zfS,zdu,zgU] .lf)) [8,zF,zas,zbB,ziz,zdu,zfV] (.nd (.nd (.nd .lf [8,zF,zas,zbB,ziz,zjx,ziT] .lf) [8,zF,zas,zbB,ziF,zfJ,zdu] (.nd .lf [8,zF,zas,zbB,ziB,zfJ,zdu] .lf)) [8,zF,zas,zbB,ziC,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zfN] .lf) [8,zF,zas,zbB,zjk,zfJ,zfS,zdu,zjx] .lf))))
def t288 : BT := .nd t289 [8,zF,zas,zbB,ziz,zjk,zfJ] t290
def t284 : BT := .nd t285 [8,zF,zas,zil,zjk,zcb,zfJ] t288
def t276 : BT := .nd t277 [8,zF,zas,zhX,zfJ,zdS,zgz] t284
def t260 : BT := .nd t261 [8,zF,zas,zhX,zbB,zdS,zjx] t276
def t295 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zdu,zjx] .lf) [8,zF,zas,zbB,zjk,zfJ,zdA] (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zeA] .lf)) [8,zF,zas,zbB,zjk,zfJ,zeF] (.nd (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zjx] .lf) [8,zF,zas,zbB,zjk,zfJ,ziT] (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zjW] .lf))) [8,zF,zas,zbB,zjk,zfJ,zja] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zjC] .lf) [8,zF,zas,zbB,zjk,zfJ,zjE] (.nd .lf [8,zF,zas,zbB,zjk,zfJ,zjd] .lf)) [8,zF,zas,zbB,zjk,zfN] (.nd (.nd .lf [8,zF,zas,zbB,zjk,zfN,zdu] .lf) [8,zF,zas,zbB,zjk,zfS,zdu,zjx] .lf))) [8,zF,zas,zbB,zjk,zfS,zjx] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,ziE,zfJ,zdu] .lf) [8,zF,zas,zbB,zcb,zfJ,zdA] (.nd .lf [8,zF,zas,zbB,zcb,zfN,zdu] .lf)) [8,zF,zas,zbB,zcg,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbB,ziG,zfJ,zdu] .lf) [8,zF,zas,zbB,zhA,zfJ,zdu,zjx] (.nd .lf [8,zF,zas,zbB,zhA,zfJ,zdu,ziT] .lf))) [8,zF,zas,zbB,zhA,zfJ,zdA] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zhA,zfJ,zdF,ziT] .lf) [8,zF,zas,zbB,zhA,zfN,zdu] (.nd .lf [8,zF,zas,zbB,zhA,zdu,zdA] .lf)) [8,zF,zas,zbB,zhA,zdu,zeA] (.nd (.nd .lf [8,zF,zas,zbB,zhA,zdu,zeF] .lf) [8,zF,zas,zbB,zhA,zdu,zjx] .lf))))
def t296 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zhA,zdu,zjW] .lf) [8,zF,zas,zbB,zhA,zdu,zja] (.nd .lf [8,zF,zas,zbB,zhA,zdu,zjC] .lf)) [8,zF,zas,zbB,zhA,zdu,zjE] (.nd (.nd .lf [8,zF,zas,zbB,zhA,zdu,zjd] .lf) [8,zF,zas,zbB,zhA,zdA] (.nd .lf [8,zF,zas,zbB,zhA,zdF,ziT] .lf))) [8,zF,zas,zbB,zcn,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zcn,zfJ,zdu,ziT] .lf) [8,zF,zas,zbB,zcn,zfJ,zdA] (.nd .lf [8,zF,zas,zbB,zcn,zfN,zdu] .lf)) [8,zF,zas,zbB,zcn,zgU,zjx] (.nd (.nd .lf [8,zF,zas,zbB,zcn,zgU,ziT] .lf) [8,zF,zas,zbB,zcn,zjx,ziT] .lf))) [8,zF,zas,zbB,zcC,zfJ,ziT] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zco,zfS,zdu,zjx] .lf) [8,zF,zas,zbB,zcp,zfJ,zdF,ziT] (.nd .lf [8,zF,zas,zbB,zez,zdu,zeF] .lf)) [8,zF,zas,zbB,zez,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zfN,zfS,zdu] .lf) [8,zF,zas,zbB,zfJ,zfN,zdu] (.nd .lf [8,zF,zas,zbB,zfJ,zfN,zdu,zdF] .lf))) [8,zF,zas,zbB,zfJ,zfN,zdA] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zfN,zdS] .lf) [8,zF,zas,zbB,zfJ,zfO,zdu] (.nd .lf [8,zF,zas,zbB,zfJ,zfP,zdu] .lf)) [8,zF,zas,zbB,zfJ,zfQ,zdu] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zfS,zdu,zdA] .lf) [8,zF,zas,zbB,zfJ,zfS,zdu,zha,ziT] .lf))))
def t294 : BT := .nd t295 [8,zF,zas,zbB,zhA,zdu,ziT] t296
def t298 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zfS,zdu,zjx] .lf) [8,zF,zas,zbB,zfJ,zfS,zdu,ziT] (.nd .lf [8,zF,zas,zbB,zfJ,zfS,zdA] .lf)) [8,zF,zas,zbB,zfJ,zcO,zeF] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zcO,ziT] .lf) [8,zF,zas,zbB,zfJ,zdu,zgU,zeF] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zgU,zjx] .lf))) [8,zF,zas,zbB,zfJ,zdu,zgU,ziT] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zgU,zjW] .lf) [8,zF,zas,zbB,zfJ,zdu,zgU,zks] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zdA] .lf)) [8,zF,zas,zbB,zfJ,zdu,zdA,zdF] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zdB] .lf) [8,zF,zas,zbB,zfJ,zdu,zdC] .lf))) [8,zF,zas,zbB,zfJ,zdu,zdD] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zgY] .lf) [8,zF,zas,zbB,zfJ,zdu,zdF,zha,zjx] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zdF,zeF] .lf)) [8,zF,zas,zbB,zfJ,zdu,zdF,zjx] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zdF,ziT] .lf) [8,zF,zas,zbB,zfJ,zdu,zdF,zjE] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zha,zeF] .lf))) [8,zF,zas,zbB,zfJ,zdu,zha,zjx] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zha,ziT] .lf) [8,zF,zas,zbB,zfJ,zdu,zha,zjW] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zeA] .lf)) [8,zF,zas,zbB,zfJ,zdu,zdM] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zjK,zjx] .lf) [8,zF,zas,zbB,zfJ,zdu,zjK,ziT] .lf))))
def t299 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zgk] .lf) [8,zF,zas,zbB,zfJ,zdu,zeD] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zeF] .lf)) [8,zF,zas,zbB,zfJ,zdu,zeN] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zgL] .lf) [8,zF,zas,zbB,zfJ,zdu,zeH] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,ziK] .lf))) [8,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zjx,zkb] .lf) [8,zF,zas,zbB,zfJ,zdu,zjx,zkm] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zas,zbB,zfJ,zdu,ziT,ziX] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,ziT,zkb] .lf) [8,zF,zas,zbB,zfJ,zdu,ziT,zkm] .lf))) [8,zF,zas,zbB,zfJ,zdu,zjW] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zja] .lf) [8,zF,zas,zbB,zfJ,zdu,zjC] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zjY] .lf)) [8,zF,zas,zbB,zfJ,zdu,zgA] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zeo] .lf) [8,zF,zas,zbB,zfJ,zdu,zeK] .lf)) [8,zF,zas,zbB,zfJ,zdu,ziO] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zjE] .lf) [8,zF,zas,zbB,zfJ,zdu,zjd] (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zkl] .lf)) [8,zF,zas,zbB,zfJ,zdu,zkr] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zks] .lf) [8,zF,zas,zbB,zfJ,zdu,zku] .lf))))
def t297 : BT := .nd t298 [8,zF,zas,zbB,zfJ,zdu,zdU] t299
def t293 : BT := .nd t294 [8,zF,zas,zbB,zfJ,zfS,zdu,zeF] t297
def t302 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdu,zje] .lf) [8,zF,zas,zbB,zfJ,zdu,zjF] (.nd .lf [8,zF,zas,zbB,zfJ,zgU,zdA] .lf)) [8,zF,zas,zbB,zfJ,zgU,zdF,zeF] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zgU,zdF,zjx] .lf) [8,zF,zas,zbB,zfJ,zgU,zdF,ziT] (.nd .lf [8,zF,zas,zbB,zfJ,zgU,zdF,zjW] .lf))) [8,zF,zas,zbB,zfJ,zdA] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdA,zdA] .lf) [8,zF,zas,zbB,zfJ,zdA,zdF] (.nd .lf [8,zF,zas,zbB,zfJ,zdA,zjK] .lf)) [8,zF,zas,zbB,zfJ,zdA,zdS] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdA,zgh] .lf) [8,zF,zas,zbB,zfJ,zdA,ziT] .lf))) [8,zF,zas,zbB,zfJ,zdA,zkb] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdA,zgz] .lf) [8,zF,zas,zbB,zfJ,zdA,zkm] (.nd .lf [8,zF,zas,zbB,zfJ,zdB] .lf)) [8,zF,zas,zbB,zfJ,zdC] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdD] .lf) [8,zF,zas,zbB,zfJ,zdF,zha,ziT] (.nd .lf [8,zF,zas,zbB,zfJ,zdF,zjx,ziT] .lf))) [8,zF,zas,zbB,zfJ,zdF,ziT] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdF,zjW] .lf) [8,zF,zas,zbB,zfJ,zdF,zja] (.nd .lf [8,zF,zas,zbB,zfJ,zdF,zjd] .lf)) [8,zF,zas,zbB,zfJ,zdL,ziT] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdM] .lf) [8,zF,zas,zbB,zfJ,zdS,zeF] .lf))))
def t303 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdS,ziT] .lf) [8,zF,zas,zbB,zfJ,zdS,zja] (.nd .lf [8,zF,zas,zbB,zfJ,zdS,zjC] .lf)) [8,zF,zas,zbB,zfJ,zdS,zjY] (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zdS,zjE] .lf) [8,zF,zas,zbB,zfJ,zdS,zjd] (.nd .lf [8,zF,zas,zbB,zfJ,zdU] .lf))) [8,zF,zas,zbB,zfJ,zdX,ziT] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfJ,zeF,ziT] .lf) [8,zF,zas,zbB,zfN,zfN,zdu] (.nd .lf [8,zF,zas,zbB,zfN,zfS,zdu] .lf)) [8,zF,zas,zbB,zfN,zdu] (.nd (.nd .lf [8,zF,zas,zbB,zfN,zdu,zgU] .lf) [8,zF,zas,zbB,zfN,zdu,zdA] .lf))) [8,zF,zas,zbB,zfN,zdu,zdF] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfN,zdu,zjK] .lf) [8,zF,zas,zbB,zfN,zdu,zdS] (.nd .lf [8,zF,zas,zbB,zfN,zdu,zgh] .lf)) [8,zF,zas,zbB,zfN,zdu,zjx] (.nd (.nd .lf [8,zF,zas,zbB,zfN,zdu,zkb] .lf) [8,zF,zas,zbB,zfN,zdu,zgz] (.nd .lf [8,zF,zas,zbB,zfN,zdu,zem] .lf))) [8,zF,zas,zbB,zfN,zdu,zkm] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfN,zdA] .lf) [8,zF,zas,zbB,zfN,zdS] (.nd .lf [8,zF,zas,zbB,zfO,zdu] .lf)) [8,zF,zas,zbB,zfP,zdu] (.nd (.nd .lf [8,zF,zas,zbB,zfQ,zdu] .lf) [8,zF,zas,zbB,zfS,zdu,zgU,zeF] .lf))))
def t301 : BT := .nd t302 [8,zF,zas,zbB,zfJ,zdS,zjx] t303
def t305 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfS,zdu,zgU,ziT] .lf) [8,zF,zas,zbB,zfS,zdu,zgU,zjW] (.nd .lf [8,zF,zas,zbB,zfS,zdu,zdF,zjx] .lf)) [8,zF,zas,zbB,zfS,zdu,zha,zjx] (.nd (.nd .lf [8,zF,zas,zbB,zfS,zdu,zjx] .lf) [8,zF,zas,zbB,zfS,zdu,zjx,ziT] (.nd .lf [8,zF,zas,zbB,zfS,zdu,zjW] .lf))) [8,zF,zas,zbB,zfS,zdu,zjC] (.nd (.nd (.nd .lf [8,zF,zas,zbB,zfS,zdu,zjE] .lf) [8,zF,zas,zbB,zfS,zdS,zjx] (.nd .lf [8,zF,zas,zbB,zdu,zeF,zjx] .lf)) [8,zF,zas,zdg,ziz,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zfj,ziz,zfJ,zdu] .lf) [8,zF,zas,zbF,zbF,zfJ,zdu] .lf))) [8,zF,zas,zbF,zbK,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbF,ziz,zfJ,zdu] .lf) [8,zF,zas,zbF,zjk,zfJ] (.nd .lf [8,zF,zas,zbF,zjk,zfJ,zdu] .lf)) [8,zF,zas,zbF,zhA,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbF,zhA,zdu] .lf) [8,zF,zas,zbF,zcn,zfJ,zdu] (.nd .lf [8,zF,zas,zbF,zfJ,zfN,zdu] .lf))) [8,zF,zas,zbF,zfJ,zfS,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zbF,zfJ,zdu] .lf) [8,zF,zas,zbF,zfJ,zdu,zgU] (.nd .lf [8,zF,zas,zbF,zfJ,zdu,zdA] .lf)) [8,zF,zas,zbF,zfJ,zdu,zdF] (.nd (.nd .lf [8,zF,zas,zbF,zfJ,zdu,zjK] .lf) [8,zF,zas,zbF,zfJ,zdu,zdS] .lf))))
def t306 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbF,zfJ,zdu,zeF] .lf) [8,zF,zas,zbF,zfJ,zdu,zkb] (.nd .lf [8,zF,zas,zbF,zfJ,zdu,zkm] .lf)) [8,zF,zas,zbF,zfJ,zdA] (.nd (.nd .lf [8,zF,zas,zbF,zfJ,zdS] .lf) [8,zF,zas,zbF,zfN,zdu] (.nd .lf [8,zF,zas,zbG,zfJ,zdu] .lf))) [8,zF,zas,zbH,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zas,zbI,zfJ,zdu] .lf) [8,zF,zas,zbK,ziz,zjk,zfJ] (.nd .lf [8,zF,zas,zbK,ziz,zhA,zdu] .lf)) [8,zF,zas,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbK,ziz,zfJ,zdu,zgU] .lf) [8,zF,zas,zbK,ziz,zfJ,zdS] .lf))) [8,zF,zas,zbK,ziG,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zbK,zfJ,zdu,zeA] .lf) [8,zF,zas,zbK,zfJ,zdu,zjE] (.nd .lf [8,zF,zas,zbK,zfJ,zdu,zjd] .lf)) [8,zF,zas,zbR,ziz,zfJ,zdu] (.nd (.nd .lf [8,zF,zas,zbS,zfJ,zdu] .lf) [8,zF,zas,ziz,zjk,zcb,zfJ] .lf)) [8,zF,zas,ziz,zjk,zfJ,zgz] (.nd (.nd (.nd .lf [8,zF,zas,ziz,zjk,zfJ,zem] .lf) [8,zF,zas,ziz,zcb,zhA,zdu] (.nd .lf [8,zF,zas,ziz,zcb,zfJ,zdu] .lf)) [8,zF,zas,ziz,zhA,zdu,zgz] (.nd (.nd .lf [8,zF,zas,ziz,zcj,zfJ,zdu] .lf) [8,zF,zas,ziz,zfJ,zfS,zdu,zem] .lf))))
def t304 : BT := .nd t305 [8,zF,zas,zbF,zfJ,zdu,zgh] t306
def t300 : BT := .nd t301 [8,zF,zas,zbB,zfS,zdu,zgU,zjx] t304
def t292 : BT := .nd t293 [8,zF,zas,zbB,zfJ,zdu,zkv] t300
def t310 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,ziz,zfJ,zdu,zjK] .lf) [8,zF,zas,ziz,zfJ,zdu,zgz] (.nd .lf [8,zF,zas,ziz,zfJ,zdu,zgD] .lf)) [8,zF,zas,ziz,zfJ,zdu,zem] (.nd (.nd .lf [8,zF,zas,ziz,zfJ,zdu,zhc] .lf) [8,zF,zas,ziz,zfJ,zdu,zer] (.nd .lf [8,zF,zas,ziz,zfJ,zdu,zeu] .lf))) [8,zF,zas,ziz,zfJ,zdu,zgG] (.nd (.nd (.nd .lf [8,zF,zas,ziz,zfJ,zgU,zem] .lf) [8,zF,zas,ziz,zfJ,zdF,zem] (.nd .lf [8,zF,zas,ziz,zfS,zdu,zgz] .lf)) [8,zF,zas,ziz,zdu,zgU,zgz] (.nd (.nd .lf [8,zF,zas,zjk,zfJ,zeF,zgz] .lf) [8,zF,zas,zjk,zfJ,zjx,zgz] .lf))) [8,zF,zas,zjk,zfJ,ziT,zgz] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zcb,ziG,zfJ,zdu] .lf) [8,zF,zas,zcb,zhA,zdu,zjx] (.nd .lf [8,zF,zas,zcb,zfJ,zfN,zdu] .lf)) [8,zF,zas,zcb,zfJ,zdu,zdA] (.nd (.nd .lf [8,zF,zas,zcb,zfJ,zdu,zeF] .lf) [8,zF,zas,zcb,zfJ,zdu,zjx] (.nd .lf [8,zF,zas,zcb,zfJ,zdu,ziT] .lf))) [8,zF,zas,zcb,zfJ,zdu,zjC] (.nd (.nd (.nd .lf [8,zF,zas,zcb,zfJ,zdu,zjE] .lf) [8,zF,zas,zcb,zfJ,zdu,zjd] (.nd .lf [8,zF,zas,zcb,zfJ,zdA] .lf)) [8,zF,zas,zcb,zfJ,zdF,ziT] (.nd (.nd .lf [8,zF,zas,zcb,zfJ,zdS,zjx] .lf) [8,zF,zas,zcb,zfN,zdu] .lf))))
def t311 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zcg,zfJ,zdu] .lf) [8,zF,zas,ziG,zfJ,zdu,zjK] (.nd .lf [8,zF,zas,zhA,zdu,ziT,zgz] .lf)) [8,zF,zas,zcC,zfJ,ziT,zgz] (.nd (.nd .lf [8,zF,zas,zfJ,zfN,zdu,zjK] .lf) [8,zF,zas,zfJ,zfN,zdu,zem] (.nd .lf [8,zF,zas,zfJ,zfS,zdu,zjx,zem] .lf))) [8,zF,zas,zfJ,zfS,zdu,ziT,zem] (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zdA,zjK] .lf) [8,zF,zas,zfJ,zdu,zdA,zgz] (.nd .lf [8,zF,zas,zfJ,zdu,zdF,zjx,zgz] .lf)) [8,zF,zas,zfJ,zdu,zjK,zeF] (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zjK,zjx] .lf) [8,zF,zas,zfJ,zdu,zjK,ziT] .lf))) [8,zF,zas,zfJ,zdu,zjK,zjW] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zjK,zja] .lf) [8,zF,zas,zfJ,zdu,zjK,zjC] (.nd .lf [8,zF,zas,zfJ,zdu,zjK,zeK] .lf)) [8,zF,zas,zfJ,zdu,zjK,zjE] (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zjK,zjd] .lf) [8,zF,zas,zfJ,zdu,zeF,zgz] (.nd .lf [8,zF,zas,zfJ,zdu,zeF,zem] .lf))) [8,zF,zas,zfJ,zdu,zeF,zhc] (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zjx,zgz] .lf) [8,zF,zas,zfJ,zdu,zjx,zem] (.nd .lf [8,zF,zas,zfJ,zdu,zjx,zhc] .lf)) [8,zF,zas,zfJ,zdu,ziT,zgz] (.nd (.nd .lf [8,zF,zas,zfJ,zdu,ziT,zem] .lf) [8,zF,zas,zfJ,zdu,zjW,zgz] .lf))))
def t309 : BT := .nd t310 [8,zF,zas,zcb,zfS,zdu,zjx] t311
def t313 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zgz,zjE] .lf) [8,zF,zas,zfJ,zdu,zgz,zjd] (.nd .lf [8,zF,zas,zfJ,zdu,zgz,zks] .lf)) [8,zF,zas,zfJ,zdu,zgA] (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zem,zjE] .lf) [8,zF,zas,zfJ,zdu,zem,zjd] (.nd .lf [8,zF,zas,zfJ,zdu,zem,zkl] .lf))) [8,zF,zas,zfJ,zdu,zem,zks] (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdu,zeo] .lf) [8,zF,zas,zfJ,zgU,ziT,zem] (.nd .lf [8,zF,zas,zfJ,zdA,zjK] .lf)) [8,zF,zas,zfJ,zdA,zgz] (.nd (.nd .lf [8,zF,zas,zfJ,zdA,zem] .lf) [8,zF,zas,zfJ,zdF,zjK,ziT] .lf))) [8,zF,zas,zfJ,zdF,zeF,zem] (.nd (.nd (.nd (.nd .lf [8,zF,zas,zfJ,zdF,zjx,zem] .lf) [8,zF,zas,zfJ,zdF,ziT,zgz] (.nd .lf [8,zF,zas,zfJ,zdF,ziT,zem] .lf)) [8,zF,zas,zfJ,zdF,zem,zjd] (.nd (.nd .lf [8,zF,zas,zfJ,zdS,zjx,zem] .lf) [8,zF,zas,zfJ,zdS,ziT,zgz] (.nd .lf [8,zF,zas,zfN,zdu,zjK] .lf))) [8,zF,zas,zfN,zdu,zgz] (.nd (.nd (.nd .lf [8,zF,zas,zfN,zdu,zem] .lf) [8,zF,zas,zfS,zdu,zjK,zjx] (.nd .lf [8,zF,zas,zfS,zdu,zeF,zgz] .lf)) [8,zF,zas,zfS,zdu,zjx,zgz] (.nd (.nd .lf [8,zF,zas,zfS,zdu,zjx,zem] .lf) [8,zF,zas,zfS,zdu,ziT,zgz] .lf))))
def t314 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zas,zdu,zgU,zjx,zgz] .lf) [8,zF,zaL,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zaT,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zaT,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zcY,zhX,zbB,zfJ,zdu] .lf) [8,zF,zeY,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zeY,zil,zbB,zfJ,zdu] .lf))) [8,zF,zat,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zau,zhX,zbB,zfJ,zdu] .lf) [8,zF,zav,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zay,zhX,zbB,zfJ,zdu] .lf)) [8,zF,zay,zbB,zfJ,zfN,zdu] (.nd (.nd .lf [8,zF,zay,zbB,zfJ,zdu,zdA] .lf) [8,zF,zay,zbB,zfJ,zdu,zdS] .lf))) [8,zF,zay,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd (.nd .lf [8,zF,zay,zbB,zfJ,zdA] .lf) [8,zF,zay,zbB,zfJ,zdS] (.nd .lf [8,zF,zay,zbB,zfN,zdu] .lf)) [8,zF,zay,zbF,zfJ,zdu] (.nd (.nd .lf [8,zF,zay,zcb,zfJ,zdu] .lf) [8,zF,zaD,zew,zbB,zfJ,zdu] .lf)) [8,zF,zaD,zaY,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zic,zbB,zfJ,zdu] .lf) [8,zF,zaD,zhX,zbB,zjk,zfJ] (.nd .lf [8,zF,zaD,zhX,zbB,zjk,zfJ,zdu] .lf)) [8,zF,zaD,zhX,zbB,zhA,zfJ,zdu] (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zhA,zdu] .lf) [8,zF,zaD,zhX,zbB,zhA,ziT] .lf))))
def t312 : BT := .nd t313 [8,zF,zas,zfS,zdu,zgz,zjE] t314
def t308 : BT := .nd t309 [8,zF,zas,zfJ,zdu,zja,zgz] t312
def t317 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zfS,zdu] .lf) [8,zF,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,zgU] .lf)) [8,zF,zaD,zhX,zbB,zfJ,zdu,zgU,zha] (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,zdF] .lf) [8,zF,zaD,zhX,zbB,zfJ,zdu,zdF,zha] (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,zha] .lf))) [8,zF,zaD,zhX,zbB,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,zdX] .lf) [8,zF,zaD,zhX,zbB,zfJ,zdu,zeF] (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,ziT] .lf)) [8,zF,zaD,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zdu,zgz] .lf) [8,zF,zaD,zhX,zbB,zfJ,zdu,zem] .lf))) [8,zF,zaD,zhX,zbB,zfJ,zdx] (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zfJ,zgU,zdF] .lf) [8,zF,zaD,zhX,zbB,zfJ,ziT] (.nd .lf [8,zF,zaD,zhX,zbB,zfS,zdu,zgU] .lf)) [8,zF,zaD,zhX,zbB,zdu,zjx] (.nd (.nd .lf [8,zF,zaD,zhX,zbB,zjx,ziT] .lf) [8,zF,zaD,zhX,zbE,zfJ,zdu] (.nd .lf [8,zF,zaD,zhX,zjk,zfJ,zem] .lf))) [8,zF,zaD,zhX,zcb,zfJ,zdS] (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zhA,zdu,zgz] .lf) [8,zF,zaD,zhX,zhA,zdu,zem] (.nd .lf [8,zF,zaD,zhX,zfJ,zdu,zjK] .lf)) [8,zF,zaD,zhX,zfJ,zdu,zgz] (.nd (.nd .lf [8,zF,zaD,zhX,zfJ,zdu,zem] .lf) [8,zF,zaD,zhX,zfJ,zdu,zhc] .lf))))
def t318 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zhX,zfJ,zjK,ziT] .lf) [8,zF,zaD,zhX,zfJ,zdS,zem] (.nd .lf [8,zF,zaD,zhX,zfJ,ziT,zgz] .lf)) [8,zF,zaD,zhX,zfS,zdu,zgz] (.nd (.nd .lf [8,zF,zaD,zhX,zdu,zjK,zjx] .lf) [8,zF,zaD,zhX,zdu,zjx,zem] (.nd .lf [8,zF,zaD,zib,zbB,zfJ,zdu] .lf))) [8,zF,zaD,zic,zbB,zfJ,ziT] (.nd (.nd (.nd .lf [8,zF,zaD,zil,zbB,zfJ,zdS] .lf) [8,zF,zaD,zil,zcb,zfJ,zdu] (.nd .lf [8,zF,zaD,zbB,zbF,zfJ,zdu] .lf)) [8,zF,zaD,zbB,zbS,zfJ,zdu] (.nd (.nd .lf [8,zF,zaD,zbB,ziz,zjk,zfJ] .lf) [8,zF,zaD,zbB,ziz,zhA,zdu] .lf))) [8,zF,zaD,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zbB,zjk,zfJ,zeF] .lf) [8,zF,zaD,zbB,zhA,zdu,zeF] (.nd .lf [8,zF,zaD,zbB,zhA,zdu,ziT] .lf)) [8,zF,zaD,zbB,zfJ,zfN,zdu] (.nd (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zgU,zeF] .lf) [8,zF,zaD,zbB,zfJ,zdu,zdA] .lf)) [8,zF,zaD,zbB,zfJ,zdu,zdF,zjx] (.nd (.nd (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zeA] .lf) [8,zF,zaD,zbB,zfJ,zdu,zgb] (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zdM] .lf)) [8,zF,zaD,zbB,zfJ,zdu,zeF] (.nd (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zjx] .lf) [8,zF,zaD,zbB,zfJ,zdu,ziT] .lf))))
def t316 : BT := .nd t317 [8,zF,zaD,zhX,zfJ,zdF,zem] t318
def t320 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zjE] .lf) [8,zF,zaD,zbB,zfJ,zdu,zjd] (.nd .lf [8,zF,zaD,zbB,zfJ,zdu,zks] .lf)) [8,zF,zaD,zbB,zfJ,zdA] (.nd (.nd .lf [8,zF,zaD,zbB,zfJ,zdF,ziT] .lf) [8,zF,zaD,zbB,zfJ,zdM] (.nd .lf [8,zF,zaD,zbB,zfJ,zdS,ziT] .lf))) [8,zF,zaD,zbB,zfN,zdu] (.nd (.nd (.nd .lf [8,zF,zaD,zbB,zfS,zdu,zjx] .lf) [8,zF,zaD,zbF,zfJ,zdu] (.nd .lf [8,zF,zaD,zbK,ziz,zfJ,zdu] .lf)) [8,zF,zaD,zbS,zfJ,zdu] (.nd (.nd .lf [8,zF,zaD,ziz,zcb,zfJ,zdu] .lf) [8,zF,zaD,ziz,zfJ,zdu,zgz] .lf))) [8,zF,zaD,ziz,zfJ,zdu,zem] (.nd (.nd (.nd (.nd .lf [8,zF,zaD,zfJ,zdu,zjK,zeF] .lf) [8,zF,zaD,zfJ,zdu,zjK,ziT] (.nd .lf [8,zF,zaD,zfJ,zdu,zeF,zgz] .lf)) [8,zF,zaD,zfJ,zdu,zeF,zem] (.nd (.nd .lf [8,zF,zaD,zfJ,zdu,zjx,zgz] .lf) [8,zF,zaD,zfJ,zdu,zjx,zem] (.nd .lf [8,zF,zaD,zfJ,zdu,ziT,zgz] .lf))) [8,zF,zaD,zfJ,zdu,ziT,zem] (.nd (.nd (.nd .lf [8,zF,zaD,zfJ,zdu,zem,zjd] .lf) [8,zF,zaY,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [8,zF,zaY,zhX,zbB,zfJ,zdu,zgh] .lf)) [8,zF,zaY,zil,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zaY,ziz,zcb,zfJ,zdu] .lf) [8,zF,zhV,zhX,zbB,zfJ,zdu,zkb] .lf))))
def t321 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhV,zbB,zdr,zfJ] .lf) [8,zF,zhV,zbB,zdr,zfJ,zdu] (.nd .lf [8,zF,zhV,zbB,zfJ,zdu,zkb] .lf)) [8,zF,zbd,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zhX,zic,zbB,zcb,zfJ,zdu] .lf) [8,zF,zhX,zbf,zbB,zfJ,zdu] (.nd .lf [8,zF,zhX,zbf,zcb,zfJ,zdu] .lf))) [8,zF,zhX,zil,zjk,zcb,zfJ] (.nd (.nd (.nd .lf [8,zF,zhX,zil,zcb,zhA,zdu] .lf) [8,zF,zhX,zil,zcb,zfJ,zdu] (.nd .lf [8,zF,zhX,zil,zcb,zfJ,zdS] .lf)) [8,zF,zhX,zil,zcb,zfJ,ziT] (.nd (.nd .lf [8,zF,zhX,zil,zfJ,zdu,zgG] .lf) [8,zF,zhX,zbi,zbB,zfJ,zdu] .lf))) [8,zF,zhX,zbx,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbx,zcb,zfJ,zdu] .lf) [8,zF,zhX,zbx,zfJ,zdu,zkb] (.nd .lf [8,zF,zhX,zhw,zbB,zfJ,zdu] .lf)) [8,zF,zhX,zbB,zbK,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zhX,zbB,zbK,zfJ,zdu,zgh] .lf) [8,zF,zhX,zbB,zbK,zfJ,zdu,zkb] .lf)) [8,zF,zhX,zbB,zjk,zcb,zhA] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zjk,zcb,zfJ] .lf) [8,zF,zhX,zbB,zjk,zcj,zfJ] (.nd .lf [8,zF,zhX,zbB,zjk,zfJ,zfS,zdu,zgh] .lf)) [8,zF,zhX,zbB,zjk,zfJ,zfS,zgh] (.nd (.nd .lf [8,zF,zhX,zbB,zjk,zfJ,zdu,zgh] .lf) [8,zF,zhX,zbB,zjk,zfJ,zgh] .lf))))
def t319 : BT := .nd t320 [8,zF,zhV,zil,zbB,zfJ,zdu] t321
def t315 : BT := .nd t316 [8,zF,zaD,zbB,zfJ,zdu,zjW] t319
def t307 : BT := .nd t308 [8,zF,zaD,zhX,zbB,zcn,zfJ,zdu] t315
def t291 : BT := .nd t292 [8,zF,zas,ziz,zfJ,zdu,zdF,zgz] t307
def t259 : BT := .nd t260 [8,zF,zas,zbB,zjk,zfJ,zfS,zjx] t291
def t327 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zjk,zfJ,zkb] .lf) [8,zF,zhX,zbB,zjk,zfJ,zgG] (.nd .lf [8,zF,zhX,zbB,zjk,zgU,zgh] .lf)) [8,zF,zhX,zbB,zcb,zhA,zfJ,zdu] (.nd (.nd .lf [8,zF,zhX,zbB,zcb,zhA,zdu] .lf) [8,zF,zhX,zbB,zcb,zcn,zfJ,zdu] (.nd .lf [8,zF,zhX,zbB,zcb,zfJ,zfS,zdu] .lf))) [8,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zcb,zfJ,zdu,zdF] .lf) [8,zF,zhX,zbB,zcb,zfJ,zdu,zjK] (.nd .lf [8,zF,zhX,zbB,zcb,zfJ,zdu,zdS] .lf)) [8,zF,zhX,zbB,zcb,zfJ,zdu,zeF] (.nd (.nd .lf [8,zF,zhX,zbB,zcb,zfJ,zdu,zkb] .lf) [8,zF,zhX,zbB,zcb,zfJ,zdu,zgz] .lf))) [8,zF,zhX,zbB,zcb,zfJ,zdu,zem] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zcb,zfJ,zdu,zkm] .lf) [8,zF,zhX,zbB,zcb,zfJ,ziT] (.nd .lf [8,zF,zhX,zbB,zcb,zgn,zdu] .lf)) [8,zF,zhX,zbB,zcb,zdu,zjx] (.nd (.nd .lf [8,zF,zhX,zbB,zcb,zjx,ziT] .lf) [8,zF,zhX,zbB,zcc,zfJ,zdu] (.nd .lf [8,zF,zhX,zbB,zcg,zfJ,zdu] .lf))) [8,zF,zhX,zbB,zhA,zcj,zdu] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zhA,zfJ,zdu,zgh] .lf) [8,zF,zhX,zbB,zhA,zdu,zgh] (.nd .lf [8,zF,zhX,zbB,zhA,zdu,zgl] .lf)) [8,zF,zhX,zbB,zhA,zdu,zkb] (.nd (.nd .lf [8,zF,zhX,zbB,zhA,zdu,zgG] .lf) [8,zF,zhX,zbB,zhA,ziT,zkb] .lf))))
def t328 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zcj,zfJ,zdu] .lf) [8,zF,zhX,zbB,zcj,zfJ,ziT] (.nd .lf [8,zF,zhX,zbB,zcj,zdu,zjx] .lf)) [8,zF,zhX,zbB,zcn,zfJ,zdu,zgh] (.nd (.nd .lf [8,zF,zhX,zbB,zdr,zfJ,zdu,zkb] .lf) [8,zF,zhX,zbB,zdr,zfJ,zdS] (.nd .lf [8,zF,zhX,zbB,zdr,zfJ,zkb] .lf))) [8,zF,zhX,zbB,zfJ,zjH,zdu] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zfS,zdu,zgh] .lf) [8,zF,zhX,zbB,zfJ,zfS,zdu,zgl] (.nd .lf [8,zF,zhX,zbB,zfJ,zfS,zdu,zkb] .lf)) [8,zF,zhX,zbB,zfJ,zct,zdu,zgh] (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zdv,zgh] .lf) [8,zF,zhX,zbB,zfJ,zdu,zgU,zgh] .lf))) [8,zF,zhX,zbB,zfJ,zdu,zgU,zgh,zkm] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zgU,zkb] .lf) [8,zF,zhX,zbB,zfJ,zdu,zdF,zha,zgh] (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zdF,zgh] .lf)) [8,zF,zhX,zbB,zfJ,zdu,zdF,zkb] (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zha,zgh] .lf) [8,zF,zhX,zbB,zfJ,zdu,zha,zgl] (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zha,zkb] .lf))) [8,zF,zhX,zbB,zfJ,zdu,zjK,zgh] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zcy] .lf) [8,zF,zhX,zbB,zfJ,zdu,zdS,zkb] (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [8,zF,zhX,zbB,zfJ,zdu,zgh,ziT] (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zgh,zkb] .lf) [8,zF,zhX,zbB,zfJ,zdu,zgh,zem] .lf))))
def t326 : BT := .nd t327 [8,zF,zhX,zbB,zjm,zfJ,zkb] t328
def t330 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zgl] .lf) [8,zF,zhX,zbB,zfJ,zdu,zjZ] (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [8,zF,zhX,zbB,zfJ,zdu,zkc] (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zki] .lf) [8,zF,zhX,zbB,zfJ,zdu,zkf] (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zcM] .lf))) [8,zF,zhX,zbB,zfJ,zdu,zgG] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zdu,zgI] .lf) [8,zF,zhX,zbB,zfJ,zgU,zdF,zgh] (.nd .lf [8,zF,zhX,zbB,zfJ,zgU,zdF,zkb] .lf)) [8,zF,zhX,zbB,zfJ,zdS,zkb] (.nd (.nd .lf [8,zF,zhX,zbB,zfJ,zgh,ziT] .lf) [8,zF,zhX,zbB,zfJ,zgl,ziT] .lf))) [8,zF,zhX,zbB,zfJ,ziT,zkb] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zfS,zdu,zgU,zgh] .lf) [8,zF,zhX,zbB,zfS,zdu,zgU,zgl] (.nd .lf [8,zF,zhX,zbB,zfS,zdu,zgU,zkb] .lf)) [8,zF,zhX,zbB,zfS,zdu,zdS,zgh] (.nd (.nd .lf [8,zF,zhX,zbB,zct,zgU,zgh] .lf) [8,zF,zhX,zbB,zdu,zfV,zgh] (.nd .lf [8,zF,zhX,zbB,zdu,zgU,zha,zgh] .lf))) [8,zF,zhX,zbB,zdu,zgU,zcy] (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zdu,zgU,zgh] .lf) [8,zF,zhX,zbB,zdu,zgU,zgh,zkm] (.nd .lf [8,zF,zhX,zbB,zdu,zgU,zgl] .lf)) [8,zF,zhX,zbB,zdu,zgU,zgG] (.nd (.nd .lf [8,zF,zhX,zbB,zdu,zjx,zkb] .lf) [8,zF,zhX,zbB,zgU,zdF,zgh] .lf))))
def t331 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zbB,zgU,zgh,zem] .lf) [8,zF,zhX,zbB,zjx,ziT,zkb] (.nd .lf [8,zF,zhX,zbO,zcb,zfJ,zdu] .lf)) [8,zF,zhX,zbR,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zhX,ziz,zjk,zcb,zfJ] .lf) [8,zF,zhX,ziz,zcb,zhA,zdu] (.nd .lf [8,zF,zhX,ziz,zcb,zfJ,zdu] .lf))) [8,zF,zhX,ziz,zcb,zfJ,ziT] (.nd (.nd (.nd .lf [8,zF,zhX,ziz,zcb,zdu,zjx] .lf) [8,zF,zhX,ziz,zcj,zfJ,zdu] (.nd .lf [8,zF,zhX,ziz,zfJ,zdu,zgG] .lf)) [8,zF,zhX,zjk,zcb,zfJ,zgh] (.nd (.nd .lf [8,zF,zhX,zjk,zcb,zfJ,zgz] .lf) [8,zF,zhX,zjk,zfJ,zgh,zgz] .lf))) [8,zF,zhX,zcb,zhA,zdu,zgh] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zcb,zhA,zdu,zgz] .lf) [8,zF,zhX,zcb,zfJ,zdu,zjK] (.nd .lf [8,zF,zhX,zcb,zfJ,zdu,zgh] .lf)) [8,zF,zhX,zcb,zfJ,zdu,zjC] (.nd (.nd .lf [8,zF,zhX,zcb,zfJ,zdu,zkb] .lf) [8,zF,zhX,zcb,zfJ,zdu,zgz] .lf)) [8,zF,zhX,zcb,zfJ,zdu,zjE] (.nd (.nd (.nd .lf [8,zF,zhX,zcb,zfJ,zdS,zgh] .lf) [8,zF,zhX,zcb,zfS,zdu,zgh] (.nd .lf [8,zF,zhX,zcb,zfS,zdu,zgz] .lf)) [8,zF,zhX,zcb,zdu,zgU,zgh] (.nd (.nd .lf [8,zF,zhX,zhA,zdu,zgh,zgG] .lf) [8,zF,zhX,zcj,zfJ,zdu,zjK] .lf))))
def t329 : BT := .nd t330 [8,zF,zhX,zbB,zgU,zgh,ziT] t331
def t325 : BT := .nd t326 [8,zF,zhX,zbB,zfJ,zdu,zcB] t329
def t334 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zfJ,zdu,zdF,zgh,zgz] .lf) [8,zF,zhX,zfJ,zdu,zjK,zgh] (.nd .lf [8,zF,zhX,zfJ,zdu,zjK,zgl] .lf)) [8,zF,zhX,zfJ,zdu,zjK,zkb] (.nd (.nd .lf [8,zF,zhX,zfJ,zdu,zjK,zgG] .lf) [8,zF,zhX,zfJ,zdu,zgh,zgz] (.nd .lf [8,zF,zhX,zfJ,zdu,zgh,zem] .lf))) [8,zF,zhX,zfJ,zdu,zgh,zhc] (.nd (.nd (.nd .lf [8,zF,zhX,zfJ,zdu,zgh,zgG] .lf) [8,zF,zhX,zfJ,zdu,zgl,zgz] (.nd .lf [8,zF,zhX,zfJ,zdu,zgl,zem] .lf)) [8,zF,zhX,zfJ,zdu,zkb,zgz] (.nd (.nd .lf [8,zF,zhX,zfJ,zdu,zkb,zem] .lf) [8,zF,zhX,zfJ,zdu,zkb,zhc] .lf))) [8,zF,zhX,zfJ,zdu,zkb,zeu] (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zfJ,zdu,zkb,zgG] .lf) [8,zF,zhX,zfJ,zdu,zgz,zgG] (.nd .lf [8,zF,zhX,zfJ,zdu,zgz,zgI] .lf)) [8,zF,zhX,zfJ,zdF,zgh,zem] (.nd (.nd .lf [8,zF,zhX,zfJ,zdF,zkb,zem] .lf) [8,zF,zhX,zfJ,zjK,ziT,zkb] (.nd .lf [8,zF,zhX,zfJ,zdS,zkb,zem] .lf))) [8,zF,zhX,zfJ,zgh,ziT,zgz] (.nd (.nd (.nd .lf [8,zF,zhX,zfJ,ziT,zkb,zgz] .lf) [8,zF,zhX,zfS,zdu,zgh,zgz] (.nd .lf [8,zF,zhX,zfS,zdu,zgl,zgz] .lf)) [8,zF,zhX,zfS,zdu,zkb,zgz] (.nd (.nd .lf [8,zF,zhX,zfS,zdu,zgz,zgG] .lf) [8,zF,zhX,zdu,zgU,zjK,zgh] .lf))))
def t335 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zhX,zdu,zgU,zgh,zem] .lf) [8,zF,zhX,zdu,zgU,zgh,zhc] (.nd .lf [8,zF,zic,zbB,zcb,zfJ,ziT] .lf)) [8,zF,zic,zbB,zfJ,zgh,ziT] (.nd (.nd .lf [8,zF,zic,zbB,zfJ,ziT,zkb] .lf) [8,zF,zic,ziz,zcb,zfJ,zdu] (.nd .lf [8,zF,zbf,zil,zbB,zfJ,zdu] .lf))) [8,zF,zil,zil,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zil,zio,zcb,zfJ,zdu] .lf) [8,zF,zil,zbB,zjk,zcb,zfJ] (.nd .lf [8,zF,zil,zbB,zjk,zfJ,zgh] .lf)) [8,zF,zil,zbB,zcb,zhA,zdu] (.nd (.nd .lf [8,zF,zil,zbB,zcb,zfJ,zdu] .lf) [8,zF,zil,zbB,zhA,zdu,zgh] .lf))) [8,zF,zil,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd (.nd .lf [8,zF,zil,zbB,zfJ,zdu,zkb] .lf) [8,zF,zil,zbB,zfJ,zdu,zgG] (.nd .lf [8,zF,zil,zbB,zfJ,zdS,zgh] .lf)) [8,zF,zil,zbB,zfJ,ziT,zkb] (.nd (.nd .lf [8,zF,zil,zbB,zfS,zdu,zgh] .lf) [8,zF,zil,zbB,zdu,zgU,zgh] (.nd .lf [8,zF,zil,zbK,zcb,zfJ,zdu] .lf))) [8,zF,zil,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zil,zjk,zcb,zfJ] .lf) [8,zF,zil,zjk,zcb,zfJ,zdu] (.nd .lf [8,zF,zil,zcb,ziG,zfJ,zdu] .lf)) [8,zF,zil,zcb,zhA,zfJ,zdu] (.nd (.nd .lf [8,zF,zil,zcb,zhA,zdu] .lf) [8,zF,zil,zcb,zcn,zfJ,zdu] .lf))))
def t333 : BT := .nd t334 [8,zF,zhX,zdu,zgU,zgh,zgz] t335
def t337 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zil,zcb,zfJ,zdu] .lf) [8,zF,zil,zcb,zfJ,zdu,zgU] (.nd .lf [8,zF,zil,zcb,zfJ,zdu,zdF] .lf)) [8,zF,zil,zcb,zfJ,zdu,zjK] (.nd (.nd .lf [8,zF,zil,zcb,zfJ,zdu,zgh] .lf) [8,zF,zil,zcb,zfJ,zdu,zeD] (.nd .lf [8,zF,zil,zcb,zfJ,zdu,zeF] .lf))) [8,zF,zil,zcb,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [8,zF,zil,zcb,zfJ,zdu,zkb] .lf) [8,zF,zil,zcb,zfJ,zdu,zgz] (.nd .lf [8,zF,zil,zcb,zfJ,zdu,zkm] .lf)) [8,zF,zil,zcb,zfJ,zdS] (.nd (.nd .lf [8,zF,zil,zcb,zfJ,ziT] .lf) [8,zF,zil,zcb,zfJ,zja] .lf))) [8,zF,zil,zfJ,zjH,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zil,zfJ,zdu,zjK,zkb] .lf) [8,zF,zil,zfJ,zdu,zgG] (.nd .lf [8,zF,zbB,zbF,zfJ,zdu,zgh] .lf)) [8,zF,zbB,zbF,zfJ,zdu,zkb] (.nd (.nd .lf [8,zF,zbB,ziz,zjk,zcb,zfJ] .lf) [8,zF,zbB,ziz,zjk,zfJ,zgh] (.nd .lf [8,zF,zbB,ziz,zjk,zfJ,zkb] .lf))) [8,zF,zbB,ziz,zcb,zhA,zdu] (.nd (.nd (.nd .lf [8,zF,zbB,ziz,zcb,zfJ,zdu] .lf) [8,zF,zbB,ziz,zhA,zdu,zgh] (.nd .lf [8,zF,zbB,ziz,zhA,zdu,zkb] .lf)) [8,zF,zbB,ziz,zcj,zfJ,zdu] (.nd (.nd .lf [8,zF,zbB,ziz,zdr,zfJ,zkb] .lf) [8,zF,zbB,ziz,zfJ,zdu,zdF,zgh] .lf))))
def t338 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zbB,ziz,zfJ,zdu,zgl] .lf) [8,zF,zbB,ziz,zfJ,zdu,zkb] (.nd .lf [8,zF,zbB,ziz,zfJ,zdu,zgG] .lf)) [8,zF,zbB,ziz,zfJ,zdS,zkb] (.nd (.nd .lf [8,zF,zbB,ziz,zdu,zgU,zgh] .lf) [8,zF,zbB,zjk,zfJ,zgh,zjx] (.nd .lf [8,zF,zbB,zjk,zfJ,ziT,zkb] .lf))) [8,zF,zbB,zcb,ziG,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,zbB,zcb,zhA,zdu,zjx] .lf) [8,zF,zbB,zcb,zfJ,zfN,zdu] (.nd .lf [8,zF,zbB,zcb,zfJ,zdu,zeF] .lf)) [8,zF,zbB,zcb,zfJ,zdu,zjx] (.nd (.nd .lf [8,zF,zbB,zcb,zfJ,zdu,ziT] .lf) [8,zF,zbB,zcb,zfJ,zdu,zjW] .lf))) [8,zF,zbB,zcb,zfJ,zdu,zja] (.nd (.nd (.nd (.nd .lf [8,zF,zbB,zcb,zfJ,zdu,zjC] .lf) [8,zF,zbB,zcb,zfJ,zdu,zjE] (.nd .lf [8,zF,zbB,zcb,zfJ,zdu,zjd] .lf)) [8,zF,zbB,zcb,zfJ,zdA] (.nd (.nd .lf [8,zF,zbB,zcb,zfJ,zdF,ziT] .lf) [8,zF,zbB,zcb,zfN,zdu] .lf)) [8,zF,zbB,zcb,zfS,zdu,zjx] (.nd (.nd (.nd .lf [8,zF,zbB,ziG,zfJ,zdu,zkb] .lf) [8,zF,zbB,zhA,zdu,ziT,zkb] (.nd .lf [8,zF,zbB,zcj,zfJ,zdu,zeF] .lf)) [8,zF,zbB,zcj,zfJ,zdu,zjx] (.nd (.nd .lf [8,zF,zbB,zcj,zfJ,zdu,ziT] .lf) [8,zF,zbB,zfJ,zfN,zdu,zgh] .lf))))
def t336 : BT := .nd t337 [8,zF,zbB,ziz,zfJ,zdu,zgh] t338
def t332 : BT := .nd t333 [8,zF,zil,zcb,zfJ,zfS,zdu] t336
def t324 : BT := .nd t325 [8,zF,zhX,zcj,zfJ,zdu,zgz] t332
def t342 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zdA,zgh] .lf) [8,zF,zbB,zfJ,zdu,zdA,zkb] (.nd .lf [8,zF,zbB,zfJ,zdu,zdF,zgh,zeF] .lf)) [8,zF,zbB,zfJ,zdu,zdF,zgh,zjx] (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zcy,ziT] .lf) [8,zF,zbB,zfJ,zdu,zgh,zeF] (.nd .lf [8,zF,zbB,zfJ,zdu,zgh,zjx] .lf))) [8,zF,zbB,zfJ,zdu,zgh,ziT] (.nd (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zgh,zjW] .lf) [8,zF,zbB,zfJ,zdu,zgh,zjC] (.nd .lf [8,zF,zbB,zfJ,zdu,zgh,zjY] .lf)) [8,zF,zbB,zfJ,zdu,zgh,zjE] (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zgh,zjd] .lf) [8,zF,zbB,zfJ,zdu,zgh,zks] .lf))) [8,zF,zbB,zfJ,zdu,zgl,zeF] (.nd (.nd (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zgl,zjx] .lf) [8,zF,zbB,zfJ,zdu,zgl,ziT] (.nd .lf [8,zF,zbB,zfJ,zdu,zeF,zkb] .lf)) [8,zF,zbB,zfJ,zdu,zeH,zkb] (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zjx,zkb] .lf) [8,zF,zbB,zfJ,zdu,ziT,zkb] (.nd .lf [8,zF,zbB,zfJ,zdu,zjW,zkb] .lf))) [8,zF,zbB,zfJ,zdu,zja,zkb] (.nd (.nd (.nd .lf [8,zF,zbB,zfJ,zdu,zjC,zkb] .lf) [8,zF,zbB,zfJ,zdu,zkb,zjE] (.nd .lf [8,zF,zbB,zfJ,zdu,zkb,zjd] .lf)) [8,zF,zbB,zfJ,zdA,zgh] (.nd (.nd .lf [8,zF,zbB,zfJ,zdA,zkb] .lf) [8,zF,zbB,zfJ,zdF,zgh,ziT] .lf))))
def t343 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,zbB,zfJ,zdS,ziT,zkb] .lf) [8,zF,zbB,zfJ,zeF,ziT,zkb] (.nd .lf [8,zF,zbB,zfN,zdu,zgh] .lf)) [8,zF,zbB,zfN,zdu,zkb] (.nd (.nd .lf [8,zF,zbB,zfS,zdu,zgh,zjx] .lf) [8,zF,zbB,zfS,zdu,zgl,zjx] (.nd .lf [8,zF,zbB,zfS,zdu,zjx,zkb] .lf))) [8,zF,zbB,zdu,zgU,zgh,zeF] (.nd (.nd (.nd .lf [8,zF,zbB,zdu,zgU,zgh,zjx] .lf) [8,zF,zbB,zdu,zgU,zgh,ziT] (.nd .lf [8,zF,zbB,zdu,zgU,zgh,zjW] .lf)) [8,zF,zbF,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,zbF,zfJ,zdu,zgh] .lf) [8,zF,zbF,zfJ,zdu,zkb] .lf))) [8,zF,zbK,ziz,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zF,zbK,ziz,zcj,zfJ,zdu] .lf) [8,zF,zbK,ziz,zfJ,zdu,zgh] (.nd .lf [8,zF,zbK,ziz,zfJ,zdu,zkb] .lf)) [8,zF,ziz,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,ziz,zjk,zcb,zfJ] .lf) [8,zF,ziz,zjk,zcb,zfJ,zdu] (.nd .lf [8,zF,ziz,zcb,ziG,zfJ,zdu] .lf))) [8,zF,ziz,zcb,zhA,zfJ,zdu] (.nd (.nd (.nd .lf [8,zF,ziz,zcb,zhA,zdu] .lf) [8,zF,ziz,zcb,zcn,zfJ,zdu] (.nd .lf [8,zF,ziz,zcb,zfJ,zfS,zdu] .lf)) [8,zF,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zF,ziz,zcb,zfJ,zdu,zgU] .lf) [8,zF,ziz,zcb,zfJ,zdu,zdF] .lf))))
def t341 : BT := .nd t342 [8,zF,zbB,zfJ,zdF,ziT,zkb] t343
def t345 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zF,ziz,zcb,zfJ,zdu,zgh] .lf) [8,zF,ziz,zcb,zfJ,zdu,zeF] (.nd .lf [8,zF,ziz,zcb,zfJ,zdu,zkb] .lf)) [8,zF,ziz,zcb,zfJ,zdu,zgz] (.nd (.nd .lf [8,zF,ziz,zcb,zfJ,zdu,zjd] .lf) [8,zF,ziz,zcb,zfJ,zdu,zkm] (.nd .lf [8,zF,ziz,zcj,zfJ,zdu] .lf))) [8,zF,ziz,zfJ,zjH,zdu] (.nd (.nd (.nd .lf [8,zF,ziz,zfJ,zdu,zjK,zkb] .lf) [8,zF,ziz,zfJ,zdu,zgh,zem] (.nd .lf [8,zF,ziz,zfJ,zdu,zgG] .lf)) [8,zF,zcb,zfJ,zdu,zeA] (.nd (.nd .lf [8,zF,zcb,zfJ,zdu,zjK,zeF] .lf) [8,zF,zcb,zfJ,zdu,zeD] .lf))) [8,zF,zcb,zfJ,zdu,zeF,zkb] (.nd (.nd (.nd (.nd .lf [8,zF,zcb,zfJ,zdu,ziT,zgz] .lf) [8,zF,zcb,zfJ,zdu,zjC] (.nd .lf [8,zF,zcb,zfJ,zdu,zjE] .lf)) [8,zF,zfJ,zdu,zjK,zgh,zjx] (.nd (.nd .lf [8,zF,zfJ,zdu,zjK,ziT,zkb] .lf) [8,zF,zfJ,zdu,zgh,zeF,zgz] (.nd .lf [8,zF,zfJ,zdu,zgh,zjx,zgz] .lf))) [8,zF,zfJ,zdu,zgh,zjx,zem] (.nd (.nd (.nd .lf [8,zF,zfJ,zdu,zgh,ziT,zgz] .lf) [8,zF,zfJ,zdu,zgh,ziT,zem] (.nd .lf [8,zF,zfJ,zdu,ziT,zkb,zgz] .lf)) [8,zF,zfJ,zdu,ziT,zkb,zem] (.nd (.nd .lf [8,zF,zfJ,zdu,zjC,zgG] .lf) [8,zF,zfJ,zdu,zjE,zgG] .lf))))
def t346 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zS,zas,zhX,zbB,zfJ,zdu] .lf) [8,zaI,zas,zhX,zbB,zfJ,zfS,zdu] (.nd .lf [8,zaI,zas,zhX,zbB,zfJ,zdu] .lf)) [8,zaI,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [8,zaP,zas,zhX,zbB,zfJ,zdu] .lf) [8,zcU,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zeT,zas,zhX,zbB,zfJ,zdu] .lf))) [8,zG,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd .lf [8,zG,zas,zbK,ziz,zfJ,zdu] .lf) [8,zH,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,zI,zaD,zhX,zbK,zfJ,zdu] .lf)) [8,zJ,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zJ,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zK,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [8,zK,zas,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zM,zaD,zhX,zbB,zfJ,zdF] .lf) [8,zN,zas,zhX,zbB,zfJ,zdu] (.nd .lf [8,zN,zas,zbB,ziz,zfJ,zdu] .lf)) [8,zN,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [8,zW,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [8,zW,zas,zbK,ziz,zfJ,zdu] .lf)) [8,zY,zZ,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [8,zY,zZ,zaD,zbB,zfJ,zdu] .lf) [8,zY,zas,zbB,zfJ,zdu,zkm] (.nd .lf [8,zY,zaD,zic,zbB,zfJ,zdu] .lf)) [8,zY,zaD,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [8,zY,zaD,zbB,zfJ,zdu,zdF] .lf) [8,zY,zaD,zbB,zfJ,zdu,zkm] .lf))))
def t344 : BT := .nd t345 [8,zF,zdu,zgh,zjx,zgz] t346
def t340 : BT := .nd t341 [8,zF,ziz,zcb,zfJ,zdu,zjK] t344
def t349 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zZ,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zaa,zas,zbK,ziz,zfJ,zdu] (.nd .lf [8,zad,zhX,zbB,zbK,zfJ,zdu] .lf)) [8,zar,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [8,zar,zaD,zhX,zbB,zfJ,zdu] .lf) [8,zar,zhX,zbB,zfJ,zdu,zgU,zkm] (.nd .lf [8,zar,zhX,zbB,zfJ,zdu,zkm] .lf))) [8,zas,zay,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [8,zas,zaD,zhX,zbB,zfJ,zdu,zha] .lf) [8,zas,zaD,zhX,zbB,zfK,zdu] (.nd .lf [8,zas,zaD,zhX,zfJ,zdF,zem] .lf)) [8,zas,zaD,zhX,zfS,zdu,zgz] (.nd (.nd .lf [8,zas,zaD,zic,zbB,zdu,zjx] .lf) [8,zas,zaD,zbB,zfJ,zdF,ziT] .lf))) [8,zas,zaD,zbB,zfS,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,zas,zaD,zbK,ziz,zfJ,zdu] .lf) [8,zas,zaY,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,zas,zaY,zhX,zbB,zfJ,zdu,zkm] .lf)) [8,zas,zaY,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [8,zas,zaZ,zbb,zhX,zfJ,zdu] .lf) [8,zas,zba,zbb,zbB,zfJ,zdu] (.nd .lf [8,zas,zba,zhX,zbB,zbK,zfJ,zdu] .lf))) [8,zas,zba,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd .lf [8,zas,zbb,zhX,zbB,zfJ,zdu] .lf) [8,zas,zhW,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [8,zas,zhX,zic,zbB,zbK,zfJ,zdu] .lf)) [8,zas,zhX,zic,zfJ,zdF,zem] (.nd (.nd .lf [8,zas,zhX,zic,zfS,zdu,zgz] .lf) [8,zas,zhX,zbA,zbB,zfJ,zdu,zkm] .lf))))
def t350 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zjk,zfJ] .lf) [8,zas,zhX,zbB,zbK,zhA,zfJ,zdu] (.nd .lf [8,zas,zhX,zbB,zbK,zhA,zdu] .lf)) [8,zas,zhX,zbB,zbK,zcn,zfJ,zdu] (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zfS,zdu] .lf) [8,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdu,zdF] .lf))) [8,zas,zhX,zbB,zbK,zfJ,zdu,zjI] (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdu,zjK] .lf) [8,zas,zhX,zbB,zbK,zfJ,zdu,zeF] (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdu,zkb] .lf)) [8,zas,zhX,zbB,zbK,zfJ,zdu,zgz] (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdu,zgD] .lf) [8,zas,zhX,zbB,zbK,zfJ,zdu,zem] .lf))) [8,zas,zhX,zbB,zbK,zfJ,zdu,zer] (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdu,zkm] .lf) [8,zas,zhX,zbB,zbK,zfJ,zdY] (.nd .lf [8,zas,zhX,zbB,zbK,zfJ,zdS] .lf)) [8,zas,zhX,zbB,zbK,zfJ,ziT] (.nd (.nd .lf [8,zas,zhX,zbB,zbK,zgn,zdu] .lf) [8,zas,zhX,zbB,zbK,zdu,zjx] (.nd .lf [8,zas,zhX,zbB,zbK,zjx,ziT] .lf))) [8,zas,zhX,zbB,zbQ,zfJ,zdu] (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zdi,zfJ,zdu] .lf) [8,zas,zhX,zbB,zfl,zfJ,zdu] (.nd .lf [8,zas,zhX,zbB,zbN,zfJ,zdu] .lf)) [8,zas,zhX,zbB,zbT,zfJ,zdu] (.nd (.nd .lf [8,zas,zhX,zbB,zji,zfJ,zfS,zdu] .lf) [8,zas,zhX,zbB,zjk,zfJ,zkm] .lf))))
def t348 : BT := .nd t349 [8,zas,zhX,zbB,zbK,zjk,zhA] t350
def t352 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zhA,zdu,zkm] .lf) [8,zas,zhX,zbB,zfI,zfJ,zdu,zkm] (.nd .lf [8,zas,zhX,zbB,zfJ,zcs,zfS,zdu] .lf)) [8,zas,zhX,zbB,zfJ,zcs,zdu] (.nd (.nd .lf [8,zas,zhX,zbB,zfJ,zcs,zdu,zdF] .lf) [8,zas,zhX,zbB,zfJ,zcs,zgU] (.nd .lf [8,zas,zhX,zbB,zfJ,zfS,zdu,zdF] .lf))) [8,zas,zhX,zbB,zfJ,zfS,zdu,zdF,zha] (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zfJ,zfS,zdu,zkm] .lf) [8,zas,zhX,zbB,zfJ,zfS,zgU,zdF] (.nd .lf [8,zas,zhX,zbB,zfJ,zfS,zdF,ziT] .lf)) [8,zas,zhX,zbB,zfJ,zdt,zdu,zkm] (.nd (.nd .lf [8,zas,zhX,zbB,zfJ,zdu,zdF,zkm] .lf) [8,zas,zhX,zbB,zfJ,zdu,zha,zkm] .lf))) [8,zas,zhX,zbB,zfJ,zdu,zjI] (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zfJ,zdu,zgz,zkm] .lf) [8,zas,zhX,zbB,zfJ,zdu,zcL] (.nd .lf [8,zas,zhX,zbB,zfJ,zdu,zkm] .lf)) [8,zas,zhX,zbB,zfJ,zdu,zko] (.nd (.nd .lf [8,zas,zhX,zbB,zfJ,zgU,zdF,zkm] .lf) [8,zas,zhX,zbB,zfJ,zdS,zkm] (.nd .lf [8,zas,zhX,zbB,zfJ,ziT,zkm] .lf))) [8,zas,zhX,zbB,zcs,zdu,zgU] (.nd (.nd (.nd .lf [8,zas,zhX,zbB,zfS,zdu,zgU,zdF] .lf) [8,zas,zhX,zbB,zfS,zdu,zdF,zjx] (.nd .lf [8,zas,zhX,zbB,zfS,zgU,zdF] .lf)) [8,zas,zhX,zbB,zdu,zjx,zkm] (.nd (.nd .lf [8,zas,zhX,zbF,zbK,zfJ,zdu] .lf) [8,zas,zhX,zbK,ziz,zjk,zfJ] .lf))))
def t353 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zbK,ziz,zfJ,zdu] .lf) [8,zas,zhX,zbK,ziz,zfJ,zdS] (.nd .lf [8,zas,zhX,zbK,ziz,zfJ,ziT] .lf)) [8,zas,zhX,zbK,ziz,zdu,zjx] (.nd (.nd .lf [8,zas,zhX,zbK,zfJ,zdu,zjK] .lf) [8,zas,zhX,zbK,zfJ,zdu,zko] (.nd .lf [8,zas,zhX,zcb,zhA,zdu,zkm] .lf))) [8,zas,zhX,zcb,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [8,zas,zhX,zfJ,zfS,zdu,zdF,zjK] .lf) [8,zas,zhX,zfJ,zfS,zdu,zdF,zgz] (.nd .lf [8,zas,zhX,zfJ,zfS,zdu,zdF,zem] .lf)) [8,zas,zhX,zfJ,zfS,zdF,zem] (.nd (.nd .lf [8,zas,zhX,zfJ,zdu,zjK,zkm] .lf) [8,zas,zhX,zfJ,zdu,zjK,zko] .lf))) [8,zas,zhX,zfJ,zdu,zgz,zkm] (.nd (.nd (.nd (.nd .lf [8,zas,zhX,zfJ,zdu,zem,zkm] .lf) [8,zas,zhX,zfJ,zdu,zkm,zgG] (.nd .lf [8,zas,zhX,zfJ,zdF,zem,zkm] .lf)) [8,zas,zhX,zfS,zdu,zdF,zgz] (.nd (.nd .lf [8,zas,zhX,zfS,zdu,zgz,zkm] .lf) [8,zas,zic,zbB,zbK,zfJ,ziT] .lf)) [8,zas,zic,zbB,zbK,zdu,zjx] (.nd (.nd (.nd .lf [8,zas,zic,zbB,zfJ,zfS,ziT] .lf) [8,zas,zic,zbB,zdu,zdF,zjx] (.nd .lf [8,zas,zic,zbK,ziz,zfJ,zdu] .lf)) [8,zas,zil,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [8,zas,zil,zbB,zjk,zfJ,zkm] .lf) [8,zas,zil,zbB,zfJ,zdu,zkm] .lf))))
def t351 : BT := .nd t352 [8,zas,zhX,zbK,ziz,zhA,zdu] t353
def t347 : BT := .nd t348 [8,zas,zhX,zbB,zhx,zfJ,zdu,zdF] t351
def t339 : BT := .nd t340 [8,zZ,zas,zhX,zbB,zfJ,zdu] t347
def t323 : BT := .nd t324 [8,zF,zbB,zfJ,zfN,zdu,zkb] t339
def t358 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zil,zcb,zfJ,zdu,zkm] .lf) [8,zas,zbB,zbF,zbK,zfJ,zdu] (.nd .lf [8,zas,zbB,zbF,zfJ,zdu,zkm] .lf)) [8,zas,zbB,zbK,ziz,zjk,zfJ] (.nd (.nd .lf [8,zas,zbB,zbK,ziz,zhA,zdu] .lf) [8,zas,zbB,zbK,ziz,zfJ,zdu] (.nd .lf [8,zas,zbB,zbK,zfJ,zdu,zeF] .lf))) [8,zas,zbB,zbK,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [8,zas,zbB,zbK,zfJ,zdu,ziT] .lf) [8,zas,zbB,zbK,zfJ,zdu,zjE] (.nd .lf [8,zas,zbB,zbK,zfJ,zdu,zjd] .lf)) [8,zas,zbB,zbK,zfJ,zdA] (.nd (.nd .lf [8,zas,zbB,zbK,zfJ,zdF,ziT] .lf) [8,zas,zbB,zbK,zfN,zdu] .lf))) [8,zas,zbB,zbK,zfS,zdu,zjx] (.nd (.nd (.nd (.nd .lf [8,zas,zbB,ziz,zjk,zfJ,zkm] .lf) [8,zas,zbB,ziz,zhA,zdu,zkm] (.nd .lf [8,zas,zbB,ziz,zfJ,zcs,zdu] .lf)) [8,zas,zbB,ziz,zfJ,zfS,zdu,zdF] (.nd (.nd .lf [8,zas,zbB,ziz,zfJ,zdu,zkm] .lf) [8,zas,zbB,zfJ,zfN,zdu,zkm] (.nd .lf [8,zas,zbB,zfJ,zcs,zdu,ziT] .lf))) [8,zas,zbB,zfJ,zfS,zdu,zdF,zeF] (.nd (.nd (.nd .lf [8,zas,zbB,zfJ,zfS,zdu,zdF,zjx] .lf) [8,zas,zbB,zfJ,zfS,zdu,zdF,ziT] (.nd .lf [8,zas,zbB,zfJ,zfS,zdu,zks] .lf)) [8,zas,zbB,zfJ,zfS,zdF,ziT] (.nd (.nd .lf [8,zas,zbB,zfJ,zdu,zdA,zkm] .lf) [8,zas,zbB,zfJ,zdu,zeF,zkm] .lf))))
def t359 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zbB,zfJ,zdu,ziT,zkm] .lf) [8,zas,zbB,zfJ,zdu,zjW,zkm] (.nd .lf [8,zas,zbB,zfJ,zdu,zjC,zkm] .lf)) [8,zas,zbB,zfJ,zdu,zjE,zkm] (.nd (.nd .lf [8,zas,zbB,zfJ,zdu,zkm,zks] .lf) [8,zas,zbB,zfJ,zdA,zkm] (.nd .lf [8,zas,zbB,zfJ,zdF,ziT,zkm] .lf))) [8,zas,zbB,zfN,zdu,zkm] (.nd (.nd (.nd .lf [8,zas,zbB,zfS,zdu,zdF,zjx] .lf) [8,zas,zbB,zfS,zdu,zjx,zkm] (.nd .lf [8,zas,zbF,zbK,zfJ,zdu] .lf)) [8,zas,zbF,zfJ,zdu,zkm] (.nd (.nd .lf [8,zas,zbK,zbK,ziz,zfJ,zdu] .lf) [8,zas,zbK,ziz,ziz,zfJ,zdu] .lf))) [8,zas,zbK,ziz,ziD,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [8,zas,zbK,ziz,zjk,zfJ] .lf) [8,zas,zbK,ziz,zjk,zfJ,zdu] (.nd .lf [8,zas,zbK,ziz,zhA,zfJ,zdu] .lf)) [8,zas,zbK,ziz,zhA,zdu] (.nd (.nd .lf [8,zas,zbK,ziz,zcn,zfJ,zdu] .lf) [8,zas,zbK,ziz,zfJ,zfS,zdu] (.nd .lf [8,zas,zbK,ziz,zfJ,zdu] .lf))) [8,zas,zbK,ziz,zfJ,zdu,zgU] (.nd (.nd (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zdF] .lf) [8,zas,zbK,ziz,zfJ,zdu,zjI] (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zjK] .lf)) [8,zas,zbK,ziz,zfJ,zdu,zdS] (.nd (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zgh] .lf) [8,zas,zbK,ziz,zfJ,zdu,zeF] .lf))))
def t357 : BT := .nd t358 [8,zas,zbB,zfJ,zdu,zjx,zkm] t359
def t361 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zkb] .lf) [8,zas,zbK,ziz,zfJ,zdu,zgz] (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zgD] .lf)) [8,zas,zbK,ziz,zfJ,zdu,zer] (.nd (.nd .lf [8,zas,zbK,ziz,zfJ,zdu,zkm] .lf) [8,zas,zbK,ziz,zfJ,zdS] (.nd .lf [8,zas,zbK,zfJ,zdu,zeA] .lf))) [8,zas,zbK,zfJ,zdu,zjK,zeF] (.nd (.nd (.nd .lf [8,zas,ziz,zcb,zfJ,zdu,zkm] .lf) [8,zas,ziz,zfJ,zdu,zjI] (.nd .lf [8,zas,ziz,zfJ,zdu,zjK,zkm] .lf)) [8,zas,ziz,zfJ,zdu,zgz,zkm] (.nd (.nd .lf [8,zas,zfJ,zdu,zjx,zgz,zkm] .lf) [8,zaD,zaZ,zhX,zic,zfJ,zdu] .lf))) [8,zaD,zhX,zic,zbB,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [8,zaD,zhX,zic,zbB,zhA,zdu] .lf) [8,zaD,zhX,zic,zbB,zfJ,zdu] (.nd .lf [8,zaD,zhX,zic,zbB,zfJ,ziT] .lf)) [8,zaD,zhX,zic,zbB,zdu,zjx] (.nd (.nd .lf [8,zaD,zhX,zic,zfJ,zdu,zjK] .lf) [8,zaD,zhX,zic,zfJ,zdu,zgz] (.nd .lf [8,zaD,zhX,zic,zfJ,zdu,zem] .lf))) [8,zaD,zhX,zbB,zbK,zjk,zfJ] (.nd (.nd (.nd .lf [8,zaD,zhX,zbB,zbK,zhA,zdu] .lf) [8,zaD,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [8,zaD,zhX,zbB,zji,zfJ,zdu] .lf)) [8,zaD,zhX,zbB,zji,zfJ,zdu,zdF] (.nd (.nd .lf [8,zaD,zhX,zbB,zjk,zfJ,zdF] .lf) [8,zaD,zhX,zbB,zjk,zfJ,zkm] .lf))))
def t362 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zaD,zhX,zbB,zhA,zdu,zdF] .lf) [8,zaD,zhX,zbB,zhA,zdu,zkm] (.nd .lf [8,zaD,zhX,zbB,zcp,zfJ,zdu,zdF] .lf)) [8,zaD,zhX,zbB,zfJ,zfS,zdu,zdF] (.nd (.nd .lf [8,zaD,zhX,zbB,zfJ,zfS,zdu,zdS] .lf) [8,zaD,zhX,zbB,zfJ,zdu,zdF] (.nd .lf [8,zaD,zhX,zbB,zfJ,zdu,zdF,zha] .lf))) [8,zaD,zhX,zbB,zfJ,zdu,zjI] (.nd (.nd (.nd .lf [8,zaD,zhX,zbB,zfJ,zdu,zeE] .lf) [8,zaD,zhX,zbB,zfJ,zdu,ziX] (.nd .lf [8,zaD,zhX,zbB,zfJ,zdu,zer] .lf)) [8,zaD,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [8,zaD,zhX,zbB,zfJ,zgU,zdF] .lf) [8,zaD,zhX,zbB,zfJ,zdF,ziT] .lf))) [8,zaD,zhX,zbB,zfJ,zdF,zem] (.nd (.nd (.nd (.nd .lf [8,zaD,zhX,zbK,ziz,zfJ,zdu] .lf) [8,zaD,zhX,zbK,zfJ,zdu,zjK] (.nd .lf [8,zaD,zhX,zbK,zfJ,zdu,zgz] .lf)) [8,zaD,zhX,zbK,zfJ,zdu,zem] (.nd (.nd .lf [8,zaD,zhX,zfJ,zdu,zdF,zjK] .lf) [8,zaD,zhX,zfJ,zdu,zdF,zgz] .lf)) [8,zaD,zhX,zfJ,zdu,zdF,zem] (.nd (.nd (.nd .lf [8,zaD,zhX,zfJ,zdu,zjK,zkm] .lf) [8,zaD,zhX,zfJ,zdu,zgz,zkm] (.nd .lf [8,zaD,zhX,zfJ,zdu,zem,zkm] .lf)) [8,zaD,zhX,zfJ,zdF,zem] (.nd (.nd .lf [8,zaD,zic,zbB,ziz,zfJ,zdu] .lf) [8,zaD,zic,zbB,zfJ,zdu,zjx] .lf))))
def t360 : BT := .nd t361 [8,zaD,zhX,zbB,zhA,zfJ,zdu,zdF] t362
def t356 : BT := .nd t357 [8,zas,zbK,ziz,zfJ,zdu,ziT] t360
def t365 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zaD,zic,zbB,zfJ,ziT] .lf) [8,zaD,zic,zbB,zdu,zjx] (.nd .lf [8,zaD,zbB,zbK,ziz,zfJ,zdu] .lf)) [8,zaD,zbB,zbK,zfJ,zdu,zeF] (.nd (.nd .lf [8,zaD,zbB,zbK,zfJ,zdu,zjx] .lf) [8,zaD,zbB,zbK,zfJ,zdu,ziT] (.nd .lf [8,zaD,zbB,ziz,zfJ,zdu,zdF] .lf))) [8,zaD,zbB,ziz,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [8,zaD,zbB,zfJ,zdu,zdF,zeF] .lf) [8,zaD,zbB,zfJ,zdu,zdF,zjx] (.nd .lf [8,zaD,zbB,zfJ,zdu,zdF,ziT] .lf)) [8,zaD,zbB,zfJ,zdu,ziT,zkm] (.nd (.nd .lf [8,zaD,zbB,zfJ,zdu,zkm,zks] .lf) [8,zaD,zbB,zfJ,zdu,zks] .lf))) [8,zaD,zbB,zfJ,zdF,ziT] (.nd (.nd (.nd (.nd .lf [8,zaD,zbK,ziz,zfJ,zdu] .lf) [8,zhV,zbB,zbK,zfJ,zdu,zkb] (.nd .lf [8,zhX,zic,zbB,zcj,zfJ,zdu] .lf)) [8,zhX,zic,zbB,zfJ,zdu,zgl] (.nd (.nd .lf [8,zhX,zil,zcb,zfJ,zdu,zkm] .lf) [8,zhX,zbB,zbK,zjk,zcb,zfJ] (.nd .lf [8,zhX,zbB,zbK,zjk,zfJ,zgh] .lf))) [8,zhX,zbB,zbK,zjk,zfJ,zkb] (.nd (.nd (.nd .lf [8,zhX,zbB,zbK,zcb,zhA,zdu] .lf) [8,zhX,zbB,zbK,zcb,zfJ,zdu] (.nd .lf [8,zhX,zbB,zbK,zhA,zdu,zgh] .lf)) [8,zhX,zbB,zbK,zhA,zdu,zkb] (.nd (.nd .lf [8,zhX,zbB,zbK,zcj,zfJ,zdu] .lf) [8,zhX,zbB,zbK,zfJ,zdu,zgh] .lf))))
def t366 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zhX,zbB,zbK,zfJ,zdu,zjZ] .lf) [8,zhX,zbB,zbK,zfJ,zdu,zkb] (.nd .lf [8,zhX,zbB,zbK,zfJ,zdu,zgG] .lf)) [8,zhX,zbB,zbK,zfJ,zdu,zgI] (.nd (.nd .lf [8,zhX,zbB,zbK,zfJ,ziT,zkb] .lf) [8,zhX,zbB,zbK,zdu,zgU,zgh] (.nd .lf [8,zhX,zbB,zjk,zcb,zfJ,zkm] .lf))) [8,zhX,zbB,zcb,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [8,zhX,zbB,zcj,zfJ,zdu,zdF] .lf) [8,zhX,zbB,zcj,zfJ,zdu,zjI] (.nd .lf [8,zhX,zbB,zcj,zfJ,zdu,zkm] .lf)) [8,zhX,zbB,zfJ,zfS,zdu,zdF,zgh] (.nd (.nd .lf [8,zhX,zbB,zfJ,zfS,zdu,zdF,zgl] .lf) [8,zhX,zbB,zfJ,zfS,zdu,zdF,zkb] .lf))) [8,zhX,zbB,zfJ,zdu,zdF,zgl] (.nd (.nd (.nd (.nd .lf [8,zhX,zbB,zfJ,zdu,zdF,zjZ] .lf) [8,zhX,zbB,zfJ,zdu,zgh,zkm] (.nd .lf [8,zhX,zbB,zfJ,zdu,zgl,zkm] .lf)) [8,zhX,zbB,zfJ,zdu,zjZ,zkm] (.nd (.nd .lf [8,zhX,zbB,zfJ,zdu,zkb,zkm] .lf) [8,zhX,zbB,zfJ,zdu,zkm,zgG] (.nd .lf [8,zhX,zbB,zfJ,ziT,zkb,zkm] .lf))) [8,zhX,zbB,zdu,zgU,zgh,zkm] (.nd (.nd (.nd .lf [8,zhX,zbK,ziz,zfJ,zdu,zgh] .lf) [8,zhX,zbK,ziz,zfJ,zdu,zkb] (.nd .lf [8,zhX,zbK,zcb,zfJ,zdu,zgz] .lf)) [8,zhX,zbK,zcb,zfJ,zdu,zem] (.nd (.nd .lf [8,zhX,ziz,zcb,zfJ,zdu,zkm] .lf) [8,zhX,zcb,zfJ,zdu,zgz,zkm] .lf))))
def t364 : BT := .nd t365 [8,zhX,zbB,zbK,zfJ,zdu,zgl] t366
def t368 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,zil,zbB,zcb,zfJ,zdu,zkm] .lf) [8,zil,zbB,zfJ,zdu,zgh,zkm] (.nd .lf [8,zil,zcb,zfJ,zdu,zkm] .lf)) [8,zbB,zbK,ziz,zfJ,zdu,zgh] (.nd (.nd .lf [8,zbB,zbK,ziz,zfJ,zdu,zkb] .lf) [8,zbB,zbK,zcb,zfJ,zdu,ziT] (.nd .lf [8,zbB,ziz,zcb,zfJ,zdu,zkm] .lf))) [8,zbB,ziz,zfJ,zdu,zgh,zkm] (.nd (.nd (.nd .lf [8,zbB,zfJ,zdu,zgh,zjx,zkm] .lf) [8,zbB,zfJ,zdu,ziT,zkb,zkm] (.nd .lf [8,zbB,zfJ,zdu,zkb,zkm,zks] .lf)) [8,zbK,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [8,zbK,ziz,zcj,zfJ,zdu] .lf) [8,zbK,ziz,zfJ,zdu,zgh] .lf))) [8,zbK,ziz,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [8,ziz,zcb,zfJ,zdu,zkm] .lf) [9,za,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,za,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zb,zb,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zb,zaF,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zb,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,zb,zF,zK,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zb,zF,zas,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zb,zF,zas,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zb,zF,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,zb,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [9,zb,zF,zas,zhX,zbB,zjk,zfJ,zdu] (.nd (.nd .lf [9,zb,zF,zas,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zb,zF,zas,zhX,zbB,zhA,zdu] .lf))))
def t369 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zb,zF,zas,zhX,zbB,zfJ,zdu,zdv] .lf) [9,zb,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd .lf [9,zb,zF,zas,zhX,zbB,zfJ,zdu,zgh] .lf)) [9,zb,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd (.nd .lf [9,zb,zF,zas,zhX,zbB,zfJ,zdv] .lf) [9,zb,zF,zas,zhX,zbB,zfJ,zdS] (.nd .lf [9,zb,zF,zas,zhX,zbB,zfJ,ziT] .lf))) [9,zb,zF,zas,zhX,zbB,zfK,zdu] (.nd (.nd (.nd .lf [9,zb,zF,zas,zhX,zbB,zdu,zjx] .lf) [9,zb,zF,zas,zhX,zbC,zfJ,zdu] (.nd .lf [9,zb,zF,zas,zhX,zcb,zfJ,zdu] .lf)) [9,zb,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd .lf [9,zb,zF,zas,zhX,zfJ,zdu,zgz] .lf) [9,zb,zF,zas,zhX,zfJ,zdu,zem] .lf))) [9,zb,zF,zas,zhY,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zb,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zb,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,zb,zF,zas,zbB,zfJ,zdu,zeF] .lf)) [9,zb,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zb,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zb,zF,zaD,zhX,zbB,zfJ,zdu] .lf)) [9,zb,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [9,zb,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [9,zb,zF,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [9,zb,zas,zaD,zhX,zbB,zfJ,zdu] .lf)) [9,zb,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zb,zas,zhX,zbB,zfJ,zdu,zkm] .lf) [9,zP,zP,zF,zas,zhX,zbB,zfJ,zdu] .lf))))
def t367 : BT := .nd t368 [9,zb,zF,zas,zhX,zbB,zfJ,zdu] t369
def t363 : BT := .nd t364 [8,zhX,zfJ,zdu,zgh,zgz,zkm] t367
def t355 : BT := .nd t356 [8,zaD,zic,zbB,zfJ,zdu,ziT] t363
def t373 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zP,zF,zas,zas,zhX,zbB,zfJ,zdu] .lf) [9,zP,zF,zas,zhX,zbB,zbO,zfJ,zdu] (.nd .lf [9,zP,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zP,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [9,zP,zF,zas,zhX,zbB,zhA,zdu] .lf) [9,zP,zF,zas,zhX,zbB,zfJ,zfJ,zdu] (.nd .lf [9,zP,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf))) [9,zP,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zP,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf) [9,zP,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd .lf [9,zP,zF,zas,zhX,zbB,zfJ,zdu,zgh] .lf)) [9,zP,zF,zas,zhX,zbB,zfJ,zdJ] (.nd (.nd .lf [9,zP,zF,zas,zhX,zbB,zfJ,zdS] .lf) [9,zP,zF,zas,zhX,zbB,zfJ,ziT] .lf))) [9,zP,zF,zas,zhX,zbB,zdu,zgh] (.nd (.nd (.nd (.nd .lf [9,zP,zF,zas,zhX,zbB,zdu,zjx] .lf) [9,zP,zF,zas,zhX,zbO,zfJ,zdu] (.nd .lf [9,zP,zF,zas,zhX,zcb,zfJ,zdu] .lf)) [9,zP,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd .lf [9,zP,zF,zas,zhX,zfJ,zdu,zgz] .lf) [9,zP,zF,zas,zhX,zfJ,zdu,zem] (.nd .lf [9,zP,zF,zas,zii,zbB,zfJ,zdu] .lf))) [9,zP,zF,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zP,zF,zas,zbB,ziz,zfJ,zdu] .lf) [9,zP,zF,zas,zbB,zfJ,zdu,zeF] (.nd .lf [9,zP,zF,zas,zbB,zfJ,zdu,zjx] .lf)) [9,zP,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [9,zP,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zP,zF,zhX,zbB,zcb,zfJ,zdu] .lf))))
def t374 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zP,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zP,zS,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zP,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zP,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [9,zQ,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zQ,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zaF,zaF,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zaF,zeQ,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zaF,zc,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zaF,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,zaF,zF,zaI,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zaF,zF,zas,zhX,zic,zbB,zfJ,zdu] (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zbB,zfJ,zdu] .lf) [9,zaF,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zaF,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zhA,zfJ,zdu] .lf) [9,zaF,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [9,zaF,zF,zas,zhX,zbB,zcn,zfJ,zdu] .lf)) [9,zaF,zF,zas,zhX,zbB,zfJ,zgn,zdu] (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zaF,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zaF,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf))) [9,zaF,zF,zas,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zfJ,zdu,zgz] .lf) [9,zaF,zF,zas,zhX,zbB,zfJ,zdu,zem] (.nd .lf [9,zaF,zF,zas,zhX,zbB,zfJ,zdu,zkm] .lf)) [9,zaF,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zfJ,ziT] .lf) [9,zaF,zF,zas,zhX,zbB,zfJ,zem] .lf))))
def t372 : BT := .nd t373 [9,zP,zF,zhX,zbB,zfJ,zdu,zgh] t374
def t376 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zaF,zF,zas,zhX,zbB,zdu,zjx] .lf) [9,zaF,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [9,zaF,zF,zas,zhX,zfJ,zdu,zjK] .lf)) [9,zaF,zF,zas,zhX,zfJ,zdu,zgz] (.nd (.nd .lf [9,zaF,zF,zas,zhX,zfJ,zdu,zem] .lf) [9,zaF,zF,zas,ziq,zbB,zfJ,zdu] (.nd .lf [9,zaF,zF,zas,zil,zbB,zfJ,zdu] .lf))) [9,zaF,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [9,zaF,zF,zas,zbB,zfJ,zdu,zeF] .lf) [9,zaF,zF,zas,zbB,zfJ,zdu,zjx] (.nd .lf [9,zaF,zF,zas,zbB,zfJ,zdu,ziT] .lf)) [9,zaF,zF,zaL,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zaF,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zaF,zF,zhX,zbB,zcb,zfJ,zdu] .lf))) [9,zaF,zF,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd (.nd .lf [9,zaF,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zaF,zaI,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zaF,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zaF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [9,zaM,zaM,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zaM,zo,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,zaM,zF,zas,zhX,zbB,zbB,zfJ,zdu] .lf))) [9,zaM,zF,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd .lf [9,zaM,zF,zas,zhX,zbB,zjk,zfJ] .lf) [9,zaM,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [9,zaM,zF,zas,zhX,zbB,zfJ,zfJ,zdu] .lf)) [9,zaM,zF,zas,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [9,zaM,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zaM,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf))))
def t377 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zaM,zF,zas,zhX,zbB,zfJ,zdu,zgz] .lf) [9,zaM,zF,zas,zhX,zbB,zfJ,zdY] (.nd .lf [9,zaM,zF,zas,zhX,zbB,zfJ,zdS] .lf)) [9,zaM,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [9,zaM,zF,zas,zhX,zbB,zdu,zjx] .lf) [9,zaM,zF,zas,zhX,zbB,zdu,zgz] (.nd .lf [9,zaM,zF,zas,zhX,zcb,zfJ,zdu] .lf))) [9,zaM,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [9,zaM,zF,zas,zhX,zfJ,zdu,zgz] .lf) [9,zaM,zF,zas,zhX,zfJ,zdu,zem] (.nd .lf [9,zaM,zF,zas,ziu,zbB,zfJ,zdu] .lf)) [9,zaM,zF,zas,zil,zbB,zfJ,zdu] (.nd (.nd .lf [9,zaM,zF,zas,zbB,ziz,zfJ,zdu] .lf) [9,zaM,zF,zas,zbB,zfJ,zdu,zeF] .lf))) [9,zaM,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd (.nd .lf [9,zaM,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zaM,zF,zaT,zhX,zbB,zfJ,zdu] (.nd .lf [9,zaM,zF,zaD,zhX,zbB,zfJ,zdu] .lf)) [9,zaM,zF,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [9,zaM,zF,zhX,zbB,zfJ,zdu,zgh] .lf) [9,zaM,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zaM,zaP,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zaM,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zaM,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zaR,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zaR,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zaR,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zaV,zF,zas,zhX,zbB,zfJ,zdu] .lf))))
def t375 : BT := .nd t376 [9,zaM,zF,zas,zhX,zbB,zfJ,zdu,zdF] t377
def t371 : BT := .nd t372 [9,zaF,zF,zas,zhX,zbB,zgn,zdu] t375
def t380 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zcR,zo,zF,zas,zbB,zfJ,zdu] .lf) [9,zcR,zF,zas,zhX,zbB,zdg,zfJ,zdu] (.nd .lf [9,zcR,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zcR,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [9,zcR,zF,zas,zhX,zbB,zhA,zdu] .lf) [9,zcR,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zcR,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf))) [9,zcR,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd (.nd .lf [9,zcR,zF,zas,zhX,zbB,zfJ,ziT] .lf) [9,zcR,zF,zas,zhX,zbB,zgO,zdu] (.nd .lf [9,zcR,zF,zas,zhX,zbB,zdu,zjx] .lf)) [9,zcR,zF,zas,zhX,zdg,zfJ,zdu] (.nd (.nd .lf [9,zcR,zF,zas,zhX,zcb,zfJ,zdu] .lf) [9,zcR,zF,zas,zhX,zfJ,zdu,zjK] .lf))) [9,zcR,zF,zas,zhX,zfJ,zdu,zgz] (.nd (.nd (.nd (.nd .lf [9,zcR,zF,zas,zhX,zfJ,zdu,zem] .lf) [9,zcR,zF,zas,zil,zbB,zfJ,zdu] (.nd .lf [9,zcR,zF,zas,zbB,ziz,zfJ,zdu] .lf)) [9,zcR,zF,zas,zbB,zfJ,zdu,zeF] (.nd (.nd .lf [9,zcR,zF,zas,zbB,zfJ,zdu,zjx] .lf) [9,zcR,zF,zas,zbB,zfJ,zdu,ziT] (.nd .lf [9,zcR,zF,zcY,zhX,zbB,zfJ,zdu] .lf))) [9,zcR,zF,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zcR,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zcR,zF,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zcR,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zcR,zcU,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zcR,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zcR,zas,zhX,zbB,zfJ,zdu,zkm] .lf))))
def t381 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zdb,zF,zas,zbB,ziz,zfJ,zdu] .lf) [9,zeQ,zeQ,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zeQ,zo,zF,zas,zbB,zfJ,zdu] .lf)) [9,zeQ,zF,zas,zaY,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zeQ,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf) [9,zeQ,zF,zas,zhX,zbB,zfj,zfJ,zdu] (.nd .lf [9,zeQ,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zeQ,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd (.nd .lf [9,zeQ,zF,zas,zhX,zbB,zhA,zdu] .lf) [9,zeQ,zF,zas,zhX,zbB,zfJ,zfS,zdu] (.nd .lf [9,zeQ,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zeQ,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd (.nd .lf [9,zeQ,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf) [9,zeQ,zF,zas,zhX,zbB,zfJ,zfy] .lf))) [9,zeQ,zF,zas,zhX,zbB,zfJ,zdS] (.nd (.nd (.nd (.nd .lf [9,zeQ,zF,zas,zhX,zbB,zfJ,ziT] .lf) [9,zeQ,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,zeQ,zF,zas,zhX,zfj,zfJ,zdu] .lf)) [9,zeQ,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zeQ,zF,zas,zhX,zfJ,zdu,zjK] .lf) [9,zeQ,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [9,zeQ,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd (.nd .lf [9,zeQ,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zeQ,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,zeQ,zF,zas,zbB,zfJ,zdu,zeF] .lf)) [9,zeQ,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zeQ,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zeQ,zF,zeY,zhX,zbB,zfJ,zdu] .lf))))
def t379 : BT := .nd t380 [9,zdb,zF,zas,zhX,zbB,zfJ,zdu] t381
def t383 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zeQ,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zeQ,zF,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zeQ,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zeQ,zeT,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zeQ,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zeQ,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zeU,zF,zas,zhX,zil,zbB,zfJ,zdu] .lf))) [9,zeU,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zeU,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zfb,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zfb,zF,zas,zbB,ziz,zfJ,zdu] .lf)) [9,zfv,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zc,zc,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zc,zo,zF,zas,zbB,zfJ,zdu] .lf))) [9,zc,zF,zK,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zc,zF,zas,zaY,zhX,zfJ,zdu] .lf) [9,zc,zF,zas,zhX,zhZ,zbB,zfJ,zdu] (.nd .lf [9,zc,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf)) [9,zc,zF,zas,zhX,zil,zbB,zfJ,zdu] (.nd (.nd .lf [9,zc,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zc,zF,zas,zhX,zbB,zjk,zfJ] (.nd .lf [9,zc,zF,zas,zhX,zbB,zhA,zdu] .lf))) [9,zc,zF,zas,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd (.nd .lf [9,zc,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zc,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd .lf [9,zc,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf)) [9,zc,zF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [9,zc,zF,zas,zhX,zbB,zfJ,zdw] .lf) [9,zc,zF,zas,zhX,zbB,zfJ,zdS] .lf))))
def t384 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zc,zF,zas,zhX,zbB,zfL,zdu] .lf) [9,zc,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,zc,zF,zas,zhX,zbK,zfJ,zdu] .lf)) [9,zc,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zc,zF,zas,zhX,zfJ,zdu,zjK] .lf) [9,zc,zF,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,zc,zF,zas,zhX,zfJ,zdu,zem] .lf))) [9,zc,zF,zas,zhZ,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zc,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zc,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,zc,zF,zas,zbB,zfJ,zdu,zeF] .lf)) [9,zc,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zc,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zc,zF,zat,zhX,zbB,zfJ,zdu] .lf))) [9,zc,zF,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zc,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zc,zF,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zc,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zc,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zc,zas,zhX,zbB,zfJ,zdu,zkm] .lf) [9,zd,zF,zas,zhX,zbB,zcb,zfJ,zdu] .lf)) [9,zd,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zd,zF,zas,zhX,zcb,zfJ,zdu] .lf) [9,zd,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [9,zaG,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zaG,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zaN,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zaN,zF,zas,zhX,zbB,zfJ,zdu] .lf))))
def t382 : BT := .nd t383 [9,zc,zF,zas,zhX,zbB,zfJ,ziT] t384
def t378 : BT := .nd t379 [9,zeQ,zF,zaD,zhX,zbB,zfJ,zdu] t382
def t370 : BT := .nd t371 [9,zcR,zcR,zF,zas,zhX,zbB,zfJ,zdu] t378
def t354 : BT := .nd t355 [9,zP,zo,zF,zas,zbB,zfJ,zdu] t370
def t322 : BT := .nd t323 [8,zas,zil,zbB,zfJ,zdS,zkm] t354
def t258 : BT := .nd t259 [8,zF,zhX,zbB,zjk,zfJ,zgl] t322
def t391 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,ze,zo,zF,zas,zbB,zfJ,zdu] .lf) [9,ze,zF,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,ze,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [9,ze,zF,zas,zhX,zbB,zhA,zdu] (.nd (.nd .lf [9,ze,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,ze,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zdu] .lf))) [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd (.nd (.nd .lf [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf) [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zgz] .lf)) [9,ze,zF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [9,ze,zF,zas,zhX,zbB,zfJ,zdF] .lf) [9,ze,zF,zas,zhX,zbB,zfJ,zdS] .lf))) [9,ze,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd (.nd (.nd .lf [9,ze,zF,zas,zhX,zbB,zfM,zdu] .lf) [9,ze,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,ze,zF,zas,zhX,zbD,zfJ,zdu] .lf)) [9,ze,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,ze,zF,zas,zhX,zfJ,zdu,zjK] .lf) [9,ze,zF,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,ze,zF,zas,zhX,zfJ,zdu,zem] .lf))) [9,ze,zF,zas,zia,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,ze,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,ze,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,ze,zF,zas,zbB,zfJ,zdu,zeF] .lf)) [9,ze,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,ze,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,ze,zF,zau,zhX,zbB,zfJ,zdu] .lf))))
def t392 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,ze,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,ze,zF,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,ze,zF,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,ze,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,ze,zas,zhX,zbB,zfJ,zdu,zdF] .lf) [9,ze,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zf,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zf,zF,zas,zhX,zbB,zfJ,zdu,zdS] (.nd (.nd (.nd .lf [9,zf,zF,zas,zhX,zbB,zfJ,zdS] .lf) [9,zaH,zF,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,zaH,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zaH,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zcS,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf) [9,zcS,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zg,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zg,zF,zas,zhX,zfJ,zdu,zem] .lf) [9,zh,zh,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zh,zo,zF,zas,zbB,zfJ,zdu] .lf)) [9,zh,zF,zas,zhX,zic,zbB,zfJ,zdu] (.nd (.nd .lf [9,zh,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zh,zF,zas,zhX,zbB,zjk,zfJ] (.nd .lf [9,zh,zF,zas,zhX,zbB,zhA,zdu] .lf))) [9,zh,zF,zas,zhX,zbB,zfJ,zfJ,zdu] (.nd (.nd (.nd .lf [9,zh,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zh,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zh,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zh,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zh,zF,zas,zhX,zbB,zfJ,zdu,zgz] .lf) [9,zh,zF,zas,zhX,zbB,zfJ,zdu,zkm] .lf))))
def t390 : BT := .nd t391 [9,ze,zF,zaD,zhX,zbB,zfJ,zdu] t392
def t394 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zh,zF,zas,zhX,zbB,zfJ,zdS] .lf) [9,zh,zF,zas,zhX,zbB,zfJ,ziT] (.nd .lf [9,zh,zF,zas,zhX,zbB,zfS,zdu] .lf)) [9,zh,zF,zas,zhX,zbB,zdu,zjx] (.nd (.nd .lf [9,zh,zF,zas,zhX,zbE,zfJ,zdu] .lf) [9,zh,zF,zas,zhX,zcb,zfJ,zdu] (.nd .lf [9,zh,zF,zas,zhX,zfJ,zdu,zjK] .lf))) [9,zh,zF,zas,zhX,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zh,zF,zas,zhX,zfJ,zdu,zem] .lf) [9,zh,zF,zas,zib,zbB,zfJ,zdu] (.nd .lf [9,zh,zF,zas,zil,zbB,zfJ,zdu] .lf)) [9,zh,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [9,zh,zF,zas,zbB,zfJ,zdu,zeF] .lf) [9,zh,zF,zas,zbB,zfJ,zdu,zjx] .lf))) [9,zh,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd (.nd .lf [9,zh,zF,zav,zhX,zbB,zfJ,zdu] .lf) [9,zh,zF,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [9,zh,zF,zhX,zbB,zcb,zfJ,zdu] .lf)) [9,zh,zF,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [9,zh,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zh,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,zh,zas,zhX,zbB,zfJ,zfS,zdu] .lf))) [9,zh,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [9,zi,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zi,zF,zas,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zi,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [9,zR,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zR,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zaO,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf))))
def t395 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zaO,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zeR,zF,zas,zhX,zic,zbB,zfJ,zdu] (.nd .lf [9,zeR,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zfD,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [9,zfD,zF,zas,zhX,zbB,zjk,zfJ,zdu] .lf) [9,zfD,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zj,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zj,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zj,zF,zas,zhX,zfJ,zdu,zgz] .lf) [9,zl,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zl,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zn,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zn,zF,zas,zbB,zfJ,zdu] .lf) [9,zn,zF,zas,zbB,zfJ,zdu,zeF] .lf))) [9,zo,zo,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zo,zo,zF,zas,zbB,zfJ,zdu] .lf) [9,zo,zF,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,zo,zF,zG,zas,zbB,zfJ,zdu] .lf)) [9,zo,zF,zK,zas,zbB,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zW,zas,zbB,zfJ,zdu] .lf) [9,zo,zF,zas,zas,zbB,zfJ,zdu] .lf)) [9,zo,zF,zas,zay,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zo,zF,zas,zay,zbB,zfJ,zdu] .lf) [9,zo,zF,zas,zaD,zbB,zfJ,zdu] (.nd .lf [9,zo,zF,zas,zaY,zbB,zfJ,zdu] .lf)) [9,zo,zF,zas,zhX,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zbF,zfJ,zdu] .lf) [9,zo,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf))))
def t393 : BT := .nd t394 [9,zaO,zF,zas,zhX,zbB,zfJ,zdu] t395
def t389 : BT := .nd t390 [9,zh,zF,zas,zhX,zbB,zfJ,zdx] t393
def t398 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zo,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zfN,zdu] .lf)) [9,zo,zF,zas,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zgU] (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf))) [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zjK] (.nd (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zdS] .lf) [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zo,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zfJ,zdA] .lf) [9,zo,zF,zas,zhX,zbB,zfJ,zdS] .lf))) [9,zo,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd (.nd (.nd .lf [9,zo,zF,zas,zhX,zbB,zfN,zdu] .lf) [9,zo,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,zo,zF,zas,zhX,zbF,zfJ,zdu] .lf)) [9,zo,zF,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zas,zhX,zfJ,zdu,zjK] .lf) [9,zo,zF,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,zo,zF,zas,zhX,zfJ,zdu,zem] .lf))) [9,zo,zF,zas,zic,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zo,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zo,zF,zas,zbB,zbB,zfJ,zdu] (.nd .lf [9,zo,zF,zas,zbB,zbF,zfJ,zdu] .lf)) [9,zo,zF,zas,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zas,zbB,ziz,zfJ,zdu] .lf) [9,zo,zF,zas,zbB,zjk,zfJ] .lf))))
def t399 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zo,zF,zas,zbB,zcb,zfJ,zdu] .lf) [9,zo,zF,zas,zbB,zhA,zfJ,zdu] (.nd .lf [9,zo,zF,zas,zbB,zhA,zdu] .lf)) [9,zo,zF,zas,zbB,zcn,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zfJ,zdu] .lf) [9,zo,zF,zas,zbB,zfJ,zfN,zdu] (.nd .lf [9,zo,zF,zas,zbB,zfJ,zfS,zdu] .lf))) [9,zo,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zdu] .lf) [9,zo,zF,zas,zbB,zfJ,zdu,zgU] (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zdA] .lf)) [9,zo,zF,zas,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zjK] .lf) [9,zo,zF,zas,zbB,zfJ,zdu,zdS] .lf))) [9,zo,zF,zas,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zeF] .lf) [9,zo,zF,zas,zbB,zfJ,zdu,zjx] (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,ziT] .lf)) [9,zo,zF,zas,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zgz] .lf) [9,zo,zF,zas,zbB,zfJ,zdu,zem] (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdu,zkm] .lf))) [9,zo,zF,zas,zbB,zfJ,zdu,zkr] (.nd (.nd (.nd .lf [9,zo,zF,zas,zbB,zfJ,zdA] .lf) [9,zo,zF,zas,zbB,zfJ,zdS] (.nd .lf [9,zo,zF,zas,zbB,zfN,zdu] .lf)) [9,zo,zF,zas,zbF,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zas,zcb,zfJ,zdu] .lf) [9,zo,zF,zas,zfJ,zdu,zjK] .lf))))
def t397 : BT := .nd t398 [9,zo,zF,zas,zbB,zjk,zfJ,zdu] t399
def t401 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zo,zF,zas,zfJ,zdu,zem] .lf) [9,zo,zF,zay,zhX,zbB,zfJ,zdu] (.nd .lf [9,zo,zF,zay,zbB,zfJ,zdu] .lf)) [9,zo,zF,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zo,zF,zaD,zbB,zfJ,zdu] .lf) [9,zo,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [9,zo,zF,zhX,zbB,zfJ,zdu,zgh] .lf))) [9,zo,zF,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd .lf [9,zo,zF,zbB,zcb,zfJ,zdu] .lf) [9,zo,zF,zbB,zfJ,zdu,zgh] (.nd .lf [9,zo,zF,zbB,zfJ,zdu,zkb] .lf)) [9,zo,zas,zhX,zic,zbB,zfJ,zdu] (.nd (.nd .lf [9,zo,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zo,zas,zhX,zbB,zfJ,zdu,zkm] .lf))) [9,zo,zas,zbB,zbK,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zo,zas,zbB,zfJ,zdu,zkm] .lf) [9,zp,zF,zas,zhX,zil,zbB,zfJ,zdu] (.nd .lf [9,zp,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zp,zF,zas,zil,zbB,zfJ,zdu] (.nd (.nd .lf [9,zp,zF,zas,zbB,zfJ,zdu] .lf) [9,zcT,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zcT,zF,zas,zhX,zbB,zfJ,zdu,zdF] .lf))) [9,zcT,zF,zas,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zcT,zF,zas,zbB,zfJ,zdu,zdF] .lf) [9,zeS,zF,zas,zhX,zbB,zfJ,zfS,zdu] (.nd .lf [9,zeS,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zeS,zF,zas,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [9,zeS,zF,zas,zbB,zfJ,zdu] .lf) [9,zq,zF,zas,zhX,zbB,zfJ,zdu] .lf))))
def t402 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zq,zF,zas,zbB,zfJ,zdu] .lf) [9,zs,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zs,zF,zas,zhX,zbB,zfJ,ziT] .lf)) [9,zs,zF,zas,zbB,zfJ,zdu] (.nd (.nd .lf [9,zs,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zv,zF,zas,zhX,zbB,zhA,zdu] (.nd .lf [9,zv,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zw,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zw,zF,zas,zhX,zbB,zdu,zjx] .lf) [9,zw,zF,zas,zbB,zfJ,zdu] (.nd .lf [9,zw,zF,zas,zbB,zfJ,zdu,zjx] .lf)) [9,zz,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [9,zz,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zC,zF,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zC,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [9,zC,zas,zhX,zbB,zfJ,zdu] .lf) [9,zC,zas,zhX,zbB,zfJ,zdu,zjK] (.nd .lf [9,zC,zas,zhX,zfJ,zdu,zjK] .lf)) [9,zE,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zE,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zF,zF,zas,zhX,zbB,zjk,zfJ] .lf)) [9,zF,zF,zas,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [9,zF,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zF,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zF,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zF,zas,zhX,zbB,zfJ,zdS] .lf) [9,zF,zF,zas,zhX,zbB,zfJ,ziT] .lf))))
def t400 : BT := .nd t401 [9,zq,zF,zas,zbB,ziz,zfJ,zdu] t402
def t396 : BT := .nd t397 [9,zo,zF,zas,zfJ,zdu,zgz] t400
def t388 : BT := .nd t389 [9,zo,zF,zas,zhX,zbB,zjk,zfJ] t396
def t406 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zF,zas,zhX,zcb,zfJ,zdu] .lf) [9,zF,zF,zas,zhX,zfJ,zdu,zjK] (.nd .lf [9,zF,zF,zas,zhX,zfJ,zdu,zgz] .lf)) [9,zF,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd .lf [9,zF,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zF,zF,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,zF,zF,zas,zbB,zfJ,zdu,zeF] .lf))) [9,zF,zF,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zF,zF,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zF,zhX,zbB,zcb,zfJ,zdu] .lf)) [9,zF,zF,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zF,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zF,zS,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zaI,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zaP,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zcU,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zeT,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zG,zG,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zG,zas,zhX,zic,zbB,zfJ,zdu] .lf) [9,zF,zG,zas,zhX,zbB,zjk,zfJ] (.nd .lf [9,zF,zG,zas,zhX,zbB,zhA,zdu] .lf))) [9,zF,zG,zas,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd (.nd .lf [9,zF,zG,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zG,zas,zhX,zbB,zfJ,zdu,zgU] (.nd .lf [9,zF,zG,zas,zhX,zbB,zfJ,zdu,zdF] .lf)) [9,zF,zG,zas,zhX,zbB,zfJ,zdG] (.nd (.nd .lf [9,zF,zG,zas,zhX,zbB,zfJ,zdS] .lf) [9,zF,zG,zas,zhX,zbB,zfJ,ziT] .lf))))
def t407 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zG,zas,zhX,zbB,zdu,zjx] .lf) [9,zF,zG,zas,zhX,zcb,zfJ,zdu] (.nd .lf [9,zF,zG,zas,zhX,zfJ,zdu,zjK] .lf)) [9,zF,zG,zas,zhX,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zG,zas,zhX,zfJ,zdu,zem] .lf) [9,zF,zG,zas,zid,zbB,zfJ,zdu] (.nd .lf [9,zF,zG,zas,zil,zbB,zfJ,zdu] .lf))) [9,zF,zG,zas,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zG,zas,zbB,zfJ,zdu,zeF] .lf) [9,zF,zG,zas,zbB,zfJ,zdu,zjx] (.nd .lf [9,zF,zG,zas,zbB,zfJ,zdu,ziT] .lf)) [9,zF,zG,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zG,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zF,zG,zhX,zbB,zfJ,zdu,zgh] .lf))) [9,zF,zG,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zH,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zF,zH,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zT,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zT,zas,zhX,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zaJ,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zaJ,zas,zhX,zbB,zfJ,zdS] (.nd .lf [9,zF,zaQ,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zaQ,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd (.nd .lf [9,zF,zI,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zI,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zJ,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zK,zK,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zK,zW,zhX,zbB,zfJ,zdu] .lf) [9,zF,zK,zas,zhX,zic,zbB,zfJ,zdu] .lf))))
def t405 : BT := .nd t406 [9,zF,zG,zas,zhX,zbB,zfT,zdu] t407
def t409 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zK,zas,zhX,zbB,ziz,zfJ,zdu] .lf) [9,zF,zK,zas,zhX,zbB,zjk,zfJ] (.nd .lf [9,zF,zK,zas,zhX,zbB,zhA,zdu] .lf)) [9,zF,zK,zas,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zK,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zK,zas,zhX,zbB,zfJ,zdu,zdu] (.nd .lf [9,zF,zK,zas,zhX,zbB,zfJ,zdu,zgU] .lf))) [9,zF,zK,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd (.nd .lf [9,zF,zK,zas,zhX,zbB,zfJ,zdu,zdS] .lf) [9,zF,zK,zas,zhX,zbB,zfJ,zdS] (.nd .lf [9,zF,zK,zas,zhX,zbB,zfJ,ziT] .lf)) [9,zF,zK,zas,zhX,zbB,zdu,zfV] (.nd (.nd .lf [9,zF,zK,zas,zhX,zbB,zdu,zjx] .lf) [9,zF,zK,zas,zhX,zbL,zfJ,zdu] .lf))) [9,zF,zK,zas,zhX,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zK,zas,zhX,zfJ,zdu,zjK] .lf) [9,zF,zK,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,zF,zK,zas,zhX,zfJ,zdu,zem] .lf)) [9,zF,zK,zas,zie,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zK,zas,zil,zbB,zfJ,zdu] .lf) [9,zF,zK,zas,zbB,ziz,zfJ,zdu] (.nd .lf [9,zF,zK,zas,zbB,zfJ,zdu,zeF] .lf))) [9,zF,zK,zas,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zK,zas,zbB,zfJ,zdu,ziT] .lf) [9,zF,zK,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zK,zhX,zbB,zcb,zfJ,zdu] .lf)) [9,zF,zK,zhX,zbB,zfJ,zdu,zdS] (.nd (.nd .lf [9,zF,zK,zhX,zbB,zfJ,zdu,zgh] .lf) [9,zF,zK,zhX,zbB,zfJ,zdu,zkb] .lf))))
def t410 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zL,zas,zhX,zbB,zfJ,zdu,zdF] .lf) [9,zF,zU,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zU,zas,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zF,zaK,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zaK,zas,zhX,zcb,zfJ,zdu] .lf) [9,zF,zaK,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [9,zF,zcV,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zcV,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zM,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zM,zaD,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zdn,zas,zhX,zbB,zhA,zdu] .lf)) [9,zF,zdn,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zN,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zO,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zO,zas,zhX,zfJ,zdu,zem] (.nd (.nd (.nd (.nd .lf [9,zF,zV,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zV,zas,zbB,zfJ,zdu,zeF] (.nd .lf [9,zF,zW,zW,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zW,zas,zhX,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zW,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zF,zW,zas,zhX,zbB,zjk,zfJ] .lf)) [9,zF,zW,zas,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [9,zF,zW,zas,zhX,zbB,zfJ,zfS,zdu] .lf) [9,zF,zW,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zW,zas,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zF,zW,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zW,zas,zhX,zbB,zfJ,zdL] .lf) [9,zF,zW,zas,zhX,zbB,zfJ,zdS] .lf))))
def t408 : BT := .nd t409 [9,zF,zL,zas,zhX,zbB,zfJ,zdu] t410
def t404 : BT := .nd t405 [9,zF,zK,zas,zhX,zbB,zbK,zfJ,zdu] t408
def t413 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zW,zas,zhX,zbB,zdu,zga] .lf) [9,zF,zW,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,zF,zW,zas,zhX,zbR,zfJ,zdu] .lf)) [9,zF,zW,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zW,zas,zhX,zfJ,zdu,zjK] .lf) [9,zF,zW,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,zF,zW,zas,zhX,zfJ,zdu,zem] .lf))) [9,zF,zW,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zW,zas,zbB,ziz,zfJ,zdu] .lf) [9,zF,zW,zas,zbB,zfJ,zdu,zeF] (.nd .lf [9,zF,zW,zas,zbB,zfJ,zdu,zjx] .lf)) [9,zF,zW,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [9,zF,zW,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zF,zW,zhX,zil,zbB,zfJ,zdu] .lf))) [9,zF,zW,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zW,zhX,zbB,zfJ,zdu,zgh] .lf) [9,zF,zW,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [9,zF,zX,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zal,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zal,zas,zhX,zbB,zdu,zjx] .lf) [9,zF,zal,zas,zbB,zfJ,zdu,zjx] (.nd .lf [9,zF,zcX,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zcX,zas,zhX,zbB,zfJ,zdS] (.nd (.nd (.nd .lf [9,zF,zeW,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zeW,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zF,zY,zas,zaD,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zY,zas,zaD,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zY,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zY,zas,zbB,zfJ,zdu] .lf))))
def t414 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zY,zaD,zbB,zfJ,zdu] .lf) [9,zF,zhR,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zhR,zas,zhX,zfJ,zdu,zjK] .lf)) [9,zF,zhR,zas,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zhR,zas,zbB,zfJ,zdu,zjK] .lf) [9,zF,zhR,zas,zfJ,zdu,zjK] (.nd .lf [9,zF,zZ,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zjf,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zjf,zas,zhX,zfJ,zdu] .lf) [9,zF,zjf,zas,zhX,zfJ,zdu,zem] (.nd .lf [9,zF,zaa,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zaa,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [9,zF,zan,zas,zhX,zbB,zjk,zfJ] .lf) [9,zF,zan,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zad,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zad,zas,zhX,zbB,zfJ,zdu,ziT] .lf) [9,zF,zad,zas,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zad,zas,zbB,zfJ,zdu,ziT] .lf)) [9,zF,zad,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zad,zhX,zbB,zfJ,zdu,ziT] .lf) [9,zF,zad,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zad,zbB,zfJ,zdu,ziT] .lf))) [9,zF,zap,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zap,zas,zhX,zfJ,zdu,zjK] .lf) [9,zF,zap,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zap,zhX,zbB,zfJ,zdu,zjK] .lf)) [9,zF,zap,zhX,zfJ,zdu,zjK] (.nd (.nd .lf [9,zF,zhu,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zhu,zas,zhX,zfJ,zdu] .lf))))
def t412 : BT := .nd t413 [9,zF,zY,zaD,zhX,zbB,zfJ,zdu] t414
def t416 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zaj,zas,zhX,zbB,zhA,zfJ,zdu] .lf) [9,zF,zaj,zas,zhX,zbB,zhA,zdu] (.nd .lf [9,zF,zaj,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zaj,zhX,zbB,zhA,zfJ,zdu] (.nd (.nd .lf [9,zF,zaj,zhX,zbB,zhA,zdu] .lf) [9,zF,zaj,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zar,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zar,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [9,zF,zar,zhX,zbB,zfJ,zdu] .lf) [9,zF,zar,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zF,zas,zas,zaD,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [9,zF,zas,zas,zhX,zbB,zhA,zdu] .lf) [9,zF,zas,zas,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zas,zas,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zas,zhX,zbB,zfJ,zdS] .lf) [9,zF,zas,zas,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zas,zhX,zbB,zdu,zjx] .lf)) [9,zF,zas,zas,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zas,zhX,zfJ,zdu,zjK] .lf) [9,zF,zas,zas,zhX,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zas,zhX,zfJ,zdu,zem] .lf))) [9,zF,zas,zas,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zas,zbB,ziz,zfJ,zdu] .lf) [9,zF,zas,zas,zbB,zfJ,zdu,zeF] (.nd .lf [9,zF,zas,zas,zbB,zfJ,zdu,zjx] .lf)) [9,zF,zas,zas,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [9,zF,zas,zaL,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zaT,zhX,zbB,zfJ,zdu] .lf))))
def t417 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zeY,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zat,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zau,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zav,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zay,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zay,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zaD,zhX,zbB,zjk,zfJ] .lf))) [9,zF,zas,zaD,zhX,zbB,zjk,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zaD,zhX,zbB,zhA,zfJ,zdu] .lf) [9,zF,zas,zaD,zhX,zbB,zhA,zdu] (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zfS,zdu] .lf)) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zgU] .lf) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zdF] .lf))) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zdS] .lf) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zgh] (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zeF] .lf)) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,ziT] .lf) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zgz] .lf)) [9,zF,zas,zaD,zhX,zbB,zfJ,zdu,zem] (.nd (.nd (.nd .lf [9,zF,zas,zaD,zhX,zbB,zfJ,zdS] .lf) [9,zF,zas,zaD,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zaD,zhX,zbB,zdu,zjx] .lf)) [9,zF,zas,zaD,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zaD,zhX,zfJ,zdu,zjK] .lf) [9,zF,zas,zaD,zhX,zfJ,zdu,zgz] .lf))))
def t415 : BT := .nd t416 [9,zF,zas,zcY,zhX,zbB,zfJ,zdu] t417
def t411 : BT := .nd t412 [9,zF,zhu,zas,zhX,zfJ,zdu,zgz] t415
def t403 : BT := .nd t404 [9,zF,zW,zas,zhX,zbB,zfJ,ziT] t411
def t387 : BT := .nd t388 [9,zF,zF,zas,zhX,zbB,zdu,zjx] t403
def t422 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zaD,zil,zbB,zfJ,zdu] .lf) [9,zF,zas,zaD,zbB,ziz,zfJ,zdu] (.nd .lf [9,zF,zas,zaD,zbB,zfJ,zdu,zeF] .lf)) [9,zF,zas,zaD,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zaD,zbB,zfJ,zdu,ziT] .lf) [9,zF,zas,zaW,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zaW,zbB,zfJ,zdu,zeF] .lf))) [9,zF,zas,zew,zhX,zbB,zfJ] (.nd (.nd (.nd .lf [9,zF,zas,zew,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zew,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zew,zbB,zfJ,zdu] .lf)) [9,zF,zas,zew,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [9,zF,zas,zcm,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zcm,zhX,zbB,zdu] .lf))) [9,zF,zas,zcm,zhX,zbB,zdu,zjx] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zcm,zbB,zfJ,zdu] .lf) [9,zF,zas,zcm,zbB,zfJ,zdu,zjx] (.nd .lf [9,zF,zas,zaY,zaY,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zaY,zbb,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zaY,zhX,zic,zbB,zfJ,zdu] .lf) [9,zF,zas,zaY,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,zF,zas,zaY,zhX,zbB,zjk,zfJ] .lf))) [9,zF,zas,zaY,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zaY,zhX,zbB,zcn,zfJ,zdu] .lf) [9,zF,zas,zaY,zhX,zbB,zfJ,zfS,zdu] (.nd .lf [9,zF,zas,zaY,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zaY,zhX,zbB,zfJ,zdu,zgU] (.nd (.nd .lf [9,zF,zas,zaY,zhX,zbB,zfJ,zdu,zdF] .lf) [9,zF,zas,zaY,zhX,zbB,zfJ,zdu,zkm] .lf))))
def t423 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zaY,zhX,zbB,zfJ,zed] .lf) [9,zF,zas,zaY,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zaY,zhX,zbB,zdu,zgs] .lf)) [9,zF,zas,zaY,zhX,zbB,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zaY,zhX,ziz,zfJ,zdu] .lf) [9,zF,zas,zaY,zhX,zcb,zfJ,zdu] (.nd .lf [9,zF,zas,zaY,zhX,zfJ,zdu,zjK] .lf))) [9,zF,zas,zaY,zhX,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zaY,zhX,zfJ,zdu,zem] .lf) [9,zF,zas,zaY,zil,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zaY,zbB,ziz,zfJ,zdu] .lf)) [9,zF,zas,zaY,zbB,zfJ,zdu,zeF] (.nd (.nd .lf [9,zF,zas,zaY,zbB,zfJ,zdu,zjx] .lf) [9,zF,zas,zaY,zbB,zfJ,zdu,ziT] .lf))) [9,zF,zas,zbk,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbk,zhX,zbB,zfJ,ziT] .lf) [9,zF,zas,zbk,zbB,zfJ,zdu,ziT] (.nd .lf [9,zF,zas,zbr,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zbr,zhX,zbB,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zbr,zbB,zfJ,zdu,zjx] .lf) [9,zF,zas,zdf,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zdf,zhX,zfJ,zdu,zem] .lf))) [9,zF,zas,zfd,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zfd,zhX,zfJ,zdu,zgz] .lf) [9,zF,zas,zaZ,zhX,zic,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zaZ,zhX,zic,zfJ,zdu] .lf)) [9,zF,zas,zaZ,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zaZ,zhX,zfJ,zdu] .lf) [9,zF,zas,zba,zhX,zbB,zbK,zfJ,zdu] .lf))))
def t421 : BT := .nd t422 [9,zF,zas,zaY,zhX,zbB,zfJ,zdS] t423
def t425 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zba,zbB,zbK,zfJ,zdu] .lf) [9,zF,zas,zba,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhV,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zhV,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhV,zbB,zfJ,zdu,zkb] .lf) [9,zF,zas,zbb,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zbc,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zas,zbc,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zbd,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zbd,zhX,zcb,zfJ,zdu] (.nd .lf [9,zF,zas,zhW,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zhn,zhX,zbB,zhA,zdu] (.nd (.nd .lf [9,zF,zas,zhn,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zhn,zbB,zhA,zfJ,zdu] .lf))) [9,zF,zas,zhn,zbB,zhA,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhn,zbB,zfJ,zdu] .lf) [9,zF,zas,zhM,zhX,zbB,zjk,zfJ] (.nd .lf [9,zF,zas,zhM,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zas,zhM,zbB,zjk,zfJ] (.nd (.nd .lf [9,zF,zas,zhM,zbB,zjk,zfJ,zdu] .lf) [9,zF,zas,zhM,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zhX,zbB,zjk,zfJ] .lf))) [9,zF,zas,zhX,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zhX,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zhX,zhX,zbB,zdu,zjx] .lf)) [9,zF,zas,zhX,zhX,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zhX,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zhX,zfJ,zdu,zgz] .lf))))
def t426 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zii,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,ziq,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,ziu,zbB,zfJ,zdu] .lf)) [9,zF,zas,zhX,zhZ,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zia,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zib,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zic,zbB,ziz,zfJ,zdu] .lf))) [9,zF,zas,zhX,zic,zbB,zjk,zfJ] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zic,zbB,zjk,zfJ,zdu] .lf) [9,zF,zas,zhX,zic,zbB,zhA,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zic,zbB,zhA,zdu] .lf)) [9,zF,zas,zhX,zic,zbB,zcn,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zic,zbB,zfJ,zfS,zdu] .lf) [9,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf))) [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zgU] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zdF] .lf) [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zdS] .lf)) [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zas,zhX,zic,zbB,zfJ,zdu,ziX] .lf) [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zkb] .lf)) [9,zF,zas,zhX,zic,zbB,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zic,zbB,zfJ,zdS] .lf) [9,zF,zas,zhX,zic,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zhX,zic,zbB,zdu,zjx] .lf)) [9,zF,zas,zhX,zic,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zic,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zic,zfJ,zdu,zgz] .lf))))
def t424 : BT := .nd t425 [9,zF,zas,zhX,zhY,zbB,zfJ,zdu] t426
def t420 : BT := .nd t421 [9,zF,zas,zba,zhX,zbB,zfJ,zdu] t424
def t429 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zid,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zie,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbf,zbB,zfJ,zdu] .lf)) [9,zF,zas,zhX,zil,zbB,zjk,zfJ] (.nd (.nd .lf [9,zF,zas,zhX,zil,zbB,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zil,zbB,zhA,zdu] (.nd .lf [9,zF,zas,zhX,zil,zbB,zfJ,zfS,zdu] .lf))) [9,zF,zas,zhX,zil,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zil,zbB,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zil,zbB,zfJ,zdu,zdF] (.nd .lf [9,zF,zas,zhX,zil,zbB,zfJ,zdu,zjK] .lf)) [9,zF,zas,zhX,zil,zbB,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zil,zbB,zfJ,zdu,zkm] .lf) [9,zF,zas,zhX,zil,zbB,zfJ,zdS] .lf))) [9,zF,zas,zhX,zil,zbB,zfJ,ziT] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zil,zbB,zfJ,zja] .lf) [9,zF,zas,zhX,zil,zbB,zdu,zjx] (.nd .lf [9,zF,zas,zhX,zil,zcb,zfJ,zdu] .lf)) [9,zF,zas,zhX,zil,zfJ,zdu,zjK] (.nd (.nd .lf [9,zF,zas,zhX,zil,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,zil,zfJ,zdu,zem] (.nd .lf [9,zF,zas,zhX,zio,zbB,zfJ,zdu] .lf))) [9,zF,zas,zhX,zbx,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbx,zbB,zfJ,zdu,zkb] .lf) [9,zF,zas,zhX,zbx,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbx,zfJ,zdu,zkb] .lf)) [9,zF,zas,zhX,zhw,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zjh,zbB,zfJ] .lf) [9,zF,zas,zhX,zjh,zbB,zfJ,zdu] .lf))))
def t430 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbA,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zbm,zbB,zhA,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbm,zbB,zhA,zdu] .lf)) [9,zF,zas,zhX,zbm,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbm,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zbm,zhA,zdu] (.nd .lf [9,zF,zas,zhX,zbm,zfJ,zdu] .lf))) [9,zF,zas,zhX,zbt,zbB,zjk,zfJ] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbt,zbB,zjk,zfJ,zdu] .lf) [9,zF,zas,zhX,zbt,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbt,zjk,zfJ] .lf)) [9,zF,zas,zhX,zbt,zjk,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbt,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbB,zjk,zfJ] .lf))) [9,zF,zas,zhX,zbB,zbB,zhA,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbB,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,zhX,zbB,zbB,zfJ,zdS] .lf)) [9,zF,zas,zhX,zbB,zbB,zfJ,ziT] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbB,zdu,zjx] .lf) [9,zF,zas,zhX,zbB,zbC,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zbO,zfJ,zdu] .lf))) [9,zF,zas,zhX,zbB,zdg,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfj,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbD,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zbE,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zbF,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,ziz,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbK,zjk,zfJ] .lf))))
def t428 : BT := .nd t429 [9,zF,zas,zhX,zjh,zbB,zfJ,zdS] t430
def t432 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbK,zhA,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zbK,zcn,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zbK,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zgU] (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zdF] .lf))) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zjI] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zdS] (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zgh] .lf)) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zeF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zjx] .lf) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,ziT] .lf))) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zgD] (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zem] .lf)) [9,zF,zas,zhX,zbB,zbK,zfJ,zdu,zkm] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbK,zfJ,zdS] .lf) [9,zF,zas,zhX,zbB,zbK,zfJ,ziT] (.nd .lf [9,zF,zas,zhX,zbB,zbK,zdu,zjx] .lf))) [9,zF,zas,zhX,zbB,zbL,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zbR,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,ziz,zjk,zfJ] (.nd .lf [9,zF,zas,zhX,zbB,ziz,zjk,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,ziz,zhA,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,ziz,zhA,zdu] .lf) [9,zF,zas,zhX,zbB,ziz,zfJ,zfS,zdu] .lf))))
def t433 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zdF] (.nd .lf [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zdS] .lf)) [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zkb] .lf) [9,zF,zas,zhX,zbB,ziz,zfJ,zdu,zkm] (.nd .lf [9,zF,zas,zhX,zbB,ziz,zfJ,zdS] .lf))) [9,zF,zas,zhX,zbB,ziz,zfJ,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,ziz,zdu,zjx] .lf) [9,zF,zas,zhX,zbB,ziD,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zji,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zji,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhj,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zhj,zfJ,zdu,zgU] .lf))) [9,zF,zas,zhX,zbB,zjk,zjk,zfJ] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zjn,zfJ] .lf) [9,zF,zas,zhX,zbB,zjk,zjq,zfJ] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zjl,zfJ] .lf)) [9,zF,zas,zhX,zbB,zjk,zcb,zfJ] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zcb,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zjk,zhA] .lf)) [9,zF,zas,zhX,zbB,zjk,zhA,zfJ] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zjk,zhA,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zjm,zfJ] .lf)) [9,zF,zas,zhX,zbB,zjk,zcn,zfJ] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zfJ] .lf))))
def t431 : BT := .nd t432 [9,zF,zas,zhX,zbB,ziz,zfJ,zdu] t433
def t427 : BT := .nd t428 [9,zF,zas,zhX,zbB,zbK,zjk,zfJ,zdu] t431
def t419 : BT := .nd t420 [9,zF,zas,zhX,zic,zfJ,zdu,zem] t427
def t437 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zfS,zdu] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zgU] .lf)) [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zgh] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zjx] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zkb] .lf))) [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdu,zkm] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zgU] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdF] .lf)) [9,zF,zas,zhX,zbB,zjk,zfJ,zjK] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zdS] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zgh] .lf))) [9,zF,zas,zhX,zbB,zjk,zfJ,zeF] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zjx] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,ziT] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zkb] .lf)) [9,zF,zas,zhX,zbB,zjk,zfJ,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zem] .lf) [9,zF,zas,zhX,zbB,zjk,zfJ,zjp] (.nd .lf [9,zF,zas,zhX,zbB,zjk,zfJ,zkm] .lf))) [9,zF,zas,zhX,zbB,zjk,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjk,zjx] .lf) [9,zF,zas,zhX,zbB,zjn,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zjq,zfJ] .lf)) [9,zF,zas,zhX,zbB,zjq,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjl,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zhx,zfJ,zfS,zdu] .lf))))
def t438 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcb,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zcb,zhA,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zcb,zfJ,zfS,zdu] .lf)) [9,zF,zas,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,zdF] (.nd .lf [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,zeF] .lf))) [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,ziT] .lf) [9,zF,zas,zhX,zbB,zcb,zfJ,zdu,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zcb,zfJ,zdS] .lf)) [9,zF,zas,zhX,zbB,zcb,zfJ,ziT] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcb,zdu,zjx] .lf) [9,zF,zas,zhX,zbB,ziG,zfJ,zdu] .lf))) [9,zF,zas,zhX,zbB,zhA,zhA,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zhC,zdu] .lf) [9,zF,zas,zhX,zbB,zhA,zhD,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zhA,ziJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zhA,zhB,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zcn,zdu] .lf) [9,zF,zas,zhX,zbB,zhA,zfJ,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zfS,zdu] .lf))) [9,zF,zas,zhX,zbB,zhA,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zdF] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zjK] .lf)) [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zgh] .lf) [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,ziT] .lf))))
def t436 : BT := .nd t437 [9,zF,zas,zhX,zbB,zhx,zfJ,zdu] t438
def t440 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zem] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zkm] .lf)) [9,zF,zas,zhX,zbB,zhA,zfJ,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zfJ,ziT] .lf) [9,zF,zas,zhX,zbB,zhA,zfS,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu] .lf))) [9,zF,zas,zhX,zbB,zhA,zdu,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zhA,zdu,zdF] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,zjK] .lf)) [9,zF,zas,zhX,zbB,zhA,zdu,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,zgh] .lf) [9,zF,zas,zhX,zbB,zhA,zdu,zeF] .lf))) [9,zF,zas,zhX,zbB,zhA,zdu,zjx] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,ziT] .lf) [9,zF,zas,zhX,zbB,zhA,zdu,zkb] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,zgz] .lf)) [9,zF,zas,zhX,zbB,zhA,zdu,zem] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdu,zkm] .lf) [9,zF,zas,zhX,zbB,zhA,zdu,zhJ] (.nd .lf [9,zF,zas,zhX,zbB,zhA,zdS] .lf))) [9,zF,zas,zhX,zbB,zhA,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhC,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zhD,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,ziJ,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,ziJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zjm,zfJ] .lf) [9,zF,zas,zhX,zbB,zjm,zfJ,zdu] .lf))))
def t441 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zhB,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zcn,zcn,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zcn,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zcn,zfJ,zdu,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,zdu,zgU] .lf))) [9,zF,zas,zhX,zbB,zcn,zfJ,zdu,zdF] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,zdu,zcI] .lf) [9,zF,zas,zhX,zbB,zcn,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,zgU] .lf)) [9,zF,zas,zhX,zbB,zcn,zfJ,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcn,zfJ,ziT] .lf) [9,zF,zas,zhX,zbB,zcn,zdu,zgU] .lf))) [9,zF,zas,zhX,zbB,zcn,zdu,zjx] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcv,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zcv,zfJ,zdu,zdS] (.nd .lf [9,zF,zas,zhX,zbB,zcv,zfJ,zdS] .lf)) [9,zF,zas,zhX,zbB,zcC,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcC,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,zbB,zcG,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbB,zdo,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdo,zdu,zjx] .lf) [9,zF,zas,zhX,zbB,zfq,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfq,zfJ,ziT] .lf)) [9,zF,zas,zhX,zbB,zfI,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfI,zfJ,zdu,zkm] .lf) [9,zF,zas,zhX,zbB,zco,zfJ,zfS,zdu] .lf))))
def t439 : BT := .nd t440 [9,zF,zas,zhX,zbB,zcj,zfJ,zdu] t441
def t435 : BT := .nd t436 [9,zF,zas,zhX,zbB,zhA,zfJ,zdu,zkb] t439
def t444 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdr,zfJ] .lf) [9,zF,zas,zhX,zbB,zdr,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zdr,zfJ,zkb] .lf)) [9,zF,zas,zhX,zbB,zcp,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zcp,zfJ,zdu,zdF] .lf) [9,zF,zas,zhX,zbB,zez,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zez,zdu] .lf))) [9,zF,zas,zhX,zbB,zez,zdu,zeF] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfG,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zfH,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfJ,zfS,zdu] .lf)) [9,zF,zas,zhX,zbB,zfJ,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zfJ,zfJ,zdu,zdF] .lf))) [9,zF,zas,zhX,zbB,zfJ,zfJ,zdS] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfJ,ziT] .lf) [9,zF,zas,zhX,zbB,zfJ,zfK,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zgn,zdu] .lf)) [9,zF,zas,zhX,zbB,zfJ,zgO,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfL,zdu] .lf) [9,zF,zas,zhX,zbB,zfJ,zfM,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfN,zdu] .lf))) [9,zF,zas,zhX,zbB,zfJ,zjH,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zcs,zdu] .lf) [9,zF,zas,zhX,zbB,zfJ,zfS,zfS,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf)) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zdF] .lf))))
def t445 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zjK] .lf) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zdS] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgh] .lf)) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgl] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zeF] .lf) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,ziT] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zkb] .lf))) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zgD] .lf) [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zem] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zfS,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfS,ziT] .lf) [9,zF,zas,zhX,zbB,zfJ,zfT,zdu] .lf))) [9,zF,zas,zhX,zbB,zfJ,zct,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zct,zdu,zgh] .lf) [9,zF,zas,zhX,zbB,zfJ,zdt,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdt,zdu,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zcO] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zcO,zdu] .lf) [9,zF,zas,zhX,zbB,zfJ,zcO,zeF] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdq,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdu,zgU] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdu,zdF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdv] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdJ] .lf))))
def t443 : BT := .nd t444 [9,zF,zas,zhX,zbB,zfJ,zfS,zdu,zha] t445
def t447 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zfy] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdw] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zfV] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdx] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zdF] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zha] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zjK] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zdS] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zgh] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zeF] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,ziT] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zkb] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zgz] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zem] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zhc] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgU,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdA] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zdF] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zha] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zjK] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zdS] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zgh] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zdX] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zeF] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zjx] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,ziX] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zkb] .lf))))
def t448 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zem] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zer] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zha] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zeA] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdG] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zga] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zdL] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjI] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,zdS] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,zgh] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,zeF] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,ziT] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjK,zkm] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjN] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjQ] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zjL] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zcy] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdS] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdS,zjx] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdS,zkb] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zdS,zgz] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zdS,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgh,zeF] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgh,ziT] .lf))))
def t446 : BT := .nd t447 [9,zF,zas,zhX,zbB,zfJ,zdu,zdF,zgz] t448
def t442 : BT := .nd t443 [9,zF,zas,zhX,zbB,zfJ,zdu,zdY] t446
def t434 : BT := .nd t435 [9,zF,zas,zhX,zbB,zco,zfJ,zdu] t442
def t418 : BT := .nd t419 [9,zF,zas,zhX,zbB,zjk,zfJ,zfS] t434
def t386 : BT := .nd t387 [9,zF,zas,zaD,zhX,zfJ,zdu,zem] t418
def t454 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgh,zkm] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zhb] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjM] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zdX] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgl] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zeD] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zeE] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zeF] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zeF,zkb] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zeF,zgz] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zeF,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zeN] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgL] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zeG] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zeH] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgs] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zed] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,ziK] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjx,zem] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjx,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjz] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,ziT,zjW] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,ziT,zgz] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,ziT,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zjW] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,ziX] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjT] .lf))))
def t455 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjC] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zjZ] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zkb,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zkb,zem] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zkb,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zkc] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zki] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zcI] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgz,zem] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zgz,zkm] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgD] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zkf] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zkh] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zem] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zem,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zhc] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zer] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zeK] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zkk] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjE] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdu,zjp] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zjd] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zkn] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zko] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zkp] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zeu] .lf))))
def t453 : BT := .nd t454 [9,zF,zas,zhX,zbB,zfJ,zdu,zja] t455
def t457 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zgG] .lf) [9,zF,zas,zhX,zbB,zfJ,zdu,zks] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zhJ] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdu,zjU] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdu,zky] .lf) [9,zF,zas,zhX,zbB,zfJ,zdv] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdJ] .lf))) [9,zF,zas,zhX,zbB,zfJ,zdY] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zfy] .lf) [9,zF,zas,zhX,zbB,zfJ,zdw] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdx] .lf)) [9,zF,zas,zhX,zbB,zfJ,zgU,zdF] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zgU,zdS] .lf) [9,zF,zas,zhX,zbB,zfJ,zgU,ziT] .lf))) [9,zF,zas,zhX,zbB,zfJ,zgU,zem] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdA] .lf) [9,zF,zas,zhX,zbB,zfJ,zdF,zdS] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdF,ziT] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdF,zem] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdG] .lf) [9,zF,zas,zhX,zbB,zfJ,zdL] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zjK,zdS] .lf))) [9,zF,zas,zhX,zbB,zfJ,zjK,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS] .lf) [9,zF,zas,zhX,zbB,zfJ,zdS,zdS] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,zgh] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdS,zhb] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,zdX] .lf) [9,zF,zas,zhX,zbB,zfJ,zdS,zeF] .lf))))
def t458 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,ziT] .lf) [9,zF,zas,zhX,zbB,zfJ,zdS,zja] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,zkb] .lf)) [9,zF,zas,zhX,zbB,zfJ,zdS,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,zem] .lf) [9,zF,zas,zhX,zbB,zfJ,zdS,zkm] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zdS,zeu] .lf))) [9,zF,zas,zhX,zbB,zfJ,zgh,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zeF,ziT] .lf) [9,zF,zas,zhX,zbB,zfJ,zed] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,zjx,ziT] .lf)) [9,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,ziT,ziT] .lf) [9,zF,zas,zhX,zbB,zfJ,ziT,zjW] .lf))) [9,zF,zas,zhX,zbB,zfJ,ziT,ziX] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,ziT,zja] .lf) [9,zF,zas,zhX,zbB,zfJ,ziT,zkb] (.nd .lf [9,zF,zas,zhX,zbB,zfJ,ziT,zgz] .lf)) [9,zF,zas,zhX,zbB,zfJ,ziT,zem] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfJ,ziT,zjd] .lf) [9,zF,zas,zhX,zbB,zfJ,ziT,zkm] .lf)) [9,zF,zas,zhX,zbB,zfJ,zja] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfK,zdu] .lf) [9,zF,zas,zhX,zbB,zgn,zdu] (.nd .lf [9,zF,zas,zhX,zbB,zgO,zdu] .lf)) [9,zF,zas,zhX,zbB,zfL,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfM,zdu] .lf) [9,zF,zas,zhX,zbB,zfN,zdu] .lf))))
def t456 : BT := .nd t457 [9,zF,zas,zhX,zbB,zfJ,zdS,zjx] t458
def t452 : BT := .nd t453 [9,zF,zas,zhX,zbB,zfJ,zdu,zkq] t456
def t461 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zfS,zdu,zgh] .lf) [9,zF,zas,zhX,zbB,zfS,zdu,zjx] (.nd .lf [9,zF,zas,zhX,zbB,zfS,zdu,zgz] .lf)) [9,zF,zas,zhX,zbB,zfT,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zfV] .lf) [9,zF,zas,zhX,zbB,zdu,zgU,zgh] (.nd .lf [9,zF,zas,zhX,zbB,zdu,zgU,zjx] .lf))) [9,zF,zas,zhX,zbB,zdu,zgU,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zdF,zjx] .lf) [9,zF,zas,zhX,zbB,zdu,zga] (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjK,zjx] .lf)) [9,zF,zas,zhX,zbB,zdu,zdS,zjx] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zgh,zjx] .lf) [9,zF,zas,zhX,zbB,zdu,zgh,zgz] .lf))) [9,zF,zas,zhX,zbB,zdu,zeF,zjx] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zgs] .lf) [9,zF,zas,zhX,zbB,zdu,zjx] (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjx,zjx] .lf)) [9,zF,zas,zhX,zbB,zdu,zjx,zjz] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjx,ziT] .lf) [9,zF,zas,zhX,zbB,zdu,zjx,zjW] (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjx,zjC] .lf))) [9,zF,zas,zhX,zbB,zdu,zjx,zkb] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjx,zgz] .lf) [9,zF,zas,zhX,zbB,zdu,zjx,zem] (.nd .lf [9,zF,zas,zhX,zbB,zdu,zjx,zjE] .lf)) [9,zF,zas,zhX,zbB,zdu,zjx,zkm] (.nd (.nd .lf [9,zF,zas,zhX,zbB,zdS,zjx] .lf) [9,zF,zas,zhX,zbB,zjx,ziT] .lf))))
def t462 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbO,zfJ,zdu] .lf) [9,zF,zas,zhX,zdg,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zfj,zfJ,zdu] .lf)) [9,zF,zas,zhX,zbD,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbE,zfJ,zdu] .lf) [9,zF,zas,zhX,zbF,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zbK,ziz,zfJ,zdu] .lf))) [9,zF,zas,zhX,zbK,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zbK,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zbK,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zbK,zfJ,zdu,zem] .lf)) [9,zF,zas,zhX,zbL,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zbR,zfJ,zdu] .lf) [9,zF,zas,zhX,ziz,zcb,zfJ,zdu] .lf))) [9,zF,zas,zhX,ziz,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,ziz,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,ziz,zfJ,zdu,zem] (.nd .lf [9,zF,zas,zhX,zjk,zcb,zfJ] .lf)) [9,zF,zas,zhX,zjk,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zjk,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zjk,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zjk,zfJ,zdu,zem] .lf))) [9,zF,zas,zhX,zjk,zfJ,zjK] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zjk,zfJ,zgz] .lf) [9,zF,zas,zhX,zjk,zfJ,zem] (.nd .lf [9,zF,zas,zhX,zcb,zcb,zfJ,zdu] .lf)) [9,zF,zas,zhX,zcb,ziG,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zcb,zhA,zfJ,zdu] .lf) [9,zF,zas,zhX,zcb,zhA,zdu] .lf))))
def t460 : BT := .nd t461 [9,zF,zas,zhX,zbC,zfJ,zdu] t462
def t464 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zcb,zcn,zfJ,zdu] .lf) [9,zF,zas,zhX,zcb,zfJ,zfJ,zdu] (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zjH,zdu] .lf)) [9,zF,zas,zhX,zcb,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu] .lf) [9,zF,zas,zhX,zcb,zfJ,zdu,zdu] (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zgU] .lf))) [9,zF,zas,zhX,zcb,zfJ,zdu,zdF] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zcb,zfJ,zdu,zdS] (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zgh] .lf)) [9,zF,zas,zhX,zcb,zfJ,zdu,zeF] (.nd (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zjx] .lf) [9,zF,zas,zhX,zcb,zfJ,zdu,ziT] .lf))) [9,zF,zas,zhX,zcb,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zgz] .lf) [9,zF,zas,zhX,zcb,zfJ,zdu,zem] (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zkm] .lf)) [9,zF,zas,zhX,zcb,zfJ,zdu,zeu] (.nd (.nd .lf [9,zF,zas,zhX,zcb,zfJ,zdu,zgG] .lf) [9,zF,zas,zhX,zcb,zfJ,zdS] (.nd .lf [9,zF,zas,zhX,zcb,zfJ,ziT] .lf))) [9,zF,zas,zhX,zcb,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zhA,zfJ,zdu,zjK] .lf) [9,zF,zas,zhX,zhA,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zhA,zfJ,zdu,zem] .lf)) [9,zF,zas,zhX,zhA,zdu,zjK] (.nd (.nd .lf [9,zF,zas,zhX,zhA,zdu,zgz] .lf) [9,zF,zas,zhX,zhA,zdu,zem] .lf))))
def t465 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zcn,zfJ,zdu,zcI] .lf) [9,zF,zas,zhX,zcn,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zcn,zfJ,zdu,zem] .lf)) [9,zF,zas,zhX,zcC,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zcG,zfJ,zdu,zem] .lf) [9,zF,zas,zhX,zfG,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,zhX,zfJ,zfJ,zdu,zjK] .lf))) [9,zF,zas,zhX,zfJ,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zfJ,zdu,zem] .lf) [9,zF,zas,zhX,zfJ,zjH,zdu] (.nd .lf [9,zF,zas,zhX,zfJ,zfS,zdu,zjK] .lf)) [9,zF,zas,zhX,zfJ,zfS,zdu,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zfS,zdu,zem] .lf) [9,zF,zas,zhX,zfJ,zdq,zdu,zjK] .lf))) [9,zF,zas,zhX,zfJ,zdu,zdu,zjK] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zdu,zgz] .lf) [9,zF,zas,zhX,zfJ,zdu,zdu,zem] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgU,zjK] .lf)) [9,zF,zas,zhX,zfJ,zdu,zgU,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgU,zem] .lf) [9,zF,zas,zhX,zfJ,zdu,zgU,zhc] .lf)) [9,zF,zas,zhX,zfJ,zdu,zdF,zjK] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zdF,zgz] .lf) [9,zF,zas,zhX,zfJ,zdu,zdF,zem] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK] .lf)) [9,zF,zas,zhX,zfJ,zdu,zjK,zjK] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zjN] .lf) [9,zF,zas,zhX,zfJ,zdu,zjK,zjQ] .lf))))
def t463 : BT := .nd t464 [9,zF,zas,zhX,zcn,zfJ,zdu,zjK] t465
def t459 : BT := .nd t460 [9,zF,zas,zhX,zcb,zcj,zfJ,zdu] t463
def t451 : BT := .nd t452 [9,zF,zas,zhX,zbB,zfS,zdu,zgU] t459
def t469 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zdS] .lf) [9,zF,zas,zhX,zfJ,zdu,zjK,zgh] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zjM] .lf)) [9,zF,zas,zhX,zfJ,zdu,zjK,zeF] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zjx] .lf) [9,zF,zas,zhX,zfJ,zdu,zjK,ziT] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zjT] .lf))) [9,zF,zas,zhX,zfJ,zdu,zjK,zkb] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zgz] .lf) [9,zF,zas,zhX,zfJ,zdu,zjK,zem] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjK,zkm] .lf)) [9,zF,zas,zhX,zfJ,zdu,zjN] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjQ] .lf) [9,zF,zas,zhX,zfJ,zdu,zdS,zgz] .lf))) [9,zF,zas,zhX,zfJ,zdu,zdS,zem] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zdS,zeu] .lf) [9,zF,zas,zhX,zfJ,zdu,zgh,zgz] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgh,zem] .lf)) [9,zF,zas,zhX,zfJ,zdu,zgh,zgG] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjM] .lf) [9,zF,zas,zhX,zfJ,zdu,zeF,zgz] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zeF,zem] .lf))) [9,zF,zas,zhX,zfJ,zdu,zjx,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zjx,zem] .lf) [9,zF,zas,zhX,zfJ,zdu,ziT,zgz] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,ziT,zem] .lf)) [9,zF,zas,zhX,zfJ,zdu,zkb,zgz] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zkb,zem] .lf) [9,zF,zas,zhX,zfJ,zdu,zcI] .lf))))
def t470 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgz,zgz] .lf) [9,zF,zas,zhX,zfJ,zdu,zgz,zgD] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgz,zem] .lf)) [9,zF,zas,zhX,zfJ,zdu,zgz,zhc] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgz,zjE] .lf) [9,zF,zas,zhX,zfJ,zdu,zgz,zkm] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zgz,zgG] .lf))) [9,zF,zas,zhX,zfJ,zdu,zem] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zem,zem] .lf) [9,zF,zas,zhX,zfJ,zdu,zem,zhc] (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zem,zer] .lf)) [9,zF,zas,zhX,zfJ,zdu,zem,zjd] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zem,zkm] .lf) [9,zF,zas,zhX,zfJ,zdu,zem,zeu] .lf))) [9,zF,zas,zhX,zfJ,zdu,zhc] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zdu,zeu] .lf) [9,zF,zas,zhX,zfJ,zdu,zgG] (.nd .lf [9,zF,zas,zhX,zfJ,zdF,zem] .lf)) [9,zF,zas,zhX,zfJ,zjK,zdS] (.nd (.nd .lf [9,zF,zas,zhX,zfJ,zjK,ziT] .lf) [9,zF,zas,zhX,zfJ,zdS,zgz] (.nd .lf [9,zF,zas,zhX,zfJ,zdS,zem] .lf))) [9,zF,zas,zhX,zfJ,zdS,zeu] (.nd (.nd (.nd .lf [9,zF,zas,zhX,zfJ,ziT,zgz] .lf) [9,zF,zas,zhX,zfS,zdu,zgz] (.nd .lf [9,zF,zas,zhX,zdu,zjK,zjx] .lf)) [9,zF,zas,zhX,zdu,zjx,zem] (.nd (.nd .lf [9,zF,zas,zhY,zbB,zfJ,zdu] .lf) [9,zF,zas,zii,zbB,zfJ,zdu] .lf))))
def t468 : BT := .nd t469 [9,zF,zas,zhX,zfJ,zdu,zgz] t470
def t472 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,ziu,zbB,zfJ,zdu] .lf) [9,zF,zas,zhZ,zbB,zfJ,zdu] (.nd .lf [9,zF,zas,zia,zbB,zfJ,zdu] .lf)) [9,zF,zas,zib,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zic,zil,zbB,zfJ,zdu] .lf) [9,zF,zas,zic,zbB,ziz,zfJ,zdu] (.nd .lf [9,zF,zas,zic,zbB,zfJ,zdu,zeF] .lf))) [9,zF,zas,zic,zbB,zfJ,zdu,zjx] (.nd (.nd (.nd .lf [9,zF,zas,zic,zbB,zfJ,zdu,ziT] .lf) [9,zF,zas,zic,zbB,zfJ,ziT] (.nd .lf [9,zF,zas,zic,zbB,zdu,zjx] .lf)) [9,zF,zas,zid,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zie,zbB,zfJ,zdu] .lf) [9,zF,zas,zil,zil,zbB,zfJ,zdu] .lf))) [9,zF,zas,zil,zio,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zil,zbB,zbB,zfJ,zdu] .lf) [9,zF,zas,zil,zbB,zbK,zfJ,zdu] (.nd .lf [9,zF,zas,zil,zbB,ziz,zfJ,zdu] .lf)) [9,zF,zas,zil,zbB,zjk,zfJ] (.nd (.nd .lf [9,zF,zas,zil,zbB,zjk,zfJ,zdu] .lf) [9,zF,zas,zil,zbB,zcb,zfJ,zdu] (.nd .lf [9,zF,zas,zil,zbB,ziG,zfJ,zdu] .lf))) [9,zF,zas,zil,zbB,zhA,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zil,zbB,zhA,zdu] .lf) [9,zF,zas,zil,zbB,zcn,zfJ,zdu] (.nd .lf [9,zF,zas,zil,zbB,zfJ,zfJ,zdu] .lf)) [9,zF,zas,zil,zbB,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu] .lf) [9,zF,zas,zil,zbB,zfJ,zdu,zdu] .lf))))
def t473 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zdF] .lf) [9,zF,zas,zil,zbB,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zdS] .lf)) [9,zF,zas,zil,zbB,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zeD] .lf) [9,zF,zas,zil,zbB,zfJ,zdu,zeF] (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zjx] .lf))) [9,zF,zas,zil,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zja] .lf) [9,zF,zas,zil,zbB,zfJ,zdu,zjC] (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zkb] .lf)) [9,zF,zas,zil,zbB,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,zdu,zem] .lf) [9,zF,zas,zil,zbB,zfJ,zdu,zkm] .lf))) [9,zF,zas,zil,zbB,zfJ,zdS] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zil,zbB,zfJ,ziT] .lf) [9,zF,zas,zil,zbB,zfJ,zja] (.nd .lf [9,zF,zas,zil,zcb,zfJ,zdu] .lf)) [9,zF,zas,zil,zfJ,zdu,zjK] (.nd (.nd .lf [9,zF,zas,zil,zfJ,zdu,zgz] .lf) [9,zF,zas,zil,zfJ,zdu,zem] .lf)) [9,zF,zas,zbB,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zbB,zfJ,zdu,zeF] .lf) [9,zF,zas,zbB,zbB,zfJ,zdu,zjx] (.nd .lf [9,zF,zas,zbB,zbB,zfJ,zdu,ziT] .lf)) [9,zF,zas,zbB,zbF,zfJ,zdu] (.nd (.nd .lf [9,zF,zas,zbB,zbK,ziz,zfJ,zdu] .lf) [9,zF,zas,zbB,zbK,zfJ,zdu,zeF] .lf))))
def t471 : BT := .nd t472 [9,zF,zas,zil,zbB,zfJ,zdu,zgU] t473
def t467 : BT := .nd t468 [9,zF,zas,ziq,zbB,zfJ,zdu] t471
def t476 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zbK,zfJ,zdu,ziT] .lf) [9,zF,zas,zbB,ziz,ziz,zfJ,zdu] (.nd .lf [9,zF,zas,zbB,ziz,ziD,zfJ,zdu] .lf)) [9,zF,zas,zbB,ziz,zjk,zfJ] (.nd (.nd .lf [9,zF,zas,zbB,ziz,zjk,zfJ,zdu] .lf) [9,zF,zas,zbB,ziz,zcb,zfJ,zdu] (.nd .lf [9,zF,zas,zbB,ziz,ziG,zfJ,zdu] .lf))) [9,zF,zas,zbB,ziz,zhA,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zas,zbB,ziz,zhA,zdu] .lf) [9,zF,zas,zbB,ziz,zcn,zfJ,zdu] (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zfJ,zdu] .lf)) [9,zF,zas,zbB,ziz,zfJ,zfS,zdu] (.nd (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu] .lf) [9,zF,zas,zbB,ziz,zfJ,zdu,zdu] .lf))) [9,zF,zas,zbB,ziz,zfJ,zdu,zgU] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zdF] .lf) [9,zF,zas,zbB,ziz,zfJ,zdu,zeA] (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zjK] .lf)) [9,zF,zas,zbB,ziz,zfJ,zdu,zdS] (.nd (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zgh] .lf) [9,zF,zas,zbB,ziz,zfJ,zdu,zeF] (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zjx] .lf))) [9,zF,zas,zbB,ziz,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zkb] .lf) [9,zF,zas,zbB,ziz,zfJ,zdu,zgz] (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zem] .lf)) [9,zF,zas,zbB,ziz,zfJ,zdu,zjE] (.nd (.nd .lf [9,zF,zas,zbB,ziz,zfJ,zdu,zjd] .lf) [9,zF,zas,zbB,ziz,zfJ,zdu,zkm] .lf))))
def t477 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zjk,zfJ,zdu,zeF] .lf) [9,zF,zas,zbB,zjk,zfJ,zdu,zjx] (.nd .lf [9,zF,zas,zbB,zjk,zfJ,zdu,ziT] .lf)) [9,zF,zas,zbB,zjk,zfJ,zeF] (.nd (.nd .lf [9,zF,zas,zbB,zjk,zfJ,zjx] .lf) [9,zF,zas,zbB,zjk,zfJ,ziT] (.nd .lf [9,zF,zas,zbB,zcb,ziG,zfJ,zdu] .lf))) [9,zF,zas,zbB,zcb,zfJ,zdu,zeF] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zcb,zfJ,zdu,zjx] .lf) [9,zF,zas,zbB,zcb,zfJ,zdu,ziT] (.nd .lf [9,zF,zas,zbB,ziG,zfJ,zdu] .lf)) [9,zF,zas,zbB,zhA,zfJ,zdu,zeF] (.nd (.nd .lf [9,zF,zas,zbB,zhA,zfJ,zdu,zjx] .lf) [9,zF,zas,zbB,zhA,zfJ,zdu,ziT] .lf))) [9,zF,zas,zbB,zhA,zdu,zeF] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zhA,zdu,zjx] .lf) [9,zF,zas,zbB,zhA,zdu,ziT] (.nd .lf [9,zF,zas,zbB,zcn,zfJ,zdu,zeF] .lf)) [9,zF,zas,zbB,zcn,zfJ,zdu,ziK] (.nd (.nd .lf [9,zF,zas,zbB,zcn,zfJ,zdu,zjx] .lf) [9,zF,zas,zbB,zcn,zfJ,zdu,ziT] (.nd .lf [9,zF,zas,zbB,zdo,zfJ,zdu,zjx] .lf))) [9,zF,zas,zbB,zfq,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zez,zfJ,zdu,zeF] .lf) [9,zF,zas,zbB,zez,zdu,zeF] (.nd .lf [9,zF,zas,zbB,zfJ,zfJ,zdu,zeF] .lf)) [9,zF,zas,zbB,zfJ,zfJ,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zfJ,zdu,ziT] .lf) [9,zF,zas,zbB,zfJ,zfN,zdu] .lf))))
def t475 : BT := .nd t476 [9,zF,zas,zbB,ziz,zfJ,zdS] t477
def t479 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zfS,zdu,zjx] .lf) [9,zF,zas,zbB,zfJ,zfS,zdu,ziT] (.nd .lf [9,zF,zas,zbB,zfJ,zcO,zdu,zeF] .lf)) [9,zF,zas,zbB,zfJ,zcO,zeF] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zdu,zeF] .lf) [9,zF,zas,zbB,zfJ,zdu,zdu,zjx] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zdu,ziT] .lf))) [9,zF,zas,zbB,zfJ,zdu,zgU,zeF] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgU,zjx] .lf) [9,zF,zas,zbB,zfJ,zdu,zgU,ziT] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgU,zjW] .lf)) [9,zF,zas,zbB,zfJ,zdu,zdA] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zdF,zeF] .lf) [9,zF,zas,zbB,zfJ,zdu,zdF,zjx] .lf))) [9,zF,zas,zbB,zfJ,zdu,zdF,ziT] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeA] .lf) [9,zF,zas,zbB,zfJ,zdu,zjK,zeF] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjK,zjx] .lf)) [9,zF,zas,zbB,zfJ,zdu,zjK,ziT] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zdS,zeF] .lf) [9,zF,zas,zbB,zfJ,zdu,zdS,zjx] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zdS,ziT] .lf))) [9,zF,zas,zbB,zfJ,zdu,zdS,zja] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgh,zeF] .lf) [9,zF,zas,zbB,zfJ,zdu,zgh,zjx] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgh,ziT] .lf)) [9,zF,zas,zbB,zfJ,zdu,zgh,zjC] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeD] .lf) [9,zF,zas,zbB,zfJ,zdu,zeF] .lf))))
def t480 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zeN] .lf) [9,zF,zas,zbB,zfJ,zdu,zeF,zgL] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zeG] .lf)) [9,zF,zas,zbB,zfJ,zdu,zeF,zeH] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zjx] .lf) [9,zF,zas,zbB,zfJ,zdu,zeF,ziT] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zkb] .lf))) [9,zF,zas,zbB,zfJ,zdu,zeF,zgz] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zem] .lf) [9,zF,zas,zbB,zfJ,zdu,zeF,zeK] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeF,zkm] .lf)) [9,zF,zas,zbB,zfJ,zdu,zeN] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgL] .lf) [9,zF,zas,zbB,zfJ,zdu,zeH] .lf))) [9,zF,zas,zbB,zfJ,zdu,ziK] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjx] .lf) [9,zF,zas,zbB,zfJ,zdu,zjx,zjx] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjx,zjz] .lf)) [9,zF,zas,zbB,zfJ,zdu,zjx,ziT] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjx,zjW] .lf) [9,zF,zas,zbB,zfJ,zdu,zjx,zjC] .lf)) [9,zF,zas,zbB,zfJ,zdu,zjx,zkb] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjx,zgz] .lf) [9,zF,zas,zbB,zfJ,zdu,zjx,zem] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zjx,zjE] .lf)) [9,zF,zas,zbB,zfJ,zdu,zjx,zkm] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,ziT] .lf) [9,zF,zas,zbB,zfJ,zdu,ziT,ziT] .lf))))
def t478 : BT := .nd t479 [9,zF,zas,zbB,zfJ,zdu,zeF,zeF] t480
def t474 : BT := .nd t475 [9,zF,zas,zbB,zfJ,zfS,zdu,zeF] t478
def t466 : BT := .nd t467 [9,zF,zas,zbB,zbK,zfJ,zdu,zjx] t474
def t450 : BT := .nd t451 [9,zF,zas,zhX,zfJ,zdu,zjK,zjL] t466
def t485 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,ziT,ziX] .lf) [9,zF,zas,zbB,zfJ,zdu,ziT,zja] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,ziT,zkb] .lf)) [9,zF,zas,zbB,zfJ,zdu,ziT,zgz] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,ziT,zem] .lf) [9,zF,zas,zbB,zfJ,zdu,ziT,zjd] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,ziT,zkm] .lf))) [9,zF,zas,zbB,zfJ,zdu,zjW] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zja] .lf) [9,zF,zas,zbB,zfJ,zdu,zjC] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zgz,zjE] .lf)) [9,zF,zas,zbB,zfJ,zdu,zem,zjd] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zeK] .lf) [9,zF,zas,zbB,zfJ,zdu,zjE] .lf))) [9,zF,zas,zbB,zfJ,zdu,zjd] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zkm,zks] .lf) [9,zF,zas,zbB,zfJ,zdu,zkr] (.nd .lf [9,zF,zas,zbB,zfJ,zdu,zks] .lf)) [9,zF,zas,zbB,zfJ,zdA] (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdF,ziT] .lf) [9,zF,zas,zbB,zfJ,zdS,zeF] (.nd .lf [9,zF,zas,zbB,zfJ,zdS,zjx] .lf))) [9,zF,zas,zbB,zfJ,zdS,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zbB,zfJ,zdS,zja] .lf) [9,zF,zas,zbB,zfJ,zeF,ziT] (.nd .lf [9,zF,zas,zbB,zfN,zdu] .lf)) [9,zF,zas,zbB,zfS,zdu,zjx] (.nd (.nd .lf [9,zF,zas,zbB,zdu,zeF,zjx] .lf) [9,zF,zas,zbF,zfJ,zdu] .lf))))
def t486 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zas,ziz,zcb,zfJ,zdu] .lf) [9,zF,zas,ziz,zfJ,zdu,zjK] (.nd .lf [9,zF,zas,ziz,zfJ,zdu,zgz] .lf)) [9,zF,zas,ziz,zfJ,zdu,zem] (.nd (.nd .lf [9,zF,zas,zcb,ziG,zfJ,zdu] .lf) [9,zF,zas,zcb,zfJ,zdu,zeF] (.nd .lf [9,zF,zas,zcb,zfJ,zdu,zjx] .lf))) [9,zF,zas,zcb,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [9,zF,zas,zfJ,zdu,zjK,zeF] .lf) [9,zF,zas,zfJ,zdu,zjK,zjx] (.nd .lf [9,zF,zas,zfJ,zdu,zjK,ziT] .lf)) [9,zF,zas,zfJ,zdu,zeF,zgz] (.nd (.nd .lf [9,zF,zas,zfJ,zdu,zeF,zem] .lf) [9,zF,zas,zfJ,zdu,zjx,zgz] .lf))) [9,zF,zas,zfJ,zdu,zjx,zem] (.nd (.nd (.nd (.nd .lf [9,zF,zas,zfJ,zdu,ziT,zgz] .lf) [9,zF,zas,zfJ,zdu,ziT,zem] (.nd .lf [9,zF,zas,zfJ,zdu,zgz,zjE] .lf)) [9,zF,zas,zfJ,zdu,zem,zjd] (.nd (.nd .lf [9,zF,zaL,zhX,zbB,zfJ,zdu] .lf) [9,zF,zaT,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zcY,zhX,zbB,zfJ,zdu] .lf))) [9,zF,zeY,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zat,zhX,zbB,zfJ,zdu] .lf) [9,zF,zau,zhX,zbB,zfJ,zdu] (.nd .lf [9,zF,zav,zhX,zbB,zfJ,zdu] .lf)) [9,zF,zay,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zaD,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zF,zaD,zaY,zhX,zbB,zfJ,zdu] .lf))))
def t484 : BT := .nd t485 [9,zF,zas,zbK,ziz,zfJ,zdu] t486
def t488 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zaD,zhX,zic,zbB,zfJ,zdu] .lf) [9,zF,zaD,zhX,zil,zbB,zfJ,zdu] (.nd .lf [9,zF,zaD,zhX,zio,zbB,zfJ,zdu] .lf)) [9,zF,zaD,zhX,zbB,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zF,zaD,zhX,zbB,ziz,zfJ,zdu] (.nd .lf [9,zF,zaD,zhX,zbB,zjk,zfJ] .lf))) [9,zF,zaD,zhX,zbB,zjk,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zF,zaD,zhX,zbB,zhA,zfJ,zdu] (.nd .lf [9,zF,zaD,zhX,zbB,zhA,zdu] .lf)) [9,zF,zaD,zhX,zbB,zcj,zfJ,zdu] (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zcn,zfJ,zdu] .lf) [9,zF,zaD,zhX,zbB,zfJ,zfJ,zdu] .lf))) [9,zF,zaD,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [9,zF,zaD,zhX,zbB,zfJ,zdu,zdu] (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zgU] .lf)) [9,zF,zaD,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zjK] .lf) [9,zF,zaD,zhX,zbB,zfJ,zdu,zdS] (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zgh] .lf))) [9,zF,zaD,zhX,zbB,zfJ,zdu,zdX] (.nd (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zgl] .lf) [9,zF,zaD,zhX,zbB,zfJ,zdu,zeF] (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zjx] .lf)) [9,zF,zaD,zhX,zbB,zfJ,zdu,ziT] (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zjZ] .lf) [9,zF,zaD,zhX,zbB,zfJ,zdu,zkb] .lf))))
def t489 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,zdu,zem] .lf) [9,zF,zaD,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zF,zaD,zhX,zbB,zfJ,ziT] .lf)) [9,zF,zaD,zhX,zbB,zdu,zjx] (.nd (.nd .lf [9,zF,zaD,zhX,zfJ,zdu,zjK] .lf) [9,zF,zaD,zhX,zfJ,zdu,zgz] (.nd .lf [9,zF,zaD,zhX,zfJ,zdu,zem] .lf))) [9,zF,zaD,zbB,ziz,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zaD,zbB,zfJ,zdu,zeF] .lf) [9,zF,zaD,zbB,zfJ,zdu,zjx] (.nd .lf [9,zF,zaD,zbB,zfJ,zdu,ziT] .lf)) [9,zF,zaY,zhX,zbf,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zaY,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zF,zaY,zhX,zbB,zfJ,zdu,zgh] .lf))) [9,zF,zaY,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zhV,zhX,zbB,zfJ,zdu,zkb] .lf) [9,zF,zhV,zbB,zfJ,zdu,zkb] (.nd .lf [9,zF,zbd,zhX,zbB,zcb,zfJ,zdu] .lf)) [9,zF,zhX,zhX,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zhX,zhX,zbB,zfJ,zdu,zgh] .lf) [9,zF,zhX,zhX,zbB,zfJ,zdu,zkb] .lf)) [9,zF,zhX,zic,zbB,zcb,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zhX,zic,zbB,zfJ,zdu,zgh] .lf) [9,zF,zhX,zic,zbB,zfJ,zdu,zkb] (.nd .lf [9,zF,zhX,zbf,zbB,zfJ,zdu] .lf)) [9,zF,zhX,zil,zbB,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zhX,zil,zbB,zfJ,zdu,zdS] .lf) [9,zF,zhX,zil,zbB,zfJ,zdu,zgh] .lf))))
def t487 : BT := .nd t488 [9,zF,zaD,zhX,zbB,zfJ,zdu,zgz] t489
def t483 : BT := .nd t484 [9,zF,zaD,zhX,zhX,zbB,zfJ,zdu] t487
def t492 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zil,zcb,zfJ,zdu] .lf) [9,zF,zhX,zbx,zbB,zfJ,zdu,zkb] (.nd .lf [9,zF,zhX,zbx,zfJ,zdu,zkb] .lf)) [9,zF,zhX,zhw,zbB,zfJ,zdu] (.nd (.nd .lf [9,zF,zhX,zhw,zbB,zfJ,zdu,zgh] .lf) [9,zF,zhX,zbB,zbB,zcb,zfJ,zdu] (.nd .lf [9,zF,zhX,zbB,zbB,zfJ,zdu,zgh] .lf))) [9,zF,zhX,zbB,zbB,zfJ,zdu,zkb] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zbK,zcb,zfJ,zdu] .lf) [9,zF,zhX,zbB,zbK,zcj,zfJ,zdu] (.nd .lf [9,zF,zhX,zbB,zbK,zfJ,zdu,zgh] .lf)) [9,zF,zhX,zbB,zbK,zfJ,zdu,zkb] (.nd (.nd .lf [9,zF,zhX,zbB,ziz,zcb,zfJ,zdu] .lf) [9,zF,zhX,zbB,ziz,zfJ,zdu,zgh] .lf))) [9,zF,zhX,zbB,ziz,zfJ,zdu,zkb] (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zjk,zcb,zfJ] .lf) [9,zF,zhX,zbB,zjk,zcb,zfJ,zdu] (.nd .lf [9,zF,zhX,zbB,zjk,zfJ,zdu,zgh] .lf)) [9,zF,zhX,zbB,zjk,zfJ,zdu,zkb] (.nd (.nd .lf [9,zF,zhX,zbB,zjk,zfJ,zgh] .lf) [9,zF,zhX,zbB,zjk,zfJ,zkb] (.nd .lf [9,zF,zhX,zbB,zcb,zcb,zfJ,zdu] .lf))) [9,zF,zhX,zbB,zcb,ziG,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zhA,zfJ,zdu] .lf) [9,zF,zhX,zbB,zcb,zhA,zdu] (.nd .lf [9,zF,zhX,zbB,zcb,zcj,zfJ,zdu] .lf)) [9,zF,zhX,zbB,zcb,zcn,zfJ,zdu] (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zfJ,zdu] .lf) [9,zF,zhX,zbB,zcb,zfJ,zjH,zdu] .lf))))
def t493 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu] .lf) [9,zF,zhX,zbB,zcb,zfJ,zdu,zdu] (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zgU] .lf)) [9,zF,zhX,zbB,zcb,zfJ,zdu,zdF] (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zjK] .lf) [9,zF,zhX,zbB,zcb,zfJ,zdu,zdS] (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zgh] .lf))) [9,zF,zhX,zbB,zcb,zfJ,zdu,zeF] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zjx] .lf) [9,zF,zhX,zbB,zcb,zfJ,zdu,ziT] (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zkb] .lf)) [9,zF,zhX,zbB,zcb,zfJ,zdu,zgz] (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zem] .lf) [9,zF,zhX,zbB,zcb,zfJ,zdu,zkm] .lf))) [9,zF,zhX,zbB,zcb,zfJ,zdu,zeu] (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zcb,zfJ,zdu,zgG] .lf) [9,zF,zhX,zbB,zcb,zfJ,ziT] (.nd .lf [9,zF,zhX,zbB,zcb,zdu,zjx] .lf)) [9,zF,zhX,zbB,zhA,zfJ,zdu,zgh] (.nd (.nd .lf [9,zF,zhX,zbB,zhA,zfJ,zdu,zkb] .lf) [9,zF,zhX,zbB,zhA,zdu,zgh] (.nd .lf [9,zF,zhX,zbB,zhA,zdu,zkb] .lf))) [9,zF,zhX,zbB,zcj,zfJ,zdu] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zcn,zfJ,zdu,zcy] .lf) [9,zF,zhX,zbB,zcn,zfJ,zdu,zgh] (.nd .lf [9,zF,zhX,zbB,zcn,zfJ,zdu,zkb] .lf)) [9,zF,zhX,zbB,zdr,zfJ,zdu,zkb] (.nd (.nd .lf [9,zF,zhX,zbB,zdr,zfJ,zkb] .lf) [9,zF,zhX,zbB,zfH,zfJ,zdu,zkb] .lf))))
def t491 : BT := .nd t492 [9,zF,zhX,zbB,zcb,zfJ,zfS,zdu] t493
def t495 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zfJ,zdu,zkb] .lf) [9,zF,zhX,zbB,zfJ,zjH,zdu] (.nd .lf [9,zF,zhX,zbB,zfJ,zfS,zdu,zgh] .lf)) [9,zF,zhX,zbB,zfJ,zfS,zdu,zgl] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zfS,zdu,zkb] .lf) [9,zF,zhX,zbB,zfJ,zct,zdu,zgh] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zdu,zgh] .lf))) [9,zF,zhX,zbB,zfJ,zdu,zdu,zkb] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgU,zgh] .lf) [9,zF,zhX,zbB,zfJ,zdu,zgU,zkb] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zdF,zgh] .lf)) [9,zF,zhX,zbB,zfJ,zdu,zdF,zkb] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zjK,zgh] .lf) [9,zF,zhX,zbB,zfJ,zdu,zjK,zkb] .lf))) [9,zF,zhX,zbB,zfJ,zdu,zcy] (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zdS,zgh] .lf) [9,zF,zhX,zbB,zfJ,zdu,zdS,zkb] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [9,zF,zhX,zbB,zfJ,zdu,zgh,zgh] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh,zhb] .lf) [9,zF,zhX,zbB,zfJ,zdu,zgh,zgl] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh,zeF] .lf))) [9,zF,zhX,zbB,zfJ,zdu,zgh,zjx] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh,ziT] .lf) [9,zF,zhX,zbB,zfJ,zdu,zgh,zjC] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh,zkb] .lf)) [9,zF,zhX,zbB,zfJ,zdu,zgh,zgz] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgh,zem] .lf) [9,zF,zhX,zbB,zfJ,zdu,zgh,zkm] .lf))))
def t496 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgl] .lf) [9,zF,zhX,zbB,zfJ,zdu,zeF,zkb] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zjx,zkb] .lf)) [9,zF,zhX,zbB,zfJ,zdu,ziT,zkb] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zjZ] .lf) [9,zF,zhX,zbB,zfJ,zdu,zkb] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zkb,zkb] .lf))) [9,zF,zhX,zbB,zfJ,zdu,zkb,zkc] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zkb,zki] .lf) [9,zF,zhX,zbB,zfJ,zdu,zkb,zgz] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zkb,zkf] .lf)) [9,zF,zhX,zbB,zfJ,zdu,zkb,zkh] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zkb,zem] .lf) [9,zF,zhX,zbB,zfJ,zdu,zkb,zkk] .lf))) [9,zF,zhX,zbB,zfJ,zdu,zkb,zkm] (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zkc] .lf) [9,zF,zhX,zbB,zfJ,zdu,zki] (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgz,zgG] .lf)) [9,zF,zhX,zbB,zfJ,zdu,zkf] (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,zdu,zgG] .lf) [9,zF,zhX,zbB,zfJ,zdS,zkb] .lf)) [9,zF,zhX,zbB,zfJ,zgh,ziT] (.nd (.nd (.nd .lf [9,zF,zhX,zbB,zfJ,ziT,zkb] .lf) [9,zF,zhX,zbB,zdu,zgU,zgh] (.nd .lf [9,zF,zhX,zbB,zdu,zjx,zkb] .lf)) [9,zF,zhX,ziz,zcb,zfJ,zdu] (.nd (.nd .lf [9,zF,zhX,zcb,zfJ,zdu,zjK] .lf) [9,zF,zhX,zcb,zfJ,zdu,zgh] .lf))))
def t494 : BT := .nd t495 [9,zF,zhX,zbB,zfJ,zdu,zgh,zgG] t496
def t490 : BT := .nd t491 [9,zF,zhX,zbB,zfJ,zfJ,zdu,zgh] t494
def t482 : BT := .nd t483 [9,zF,zhX,zil,zbB,zfJ,zdu,zkb] t490
def t500 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zF,zhX,zcb,zfJ,zdu,zgz] .lf) [9,zF,zhX,zfJ,zdu,zjK,zgh] (.nd .lf [9,zF,zhX,zfJ,zdu,zjK,zkb] .lf)) [9,zF,zhX,zfJ,zdu,zgh,zgz] (.nd (.nd .lf [9,zF,zhX,zfJ,zdu,zgh,zem] .lf) [9,zF,zhX,zfJ,zdu,zgh,zgG] (.nd .lf [9,zF,zhX,zfJ,zdu,zkb,zgz] .lf))) [9,zF,zhX,zfJ,zdu,zkb,zem] (.nd (.nd (.nd .lf [9,zF,zhX,zfJ,zdu,zgz,zgG] .lf) [9,zF,zil,zbB,zcb,zfJ,zdu] (.nd .lf [9,zF,zil,zbB,zfJ,zdu,zgh] .lf)) [9,zF,zil,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [9,zF,zil,zcb,zfJ,zdu] .lf) [9,zF,zbB,ziz,zcb,zfJ,zdu] .lf))) [9,zF,zbB,ziz,zfJ,zdu,zgh] (.nd (.nd (.nd (.nd .lf [9,zF,zbB,ziz,zfJ,zdu,zkb] .lf) [9,zF,zbB,zcb,ziG,zfJ,zdu] (.nd .lf [9,zF,zbB,zcb,zfJ,zdu,zeF] .lf)) [9,zF,zbB,zcb,zfJ,zdu,zjx] (.nd (.nd .lf [9,zF,zbB,zcb,zfJ,zdu,ziT] .lf) [9,zF,zbB,zfJ,zdu,zgh,zeF] (.nd .lf [9,zF,zbB,zfJ,zdu,zgh,zjx] .lf))) [9,zF,zbB,zfJ,zdu,zgh,ziT] (.nd (.nd (.nd .lf [9,zF,zbB,zfJ,zdu,zgh,zjC] .lf) [9,zF,zbB,zfJ,zdu,zeF,zkb] (.nd .lf [9,zF,zbB,zfJ,zdu,zjx,zkb] .lf)) [9,zF,zbB,zfJ,zdu,ziT,zkb] (.nd (.nd .lf [9,zF,ziz,zcb,zfJ,zdu] .lf) [9,zS,zas,zhX,zbB,zfJ,zdu] .lf))))
def t501 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zaP,zas,zhX,zbB,zfJ,zdu] .lf) [9,zcU,zas,zhX,zbB,zfJ,zdu] (.nd .lf [9,zeT,zas,zhX,zbB,zfJ,zdu] .lf)) [9,zG,zJ,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zG,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [9,zG,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zH,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zJ,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [9,zK,zN,zas,zhX,zbB,zfJ,zdu] .lf) [9,zK,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [9,zK,zas,zhX,zbB,zfJ,zdu,zkm] .lf)) [9,zN,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [9,zW,zZ,zas,zhX,zbB,zfJ,zdu] .lf) [9,zW,zas,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zW,zas,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd (.nd .lf [9,zZ,zas,zhX,zbB,zfJ,zdu] .lf) [9,zar,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zar,zhX,zbB,zfJ,zdu,zkm] .lf)) [9,zas,zas,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zas,zas,zhX,zbB,zfJ,zdu,zkm] .lf) [9,zas,zaD,zhX,zic,zbB,zfJ,zdu] (.nd .lf [9,zas,zaD,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zas,zaD,zhX,zbB,zfJ,zfS,zdu] (.nd (.nd (.nd .lf [9,zas,zaD,zhX,zbB,zfJ,zdu,zdF] .lf) [9,zas,zaD,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zas,zaY,zbb,zhX,zbB,zfJ,zdu] .lf)) [9,zas,zaY,zhX,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zas,zaY,zhX,zbB,zfJ,zdu,zkm] .lf) [9,zas,zba,zhX,zbB,zbK,zfJ,zdu] .lf))))
def t499 : BT := .nd t500 [9,zaI,zas,zhX,zbB,zfJ,zdu] t501
def t503 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zas,zbb,zhX,zbB,zfJ,zdu] .lf) [9,zas,zhW,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [9,zas,zhX,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zas,zhX,zhX,zbB,zfJ,zdu,zkm] (.nd (.nd .lf [9,zas,zhX,zic,zbB,zbK,zfJ,zdu] .lf) [9,zas,zhX,zic,zbB,zfJ,zfS,zdu] (.nd .lf [9,zas,zhX,zic,zbB,zfJ,zdu,zdF] .lf))) [9,zas,zhX,zic,zbB,zfJ,zdu,zkm] (.nd (.nd (.nd .lf [9,zas,zhX,zil,zbB,zbK,zfJ,zdu] .lf) [9,zas,zhX,zil,zbB,zfJ,zdu,zkm] (.nd .lf [9,zas,zhX,zbA,zbB,zfJ,zdu,zkm] .lf)) [9,zas,zhX,zbB,zbB,zbK,zfJ,zdu] (.nd (.nd .lf [9,zas,zhX,zbB,zbB,zfJ,zdu,zkm] .lf) [9,zas,zhX,zbB,zbK,zbK,zfJ,zdu] .lf))) [9,zas,zhX,zbB,zbK,ziz,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zbK,ziD,zfJ,zdu] .lf) [9,zas,zhX,zbB,zbK,zjk,zfJ] (.nd .lf [9,zas,zhX,zbB,zbK,zjk,zfJ,zdu] .lf)) [9,zas,zhX,zbB,zbK,zcb,zfJ,zdu] (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zhA,zfJ,zdu] .lf) [9,zas,zhX,zbB,zbK,zhA,zdu] (.nd .lf [9,zas,zhX,zbB,zbK,zcj,zfJ,zdu] .lf))) [9,zas,zhX,zbB,zbK,zcn,zfJ,zdu] (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zfJ,zdu] .lf) [9,zas,zhX,zbB,zbK,zfJ,zfS,zdu] (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu] .lf)) [9,zas,zhX,zbB,zbK,zfJ,zdu,zdu] (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zgU] .lf) [9,zas,zhX,zbB,zbK,zfJ,zdu,zdF] .lf))))
def t504 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zjK] .lf) [9,zas,zhX,zbB,zbK,zfJ,zdu,zdS] (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zgh] .lf)) [9,zas,zhX,zbB,zbK,zfJ,zdu,zeF] (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zjx] .lf) [9,zas,zhX,zbB,zbK,zfJ,zdu,ziT] (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zkb] .lf))) [9,zas,zhX,zbB,zbK,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zgD] .lf) [9,zas,zhX,zbB,zbK,zfJ,zdu,zem] (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdu,zer] .lf)) [9,zas,zhX,zbB,zbK,zfJ,zdu,zkm] (.nd (.nd .lf [9,zas,zhX,zbB,zbK,zfJ,zdS] .lf) [9,zas,zhX,zbB,zbK,zfJ,ziT] .lf))) [9,zas,zhX,zbB,zbK,zdu,zjx] (.nd (.nd (.nd (.nd .lf [9,zas,zhX,zbB,ziz,zfJ,zdu,zkm] .lf) [9,zas,zhX,zbB,zjk,zfJ,zdu,zkm] (.nd .lf [9,zas,zhX,zbB,zjk,zfJ,zkm] .lf)) [9,zas,zhX,zbB,zcb,zfJ,zdu,zkm] (.nd (.nd .lf [9,zas,zhX,zbB,zhA,zfJ,zdu,zkm] .lf) [9,zas,zhX,zbB,zhA,zdu,zkm] .lf)) [9,zas,zhX,zbB,zcn,zfJ,zcs,zdu] (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zcn,zfJ,zdu,zkm] .lf) [9,zas,zhX,zbB,zfI,zfJ,zdu,zkm] (.nd .lf [9,zas,zhX,zbB,zfJ,zfJ,zdu,zkm] .lf)) [9,zas,zhX,zbB,zfJ,zcs,zdu] (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zfS,zdu,zdF] .lf) [9,zas,zhX,zbB,zfJ,zfS,zdu,zkm] .lf))))
def t502 : BT := .nd t503 [9,zas,zhX,zbB,zbK,zfJ,zdu,zjI] t504
def t498 : BT := .nd t499 [9,zas,zba,zbB,zbK,zfJ,zdu] t502
def t507 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zdu,zkm] .lf) [9,zas,zhX,zbB,zfJ,zdu,zgU,zkm] (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zdF,zkm] .lf)) [9,zas,zhX,zbB,zfJ,zdu,zjI] (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zjK,zkm] .lf) [9,zas,zhX,zbB,zfJ,zdu,zdS,zkm] (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zgh,zkm] .lf))) [9,zas,zhX,zbB,zfJ,zdu,zeF,zkm] (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zjx,zkm] .lf) [9,zas,zhX,zbB,zfJ,zdu,ziT,zkm] (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zkb,zkm] .lf)) [9,zas,zhX,zbB,zfJ,zdu,zgz,zkm] (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zem,zkm] .lf) [9,zas,zhX,zbB,zfJ,zdu,zkm] .lf))) [9,zas,zhX,zbB,zfJ,zdu,zkm,zkm] (.nd (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zkm,zkn] .lf) [9,zas,zhX,zbB,zfJ,zdu,zkm,zko] (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zkm,zkp] .lf)) [9,zas,zhX,zbB,zfJ,zdu,zkm,zkq] (.nd (.nd .lf [9,zas,zhX,zbB,zfJ,zdu,zkm,zks] .lf) [9,zas,zhX,zbB,zfJ,zdu,zko] (.nd .lf [9,zas,zhX,zbB,zfJ,zdS,zkm] .lf))) [9,zas,zhX,zbB,zfJ,ziT,zkm] (.nd (.nd (.nd .lf [9,zas,zhX,zbB,zdu,zjx,zkm] .lf) [9,zas,zhX,zbK,ziz,zfJ,zdu] (.nd .lf [9,zas,zhX,zbK,zfJ,zdu,zjK] .lf)) [9,zas,zhX,zcb,zfJ,zdu,zkm] (.nd (.nd .lf [9,zas,zhX,zfJ,zdu,zjK,zkm] .lf) [9,zas,zhX,zfJ,zdu,zgz,zkm] .lf))))
def t508 : BT := (.nd (.nd (.nd (.nd (.nd .lf [9,zas,zil,zbB,zbK,zfJ,zdu] .lf) [9,zas,zil,zbB,zfJ,zdu,zkm] (.nd .lf [9,zas,zbB,zbK,ziz,zfJ,zdu] .lf)) [9,zas,zbB,zbK,zfJ,zdu,zeF] (.nd (.nd .lf [9,zas,zbB,zbK,zfJ,zdu,zjx] .lf) [9,zas,zbB,zbK,zfJ,zdu,ziT] (.nd .lf [9,zas,zbB,ziz,zfJ,zdu,zkm] .lf))) [9,zas,zbB,zfJ,zdu,zeF,zkm] (.nd (.nd (.nd .lf [9,zas,zbB,zfJ,zdu,zjx,zkm] .lf) [9,zas,zbB,zfJ,zdu,ziT,zkm] (.nd .lf [9,zas,zbB,zfJ,zdu,zkm,zks] .lf)) [9,zas,zbK,ziz,zfJ,zdu] (.nd (.nd .lf [9,zaD,zhX,zic,zbB,zfJ,zdu] .lf) [9,zaD,zhX,zbB,zbK,zfJ,zdu] .lf))) [9,zaD,zhX,zbB,zfJ,zdu,zdF] (.nd (.nd (.nd (.nd .lf [9,zaD,zhX,zbB,zfJ,zdu,zkm] .lf) [9,zhX,zbB,zbK,zcb,zfJ,zdu] (.nd .lf [9,zhX,zbB,zbK,zcj,zfJ,zdu] .lf)) [9,zhX,zbB,zbK,zfJ,zdu,zgh] (.nd (.nd .lf [9,zhX,zbB,zbK,zfJ,zdu,zkb] .lf) [9,zhX,zbB,zcb,zfJ,zdu,zkm] .lf)) [9,zhX,zbB,zfJ,zdu,zgh,zkm] (.nd (.nd (.nd .lf [9,zhX,zbB,zfJ,zdu,zkb,zkm] .lf) [10,zb,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [10,zP,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [10,zaF,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [10,zaM,zF,zas,zhX,zbB,zfJ,zdu] .lf) [10,zcR,zF,zas,zhX,zbB,zfJ,zdu] .lf))))
def t506 : BT := .nd t507 [9,zas,zhX,zfJ,zdu,zem,zkm] t508
def t510 : BT := (.nd (.nd (.nd (.nd (.nd .lf [10,zc,zF,zas,zhX,zbB,zfJ,zdu] .lf) [10,ze,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [10,zh,zF,zas,zhX,zbB,zfJ,zdu] .lf)) [10,zo,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [10,zo,zF,zas,zbB,zfJ,zdu] .lf) [10,zF,zF,zas,zhX,zbB,zfJ,zdu] (.nd .lf [10,zF,zG,zas,zhX,zbB,zfJ,zdu] .lf))) [10,zF,zK,zas,zhX,zbB,zfJ,zdu] (.nd (.nd (.nd .lf [10,zF,zW,zas,zhX,zbB,zfJ,zdu] .lf) [10,zF,zas,zas,zhX,zbB,zfJ,zdu] (.nd .lf [10,zF,zas,zaD,zhX,zbB,zfJ,zdu] .lf)) [10,zF,zas,zaY,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [10,zF,zas,zhX,zhX,zbB,zfJ,zdu] .lf) [10,zF,zas,zhX,zic,zbB,zfJ,zdu] .lf))) [10,zF,zas,zhX,zil,zbB,zfJ,zdu] (.nd (.nd (.nd (.nd .lf [10,zF,zas,zhX,zbB,zbB,zfJ,zdu] .lf) [10,zF,zas,zhX,zbB,zbK,zfJ,zdu] (.nd .lf [10,zF,zas,zhX,zbB,ziz,zfJ,zdu] .lf)) [10,zF,zas,zhX,zbB,zjk,zfJ] (.nd (.nd .lf [10,zF,zas,zhX,zbB,zjk,zfJ,zdu] .lf) [10,zF,zas,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [10,zF,zas,zhX,zbB,zhA,zfJ,zdu] .lf))) [10,zF,zas,zhX,zbB,zhA,zdu] (.nd (.nd (.nd .lf [10,zF,zas,zhX,zbB,zcn,zfJ,zdu] .lf) [10,zF,zas,zhX,zbB,zfJ,zfJ,zdu] (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zfS,zdu] .lf)) [10,zF,zas,zhX,zbB,zfJ,zdu] (.nd (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zdu] .lf) [10,zF,zas,zhX,zbB,zfJ,zdu,zgU] .lf))))
def t511 : BT := (.nd (.nd (.nd (.nd (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zjK] .lf) [10,zF,zas,zhX,zbB,zfJ,zdu,zdS] (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zgh] .lf)) [10,zF,zas,zhX,zbB,zfJ,zdu,zeF] (.nd (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zjx] .lf) [10,zF,zas,zhX,zbB,zfJ,zdu,ziT] (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zkb] .lf))) [10,zF,zas,zhX,zbB,zfJ,zdu,zgz] (.nd (.nd (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdu,zem] .lf) [10,zF,zas,zhX,zbB,zfJ,zdu,zkm] (.nd .lf [10,zF,zas,zhX,zbB,zfJ,zdS] .lf)) [10,zF,zas,zhX,zbB,zfJ,ziT] (.nd (.nd .lf [10,zF,zas,zhX,zbB,zdu,zjx] .lf) [10,zF,zas,zhX,zcb,zfJ,zdu] .lf))) [10,zF,zas,zhX,zfJ,zdu,zjK] (.nd (.nd (.nd (.nd .lf [10,zF,zas,zhX,zfJ,zdu,zgz] .lf) [10,zF,zas,zhX,zfJ,zdu,zem] (.nd .lf [10,zF,zas,zil,zbB,zfJ,zdu] .lf)) [10,zF,zas,zbB,ziz,zfJ,zdu] (.nd (.nd .lf [10,zF,zas,zbB,zfJ,zdu,zeF] .lf) [10,zF,zas,zbB,zfJ,zdu,zjx] .lf)) [10,zF,zas,zbB,zfJ,zdu,ziT] (.nd (.nd (.nd .lf [10,zF,zaD,zhX,zbB,zfJ,zdu] .lf) [10,zF,zhX,zbB,zcb,zfJ,zdu] (.nd .lf [10,zF,zhX,zbB,zfJ,zdu,zgh] .lf)) [10,zF,zhX,zbB,zfJ,zdu,zkb] (.nd (.nd .lf [10,zas,zhX,zbB,zbK,zfJ,zdu] .lf) [10,zas,zhX,zbB,zfJ,zdu,zkm] .lf))))
def t509 : BT := .nd t510 [10,zF,zas,zhX,zbB,zfJ,zdu,zdF] t511
def t505 : BT := .nd t506 [10,zeQ,zF,zas,zhX,zbB,zfJ,zdu] t509
def t497 : BT := .nd t498 [9,zas,zhX,zbB,zfJ,zdt,zdu,zkm] t505
def t481 : BT := .nd t482 [9,zF,zhX,zcb,zfJ,zdu,zkb] t497
def t449 : BT := .nd t450 [9,zF,zas,zbB,zfJ,zdu,ziT,zjW] t481
def t385 : BT := .nd t386 [9,zF,zas,zhX,zbB,zfJ,zdu,zgh,zem] t449
def t257 : BT := .nd t258 [9,ze,ze,zF,zas,zhX,zbB,zfJ,zdu] t385
def t1 : BT := .nd t2 [8,zF,zas,zfd,zbB,zfJ,ziT] t257
def forest : BT := t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht9 : Good forest t9 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht10 : Good forest t10 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht8 : Good forest t8 := good_node ht9 ht10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht12 : Good forest t12 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht13 : Good forest t13 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht11 : Good forest t11 := good_node ht12 ht13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht7 : Good forest t7 := good_node ht8 ht11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht16 : Good forest t16 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht17 : Good forest t17 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht15 : Good forest t15 := good_node ht16 ht17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht19 : Good forest t19 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht20 : Good forest t20 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht18 : Good forest t18 := good_node ht19 ht20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht14 : Good forest t14 := good_node ht15 ht18 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht6 : Good forest t6 := good_node ht7 ht14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht24 : Good forest t24 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht25 : Good forest t25 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht23 : Good forest t23 := good_node ht24 ht25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht27 : Good forest t27 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht28 : Good forest t28 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht26 : Good forest t26 := good_node ht27 ht28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht22 : Good forest t22 := good_node ht23 ht26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht31 : Good forest t31 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht32 : Good forest t32 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht30 : Good forest t30 := good_node ht31 ht32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht34 : Good forest t34 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht35 : Good forest t35 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht33 : Good forest t33 := good_node ht34 ht35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht29 : Good forest t29 := good_node ht30 ht33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht21 : Good forest t21 := good_node ht22 ht29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht5 : Good forest t5 := good_node ht6 ht21 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht40 : Good forest t40 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht41 : Good forest t41 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht39 : Good forest t39 := good_node ht40 ht41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht43 : Good forest t43 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht44 : Good forest t44 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht42 : Good forest t42 := good_node ht43 ht44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht38 : Good forest t38 := good_node ht39 ht42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht47 : Good forest t47 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht48 : Good forest t48 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht46 : Good forest t46 := good_node ht47 ht48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht50 : Good forest t50 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht51 : Good forest t51 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht49 : Good forest t49 := good_node ht50 ht51 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht45 : Good forest t45 := good_node ht46 ht49 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht37 : Good forest t37 := good_node ht38 ht45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht55 : Good forest t55 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht56 : Good forest t56 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht54 : Good forest t54 := good_node ht55 ht56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht58 : Good forest t58 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht59 : Good forest t59 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht57 : Good forest t57 := good_node ht58 ht59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht53 : Good forest t53 := good_node ht54 ht57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht62 : Good forest t62 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht63 : Good forest t63 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht61 : Good forest t61 := good_node ht62 ht63 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht65 : Good forest t65 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht66 : Good forest t66 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht64 : Good forest t64 := good_node ht65 ht66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht60 : Good forest t60 := good_node ht61 ht64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht52 : Good forest t52 := good_node ht53 ht60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht36 : Good forest t36 := good_node ht37 ht52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht4 : Good forest t4 := good_node ht5 ht36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht72 : Good forest t72 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht73 : Good forest t73 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht71 : Good forest t71 := good_node ht72 ht73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht75 : Good forest t75 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht76 : Good forest t76 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht74 : Good forest t74 := good_node ht75 ht76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht70 : Good forest t70 := good_node ht71 ht74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht79 : Good forest t79 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht80 : Good forest t80 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht78 : Good forest t78 := good_node ht79 ht80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht82 : Good forest t82 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht83 : Good forest t83 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht81 : Good forest t81 := good_node ht82 ht83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht77 : Good forest t77 := good_node ht78 ht81 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht69 : Good forest t69 := good_node ht70 ht77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht87 : Good forest t87 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht88 : Good forest t88 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht86 : Good forest t86 := good_node ht87 ht88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht90 : Good forest t90 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht91 : Good forest t91 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht89 : Good forest t89 := good_node ht90 ht91 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht85 : Good forest t85 := good_node ht86 ht89 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht94 : Good forest t94 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht95 : Good forest t95 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht93 : Good forest t93 := good_node ht94 ht95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht97 : Good forest t97 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht98 : Good forest t98 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht96 : Good forest t96 := good_node ht97 ht98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht92 : Good forest t92 := good_node ht93 ht96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht84 : Good forest t84 := good_node ht85 ht92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht68 : Good forest t68 := good_node ht69 ht84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht103 : Good forest t103 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht104 : Good forest t104 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht102 : Good forest t102 := good_node ht103 ht104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht106 : Good forest t106 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht107 : Good forest t107 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht105 : Good forest t105 := good_node ht106 ht107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht101 : Good forest t101 := good_node ht102 ht105 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht110 : Good forest t110 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht111 : Good forest t111 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht109 : Good forest t109 := good_node ht110 ht111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht113 : Good forest t113 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht114 : Good forest t114 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht112 : Good forest t112 := good_node ht113 ht114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht108 : Good forest t108 := good_node ht109 ht112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht100 : Good forest t100 := good_node ht101 ht108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht118 : Good forest t118 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht119 : Good forest t119 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht117 : Good forest t117 := good_node ht118 ht119 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht121 : Good forest t121 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht122 : Good forest t122 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht120 : Good forest t120 := good_node ht121 ht122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht116 : Good forest t116 := good_node ht117 ht120 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht125 : Good forest t125 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht126 : Good forest t126 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht124 : Good forest t124 := good_node ht125 ht126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht128 : Good forest t128 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht129 : Good forest t129 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht127 : Good forest t127 := good_node ht128 ht129 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht123 : Good forest t123 := good_node ht124 ht127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht115 : Good forest t115 := good_node ht116 ht123 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht99 : Good forest t99 := good_node ht100 ht115 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht67 : Good forest t67 := good_node ht68 ht99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht3 : Good forest t3 := good_node ht4 ht67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht136 : Good forest t136 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht137 : Good forest t137 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht135 : Good forest t135 := good_node ht136 ht137 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht139 : Good forest t139 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht140 : Good forest t140 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht138 : Good forest t138 := good_node ht139 ht140 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht134 : Good forest t134 := good_node ht135 ht138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht143 : Good forest t143 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht144 : Good forest t144 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht142 : Good forest t142 := good_node ht143 ht144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht146 : Good forest t146 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht147 : Good forest t147 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht145 : Good forest t145 := good_node ht146 ht147 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht141 : Good forest t141 := good_node ht142 ht145 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht133 : Good forest t133 := good_node ht134 ht141 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht151 : Good forest t151 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht152 : Good forest t152 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht150 : Good forest t150 := good_node ht151 ht152 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht154 : Good forest t154 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht155 : Good forest t155 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht153 : Good forest t153 := good_node ht154 ht155 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht149 : Good forest t149 := good_node ht150 ht153 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht158 : Good forest t158 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht159 : Good forest t159 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht157 : Good forest t157 := good_node ht158 ht159 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht161 : Good forest t161 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht162 : Good forest t162 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht160 : Good forest t160 := good_node ht161 ht162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht156 : Good forest t156 := good_node ht157 ht160 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht148 : Good forest t148 := good_node ht149 ht156 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht132 : Good forest t132 := good_node ht133 ht148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht167 : Good forest t167 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht168 : Good forest t168 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht166 : Good forest t166 := good_node ht167 ht168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht170 : Good forest t170 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht171 : Good forest t171 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht169 : Good forest t169 := good_node ht170 ht171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht165 : Good forest t165 := good_node ht166 ht169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht174 : Good forest t174 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht175 : Good forest t175 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht173 : Good forest t173 := good_node ht174 ht175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht177 : Good forest t177 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht178 : Good forest t178 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht176 : Good forest t176 := good_node ht177 ht178 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht172 : Good forest t172 := good_node ht173 ht176 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht164 : Good forest t164 := good_node ht165 ht172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht182 : Good forest t182 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht183 : Good forest t183 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht181 : Good forest t181 := good_node ht182 ht183 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht185 : Good forest t185 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht186 : Good forest t186 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht184 : Good forest t184 := good_node ht185 ht186 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht180 : Good forest t180 := good_node ht181 ht184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht189 : Good forest t189 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht190 : Good forest t190 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht188 : Good forest t188 := good_node ht189 ht190 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht192 : Good forest t192 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht193 : Good forest t193 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht191 : Good forest t191 := good_node ht192 ht193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht187 : Good forest t187 := good_node ht188 ht191 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht179 : Good forest t179 := good_node ht180 ht187 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht163 : Good forest t163 := good_node ht164 ht179 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht131 : Good forest t131 := good_node ht132 ht163 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht199 : Good forest t199 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht200 : Good forest t200 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht198 : Good forest t198 := good_node ht199 ht200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht202 : Good forest t202 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht203 : Good forest t203 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht201 : Good forest t201 := good_node ht202 ht203 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht197 : Good forest t197 := good_node ht198 ht201 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht206 : Good forest t206 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht207 : Good forest t207 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht205 : Good forest t205 := good_node ht206 ht207 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht209 : Good forest t209 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht210 : Good forest t210 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht208 : Good forest t208 := good_node ht209 ht210 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht204 : Good forest t204 := good_node ht205 ht208 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht196 : Good forest t196 := good_node ht197 ht204 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht214 : Good forest t214 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht215 : Good forest t215 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht213 : Good forest t213 := good_node ht214 ht215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht217 : Good forest t217 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht218 : Good forest t218 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht216 : Good forest t216 := good_node ht217 ht218 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht212 : Good forest t212 := good_node ht213 ht216 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht221 : Good forest t221 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht222 : Good forest t222 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht220 : Good forest t220 := good_node ht221 ht222 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht224 : Good forest t224 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht225 : Good forest t225 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht223 : Good forest t223 := good_node ht224 ht225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht219 : Good forest t219 := good_node ht220 ht223 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht211 : Good forest t211 := good_node ht212 ht219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht195 : Good forest t195 := good_node ht196 ht211 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht230 : Good forest t230 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht231 : Good forest t231 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht229 : Good forest t229 := good_node ht230 ht231 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht233 : Good forest t233 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht234 : Good forest t234 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht232 : Good forest t232 := good_node ht233 ht234 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht228 : Good forest t228 := good_node ht229 ht232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht237 : Good forest t237 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht238 : Good forest t238 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht236 : Good forest t236 := good_node ht237 ht238 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht240 : Good forest t240 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht241 : Good forest t241 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht239 : Good forest t239 := good_node ht240 ht241 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht235 : Good forest t235 := good_node ht236 ht239 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht227 : Good forest t227 := good_node ht228 ht235 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht245 : Good forest t245 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht246 : Good forest t246 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht244 : Good forest t244 := good_node ht245 ht246 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht248 : Good forest t248 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht249 : Good forest t249 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht247 : Good forest t247 := good_node ht248 ht249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht243 : Good forest t243 := good_node ht244 ht247 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht252 : Good forest t252 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht253 : Good forest t253 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht251 : Good forest t251 := good_node ht252 ht253 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht255 : Good forest t255 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht256 : Good forest t256 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht254 : Good forest t254 := good_node ht255 ht256 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht250 : Good forest t250 := good_node ht251 ht254 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht242 : Good forest t242 := good_node ht243 ht250 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht226 : Good forest t226 := good_node ht227 ht242 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht194 : Good forest t194 := good_node ht195 ht226 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht130 : Good forest t130 := good_node ht131 ht194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht2 : Good forest t2 := good_node ht3 ht130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht264 : Good forest t264 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht265 : Good forest t265 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht263 : Good forest t263 := good_node ht264 ht265 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht267 : Good forest t267 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht268 : Good forest t268 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht266 : Good forest t266 := good_node ht267 ht268 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht262 : Good forest t262 := good_node ht263 ht266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht271 : Good forest t271 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht272 : Good forest t272 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht270 : Good forest t270 := good_node ht271 ht272 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht274 : Good forest t274 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht275 : Good forest t275 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht273 : Good forest t273 := good_node ht274 ht275 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht269 : Good forest t269 := good_node ht270 ht273 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht261 : Good forest t261 := good_node ht262 ht269 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht279 : Good forest t279 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht280 : Good forest t280 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht278 : Good forest t278 := good_node ht279 ht280 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht282 : Good forest t282 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht283 : Good forest t283 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht281 : Good forest t281 := good_node ht282 ht283 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht277 : Good forest t277 := good_node ht278 ht281 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht286 : Good forest t286 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht287 : Good forest t287 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht285 : Good forest t285 := good_node ht286 ht287 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht289 : Good forest t289 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht290 : Good forest t290 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht288 : Good forest t288 := good_node ht289 ht290 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht284 : Good forest t284 := good_node ht285 ht288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht276 : Good forest t276 := good_node ht277 ht284 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht260 : Good forest t260 := good_node ht261 ht276 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht295 : Good forest t295 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht296 : Good forest t296 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht294 : Good forest t294 := good_node ht295 ht296 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht298 : Good forest t298 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht299 : Good forest t299 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht297 : Good forest t297 := good_node ht298 ht299 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht293 : Good forest t293 := good_node ht294 ht297 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht302 : Good forest t302 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht303 : Good forest t303 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht301 : Good forest t301 := good_node ht302 ht303 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht305 : Good forest t305 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht306 : Good forest t306 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht304 : Good forest t304 := good_node ht305 ht306 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht300 : Good forest t300 := good_node ht301 ht304 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht292 : Good forest t292 := good_node ht293 ht300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht310 : Good forest t310 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht311 : Good forest t311 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht309 : Good forest t309 := good_node ht310 ht311 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht313 : Good forest t313 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht314 : Good forest t314 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht312 : Good forest t312 := good_node ht313 ht314 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht308 : Good forest t308 := good_node ht309 ht312 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht317 : Good forest t317 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht318 : Good forest t318 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht316 : Good forest t316 := good_node ht317 ht318 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht320 : Good forest t320 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht321 : Good forest t321 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht319 : Good forest t319 := good_node ht320 ht321 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht315 : Good forest t315 := good_node ht316 ht319 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht307 : Good forest t307 := good_node ht308 ht315 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht291 : Good forest t291 := good_node ht292 ht307 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht259 : Good forest t259 := good_node ht260 ht291 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht327 : Good forest t327 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht328 : Good forest t328 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht326 : Good forest t326 := good_node ht327 ht328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht330 : Good forest t330 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht331 : Good forest t331 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht329 : Good forest t329 := good_node ht330 ht331 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht325 : Good forest t325 := good_node ht326 ht329 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht334 : Good forest t334 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht335 : Good forest t335 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht333 : Good forest t333 := good_node ht334 ht335 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht337 : Good forest t337 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht338 : Good forest t338 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht336 : Good forest t336 := good_node ht337 ht338 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht332 : Good forest t332 := good_node ht333 ht336 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht324 : Good forest t324 := good_node ht325 ht332 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht342 : Good forest t342 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht343 : Good forest t343 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht341 : Good forest t341 := good_node ht342 ht343 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht345 : Good forest t345 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht346 : Good forest t346 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht344 : Good forest t344 := good_node ht345 ht346 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht340 : Good forest t340 := good_node ht341 ht344 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht349 : Good forest t349 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht350 : Good forest t350 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht348 : Good forest t348 := good_node ht349 ht350 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht352 : Good forest t352 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht353 : Good forest t353 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht351 : Good forest t351 := good_node ht352 ht353 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht347 : Good forest t347 := good_node ht348 ht351 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht339 : Good forest t339 := good_node ht340 ht347 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht323 : Good forest t323 := good_node ht324 ht339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht358 : Good forest t358 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht359 : Good forest t359 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht357 : Good forest t357 := good_node ht358 ht359 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht361 : Good forest t361 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht362 : Good forest t362 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht360 : Good forest t360 := good_node ht361 ht362 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht356 : Good forest t356 := good_node ht357 ht360 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht365 : Good forest t365 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht366 : Good forest t366 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht364 : Good forest t364 := good_node ht365 ht366 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht368 : Good forest t368 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht369 : Good forest t369 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht367 : Good forest t367 := good_node ht368 ht369 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht363 : Good forest t363 := good_node ht364 ht367 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht355 : Good forest t355 := good_node ht356 ht363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht373 : Good forest t373 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht374 : Good forest t374 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht372 : Good forest t372 := good_node ht373 ht374 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht376 : Good forest t376 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht377 : Good forest t377 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht375 : Good forest t375 := good_node ht376 ht377 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht371 : Good forest t371 := good_node ht372 ht375 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht380 : Good forest t380 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht381 : Good forest t381 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht379 : Good forest t379 := good_node ht380 ht381 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht383 : Good forest t383 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht384 : Good forest t384 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht382 : Good forest t382 := good_node ht383 ht384 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht378 : Good forest t378 := good_node ht379 ht382 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht370 : Good forest t370 := good_node ht371 ht378 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht354 : Good forest t354 := good_node ht355 ht370 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht322 : Good forest t322 := good_node ht323 ht354 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht258 : Good forest t258 := good_node ht259 ht322 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht391 : Good forest t391 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht392 : Good forest t392 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht390 : Good forest t390 := good_node ht391 ht392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht394 : Good forest t394 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht395 : Good forest t395 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht393 : Good forest t393 := good_node ht394 ht395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht389 : Good forest t389 := good_node ht390 ht393 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht398 : Good forest t398 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht399 : Good forest t399 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht397 : Good forest t397 := good_node ht398 ht399 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht401 : Good forest t401 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht402 : Good forest t402 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht400 : Good forest t400 := good_node ht401 ht402 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht396 : Good forest t396 := good_node ht397 ht400 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht388 : Good forest t388 := good_node ht389 ht396 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht406 : Good forest t406 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht407 : Good forest t407 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht405 : Good forest t405 := good_node ht406 ht407 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht409 : Good forest t409 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht410 : Good forest t410 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht408 : Good forest t408 := good_node ht409 ht410 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht404 : Good forest t404 := good_node ht405 ht408 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht413 : Good forest t413 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht414 : Good forest t414 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht412 : Good forest t412 := good_node ht413 ht414 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht416 : Good forest t416 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht417 : Good forest t417 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht415 : Good forest t415 := good_node ht416 ht417 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht411 : Good forest t411 := good_node ht412 ht415 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht403 : Good forest t403 := good_node ht404 ht411 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht387 : Good forest t387 := good_node ht388 ht403 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht422 : Good forest t422 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht423 : Good forest t423 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht421 : Good forest t421 := good_node ht422 ht423 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht425 : Good forest t425 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht426 : Good forest t426 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht424 : Good forest t424 := good_node ht425 ht426 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht420 : Good forest t420 := good_node ht421 ht424 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht429 : Good forest t429 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht430 : Good forest t430 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht428 : Good forest t428 := good_node ht429 ht430 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht432 : Good forest t432 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht433 : Good forest t433 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht431 : Good forest t431 := good_node ht432 ht433 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht427 : Good forest t427 := good_node ht428 ht431 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht419 : Good forest t419 := good_node ht420 ht427 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht437 : Good forest t437 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht438 : Good forest t438 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht436 : Good forest t436 := good_node ht437 ht438 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht440 : Good forest t440 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht441 : Good forest t441 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht439 : Good forest t439 := good_node ht440 ht441 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht435 : Good forest t435 := good_node ht436 ht439 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht444 : Good forest t444 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht445 : Good forest t445 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht443 : Good forest t443 := good_node ht444 ht445 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht447 : Good forest t447 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht448 : Good forest t448 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht446 : Good forest t446 := good_node ht447 ht448 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht442 : Good forest t442 := good_node ht443 ht446 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht434 : Good forest t434 := good_node ht435 ht442 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht418 : Good forest t418 := good_node ht419 ht434 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht386 : Good forest t386 := good_node ht387 ht418 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht454 : Good forest t454 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht455 : Good forest t455 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht453 : Good forest t453 := good_node ht454 ht455 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht457 : Good forest t457 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht458 : Good forest t458 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht456 : Good forest t456 := good_node ht457 ht458 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht452 : Good forest t452 := good_node ht453 ht456 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht461 : Good forest t461 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht462 : Good forest t462 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht460 : Good forest t460 := good_node ht461 ht462 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht464 : Good forest t464 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht465 : Good forest t465 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht463 : Good forest t463 := good_node ht464 ht465 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht459 : Good forest t459 := good_node ht460 ht463 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht451 : Good forest t451 := good_node ht452 ht459 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht469 : Good forest t469 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht470 : Good forest t470 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht468 : Good forest t468 := good_node ht469 ht470 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht472 : Good forest t472 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht473 : Good forest t473 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht471 : Good forest t471 := good_node ht472 ht473 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht467 : Good forest t467 := good_node ht468 ht471 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht476 : Good forest t476 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht477 : Good forest t477 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht475 : Good forest t475 := good_node ht476 ht477 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht479 : Good forest t479 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht480 : Good forest t480 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht478 : Good forest t478 := good_node ht479 ht480 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht474 : Good forest t474 := good_node ht475 ht478 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht466 : Good forest t466 := good_node ht467 ht474 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht450 : Good forest t450 := good_node ht451 ht466 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht485 : Good forest t485 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht486 : Good forest t486 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht484 : Good forest t484 := good_node ht485 ht486 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht488 : Good forest t488 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht489 : Good forest t489 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht487 : Good forest t487 := good_node ht488 ht489 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht483 : Good forest t483 := good_node ht484 ht487 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht492 : Good forest t492 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht493 : Good forest t493 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht491 : Good forest t491 := good_node ht492 ht493 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht495 : Good forest t495 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht496 : Good forest t496 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht494 : Good forest t494 := good_node ht495 ht496 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht490 : Good forest t490 := good_node ht491 ht494 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht482 : Good forest t482 := good_node ht483 ht490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht500 : Good forest t500 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht501 : Good forest t501 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht499 : Good forest t499 := good_node ht500 ht501 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht503 : Good forest t503 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht504 : Good forest t504 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht502 : Good forest t502 := good_node ht503 ht504 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht498 : Good forest t498 := good_node ht499 ht502 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht507 : Good forest t507 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht508 : Good forest t508 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht506 : Good forest t506 := good_node ht507 ht508 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht510 : Good forest t510 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht511 : Good forest t511 := by unfold Good; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht509 : Good forest t509 := good_node ht510 ht511 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht505 : Good forest t505 := good_node ht506 ht509 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht497 : Good forest t497 := good_node ht498 ht505 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht481 : Good forest t481 := good_node ht482 ht497 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht449 : Good forest t449 := good_node ht450 ht481 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht385 : Good forest t385 := good_node ht386 ht449 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht257 : Good forest t257 := good_node ht258 ht385 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ht1 : Good forest t1 := good_node ht2 ht257 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRoots : xs.sublists.all (fun u=> !(cheaper 11 u && expand forest 11 u))=true := by decide +kernel
end PEqualNP.Outside.L_meta_55543.Packed
theorem PEqualNP.Outside.L_meta_55543 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344764 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := PEqualNP.Outside.L_meta_55543.Packed.cachedObligation PEqualNP.Outside.L_meta_55543.Packed.forest PEqualNP.Outside.L_meta_55543.Packed.ht1 11 PEqualNP.Outside.L_meta_55543.Packed.allRoots
