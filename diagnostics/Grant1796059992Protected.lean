import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8259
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


def guardResult (v m : Nat) (r : Option Gate × Stat) : Option Gate × Stat :=
  if r.1 = none ∧ r.2 = Sum.inr v then (some ⟨.and,[v,v]⟩,Sum.inr m) else r

def guard (v : Nat) (op : GateOp) (m : Nat) (ins : List Stat) :=
  guardResult v m (simplify op m ins)

theorem guard_ok (v : Nat) (op : GateOp) (m : Nat) (ins : List Stat) :
    ∀ g ∈ (guard v op m ins).1, Ok g := by
  unfold guard guardResult
  split
  · intro g hg
    have e : (⟨.and,[v,v]⟩ : Gate) = g := by simpa using hg
    subst g; simp [Ok]
  · exact simplify_ok op m ins

theorem guard_sound (v : Nat) (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((guard v op w.length ins).2).Valid (w.length + (guard v op w.length ins).1.toList.length) ∧
    ((guard v op w.length ins).2).val (wiresFrom (guard v op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  have h := simplify_sound op hop w ins hlen hv
  unfold guard guardResult
  split
  · rename_i c
    obtain ⟨a,b⟩ := c
    rw [a,b] at h
    simpa [Stat.Valid,Stat.val,wiresFrom,GateOp.eval,getD_snoc_eq] using
      (show w.getD v false = op.eval (ins.map (Stat.val w)) from h.2)
  · exact h

theorem result_source (v m : Nat) (op : GateOp) (ins : List Stat)
    (lt : v < m) (h : (simplify op m ins).2 = Sum.inr v) :
    Sum.inr v ∈ ins ∧ (simplify op m ins).1 = none := by
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;>
    simp_all [simplify,simpNot,simpAnd,simpOr] <;> first | omega | (split at h <;> simp_all <;> grind)

theorem guard_noAlias (v m : Nat) (op : GateOp) (ins : List Stat) (lt : v < m) :
    (guard v op m ins).2 ≠ Sum.inr v := by
  unfold guard guardResult; split
  · simp <;> omega
  · rename_i h
    intro eq
    exact h ⟨(result_source v m op ins lt eq).2,eq⟩

theorem guard_count (v m : Nat) (op : GateOp) (ins : List Stat)
    (lt : v < m) (avoid : Sum.inr v ∉ ins)
    (hop : op = .and ∨ op = .or ∨ op = .not) (len : ins.length ≤ 2)
    (nt : op = .not → ins.length ≤ 1) (con : ∃ c, Sum.inl c ∈ ins) :
    (guard v op m ins).1 = none := by
  unfold guard guardResult; split
  · rename_i h
    exact (avoid (result_source v m op ins lt h.2).1).elim
  · exact simplify_count op m ins hop len nt con


def pStep (v : Nat) (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(guard v g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (guard v g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def pElim (v : Nat) (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (pStep v n) acc

theorem elim_getD (v : Nat) (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (pElim v n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : pElim v n (g :: gs) acc = pElim v n gs (pStep v n acc g) := rfl
    rw [h3, ih (pStep v n acc g) (by simp [pStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (v : Nat) (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (pElim v n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (pStep v n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact guard_ok v _ _ _ g' (by simpa using h1)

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

theorem inv_elim (v : Nat) (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (pElim v n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (pStep v n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := guard_sound v g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := guard v g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [pStep, hl], ?_⟩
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


def rawRead (u : Nat) (g : Gate) : Bool := g.inputs.contains u

theorem guard_read (v m : Nat) (op : GateOp) (ins : List Stat) (lt : v<m)
    {g : Gate} (hg : g ∈ (guard v op m ins).1) (hr : v ∈ g.inputs) : Sum.inr v ∈ ins := by
  unfold guard guardResult at hg
  split at hg
  · rename_i h
    exact (result_source v m op ins lt h.2).1
  · cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;>
      (try cases a) <;> (try cases b) <;> simp [simplify,simpAnd,simpOr,simpNot] at hg <;>
      subst g <;> simp_all

def Tracks (v mark : Nat) (acc : List Stat × List Gate) : Prop :=
  v < acc.1.length ∧ mark < acc.1.length ∧
  acc.1.getD mark (.inl false) = .inl false ∧
  ∀ i, acc.1.getD i (.inl false) = .inr v → i = v

theorem acc_tracks (v mark n : Nat) (x : List Stat × List Gate)
    (g : Gate) (lt : v<n) (tr : Tracks v mark x) : Tracks v mark (pStep v n x g) := by
  obtain ⟨h1,h2,h3,h4⟩ := tr
  let ins := g.inputs.map fun i => x.1.getD i (.inl false)
  let r := guard v g.op (n+x.2.length) ins
  change v < (x.1++[r.2]).length ∧ mark < (x.1++[r.2]).length ∧
    (x.1++[r.2]).getD mark (.inl false) = .inl false ∧ _
  refine ⟨by simp <;> omega,by simp <;> omega,?_,?_⟩
  · rw [getD_snoc_ne _ _ _ _ (by omega)]; exact h3
  · intro i hi
    change (x.1++[r.2]).getD i (.inl false)=.inr v at hi
    by_cases eq : i=x.1.length
    · subst i
      rw [getD_snoc_eq] at hi
      exact (guard_noAlias v _ _ _ (by omega) hi).elim
    · rw [getD_snoc_ne _ _ _ _ eq] at hi
      exact h4 i hi

theorem protected_count (v mark n : Nat) (lt : v<n) (gs : List Gate)
    (proper : ∀ g ∈ gs, NOk g)
    (apart : ∀ g ∈ gs, mark ∈ g.inputs → v ∉ g.inputs)
    (x : List Stat × List Gate) (tr : Tracks v mark x) :
    (pElim v n gs x).2.length + gs.countP (rawRead mark) ≤ x.2.length + gs.length ∧
    (pElim v n gs x).2.countP (rawRead v) ≤ x.2.countP (rawRead v) + gs.countP (rawRead v) := by
  induction gs generalizing x with
  | nil => simp [pElim]
  | cons g gs ih =>
    let ins := g.inputs.map fun i => x.1.getD i (.inl false)
    let r := guard v g.op (n+x.2.length) ins
    have tag (h : Sum.inr v ∈ ins) : v ∈ g.inputs := by
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      exact (tr.2.2.2 i eq) ▸ hi
    have saved (hit : mark ∈ g.inputs) : r.1 = none := by
      have ok := proper g (by simp)
      apply guard_count v _ _ _ (by omega)
      · exact fun h => apart g (by simp) hit (tag h)
      · exact ok.1.1
      · simpa [ins] using ok.1.2
      · intro h; simpa [ins] using ok.2 h
      · exact ⟨false,List.mem_map.mpr ⟨mark,hit,tr.2.2.1⟩⟩
    have bound (z) (hz : z∈r.1) (hit : v∈z.inputs) : v∈g.inputs :=
      tag (guard_read v _ _ _ (by omega) hz hit)
    have tallyTail := ih (fun z hz => proper z (by simp [hz])) (fun z hz => apart z (by simp [hz]))
      (pStep v n x g) (acc_tracks _ _ _ _ _ lt tr)
    change ((pElim v n gs (pStep v n x g)).2.length + _) ≤ _ ∧
      ((pElim v n gs (pStep v n x g)).2.countP _) ≤ _
    change (pElim v n gs (pStep v n x g)).2.length + _ ≤ (x.2++r.1.toList).length + _ ∧
      _ ≤ (x.2++r.1.toList).countP _ + _ at tallyTail
    have len1 : r.1.toList.length ≤ 1 := toList_length_le r.1
    have gl (u : Nat) : rawRead u g = true ↔ u∈g.inputs := List.contains_iff_mem
    have one : r.1.toList.countP (rawRead v) ≤ (if rawRead v g then 1 else 0) := by
      cases rr : r.1 with
      | none => simp
      | some z =>
        have bz : rawRead v z = true → rawRead v g = true := fun hz =>
          (gl v).mpr (bound z (by simp [rr]) (List.contains_iff_mem.mp hz))
        cases hr : rawRead v z <;> cases hg : rawRead v g <;> simp_all
    obtain ⟨R,T⟩ := tallyTail
    simp only [List.length_append,List.countP_append] at R T
    simp only [List.countP_cons,List.length_cons]
    by_cases markHit : rawRead mark g = true
    · have noneR := saved ((gl mark).mp markHit)
      rw [noneR] at R T
      simp at R T
      simp [markHit]
      omega
    · simp [markHit]
      omega

def reads (pin : ℕ) (g : Gate) : Bool := (normGate g).inputs.contains pin

def restrict (bank : List (Option (Fin m))) (x : Fin m → Bool) : List Bool :=
  bank.map fun p => p.elim false x

def layout (bank : List (Option (Fin m))) : List Stat :=
  bank.map (fun p => p.elim (.inl false) (fun k => .inr k.val))

theorem protectedPin (v : Nat) (vm : v<m) (bank : List (Option (Fin m))) (pin : ℕ) (C : Circuit)
    (fan : FanInTwo C) (absent : bank[pin]? = some none)
    (vBank : v < bank.length)
    (initialTrack : ∀ i, (layout bank).getD i (.inl false) = .inr v → i=v)
    (splitPins : ∀ g∈C.gates, pin∈(normGate g).inputs → v∉(normGate g).inputs)
    (hasFalse : ∃ x : Fin m → Bool, C.eval (restrict bank x) = false) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + C.gates.countP (reads pin) ≤ C.size ∧
      D.gates.countP (rawRead v) ≤ C.gates.countP (reads v) ∧
      ∀ x : Fin m → Bool, D.eval (List.ofFn x) = C.eval (restrict bank x) := by
  let initial := layout bank
  let gs := C.gates.map normGate
  let acc := pElim v m gs (initial, [])
  have normOk : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok _ (fan _ hg0)
  have guardTr : Tracks v pin (initial, ([] : List Gate)) := by
    have len : initial.length=bank.length := by simp [initial,layout]
    refine ⟨by simpa only [len] using vBank,
      by simpa only [len] using (List.getElem?_eq_some_iff.mp absent).1,?_,initialTrack⟩
    change initial.getD pin (.inl false) = .inl false
    simp [initial,layout,List.getD_eq_getElem?_getD,absent]
  have nonoverlap : ∀ g∈gs, pin∈g.inputs → v∉g.inputs := by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    exact splitPins g0 hg0
  have tally := protected_count v pin m vm gs normOk nonoverlap (initial,[]) guardTr
  have remap (w : Nat) : gs.countP (rawRead w) = C.gates.countP (reads w) := by
    change (C.gates.map normGate).countP (rawRead w) = C.gates.countP (reads w)
    rw [List.countP_map] <;> rfl
  have count : acc.2.length + C.gates.countP (reads pin) ≤ C.size := by
    simpa only [remap,List.length_map, List.length_nil, Nat.zero_add, gs, Circuit.size] using tally.1
  have rawCount : acc.2.countP (rawRead v) ≤ C.gates.countP (reads v) := by
    simpa only [remap,List.countP_nil,Nat.zero_add] using tally.2
  have inv (x : Fin m → Bool) :
      Inv m (List.ofFn x) (wiresFrom gs (restrict bank x)) acc := by
    apply inv_elim v _ _ (by simp) _ _ _ (fun g hg => (normOk g hg).1)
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
    refine ⟨⟨acc.2, k⟩, elim_ok v m gs _ (by simp), count, rawCount, fun x => ?_⟩
    change (wiresFrom acc.2 (List.ofFn x)).getD k false = _
    simpa only [hout,Stat.val] using eval x
  | inl b =>
    have fixed (x : Fin m → Bool) : b = C.eval (restrict bank x) := by
      simpa only [hout,Stat.val] using eval x
    obtain ⟨x, hx⟩ := hasFalse
    have hb := (fixed x).trans hx
    subst b
    refine ⟨⟨[], m⟩, by simp [FanInTwo], by change 0 + _ ≤ _; omega, by simp, fun x => ?_⟩
    change (List.ofFn x).getD m false = _
    simpa using fixed x

end PEqualNP.Outside.L_meta_8259
