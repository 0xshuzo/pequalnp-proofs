import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171522

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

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
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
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
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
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
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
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
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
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
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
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
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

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
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

end Inl

namespace Inl.PermInputs
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

end Inl.PermInputs

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := Inl.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end Inl.Forest

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open SimpleGraph

end Inl.Forest

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs
open SimpleGraph

noncomputable def F {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    Bool :=
  @decide ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)
    (Classical.propDecidable _)

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

end Inl.Forest

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]

theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]

theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]

theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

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
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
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
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm

theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o

structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o

section

variable {n : ℕ} {gs : List Gate} {o : ℕ}

end

end Inl

namespace Inl.Readers
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.PermInputs

def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x

abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b

def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))

def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'

def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)

def RestrNC {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Function.update x p b) ≠ f (Function.update y p b)

def NoFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q → ¬ PairFunnel f p q

structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length

def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs

theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1

theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)

theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl

theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega

theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩

theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

end

theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm

theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _

theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

end

end Inl.Readers

namespace Inl.Loc
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers

def NotFree (gs : List Gate) : Prop := ∀ g ∈ gs, g.op ≠ GateOp.not

def HasMonoSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ NotFree C.gates ∧ C.size ≤ s ∧
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

def MClean (m : ℕ) (gs : List Gate) : Prop := CleanL m gs ∧ NotFree gs

def Computes (m : ℕ) (gs : List Gate) (o : ℕ) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool, vl gs x o = f x

def LeastIn (Q : List Gate → Prop) (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate)
    (o : ℕ) : Prop :=
  CleanL m gs ∧ Q gs ∧ Computes m gs o f ∧
    ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → Q gs' → Computes m gs' o' f →
      gs.length ≤ gs'.length

def MLeast (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop :=
  LeastIn NotFree m f gs o

noncomputable def RdSet (gs : List Gate) (w : ℕ) : Finset ℕ := by
  classical exact (Finset.range gs.length).filter (fun q => Reads gs q w)

def pt {m : ℕ} (S : Finset (Fin m)) : Fin m → Bool := fun i => decide (i ∈ S)

def OrRd (gs : List Gate) (q v w : ℕ) : Prop :=
  ∃ g, gs[q]? = some g ∧ g.op = GateOp.or ∧ (g.inputs = [v, w] ∨ g.inputs = [w, v])

def AndRd (gs : List Gate) (q v w : ℕ) : Prop :=
  ∃ g, gs[q]? = some g ∧ g.op = GateOp.and ∧ (g.inputs = [v, w] ∨ g.inputs = [w, v])

def Removable (m : ℕ) (gs : List Gate) (o : ℕ) (P : Set (Fin m → Bool)) (S : Finset ℕ)
    (tgt : ℕ → Option ℕ) : Prop :=
  ∀ p ∈ S, p < gs.length ∧
    ((∃ j, tgt p = some j ∧ j < m + p ∧ ∀ x ∈ P, vl gs x (m + p) = vl gs x j) ∨
      (tgt p = none ∧ o ≠ m + p ∧ (∀ q, Reads gs q (m + p) → q ∈ S) ∧
        ∀ q ∈ S, tgt q ≠ some (m + p)))

end Inl.Loc

namespace Inl.Loc
open PEqualNP PEqualNP.MetaComplexity

open SimpleGraph
open Inl.Forest

def delV {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∃ v ∈ X, v ∈ e}

noncomputable def tau {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ T : Finset (Fin n), Cov G T ∧ T.card = k}

noncomputable def Phi1 {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  A.card + G.edgeSet.ncard + tau G

def AFree {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∉ A

def InL {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 9 ≤ p.length) ∧
    ∀ u v : Fin n, u ≠ v → 3 ≤ (G.neighborSet u).ncard → 3 ≤ (G.neighborSet v).ncard →
      ∀ p : G.Walk u v, 7 ≤ p.length

def Deep {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ u1 u2 c1 c2 : Fin n, u1 ≠ u2 ∧ (∀ w, G.Adj v w ↔ w = u1 ∨ w = u2) ∧
    (∀ w, G.Adj u1 w → w = v ∨ w = c1) ∧ (∀ w, G.Adj u2 w → w = v ∨ w = c2) ∧
    ∃ i j, G.Adj i j ∧ i ≠ v ∧ j ≠ v

structure Run {n : ℕ} (G : SimpleGraph (Fin n)) (a' a s t b b' : Fin n) : Prop where
  nd : [a', a, s, t, b, b'].Nodup
  ha : ∀ w, G.Adj a w ↔ w = a' ∨ w = s
  hs : ∀ w, G.Adj s w ↔ w = a ∨ w = t
  ht : ∀ w, G.Adj t w ↔ w = s ∨ w = b
  hb : ∀ w, G.Adj b w ↔ w = t ∨ w = b'
  ha' : ∃ c, ∀ w, G.Adj a' w → w = a ∨ w = c
  hb' : ∃ c, ∀ w, G.Adj b' w → w = b ∨ w = c

def BoundOf {n : ℕ} (Sz : ((Fin n → Bool) → Bool) → ℕ → Prop) (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) : Prop :=
  ∀ s : ℕ, Sz (F G A) s → Phi1 G A ≤ s + 1

end Inl.Loc

namespace Inl.Loc
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Forest
open SimpleGraph

abbrev Bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  BoundOf (HasMonoSize n) G A

def IH {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ (G' : SimpleGraph (Fin n)) (A' : Finset (Fin n)), G' ≤ G → AFree G' A' →
    (G'.edgeSet.ncard < G.edgeSet.ncard ∨ (G' = G ∧ A'.card < A.card)) → Bound G' A'

structure Cex {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ) :
    Prop where
  inv : AFree G A
  ih : IH G A
  least : MLeast n (F G A) gs o
  small : gs.length + 2 ≤ Phi1 G A

structure Ctx {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) : Prop where
  cex : Cex G A gs o
  run : Run G a' a s t b b'
  hA : A = ∅

structure Fan {n : ℕ} (gs : List Gate) (a s t b : Fin n) (qa qs qt qb : ℕ) : Prop where
  fa : RdSet gs a = {qa}
  fs : RdSet gs s = {qs}
  ft : RdSet gs t = {qt}
  fb : RdSet gs b = {qb}

def ToolLeast : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ), (∃ x y : Fin n → Bool, f x ≠ f y) →
    HasMonoSize n f s → ∃ (gs : List Gate) (o : ℕ), MLeast n f gs o ∧ gs.length ≤ s

def ToolOfClean : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (o : ℕ), MClean m gs →
    HasMonoSize m (fun x => vl gs x o) gs.length

def ToolRemoval : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (o : ℕ) (P : Set (Fin m → Bool)) (S : Finset ℕ)
    (tgt : ℕ → Option ℕ), CleanL m gs → Removable m gs o P S tgt →
    ∃ (gs' : List Gate) (r : ℕ → ℕ), CleanL m gs' ∧ (NotFree gs → NotFree gs') ∧
      gs'.length + S.card ≤ gs.length ∧ (∀ j, j < m → r j = j) ∧
      ∀ j, j < m + gs.length → (∀ p ∈ S, tgt p = none → j ≠ m + p) →
        r j < m + gs'.length ∧ ∀ x ∈ P, vl gs' x (r j) = vl gs x j

def ToolRestrict : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (o : ℕ) (i : Fin m) (b : Bool), MClean m gs →
    (∃ x y : Fin m → Bool,
      vl gs (Function.update x i b) o ≠ vl gs (Function.update y i b) o) →
    HasMonoSize m (fun x => vl gs (Function.update x i b) o) gs.length

def ToolMono : Prop :=
  ∀ (m : ℕ) (gs : List Gate), MClean m gs → ∀ x y : Fin m → Bool,
    (∀ i, x i = true → y i = true) → ∀ j, vl gs x j = true → vl gs y j = true

def ToolZero : Prop :=
  ∀ (m : ℕ) (gs : List Gate), MClean m gs → ∀ j, m ≤ j → vl gs (fun _ : Fin m => false) j = false

def ToolNoAlias : Prop :=
  ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ), MLeast m f gs o →
    (∃ x y : Fin m → Bool, f x ≠ f y) → ∀ p, p < gs.length → ∀ j, j < m + p →
      ¬ ∀ x : Fin m → Bool, vl gs x (m + p) = vl gs x j

def ToolLive : Prop :=
  ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ), MLeast m f gs o →
    (∃ x y : Fin m → Bool, f x ≠ f y) →
      o < m + gs.length ∧ ∀ p, p < gs.length → o ≠ m + p → (RdSet gs (m + p)).Nonempty

def ToolU : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (t : Fin m) (q : ℕ), MClean m gs → RdSet gs t = {q} →
    ∀ p, p < gs.length → vl gs (pt {t}) (m + p) = true →
      p = q ∨ ∃ r ∈ RdSet gs (m + q), vl gs (pt {t}) (m + r) = true

def ToolProp : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (x x' : Fin m → Bool) (D : Set ℕ) (K : ℕ), CleanL m gs →
    (∀ i : Fin m, (i : ℕ) ∉ D → x i = x' i) →
    (∀ p g, gs[p]? = some g → m + p < K → m + p ∉ D →
      (∀ w ∈ g.inputs, w ∉ D) ∨ vl gs x (m + p) = vl gs x' (m + p)) →
    ∀ j, j < K → j ∉ D → vl gs x j = vl gs x' j

def ToolLower : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (o : ℕ) (P : Set (Fin m → Bool)) (z : Fin m) (p W : ℕ),
    MClean m gs → p < gs.length → W < m + p → (∀ x ∈ P, x z = false) →
    (∀ x ∈ P, vl gs x (m + p) = true → vl gs x W = true) →
    (∀ x ∈ P, vl gs x W = true → vl gs x o = true) →
    MClean m (gs.set p ⟨GateOp.and, [(z : ℕ), (z : ℕ)]⟩) ∧
      (∀ x ∈ P, vl gs x o =
        (vl (gs.set p ⟨GateOp.and, [(z : ℕ), (z : ℕ)]⟩) x o || vl gs x W)) ∧
      ∀ (x : Fin m → Bool) (j : ℕ), j < m + p →
        vl (gs.set p ⟨GateOp.and, [(z : ℕ), (z : ℕ)]⟩) x j = vl gs x j

def ToolSnoc : Prop :=
  ∀ (m : ℕ) (gs : List Gate) (j k : ℕ), MClean m gs → j < m + gs.length → k < m + gs.length →
    MClean m (gs ++ [⟨GateOp.or, [j, k]⟩]) ∧ ∀ x : Fin m → Bool,
      vl (gs ++ [⟨GateOp.or, [j, k]⟩]) x (m + gs.length) = (vl gs x j || vl gs x k) ∧
      ∀ i, i < m + gs.length → vl (gs ++ [⟨GateOp.or, [j, k]⟩]) x i = vl gs x i

def ToolLemma1a : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (s t : Fin n) (q w : ℕ), AFree G A → CleanL n gs → Computes n gs o (F G A) →
    RdSet gs s = {q} →
    OrRd gs q s w → G.Adj s t → ∀ z : Fin n → Bool, z t = true → F G A z = false →
      vl gs z w = false

def ToolRes0 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) (x : Fin n → Bool),
    v ∉ A → F G A (Function.update x v false) = F (delV G {v}) A x

def ToolRes1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) (N : Finset (Fin n))
    (x : Fin n → Bool), v ∉ A → (∀ w, G.Adj v w ↔ w ∈ N) →
    F G A (Function.update x v true) = F (delV G (insert v N)) (A ∪ N) x

def ToolResA : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (x : Fin n → Bool),
    AFree G A → a ∈ A → F G A (Function.update x a false) = F G (A.erase a) x

def ToolResPair : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (s t b : Fin n) (x : Fin n → Bool),
    s ≠ t → b ≠ s → s ∉ A → t ∉ A → b ∉ A → (∀ w, G.Adj t w ↔ w = s ∨ w = b) →
    F G A (Function.update (Function.update x t true) s false) =
      F (delV G {s, t, b}) (insert b A) x

def ToolDrop0 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v u1 u2 : Fin n), G.Adj v u1 →
    (∀ w, G.Adj v w → w = u1 ∨ w = u2) →
    Phi1 G A ≤ Phi1 (delV G {v}) A + 3 ∧ (delV G {v}).edgeSet.ncard < G.edgeSet.ncard

def ToolDrop1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v u1 u2 c1 c2 : Fin n),
    (∀ w, G.Adj v w ↔ w = u1 ∨ w = u2) → (∀ w, G.Adj u1 w → w = v ∨ w = c1) →
    (∀ w, G.Adj u2 w → w = v ∨ w = c2) → u1 ∉ A → u2 ∉ A →
    Phi1 G A ≤ Phi1 (delV G (insert v {u1, u2})) (A ∪ {u1, u2}) + 4 ∧
      (delV G (insert v {u1, u2})).edgeSet.ncard < G.edgeSet.ncard

def ToolDropPair : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a s t b c : Fin n),
    [s, t, b].Nodup → (∀ w, G.Adj s w → w = a ∨ w = t) → (∀ w, G.Adj t w ↔ w = s ∨ w = b) →
    (∀ w, G.Adj b w → w = t ∨ w = c) → b ∉ A →
    Phi1 G A ≤ Phi1 (delV G {s, t, b}) (insert b A) + 5 ∧
      (delV G {s, t, b}).edgeSet.ncard < G.edgeSet.ncard

def ToolPay0 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (v u1 u2 : Fin n) (gs' : List Gate) (o' : ℕ), Cex G A gs o → G.Adj v u1 →
    (∀ w, G.Adj v w → w = u1 ∨ w = u2) → (A.Nonempty ∨ ∃ i j, G.Adj i j ∧ i ≠ v ∧ j ≠ v) →
    MClean n gs' → gs'.length + 3 ≤ gs.length →
    (∀ x : Fin n → Bool, x v = false → vl gs' x o' = F G A x) → False

def ToolPay1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (v : Fin n) (gs' : List Gate) (o' : ℕ), Cex G A gs o → Deep G v →
    MClean n gs' → gs'.length + 4 ≤ gs.length →
    (∀ x : Fin n → Bool, x v = true → vl gs' x o' = F G A x) → False

def ToolPayPair : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (gs' : List Gate) (o' : ℕ), Cex G A gs o →
    Run G a' a s t b b' → MClean n gs' → gs'.length + 5 ≤ gs.length →
    (∀ x : Fin n → Bool, x t = true → x s = false → vl gs' x o' = F G A x) → False

def ToolCons : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    qs ≠ qt ∧ vl gs (pt {a}) ws = false ∧ vl gs (pt {t}) ws = false ∧
      vl gs (pt {b}) ws = false

def PClosure : Prop :=
  ∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), InL G → G' ≤ G → InL G'

def PStructure : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InL G → (∃ i j, G.Adj i j) →
    (¬ ∃ l p q, G.Adj l p ∧ (∀ w, G.Adj l w → w = p) ∧ ∀ w, G.Adj p w → w = l ∨ w = q) →
    (¬ ∃ l p l', G.Adj l p ∧ (∀ w, G.Adj l w → w = p) ∧ G.Adj p l' ∧ l' ≠ l ∧
      ∀ w, G.Adj l' w → w = p) →
    ∃ a' a s t b b', Run G a' a s t b b'

def PBase : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)), (∀ i j, ¬ G.Adj i j) → Bound G A

def PS1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)), AFree G A → IH G A →
    A.Nonempty → (∃ i j, G.Adj i j) → Bound G A

def PLeafLow : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p q : Fin n), AFree G A →
    IH G A → A = ∅ → G.Adj l p → (∀ w, G.Adj l w → w = p) →
    (∀ w, G.Adj p w → w = l ∨ w = q) → Bound G A

def PTwin : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p l' : Fin n), AFree G A →
    IH G A → A = ∅ → G.Adj l p → (∀ w, G.Adj l w → w = p) → G.Adj p l' → l' ≠ l →
    (∀ w, G.Adj l' w → w = p) → Bound G A

def PFanLow : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ) (v : Fin n),
    Cex G A gs o → Deep G v → 1 ≤ (RdSet gs v).card ∧ (RdSet gs v).card ≤ 2

def PFanTwo : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ) (v : Fin n),
    Cex G A gs o → Deep G v → (RdSet gs v).card ≠ 2

def PCellA : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → ∃ w, OrRd gs qs s w

def PReadFew : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    1 ≤ (RdSet gs (n + qt)).card ∧ (RdSet gs (n + qt)).card ≤ 2

def PReadOneAnd : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt r : ℕ) (g : Gate), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    RdSet gs (n + qt) = {r} → gs[r]? = some g → g.op = GateOp.and → False

def PReadOneOr : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt r : ℕ) (g : Gate), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    RdSet gs (n + qt) = {r} → gs[r]? = some g → g.op = GateOp.or → False

def PReadOne : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    (RdSet gs (n + qt)).card ≠ 1

def PReadTwo : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    (RdSet gs (n + qt)).card = 2 → ∀ q ∈ RdSet gs (n + qt), vl gs (pt {t}) (n + q) = false

def PLast : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    (RdSet gs (n + qs)).card = 2 → (∀ q ∈ RdSet gs (n + qs), vl gs (pt {s}) (n + q) = false) →
    (RdSet gs (n + qt)).card = 2 → (∀ q ∈ RdSet gs (n + qt), vl gs (pt {t}) (n + q) = false) →
    ∃ q, q ∈ RdSet gs (n + qs) ∧ q ∈ RdSet gs (n + qt)

def PFC : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (gs : List Gate) (o : ℕ)
    (a' a s t b b' : Fin n) (qa qs qt qb ws wt q : ℕ), Ctx G A gs o a' a s t b b' →
    Fan gs a s t b qa qs qt qb → OrRd gs qs s ws → OrRd gs qt t wt →
    (RdSet gs (n + qs)).card = 2 → (∀ r ∈ RdSet gs (n + qs), vl gs (pt {s}) (n + r) = false) →
    (RdSet gs (n + qt)).card = 2 → (∀ r ∈ RdSet gs (n + qt), vl gs (pt {t}) (n + r) = false) →
    q ∈ RdSet gs (n + qs) → q ∈ RdSet gs (n + qt) → False

def PStep : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a' a s t b b' : Fin n),
    AFree G A → IH G A → A = ∅ → Run G a' a s t b b' → Bound G A

def RowStmt : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 9 ≤ p.length) → (∀ (u v : Fin n), u ≠ v → 3 ≤ G.degree u → 3 ≤ G.degree v → ∀ p : G.Walk u v, 7 ≤ p.length) → ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D → (∀ g ∈ D.gates, g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not) → PEqualNP.MetaComplexity.circuitFun n D = (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) → ∃ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) ∧ G.edgeFinset.card + T.card ≤ D.size + 1

end Inl.Loc

namespace Inl.Loc.Clean
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.PermInputs
open Inl.Loc

def HasMClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ NotFree gs ∧ gs.length ≤ s ∧ Computes n gs o f

end Inl.Loc.Clean

namespace Inl.Loc.Removal
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

def cnt (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => if p ∈ S then cnt S p else cnt S p + 1

def rmap (m : ℕ) (S : Finset ℕ) (tgt : ℕ → Option ℕ) (j : ℕ) : ℕ :=
  if j < m then j
  else if j - m ∈ S then
    match tgt (j - m) with
    | some i => if _h : i < j then rmap m S tgt i else 0
    | none => 0
  else m + cnt S (j - m)
termination_by j

def rg (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

def g0 : Gate := ⟨GateOp.and, []⟩

def build (S : Finset ℕ) (r : ℕ → ℕ) (gs : List Gate) : ℕ → List Gate
  | 0 => []
  | p + 1 => if p ∈ S then build S r gs p else build S r gs p ++ [rg r (gs.getD p g0)]

section
variable (m : ℕ) (S : Finset ℕ) (tgt : ℕ → Option ℕ)

theorem rmap_lt {j : ℕ} (h : j < m) : rmap m S tgt j = j := by
  rw [rmap]; simp [h]

theorem rmap_keep {p : ℕ} (h : p ∉ S) : rmap m S tgt (m + p) = m + cnt S p := by
  rw [rmap]; simp [h]

theorem rmap_alias {p i : ℕ} (h : p ∈ S) (ht : tgt p = some i) (hi : i < m + p) :
    rmap m S tgt (m + p) = rmap m S tgt i := by
  rw [rmap]; simp [h, ht, hi]

theorem cnt_succ_keep {p : ℕ} (h : p ∉ S) : cnt S (p + 1) = cnt S p + 1 := by
  simp [cnt, h]

theorem cnt_mono {p q : ℕ} (h : p ≤ q) : cnt S p ≤ cnt S q := by
  induction q with
  | zero => simp at h; subst h; exact le_rfl
  | succ q ih =>
    rcases Nat.lt_or_ge p (q + 1) with h' | h'
    · have := ih (by omega)
      simp only [cnt]; split_ifs <;> omega
    · have : p = q + 1 := by omega
      subst this; exact le_rfl

theorem cnt_card (p : ℕ) : cnt S p + ((Finset.range p).filter (· ∈ S)).card = p := by
  induction p with
  | zero => simp [cnt]
  | succ p ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p ∈ S
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]
      simp only [cnt, if_pos hp]; omega
    · rw [if_neg hp]
      simp only [cnt, if_neg hp]; omega

variable (r : ℕ → ℕ) (gs : List Gate)

theorem len_build (p : ℕ) : (build S r gs p).length = cnt S p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [build, cnt]
    split_ifs <;> simp [ih]

theorem build_prefix (p : ℕ) : ∀ d, ∃ t, build S r gs (p + d) = build S r gs p ++ t := by
  intro d
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    rw [← Nat.add_assoc]
    simp only [build]
    split_ifs
    · exact ⟨t, ht⟩
    · exact ⟨t ++ _, by rw [ht, List.append_assoc]⟩

theorem get_build {p q : ℕ} (hp : p ∉ S) (hq : p < q) :
    (build S r gs q)[cnt S p]? = some (rg r (gs.getD p g0)) := by
  obtain ⟨t, ht⟩ := build_prefix S r gs (p + 1) (q - (p + 1))
  rw [show p + 1 + (q - (p + 1)) = q by omega] at ht
  rw [ht]
  have h1 : build S r gs (p + 1) = build S r gs p ++ [rg r (gs.getD p g0)] := by
    simp [build, hp]
  rw [h1, List.append_assoc, List.getElem?_append_right (by rw [len_build]),
    len_build]
  simp

theorem mem_build (p : ℕ) : ∀ (k : ℕ) (g' : Gate), (build S r gs p)[k]? = some g' →
    ∃ q, q < p ∧ q ∉ S ∧ cnt S q = k ∧ g' = rg r (gs.getD q g0) := by
  induction p with
  | zero => intro k g' h; simp [build] at h
  | succ p ih =>
    intro k g' h
    simp only [build] at h
    split_ifs at h with hp
    · obtain ⟨q, h1, h2, h3, h4⟩ := ih k g' h
      exact ⟨q, by omega, h2, h3, h4⟩
    · by_cases hk : k < (build S r gs p).length
      · rw [List.getElem?_append_left hk] at h
        obtain ⟨q, h1, h2, h3, h4⟩ := ih k g' h
        exact ⟨q, by omega, h2, h3, h4⟩
      · rw [List.getElem?_append_right (by omega)] at h
        have hk' : k - (build S r gs p).length = 0 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp; omega)] at h
          cases h
        rw [hk'] at h
        simp at h
        refine ⟨p, by omega, hp, ?_, h.symm⟩
        rw [len_build] at hk hk'
        omega

end

def NO (m : ℕ) (S : Finset ℕ) (tgt : ℕ → Option ℕ) (j : ℕ) : Prop :=
  ∀ p ∈ S, tgt p = none → j ≠ m + p

section
variable {m : ℕ} {gs : List Gate} {o : ℕ} {P : Set (Fin m → Bool)} {S : Finset ℕ}
  {tgt : ℕ → Option ℕ}

theorem no_tgt (hR : Removable m gs o P S tgt) {p i : ℕ} (hp : p ∈ S) (ht : tgt p = some i) :
    NO m S tgt i := by
  intro q hq hqn heq
  rcases (hR q hq).2 with ⟨j, hj, _⟩ | ⟨_, _, _, hno⟩
  · rw [hqn] at hj; cases hj
  · exact hno p hp (heq ▸ ht)

theorem no_read (hR : Removable m gs o P S tgt) {p : ℕ} (hp : p ∉ S) {g : Gate}
    (hg : gs[p]? = some g) {a : ℕ} (ha : a ∈ g.inputs) : NO m S tgt a := by
  intro q hq hqn heq
  rcases (hR q hq).2 with ⟨j, hj, _⟩ | ⟨_, _, hrd, _⟩
  · rw [hqn] at hj; cases hj
  · exact hp (hrd p ⟨g, hg, heq ▸ ha⟩)

theorem rmap_bound (hR : Removable m gs o P S tgt) :
    ∀ a, NO m S tgt a → ∀ q, a < m + q → rmap m S tgt a < m + cnt S q := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hno q haq
    by_cases ham : a < m
    · rw [rmap_lt m S tgt ham]; omega
    · obtain ⟨p, rfl⟩ : ∃ p, a = m + p := ⟨a - m, by omega⟩
      by_cases hp : p ∈ S
      · rcases (hR p hp).2 with ⟨i, hi, hil, _⟩ | ⟨hn, _⟩
        · rw [rmap_alias m S tgt hp hi hil]
          exact ih i hil (no_tgt hR hp hi) q (by omega)
        · exact absurd rfl (hno p hp hn)
      · rw [rmap_keep m S tgt hp]
        have h1 := cnt_succ_keep S hp
        have h2 := cnt_mono S (show p + 1 ≤ q by omega)
        omega

theorem getD_eq {gs : List Gate} {p : ℕ} (hp : p < gs.length) :
    gs[p]? = some (gs.getD p g0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  rfl

theorem clean_build (hcl : CleanL m gs) (hR : Removable m gs o P S tgt) :
    CleanL m (build S (rmap m S tgt) gs gs.length) := by
  intro k g' hk
  obtain ⟨q, hq, hqS, rfl, rfl⟩ := mem_build S (rmap m S tgt) gs _ k g' hk
  have hg := getD_eq hq
  have hc := hcl q _ hg
  have hb : ∀ a ∈ (gs.getD q g0).inputs, rmap m S tgt a < m + cnt S q := fun a ha =>
    rmap_bound hR a (no_read hR hqS hg ha) q (hc.lt a ha)
  rcases hc with ⟨h1, j, _, h2⟩ | ⟨h1, j, k, _, _, h2⟩
  · refine Or.inl ⟨h1, rmap m S tgt j, hb j (by rw [h2]; simp), ?_⟩
    show (gs.getD q g0).inputs.map _ = _
    rw [h2]; rfl
  · refine Or.inr ⟨h1, rmap m S tgt j, rmap m S tgt k, hb j (by rw [h2]; simp),
      hb k (by rw [h2]; simp), ?_⟩
    show (gs.getD q g0).inputs.map _ = _
    rw [h2]; rfl

theorem val_build (hcl : CleanL m gs) (hR : Removable m gs o P S tgt) :
    ∀ j, j < m + gs.length → NO m S tgt j → ∀ x ∈ P,
      vl (build S (rmap m S tgt) gs gs.length) x (rmap m S tgt j) = vl gs x j := by
  have hcl' := clean_build hcl hR
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjl hno x hx
    by_cases hjm : j < m
    · rw [rmap_lt m S tgt hjm, vl_input _ x j hjm, vl_input _ x j hjm]
    · obtain ⟨p, rfl⟩ : ∃ p, j = m + p := ⟨j - m, by omega⟩
      by_cases hp : p ∈ S
      · rcases (hR p hp).2 with ⟨i, hi, hil, hv⟩ | ⟨hn, _⟩
        · rw [rmap_alias m S tgt hp hi hil, hv x hx]
          exact ih i hil (by omega) (no_tgt hR hp hi) x hx
        · exact absurd rfl (hno p hp hn)
      · have hpl : p < gs.length := by omega
        have hg := getD_eq hpl
        rw [rmap_keep m S tgt hp,
          vl_gate _ hcl' x (cnt S p) _ (get_build S (rmap m S tgt) gs hp hpl),
          vl_gate gs hcl x p _ hg]
        show (gs.getD p g0).op.eval (((gs.getD p g0).inputs.map (rmap m S tgt)).map _) = _
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro a ha
        have hal := (hcl p _ hg).lt a ha
        exact ih a hal (by omega) (no_read hR hp hg ha) x hx

end

theorem ToolRemoval_proof : ToolRemoval := by
  intro m gs o P S tgt hcl hR
  refine ⟨build S (rmap m S tgt) gs gs.length, rmap m S tgt, clean_build hcl hR, ?_, ?_,
    fun j hj => rmap_lt m S tgt hj, ?_⟩
  · intro hnf g hg
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨q, hq, _, _, rfl⟩ := mem_build S (rmap m S tgt) gs _ k g hk
    show (gs.getD q g0).op ≠ _
    exact hnf _ (List.mem_of_getElem? (getD_eq hq))
  · have h1 := cnt_card S gs.length
    have h2 : (Finset.range gs.length).filter (· ∈ S) = S := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(hR p h).1, h⟩⟩
    rw [h2] at h1
    rw [len_build]
    omega
  · intro j hj hno
    refine ⟨?_, val_build hcl hR j hj hno⟩
    rw [len_build]
    exact rmap_bound hR j hno gs.length hj

theorem vl_past {m : ℕ} (gs : List Gate) (x : Fin m → Bool) {j : ℕ} (h : m + gs.length ≤ j) :
    vl gs x j = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)

theorem out_lt {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hc : Computes m gs o f) (hf : ∃ x y : Fin m → Bool, f x ≠ f y) : o < m + gs.length := by
  by_contra h
  obtain ⟨x, y, hxy⟩ := hf
  apply hxy
  rw [← hc x, ← hc y, vl_past gs x (by omega), vl_past gs y (by omega)]

end Inl.Loc.Removal

namespace Inl.Loc.Free
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Forest
open Inl.Loc
open SimpleGraph

end Inl.Loc.Free

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

noncomputable def fE {n : ℕ} {ι : Type} (E : ι → Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  @decide (∃ i, ∀ v ∈ E i, x v = true) (Classical.propDecidable _)

theorem fE_true {n : ℕ} {ι : Type} (E : ι → Finset (Fin n)) (x : Fin n → Bool) :
    fE E x = true ↔ ∃ i, ∀ v ∈ E i, x v = true := by
  unfold fE
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

noncomputable def fH {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n → Bool) : Bool :=
  @decide (∃ e ∈ H, ∀ v ∈ e, x v = true) (Classical.propDecidable _)

theorem fH_true {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n → Bool) :
    fH H x = true ↔ ∃ e ∈ H, ∀ v ∈ e, x v = true := by
  unfold fH
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem fH_eq_fE {n : ℕ} (H : Finset (Finset (Fin n))) :
    fH H = fE (fun e : H => e.1) := by
  funext x
  rw [Bool.eq_iff_iff, fH_true, fE_true]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨⟨e, he⟩, h⟩
  · rintro ⟨⟨e, he⟩, h⟩; exact ⟨e, he, h⟩

def NC {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := ∃ x y : Fin n → Bool, f x ≠ f y

def T1Prop (Sz : (n : ℕ) → ((Fin n → Bool) → Bool) → ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin n) (b : Bool) (s : ℕ), Dep f p →
    NC (fun x => f (Function.update x p b)) → Sz n f (s + 1) →
      Sz n (fun x => f (Function.update x p b)) s

theorem t1_full : T1Prop HasCircuitSize := by
  intro n f p b s hdep hnc h
  cases n with
  | zero => exact p.elim0
  | succ n =>
    obtain ⟨x, y, hxy⟩ := hnc
    exact Forest.one_gate_at n f p b s hdep ⟨x, y, hxy⟩ h

section PV
variable {n : ℕ} {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem fE_dep (E : ι → Finset (Fin n)) (i : ι) (v : Fin n)
    (hmin : ∀ j, ¬ E j ⊆ (E i).erase v) : Dep (fE E) v := by
  classical
  refine ⟨fun u => decide (u ∈ (E i).erase v), ?_⟩
  have h0 : (fun u => decide (u ∈ (E i).erase v)) v = false := by simp
  rw [h0]
  have h1 : fE E (Function.update (fun u => decide (u ∈ (E i).erase v)) v (!false)) = true := by
    rw [fE_true]
    refine ⟨i, fun u hu => ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv]
      simp [huv, hu]
  have h2 : fE E (fun u => decide (u ∈ (E i).erase v)) = false := by
    rw [Bool.eq_false_iff, ne_eq, fE_true]
    rintro ⟨j, hj⟩
    exact hmin j (fun u hu => by simpa using hj u hu)
  rw [h1, h2]
  simp

omit [DecidableEq ι] in
theorem fE_nc (E : ι → Finset (Fin n)) (i : ι) (hne : ∀ j, (E j).Nonempty) : NC (fE E) := by
  refine ⟨fun _ => true, fun _ => false, ?_⟩
  have h1 : fE E (fun _ => true) = true := by
    rw [fE_true]; exact ⟨i, fun _ _ => rfl⟩
  have h2 : fE E (fun _ => false) = false := by
    rw [Bool.eq_false_iff, ne_eq, fE_true]
    rintro ⟨j, hj⟩
    obtain ⟨u, hu⟩ := hne j
    simpa using hj u hu
  rw [h1, h2]
  simp

end PV

theorem pos_of_dep {n : ℕ} {f : (Fin n → Bool) → Bool} {p : Fin n} {b : Bool} {s : ℕ}
    (hd : Dep f p) (hnc : NC (fun x => f (Function.update x p b)))
    (h : HasCircuitSize n f s) : 1 ≤ s := by
  by_contra h0
  obtain ⟨C, _, hsz, hev⟩ := h
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (by unfold Circuit.size at hsz; omega)
  have hval : ∀ x : Fin n → Bool, f x = (List.ofFn x).getD C.output false := by
    intro x; rw [← hev x]; unfold Circuit.eval Circuit.wires; rw [hg]; rfl
  obtain ⟨y, y', hyy⟩ := hnc
  by_cases ho : C.output < n
  · have hx : ∀ x : Fin n → Bool, f x = x ⟨C.output, ho⟩ := fun x => by
      rw [hval x]; exact getD_ofFn n x false ⟨C.output, ho⟩
    by_cases hjp : (⟨C.output, ho⟩ : Fin n) = p
    · apply hyy
      simp only [hx, hjp, Function.update_self]
    · obtain ⟨x, hx'⟩ := hd
      apply hx'
      rw [hx, hx, Function.update_of_ne hjp]
  · apply hyy
    simp only [hval]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

section EXP
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

end EXP

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def V (H : Finset (Finset (Fin n))) : Finset (Fin n) := H.biUnion id

theorem mem_V {H : Finset (Finset (Fin n))} {u : Fin n} : u ∈ V H ↔ ∃ e ∈ H, u ∈ e := by
  simp [V]

theorem V_mono {H H' : Finset (Finset (Fin n))} (h : H ⊆ H') : V H ⊆ V H' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

def Anti (H : Finset (Finset (Fin n))) : Prop := ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ⊆ e₂ → e₁ = e₂

def Cov (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) : Prop := ∀ e ∈ H, ∃ v ∈ e, v ∈ T

def Priv (H : Finset (Finset (Fin n))) (v : Fin n) (e : Finset (Fin n)) : Prop :=
  ∀ e' ∈ H, v ∈ e' → e' = e

inductive HF : Finset (Finset (Fin n)) → Prop
  | empty : HF ∅
  | add {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} : HF H → e.Nonempty → e ∉ H →
      (∀ u ∈ e, ∀ w ∈ e, u ∈ V H → w ∈ V H → u = w) → HF (insert e H)

theorem HF.ne {H : Finset (Finset (Fin n))} (h : HF H) : ∀ e ∈ H, e.Nonempty := by
  induction h with
  | empty => intro e he; simp at he
  | @add H e _ hne _ _ ih =>
    intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact hne
    · exact ih e' he'

theorem HF.subset {H : Finset (Finset (Fin n))} (h : HF H) :
    ∀ {H' : Finset (Finset (Fin n))}, H' ⊆ H → HF H' := by
  induction h with
  | empty => intro H' h'; rw [Finset.subset_empty.1 h']; exact HF.empty
  | @add H e _ hne _ hmeet ih =>
    intro H' h'
    by_cases heH : e ∈ H'
    · rw [← Finset.insert_erase heH]
      have hsub : H'.erase e ⊆ H := by
        intro x hx
        rcases Finset.mem_insert.1 (h' (Finset.mem_of_mem_erase hx)) with rfl | h
        · exact absurd hx (Finset.notMem_erase _ _)
        · exact h
      refine HF.add (ih hsub) hne (Finset.notMem_erase e _) ?_
      intro u hu w hw hu' hw'
      exact hmeet u hu w hw (V_mono hsub hu') (V_mono hsub hw')
    · refine ih (fun x hx => ?_)
      rcases Finset.mem_insert.1 (h' hx) with rfl | h
      · exact absurd hx heH
      · exact h

theorem HF.linear {H : Finset (Finset (Fin n))} (h : HF H) :
    ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → ∀ u w, u ∈ e₁ → u ∈ e₂ → w ∈ e₁ → w ∈ e₂ → u = w := by
  induction h with
  | empty => intro e₁ he₁; simp at he₁
  | @add H e _ _ hnot hmeet ih =>
    intro e₁ he₁ e₂ he₂ hne u w hu₁ hu₂ hw₁ hw₂
    rcases Finset.mem_insert.1 he₁ with h1 | h1
    · rcases Finset.mem_insert.1 he₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        exact hmeet u hu₁ w hw₁ (mem_V.2 ⟨e₂, h2, hu₂⟩) (mem_V.2 ⟨e₂, h2, hw₂⟩)
    · rcases Finset.mem_insert.1 he₂ with h2 | h2
      · subst h2
        exact hmeet u hu₂ w hw₂ (mem_V.2 ⟨e₁, h1, hu₁⟩) (mem_V.2 ⟨e₁, h1, hw₁⟩)
      · exact ih e₁ h1 e₂ h2 hne u w hu₁ hu₂ hw₁ hw₂

theorem HF.leaf {H : Finset (Finset (Fin n))} (h : HF H) (hne : H.Nonempty) :
    ∃ e ∈ H, HF (H.erase e) ∧
      ∀ u ∈ e, ∀ w ∈ e, u ∈ V (H.erase e) → w ∈ V (H.erase e) → u = w := by
  cases h with
  | empty => simp at hne
  | @add H e hH _ hnot hmeet =>
    refine ⟨e, Finset.mem_insert_self _ _, ?_, ?_⟩ <;> rw [Finset.erase_insert hnot]
    · exact hH
    · exact hmeet

theorem HF.shrink {H : Finset (Finset (Fin n))} (h : HF H) :
    ∀ {e : Finset (Fin n)} {v : Fin n}, e ∈ H → (e.erase v).Nonempty →
      e.erase v ∉ H.erase e → HF (insert (e.erase v) (H.erase e)) := by
  induction h with
  | empty => intro e v he; simp at he
  | @add H0 e0 hH0 hne0 hnot0 hmeet0 ih =>
    intro e v he hne hnot
    by_cases hee : e = e0
    · subst hee
      rw [Finset.erase_insert hnot0] at hnot ⊢
      refine HF.add hH0 hne hnot ?_
      intro u hu w hw hu' hw'
      exact hmeet0 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hu' hw'
    · have he0 : e ∈ H0 := by
        rcases Finset.mem_insert.1 he with h | h
        · exact absurd h hee
        · exact h
      have hsub : H0.erase e ⊆ (insert e0 H0).erase e :=
        Finset.erase_subset_erase _ (Finset.subset_insert _ _)
      have hK := ih he0 hne (fun h => hnot (hsub h))
      rw [Finset.erase_insert_of_ne (Ne.symm hee), Finset.insert_comm]
      have he0K : e0 ∉ insert (e.erase v) (H0.erase e) := by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · apply hnot
          rw [← h]
          exact Finset.mem_erase.2 ⟨Ne.symm hee, Finset.mem_insert_self _ _⟩
        · exact hnot0 (Finset.mem_of_mem_erase h)
      have hVK : V (insert (e.erase v) (H0.erase e)) ⊆ V H0 := by
        intro u hu
        obtain ⟨e', he', hu'⟩ := mem_V.1 hu
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact mem_V.2 ⟨e, he0, Finset.mem_of_mem_erase hu'⟩
        · exact mem_V.2 ⟨e', Finset.mem_of_mem_erase he', hu'⟩
      refine HF.add hK hne0 he0K ?_
      intro u hu w hw hu' hw'
      exact hmeet0 u hu w hw (hVK hu') (hVK hw')

theorem HF.add_singletons {H : Finset (Finset (Fin n))} (h : HF H) :
    ∀ B : Finset (Fin n), (∀ b ∈ B, b ∉ V H) →
      HF (H ∪ B.image (fun b => ({b} : Finset (Fin n)))) := by
  classical
  intro B
  induction B using Finset.induction_on with
  | empty => intro _; simpa using h
  | insert b B hbB ih =>
    intro hV
    have hK := ih (fun b' hb' => hV b' (Finset.mem_insert_of_mem hb'))
    rw [Finset.image_insert, Finset.union_insert]
    refine HF.add hK (Finset.singleton_nonempty b) ?_ ?_
    · intro hmem
      rcases Finset.mem_union.1 hmem with h1 | h1
      · exact hV b (Finset.mem_insert_self _ _) (mem_V.2 ⟨{b}, h1, Finset.mem_singleton_self b⟩)
      · obtain ⟨b', hb', e⟩ := Finset.mem_image.1 h1
        have : b' = b := Finset.singleton_injective e
        exact hbB (this ▸ hb')
    · intro u hu w hw _ _
      rw [Finset.mem_singleton] at hu hw
      rw [hu, hw]

theorem fH_upd_false (H : Finset (Finset (Fin n))) (i : Fin n) (x : Fin n → Bool) :
    fH H (Function.update x i false) = fH (H.filter (fun e => i ∉ e)) x := by
  rw [Bool.eq_iff_iff, fH_true, fH_true]
  constructor
  · rintro ⟨e, he, hx⟩
    have hie : i ∉ e := fun hi => by simpa using hx i hi
    refine ⟨e, Finset.mem_filter.2 ⟨he, hie⟩, fun u hu => ?_⟩
    have := hx u hu
    rwa [Function.update_of_ne (by rintro rfl; exact hie hu)] at this
  · rintro ⟨e, he, hx⟩
    obtain ⟨he, hie⟩ := Finset.mem_filter.1 he
    refine ⟨e, he, fun u hu => ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact hie hu)]
    exact hx u hu

theorem fH_ignore (H : Finset (Finset (Fin n))) (i : Fin n) (hi : ∀ e ∈ H, i ∉ e)
    (x : Fin n → Bool) (c : Bool) : fH H (Function.update x i c) = fH H x := by
  rw [Bool.eq_iff_iff, fH_true, fH_true]
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, fun u hu => ?_⟩
    have := hx u hu
    rwa [Function.update_of_ne (by rintro rfl; exact hi e he hu)] at this
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, fun u hu => ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact hi e he hu)]
    exact hx u hu

theorem filter_priv (H : Finset (Finset (Fin n))) (i : Fin n) (e : Finset (Fin n))
    (hi : i ∈ e) (hp : Priv H i e) : H.filter (fun e' => i ∉ e') = H.erase e := by
  ext e'
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (h ▸ hi), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h1 (hp e' h2 h)⟩

theorem fH_dep (H : Finset (Finset (Fin n))) (hA : Anti H) (e : Finset (Fin n)) (he : e ∈ H)
    (v : Fin n) (hv : v ∈ e) : Dep (fH H) v := by
  rw [fH_eq_fE]
  refine fE_dep (fun e : H => e.1) ⟨e, he⟩ v (fun j hj => ?_)
  have := hA j.1 j.2 e he (hj.trans (Finset.erase_subset v e))
  rw [this] at hj
  exact Finset.notMem_erase v e (hj hv)

theorem fH_nc (H : Finset (Finset (Fin n))) (hH : H.Nonempty) (hne : ∀ e ∈ H, e.Nonempty) :
    NC (fH H) := by
  rw [fH_eq_fE]
  obtain ⟨e, he⟩ := hH
  exact fE_nc _ ⟨e, he⟩ (fun j => hne j.1 j.2)

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def wt (H : Finset (Finset (Fin n))) : ℕ := ∑ e ∈ H, (e.card - 1)

def sz (H : Finset (Finset (Fin n))) : ℕ := ∑ e ∈ H, e.card

def Goal (H : Finset (Finset (Fin n))) : Prop :=
  ∀ k s : ℕ, (∀ T, Cov H T → k ≤ T.card) → HasMonoSize n (fH H) s → wt H + k ≤ s + 1

def IHyp (H : Finset (Finset (Fin n))) : Prop :=
  ∀ H' : Finset (Finset (Fin n)), sz H' < sz H → HF H' → Anti H' → Goal H'

theorem anti_sub {H H' : Finset (Finset (Fin n))} (hA : Anti H) (h : H' ⊆ H) : Anti H' :=
  fun e₁ h₁ e₂ h₂ => hA e₁ (h h₁) e₂ (h h₂)

theorem sz_erase {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ H) :
    sz H = e.card + sz (H.erase e) :=
  (Finset.add_sum_erase H (fun e => e.card) he).symm

theorem wt_erase {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ H) :
    wt H = (e.card - 1) + wt (H.erase e) :=
  (Finset.add_sum_erase H (fun e => e.card - 1) he).symm

theorem cov_erase {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} {a : Fin n} (ha : a ∈ e)
    {k : ℕ} (hk : ∀ T, Cov H T → k ≤ T.card) : ∀ T, Cov (H.erase e) T → k - 1 ≤ T.card := by
  classical
  intro T hT
  have hc : Cov H (insert a T) := by
    intro e' he'
    by_cases hee : e' = e
    · subst hee; exact ⟨a, ha, Finset.mem_insert_self _ _⟩
    · obtain ⟨v, hv, hvT⟩ := hT e' (Finset.mem_erase.2 ⟨hee, he'⟩)
      exact ⟨v, hv, Finset.mem_insert_of_mem hvT⟩
  have := hk _ hc
  have := Finset.card_insert_le a T
  omega

theorem fH_upd_true (H : Finset (Finset (Fin n))) {e : Finset (Fin n)} (he : e ∈ H) {v : Fin n}
    (hp : Priv H v e) (x : Fin n → Bool) :
    fH H (Function.update x v true) = fH (insert (e.erase v) (H.erase e)) x := by
  rw [Bool.eq_iff_iff, fH_true, fH_true]
  constructor
  · rintro ⟨e', he', hx⟩
    by_cases hee : e' = e
    · subst hee
      refine ⟨e'.erase v, Finset.mem_insert_self _ _, fun u hu => ?_⟩
      have := hx u (Finset.mem_of_mem_erase hu)
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hu)] at this
    · refine ⟨e', Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hee, he'⟩), fun u hu => ?_⟩
      have := hx u hu
      rwa [Function.update_of_ne (by rintro rfl; exact hee (hp e' he' hu))] at this
  · rintro ⟨e', he', hx⟩
    rcases Finset.mem_insert.1 he' with h1 | h1
    · subst h1
      refine ⟨e, he, fun u hu => ?_⟩
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv]
        exact hx u (Finset.mem_erase.2 ⟨huv, hu⟩)
    · obtain ⟨hne, h1⟩ := Finset.mem_erase.1 h1
      refine ⟨e', h1, fun u hu => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact hne (hp e' h1 hu))]
      exact hx u hu

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

def PL {m : ℕ} (L : Finset (Fin m)) : Set (Fin m → Bool) := {x | ∀ i ∈ L, x i = true}

theorem PL_mono {m : ℕ} {L L' : Finset (Fin m)} (h : L ⊆ L') : PL L' ⊆ PL L :=
  fun _ hx i hi => hx i (h hi)

theorem agree_upd {m : ℕ} {gs : List Gate} (hcl : CleanL m gs) (i : Fin m) (Q : Finset ℕ)
    (hQ : ∀ q, Reads gs q i → q ∈ Q) (hQr : ∀ q p, p ∈ Q → ¬ Reads gs q (m + p))
    (x : Fin m → Bool) (c : Bool) :
    ∀ j, j ≠ (i : ℕ) → (∀ p ∈ Q, j ≠ m + p) →
      vl gs (Function.update x i c) j = vl gs x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hji hjQ
    by_cases hjm : j < m
    · rw [vl_input _ _ _ hjm, vl_input _ _ _ hjm]
      have : (⟨j, hjm⟩ : Fin m) ≠ i := fun e => hji (by rw [← e])
      rw [Function.update_of_ne this]
    by_cases hjl : m + gs.length ≤ j
    · rw [vl_beyond _ _ _ hjl, vl_beyond _ _ _ hjl]
    obtain ⟨p, rfl⟩ : ∃ p, j = m + p := ⟨j - m, by omega⟩
    have hpl : p < gs.length := by omega
    have hg := Removal.getD_eq hpl
    rw [vl_gate gs hcl _ p _ hg, vl_gate gs hcl _ p _ hg]
    congr 1
    apply List.map_congr_left
    intro a ha
    have hrd : Reads gs p a := ⟨_, hg, ha⟩
    have hal := reads_lt hcl hrd
    refine ih a hal ?_ ?_
    · intro e
      have hpQ := hQ p (e ▸ hrd)
      exact hjQ p hpQ rfl
    · intro p' hp' e
      exact hQr p p' hp' (e ▸ hrd)

theorem read_on {m : ℕ} {gs : List Gate} {o : ℕ} {f : (Fin m → Bool) → Bool}
    {P : Set (Fin m → Bool)} (hcl : CleanL m gs) (hev : ∀ x ∈ P, vl gs x o = f x) (i : Fin m)
    (Q : Finset ℕ) (hQr : ∀ q p, p ∈ Q → ¬ Reads gs q (m + p)) (ho : o ≠ (i : ℕ))
    (hoQ : ∀ p ∈ Q, o ≠ m + p)
    (hd : ∃ x ∈ P, Function.update x i (!x i) ∈ P ∧
      f (Function.update x i (!x i)) ≠ f x) :
    ∃ q, Reads gs q i ∧ q ∉ Q := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx, hx', hne⟩ := hd
  apply hne
  rw [← hev _ hx, ← hev _ hx']
  exact agree_upd hcl i Q hno hQr x _ o ho hoQ

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc
open Inl.Loc.Removal

theorem vin {m : ℕ} (gs : List Gate) (x : Fin m → Bool) (v : Fin m) : vl gs x (v : ℕ) = x v :=
  vl_input gs x v v.isLt

def OneOr (gs : List Gate) (i : ℕ) : Prop :=
  ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ g.op = GateOp.or ∧ ∀ q', Reads gs q' i ↔ q' = q

structure Legs {m : ℕ} (f : (Fin m → Bool) → Bool) (B : Finset (Fin m)) (l : Fin m → Fin m) :
    Prop where
  inj : ∀ b ∈ B, ∀ b' ∈ B, l b = l b' → b = b'
  dep : ∀ D ⊆ B, ∀ b ∈ B, b ∉ D → ∃ x ∈ PL (D.image l),
    Function.update x (l b) (!x (l b)) ∈ PL (D.image l) ∧
      f (Function.update x (l b) (!x (l b))) ≠ f x
  fls : ∃ x ∈ PL (B.image l), f x = false

section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {B : Finset (Fin m)} {l : Fin m → Fin m}

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

theorem two_form {e : Finset (Fin n)} (h : e.card = 2) {v : Fin n} (hv : v ∈ e) :
    ∃ a, a ≠ v ∧ e = {a, v} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y, hxy.symm, Finset.pair_comm _ _⟩
  · exact ⟨x, hxy, rfl⟩

def IsLeg (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) : Prop :=
  e.card = 2 ∧ ∃ v ∈ e, Priv H v e

theorem leg_form {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} (hl : IsLeg H e) {a : Fin n}
    (ha : a ∈ e) (hna : ¬ Priv H a e) : ∃ p, p ≠ a ∧ e = {a, p} ∧ Priv H p e := by
  obtain ⟨h2, v, hv, hpv⟩ := hl
  have hva : v ≠ a := fun h => hna (h ▸ hpv)
  obtain ⟨a', _, he⟩ := two_form h2 hv
  have : a = a' := by
    rw [he] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h
    · exact h
    · exact absurd h.symm hva
  subst this
  exact ⟨v, hva, he, hpv⟩

theorem find_ml {H : Finset (Finset (Fin n))} (hH : HF H) (hne : H.Nonempty)
    (hS : ∀ a, ({a} : Finset (Fin n)) ∉ H)
    (hP : ∀ e ∈ H, ∀ v ∈ e, Priv H v e → ¬ (3 ≤ e.card ∨ ∃ w ∈ e, w ≠ v ∧ Priv H w e))
    (hL : ∀ a l l' : Fin n, l ≠ l' → a ≠ l → a ≠ l' → ({a, l} : Finset (Fin n)) ∈ H →
      ({a, l'} : Finset (Fin n)) ∈ H → Priv H l {a, l} → Priv H l' {a, l'} → False) :
    ∃ e2 ∈ H, ∃ B : Finset (Fin n), B ⊆ e2 ∧ B.Nonempty ∧ ∃ l : Fin n → Fin n,
      (∀ b ∈ B, ({b, l b} : Finset (Fin n)) ∈ H) ∧ (∀ b ∈ B, b ≠ l b) ∧
      (∀ b ∈ B, Priv H (l b) {b, l b}) ∧
      (∀ b ∈ B, ∀ e ∈ H, b ∈ e → e = e2 ∨ e = {b, l b}) ∧ (∀ b ∈ B, l b ∉ e2) ∧
      e2.card ≤ B.card + 1 := by
  classical
  have hc2 : ∀ e ∈ H, 2 ≤ e.card := by
    intro e he
    obtain ⟨u, hu⟩ := hH.ne e he
    by_contra hlt
    have : e.card = 1 := by have := Finset.card_pos.2 ⟨u, hu⟩; omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 this
    exact hS a he
  set Hm := H.filter (fun e => ¬ IsLeg H e) with hHm
  have hHmne : Hm.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ e ∈ H, IsLeg H e := fun e he => by
      by_contra h
      have : e ∈ Hm := Finset.mem_filter.2 ⟨he, h⟩
      rw [hemp] at this
      simp at this
    obtain ⟨e, he⟩ := hne
    obtain ⟨h2, v, hv, hpv⟩ := hall e he
    obtain ⟨a, hav, rfl⟩ := two_form h2 hv
    have hna : ¬ Priv H a {a, v} := fun hpa =>
      hP _ he v hv hpv (Or.inr ⟨a, by simp, hav, hpa⟩)
    have hna' := hna
    unfold Priv at hna'
    push Not at hna'
    obtain ⟨e', he', hae', hne'⟩ := hna'
    obtain ⟨p, hpa, rfl, hpp⟩ := leg_form (hall e' he') hae'
      (fun hp => hne' (hp _ he (by simp)).symm)
    have hvp : v ≠ p := by
      rintro rfl
      exact hne' (hpv _ he' (by simp))
    exact hL a v p hvp hav hpa.symm he he' hpv hpp
  obtain ⟨e2, he2m, -, hmeet⟩ := (hH.subset (Finset.filter_subset _ _)).leaf hHmne
  have he2 : e2 ∈ H := (Finset.mem_filter.1 he2m).1
  have hnl : ¬ IsLeg H e2 := (Finset.mem_filter.1 he2m).2
  set B := e2.filter (fun u => u ∉ V (Hm.erase e2)) with hBdef
  have hcard : e2.card ≤ B.card + 1 := by
    have h1 : (e2.filter (fun u => u ∈ V (Hm.erase e2))).card + B.card = e2.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (e2.filter (fun u => u ∈ V (Hm.erase e2))).card ≤ 1 :=
      Finset.card_le_one.2 (fun u hu w hw => hmeet u (Finset.mem_filter.1 hu).1 w
        (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2)
    omega
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]
    have := hc2 e2 he2
    omega
  have hbnp : ∀ b ∈ B, ¬ Priv H b e2 := by
    intro b hb hpb
    have hbe := (Finset.mem_filter.1 hb).1
    rcases Nat.lt_or_ge e2.card 3 with hlt | hge
    · exact hnl ⟨by have := hc2 e2 he2; omega, b, hbe, hpb⟩
    · exact hP e2 he2 b hbe hpb (Or.inl hge)
  have hother_leg : ∀ b ∈ B, ∀ e ∈ H, b ∈ e → e ≠ e2 →
      ∃ p, p ≠ b ∧ e = {b, p} ∧ Priv H p e := by
    intro b hb e he hbe hne2
    have heL : IsLeg H e := by
      by_contra hnot
      have : e ∈ Hm.erase e2 := Finset.mem_erase.2 ⟨hne2, Finset.mem_filter.2 ⟨he, hnot⟩⟩
      exact (Finset.mem_filter.1 hb).2 (mem_V.2 ⟨e, this, hbe⟩)
    exact leg_form heL hbe (fun hp => hne2 (hp e2 he2 (Finset.mem_filter.1 hb).1).symm)
  have hex : ∀ b, ∃ p, b ∈ B → p ≠ b ∧ ({b, p} : Finset (Fin n)) ∈ H ∧ Priv H p {b, p} := by
    intro b
    by_cases hb : b ∈ B
    · have := hbnp b hb
      unfold Priv at this
      push Not at this
      obtain ⟨e, he, hbe, hne2⟩ := this
      obtain ⟨p, hpb, rfl, hpp⟩ := hother_leg b hb e he hbe hne2
      exact ⟨p, fun _ => ⟨hpb, he, hpp⟩⟩
    · exact ⟨b, fun h => absurd h hb⟩
  choose l hl using hex
  refine ⟨e2, he2, B, Finset.filter_subset _ _, hBne, l, fun b hb => (hl b hb).2.1,
    fun b hb => (hl b hb).1.symm, fun b hb => (hl b hb).2.2, ?_, ?_, hcard⟩
  · intro b hb e he hbe
    by_cases hne2 : e = e2
    · exact Or.inl hne2
    · right
      obtain ⟨p, hpb, rfl, hpp⟩ := hother_leg b hb e he hbe hne2
      by_contra hpl
      have hpl' : l b ≠ p := fun h => hpl (by rw [h])
      exact hL b (l b) p hpl' (hl b hb).1.symm hpb.symm (hl b hb).2.1 he (hl b hb).2.2 hpp
  · intro b hb hle
    have := (hl b hb).2.2 e2 he2 hle
    apply hnl
    rw [this]
    exact ⟨Finset.card_pair (hl b hb).1.symm, l b, by simp, (hl b hb).2.2⟩

theorem anti_of_HF {H : Finset (Finset (Fin n))} (hH : HF H) (h2 : ∀ e ∈ H, 2 ≤ e.card) :
    Anti H := by
  intro e₁ h₁ e₂ h₂ hsub
  by_contra hne
  obtain ⟨u, hu, w, hw, huw⟩ := (Finset.one_lt_card (s := e₁)).1 (by have := h2 e₁ h₁; omega)
  exact huw (hH.linear e₁ h₁ e₂ h₂ hne u w hu (hsub hu) hw (hsub hw))

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Loc

variable {n : ℕ}

def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ (∀ g ∈ gs, g.op ≠ GateOp.not) ∧
    gs.length ≤ s ∧ out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

theorem bld_mono {F : (Fin n → Bool) → Bool} {s s' : ℕ} (h : Bld n F s) (hs : s ≤ s') :
    Bld n F s' := by
  intro m hm
  obtain ⟨gs, out, ok, nn, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, nn, le_trans len hs, ho, ev⟩

theorem bld_congr {F H : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s)
    (e : ∀ x, F x = H x) : Bld n H s := by
  intro m hm
  obtain ⟨gs, out, ok, nn, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, nn, len, ho, fun w hw => by rw [ev w hw, e]⟩

theorem bld_var (i : Fin n) : Bld n (fun x => x i) 0 := by
  intro m hm
  refine ⟨[], i, by simp, by simp, le_rfl, by simp; omega, ?_⟩
  intro w _
  simp [wiresFrom]

theorem bld_bin (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (c : Bool → Bool → Bool) (hc : ∀ a b, op.eval [a, b] = c a b)
    {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1) (h2 : Bld n H s2) :
    Bld n (fun x => c (F x) (H x)) (s1 + s2 + 1) := by
  intro m hm
  obtain ⟨gs1, o1, ok1, nn1, len1, ho1, ev1⟩ := h1 m hm
  obtain ⟨gs2, o2, ok2, nn2, len2, ho2, ev2⟩ := h2 (m + gs1.length) (by omega)
  refine ⟨gs1 ++ gs2 ++ [⟨op, [o1, o2]⟩], m + gs1.length + gs2.length, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact ok1 g hg
    · exact ok2 g hg
    · subst hg; rcases hop with h | h <;> simp [Ok, h]
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact nn1 g hg
    · exact nn2 g hg
    · subst hg; rcases hop with h | h <;> simp [h]
  · simp; omega
  · simp; omega
  · intro w hw
    rw [wiresFrom_append, wiresFrom_append]
    set v := wiresFrom gs1 w with hv
    have lv : v.length = m + gs1.length := by rw [hv, length_wiresFrom, hw]
    set u := wiresFrom gs2 v with hu
    have lu : u.length = m + gs1.length + gs2.length := by rw [hu, length_wiresFrom, lv]
    have step : wiresFrom [⟨op, [o1, o2]⟩] u
        = u ++ [op.eval ([o1, o2].map fun i => u.getD i false)] := rfl
    rw [step, ← lu, getD_snoc_eq]
    simp only [List.map_cons, List.map_nil, hc]
    have e1 : u.getD o1 false = F (fun i => w.getD i false) := by
      rw [hu, getD_wiresFrom _ _ _ (by omega), hv, ev1 w hw]
    have e2 : u.getD o2 false = H (fun i => w.getD i false) := by
      rw [hu, ev2 v lv]
      congr 1
      funext i
      rw [hv, getD_wiresFrom _ _ _ (by have := i.2; omega)]
    rw [e1, e2]

theorem bld_or {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x || H x) (s1 + s2 + 1) :=
  bld_bin GateOp.or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_and {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x && H x) (s1 + s2 + 1) :=
  bld_bin GateOp.and (Or.inl rfl) (· && ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_allList (vs : List (Fin n)) : ∀ v : Fin n,
    Bld n (fun x => (v :: vs).all fun j => x j) vs.length := by
  induction vs with
  | nil => intro v; exact bld_congr (bld_var v) (by intro x; simp)
  | cons w ws ih =>
    intro v
    have := bld_and (bld_var v) (ih w)
    refine bld_congr (bld_mono this (by simp)) ?_
    intro x
    simp

theorem bld_allFinset (S : Finset (Fin n)) (hS : S.Nonempty) :
    Bld n (fun x => decide (∀ v ∈ S, x v = true)) (S.card - 1) := by
  obtain ⟨v, vs, hl⟩ : ∃ v vs, S.toList = v :: vs := by
    cases h : S.toList with
    | nil => simp at h; exact absurd h hS.ne_empty
    | cons v vs => exact ⟨v, vs, rfl⟩
  have hc : S.card = vs.length + 1 := by rw [← Finset.length_toList, hl]; rfl
  refine bld_congr (bld_mono (bld_allList vs v) (by omega)) ?_
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hl, List.all_eq_true]
  simp

theorem bld_orFin {ι : Type} [DecidableEq ι] (F : ι → (Fin n → Bool) → Bool) (c : ι → ℕ) :
    ∀ E : Finset ι, E.Nonempty → (∀ i ∈ E, Bld n (F i) (c i)) →
      Bld n (fun x => decide (∃ i ∈ E, F i x = true)) (∑ i ∈ E, c i + E.card - 1) := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro h; simp at h
  | @insert i E hiE ih =>
    intro _ hF
    have hFi := hF i (Finset.mem_insert_self _ _)
    by_cases hE : E.Nonempty
    · have := bld_or hFi (ih hE (fun j hj => hF j (Finset.mem_insert_of_mem hj)))
      refine bld_congr (bld_mono this ?_) ?_
      · rw [Finset.sum_insert hiE, Finset.card_insert_of_notMem hiE]
        have := hE.card_pos
        omega
      · intro x
        rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      refine bld_congr (bld_mono hFi (by simp)) ?_
      intro x
      simp

theorem bld_star (t : Fin n) (E : Finset (Finset (Fin n))) (hE : E.Nonempty)
    (ht : ∀ e ∈ E, t ∈ e) :
    Bld n (fun x => decide (∃ e ∈ E, ∀ v ∈ e, x v = true)) (∑ e ∈ E, (e.card - 1)) := by
  classical
  by_cases hsing : ∃ e ∈ E, e.erase t = ∅
  · obtain ⟨e0, he0, h0⟩ := hsing
    refine bld_congr (bld_mono (bld_var t) (Nat.zero_le _)) ?_
    intro x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro hx
      refine ⟨e0, he0, fun v hv => ?_⟩
      by_cases hvt : v = t
      · rw [hvt]; exact hx
      · have : v ∈ e0.erase t := Finset.mem_erase.2 ⟨hvt, hv⟩
        rw [h0] at this
        simp at this
    · rintro ⟨e, he, hx⟩
      exact hx t (ht e he)
  · push Not at hsing
    have hand : ∀ e ∈ E, Bld n (fun x => decide (∀ v ∈ e.erase t, x v = true))
        (e.card - 2) := by
      intro e he
      refine bld_mono (bld_allFinset _ (hsing e he)) ?_
      rw [Finset.card_erase_of_mem (ht e he)]
      omega
    have hor := bld_orFin (fun e x => decide (∀ v ∈ e.erase t, x v = true)) (fun e => e.card - 2)
      E hE hand
    have := bld_and (bld_var t) hor
    have hsum : ∑ e ∈ E, (e.card - 2) + E.card = ∑ e ∈ E, (e.card - 1) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have := (hsing e he).card_pos
      rw [Finset.card_erase_of_mem (ht e he)] at this
      omega
    refine bld_congr (bld_mono this ?_) ?_
    · have := hE.card_pos
      omega
    · intro x
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨hxt, e, he, hx⟩
        rw [decide_eq_true_iff] at hx
        refine ⟨e, he, fun v hv => ?_⟩
        by_cases hvt : v = t
        · rw [hvt]; exact hxt
        · exact hx v (Finset.mem_erase.2 ⟨hvt, hv⟩)
      · rintro ⟨e, he, hx⟩
        exact ⟨hx t (ht e he), e, he, by
          rw [decide_eq_true_iff]
          exact fun v hv => hx v (Finset.mem_of_mem_erase hv)⟩

theorem bld_cover : ∀ (T : Finset (Fin n)) (H : Finset (Finset (Fin n))), H.Nonempty →
    (∀ e ∈ H, ∃ t ∈ T, t ∈ e) →
    Bld n (fun x => decide (∃ e ∈ H, ∀ v ∈ e, x v = true)) (wt H + T.card - 1) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro H hH hc
    obtain ⟨e, he⟩ := hH
    obtain ⟨t, ht, _⟩ := hc e he
    simp at ht
  | @insert t T0 htT ih =>
    intro H hH hc
    set E1 := H.filter (fun e => t ∈ e) with hE1
    set E2 := H.filter (fun e => t ∉ e) with hE2
    have hwt : wt H = ∑ e ∈ E1, (e.card - 1) + wt E2 := by
      unfold wt
      exact (Finset.sum_filter_add_sum_filter_not H (fun e => t ∈ e) _).symm
    have hcard : (insert t T0).card = T0.card + 1 := Finset.card_insert_of_notMem htT
    have c2 : ∀ e ∈ E2, ∃ t' ∈ T0, t' ∈ e := by
      intro e he
      rw [hE2, Finset.mem_filter] at he
      obtain ⟨t', ht', hte⟩ := hc e he.1
      rcases Finset.mem_insert.1 ht' with h | h
      · subst h; exact absurd hte he.2
      · exact ⟨t', h, hte⟩
    have key : ∀ x : Fin n → Bool, decide (∃ e ∈ H, ∀ v ∈ e, x v = true)
        = (decide (∃ e ∈ E1, ∀ v ∈ e, x v = true) ||
          decide (∃ e ∈ E2, ∀ v ∈ e, x v = true)) := by
      intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_iff, hE1, hE2, Finset.mem_filter]
      constructor
      · rintro ⟨e, he, hx⟩
        by_cases hte : t ∈ e
        · exact Or.inl ⟨e, ⟨he, hte⟩, hx⟩
        · exact Or.inr ⟨e, ⟨he, hte⟩, hx⟩
      · rintro (⟨e, ⟨he, _⟩, hx⟩ | ⟨e, ⟨he, _⟩, hx⟩) <;> exact ⟨e, he, hx⟩
    by_cases h1 : E1.Nonempty <;> by_cases h2 : E2.Nonempty
    · have hst := bld_star t E1 h1 (fun e he => (Finset.mem_filter.1 he).2)
      have := bld_or hst (ih E2 h2 c2)
      have hT0 : 0 < T0.card := by
        obtain ⟨e, he⟩ := h2
        obtain ⟨t', ht', _⟩ := c2 e he
        exact Finset.card_pos.2 ⟨t', ht'⟩
      refine bld_congr (bld_mono this (by omega)) (fun x => (key x).symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      have hst := bld_star t E1 h1 (fun e he => (Finset.mem_filter.1 he).2)
      refine bld_congr (bld_mono hst ?_) ?_
      · rw [hwt, h2]; simp only [wt, Finset.sum_empty, add_zero]; omega
      · intro x
        rw [key x, h2]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have := ih E2 h2 c2
      refine bld_congr (bld_mono this ?_) ?_
      · rw [hwt, h1]; simp; omega
      · intro x
        rw [key x, h1]
        simp
    · exfalso
      obtain ⟨e, he⟩ := hH
      by_cases hte : t ∈ e
      · exact h1 ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
      · exact h2 ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩

theorem hf_iff_leaf (H : Finset (Finset (Fin n))) :
    HF H ↔ (∀ e ∈ H, e.Nonempty) ∧ ∀ H' ⊆ H, H'.Nonempty → ∃ e ∈ H',
      ∀ u ∈ e, ∀ w ∈ e, u ∈ V (H'.erase e) → w ∈ V (H'.erase e) → u = w := by
  constructor
  · intro hH
    refine ⟨hH.ne, fun H' hsub hne => ?_⟩
    obtain ⟨e, he, -, hm⟩ := (hH.subset hsub).leaf hne
    exact ⟨e, he, hm⟩
  · rintro ⟨hne, hleaf⟩
    suffices ∀ N (H : Finset (Finset (Fin n))), H.card = N → (∀ e ∈ H, e.Nonempty) →
        (∀ H' ⊆ H, H'.Nonempty → ∃ e ∈ H',
          ∀ u ∈ e, ∀ w ∈ e, u ∈ V (H'.erase e) → w ∈ V (H'.erase e) → u = w) → HF H from
      this _ H rfl hne hleaf
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro H hN hne hleaf
    by_cases h0 : H.Nonempty
    · obtain ⟨e, he, hm⟩ := hleaf H (subset_refl _) h0
      have hlt : (H.erase e).card < N := by
        rw [← hN, Finset.card_erase_of_mem he]
        have := Finset.card_pos.2 h0
        omega
      have hK : HF (H.erase e) := ih _ hlt _ rfl
        (fun e' he' => hne e' (Finset.mem_of_mem_erase he'))
        (fun H' hs hne' => hleaf H' (hs.trans (Finset.erase_subset _ _)) hne')
      have := HF.add hK (hne e he) (Finset.notMem_erase e H) hm
      rwa [Finset.insert_erase he] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at h0
      subst h0
      exact HF.empty

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

theorem size_monoN {n : ℕ} {f : (Fin n → Bool) → Bool} {s s' : ℕ} (h : HasCircuitSize n f s)
    (hs : s ≤ s') : HasCircuitSize n f s' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hs, h3⟩

theorem vandN {m : ℕ} {gs : List Gate} (h : CleanL m gs) {q : ℕ} {g : Gate}
    (hg : gs[q]? = some g) (hop : g.op = GateOp.and) {j k : ℕ} (hin : g.inputs = [j, k])
    (x : Fin m → Bool) : vl gs x (m + q) = (vl gs x j && vl gs x k) := by
  rw [vl_gate gs h x q g hg, hin, hop]; simp [GateOp.eval]

theorem vorN {m : ℕ} {gs : List Gate} (h : CleanL m gs) {q : ℕ} {g : Gate}
    (hg : gs[q]? = some g) (hop : g.op = GateOp.or) {j k : ℕ} (hin : g.inputs = [j, k])
    (x : Fin m → Bool) : vl gs x (m + q) = (vl gs x j || vl gs x k) := by
  rw [vl_gate gs h x q g hg, hin, hop]; simp [GateOp.eval]

theorem vnotN {m : ℕ} {gs : List Gate} (h : CleanL m gs) {q : ℕ} {g : Gate}
    (hg : gs[q]? = some g) (hop : g.op = GateOp.not) {j : ℕ} (hin : g.inputs = [j])
    (x : Fin m → Bool) : vl gs x (m + q) = !vl gs x j :=
  vl_not gs h x q g hg j hop hin

theorem agree_single {m : ℕ} {gs : List Gate} (hcl : CleanL m gs) (i : Fin m) (q : ℕ)
    (hq : ∀ q', Reads gs q' i → q' = q) (x : Fin m → Bool) (c : Bool) :
    ∀ j, j ≠ (i : ℕ) →
      (j < m + q ∨ vl gs (Function.update x i c) (m + q) = vl gs x (m + q)) →
      vl gs (Function.update x i c) j = vl gs x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hji hor
    by_cases hjm : j < m
    · rw [vl_input _ _ _ hjm, vl_input _ _ _ hjm]
      have : (⟨j, hjm⟩ : Fin m) ≠ i := fun e => hji (by rw [← e])
      rw [Function.update_of_ne this]
    by_cases hjl : m + gs.length ≤ j
    · rw [vl_beyond _ _ _ hjl, vl_beyond _ _ _ hjl]
    obtain ⟨p, rfl⟩ : ∃ p, j = m + p := ⟨j - m, by omega⟩
    by_cases hpq : p = q
    · subst hpq
      rcases hor with h | h
      · omega
      · exact h
    have hpl : p < gs.length := by omega
    have hg := Removal.getD_eq hpl
    rw [vl_gate gs hcl _ p _ hg, vl_gate gs hcl _ p _ hg]
    congr 1
    apply List.map_congr_left
    intro a ha
    have hrd : Reads gs p a := ⟨_, hg, ha⟩
    have hal := reads_lt hcl hrd
    refine ih a hal ?_ ?_
    · intro e
      exact hpq (hq p (e ▸ hrd))
    · rcases hor with h | h
      · left; omega
      · right; exact h

def CW {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) (w : ℕ) : Prop :=
  ∃ c : Bool, ∀ x ∈ P, vl gs x w = c

open Classical in
noncomputable def SC {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) : Finset ℕ :=
  (Finset.range gs.length).filter (fun p => CW gs P (m + p) ∨ ∃ w, Reads gs p w ∧ CW gs P w)

theorem mem_SC {m : ℕ} {gs : List Gate} {P : Set (Fin m → Bool)} {p : ℕ} :
    p ∈ SC gs P ↔ p < gs.length ∧ (CW gs P (m + p) ∨ ∃ w, Reads gs p w ∧ CW gs P w) := by
  classical
  unfold SC
  rw [Finset.mem_filter, Finset.mem_range]

theorem alias_of_cw {m : ℕ} {gs : List Gate} (hcl : CleanL m gs) {P : Set (Fin m → Bool)}
    {p w : ℕ} (hr : Reads gs p w) (hw : CW gs P w) :
    CW gs P (m + p) ∨ ∃ t, t < m + p ∧ ∀ x ∈ P, vl gs x (m + p) = vl gs x t := by
  obtain ⟨g, hg, hin⟩ := hr
  obtain ⟨c, hc⟩ := hw
  rcases hcl p g hg with ⟨hop, j, hj, hjk⟩ | ⟨hop, j, k, hj, hk, hjk⟩
  · left
    rw [hjk] at hin
    simp only [List.mem_singleton] at hin
    rw [hin] at hc
    exact ⟨!c, fun x hx => by rw [vnotN hcl hg hop hjk, hc x hx]⟩
  · rw [hjk] at hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hop with hop | hop
    · have hv := fun x => vandN hcl hg hop hjk x
      rcases hin with e | e
      · rw [e] at hc
        cases c
        · left; exact ⟨false, fun x hx => by rw [hv, hc x hx]; simp⟩
        · right; exact ⟨k, hk, fun x hx => by rw [hv, hc x hx]; simp⟩
      · rw [e] at hc
        cases c
        · left; exact ⟨false, fun x hx => by rw [hv, hc x hx]; simp⟩
        · right; exact ⟨j, hj, fun x hx => by rw [hv, hc x hx]; simp⟩
    · have hv := fun x => vorN hcl hg hop hjk x
      rcases hin with e | e
      · rw [e] at hc
        cases c
        · right; exact ⟨k, hk, fun x hx => by rw [hv, hc x hx]; simp⟩
        · left; exact ⟨true, fun x hx => by rw [hv, hc x hx]; simp⟩
      · rw [e] at hc
        cases c
        · right; exact ⟨j, hj, fun x hx => by rw [hv, hc x hx]; simp⟩
        · left; exact ⟨true, fun x hx => by rw [hv, hc x hx]; simp⟩

open Classical in
noncomputable def ctgt {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) (t0 : ℕ) (c0 : Bool)
    (p : ℕ) : Option ℕ :=
  if ∀ x ∈ P, vl gs x (m + p) = c0 then some t0
  else if ∀ x ∈ P, vl gs x (m + p) = !c0 then none
  else if h : ∃ t, t < m + p ∧ ∀ x ∈ P, vl gs x (m + p) = vl gs x t then some (Classical.choose h)
  else none

theorem closure_remove {m : ℕ} {gs : List Gate} (hcl : CleanL m gs) (o : ℕ)
    (hol : o < m + gs.length) (P : Set (Fin m → Bool)) (t0 : ℕ) (ht0 : t0 < m) (c0 : Bool)
    (hc0 : ∀ x ∈ P, vl gs x t0 = c0) (ho : ¬ ∀ x ∈ P, vl gs x o = !c0) :
    ∃ (gs' : List Gate) (o' : ℕ), CleanL m gs' ∧ gs'.length + (SC gs P).card ≤ gs.length ∧
      ∀ x ∈ P, vl gs' x o' = vl gs x o := by
  classical
  have hR : Removable m gs o P (SC gs P) (ctgt gs P t0 c0) := by
    intro p hp
    obtain ⟨hpl, hpc⟩ := mem_SC.1 hp
    refine ⟨hpl, ?_⟩
    by_cases h1 : ∀ x ∈ P, vl gs x (m + p) = c0
    · left
      refine ⟨t0, ?_, by omega, fun x hx => by rw [h1 x hx, hc0 x hx]⟩
      unfold ctgt
      rw [ite_eq_left h1]
    by_cases h2 : ∀ x ∈ P, vl gs x (m + p) = !c0
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold ctgt
        rw [ite_eq_right h1, ite_eq_left h2]
      · intro e
        exact ho (e ▸ h2)
      · intro q hq
        exact mem_SC.2 ⟨reads_len hq, Or.inr ⟨m + p, hq, !c0, h2⟩⟩
      · intro q _ hqt
        unfold ctgt at hqt
        by_cases a1 : ∀ x ∈ P, vl gs x (m + q) = c0
        · rw [ite_eq_left a1] at hqt
          have := Option.some.inj hqt
          omega
        rw [ite_eq_right a1] at hqt
        by_cases a2 : ∀ x ∈ P, vl gs x (m + q) = !c0
        · rw [ite_eq_left a2] at hqt
          cases hqt
        rw [ite_eq_right a2] at hqt
        by_cases a3 : ∃ t, t < m + q ∧ ∀ x ∈ P, vl gs x (m + q) = vl gs x t
        · rw [dite_eq_left a3] at hqt
          have hch := (Classical.choose_spec a3).2
          rw [Option.some.inj hqt] at hch
          exact a2 (fun x hx => by rw [hch x hx, h2 x hx])
        · rw [dite_eq_right a3] at hqt
          cases hqt
    · left
      have hncw : ¬ CW gs P (m + p) := by
        rintro ⟨c, hc⟩
        by_cases hcc : c = c0
        · exact h1 (hcc ▸ hc)
        · have hcn : c = !c0 := by cases c <;> cases c0 <;> simp_all
          exact h2 (hcn ▸ hc)
      have h3 : ∃ t, t < m + p ∧ ∀ x ∈ P, vl gs x (m + p) = vl gs x t := by
        rcases hpc with h | ⟨w, hr, hw⟩
        · exact absurd h hncw
        · rcases alias_of_cw hcl hr hw with h | h
          · exact absurd h hncw
          · exact h
      refine ⟨Classical.choose h3, ?_, (Classical.choose_spec h3).1,
        (Classical.choose_spec h3).2⟩
      unfold ctgt
      rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
  obtain ⟨gs', r, hcl', _, hlen, _, hval⟩ :=
    Removal.ToolRemoval_proof m gs o P (SC gs P) (ctgt gs P t0 c0) hcl hR
  obtain ⟨_, hv⟩ := hval o hol (fun p hp hn => by
    rcases (hR p hp).2 with ⟨j, hj, _⟩ | ⟨_, h, _⟩
    · rw [hn] at hj; cases hj
    · exact h)
  exact ⟨gs', r o, hcl', hlen, hv⟩

theorem restrict_oneN {m : ℕ} (gs : List Gate) (o : ℕ) (hcl : CleanL m gs) (i : Fin m)
    (b : Bool)
    (hnc : ∃ x y : Fin m → Bool,
      vl gs (Function.update x i b) o ≠ vl gs (Function.update y i b) o) :
    HasCircuitSize m (fun x => vl gs (Function.update x i b) o) gs.length := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨s', hs', h⟩ := Inl.Readers.save n (fun x => vl gs x o)
      gs o hcl (fun _ => rfl) i b hnc ∅ (by simp)
    exact size_monoN h (by omega)

theorem restrict_setN {m : ℕ} (g : (Fin m → Bool) → Bool) :
    ∀ (L : Finset (Fin m)) (gs : List Gate) (o : ℕ), CleanL m gs →
    (∀ x ∈ PL L, vl gs x o = g x) → (∀ x, ∀ i ∈ L, g (Function.update x i true) = g x) →
    (∃ x y, x ∈ PL L ∧ y ∈ PL L ∧ g x ≠ g y) → HasCircuitSize m g gs.length := by
  classical
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro gs o hmc hev _ _
    have h := has_of_clean m gs o hmc
    have e : (fun x => vl gs x o) = g := funext fun x => hev x (fun i hi => by simp at hi)
    rwa [e] at h
  | insert i L hiL ih =>
    intro gs o hmc hev hinv hw
    have hmemP : ∀ x ∈ PL L, Function.update x i true ∈ PL (insert i L) := by
      intro x hx j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp
      · by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact hx j hj
    have hh : ∀ x ∈ PL L, vl gs (Function.update x i true) o = g x := by
      intro x hx
      rw [hev _ (hmemP x hx), hinv x i (Finset.mem_insert_self _ _)]
    obtain ⟨x, y, hx, hy, hxy⟩ := hw
    have hxL := PL_mono (Finset.subset_insert i L) hx
    have hyL := PL_mono (Finset.subset_insert i L) hy
    have hR := restrict_oneN gs o hmc i true
      ⟨x, y, by rw [hh x hxL, hh y hyL]; exact hxy⟩
    obtain ⟨gs1, o1, hL1, hlen1⟩ := exists_least m _ _
      ⟨x, y, by show vl gs _ o ≠ vl gs _ o; rw [hh x hxL, hh y hyL]; exact hxy⟩ hR
    have := ih gs1 o1 hL1.hcl (fun z hz => by rw [hL1.hev z]; exact hh z hz)
      (fun z j hj => hinv z j (Finset.mem_insert_of_mem hj)) ⟨x, y, hxL, hyL, hxy⟩
    exact size_monoN this hlen1

theorem kill_twoN {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hL : Least m f gs o) (i : Fin m)
    (hnc0 : NC (fun x => f (Function.update x i false)))
    (hcase : (∃ q1 q2, q1 ≠ q2 ∧ Reads gs q1 i ∧ Reads gs q2 i) ∨
      (∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ g.op ≠ GateOp.or ∧ (i : ℕ) ∈ g.inputs)) :
    ∃ s', s' + 2 ≤ gs.length ∧ HasCircuitSize m (fun x => f (Function.update x i false)) s' := by
  classical
  set P : Set (Fin m → Bool) := {x | x i = false} with hP
  have hmem : ∀ x : Fin m → Bool, Function.update x i false ∈ P := fun x => by simp [hP]
  have hncf : ∃ x y : Fin m → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc0
    exact ⟨_, _, h⟩
  have hci : ∀ x ∈ P, vl gs x i = false := fun x hx => by rw [vin]; exact hx
  have hcwi : CW gs P i := ⟨false, hci⟩
  have hol : o < m + gs.length := Removal.out_lt (fun x => hL.hev x) hncf
  have ho : ¬ ∀ x ∈ P, vl gs x o = !false := by
    intro h
    obtain ⟨x, y, hxy⟩ := hnc0
    apply hxy
    show f _ = f _
    rw [← hL.hev, ← hL.hev, h _ (hmem x), h _ (hmem y)]
  obtain ⟨gs', o', hcl', hlen, hv⟩ := closure_remove hL.hcl o hol P i i.isLt false hci ho
  have h2 : 2 ≤ (SC gs P).card := by
    rcases hcase with ⟨q1, q2, hne, h1, h2⟩ | ⟨q, g, hg, hop, hin⟩
    · have hs : ({q1, q2} : Finset ℕ) ⊆ SC gs P := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact mem_SC.2 ⟨reads_len h1, Or.inr ⟨_, h1, hcwi⟩⟩
        · rw [Finset.mem_singleton] at hp
          subst hp
          exact mem_SC.2 ⟨reads_len h2, Or.inr ⟨_, h2, hcwi⟩⟩
      have := Finset.card_le_card hs
      rwa [Finset.card_pair hne] at this
    · have hrq : Reads gs q i := ⟨g, hg, hin⟩
      have hql := reads_len hrq
      have hqc : CW gs P (m + q) := by
        rcases hL.hcl q g hg with ⟨hop', j, hj, hjk⟩ | ⟨hop', j, k, hj, hk, hjk⟩
        · rw [hjk] at hin
          simp only [List.mem_singleton] at hin
          exact ⟨true, fun x hx => by rw [vnotN hL.hcl hg hop' hjk, ← hin, hci x hx]; rfl⟩
        · have hand : g.op = GateOp.and := by
            rcases hop' with h | h
            · exact h
            · exact absurd h hop
          rw [hjk] at hin
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
          refine ⟨false, fun x hx => ?_⟩
          rw [vandN hL.hcl hg hand hjk]
          rcases hin with e | e <;> (rw [← e, hci x hx]; simp)
      have hoq : o ≠ m + q := by
        intro e
        obtain ⟨c, hc⟩ := hqc
        obtain ⟨x, y, hxy⟩ := hnc0
        apply hxy
        show f _ = f _
        rw [← hL.hev, ← hL.hev, e, hc _ (hmem x), hc _ (hmem y)]
      obtain ⟨q', hqq', hq'⟩ := hL.live hncf q hql hoq
      have hs : ({q, q'} : Finset ℕ) ⊆ SC gs P := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact mem_SC.2 ⟨hql, Or.inr ⟨_, hrq, hcwi⟩⟩
        · rw [Finset.mem_singleton] at hp
          subst hp
          exact mem_SC.2 ⟨reads_len hq', Or.inr ⟨_, hq', hqc⟩⟩
      have := Finset.card_le_card hs
      rwa [Finset.card_pair (by omega)] at this
  have hval : ∀ x : Fin m → Bool,
      vl gs' (Function.update x i false) o' = f (Function.update x i false) := fun x => by
    rw [hv _ (hmem x), hL.hev]
  have hres := restrict_oneN gs' o' hcl' i false (by
    obtain ⟨x, y, hxy⟩ := hnc0
    exact ⟨x, y, by rw [hval, hval]; exact hxy⟩)
  have e : (fun x => vl gs' (Function.update x i false) o')
      = fun x => f (Function.update x i false) := funext hval
  rw [e] at hres
  exact ⟨gs'.length, by omega, hres⟩

section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {B : Finset (Fin m)} {l : Fin m → Fin m}

theorem key_other (hl : Legs f B l) {gs : List Gate} {o : ℕ} (hcl : CleanL m gs)
    (hev : ∀ x, vl gs x o = f x) {b : Fin m} (hb : b ∈ B) {q : ℕ} {g : Gate}
    (hg : gs[q]? = some g) (hor : g.op = GateOp.or)
    (huniq : ∀ q', Reads gs q' (l b) ↔ q' = q) {w : ℕ} (hw : w ∈ g.inputs)
    (hwi : w ≠ ((l b : Fin m) : ℕ))
    (hw1 : ∀ x ∈ PL (B.image l), vl gs x w = true) : False := by
  classical
  obtain ⟨x, hx, hx', hne⟩ :=
    hl.dep (B.erase b) (Finset.erase_subset _ _) b hb (Finset.notMem_erase b B)
  obtain ⟨xf, hxf, hfxf⟩ := hl.fls
  have ho : o ≠ ((l b : Fin m) : ℕ) := by
    intro e
    have := hev xf
    rw [e, vin, hxf (l b) (Finset.mem_image_of_mem l hb), hfxf] at this
    cases this
  have hwq : w < m + q := (hcl q g hg).lt w hw
  have hu : ∀ q', Reads gs q' (l b) → q' = q := fun q' h => (huniq q').1 h
  have hwt : ∀ y ∈ PL ((B.erase b).image l), vl gs y w = true := by
    intro y hy
    have h1 := agree_single hcl (l b) q hu y true w hwi (Or.inl hwq)
    rw [← h1]
    apply hw1
    intro j hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hj
    by_cases hdb : d = b
    · subst hdb; simp
    · have hne' : l d ≠ l b := fun e => hdb (hl.inj d hd b hb e)
      rw [Function.update_of_ne hne']
      exact hy _ (Finset.mem_image_of_mem l (Finset.mem_erase.2 ⟨hdb, hd⟩))
  have hq1 : ∀ y ∈ PL ((B.erase b).image l), vl gs y (m + q) = true := by
    intro y hy
    rcases hcl q g hg with ⟨hn, _⟩ | ⟨_, j, k, _, _, hjk⟩
    · rw [hor] at hn; cases hn
    · rw [vorN hcl hg hor hjk]
      rw [hjk] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e <;> (rw [← e, hwt y hy]; simp)
  apply hne
  rw [← hev, ← hev]
  exact agree_single hcl (l b) q hu x (!x (l b)) o ho (Or.inr (by rw [hq1 _ hx', hq1 _ hx]))

theorem count_two (hl : Legs f B l) {gs : List Gate} {o : ℕ} (hL : Least m f gs o)
    (hncf : ∃ x y : Fin m → Bool, f x ≠ f y) (hinv : ∀ b ∈ B, OneOr gs (l b)) :
    2 * B.card ≤ (SC gs (PL (B.image l))).card := by
  classical
  have : Inhabited Gate := ⟨Removal.g0⟩
  set P := PL (B.image l) with hP
  have hcl := hL.hcl
  obtain ⟨xf, hxf, hfxf⟩ := hl.fls
  choose! qf gf hgf horf huf using hinv
  have hq1 : ∀ b ∈ B, ∀ x ∈ P, vl gs x (m + qf b) = true := by
    intro b hb x hx
    obtain ⟨g', hg', hin⟩ : Reads gs (qf b) (l b) := (huf b hb (qf b)).2 rfl
    have hg'' : g' = gf b := Option.some.inj (hg'.symm.trans (hgf b hb))
    rw [hg''] at hin
    rcases hcl _ _ (hgf b hb) with ⟨hn, _⟩ | ⟨_, j, k, _, _, hjk⟩
    · rw [horf b hb] at hn; cases hn
    · rw [vorN hcl (hgf b hb) (horf b hb) hjk]
      rw [hjk] at hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with e | e <;>
        (rw [← e, vin, hx _ (Finset.mem_image_of_mem l hb)]; simp)
  have hinj : ∀ b ∈ B, ∀ b' ∈ B, qf b = qf b' → b = b' := by
    intro b hb b' hb' e
    by_contra hbb
    obtain ⟨g', hg', hin⟩ : Reads gs (qf b) (l b') := by
      rw [e]; exact (huf b' hb' _).2 rfl
    have hg'' : g' = gf b := Option.some.inj (hg'.symm.trans (hgf b hb))
    rw [hg''] at hin
    exact key_other hl hcl hL.hev hb (hgf b hb) (horf b hb) (huf b hb) hin
      (fun e' => hbb (hl.inj b' hb' b hb (Fin.ext e')).symm)
      (fun x hx => by rw [vin]; exact hx _ (Finset.mem_image_of_mem l hb'))
  set G : Finset ℕ := B.image qf with hG
  have hGc : G.card = B.card :=
    Finset.card_image_of_injOn (fun b hb b' hb' e => hinj b hb b' hb' e)
  set K1 : Finset ℕ :=
    (Finset.range gs.length).filter (fun p => ∀ x ∈ P, vl gs x (m + p) = true) with hK1
  have hGK : G ⊆ K1 := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (reads_len ((huf b hb _).2 rfl)), hq1 b hb⟩
  set Y : Finset ℕ := (Finset.range gs.length).filter
    (fun p => p ∉ G ∧ ∃ v ∈ K1, Reads gs p (m + v)) with hY
  have hrd : ∀ v ∈ K1, ∃ p, p ∈ Y ∧ Reads gs p (m + v) := by
    intro v hv
    obtain ⟨hvl, hv1⟩ := Finset.mem_filter.1 hv
    rw [Finset.mem_range] at hvl
    have hov : o ≠ m + v := by
      intro e
      have := hL.hev xf
      rw [e, hv1 xf hxf, hfxf] at this
      cases this
    obtain ⟨p, _, hp⟩ := hL.live hncf v hvl hov
    refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (reads_len hp), ?_, v, hv, hp⟩, hp⟩
    intro hpG
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hpG
    obtain ⟨g', hg', hin⟩ := hp
    have hg'' : g' = gf b := Option.some.inj (hg'.symm.trans (hgf b hb))
    rw [hg''] at hin
    exact key_other hl hcl hL.hev hb (hgf b hb) (horf b hb) (huf b hb) hin
      (by have := (l b).isLt; omega) hv1
  choose! ρ hρY hρr using hrd
  have hfib : ∀ p ∈ Y,
      (K1.filter (fun v => ρ v = p)).card ≤ 1 + (if p ∈ K1 then 1 else 0) := by
    intro p hpY
    have hpl : p < gs.length := Finset.mem_range.1 (Finset.mem_filter.1 hpY).1
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨_, Removal.getD_eq hpl⟩
    have hmem : ∀ v ∈ K1.filter (fun v => ρ v = p), m + v ∈ g.inputs := by
      intro v hv
      obtain ⟨hvK, hvp⟩ := Finset.mem_filter.1 hv
      obtain ⟨g', hg', hin⟩ := hρr v hvK
      rw [hvp] at hg'
      have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
      rwa [hgg] at hin
    have hone : ∀ v ∈ K1.filter (fun v => ρ v = p), ∀ x ∈ P, vl gs x (m + v) = true :=
      fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
    rcases hcl p g hg with ⟨hop, j, hj, hjk⟩ | ⟨hop, j, k, hj, hk, hjk⟩
    · have : (K1.filter (fun v => ρ v = p)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have h1 := hmem a ha
        have h2 := hmem b hb
        rw [hjk] at h1 h2
        simp only [List.mem_singleton] at h1 h2
        omega
      omega
    · by_cases hpK : p ∈ K1
      · rw [ite_eq_left hpK]
        have hsub : K1.filter (fun v => ρ v = p) ⊆ {j - m, k - m} := by
          intro v hv
          have h1 := hmem v hv
          rw [hjk] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [ite_eq_right hpK]
        have : (K1.filter (fun v => ρ v = p)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          by_contra hab
          apply hpK
          have h1 := hmem a ha
          have h2 := hmem b hb
          have ha1 := hone a ha
          have hb1 := hone b hb
          rw [hjk] at h1 h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hpl, fun x hx => ?_⟩
          have hj1 : vl gs x j = true := by
            rcases h1 with e | e
            · rw [← e]; exact ha1 x hx
            · rcases h2 with e' | e'
              · rw [← e']; exact hb1 x hx
              · omega
          have hk1 : vl gs x k = true := by
            rcases h1 with e | e
            · rcases h2 with e' | e'
              · omega
              · rw [← e']; exact hb1 x hx
            · rw [← e]; exact ha1 x hx
          rcases hop with hop | hop
          · rw [vandN hcl hg hop hjk, hj1, hk1]; rfl
          · rw [vorN hcl hg hop hjk, hj1, hk1]; rfl
        omega
  have hsum : K1.card = ∑ p ∈ Y, (K1.filter (fun v => ρ v = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun v hv => hρY v hv)
  have hle : K1.card ≤ Y.card + (Y.filter (· ∈ K1)).card := by
    rw [hsum]
    calc ∑ p ∈ Y, (K1.filter (fun v => ρ v = p)).card
        ≤ ∑ p ∈ Y, (1 + if p ∈ K1 then 1 else 0) := Finset.sum_le_sum hfib
      _ = Y.card + (Y.filter (· ∈ K1)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        exact (Finset.card_filter _ _).symm
  have hYK : Y.filter (· ∈ K1) ⊆ K1 \ G := by
    intro p hp
    obtain ⟨hpY, hpK⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_sdiff.2 ⟨hpK, (Finset.mem_filter.1 hpY).2.1⟩
  have h1 := Finset.card_le_card hYK
  have h2 := Finset.card_sdiff_add_card_eq_card hGK
  have hsubS : G ∪ Y ⊆ SC gs P := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have := Finset.mem_filter.1 (hGK hp)
      exact mem_SC.2 ⟨Finset.mem_range.1 this.1, Or.inl ⟨true, this.2⟩⟩
    · obtain ⟨hpl, _, v, hv, hr⟩ := Finset.mem_filter.1 hp
      exact mem_SC.2 ⟨Finset.mem_range.1 hpl,
        Or.inr ⟨m + v, hr, true, (Finset.mem_filter.1 hv).2⟩⟩
  have hdisj : Disjoint G Y := by
    rw [Finset.disjoint_left]
    intro p hp hpY
    exact (Finset.mem_filter.1 hpY).2.1 hp
  have h3 := Finset.card_le_card hsubS
  rw [Finset.card_union_of_disjoint hdisj] at h3
  omega

theorem ml_coreN {gs : List Gate} {o : ℕ} (hL : Least m f gs o) (hl : Legs f B l)
    (hBne : B.Nonempty) (htru : ∃ x ∈ PL (B.image l), f x = true)
    (hnc0 : ∀ b ∈ B, NC (fun x => f (Function.update x (l b) false))) :
    (∃ b ∈ B, ∃ s', s' + 2 ≤ gs.length ∧
      HasCircuitSize m (fun x => f (Function.update x (l b) false)) s') ∨
    (∃ (G : List Gate) (o' : ℕ), CleanL m G ∧ (∀ x ∈ PL (B.image l), vl G x o' = f x) ∧
      G.length + 2 * B.card ≤ gs.length) := by
  classical
  have hcl := hL.hcl
  have hev := hL.hev
  obtain ⟨xf, hxf, hfxf⟩ := hl.fls
  obtain ⟨xt, hxt, hfxt⟩ := htru
  have hncf : ∃ x y : Fin m → Bool, f x ≠ f y := ⟨xt, xf, by rw [hfxt, hfxf]; simp⟩
  by_cases hc1 : ∃ b ∈ B, (∃ q1 q2, q1 ≠ q2 ∧ Reads gs q1 (l b) ∧ Reads gs q2 (l b)) ∨
      (∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ g.op ≠ GateOp.or ∧
        ((l b : Fin m) : ℕ) ∈ g.inputs)
  · obtain ⟨b, hb, hcase⟩ := hc1
    exact Or.inl ⟨b, hb, kill_twoN hL (l b) (hnc0 b hb) hcase⟩
  · right
    have hinv : ∀ b ∈ B, OneOr gs (l b) := by
      intro b hb
      have ho : o ≠ ((l b : Fin m) : ℕ) := by
        intro e
        have := hev xf
        rw [e, vin, hxf (l b) (Finset.mem_image_of_mem l hb), hfxf] at this
        cases this
      obtain ⟨q, hq, -⟩ := read_on hcl (P := Set.univ) (fun x _ => hev x) (l b) ∅ (by simp) ho
        (by simp) (by
          obtain ⟨x, _, _, hx⟩ := hl.dep ∅ (Finset.empty_subset _) b hb (Finset.notMem_empty b)
          exact ⟨x, trivial, trivial, hx⟩)
      obtain ⟨g, hg, hin⟩ := hq
      have hop : g.op = GateOp.or := by
        by_contra h
        exact hc1 ⟨b, hb, Or.inr ⟨q, g, hg, h, hin⟩⟩
      refine ⟨q, g, hg, hop, fun q' => ⟨fun h => ?_, fun h => h ▸ ⟨g, hg, hin⟩⟩⟩
      by_contra hne
      exact hc1 ⟨b, hb, Or.inl ⟨q', q, hne, h, ⟨g, hg, hin⟩⟩⟩
    have hcount := count_two hl hL hncf hinv
    obtain ⟨b0, hb0⟩ := hBne
    have hol : o < m + gs.length := Removal.out_lt (fun x => hev x) hncf
    obtain ⟨G, o', hclG, hlen, hv⟩ := closure_remove hcl o hol (PL (B.image l)) (l b0)
      (l b0).isLt true (fun x hx => by rw [vin]; exact hx _ (Finset.mem_image_of_mem l hb0))
      (fun h => by
        have := h xt hxt
        rw [hev, hfxt] at this
        simp at this)
    exact ⟨G, o', hclG, fun x hx => by rw [hv x hx, hev], by omega⟩

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

theorem t1_stepN {f : (Fin n → Bool) → Bool} {p : Fin n} {b : Bool} {s : ℕ} (hd : Dep f p)
    (hnc : NC (fun x => f (Function.update x p b))) (h : HasCircuitSize n f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun x => f (Function.update x p b)) s' := by
  have hpos := pos_of_dep hd hnc h
  obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
  exact ⟨s0, le_rfl, t1_full n f p b s0 hd hnc h⟩

def GoalN (H : Finset (Finset (Fin n))) : Prop :=
  ∀ k s : ℕ, (∀ T, Cov H T → k ≤ T.card) → HasCircuitSize n (fH H) s → wt H + k ≤ s + 1

def IHypN (H : Finset (Finset (Fin n))) : Prop :=
  ∀ H' : Finset (Finset (Fin n)), sz H' < sz H → HF H' → Anti H' → GoalN H'

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def Ign (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n)) : Prop :=
  ∀ x x' : Fin n → Bool, (∀ v, v ∉ U → x v = x' v) → ∀ z, h x z = h x' z

noncomputable def sub (h : (Fin n → Bool) → Bool → Bool) (H : Finset (Finset (Fin n))) :
    (Fin n → Bool) → Bool := fun x => h x (fH H x)

def tr (U : Finset (Fin n)) (x0 x : Fin n → Bool) : Fin n → Bool :=
  fun u => if u ∈ U then x u else x0 u

theorem tr_in (U : Finset (Fin n)) (x0 x : Fin n → Bool) {u : Fin n} (hu : u ∈ U) :
    tr U x0 x u = x u := by simp [tr, hu]

theorem tr_out (U : Finset (Fin n)) (x0 x : Fin n → Bool) {u : Fin n} (hu : u ∉ U) :
    tr U x0 x u = x0 u := by simp [tr, hu]

theorem fH_congr (H : Finset (Finset (Fin n))) {x x' : Fin n → Bool}
    (hx : ∀ v ∈ V H, x v = x' v) : fH H x = fH H x' := by
  rw [Bool.eq_iff_iff, fH_true, fH_true]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun v hv => by rw [← hx v (mem_V.2 ⟨e, he, hv⟩)]; exact h v hv⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, fun v hv => by rw [hx v (mem_V.2 ⟨e, he, hv⟩)]; exact h v hv⟩

section
variable {h : (Fin n → Bool) → Bool → Bool} {U : Finset (Fin n)} {x0 : Fin n → Bool}

theorem sub_tr (hI : Ign h U) {H : Finset (Finset (Fin n))} (hV : V H ⊆ U)
    (x0 x : Fin n → Bool) : sub h H (tr U x0 x) = h x0 (fH H x) := by
  unfold sub
  rw [fH_congr H (x := tr U x0 x) (x' := x) (fun v hv => tr_in U x0 x (hV hv))]
  exact hI _ _ (fun v hv => tr_out U x0 x hv) _

theorem tr_upd (U : Finset (Fin n)) (x0 x : Fin n → Bool) {u : Fin n} (hu : u ∈ U) (b : Bool) :
    tr U x0 (Function.update x u b) = Function.update (tr U x0 x) u b := by
  funext w
  by_cases hw : w = u
  · subst hw
    rw [tr_in U x0 _ hu, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hw]
    by_cases hwU : w ∈ U
    · rw [tr_in U x0 _ hwU, tr_in U x0 _ hwU, Function.update_of_ne hw]
    · rw [tr_out U x0 _ hwU, tr_out U x0 _ hwU]

theorem tr_PL (U : Finset (Fin n)) (x0 : Fin n → Bool) {L : Finset (Fin n)} (hL : L ⊆ U)
    {x : Fin n → Bool} (hx : x ∈ PL L) : tr U x0 x ∈ PL L := by
  intro i hi
  rw [tr_in U x0 x (hL hi)]
  exact hx i hi

theorem h_inj (hx0 : h x0 false ≠ h x0 true) {a b : Bool} (hab : a ≠ b) :
    h x0 a ≠ h x0 b := by
  cases a <;> cases b
  · exact absurd rfl hab
  · exact hx0
  · exact hx0.symm
  · exact absurd rfl hab

theorem sub_dep (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) {H : Finset (Finset (Fin n))}
    (hV : V H ⊆ U) {v : Fin n} (hv : v ∈ U) (hd : Dep (fH H) v) : Dep (sub h H) v := by
  obtain ⟨x, hx⟩ := hd
  refine ⟨tr U x0 x, ?_⟩
  rw [tr_in U x0 x hv, ← tr_upd U x0 x hv, sub_tr hI hV, sub_tr hI hV]
  exact h_inj hx0 hx

theorem sub_nc (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) {H : Finset (Finset (Fin n))}
    (hV : V H ⊆ U) (hnc : NC (fH H)) : NC (sub h H) := by
  obtain ⟨x, y, hxy⟩ := hnc
  exact ⟨tr U x0 x, tr U x0 y, by rw [sub_tr hI hV, sub_tr hI hV]; exact h_inj hx0 hxy⟩

theorem sub_upd (hI : Ign h U) {H H' : Finset (Finset (Fin n))} {v : Fin n} (hv : v ∈ U)
    {b : Bool} (hf : (fun x => fH H (Function.update x v b)) = fH H') :
    (fun x => sub h H (Function.update x v b)) = sub h H' := by
  funext x
  have e : fH H (Function.update x v b) = fH H' x := congrFun hf x
  show h (Function.update x v b) (fH H (Function.update x v b)) = h x (fH H' x)
  rw [e]
  exact hI _ _ (fun w hw => Function.update_of_ne (fun (e : w = v) => hw (by rw [e]; exact hv)) _ _) _

theorem sub_t1 (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) {H H' : Finset (Finset (Fin n))}
    (hV : V H ⊆ U) (hV' : V H' ⊆ U) {v : Fin n} (hv : v ∈ U) {b : Bool}
    (hd : Dep (fH H) v) (hf : (fun x => fH H (Function.update x v b)) = fH H')
    (hnc : NC (fH H')) {s : ℕ} (hs : HasCircuitSize n (sub h H) s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (sub h H') s' := by
  have hf' := sub_upd (h := h) hI hv hf
  have hnc' : NC (fun x => sub h H (Function.update x v b)) := by
    rw [hf']
    exact sub_nc hI hx0 hV' hnc
  obtain ⟨s', hs', h'⟩ := t1_stepN (sub_dep hI hx0 hV hv hd) hnc' hs
  rw [hf'] at h'
  exact ⟨s', hs', h'⟩

theorem del_edgeS (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) {H : Finset (Finset (Fin n))}
    (hA : Anti H) (hne : ∀ e ∈ H, e.Nonempty) (hV : V H ⊆ U) {e : Finset (Fin n)} (he : e ∈ H)
    {i : Fin n} (hi : i ∈ e) (hp : Priv H i e) (hH : (H.erase e).Nonempty) {s : ℕ}
    (hs : HasCircuitSize n (sub h H) s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (sub h (H.erase e)) s' := by
  have hf : (fun x => fH H (Function.update x i false)) = fH (H.erase e) := by
    funext x
    rw [fH_upd_false, filter_priv H i e hi hp]
  exact sub_t1 hI hx0 hV ((V_mono (Finset.erase_subset _ _)).trans hV)
    (hV (mem_V.2 ⟨e, he, hi⟩)) (fH_dep H hA e he i hi) hf
    (fH_nc _ hH (fun e' he' => hne e' (Finset.mem_of_mem_erase he'))) hs

def GoalS (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ k s : ℕ, (∀ T, Cov H T → k ≤ T.card) → HasCircuitSize n (sub h H) s →
    ∃ a ∈ U, ∃ s0, HasCircuitSize n (fun x => h x (x a)) s0 ∧ wt H + k + s0 ≤ s + 1

def IHypS (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ H' : Finset (Finset (Fin n)), sz H' < sz H → HF H' → Anti H' → H'.Nonempty → V H' ⊆ U →
    GoalS h U H'

theorem step_singleS (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true)
    {H : Finset (Finset (Fin n))} (ih : IHypS h U H) (hH : HF H) (hA : Anti H) (hV : V H ⊆ U)
    {a : Fin n} (ha : {a} ∈ H) (hne : (H.erase {a}).Nonempty) : GoalS h U H := by
  intro k s hk hs
  have hpa : Priv H a {a} := fun e' he' hae' =>
    (hA {a} ha e' he' (Finset.singleton_subset_iff.2 hae')).symm
  obtain ⟨s', hs', h'⟩ := del_edgeS hI hx0 hA hH.ne hV ha (Finset.mem_singleton_self a) hpa hne hs
  have hsz : sz (H.erase {a}) < sz H := by rw [sz_erase ha]; simp
  obtain ⟨c, hc, s0, h0, hle⟩ := ih _ hsz (hH.subset (Finset.erase_subset _ _))
    (anti_sub hA (Finset.erase_subset _ _)) hne ((V_mono (Finset.erase_subset _ _)).trans hV)
    (k - 1) s' (cov_erase (Finset.mem_singleton_self a) hk) h'
  have hwt := wt_erase (H := H) ha
  simp only [Finset.card_singleton, Nat.sub_self, zero_add] at hwt
  exact ⟨c, hc, s0, h0, by omega⟩

theorem step_pvS (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true)
    {H : Finset (Finset (Fin n))} (ih : IHypS h U H) (hH : HF H) (hA : Anti H) (hV : V H ⊆ U)
    {e : Finset (Fin n)} (he : e ∈ H) {v : Fin n} (hv : v ∈ e) (hp : Priv H v e)
    (hc : 3 ≤ e.card ∨ ∃ w ∈ e, w ≠ v ∧ Priv H w e) : GoalS h U H := by
  classical
  intro k s hk hs
  have h2 : 2 ≤ e.card := by
    rcases hc with h3 | ⟨w, hw, hwv, _⟩
    · omega
    · exact Finset.one_lt_card.2 ⟨w, hw, v, hv, hwv⟩
  have hns : ∀ e' ∈ H, e' ≠ e → ¬ e.erase v ⊆ e' := by
    intro e' he' hne hsub
    rcases hc with h3 | ⟨w, hw, hwv, hpw⟩
    · have : 1 < (e.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      obtain ⟨u1, h1, u2, h2', h12⟩ := Finset.one_lt_card.1 this
      exact h12 (hH.linear e he e' he' (Ne.symm hne) u1 u2 (Finset.mem_of_mem_erase h1) (hsub h1)
        (Finset.mem_of_mem_erase h2') (hsub h2'))
    · exact hne (hpw e' he' (hsub (Finset.mem_erase.2 ⟨hwv, hw⟩)))
  have hnot : e.erase v ∉ H.erase e := fun hmem =>
    hns _ (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem) (subset_refl _)
  have hne' : (e.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
  set H' := insert (e.erase v) (H.erase e) with hH'
  have hHF : HF H' := hH.shrink he hne' hnot
  have hA' : Anti H' := by
    intro e₁ h₁ e₂ h₂ hsub
    rcases Finset.mem_insert.1 h₁ with h1 | h1 <;> rcases Finset.mem_insert.1 h₂ with h2 | h2
    · rw [h1, h2]
    · exfalso
      rw [h1] at hsub
      exact hns e₂ (Finset.mem_of_mem_erase h2) (Finset.ne_of_mem_erase h2) hsub
    · exfalso
      rw [h2] at hsub
      exact Finset.ne_of_mem_erase h1
        (hA e₁ (Finset.mem_of_mem_erase h1) e he (hsub.trans (Finset.erase_subset _ _)))
    · exact hA e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2) hsub
  have hV' : V H' ⊆ U := by
    intro u hu
    obtain ⟨e', he', hue'⟩ := mem_V.1 hu
    rcases Finset.mem_insert.1 he' with h1 | h1
    · rw [h1] at hue'
      exact hV (mem_V.2 ⟨e, he, Finset.mem_of_mem_erase hue'⟩)
    · exact hV (mem_V.2 ⟨e', Finset.mem_of_mem_erase h1, hue'⟩)
  have hf : (fun x => fH H (Function.update x v true)) = fH H' := funext (fH_upd_true H he hp)
  obtain ⟨s', hs', h'⟩ := sub_t1 hI hx0 hV hV' (hV (mem_V.2 ⟨e, he, hv⟩))
    (fH_dep H hA e he v hv) hf (fH_nc H' (Finset.insert_nonempty _ _) hHF.ne) hs
  have hcov : ∀ T, Cov H' T → k ≤ T.card := by
    intro T hT
    apply hk
    intro e' he'
    by_cases hee : e' = e
    · subst hee
      obtain ⟨u, hu, huT⟩ := hT _ (Finset.mem_insert_self _ _)
      exact ⟨u, Finset.mem_of_mem_erase hu, huT⟩
    · exact hT e' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hee, he'⟩))
  have hsz : sz H' < sz H := by
    rw [sz_erase he]
    unfold sz
    rw [hH', Finset.sum_insert hnot, Finset.card_erase_of_mem hv]
    omega
  obtain ⟨c, hcU, s0, h0, hle⟩ := ih H' hsz hHF hA' (Finset.insert_nonempty _ _) hV' k s' hcov h'
  have hw1 := wt_erase (H := H) he
  have hw2 : wt H' = (e.card - 1 - 1) + wt (H.erase e) := by
    unfold wt
    rw [hH', Finset.sum_insert hnot, Finset.card_erase_of_mem hv]
  exact ⟨c, hcU, s0, h0, by omega⟩

theorem step_leg0S (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true)
    {H : Finset (Finset (Fin n))} (ih : IHypS h U H) (hH : HF H) (hA : Anti H) (hV : V H ⊆ U)
    {a l l' : Fin n} (hll : l ≠ l') (hal : a ≠ l) (hal' : a ≠ l') (h1 : {a, l} ∈ H)
    (h2 : {a, l'} ∈ H) (hp1 : Priv H l {a, l}) (hp2 : Priv H l' {a, l'}) : GoalS h U H := by
  classical
  intro k s hk hs
  have hlegs : ({a, l'} : Finset (Fin n)) ≠ {a, l} := by
    intro e
    have : l ∈ ({a, l'} : Finset (Fin n)) := by rw [e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hal h.symm
    · exact hll h
  have hne : (H.erase {a, l}).Nonempty := ⟨_, Finset.mem_erase.2 ⟨hlegs, h2⟩⟩
  obtain ⟨s', hs', h'⟩ := del_edgeS hI hx0 hA hH.ne hV h1 (by simp) hp1 hne hs
  have hcov : ∀ T, Cov (H.erase {a, l}) T → k ≤ T.card := by
    intro T hT
    obtain ⟨u, hu, huT⟩ := hT _ (Finset.mem_erase.2 ⟨hlegs, h2⟩)
    by_cases haT : a ∈ T
    · apply hk
      intro e he
      by_cases hee : e = {a, l}
      · subst hee; exact ⟨a, by simp, haT⟩
      · exact hT e (Finset.mem_erase.2 ⟨hee, he⟩)
    · have hul : u = l' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact absurd huT haT
        · rfl
      subst hul
      have hc : Cov H (insert a (T.erase u)) := by
        intro e he
        by_cases hae : a ∈ e
        · exact ⟨a, hae, Finset.mem_insert_self _ _⟩
        · have hee : e ≠ {a, l} := by rintro rfl; exact hae (by simp)
          obtain ⟨v, hv, hvT⟩ := hT e (Finset.mem_erase.2 ⟨hee, he⟩)
          have hvu : v ≠ u := by
            rintro rfl
            have := hp2 e he hv
            subst this
            exact hae (by simp)
          exact ⟨v, hv, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvu, hvT⟩)⟩
      have := hk _ hc
      have := Finset.card_insert_le a (T.erase u)
      have := Finset.card_erase_of_mem huT
      have := Finset.card_pos.2 ⟨u, huT⟩
      omega
  have hsz : sz (H.erase {a, l}) < sz H := by
    rw [sz_erase h1, Finset.card_pair hal]; omega
  obtain ⟨c, hcU, s0, h0, hle⟩ := ih _ hsz (hH.subset (Finset.erase_subset _ _))
    (anti_sub hA (Finset.erase_subset _ _)) hne ((V_mono (Finset.erase_subset _ _)).trans hV)
    k s' hcov h'
  have hw := wt_erase (H := H) h1
  rw [Finset.card_pair hal] at hw
  exact ⟨c, hcU, s0, h0, by omega⟩

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Loc

def ren (n L a o : ℕ) (i : ℕ) : ℕ := if i < n then (if i = a then o else i) else i + L

def renG (n L a o : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (ren n L a o)⟩

theorem ren_a {n L a o i : ℕ} (h1 : i < n) (h2 : i = a) : ren n L a o i = o := by
  subst h2
  simp [ren, h1]

theorem ren_in {n L a o i : ℕ} (h1 : i < n) (h2 : i ≠ a) : ren n L a o i = i := by
  simp [ren, h1, h2]

theorem ren_gate {n L a o i : ℕ} (h1 : ¬ i < n) : ren n L a o i = i + L := by
  simp [ren, h1]

theorem ren_getD (n L a o : ℕ) (W X' : List Bool) (hW : W.length = n + L) (hX : X'.length = n)
    (ho : o < n + L)
    (hval : ∀ i, i < n → W.getD (ren n L a o i) false = X'.getD i false) (G : List Bool) (i : ℕ) :
    (W ++ G).getD (ren n L a o i) false = (X' ++ G).getD i false := by
  by_cases hi : i < n
  · have h1 : ren n L a o i < W.length := by
      by_cases hia : i = a
      · rw [ren_a hi hia]; omega
      · rw [ren_in hi hia]; omega
    rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (by omega), hval i hi]
  · have h1 : ren n L a o i = i + L := ren_gate hi
    rw [h1, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

theorem ren_fold (n L a o : ℕ) (W X' : List Bool) (hW : W.length = n + L) (hX : X'.length = n)
    (ho : o < n + L)
    (hval : ∀ i, i < n → W.getD (ren n L a o i) false = X'.getD i false) :
    ∀ (gs : List Gate) (G : List Bool), ∃ G' : List Bool,
      wiresFrom (gs.map (renG n L a o)) (W ++ G) = W ++ G' ∧
        wiresFrom gs (X' ++ G) = X' ++ G' := by
  intro gs
  induction gs with
  | nil => intro G; exact ⟨G, rfl, rfl⟩
  | cons g gs ih =>
    intro G
    obtain ⟨G', h1, h2⟩ := ih (G ++ [g.op.eval (g.inputs.map fun i => (X' ++ G).getD i false)])
    have hv : (renG n L a o g).op.eval ((renG n L a o g).inputs.map fun i => (W ++ G).getD i false)
        = g.op.eval (g.inputs.map fun i => (X' ++ G).getD i false) := by
      simp only [renG, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact ren_getD n L a o W X' hW hX ho hval G i
    refine ⟨G', ?_, ?_⟩
    · show wiresFrom (gs.map (renG n L a o)) ((W ++ G) ++
        [(renG n L a o g).op.eval ((renG n L a o g).inputs.map fun i => (W ++ G).getD i false)]) = _
      rw [hv, List.append_assoc]
      exact h1
    · show wiresFrom gs ((X' ++ G) ++ [g.op.eval (g.inputs.map fun i => (X' ++ G).getD i false)])
        = _
      rw [List.append_assoc]
      exact h2

theorem comp_size {n : ℕ} {φ : (Fin n → Bool) → Bool} {s1 : ℕ} (hφ : Bld n φ s1)
    {K : (Fin n → Bool) → Bool} {s2 : ℕ} (hK : HasCircuitSize n K s2) (a : Fin n) :
    HasCircuitSize n (fun x => K (Function.update x a (φ x))) (s1 + s2) := by
  obtain ⟨gs1, o1, ok1, -, len1, ho1, ev1⟩ := hφ n le_rfl
  obtain ⟨C, ok2, hsz, hev⟩ := hK
  refine ⟨⟨gs1 ++ C.gates.map (renG n gs1.length a o1), ren n gs1.length a o1 C.output⟩,
    ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact ok1 g hg
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact ⟨(ok2 g0 hg0).1, by simpa [renG] using (ok2 g0 hg0).2⟩
  · have h2 : C.gates.length ≤ s2 := hsz
    show (gs1 ++ C.gates.map (renG n gs1.length a o1)).length ≤ s1 + s2
    rw [List.length_append, List.length_map]
    omega
  · intro x
    have hXl : (List.ofFn x).length = n := by simp
    have hWl : (wiresFrom gs1 (List.ofFn x)).length = n + gs1.length := by
      rw [length_wiresFrom, hXl]
    have hφx : (wiresFrom gs1 (List.ofFn x)).getD o1 false = φ x := by
      rw [ev1 (List.ofFn x) hXl]
      congr 1
      funext i
      simp
    have hval : ∀ i, i < n → (wiresFrom gs1 (List.ofFn x)).getD (ren n gs1.length a o1 i) false
        = (List.ofFn (Function.update x a (φ x))).getD i false := by
      intro i hi
      have e2 : (List.ofFn (Function.update x a (φ x))).getD i false
          = Function.update x a (φ x) ⟨i, hi⟩ := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [e2]
      by_cases hia : i = a
      · rw [ren_a hi hia, hφx]
        have : (⟨i, hi⟩ : Fin n) = a := Fin.ext hia
        rw [this, Function.update_self]
      · rw [ren_in hi hia, getD_wiresFrom _ _ _ (by omega)]
        have hne : (⟨i, hi⟩ : Fin n) ≠ a := fun e => hia (by rw [← e])
        rw [Function.update_of_ne hne]
        simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨G', h1, h2⟩ := ren_fold n gs1.length a o1 (wiresFrom gs1 (List.ofFn x))
      (List.ofFn (Function.update x a (φ x))) hWl (by simp) ho1 hval C.gates []
    rw [List.append_nil] at h1 h2
    have hC : C.eval (List.ofFn (Function.update x a (φ x)))
        = (List.ofFn (Function.update x a (φ x)) ++ G').getD C.output false := by
      unfold Circuit.eval
      rw [wires_eq, h2]
    show _ = K (Function.update x a (φ x))
    rw [← hev, hC]
    show (wiresFrom (gs1 ++ C.gates.map (renG n gs1.length a o1)) (List.ofFn x)).getD
      (ren n gs1.length a o1 C.output) false = _
    rw [wiresFrom_append, h1]
    exact ren_getD n gs1.length a o1 _ _ hWl (by simp) ho1 hval G' C.output

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

section
variable {h : (Fin n → Bool) → Bool → Bool} {U : Finset (Fin n)} {x0 : Fin n → Bool}

theorem legs_sub (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) {H : Finset (Finset (Fin n))}
    (hV : V H ⊆ U) {B : Finset (Fin n)} {l : Fin n → Fin n} (hlU : ∀ b ∈ B, l b ∈ U)
    (hl : Legs (fH H) B l) (htru : ∃ x ∈ PL (B.image l), fH H x = true) :
    Legs (sub h H) B l ∧ ∃ x ∈ PL (B.image l), sub h H x = true := by
  classical
  have hLU : ∀ D ⊆ B, D.image l ⊆ U := by
    intro D hD i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
    exact hlU d (hD hd)
  obtain ⟨xf, hxf, hfxf⟩ := hl.fls
  obtain ⟨xt, hxt, hfxt⟩ := htru
  have e0 : sub h H (tr U x0 xf) = h x0 false := by rw [sub_tr hI hV, hfxf]
  have e1 : sub h H (tr U x0 xt) = h x0 true := by rw [sub_tr hI hV, hfxt]
  have m0 := tr_PL U x0 (hLU B (subset_refl _)) hxf
  have m1 := tr_PL U x0 (hLU B (subset_refl _)) hxt
  have hboth : (∃ x ∈ PL (B.image l), sub h H x = false) ∧
      ∃ x ∈ PL (B.image l), sub h H x = true := by
    cases hc : h x0 false
    · have : h x0 true = true := by
        cases ht : h x0 true
        · exact absurd (hc.trans ht.symm) hx0
        · rfl
      exact ⟨⟨_, m0, e0.trans hc⟩, ⟨_, m1, e1.trans this⟩⟩
    · have : h x0 true = false := by
        cases ht : h x0 true
        · rfl
        · exact absurd (hc.trans ht.symm) hx0
      exact ⟨⟨_, m1, e1.trans this⟩, ⟨_, m0, e0.trans hc⟩⟩
  refine ⟨⟨hl.inj, ?_, hboth.1⟩, hboth.2⟩
  intro D hD b hb hbD
  obtain ⟨x, hxD, hxD', hx⟩ := hl.dep D hD b hb hbD
  have hlb := hlU b hb
  refine ⟨tr U x0 x, tr_PL U x0 (hLU D hD) hxD, ?_, ?_⟩
  · rw [tr_in U x0 x hlb, ← tr_upd U x0 x hlb]
    exact tr_PL U x0 (hLU D hD) hxD'
  · rw [tr_in U x0 x hlb, ← tr_upd U x0 x hlb, sub_tr hI hV, sub_tr hI hV]
    exact h_inj hx0 hx

theorem step_mlS (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true)
    {H : Finset (Finset (Fin n))} (ih : IHypS h U H) (hH : HF H) (hA : Anti H) (hV : V H ⊆ U)
    {e2 : Finset (Fin n)} (he2 : e2 ∈ H) {B : Finset (Fin n)} (hB : B ⊆ e2)
    (hBne : B.Nonempty) (l : Fin n → Fin n)
    (hleg : ∀ b ∈ B, ({b, l b} : Finset (Fin n)) ∈ H) (hbl : ∀ b ∈ B, b ≠ l b)
    (hlp : ∀ b ∈ B, Priv H (l b) {b, l b})
    (hbonly : ∀ b ∈ B, ∀ e ∈ H, b ∈ e → e = e2 ∨ e = {b, l b})
    (hle2 : ∀ b ∈ B, l b ∉ e2) (hcard : e2.card ≤ B.card + 1) : GoalS h U H := by
  classical
  intro k s hk hs
  have NL : ∀ d ∈ B, ∀ d' ∈ B, d ≠ l d' := fun d hd d' hd' e =>
    hle2 d' hd' (e ▸ hB hd)
  have hlegB : ∀ b ∈ B, ∀ d ∈ B, b ∈ ({d, l d} : Finset (Fin n)) → b = d := by
    intro b hb d hd hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1
    · exact h1
    · exact absurd h1 (NL b hb d hd)
  have legInj : ∀ b ∈ B, ∀ b' ∈ B, ({b, l b} : Finset (Fin n)) = {b', l b'} → b = b' := by
    intro b hb b' hb' e
    exact hlegB b hb b' hb' (by rw [← e]; simp)
  have inj : ∀ b ∈ B, ∀ b' ∈ B, l b = l b' → b = b' := by
    intro b hb b' hb' e
    have : ({b', l b'} : Finset (Fin n)) = {b, l b} :=
      hlp b hb _ (hleg b' hb') (by rw [e]; simp)
    exact (legInj b' hb' b hb this).symm
  have hsingle : ∀ b ∈ B, ({b} : Finset (Fin n)) ∉ H := by
    intro b hb hm
    have := hA {b} hm _ (hleg b hb) (by simp)
    have hl : l b ∈ ({b} : Finset (Fin n)) := by rw [this]; simp
    exact hbl b hb (Finset.mem_singleton.1 hl).symm
  have hleg_ne : ∀ b ∈ B, ({b, l b} : Finset (Fin n)) ≠ e2 := by
    intro b hb e
    exact hle2 b hb (by rw [← e]; simp)
  have hlU : ∀ b ∈ B, l b ∈ U := fun b hb => hV (mem_V.2 ⟨_, hleg b hb, by simp⟩)

  have hl0 : Legs (fH H) B l := by
    refine ⟨inj, ?_, ?_⟩
    · intro D hD b hb hbD
      set x : Fin n → Bool := fun u => decide (u ∈ insert b (D.image l)) with hx
      have hxl : x (l b) = false := by
        rw [hx, decide_eq_false_iff_not]
        intro hm
        rcases Finset.mem_insert.1 hm with h1 | h1
        · exact hbl b hb h1.symm
        · obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h1
          exact hbD (inj d (hD hd) b hb e ▸ hd)
      have hxD : x ∈ PL (D.image l) := by
        intro i hi
        rw [hx, decide_eq_true_iff]
        exact Finset.mem_insert_of_mem hi
      refine ⟨x, hxD, ?_, ?_⟩
      · intro i hi
        by_cases hil : i = l b
        · subst hil; simp [hxl]
        · rw [Function.update_of_ne hil]; exact hxD i hi
      · rw [hxl]
        have t : fH H (Function.update x (l b) (!false)) = true := by
          rw [fH_true]
          refine ⟨_, hleg b hb, fun u hu => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · rw [Function.update_of_ne (hbl u hb), hx, decide_eq_true_iff]
            exact Finset.mem_insert_self _ _
          · simp
        have f0 : fH H x = false := by
          rw [Bool.eq_false_iff, ne_eq, fH_true]
          rintro ⟨e, he, hxe⟩
          have hmem : ∀ u ∈ e, u ∈ insert b (D.image l) := fun u hu => by
            have := hxe u hu
            rwa [hx, decide_eq_true_iff] at this
          by_cases hm : ∃ u ∈ e, u ∈ D.image l
          · obtain ⟨u, hu, hui⟩ := hm
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hui
            have he' := hlp d (hD hd) e he hu
            have hdx := hmem d (by rw [he']; simp)
            rcases Finset.mem_insert.1 hdx with h1 | h1
            · exact hbD (h1 ▸ hd)
            · obtain ⟨d', hd', e'⟩ := Finset.mem_image.1 h1
              exact NL d (hD hd) d' (hD hd') e'.symm
          · push Not at hm
            have hsub : ∀ u ∈ e, u = b := by
              intro u hu
              rcases Finset.mem_insert.1 (hmem u hu) with h1 | h1
              · exact h1
              · exact absurd h1 (hm u hu)
            obtain ⟨u, hu⟩ := hH.ne e he
            have : e = {b} := Finset.eq_singleton_iff_unique_mem.2 ⟨hsub u hu ▸ hu, hsub⟩
            exact hsingle b hb (this ▸ he)
        rw [t, f0]
        simp
    · set x : Fin n → Bool := fun u => decide (u ∈ B.image l) with hx
      refine ⟨x, fun i hi => by rw [hx, decide_eq_true_iff]; exact hi, ?_⟩
      rw [Bool.eq_false_iff, ne_eq, fH_true]
      rintro ⟨e, he, hxe⟩
      obtain ⟨u, hu⟩ := hH.ne e he
      have hu' := hxe u hu
      rw [hx, decide_eq_true_iff] at hu'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hu'
      have he' := hlp d hd e he hu
      have hdx := hxe d (by rw [he']; simp)
      rw [hx, decide_eq_true_iff] at hdx
      obtain ⟨d', hd', e'⟩ := Finset.mem_image.1 hdx
      exact NL d hd d' hd' e'.symm
  have htru0 : ∃ x ∈ PL (B.image l), fH H x = true := by
    refine ⟨fun _ => true, fun _ _ => rfl, ?_⟩
    rw [fH_true]
    exact ⟨e2, he2, fun _ _ => rfl⟩
  obtain ⟨hl, htru⟩ := legs_sub hI hx0 hV hlU hl0 htru0
  have hVe : ∀ b ∈ B, V (H.erase {b, l b}) ⊆ U := fun b _ =>
    (V_mono (Finset.erase_subset _ _)).trans hV
  have hdel0 : ∀ b ∈ B,
      (fun x => fH H (Function.update x (l b) false)) = fH (H.erase {b, l b}) := by
    intro b hb
    funext x
    rw [fH_upd_false, filter_priv H (l b) _ (by simp) (hlp b hb)]
  have hdel : ∀ b ∈ B,
      (fun x => sub h H (Function.update x (l b) false)) = sub h (H.erase {b, l b}) :=
    fun b hb => sub_upd hI (hlU b hb) (hdel0 b hb)
  have hne0 : ∀ b ∈ B, (H.erase {b, l b}).Nonempty := fun b hb =>
    ⟨e2, Finset.mem_erase.2 ⟨(hleg_ne b hb).symm, he2⟩⟩
  have hnc0 : ∀ b ∈ B, NC (fun x => sub h H (Function.update x (l b) false)) := by
    intro b hb
    rw [hdel b hb]
    exact sub_nc hI hx0 (hVe b hb) (fH_nc _ (hne0 b hb)
      (fun e he => hH.ne e (Finset.mem_of_mem_erase he)))
  obtain ⟨gs, o, hL, hlen⟩ := exists_least n (sub h H) s
    (sub_nc hI hx0 hV (fH_nc H ⟨e2, he2⟩ hH.ne)) hs
  rcases ml_coreN hL hl hBne htru hnc0 with ⟨b, hb, s', hs', h'⟩ | ⟨G, o', hG, hevG, hlenG⟩
  ·
    rw [hdel b hb] at h'
    have hsz : sz (H.erase {b, l b}) < sz H := by
      rw [sz_erase (hleg b hb), Finset.card_pair (hbl b hb)]; omega
    obtain ⟨c, hcU, s0, h0, hle⟩ := ih _ hsz (hH.subset (Finset.erase_subset _ _))
      (anti_sub hA (Finset.erase_subset _ _)) (hne0 b hb) (hVe b hb) (k - 1) s'
      (cov_erase (a := b) (by simp) hk) h'
    have hw := wt_erase (hleg b hb)
    rw [Finset.card_pair (hbl b hb)] at hw
    exact ⟨c, hcU, s0, h0, by omega⟩
  ·
    set Hrest := H.filter (fun e => ∀ b ∈ B, b ∉ e) with hHrest
    set Hs := B.image (fun b => ({b} : Finset (Fin n))) with hHs
    set H2 := Hrest ∪ Hs with hH2
    have hdisj : Disjoint Hrest Hs := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he'
      exact (Finset.mem_filter.1 he).2 b hb (Finset.mem_singleton_self b)
    have hV2 : V H2 ⊆ U := by
      intro u hu
      obtain ⟨e, he, hue⟩ := mem_V.1 hu
      rcases Finset.mem_union.1 he with he | he
      · exact hV (mem_V.2 ⟨e, (Finset.mem_filter.1 he).1, hue⟩)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
        rw [Finset.mem_singleton.1 hue]
        exact hV (mem_V.2 ⟨e2, he2, hB hb⟩)
    have hagree0 : ∀ x ∈ PL (B.image l), fH H x = fH H2 x := by
      intro x hxP
      rw [Bool.eq_iff_iff, fH_true, fH_true]
      constructor
      · rintro ⟨e, he, hxe⟩
        by_cases hr : ∀ b ∈ B, b ∉ e
        · exact ⟨e, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hr⟩), hxe⟩
        · push Not at hr
          obtain ⟨b, hb, hbe⟩ := hr
          refine ⟨{b}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb), fun u hu => ?_⟩
          rw [Finset.mem_singleton.1 hu]
          exact hxe b hbe
      · rintro ⟨e, he, hxe⟩
        rcases Finset.mem_union.1 he with he | he
        · exact ⟨e, (Finset.mem_filter.1 he).1, hxe⟩
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
          refine ⟨_, hleg b hb, fun u hu => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hxe u (Finset.mem_singleton_self u)
          · exact hxP _ (Finset.mem_image_of_mem l hb)
    have hagree : ∀ x ∈ PL (B.image l), sub h H x = sub h H2 x := by
      intro x hxP
      show h x (fH H x) = h x (fH H2 x)
      rw [hagree0 x hxP]
    have hnotl : ∀ b ∈ B, ∀ e ∈ H2, l b ∉ e := by
      intro b hb e he hle
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨he, hr⟩ := Finset.mem_filter.1 he
        have := hlp b hb e he hle
        exact hr b hb (by rw [this]; simp)
      · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 he
        exact NL b' hb' b hb (Finset.mem_singleton.1 hle).symm
    have hign : ∀ x, ∀ i ∈ B.image l, sub h H2 (Function.update x i true) = sub h H2 x := by
      intro x i hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      have e : (fun x => fH H2 (Function.update x (l b) true)) = fH H2 :=
        funext fun x => fH_ignore H2 (l b) (hnotl b hb) x true
      exact congrFun (sub_upd hI (hlU b hb) e) x
    obtain ⟨xf, hxf, hfxf⟩ := hl0.fls
    have hLU : B.image l ⊆ U := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      exact hlU b hb
    have hwit : ∃ x y, x ∈ PL (B.image l) ∧ y ∈ PL (B.image l) ∧ sub h H2 x ≠ sub h H2 y := by
      refine ⟨tr U x0 (fun _ => true), tr U x0 xf, tr_PL U x0 hLU (fun _ _ => rfl),
        tr_PL U x0 hLU hxf, ?_⟩
      rw [sub_tr hI hV2, sub_tr hI hV2]
      apply h_inj hx0
      rw [← hagree0 xf hxf, hfxf]
      obtain ⟨b, hb⟩ := hBne
      have : fH H2 (fun _ => true) = true := by
        rw [fH_true]
        exact ⟨{b}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb), fun _ _ => rfl⟩
      rw [this]
      simp
    have hmono := restrict_setN (sub h H2) (B.image l) G o' hG
      (fun x hx => (hevG x hx).trans (hagree x hx)) hign hwit
    have hHF2 : HF H2 := by
      refine (hH.subset (Finset.filter_subset _ _)).add_singletons B ?_
      intro b hb hV
      obtain ⟨e, he, hbe⟩ := mem_V.1 hV
      exact (Finset.mem_filter.1 he).2 b hb hbe
    have hA2 : Anti H2 := by
      intro e₁ h₁ e₂ h₂ hsub
      rcases Finset.mem_union.1 h₁ with h₁ | h₁ <;> rcases Finset.mem_union.1 h₂ with h₂ | h₂
      · exact hA e₁ (Finset.mem_filter.1 h₁).1 e₂ (Finset.mem_filter.1 h₂).1 hsub
      · exfalso
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
        obtain ⟨he, hr⟩ := Finset.mem_filter.1 h₁
        obtain ⟨u, hu⟩ := hH.ne e₁ he
        have := Finset.mem_singleton.1 (hsub hu)
        subst this
        exact hr u hb hu
      · exfalso
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₁
        exact (Finset.mem_filter.1 h₂).2 b hb (hsub (Finset.mem_singleton_self b))
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₁
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 h₂
        rw [Finset.mem_singleton.1 (hsub (Finset.mem_singleton_self b))]
    have hne2 : H2.Nonempty := by
      obtain ⟨b, hb⟩ := hBne
      exact ⟨{b}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)⟩
    have hcov : ∀ T, Cov H2 T → k ≤ T.card := by
      intro T hT
      apply hk
      intro e he
      by_cases hr : ∀ b ∈ B, b ∉ e
      · exact hT e (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hr⟩))
      · push Not at hr
        obtain ⟨b, hb, hbe⟩ := hr
        obtain ⟨v, hv, hvT⟩ := hT {b} (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        rw [Finset.mem_singleton.1 hv] at hvT
        exact ⟨b, hbe, hvT⟩

    set Lg := B.image (fun b => ({b, l b} : Finset (Fin n))) with hLg
    have he2L : e2 ∉ Lg := by
      intro hm
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hm
      exact hleg_ne b hb e
    have hmeet : H.filter (fun e => ¬ ∀ b ∈ B, b ∉ e) = insert e2 Lg := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨he, hr⟩
        push Not at hr
        obtain ⟨b, hb, hbe⟩ := hr
        rcases hbonly b hb e he hbe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_image_of_mem _ hb)
      · rintro (rfl | hm)
        · obtain ⟨b, hb⟩ := hBne
          exact ⟨he2, fun h => h b hb (hB hb)⟩
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact ⟨hleg b hb, fun h => h b hb (by simp)⟩
    have hsumL : ∀ g : Finset (Fin n) → ℕ, ∑ e ∈ Lg, g e = ∑ b ∈ B, g {b, l b} :=
      fun g => Finset.sum_image (fun b hb b' hb' e => legInj b hb b' hb' e)
    have hc2 : ∑ b ∈ B, ({b, l b} : Finset (Fin n)).card = ∑ b ∈ B, 2 :=
      Finset.sum_congr rfl (fun b hb => Finset.card_pair (hbl b hb))
    have hc1 : ∑ b ∈ B, (({b, l b} : Finset (Fin n)).card - 1) = ∑ b ∈ B, 1 :=
      Finset.sum_congr rfl (fun b hb => by rw [Finset.card_pair (hbl b hb)])
    have hszH : sz H = sz Hrest + (e2.card + 2 * B.card) := by
      unfold sz
      rw [← Finset.sum_filter_add_sum_filter_not H (fun e => ∀ b ∈ B, b ∉ e), hmeet,
        Finset.sum_insert he2L, hsumL, hc2, Finset.sum_const, smul_eq_mul]
      ring
    have hwtH : wt H = wt Hrest + (e2.card - 1 + B.card) := by
      unfold wt
      rw [← Finset.sum_filter_add_sum_filter_not H (fun e => ∀ b ∈ B, b ∉ e), hmeet,
        Finset.sum_insert he2L, hsumL, hc1, Finset.sum_const, smul_eq_mul]
      ring
    have hs1 : ∀ g : Finset (Fin n) → ℕ, ∑ e ∈ Hs, g e = ∑ b ∈ B, g {b} :=
      fun g => Finset.sum_image (fun b _ b' _ e => Finset.singleton_injective e)
    have hszH2 : sz H2 = sz Hrest + B.card := by
      unfold sz
      rw [Finset.sum_union hdisj, hs1]
      simp
    have hwtH2 : wt H2 = wt Hrest := by
      unfold wt
      rw [Finset.sum_union hdisj, hs1]
      simp
    have hBpos := Finset.card_pos.2 hBne
    obtain ⟨c, hcU, s0, h0, hle⟩ := ih H2 (by omega) hHF2 hA2 hne2 hV2 k G.length hcov hmono
    exact ⟨c, hcU, s0, h0, by omega⟩

theorem hf_goalS (hI : Ign h U) (hx0 : h x0 false ≠ h x0 true) :
    ∀ (N : ℕ) (H : Finset (Finset (Fin n))), sz H = N → HF H → Anti H → H.Nonempty →
      V H ⊆ U → GoalS h U H := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro H hN hH hA hne hV
  have ih : IHypS h U H := fun H' hlt hH' hA' hne' hV' =>
    ihN (sz H') (hN ▸ hlt) H' rfl hH' hA' hne' hV'
  classical
  by_cases hS : ∃ a, ({a} : Finset (Fin n)) ∈ H
  · obtain ⟨a, ha⟩ := hS
    by_cases hrest : (H.erase {a}).Nonempty
    · exact step_singleS hI hx0 ih hH hA hV ha hrest
    · have hH1 : H = {{a}} := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hrest
        rcases hrest with h | h
        · exact absurd h hne.ne_empty
        · exact h
      subst hH1
      intro k s hk hs
      have hk1 := hk {a} (fun e he => by
        rw [Finset.mem_singleton] at he
        subst he
        exact ⟨a, by simp, by simp⟩)
      simp only [Finset.card_singleton] at hk1
      have hfa : sub h {{a}} = fun x => h x (x a) := by
        funext x
        show h x (fH {{a}} x) = h x (x a)
        congr 1
        rw [Bool.eq_iff_iff, fH_true]
        constructor
        · rintro ⟨e, he, hx⟩
          rw [Finset.mem_singleton] at he
          subst he
          exact hx a (Finset.mem_singleton_self a)
        · intro hx
          exact ⟨{a}, Finset.mem_singleton_self _, fun v hv => by
            rw [Finset.mem_singleton.1 hv]; exact hx⟩
      rw [hfa] at hs
      refine ⟨a, hV (mem_V.2 ⟨{a}, Finset.mem_singleton_self _, Finset.mem_singleton_self a⟩),
        s, hs, ?_⟩
      simp [wt]
      omega
  push Not at hS
  by_cases hP : ∃ e ∈ H, ∃ v ∈ e, Priv H v e ∧ (3 ≤ e.card ∨ ∃ w ∈ e, w ≠ v ∧ Priv H w e)
  · obtain ⟨e, he, v, hv, hp, hc⟩ := hP
    exact step_pvS hI hx0 ih hH hA hV he hv hp hc
  by_cases hL : ∃ a l l' : Fin n, l ≠ l' ∧ a ≠ l ∧ a ≠ l' ∧ ({a, l} : Finset (Fin n)) ∈ H ∧
      ({a, l'} : Finset (Fin n)) ∈ H ∧ Priv H l {a, l} ∧ Priv H l' {a, l'}
  · obtain ⟨a, l, l', h1, h2, h3, h4, h5, h6, h7⟩ := hL
    exact step_leg0S hI hx0 ih hH hA hV h1 h2 h3 h4 h5 h6 h7
  obtain ⟨e2, he2, B, hB, hBne, l, h1, h2, h3, h4, h5, h6⟩ := find_ml hH hne hS
    (fun e he v hv hp hc => hP ⟨e, he, v, hv, hp, hc⟩)
    (fun a l l' a1 a2 a3 a4 a5 a6 a7 => hL ⟨a, l, l', a1, a2, a3, a4, a5, a6, a7⟩)
  exact step_mlS hI hx0 ih hH hA hV he2 hB hBne l h1 h2 h3 h4 h5 h6

end

theorem subst_lower (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n)) (hI : Ign h U)
    (hE : ∃ x, h x false ≠ h x true) (H : Finset (Finset (Fin n))) (hH : HF H) (hA : Anti H)
    (hne : H.Nonempty) (hV : V H ⊆ U) (k s : ℕ)
    (hk : ∀ T : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ T) → k ≤ T.card)
    (hs : HasCircuitSize n (fun x => h x (fH H x)) s) :
    ∃ a ∈ U, ∃ s0, HasCircuitSize n (fun x => h x (x a)) s0 ∧
      ∑ e ∈ H, (e.card - 1) + k + s0 ≤ s + 1 := by
  obtain ⟨x0, hx0⟩ := hE
  exact hf_goalS hI hx0 _ H rfl hH hA hne hV k s hk hs

theorem subst_upper (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n)) (hI : Ign h U)
    (H : Finset (Finset (Fin n))) (hne : H.Nonempty) (T : Finset (Fin n))
    (hT : ∀ e ∈ H, ∃ v ∈ e, v ∈ T) (a : Fin n) (ha : a ∈ U) (s : ℕ)
    (hs : HasCircuitSize n (fun x => h x (x a)) s) :
    HasCircuitSize n (fun x => h x (fH H x)) (∑ e ∈ H, (e.card - 1) + T.card - 1 + s) := by
  have hb := bld_cover T H hne
    (fun e he => by obtain ⟨v, hv, hvT⟩ := hT e he; exact ⟨v, hvT, hv⟩)
  have hc := comp_size hb hs a
  have e : (fun x : Fin n → Bool => (fun x => h x (x a))
      (Function.update x a (decide (∃ e ∈ H, ∀ v ∈ e, x v = true)))) = fun x => h x (fH H x) := by
    funext x
    have e1 : decide (∃ e ∈ H, ∀ v ∈ e, x v = true) = fH H x := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, fH_true]
    show h (Function.update x a _) (Function.update x a _ a) = h x (fH H x)
    rw [Function.update_self, e1]
    exact hI _ _ (fun w hw => Function.update_of_ne (fun (e : w = a) => hw (by rw [e]; exact ha))
      _ _) _
  rw [e] at hc
  exact hc

theorem slot_indep (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n)) (hI : Ign h U)
    {a a' : Fin n} (ha : a ∈ U) (ha' : a' ∈ U) {s : ℕ}
    (hs : HasCircuitSize n (fun x => h x (x a)) s) : HasCircuitSize n (fun x => h x (x a')) s := by
  have hr := PermInputs.relabel_size (Equiv.swap a a') (fun x => h x (x a)) s hs
  have e : (fun x : Fin n → Bool => (fun x => h x (x a)) (x ∘ (Equiv.swap a a')))
      = fun x => h x (x a') := by
    funext x
    show h (x ∘ (Equiv.swap a a')) (x (Equiv.swap a a' a)) = h x (x a')
    rw [Equiv.swap_apply_left]
    refine hI _ _ (fun w hw => ?_) _
    have h1 : w ≠ a := fun e => hw (e ▸ ha)
    have h2 : w ≠ a' := fun e => hw (e ▸ ha')
    show x (Equiv.swap a a' w) = x w
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [e] at hr
  exact hr

end HypForest

namespace Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity HypForest

variable {n : ℕ}

theorem fH_dec (H : Finset (Finset (Fin n))) :
    (fun x : Fin n → Bool => decide (∃ e ∈ H, ∀ v ∈ e, x v = true)) = fH H := by
  funext x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, fH_true]

theorem size_up {f : (Fin n → Bool) → Bool} {s s' : ℕ} (h : HasCircuitSize n f s)
    (hs : s ≤ s') : HasCircuitSize n f s' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hs, h3⟩

theorem cyc_nat (H : Finset (Finset (Fin n)))
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)),
      Function.Injective v → Function.Injective e →
      (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False)
    (m : ℕ) (hm : 2 ≤ m) (V : ℕ → Fin n) (E : ℕ → Finset (Fin n))
    (hV : ∀ i j, i < m → j < m → V i = V j → i = j)
    (hE : ∀ i j, i < m → j < m → E i = E j → i = j)
    (h1 : ∀ i, i < m → E i ∈ H ∧ V i ∈ E i)
    (h2 : ∀ i, i + 1 < m → V (i + 1) ∈ E i)
    (h3 : V 0 ∈ E (m - 1)) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine hcyc k (fun i => V i.val) (fun i => E i.val) ?_ ?_ ?_
  · intro i j hij
    exact Fin.ext (hV _ _ i.isLt j.isLt hij)
  · intro i j hij
    exact Fin.ext (hE _ _ i.isLt j.isLt hij)
  · intro i
    refine ⟨(h1 _ i.isLt).1, (h1 _ i.isLt).2, ?_⟩
    by_cases hi : i = Fin.last (k + 1)
    · subst hi
      rw [Fin.last_add_one]
      simpa using h3
    · have hlt : i < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last i) hi
      have hv : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt hlt
      show V (i + 1).val ∈ E i.val
      rw [hv]
      refine h2 _ ?_
      have : i.val < k + 1 := hlt
      omega

def Path (K : Finset (Finset (Fin n))) (k : ℕ) (v : ℕ → Fin n) (e : ℕ → Finset (Fin n)) : Prop :=
  (∀ i, i ≤ k → e i ∈ K) ∧ (∀ i j, i ≤ k → j ≤ k → e i = e j → i = j) ∧
  (∀ i j, i < k → j < k → v i = v j → i = j) ∧ (∀ i, i < k → v i ∈ e i ∧ v i ∈ e (i + 1))

theorem path_len {K : Finset (Finset (Fin n))} {k : ℕ} {v : ℕ → Fin n}
    {e : ℕ → Finset (Fin n)} (p : Path K k v e) : k + 1 ≤ K.card := by
  have := Finset.card_le_card_of_injOn (s := Finset.range (k + 1)) (t := K) e
    (fun i hi => p.1 i (by have := Finset.mem_range.1 hi; omega))
    (fun i hi j hj hij => p.2.1 i j (by have := Finset.mem_range.1 hi; omega)
      (by have := Finset.mem_range.1 hj; omega) hij)
  simpa using this

theorem leaf_of_path (H K : Finset (Finset (Fin n))) (hK : K ⊆ H)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)),
      Function.Injective v → Function.Injective e →
      (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False) :
    ∀ (d k : ℕ) (v : ℕ → Fin n) (e : ℕ → Finset (Fin n)), k + d = K.card → Path K k v e →
      ∃ f ∈ K, ∀ u ∈ f, ∀ w ∈ f, u ∈ V (K.erase f) → w ∈ V (K.erase f) → u = w := by
  intro d
  induction d with
  | zero =>
    intro k v e hk p
    have := path_len p
    omega
  | succ d ih =>
    intro k v e hk p
    obtain ⟨pK, pE, pV, pI⟩ := p
    by_contra hcon
    have hno := hcon
    push Not at hno
    obtain ⟨u, hu, w, hw, huV, hwV, huw⟩ := hno (e k) (pK k le_rfl)

    obtain ⟨x, hx, hxV, hxk⟩ : ∃ x ∈ e k, x ∈ V (K.erase (e k)) ∧ ∀ j, j + 1 = k → x ≠ v j := by
      by_cases h : ∀ j, j + 1 = k → u ≠ v j
      · exact ⟨u, hu, huV, h⟩
      · push Not at h
        obtain ⟨j, hj, huj⟩ := h
        refine ⟨w, hw, hwV, fun j' hj' hwj => huw ?_⟩
        have : j' = j := by omega
        rw [huj, hwj, this]
    obtain ⟨f, hf, hxf⟩ := mem_V.1 hxV
    have hfK : f ∈ K := Finset.mem_of_mem_erase hf
    have hfe : f ≠ e k := Finset.ne_of_mem_erase hf
    by_cases hA : ∃ j, j < k ∧ x = v j
    ·
      obtain ⟨j, hjk, hxj⟩ := hA
      have hj2 : j + 2 ≤ k := by
        have := hxk j
        by_contra hc
        exact this (by omega) hxj
      refine cyc_nat H hcyc (k - j) (by omega) (fun i => v (j + i)) (fun i => e (j + 1 + i))
        ?_ ?_ ?_ ?_ ?_
      · intro a b ha hb hab
        have := pV _ _ (by omega) (by omega) hab
        omega
      · intro a b ha hb hab
        have := pE _ _ (by omega) (by omega) hab
        omega
      · intro i hi
        refine ⟨hK (pK _ (by omega)), ?_⟩
        have := (pI (j + i) (by omega)).2
        rwa [show j + i + 1 = j + 1 + i by omega] at this
      · intro i hi
        have := (pI (j + (i + 1)) (by omega)).1
        show v (j + (i + 1)) ∈ e (j + 1 + i)
        rw [show j + 1 + i = j + (i + 1) by omega]
        exact this
      · show v (j + 0) ∈ e (j + 1 + (k - j - 1))
        rw [show j + 1 + (k - j - 1) = k by omega, Nat.add_zero, ← hxj]
        exact hx
    · push Not at hA
      by_cases hB : ∃ j, j ≤ k ∧ f = e j
      ·
        obtain ⟨j, hjk, hfj⟩ := hB
        have hjk' : j < k := by
          rcases Nat.lt_or_ge j k with h | h
          · exact h
          · exact absurd (by rw [hfj, show j = k by omega]) hfe
        refine cyc_nat H hcyc (k - j + 1) (by omega)
          (fun i => if i = 0 then x else v (j + i - 1)) (fun i => e (j + i)) ?_ ?_ ?_ ?_ ?_
        · intro a b ha hb hab
          by_cases ha0 : a = 0
          · by_cases hb0 : b = 0
            · omega
            · simp only [ha0, hb0, ite_true, ite_false] at hab
              exact absurd hab (hA _ (by omega))
          · by_cases hb0 : b = 0
            · simp only [ha0, hb0, ite_true, ite_false] at hab
              exact absurd hab.symm (hA _ (by omega))
            · simp only [ha0, hb0, ite_false] at hab
              have := pV _ _ (by omega) (by omega) hab
              omega
        · intro a b ha hb hab
          have := pE _ _ (by omega) (by omega) hab
          omega
        · intro i hi
          refine ⟨hK (pK _ (by omega)), ?_⟩
          by_cases hi0 : i = 0
          · subst hi0
            simp only [ite_true, Nat.add_zero]
            rw [← hfj]
            exact hxf
          · simp only [hi0, ite_false]
            have := (pI (j + i - 1) (by omega)).2
            rwa [show j + i - 1 + 1 = j + i by omega] at this
        · intro i hi
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
          have := (pI (j + i) (by omega)).1
          rwa [show j + (i + 1) - 1 = j + i by omega]
        · simp only [ite_true]
          rw [show j + (k - j + 1 - 1) = k by omega]
          exact hx
      ·
        push Not at hB
        refine hcon (ih (k + 1) (Function.update v k x) (Function.update e (k + 1) f) (by omega)
          ⟨?_, ?_, ?_, ?_⟩)
        · intro i hi
          by_cases h : i = k + 1
          · subst h
            rw [Function.update_self]
            exact hfK
          · rw [Function.update_of_ne h]
            exact pK i (by omega)
        · intro a b ha hb hab
          by_cases ha' : a = k + 1
          · by_cases hb' : b = k + 1
            · omega
            · rw [ha', Function.update_self, Function.update_of_ne hb'] at hab
              exact absurd hab (hB b (by omega))
          · by_cases hb' : b = k + 1
            · rw [hb', Function.update_self, Function.update_of_ne ha'] at hab
              exact absurd hab.symm (hB a (by omega))
            · rw [Function.update_of_ne ha', Function.update_of_ne hb'] at hab
              exact pE a b (by omega) (by omega) hab
        · intro a b ha hb hab
          by_cases ha' : a = k
          · by_cases hb' : b = k
            · omega
            · rw [ha', Function.update_self, Function.update_of_ne hb'] at hab
              exact absurd hab (hA b (by omega))
          · by_cases hb' : b = k
            · rw [hb', Function.update_self, Function.update_of_ne ha'] at hab
              exact absurd hab.symm (hA a (by omega))
            · rw [Function.update_of_ne ha', Function.update_of_ne hb'] at hab
              exact pV a b (by omega) (by omega) hab
        · intro i hi
          by_cases h : i = k
          · subst h
            rw [Function.update_self, Function.update_self,
              Function.update_of_ne (by omega : i ≠ i + 1)]
            exact ⟨hx, hxf⟩
          · rw [Function.update_of_ne h, Function.update_of_ne (by omega : i ≠ k + 1),
              Function.update_of_ne (by omega : i + 1 ≠ k + 1)]
            exact pI i (by omega)

theorem hf_of_cyc (H : Finset (Finset (Fin n))) (hne : ∀ e ∈ H, e.Nonempty)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)),
      Function.Injective v → Function.Injective e →
      (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False) : HF H := by
  rw [hf_iff_leaf]
  refine ⟨hne, fun K hK hKne => ?_⟩
  obtain ⟨e0, he0⟩ := hKne
  have hpos : 1 ≤ K.card := Finset.card_pos.2 ⟨e0, he0⟩
  obtain ⟨d, hd⟩ : ∃ d, 0 + d = K.card := ⟨K.card, Nat.zero_add _⟩
  refine leaf_of_path H K hK hcyc d 0 (fun _ => ⟨0, ?_⟩) (fun _ => e0) hd
    ⟨fun i _ => he0, fun i j hi hj _ => by omega, fun i j hi _ _ => by omega,
      fun i hi => by omega⟩
  obtain ⟨x, hx⟩ := hne e0 (hK he0)
  exact x.pos

end Bridge

namespace Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity HypForest

theorem rowB (n : ℕ) (H : Finset (Finset (Fin n))) (T U : Finset (Fin n)) (a : Fin n)
    (h : (Fin n → Bool) → Bool → Bool) (hne : H.Nonempty)
    (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)),
      Function.Injective v → Function.Injective e →
      (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False)
    (hU : ∀ e ∈ H, e ⊆ U) (ha : a ∈ U)
    (hI : ∀ x x' : Fin n → Bool, (∀ v : Fin n, v ∉ U → x v = x' v) → ∀ z : Bool, h x z = h x' z)
    (hE : ∃ x : Fin n → Bool, h x false ≠ h x true)
    (hT : ∀ e ∈ H, ∃ v ∈ e, v ∈ T)
    (hmin : ∀ T' : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ T') → T.card ≤ T'.card) (t : ℕ) :
    HasCircuitSize n (fun x : Fin n → Bool => h x (decide (∃ e ∈ H, ∀ v ∈ e, x v = true))) t ↔
      ∃ s : ℕ, HasCircuitSize n (fun x : Fin n → Bool => h x (x a)) s ∧
        H.sum (fun e => e.card - 1) + T.card + s ≤ t + 1 := by
  have hH : HF H := hf_of_cyc H (fun e he => Finset.card_pos.1 (by have := h2 e he; omega)) hcyc
  have hV : V H ⊆ U := by
    intro u hu
    obtain ⟨e, he, hue⟩ := mem_V.1 hu
    exact hU e he hue
  have e1 : (fun x : Fin n → Bool => h x (decide (∃ e ∈ H, ∀ v ∈ e, x v = true)))
      = fun x => h x (fH H x) := by
    funext x
    rw [← fH_dec]
  have hTpos : 1 ≤ T.card := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨v, _, hvT⟩ := hT e he
    exact Finset.card_pos.2 ⟨v, hvT⟩
  rw [e1]
  constructor
  · intro ht
    obtain ⟨a', ha', s0, h0, hle⟩ :=
      subst_lower h U hI hE H hH (anti_of_HF hH h2) hne hV T.card t hmin ht
    exact ⟨s0, slot_indep h U hI ha' ha h0, hle⟩
  · rintro ⟨s, hs, hle⟩
    have hle' : ∑ e ∈ H, (e.card - 1) + T.card + s ≤ t + 1 := hle
    exact size_up (subst_upper h U hI H hne T hT a ha s hs) (by omega)

end Bridge

end PEqualNP.Outside.L_meta_171522

namespace PEqualNP.Outside.L_meta_171522

theorem leaf_acyclic (n : ℕ) (H : Finset (Finset (Fin n))) (hl : ∀ K : Finset (Finset (Fin n)), K ⊆ H → K.Nonempty → ∃ e ∈ K, ∀ u ∈ e, ∀ w ∈ e, (∃ d ∈ K, d ≠ e ∧ u ∈ d) → (∃ d ∈ K, d ≠ e ∧ w ∈ d) → u = w) : ∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)), Function.Injective v → Function.Injective e → (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False := by
  intro k v e hv he hc
  have h10 : (1 : Fin (k + 2)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨f, hfK, hleaf⟩ := hl (Finset.univ.image e) (by
      intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact (hc i).1)
    ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_univ 0)⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hfK
  have hjm : j - 1 ≠ j := by
    intro h; apply h10; have := congrArg (fun y => j - y) h; simpa using this
  have hjp : j + 1 ≠ j := by
    intro h; apply h10; have := congrArg (fun y => y - j) h; simpa using this
  have key := hleaf (v j) (hc j).2.1 (v (j + 1)) (hc j).2.2
    ⟨e (j - 1), Finset.mem_image_of_mem e (Finset.mem_univ _), fun h => hjm (he h),
      by have := (hc (j - 1)).2.2; rwa [sub_add_cancel] at this⟩
    ⟨e (j + 1), Finset.mem_image_of_mem e (Finset.mem_univ _), fun h => hjp (he h), (hc (j + 1)).2.1⟩
  exact hjp (hv key).symm

theorem bridgeB (old : ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (T U : Finset (Fin n)) (a : Fin n) (h : (Fin n → Bool) → Bool → Bool), H.Nonempty → (∀ e ∈ H, 2 ≤ e.card) → (∀ (k : ℕ) (v : Fin (k + 2) → Fin n) (e : Fin (k + 2) → Finset (Fin n)), Function.Injective v → Function.Injective e → (∀ i : Fin (k + 2), e i ∈ H ∧ v i ∈ e i ∧ v (i + 1) ∈ e i) → False) → (∀ e ∈ H, e ⊆ U) → a ∈ U → (∀ x x' : Fin n → Bool, (∀ v : Fin n, v ∉ U → x v = x' v) → ∀ z : Bool, h x z = h x' z) → (∃ x : Fin n → Bool, h x false ≠ h x true) → (∀ e ∈ H, ∃ v ∈ e, v ∈ T) → (∀ T' : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ T') → T.card ≤ T'.card) → ∀ t : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (decide (∃ e ∈ H, ∀ v ∈ e, x v = true))) t ↔ ∃ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (x a)) s ∧ H.sum (fun e => e.card - 1) + T.card + s ≤ t + 1)) : ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) (a : Fin n) (h : (Fin n → Bool) → Bool → Bool) (t c : ℕ), H.Nonempty → (∀ e ∈ H, 2 ≤ e.card) → (∀ K : Finset (Finset (Fin n)), K ⊆ H → K.Nonempty → ∃ e ∈ K, ∀ u ∈ e, ∀ w ∈ e, (∃ d ∈ K, d ≠ e ∧ u ∈ d) → (∃ d ∈ K, d ≠ e ∧ w ∈ d) → u = w) → (∀ e ∈ H, e ⊆ U) → a ∈ U → (∀ x x' : Fin n → Bool, (∀ i : Fin n, i ∉ U → x i = x' i) → ∀ z : Bool, h x z = h x' z) → (∃ x : Fin n → Bool, h x false ≠ h x true) → (∃ S : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ S) ∧ S.card = t) → (∀ S : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ S) → t ≤ S.card) → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (x a)) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (decide (∃ e ∈ H, ∀ v ∈ e, x v = true))) s ↔ H.sum (fun e => e.card - 1) + t + c ≤ s + 1) := by
  intro n H U a h t c hne h2 hl hsub haU hU hdep hex hmin hq s
  obtain ⟨S, hS, hc⟩ := hex
  have key := old n H S U a h hne h2 (leaf_acyclic n H hl) hsub haU hU hdep hS (fun T' hT => hc ▸ hmin T' hT) s
  rw [key, hc]
  constructor
  · rintro ⟨s', hg, hs⟩; have := (hq s').1 hg; omega
  · intro hs; exact ⟨c, (hq c).2 le_rfl, hs⟩

end PEqualNP.Outside.L_meta_171522

theorem PEqualNP.Outside.L_meta_171522 : (∀ (n : ℕ) (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) (a : Fin n) (h : (Fin n → Bool) → Bool → Bool) (t c : ℕ), H.Nonempty → (∀ e ∈ H, 2 ≤ e.card) → (∀ K : Finset (Finset (Fin n)), K ⊆ H → K.Nonempty → ∃ e ∈ K, ∀ u ∈ e, ∀ w ∈ e, (∃ d ∈ K, d ≠ e ∧ u ∈ d) → (∃ d ∈ K, d ≠ e ∧ w ∈ d) → u = w) → (∀ e ∈ H, e ⊆ U) → a ∈ U → (∀ x x' : Fin n → Bool, (∀ i : Fin n, i ∉ U → x i = x' i) → ∀ z : Bool, h x z = h x' z) → (∃ x : Fin n → Bool, h x false ≠ h x true) → (∃ S : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ S) ∧ S.card = t) → (∀ S : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ S) → t ≤ S.card) → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (x a)) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => h x (decide (∃ e ∈ H, ∀ v ∈ e, x v = true))) s ↔ H.sum (fun e => e.card - 1) + t + c ≤ s + 1)) :=
  PEqualNP.Outside.L_meta_171522.bridgeB PEqualNP.Outside.L_meta_171522.Bridge.rowB
