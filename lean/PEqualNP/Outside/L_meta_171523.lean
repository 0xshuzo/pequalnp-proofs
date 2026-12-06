import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171523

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

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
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

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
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
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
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
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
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
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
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
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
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
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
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

theorem F_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    F G A x = true ↔
      ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) := by
  unfold F
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem F_eq {n : ℕ} (G G' : SimpleGraph (Fin n)) (A A' : Finset (Fin n)) (x y : Fin n → Bool)
    (h : ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) ↔
      ((∃ a ∈ A', y a = true) ∨ ∃ i j : Fin n, G'.Adj i j ∧ y i = true ∧ y j = true)) :
    F G A x = F G' A' y := by
  rw [Bool.eq_iff_iff, F_true, F_true]
  exact h

theorem restrict_false {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p : Fin n)
    (hlA : l ∉ A) (hleaf : ∀ w, G.Adj l w → w = p) (x : Fin n → Bool) :
    F G A (Function.update x l false) = F (G.deleteEdges {s(l, p)}) A x := by
  apply F_eq
  apply or_congr
  · constructor
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal] at h⟩
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal]⟩
  · constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      have hil : i ≠ l := by rintro rfl; simp at hi
      have hjl : j ≠ l := by rintro rfl; simp at hj
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hil, hjl]
    · rintro ⟨i, j, hij, hi, hj⟩
      rw [deleteEdges_adj] at hij
      obtain ⟨hij, hne⟩ := hij
      have hil : i ≠ l := by
        rintro rfl
        have := hleaf j hij
        subst this
        exact hne rfl
      have hjl : j ≠ l := by
        rintro rfl
        have := hleaf i hij.symm
        subst this
        exact hne (Sym2.eq_swap)
      exact ⟨i, j, hij, by rwa [Function.update_of_ne hil], by rwa [Function.update_of_ne hjl]⟩

theorem restrict_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p q : Fin n)
    (hlA : l ∉ A) (hlp : G.Adj l p) (hleaf : ∀ w, G.Adj l w → w = p)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (x : Fin n → Bool) :
    F G A (Function.update x l true) = F (G.deleteEdges {s(p, l), s(p, q)}) (insert p A) x := by
  have hpl : p ≠ l := hlp.ne.symm
  have hA : ∀ a ∈ A, Function.update x l true a = x a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hlA ha) _ _

  have hG1 : ∀ i j, (G.deleteEdges {s(p, l), s(p, q)}).Adj i j → i ≠ p ∧ i ≠ l := by
    intro i j hij
    rw [deleteEdges_adj] at hij
    obtain ⟨hij, hne⟩ := hij
    constructor
    · rintro rfl
      rcases hp j hij with rfl | rfl
      · exact hne (by simp)
      · exact hne (by simp)
    · rintro rfl
      have := hleaf j hij
      subst this
      exact hne (by simp [Sym2.eq_swap])
  apply F_eq
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨a, Finset.mem_insert_of_mem ha, by rwa [hA a ha] at h⟩
    · by_cases hip : i = p
      · subst hip
        exact Or.inl ⟨i, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hi⟩
      by_cases hjp : j = p
      · subst hjp
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hj⟩
      have hil : i ≠ l := by
        rintro rfl; exact hjp (hleaf j hij)
      have hjl : j ≠ l := by
        rintro rfl; exact hip (hleaf i hij.symm)
      right
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hip, hjp]
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · right
        exact ⟨l, a, hlp, by simp, by rwa [Function.update_of_ne hpl]⟩
      · exact Or.inl ⟨a, ha, by rwa [hA a ha]⟩
    · right
      have hi' := hG1 i j hij
      have hj' := hG1 j i hij.symm
      rw [deleteEdges_adj] at hij
      exact ⟨i, j, hij.1, by rwa [Function.update_of_ne hi'.2],
        by rwa [Function.update_of_ne hj'.2]⟩

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

theorem cov_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Sym2 (Fin n))) (p : Fin n)
    (hS : ∀ e ∈ S, p ∈ e) (T : Finset (Fin n)) (hT : Cov (G.deleteEdges S) T) :
    Cov G (insert p T) := by
  intro i j hij
  by_cases he : s(i, j) ∈ S
  · have := hS _ he
    rcases Sym2.mem_iff.1 this with rfl | rfl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hT i j ((deleteEdges_adj).2 ⟨hij, he⟩) with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Finset.mem_insert_of_mem h)

theorem ncard_del1 {n : ℕ} (G : SimpleGraph (Fin n)) (l p : Fin n) (h : G.Adj l p) :
    (G.deleteEdges {s(l, p)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.2 h)

theorem ncard_del2 {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n) (h : G.Adj l p) :
    G.edgeSet.ncard ≤ (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard + 2 ∧
      (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  constructor
  · have h1 := Set.ncard_le_ncard_sdiff_add_ncard G.edgeSet ({s(p, l), s(p, q)} : Set (Sym2 (Fin n)))
    have h2 := Set.ncard_insert_le (s(p, l)) ({s(p, q)} : Set (Sym2 (Fin n)))
    rw [Set.ncard_singleton] at h2
    omega
  · have hmem : s(l, p) ∈ G.edgeSet := G.mem_edgeSet.2 h
    have hsub : G.edgeSet \ {s(p, l), s(p, q)} ⊆ G.edgeSet \ {s(l, p)} := by
      intro e he
      refine ⟨he.1, ?_⟩
      intro he'
      apply he.2
      rw [Set.mem_singleton_iff] at he'
      rw [he', Sym2.eq_swap]
      exact Set.mem_insert _ _
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem hmem
    omega

theorem noedge_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ i j, ¬ G.Adj i j) :
    G.edgeSet.ncard = 0 := by
  have : G.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro e
    induction e using Sym2.ind with
    | _ i j => exact fun he => h i j (G.mem_edgeSet.1 he)
  rw [this, Set.ncard_empty]

theorem del_p_adj {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (i j : Fin n)
    (hij : (G.deleteEdges {s(p, l), s(p, q)}).Adj i j) : i ≠ p := by
  rw [deleteEdges_adj] at hij
  obtain ⟨hij, hne⟩ := hij
  rintro rfl
  rcases hp j hij with rfl | rfl
  · exact hne (by simp)
  · exact hne (by simp)

end Inl.Forest

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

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

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

end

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

variable (r : ℕ → ℕ) (gs : List Gate)

end

def NO (m : ℕ) (S : Finset ℕ) (tgt : ℕ → Option ℕ) (j : ℕ) : Prop :=
  ∀ p ∈ S, tgt p = none → j ≠ m + p

section
variable {m : ℕ} {gs : List Gate} {o : ℕ} {P : Set (Fin m → Bool)} {S : Finset ℕ}
  {tgt : ℕ → Option ℕ}

end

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

noncomputable def fH {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n → Bool) : Bool :=
  @decide (∃ e ∈ H, ∀ v ∈ e, x v = true) (Classical.propDecidable _)

def NC {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := ∃ x y : Fin n → Bool, f x ≠ f y

def T1Prop (Sz : (n : ℕ) → ((Fin n → Bool) → Bool) → ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin n) (b : Bool) (s : ℕ), Dep f p →
    NC (fun x => f (Function.update x p b)) → Sz n f (s + 1) →
      Sz n (fun x => f (Function.update x p b)) s

section PV
variable {n : ℕ} {ι : Type} [DecidableEq ι]

end PV

section EXP
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

end EXP

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def V (H : Finset (Finset (Fin n))) : Finset (Fin n) := H.biUnion id

def Anti (H : Finset (Finset (Fin n))) : Prop := ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ⊆ e₂ → e₁ = e₂

def Cov (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) : Prop := ∀ e ∈ H, ∃ v ∈ e, v ∈ T

def Priv (H : Finset (Finset (Fin n))) (v : Fin n) (e : Finset (Fin n)) : Prop :=
  ∀ e' ∈ H, v ∈ e' → e' = e

inductive HF : Finset (Finset (Fin n)) → Prop
  | empty : HF ∅
  | add {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} : HF H → e.Nonempty → e ∉ H →
      (∀ u ∈ e, ∀ w ∈ e, u ∈ V H → w ∈ V H → u = w) → HF (insert e H)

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

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

def PL {m : ℕ} (L : Finset (Fin m)) : Set (Fin m → Bool) := {x | ∀ i ∈ L, x i = true}

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc
open Inl.Loc.Removal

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

def IsLeg (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) : Prop :=
  e.card = 2 ∧ ∃ v ∈ e, Priv H v e

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Loc

variable {n : ℕ}

def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ (∀ g ∈ gs, g.op ≠ GateOp.not) ∧
    gs.length ≤ s ∧ out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

theorem size_monoN {n : ℕ} {f : (Fin n → Bool) → Bool} {s s' : ℕ} (h : HasCircuitSize n f s)
    (hs : s ≤ s') : HasCircuitSize n f s' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hs, h3⟩

def CW {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) (w : ℕ) : Prop :=
  ∃ c : Bool, ∀ x ∈ P, vl gs x w = c

open Classical in
noncomputable def SC {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) : Finset ℕ :=
  (Finset.range gs.length).filter (fun p => CW gs P (m + p) ∨ ∃ w, Reads gs p w ∧ CW gs P w)

open Classical in
noncomputable def ctgt {m : ℕ} (gs : List Gate) (P : Set (Fin m → Bool)) (t0 : ℕ) (c0 : Bool)
    (p : ℕ) : Option ℕ :=
  if ∀ x ∈ P, vl gs x (m + p) = c0 then some t0
  else if ∀ x ∈ P, vl gs x (m + p) = !c0 then none
  else if h : ∃ t, t < m + p ∧ ∀ x ∈ P, vl gs x (m + p) = vl gs x t then some (Classical.choose h)
  else none

section
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {B : Finset (Fin m)} {l : Fin m → Fin m}

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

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

section
variable {h : (Fin n → Bool) → Bool → Bool} {U : Finset (Fin n)} {x0 : Fin n → Bool}

def GoalS (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ k s : ℕ, (∀ T, Cov H T → k ≤ T.card) → HasCircuitSize n (sub h H) s →
    ∃ a ∈ U, ∃ s0, HasCircuitSize n (fun x => h x (x a)) s0 ∧ wt H + k + s0 ≤ s + 1

def IHypS (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ H' : Finset (Finset (Fin n)), sz H' < sz H → HF H' → Anti H' → H'.Nonempty → V H' ⊆ U →
    GoalS h U H'

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Loc

def ren (n L a o : ℕ) (i : ℕ) : ℕ := if i < n then (if i = a then o else i) else i + L

def renG (n L a o : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (ren n L a o)⟩

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

section
variable {h : (Fin n → Bool) → Bool → Bool} {U : Finset (Fin n)} {x0 : Fin n → Bool}

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def Supp (φ : (Fin n → Bool) → Bool) (W : Finset (Fin n)) : Prop :=
  ∀ x x' : Fin n → Bool, (∀ v ∈ W, x v = x' v) → φ x = φ x'

structure Gad (Sz : (n : ℕ) → ((Fin n → Bool) → Bool) → ℕ → Prop) (W : Finset (Fin n))
    (φ : (Fin n → Bool) → Bool) (c : ℕ) : Prop where
  supp : Supp φ W
  both : ∀ b : Bool, ∃ x, φ x = b
  up : ∀ h : (Fin n → Bool) → Bool → Bool, Ign h W → (∃ x, h x false ≠ h x true) →
    ∀ a ∈ W, ∀ s, Sz n (fun x => h x (x a)) s → Sz n (fun x => h x (φ x)) (c + s)
  low : ∀ h : (Fin n → Bool) → Bool → Bool, Ign h W → (∃ x, h x false ≠ h x true) →
    ∀ a ∈ W, ∀ s, Sz n (fun x => h x (φ x)) s →
      ∃ s0, Sz n (fun x => h x (x a)) s0 ∧ c + s0 ≤ s

section multi

variable {ι : Type} [DecidableEq ι] {Sz : (n : ℕ) → ((Fin n → Bool) → Bool) → ℕ → Prop}
  (h : (Fin n → Bool) → (ι → Bool) → Bool) (J : Finset ι) (W : ι → Finset (Fin n))
  (φ : ι → (Fin n → Bool) → Bool) (c : ι → ℕ) (a : ι → Fin n)

def slotv (φ : ι → (Fin n → Bool) → Bool) (a : ι → Fin n) (I : Finset ι) (i : ι)
    (x : Fin n → Bool) : Bool := if i ∈ I then φ i x else x (a i)

def hstep (h : (Fin n → Bool) → (ι → Bool) → Bool) (φ : ι → (Fin n → Bool) → Bool)
    (a : ι → Fin n) (I : Finset ι) (i : ι) (x : Fin n → Bool) (z : Bool) : Bool :=
  h x (fun j => if j = i then z else slotv φ a I j x)

variable {h J W φ c a}

end multi

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

end HypForest

namespace Inl.Dual
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def pi (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then ((σ ⟨i, h⟩ : Fin n) : ℕ) else i

def trGate (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) : Gate → Gate
  | ⟨GateOp.and, l⟩ =>
      if l.all (fun i => decide (i < m)) then ⟨GateOp.or, l.map (pi n σ)⟩
      else ⟨GateOp.and, []⟩
  | ⟨GateOp.or, l⟩ => ⟨GateOp.and, (l.filter (fun i => decide (i < m))).map (pi n σ)⟩
  | ⟨GateOp.not, []⟩ => ⟨GateOp.or, []⟩
  | ⟨GateOp.not, i :: _⟩ => if i < m then ⟨GateOp.not, [pi n σ i]⟩ else ⟨GateOp.or, []⟩
  | g => g

def tr (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ → List Gate → List Gate
  | _, [] => []
  | m, g :: gs => trGate n σ m g :: tr n σ (m + 1) gs

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def Rel (n : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (w w' : List Bool) : Prop :=
  w.length = m ∧ w'.length = m ∧ ∀ i < m, w'.getD (pi n σ i) false = !(w.getD i false)

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

end Inl.Dual


namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

noncomputable def gH (H : Finset (Finset (Fin n))) (x : Fin n → Bool) : Bool :=
  @decide (∀ e ∈ H, ∃ v ∈ e, x v = true) (Classical.propDecidable _)

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

section
variable {h : (Fin n → Bool) → Bool → Bool} {U : Finset (Fin n)} {x0 : Fin n → Bool}

def GoalM (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ k s : ℕ, (∀ T, Cov H T → k ≤ T.card) → HasMonoSize n (sub h H) s →
    ∃ a ∈ U, ∃ s0, HasMonoSize n (fun x => h x (x a)) s0 ∧ wt H + k + s0 ≤ s + 1

def IHypM (h : (Fin n → Bool) → Bool → Bool) (U : Finset (Fin n))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ H' : Finset (Finset (Fin n)), sz H' < sz H → HF H' → Anti H' → H'.Nonempty → V H' ⊆ U →
    GoalM h U H'

end

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

def dualF (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool := fun x => !f (fun i => !x i)

section multisubst

variable {m : ℕ} (h : (Fin n → Bool) → (Fin m → Bool) → Bool) (U : Fin m → Finset (Fin n))
  (H : Fin m → Finset (Finset (Fin n))) (T : Fin m → Finset (Fin n)) (a : Fin m → Fin n)

end multisubst

inductive HTree (d : Bool) : Finset (Fin n) → ((Fin n → Bool) → Bool) → ℕ → Prop
  | var (v : Fin n) : HTree d {v} (fun x => x v) 0
  | dnf (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) (W : Fin n → Finset (Fin n))
      (φ : Fin n → (Fin n → Bool) → Bool) (c : Fin n → ℕ) :
      HF H → Anti H → H.Nonempty → (∀ e ∈ H, ∃ v ∈ e, v ∈ T) →
      (∀ T' : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ T') → T.card ≤ T'.card) →
      (∀ v ∈ V H, v ∈ W v) → (∀ u ∈ V H, ∀ v ∈ V H, u ≠ v → Disjoint (W u) (W v)) →
      (∀ v ∈ V H, HTree d (W v) (φ v) (c v)) →
      HTree d ((V H).biUnion W) (fun x => fH H (fun v => φ v x))
        (∑ e ∈ H, (e.card - 1) + T.card - 1 + ∑ v ∈ V H, c v)
  | cnf (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) (W : Fin n → Finset (Fin n))
      (φ : Fin n → (Fin n → Bool) → Bool) (c : Fin n → ℕ) : d = true →
      HF H → Anti H → H.Nonempty → (∀ e ∈ H, ∃ v ∈ e, v ∈ T) →
      (∀ T' : Finset (Fin n), (∀ e ∈ H, ∃ v ∈ e, v ∈ T') → T.card ≤ T'.card) →
      (∀ v ∈ V H, v ∈ W v) → (∀ u ∈ V H, ∀ v ∈ V H, u ≠ v → Disjoint (W u) (W v)) →
      (∀ v ∈ V H, HTree d (W v) (φ v) (c v)) →
      HTree d ((V H).biUnion W) (fun x => gH H (fun v => φ v x))
        (∑ e ∈ H, (e.card - 1) + T.card - 1 + ∑ v ∈ V H, c v)

end HypForest

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

end Inl

namespace Inl.TableSearch
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

end Inl.TableSearch

namespace Inl.ExactMaj3
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds Inl.TableSearch

def maj3 : (Fin 3 → Bool) → Bool :=
  fun x : Fin 3 → Bool => (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

def maj3Circuit : Circuit :=
  ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [3, 5]⟩], 6⟩

end Inl.ExactMaj3

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open Inl.Readers Inl.Loc

variable {n : ℕ}

theorem relabel_iff {m : ℕ} [Nonempty (Fin m)] (g : (Fin m → Bool) → Bool) (a : Fin m → Fin n)
    (ha : Function.Injective a) (s : ℕ) :
    HasCircuitSize n (fun x => g (fun i => x (a i))) s ↔ HasCircuitSize m g s := by
  constructor
  · intro hs
    have := PermInputs.relabel_size (Function.invFun a) (fun x : Fin n → Bool => g (fun i => x (a i)))
      s hs
    have e : (fun y : Fin m → Bool => (fun x : Fin n → Bool => g (fun i => x (a i)))
        (y ∘ Function.invFun a)) = g := by
      funext y
      show g (fun i => y (Function.invFun a (a i))) = g y
      congr 1
      funext i
      rw [Function.leftInverse_invFun ha i]
    rw [e] at this
    exact this
  · intro hs
    exact PermInputs.relabel_size a g s hs

section fam

variable {m : ℕ} (U : Fin m → Finset (Fin n)) (H : Fin m → Finset (Finset (Fin n)))
  (T : Fin m → Finset (Fin n))

end fam

end HypForest

namespace PEqualNP.Outside.L_meta_926_aux

namespace H926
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

end H926

namespace H926
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

end H926

namespace H926
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD (i : ℕ) false = x i := by simp

end H926

namespace H926.EdgeUpper
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds H926

def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ s ∧
    out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

theorem bld_mono {n : ℕ} {F : (Fin n → Bool) → Bool} {s s' : ℕ} (h : Bld n F s) (hs : s ≤ s') :
    Bld n F s' := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, le_trans len hs, ho, ev⟩

theorem bld_congr {n : ℕ} {F H : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s)
    (e : ∀ x, F x = H x) : Bld n H s := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, len, ho, fun w hw => by rw [ev w hw, e]⟩

theorem bld_var {n : ℕ} (i : Fin n) : Bld n (fun x => x i) 0 := by
  intro m hm
  refine ⟨[], i, by simp, le_rfl, by simp; omega, ?_⟩
  intro w _
  simp [wiresFrom]

theorem bld_bin {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (c : Bool → Bool → Bool) (hc : ∀ a b, op.eval [a, b] = c a b)
    {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1) (h2 : Bld n H s2) :
    Bld n (fun x => c (F x) (H x)) (s1 + s2 + 1) := by
  intro m hm
  obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ := h1 m hm
  obtain ⟨gs2, o2, ok2, len2, ho2, ev2⟩ := h2 (m + gs1.length) (by omega)
  refine ⟨gs1 ++ gs2 ++ [⟨op, [o1, o2]⟩], m + gs1.length + gs2.length, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact ok1 g hg
    · exact ok2 g hg
    · subst hg; rcases hop with h | h <;> simp [Ok, h]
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

theorem bld_or {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x || H x) (s1 + s2 + 1) :=
  bld_bin GateOp.or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_and {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x && H x) (s1 + s2 + 1) :=
  bld_bin GateOp.and (Or.inl rfl) (· && ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_hasCircuitSize {n : ℕ} {F : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s) :
    HasCircuitSize n F s := by
  obtain ⟨gs, out, ok, len, _, ev⟩ := h n le_rfl
  refine ⟨⟨gs, out⟩, ok, len, ?_⟩
  intro x
  have e := ev (List.ofFn x) (by simp)
  simp only [Circuit.eval, wires_eq, e]
  congr 1
  funext i
  exact getD_ofFn x i

theorem bld_anyList {n : ℕ} (vs : List (Fin n)) : ∀ v : Fin n,
    Bld n (fun x => (v :: vs).any fun j => x j) vs.length := by
  induction vs with
  | nil => intro v; exact bld_congr (bld_var v) (by intro x; simp)
  | cons w ws ih =>
    intro v
    have := bld_or (bld_var v) (ih w)
    refine bld_congr (bld_mono this (by simp)) ?_
    intro x
    simp

theorem bld_anyFinset {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Bld n (fun x => decide (∃ v ∈ S, x v = true)) (S.card - 1) := by
  obtain ⟨v, vs, hl⟩ : ∃ v vs, S.toList = v :: vs := by
    cases h : S.toList with
    | nil => simp at h; exact absurd h hS.ne_empty
    | cons v vs => exact ⟨v, vs, rfl⟩
  have hc : S.card = vs.length + 1 := by rw [← Finset.length_toList, hl]; rfl
  refine bld_congr (bld_mono (bld_anyList vs v) (by omega)) ?_
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hl, List.any_eq_true]
  simp

open Classical in
theorem bld_edges (n : ℕ) (T : Finset (Fin n)) : ∀ E : Finset (Sym2 (Fin n)), E.Nonempty →
    (∀ e ∈ E, ∃ t ∈ T, t ∈ e) →
    Bld n (fun x => decide (∃ e ∈ E, ∀ v ∈ e, x v = true)) (E.card + T.card - 1) := by
  induction T using Finset.induction_on with
  | empty =>
    intro E hE hc
    obtain ⟨e, he⟩ := hE
    obtain ⟨t, ht, _⟩ := hc e he
    simp at ht
  | @insert t T0 htT ih =>
    intro E hE hc
    set E1 := E.filter (fun e => t ∈ e) with hE1
    set E2 := E.filter (fun e => t ∉ e) with hE2
    have hsplit : E1.card + E2.card = E.card := Finset.card_filter_add_card_filter_not _
    have hcard : (insert t T0).card = T0.card + 1 := Finset.card_insert_of_notMem htT
    have c2 : ∀ e ∈ E2, ∃ t' ∈ T0, t' ∈ e := by
      intro e he
      rw [hE2, Finset.mem_filter] at he
      obtain ⟨t', ht', hte⟩ := hc e he.1
      rcases Finset.mem_insert.1 ht' with h | h
      · subst h; exact absurd hte he.2
      · exact ⟨t', h, hte⟩

    set S := Finset.univ.filter (fun v : Fin n => s(t, v) ∈ E1) with hS
    have hSc : S.card ≤ E1.card := by
      refine Finset.card_le_card_of_injOn (fun v => s(t, v)) ?_ ?_
      · intro v hv
        simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
        exact hv
      · intro a _ b _ hab
        exact Sym2.congr_right.1 hab
    have star : E1.Nonempty → Bld n (fun x => decide (∃ e ∈ E1, ∀ v ∈ e, x v = true))
        E1.card := by
      intro h1
      have hSne : S.Nonempty := by
        obtain ⟨e, he⟩ := h1
        have he' := he
        rw [hE1, Finset.mem_filter] at he'
        obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 he'.2
        exact ⟨b, by simp [hS, ← hb, he]⟩
      have := bld_and (bld_var t) (bld_anyFinset S hSne)
      have hpos := hSne.card_pos
      refine bld_congr (bld_mono this (by omega)) ?_
      intro x
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨ht, v, hv, hxv⟩
        refine ⟨s(t, v), (Finset.mem_filter.1 hv).2, ?_⟩
        intro u hu
        rcases Sym2.mem_iff.1 hu with rfl | rfl <;> assumption
      · rintro ⟨e, he, hall⟩
        have he' := he
        rw [hE1, Finset.mem_filter] at he'
        obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 he'.2
        subst hb
        exact ⟨hall t (Sym2.mem_mk_left _ _), b, by simp [hS, he],
          hall b (Sym2.mem_mk_right _ _)⟩
    have key : ∀ x : Fin n → Bool, decide (∃ e ∈ E, ∀ v ∈ e, x v = true)
        = (decide (∃ e ∈ E1, ∀ v ∈ e, x v = true) || decide (∃ e ∈ E2, ∀ v ∈ e, x v = true)) := by
      intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_iff, hE1, hE2, Finset.mem_filter]
      constructor
      · rintro ⟨e, he, h⟩
        by_cases hte : t ∈ e
        · exact Or.inl ⟨e, ⟨he, hte⟩, h⟩
        · exact Or.inr ⟨e, ⟨he, hte⟩, h⟩
      · rintro (⟨e, ⟨he, _⟩, h⟩ | ⟨e, ⟨he, _⟩, h⟩) <;> exact ⟨e, he, h⟩
    rw [hcard]
    by_cases h1 : E1.Nonempty
    · by_cases h2 : E2.Nonempty
      · have := bld_or (star h1) (ih E2 h2 c2)
        have hp := h2.card_pos
        refine bld_congr (bld_mono this (by omega)) ?_
        intro x
        rw [key]
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        refine bld_congr (bld_mono (star h1) (by omega)) ?_
        intro x
        rw [key, h2]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have h2 : E2.Nonempty := by
        by_contra h2
        rw [Finset.not_nonempty_iff_eq_empty] at h2
        have := hE.card_pos
        rw [h1, h2] at hsplit
        simp at hsplit
        omega
      refine bld_congr (bld_mono (ih E2 h2 c2) (by omega)) ?_
      intro x
      rw [key, h1]
      simp

theorem edge_upper : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n)), (∃ i j : Fin n, G.Adj i j) → (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) (G.edgeFinset.card + T.card - 1) := by
  intro n G _ T hE hc
  obtain ⟨i0, j0, h0⟩ := hE
  have hne : G.edgeFinset.Nonempty := ⟨s(i0, j0), by simpa using h0⟩
  have cov : ∀ e ∈ G.edgeFinset, ∃ t ∈ T, t ∈ e := by
    intro e
    refine Sym2.ind (fun a b => ?_) e
    intro he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases hc a b he with h | h
    · exact ⟨a, h, Sym2.mem_mk_left _ _⟩
    · exact ⟨b, h, Sym2.mem_mk_right _ _⟩
  apply bld_hasCircuitSize
  refine bld_congr (bld_edges n T G.edgeFinset hne cov) ?_
  intro x
  rw [decide_eq_decide]
  constructor
  · rintro ⟨e, he, h⟩
    revert he h
    refine Sym2.ind (fun a b => ?_) e
    intro he h
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact ⟨a, b, he, h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _)⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨s(i, j), by simpa using hij, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption

end H926.EdgeUpper

def ad1 (i j : Fin 2) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0)])

def G1 : SimpleGraph (Fin 2) where
  Adj i j := ad1 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst1 : DecidableRel G1.Adj := fun i j => inferInstanceAs (Decidable (ad1 i j = true))

def ad2 (i j : Fin 3) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0)])

def G2 : SimpleGraph (Fin 3) where
  Adj i j := ad2 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst2 : DecidableRel G2.Adj := fun i j => inferInstanceAs (Decidable (ad2 i j = true))

def ad3 (i j : Fin 3) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)])

def G3 : SimpleGraph (Fin 3) where
  Adj i j := ad3 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst3 : DecidableRel G3.Adj := fun i j => inferInstanceAs (Decidable (ad3 i j = true))

theorem hfun3 : (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) = (fun x : Fin 3 → Bool => decide (∃ i j : Fin 3, G3.Adj i j ∧ x i = true ∧ x j = true)) := by
  funext x
  have key : ∀ a b c : Bool, ((a && b) || (a && c) || (b && c)) = decide (∃ i j : Fin 3, G3.Adj i j ∧ (![a, b, c] : Fin 3 → Bool) i = true ∧ (![a, b, c] : Fin 3 → Bool) j = true) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2] := by
    funext i
    fin_cases i <;> rfl
  rw [key]
  rw [← hx]

theorem hcard3 : G3.edgeFinset.card = 3 := by
  decide +kernel

theorem hcovb3 : ∀ i j : Fin 3, G3.Adj i j → i ∈ ({0, 1} : Finset (Fin 3)) ∨ j ∈ ({0, 1} : Finset (Fin 3)) := by
  decide

theorem main3 : PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) 4 := by
  rw [hfun3]
  have h := H926.EdgeUpper.edge_upper 3 G3 {0, 1} ⟨0, 1, by decide⟩ hcovb3
  rw [hcard3] at h
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, ?_, h3⟩
  have : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [this] at h2
  omega

def ad4 (i j : Fin 4) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(2,3),(3,2)])

def G4 : SimpleGraph (Fin 4) where
  Adj i j := ad4 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst4 : DecidableRel G4.Adj := fun i j => inferInstanceAs (Decidable (ad4 i j = true))

def ad5 (i j : Fin 4) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0)])

def G5 : SimpleGraph (Fin 4) where
  Adj i j := ad5 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst5 : DecidableRel G5.Adj := fun i j => inferInstanceAs (Decidable (ad5 i j = true))

def ad6 (i j : Fin 4) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1)])

def G6 : SimpleGraph (Fin 4) where
  Adj i j := ad6 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst6 : DecidableRel G6.Adj := fun i j => inferInstanceAs (Decidable (ad6 i j = true))

def ad7 (i j : Fin 4) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1)])

def G7 : SimpleGraph (Fin 4) where
  Adj i j := ad7 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst7 : DecidableRel G7.Adj := fun i j => inferInstanceAs (Decidable (ad7 i j = true))

theorem hfun7 : (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2)) = (fun x : Fin 4 → Bool => decide (∃ i j : Fin 4, G7.Adj i j ∧ x i = true ∧ x j = true)) := by
  funext x
  have key : ∀ a b c d : Bool, ((a && b) || (a && c) || (a && d) || (b && c)) = decide (∃ i j : Fin 4, G7.Adj i j ∧ (![a, b, c, d] : Fin 4 → Bool) i = true ∧ (![a, b, c, d] : Fin 4 → Bool) j = true) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [key]
  rw [← hx]

theorem hcard7 : G7.edgeFinset.card = 4 := by
  decide +kernel

theorem hcovb7 : ∀ i j : Fin 4, G7.Adj i j → i ∈ ({0, 1} : Finset (Fin 4)) ∨ j ∈ ({0, 1} : Finset (Fin 4)) := by
  decide

theorem main7 : PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2)) 5 := by
  rw [hfun7]
  have h := H926.EdgeUpper.edge_upper 4 G7 {0, 1} ⟨0, 1, by decide⟩ hcovb7
  rw [hcard7] at h
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, ?_, h3⟩
  have : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  rw [this] at h2
  omega

def ad8 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(3,4),(4,3)])

def G8 : SimpleGraph (Fin 5) where
  Adj i j := ad8 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst8 : DecidableRel G8.Adj := fun i j => inferInstanceAs (Decidable (ad8 i j = true))

def ad9 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0)])

def G9 : SimpleGraph (Fin 5) where
  Adj i j := ad9 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst9 : DecidableRel G9.Adj := fun i j => inferInstanceAs (Decidable (ad9 i j = true))

def ad10 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1)])

def G10 : SimpleGraph (Fin 5) where
  Adj i j := ad10 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst10 : DecidableRel G10.Adj := fun i j => inferInstanceAs (Decidable (ad10 i j = true))

def ad11 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(3,4),(4,3)])

def G11 : SimpleGraph (Fin 5) where
  Adj i j := ad11 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst11 : DecidableRel G11.Adj := fun i j => inferInstanceAs (Decidable (ad11 i j = true))

def ad12 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2)])

def G12 : SimpleGraph (Fin 5) where
  Adj i j := ad12 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst12 : DecidableRel G12.Adj := fun i j => inferInstanceAs (Decidable (ad12 i j = true))

def ad13 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1)])

def G13 : SimpleGraph (Fin 5) where
  Adj i j := ad13 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst13 : DecidableRel G13.Adj := fun i j => inferInstanceAs (Decidable (ad13 i j = true))

def ad14 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1)])

def G14 : SimpleGraph (Fin 5) where
  Adj i j := ad14 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst14 : DecidableRel G14.Adj := fun i j => inferInstanceAs (Decidable (ad14 i j = true))

theorem hfun14 : (fun x : Fin 5 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4)) = (fun x : Fin 5 → Bool => decide (∃ i j : Fin 5, G14.Adj i j ∧ x i = true ∧ x j = true)) := by
  funext x
  have key : ∀ a b c d e : Bool, ((a && b) || (a && c) || (a && d) || (b && c) || (b && e)) = decide (∃ i j : Fin 5, G14.Adj i j ∧ (![a, b, c, d, e] : Fin 5 → Bool) i = true ∧ (![a, b, c, d, e] : Fin 5 → Bool) j = true) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [key]
  rw [← hx]

theorem hcard14 : G14.edgeFinset.card = 5 := by
  decide +kernel

theorem hcovb14 : ∀ i j : Fin 5, G14.Adj i j → i ∈ ({0, 1} : Finset (Fin 5)) ∨ j ∈ ({0, 1} : Finset (Fin 5)) := by
  decide

theorem main14 : PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4)) 6 := by
  rw [hfun14]
  have h := H926.EdgeUpper.edge_upper 5 G14 {0, 1} ⟨0, 1, by decide⟩ hcovb14
  rw [hcard14] at h
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, ?_, h3⟩
  have : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  rw [this] at h2
  omega

def ad15 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(3,4),(4,3)])

def G15 : SimpleGraph (Fin 5) where
  Adj i j := ad15 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst15 : DecidableRel G15.Adj := fun i j => inferInstanceAs (Decidable (ad15 i j = true))

def ad16 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(3,4),(4,3)])

def G16 : SimpleGraph (Fin 5) where
  Adj i j := ad16 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst16 : DecidableRel G16.Adj := fun i j => inferInstanceAs (Decidable (ad16 i j = true))

def ad17 (i j : Fin 5) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(3,4),(4,3)])

def G17 : SimpleGraph (Fin 5) where
  Adj i j := ad17 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst17 : DecidableRel G17.Adj := fun i j => inferInstanceAs (Decidable (ad17 i j = true))

def ad18 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(2,3),(3,2),(4,5),(5,4)])

def G18 : SimpleGraph (Fin 6) where
  Adj i j := ad18 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst18 : DecidableRel G18.Adj := fun i j => inferInstanceAs (Decidable (ad18 i j = true))

def ad19 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(4,5),(5,4)])

def G19 : SimpleGraph (Fin 6) where
  Adj i j := ad19 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst19 : DecidableRel G19.Adj := fun i j => inferInstanceAs (Decidable (ad19 i j = true))

def ad20 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(4,5),(5,4)])

def G20 : SimpleGraph (Fin 6) where
  Adj i j := ad20 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst20 : DecidableRel G20.Adj := fun i j => inferInstanceAs (Decidable (ad20 i j = true))

def ad21 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(3,4),(4,3),(3,5),(5,3)])

def G21 : SimpleGraph (Fin 6) where
  Adj i j := ad21 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst21 : DecidableRel G21.Adj := fun i j => inferInstanceAs (Decidable (ad21 i j = true))

def ad22 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0)])

def G22 : SimpleGraph (Fin 6) where
  Adj i j := ad22 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst22 : DecidableRel G22.Adj := fun i j => inferInstanceAs (Decidable (ad22 i j = true))

def ad23 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1)])

def G23 : SimpleGraph (Fin 6) where
  Adj i j := ad23 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst23 : DecidableRel G23.Adj := fun i j => inferInstanceAs (Decidable (ad23 i j = true))

def ad24 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(4,5),(5,4)])

def G24 : SimpleGraph (Fin 6) where
  Adj i j := ad24 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst24 : DecidableRel G24.Adj := fun i j => inferInstanceAs (Decidable (ad24 i j = true))

def ad25 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(1,5),(5,1)])

def G25 : SimpleGraph (Fin 6) where
  Adj i j := ad25 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst25 : DecidableRel G25.Adj := fun i j => inferInstanceAs (Decidable (ad25 i j = true))

def ad26 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2)])

def G26 : SimpleGraph (Fin 6) where
  Adj i j := ad26 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst26 : DecidableRel G26.Adj := fun i j => inferInstanceAs (Decidable (ad26 i j = true))

def ad27 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(4,5),(5,4)])

def G27 : SimpleGraph (Fin 6) where
  Adj i j := ad27 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst27 : DecidableRel G27.Adj := fun i j => inferInstanceAs (Decidable (ad27 i j = true))

def ad28 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(3,4),(4,3),(3,5),(5,3)])

def G28 : SimpleGraph (Fin 6) where
  Adj i j := ad28 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst28 : DecidableRel G28.Adj := fun i j => inferInstanceAs (Decidable (ad28 i j = true))

def ad29 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(3,5),(5,3)])

def G29 : SimpleGraph (Fin 6) where
  Adj i j := ad29 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst29 : DecidableRel G29.Adj := fun i j => inferInstanceAs (Decidable (ad29 i j = true))

def ad30 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,2),(2,1)])

def G30 : SimpleGraph (Fin 6) where
  Adj i j := ad30 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst30 : DecidableRel G30.Adj := fun i j => inferInstanceAs (Decidable (ad30 i j = true))

def ad31 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1)])

def G31 : SimpleGraph (Fin 6) where
  Adj i j := ad31 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst31 : DecidableRel G31.Adj := fun i j => inferInstanceAs (Decidable (ad31 i j = true))

def ad32 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(3,5),(5,3)])

def G32 : SimpleGraph (Fin 6) where
  Adj i j := ad32 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst32 : DecidableRel G32.Adj := fun i j => inferInstanceAs (Decidable (ad32 i j = true))

def ad33 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(2,5),(5,2)])

def G33 : SimpleGraph (Fin 6) where
  Adj i j := ad33 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst33 : DecidableRel G33.Adj := fun i j => inferInstanceAs (Decidable (ad33 i j = true))

theorem hfun33 : (fun x : Fin 6 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5)) = (fun x : Fin 6 → Bool => decide (∃ i j : Fin 6, G33.Adj i j ∧ x i = true ∧ x j = true)) := by
  funext x
  have key : ∀ a b c d e f : Bool, ((a && b) || (a && c) || (a && d) || (b && c) || (b && e) || (c && f)) = decide (∃ i j : Fin 6, G33.Adj i j ∧ (![a, b, c, d, e, f] : Fin 6 → Bool) i = true ∧ (![a, b, c, d, e, f] : Fin 6 → Bool) j = true) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [key]
  rw [← hx]

theorem hcard33 : G33.edgeFinset.card = 6 := by
  decide +kernel

theorem hcovb33 : ∀ i j : Fin 6, G33.Adj i j → i ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ j ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  decide

theorem main33 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5)) 8 := by
  rw [hfun33]
  have h := H926.EdgeUpper.edge_upper 6 G33 {0, 1, 2} ⟨0, 1, by decide⟩ hcovb33
  rw [hcard33] at h
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, ?_, h3⟩
  have : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  rw [this] at h2
  omega

def ad34 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(3,5),(5,3)])

def G34 : SimpleGraph (Fin 6) where
  Adj i j := ad34 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst34 : DecidableRel G34.Adj := fun i j => inferInstanceAs (Decidable (ad34 i j = true))

def ad35 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(3,4),(4,3),(3,5),(5,3)])

def G35 : SimpleGraph (Fin 6) where
  Adj i j := ad35 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst35 : DecidableRel G35.Adj := fun i j => inferInstanceAs (Decidable (ad35 i j = true))

def ad36 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(3,4),(4,3),(4,5),(5,4)])

def G36 : SimpleGraph (Fin 6) where
  Adj i j := ad36 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst36 : DecidableRel G36.Adj := fun i j => inferInstanceAs (Decidable (ad36 i j = true))

def ad37 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2),(4,5),(5,4)])

def G37 : SimpleGraph (Fin 6) where
  Adj i j := ad37 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst37 : DecidableRel G37.Adj := fun i j => inferInstanceAs (Decidable (ad37 i j = true))

def ad38 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(3,4),(4,3),(3,5),(5,3),(4,5),(5,4)])

def G38 : SimpleGraph (Fin 6) where
  Adj i j := ad38 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst38 : DecidableRel G38.Adj := fun i j => inferInstanceAs (Decidable (ad38 i j = true))

def ad39 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(3,5),(5,3),(4,5),(5,4)])

def G39 : SimpleGraph (Fin 6) where
  Adj i j := ad39 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst39 : DecidableRel G39.Adj := fun i j => inferInstanceAs (Decidable (ad39 i j = true))

def ad40 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,2),(2,1),(3,4),(4,3)])

def G40 : SimpleGraph (Fin 6) where
  Adj i j := ad40 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst40 : DecidableRel G40.Adj := fun i j => inferInstanceAs (Decidable (ad40 i j = true))

def ad41 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1),(3,4),(4,3)])

def G41 : SimpleGraph (Fin 6) where
  Adj i j := ad41 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst41 : DecidableRel G41.Adj := fun i j => inferInstanceAs (Decidable (ad41 i j = true))

def ad42 (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(3,5),(5,3),(4,5),(5,4)])

def G42 : SimpleGraph (Fin 6) where
  Adj i j := ad42 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst42 : DecidableRel G42.Adj := fun i j => inferInstanceAs (Decidable (ad42 i j = true))

def ad43 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(3,4),(4,3),(5,6),(6,5)])

def G43 : SimpleGraph (Fin 7) where
  Adj i j := ad43 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst43 : DecidableRel G43.Adj := fun i j => inferInstanceAs (Decidable (ad43 i j = true))

def ad44 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(5,6),(6,5)])

def G44 : SimpleGraph (Fin 7) where
  Adj i j := ad44 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst44 : DecidableRel G44.Adj := fun i j => inferInstanceAs (Decidable (ad44 i j = true))

def ad45 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(5,6),(6,5)])

def G45 : SimpleGraph (Fin 7) where
  Adj i j := ad45 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst45 : DecidableRel G45.Adj := fun i j => inferInstanceAs (Decidable (ad45 i j = true))

def ad46 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(4,5),(5,4),(4,6),(6,4)])

def G46 : SimpleGraph (Fin 7) where
  Adj i j := ad46 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst46 : DecidableRel G46.Adj := fun i j => inferInstanceAs (Decidable (ad46 i j = true))

def ad47 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5)])

def G47 : SimpleGraph (Fin 7) where
  Adj i j := ad47 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst47 : DecidableRel G47.Adj := fun i j => inferInstanceAs (Decidable (ad47 i j = true))

def ad48 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(5,6),(6,5)])

def G48 : SimpleGraph (Fin 7) where
  Adj i j := ad48 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst48 : DecidableRel G48.Adj := fun i j => inferInstanceAs (Decidable (ad48 i j = true))

def ad49 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(4,5),(5,4),(4,6),(6,4)])

def G49 : SimpleGraph (Fin 7) where
  Adj i j := ad49 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst49 : DecidableRel G49.Adj := fun i j => inferInstanceAs (Decidable (ad49 i j = true))

def ad50 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(0,6),(6,0)])

def G50 : SimpleGraph (Fin 7) where
  Adj i j := ad50 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst50 : DecidableRel G50.Adj := fun i j => inferInstanceAs (Decidable (ad50 i j = true))

def ad51 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,6),(6,1)])

def G51 : SimpleGraph (Fin 7) where
  Adj i j := ad51 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst51 : DecidableRel G51.Adj := fun i j => inferInstanceAs (Decidable (ad51 i j = true))

def ad52 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(5,6),(6,5)])

def G52 : SimpleGraph (Fin 7) where
  Adj i j := ad52 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst52 : DecidableRel G52.Adj := fun i j => inferInstanceAs (Decidable (ad52 i j = true))

def ad53 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1),(1,6),(6,1)])

def G53 : SimpleGraph (Fin 7) where
  Adj i j := ad53 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst53 : DecidableRel G53.Adj := fun i j => inferInstanceAs (Decidable (ad53 i j = true))

def ad54 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1),(2,6),(6,2)])

def G54 : SimpleGraph (Fin 7) where
  Adj i j := ad54 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst54 : DecidableRel G54.Adj := fun i j => inferInstanceAs (Decidable (ad54 i j = true))

def ad55 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1),(5,6),(6,5)])

def G55 : SimpleGraph (Fin 7) where
  Adj i j := ad55 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst55 : DecidableRel G55.Adj := fun i j => inferInstanceAs (Decidable (ad55 i j = true))

def ad56 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(5,6),(6,5)])

def G56 : SimpleGraph (Fin 7) where
  Adj i j := ad56 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst56 : DecidableRel G56.Adj := fun i j => inferInstanceAs (Decidable (ad56 i j = true))

def ad57 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5)])

def G57 : SimpleGraph (Fin 7) where
  Adj i j := ad57 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst57 : DecidableRel G57.Adj := fun i j => inferInstanceAs (Decidable (ad57 i j = true))

def ad58 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(4,5),(5,4),(4,6),(6,4)])

def G58 : SimpleGraph (Fin 7) where
  Adj i j := ad58 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst58 : DecidableRel G58.Adj := fun i j => inferInstanceAs (Decidable (ad58 i j = true))

def ad59 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(1,5),(5,1),(2,6),(6,2)])

def G59 : SimpleGraph (Fin 7) where
  Adj i j := ad59 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst59 : DecidableRel G59.Adj := fun i j => inferInstanceAs (Decidable (ad59 i j = true))

def ad60 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2),(3,6),(6,3)])

def G60 : SimpleGraph (Fin 7) where
  Adj i j := ad60 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst60 : DecidableRel G60.Adj := fun i j => inferInstanceAs (Decidable (ad60 i j = true))

def ad61 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2),(4,6),(6,4)])

def G61 : SimpleGraph (Fin 7) where
  Adj i j := ad61 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst61 : DecidableRel G61.Adj := fun i j => inferInstanceAs (Decidable (ad61 i j = true))

def ad62 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(4,5),(5,4),(4,6),(6,4)])

def G62 : SimpleGraph (Fin 7) where
  Adj i j := ad62 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst62 : DecidableRel G62.Adj := fun i j => inferInstanceAs (Decidable (ad62 i j = true))

def ad63 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(4,5),(5,4),(5,6),(6,5)])

def G63 : SimpleGraph (Fin 7) where
  Adj i j := ad63 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst63 : DecidableRel G63.Adj := fun i j => inferInstanceAs (Decidable (ad63 i j = true))

def ad64 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(4,5),(5,4),(4,6),(6,4),(5,6),(6,5)])

def G64 : SimpleGraph (Fin 7) where
  Adj i j := ad64 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst64 : DecidableRel G64.Adj := fun i j => inferInstanceAs (Decidable (ad64 i j = true))

def ad65 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(3,4),(4,3),(3,5),(5,3),(4,6),(6,4)])

def G65 : SimpleGraph (Fin 7) where
  Adj i j := ad65 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst65 : DecidableRel G65.Adj := fun i j => inferInstanceAs (Decidable (ad65 i j = true))

def ad66 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(3,4),(4,3),(5,6),(6,5)])

def G66 : SimpleGraph (Fin 7) where
  Adj i j := ad66 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst66 : DecidableRel G66.Adj := fun i j => inferInstanceAs (Decidable (ad66 i j = true))

def ad67 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(1,3),(3,1),(2,4),(4,2),(3,5),(5,3),(4,6),(6,4)])

def G67 : SimpleGraph (Fin 7) where
  Adj i j := ad67 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst67 : DecidableRel G67.Adj := fun i j => inferInstanceAs (Decidable (ad67 i j = true))

def ad68 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(0,6),(6,0),(1,2),(2,1)])

def G68 : SimpleGraph (Fin 7) where
  Adj i j := ad68 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst68 : DecidableRel G68.Adj := fun i j => inferInstanceAs (Decidable (ad68 i j = true))

def ad69 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,2),(2,1),(1,6),(6,1)])

def G69 : SimpleGraph (Fin 7) where
  Adj i j := ad69 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst69 : DecidableRel G69.Adj := fun i j => inferInstanceAs (Decidable (ad69 i j = true))

def ad70 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(1,2),(2,1),(3,6),(6,3)])

def G70 : SimpleGraph (Fin 7) where
  Adj i j := ad70 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst70 : DecidableRel G70.Adj := fun i j => inferInstanceAs (Decidable (ad70 i j = true))

def ad71 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1),(1,6),(6,1)])

def G71 : SimpleGraph (Fin 7) where
  Adj i j := ad71 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst71 : DecidableRel G71.Adj := fun i j => inferInstanceAs (Decidable (ad71 i j = true))

def ad72 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1),(2,6),(6,2)])

def G72 : SimpleGraph (Fin 7) where
  Adj i j := ad72 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst72 : DecidableRel G72.Adj := fun i j => inferInstanceAs (Decidable (ad72 i j = true))

def ad73 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1),(3,6),(6,3)])

def G73 : SimpleGraph (Fin 7) where
  Adj i j := ad73 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst73 : DecidableRel G73.Adj := fun i j => inferInstanceAs (Decidable (ad73 i j = true))

def ad74 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(1,5),(5,1),(5,6),(6,5)])

def G74 : SimpleGraph (Fin 7) where
  Adj i j := ad74 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst74 : DecidableRel G74.Adj := fun i j => inferInstanceAs (Decidable (ad74 i j = true))

def ad75 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(3,5),(5,3),(3,6),(6,3)])

def G75 : SimpleGraph (Fin 7) where
  Adj i j := ad75 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst75 : DecidableRel G75.Adj := fun i j => inferInstanceAs (Decidable (ad75 i j = true))

def ad76 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,2),(2,1),(3,5),(5,3),(5,6),(6,5)])

def G76 : SimpleGraph (Fin 7) where
  Adj i j := ad76 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst76 : DecidableRel G76.Adj := fun i j => inferInstanceAs (Decidable (ad76 i j = true))

def ad77 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1),(1,6),(6,1),(5,6),(6,5)])

def G77 : SimpleGraph (Fin 7) where
  Adj i j := ad77 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst77 : DecidableRel G77.Adj := fun i j => inferInstanceAs (Decidable (ad77 i j = true))

def ad78 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,5),(5,1),(2,6),(6,2),(5,6),(6,5)])

def G78 : SimpleGraph (Fin 7) where
  Adj i j := ad78 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst78 : DecidableRel G78.Adj := fun i j => inferInstanceAs (Decidable (ad78 i j = true))

def ad79 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(2,5),(5,2),(3,6),(6,3)])

def G79 : SimpleGraph (Fin 7) where
  Adj i j := ad79 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst79 : DecidableRel G79.Adj := fun i j => inferInstanceAs (Decidable (ad79 i j = true))

def ad80 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(3,5),(5,3),(3,6),(6,3)])

def G80 : SimpleGraph (Fin 7) where
  Adj i j := ad80 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst80 : DecidableRel G80.Adj := fun i j => inferInstanceAs (Decidable (ad80 i j = true))

def ad81 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,4),(4,1),(3,5),(5,3),(5,6),(6,5)])

def G81 : SimpleGraph (Fin 7) where
  Adj i j := ad81 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst81 : DecidableRel G81.Adj := fun i j => inferInstanceAs (Decidable (ad81 i j = true))

def ad82 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(3,4),(4,3),(4,5),(5,4),(4,6),(6,4)])

def G82 : SimpleGraph (Fin 7) where
  Adj i j := ad82 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst82 : DecidableRel G82.Adj := fun i j => inferInstanceAs (Decidable (ad82 i j = true))

def ad83 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(1,5),(5,1),(2,6),(6,2),(4,6),(6,4)])

def G83 : SimpleGraph (Fin 7) where
  Adj i j := ad83 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst83 : DecidableRel G83.Adj := fun i j => inferInstanceAs (Decidable (ad83 i j = true))

def ad84 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2),(4,5),(5,4),(4,6),(6,4)])

def G84 : SimpleGraph (Fin 7) where
  Adj i j := ad84 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst84 : DecidableRel G84.Adj := fun i j => inferInstanceAs (Decidable (ad84 i j = true))

def ad85 (i j : Fin 7) : Bool :=
  decide ((i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,4),(4,1),(2,5),(5,2),(4,6),(6,4),(5,6),(6,5)])

def G85 : SimpleGraph (Fin 7) where
  Adj i j := ad85 i j = true
  symm := by
    constructor
    decide
  loopless := by
    constructor
    decide

instance inst85 : DecidableRel G85.Adj := fun i j => inferInstanceAs (Decidable (ad85 i j = true))

end PEqualNP.Outside.L_meta_926_aux


namespace PEqualNP.Outside.L_meta_927_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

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

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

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

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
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

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 18 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 10 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def f_K3 : BFn 3 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
def rows_K3 : List ℕ := [1, 1, 1, 2, 2, 2, 4, 4, 4, 3, 5, 6, 3, 5, 6, 3, 5, 6]
def xs_K3 : List ℕ := [0x1b607, 0x2da38, 0x36dc0]
def pool_K3 : List ℕ := [0xc000180b02809]
def NN_K3 : ℕ → ℕ
  | 3 => 1
  | _ => 0
def HT_K3 : ℕ → ℕ
  | 3 => 0xc03a13c3
  | _ => 0
def PT_K3 : ℕ → ℕ
  | _ => 0
def Z_K3 (s : ℕ) := bar 9 (Sgen 9 3 xs_K3 PT_K3) NN_K3 (idxGen NN_K3 HT_K3) id pool_K3 s
theorem z_K3_0 : span (Z_K3 0) 0 0 = true := rfl
theorem z_K3_1 : span (Z_K3 1) 0 0 = true := rfl
theorem z_K3_2 : span (Z_K3 2) 0 0 = true := rfl
theorem h_K3_3_0 : span (Z_K3 3) 1 0 = true := by decide +kernel
theorem z_K3_3 : span (Z_K3 3) 1 0 = true := h_K3_3_0
theorem base_K3 : ∀ s : ℕ, HasCircuitSize 3 f_K3 s → 4 ≤ s := by
  refine prove_base 3 9 3 f_K3 rows_K3 xs_K3 pool_K3 NN_K3 HT_K3 PT_K3
    ⟨fun _ => false, fun _ => true, by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_K3_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_K3_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_K3_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_K3_3 i (Nat.zero_le i) hi
    )

def f_C5 : BFn 5 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 4)
def rows_C5 : List ℕ := [1, 1, 2, 2, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 3, 5, 3, 10, 5, 20, 3, 5, 7, 10, 14, 20, 22, 24, 10, 24, 3, 5, 10, 11, 13, 20, 24, 25, 3, 5, 10, 13, 14, 20, 24, 28, 20, 24, 3, 5, 10, 19, 20, 21, 24, 25, 3, 5, 10, 19, 20, 22, 24, 26]
def xs_C5 : List ℕ := [0xbab02e6c075c03fc00ff0003, 0xad0d054355d37fc0000003fcc, 0x32326e8c876c80000ff003ff0, 0xc4c4b737398200000ffffc000, 0xf8f8f8382e083ffff00000000]
def pool_C5 : List ℕ := [0x18000a8370c833, 0x38020883f0c835, 0x80040403f0cc37, 0x800060350cc32, 0x800e018370d43f]
def NN_C5 : ℕ → ℕ
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT_C5 : ℕ → ℕ
  | 5 => 0xc6e3b2e569d2916d684aef2d399569702839ea7a276164fc
  | 6 => 0x2839ea7a
  | _ => 0
def PT_C5 : ℕ → ℕ
  | 5 => 0x40c0104004040100000000102
  | _ => 0
def Z_C5 (s : ℕ) := bar 50 (Sgen 50 6 xs_C5 PT_C5) NN_C5 (idxGen NN_C5 HT_C5) id pool_C5 s
def f_BOWTIE : BFn 5 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 3 && x 4)
def rows_BOWTIE : List ℕ := [1, 1, 1, 1, 1, 1, 2, 2, 4, 4, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 5, 6, 9, 17, 24, 3, 6, 5, 6, 9, 24, 3, 5, 6, 9, 11, 14, 17, 24, 26, 3, 5, 6, 9, 13, 14, 17, 24, 28, 17, 24, 3, 5, 6, 9, 17, 19, 22, 24, 26, 3, 5, 6, 9, 17, 21, 22, 24, 28]
def xs_BOWTIE : List ℕ := [0x1d8ed2d96d56c00000000003f, 0x22d9412cd4b1401ff001ff0c0, 0xb31189b098e1bfe003fe00300, 0xc4622dc6e30a000003ffffc00, 0xf87c3e07020c3ffffc0000000]
def pool_BOWTIE : List ℕ := [0x80000a4340cc32, 0x780a000360d437, 0x5400030340c833, 0x8000030370c836, 0x3000080370c835, 0x54000a4370cc35, 0xa400054370cc36, 0xa400080340c833, 0x3000054340cc32, 0x2006000330c834]
def NN_BOWTIE : ℕ → ℕ
  | 4 => 2
  | 5 => 40
  | 6 => 36
  | 7 => 1
  | _ => 0
def HT_BOWTIE : ℕ → ℕ
  | 4 => 0xe69f9bc42160bc5f
  | 5 => 0xf742a3d0f3d6a6caf2c4f573e8b66066e180f3e4dc87be0edbeab3c2d93b4845d6c8153bd3b86897cf20682cc92e1222c36e694fc2da43cfb73fc6f7b64bf507b61f6228b3b81b1bb2c6c34ba8357aafa51ea19ca01014059f6d175f992962fa933e75078d7ecc3487246ed6697d7a4456dfe4dc558d03dd549ad51f4869b93243677bab3e0dcfd73c0e3e7f28b49293203432401c85f03b16c64768158068a1
  | 6 => 0xf8103679f7ee878cf2c4f573f084fb7be4e1031be2a67339d9ce2dd4d311441ec7bfd293c7633531c6b10786bd88bbf8b2c6c34bae58d960ad239bdb9f6d175f99876a0897388465933e7507917398168d7ecc348aee859b83a2b2267f1563cf7cb80320792278b673133ce4697d7a4463f740d054f0553f4b2540302c47248c231776e01a45f6430cea2d5a081c1522
  | 7 => 0x697d7a44
  | _ => 0
def PT_BOWTIE : ℕ → ℕ
  | 4 => 0xc847302
  | 5 => 0x70d40420520409410188cc1110170d0003213c406234000d4111023c409f3033c410a3406cd0152032040052306ccc1b35020404034020410810364940031028d42235028cc1c33030885f3055c40941027cc1111033c40c0303
  | 6 => 0x38c80e100040804040390c0f41010000e3003900050103cc00503004000f3203c8001010100c0e420041004010040c0e31010080f4303c840e2003cc40000039040f4203c400f40014000504014080e21
  | _ => 0
def Z_BOWTIE (s : ℕ) := bar 50 (Sgen 50 7 xs_BOWTIE PT_BOWTIE) NN_BOWTIE (idxGen NN_BOWTIE HT_BOWTIE) id pool_BOWTIE s
def f_NET : BFn 6 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5)
def rows_NET : List ℕ := [1, 1, 1, 2, 2, 2, 4, 4, 4, 8, 10, 10, 10, 12, 12, 12, 16, 17, 17, 17, 20, 20, 20, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 33, 33, 33, 34, 34, 34, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 42, 48, 48, 49, 49, 49, 49, 49, 49, 49, 49, 49, 56, 56, 56, 56, 56, 56, 56, 56, 56, 3, 5, 9, 3, 6, 18, 5, 6, 36, 9, 11, 14, 26, 13, 14, 44, 18, 19, 21, 25, 21, 22, 52, 25, 26, 3, 5, 6, 9, 18, 29, 30, 36, 60, 36, 35, 37, 41, 35, 38, 50, 41, 44, 3, 5, 6, 9, 18, 36, 43, 46, 58, 50, 52, 3, 5, 6, 9, 18, 36, 51, 53, 57, 3, 5, 6, 9, 18, 36, 57, 58, 60]
def xs_NET : List ℕ := [0x25f2c25a78569e264f007fc00038000e0007, 0x4a955ea9c8ab235cb900000ff9c000001c38, 0x9329a53497cc74e9d20000000003fe70e1c0, 0xe4420e4622d188fe04ff800ffe03ff80fe00, 0xe874388102e1ff1020fffff00003ffff0000, 0xf0783f07ff00408100fffffffffc00000000]
def pool_NET : List ℕ := [0x1803000491204c, 0xd8060fc5012849, 0xac000fc4d12848, 0x64030fc501344c, 0x180000c4c12049, 0xc000184c12448, 0x64000fc5012849, 0xd8030fc4d12848, 0xac060fc501344c]
def NN_NET : ℕ → ℕ
  | 5 => 6
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT_NET : ℕ → ℕ
  | 5 => 0xaf88224b70c6766557b62238571865263d1fc77a23def86d
  | 6 => 0xd5d2024bd11ae5e5cb9323a0bf32673cb6491b83b504a249b064ad26b04415efab09f6778f29c79884d9c66f80263ad760b07a3441b4b838403ba3af3ce49e4c2fdc23a307fae6c603fe551b
  | 7 => 0x80263ad7
  | _ => 0
def PT_NET : ℕ → ℕ
  | 5 => 0x14c0c530248c08f32048cc0f330
  | 6 => 0x64103c840f20018c0073101d0007320041401040040407500000001020194801000040c075103c400742
  | _ => 0
def Z_NET (s : ℕ) := bar 72 (Sgen 72 7 xs_NET PT_NET) NN_NET (idxGen NN_NET HT_NET) id pool_NET s
theorem z_NET_0 : span (Z_NET 0) 0 0 = true := rfl
theorem z_NET_1 : span (Z_NET 1) 0 0 = true := rfl
theorem z_NET_2 : span (Z_NET 2) 0 0 = true := rfl
theorem z_NET_3 : span (Z_NET 3) 0 0 = true := rfl
theorem z_NET_4 : span (Z_NET 4) 0 0 = true := rfl
theorem h_NET_5_0 : span (Z_NET 5) 6 0 = true := by decide +kernel
theorem z_NET_5 : span (Z_NET 5) 6 0 = true := h_NET_5_0
theorem h_NET_6_0 : span (Z_NET 6) 12 0 = true := by decide +kernel
theorem h_NET_6_12 : span (Z_NET 6) 7 12 = true := by decide +kernel
theorem z_NET_6 : span (Z_NET 6) 19 0 = true := (@span_join (Z_NET 6) 12 0 7 h_NET_6_0 h_NET_6_12)
theorem h_NET_7_0 : span (Z_NET 7) 1 0 = true := by decide +kernel
theorem z_NET_7 : span (Z_NET 7) 1 0 = true := h_NET_7_0
theorem base_NET : ∀ s : ℕ, HasCircuitSize 6 f_NET s → 8 ≤ s := by
  refine prove_base 6 72 7 f_NET rows_NET xs_NET pool_NET NN_NET HT_NET PT_NET
    ⟨fun _ => false, fun _ => true, by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_NET_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_NET_7 i (Nat.zero_le i) hi
    )

def f_C6 : BFn 6 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 5)
def rows_C6 : List ℕ := [1, 1, 2, 2, 4, 4, 6, 6, 6, 8, 8, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 36, 36, 36, 38, 38, 38, 38, 38, 38, 38, 38, 38, 3, 5, 3, 10, 5, 20, 7, 14, 22, 10, 40, 11, 13, 41, 3, 5, 10, 13, 14, 20, 28, 40, 44, 48, 20, 48, 19, 21, 49, 3, 5, 10, 19, 20, 22, 26, 40, 48, 50, 26, 28, 56, 3, 5, 10, 20, 27, 29, 40, 48, 57, 40, 48, 3, 5, 10, 20, 35, 37, 40, 41, 48, 49, 35, 42, 50, 37, 44, 52, 3, 5, 10, 20, 39, 40, 46, 48, 54]
def xs_C6 : List ℕ := [0x99359933005f00be15c0007fe7fc001c003803, 0xaa8e0a81533690152f37fe38000007fe00001cc, 0xad701502a419257a47cbffc0000000000ffc1f0, 0x322462374e6201dcfa200000007ff8000fffe00, 0xc449845b8fbc7e6004800000007ffffff000000, 0xf87ff87c09c04b809003ffffff8000000000000]
def pool_C6 : List ℕ := [0x24020d45813851, 0x1000074531384f, 0x60040d46513c53, 0x8000385113c4e, 0xcc090746514458]
def NN_C6 : ℕ → ℕ
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT_C6 : ℕ → ℕ
  | 6 => 0xf44a7c96734fb6dc691bff606195314356426bf32c44989c2aa6f5bd
  | 7 => 0xf44a7c96
  | _ => 0
def PT_C6 : ℕ → ℕ
  | 6 => 0x41401000040c0102004100101
  | _ => 0
def Z_C6 (s : ℕ) := bar 78 (Sgen 78 7 xs_C6 PT_C6) NN_C6 (idxGen NN_C6 HT_C6) id pool_C6 s
def f_TwoK3 : BFn 6 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 3 && x 4) || (x 3 && x 5) || (x 4 && x 5)
def rows_TwoK3 : List ℕ := [1, 1, 2, 2, 4, 4, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 3, 5, 3, 6, 5, 6, 24, 40, 3, 5, 6, 11, 13, 24, 25, 40, 41, 48, 3, 5, 6, 11, 14, 24, 26, 40, 42, 48, 3, 5, 6, 13, 14, 24, 28, 40, 44, 48, 24, 48, 3, 5, 6, 19, 21, 24, 25, 40, 48, 49, 3, 5, 6, 19, 22, 24, 26, 40, 48, 50, 3, 5, 6, 21, 22, 24, 28, 40, 48, 52, 40, 48, 3, 5, 6, 24, 35, 37, 40, 41, 48, 49, 3, 5, 6, 24, 35, 38, 40, 42, 48, 50, 3, 5, 6, 24, 37, 38, 40, 44, 48, 52]
def xs_TwoK3 : List ℕ := [0x4c13acc02c0b96c02c0b56c5c00003ff000003ff000003ff03, 0x96b50540565d0340555d034b400ffc00000ffc00000ffc000c, 0xad8260989781605857816058ebff000003ff000003ff0000030, 0x320c8321380e03817e1f87e3000000000000000003fffffffc0, 0xc2308c22de378de3982609810000000003fffffffc000000000, 0xfc3f0fc3e0380e02e0380e0203fffffffc00000000000000000]
def pool_TwoK3 : List ℕ := [0xc8280f06919c66, 0x9806118771b46c, 0x48080706919c66, 0x10020006719869, 0x10000086919867]
def NN_TwoK3 : ℕ → ℕ
  | 4 => 2
  | 5 => 12
  | 6 => 58
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT_TwoK3 : ℕ → ℕ
  | 4 => 0x4d8c177f15c49257
  | 5 => 0xf0e5633ee7484b31a8d065f8979d3f4793f63bc08671bd54863d7f2181afece53dbda1882359e6cf198b67e50853723f
  | 6 => 0xfff2feb1fbb42ec1f805c600f741e864f4956378f1569e11edfc6b6de33c240fde836f10ddbefff4d6536b5ed4908d11cfe8ef31cdab9dedccacded6cbc2310ec568bed5ba4ccae7ba49c705b387ff19b114f671ae607e3ca911d87ca7a10ad8a32309d196921a7d95b4c51295798f3993292937929c19388caa887f8a7b658488976d8f868eb994859c9f8d807d69288041d1617e30b21078e2632b77386d21729f95276e1d55396b13cd37690c11976636a31c53d68f2d49c3ea2044353bb331b2062a31897ba42cb2ed7d28204f2e24d3f01c20c002c41f2967b51d792b3f1c8bb31a0e1442b5
  | 7 => 0xf805c600f35b4616e5e0c18ae59fd215e4eeedf8ddbefff4da55ffa0cddc75e9cbb17652ca742a1bc87d2041c780807ac4cd528ec4852d77c0d065f9b72faa58b33f4aeba911d87ca32712718b7dca57859c9f8d83d6d5dc839707388036fa067963bc88788c92f66f6896bd6edcc4e06e513d8b6cfc2284600dbbaa4eac3ae54ab8d6c54a3175144723967344353bb343db4bcc39a4161334e138ec345fccb131897ba42eb8073529c048df29a9ef5c26bc3c25229404c81f2967b5108017bc05304534
  | 8 => 0xa911d87c
  | _ => 0
def PT_TwoK3 : ℕ → ℕ
  | 4 => 0xc404301
  | 5 => 0x38885422160d441321c8c86f32148885820504880f32164c499202
  | 6 => 0x6480c21057c404e32130c84e350a8d00c30630c15f10438d81c10200d00335020406a36078d802101704143303a8d42020600c40210300d40336078d40e34034405a22130c0de3040cc85e32170000810200cc1d20634411a20378c0c2102a8cc1626020410210438cc0d000048c08000ac408c3040cd00d10508000036000c848105
  | 7 => 0x101039080e5003d440f40004100e20038c00f5203cc40f3001404050003d4005020140c0f53000000e5303d500105039440f2003c840f23010040f43039040504039480e23039000402010140e43004000e54010100f42038c401030100c0f4101000050503884010203c400e10
  | _ => 0
def Z_TwoK3 (s : ℕ) := bar 102 (Sgen 102 8 xs_TwoK3 PT_TwoK3) NN_TwoK3 (idxGen NN_TwoK3 HT_TwoK3) id pool_TwoK3 s
def f_K3C5 : BFn 6 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 3 && x 5) || (x 4 && x 5)
def rows_K3C5 : List ℕ := [1, 1, 1, 2, 2, 2, 4, 4, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 20, 20, 20, 24, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 3, 5, 9, 3, 6, 18, 5, 6, 9, 40, 3, 5, 6, 9, 11, 14, 18, 26, 40, 42, 48, 13, 14, 44, 18, 48, 3, 5, 6, 9, 18, 19, 21, 25, 40, 48, 49, 21, 22, 52, 25, 26, 56, 3, 5, 6, 9, 18, 29, 30, 40, 48, 60, 40, 48, 3, 5, 6, 9, 18, 35, 37, 40, 41, 48, 49, 3, 5, 6, 9, 18, 35, 38, 40, 42, 48, 50, 3, 5, 6, 9, 18, 37, 38, 40, 44, 48, 52]
def xs_K3C5 : List ℕ := [0x560aeb5815933ac206d4f000003ff80001ffc000007, 0xab5d41a82aa40d54bd4b9001ffc00000000001ffc38, 0xacc118231330e118e098d2ffe000001ff8e000e000c0, 0x310620c437470620eee304000000001fff0000ffff00, 0xc21843085b87fbc3130020000000001fffffff000000, 0xfc1f83f07c049c029c0200ffffffffe0000000000000]
def pool_K3C5 : List ℕ := [0x108371345c16458, 0xd418028611746c, 0xd4080686c16861, 0x1803000591605c, 0x180000c5c16059]
def NN_K3C5 : ℕ → ℕ
  | 5 => 2
  | 6 => 59
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT_K3C5 : ℕ → ℕ
  | 5 => 0xaf7f705075df09eb
  | 6 => 0xff05e072f727b177f3068765eaa33932db11b933d8cc5b6dcd35058ccc15227dca2f76a5c83ad31bc7250273c15a0367b4a0336cb10a8789afa7431baca18245a8900a13a2695142a1496e339ff66ae49c594e299b4c90679920e7e69912aafc9669f83595b74714954a15269059f51c8b53f7cd85bd41f47c32030e752ab69a72c697296f78934d6d024dd56a88734369689034692b5d8d653017b36252b02e43fac3934359dbb44239f8a53d49d89b37e19f5a2dcc7be728df8ae4233bb3a41f61f4541e1edb431b5f2e0917711a07161b410c15acbf2f11a788f510e7b25a08bdd900062edfb000979a5e
  | 7 => 0xfad5aba9f2eecca3e97ae7ace6bcb686e3778b7fe03ffe4fd963b263d4da459cd3c109c0d32c8367cea5d07ecbb58782cb9bad62c03ecc65bd3d402baec4164fab8da282aa9335c4a77738ef9ff66ae49a72143c980ef4d38d5b9238853ae9e8813088c1801c66e67c90fda2795c361d752ab69a692b5d8d652373366061f0715bb0fd5d57c5b116504f73f14825eea6435ca5264359dbb44239f8a53d49d89b38731eb53663a28d345f23502a623341161b410c13fb51330a946a4a0112919d00f8fd3a
  | 8 => 0x161b410c
  | _ => 0
def PT_K3C5 : ℕ → ℕ
  | 5 => 0x1cc848302
  | 6 => 0x141013cd413101bcc0d533040d80b10128406f3604c410910144c12c23054d01130554d42e3402c410a10510400910444c181321a8814b10384818a10324409634070d41635010411536028411a3052440c910510409035058d82e3031040c410510404135004d01033040d02f30404d80c22104cc01310b8d81130358cc2f35064982e350
  | 7 => 0xe510394c0e210100c0f10014100f50010140e40014080501038c40f54014000f4103d440f4003cc00401004000e2303cc40e4203d0c0404010080e10039040104004080e50039500e300390c0f53039480f210040c0105004040f20010000f4203d4800000140c0f23038800505
  | _ => 0
def Z_K3C5 (s : ℕ) := bar 88 (Sgen 88 8 xs_K3C5 PT_K3C5) NN_K3C5 (idxGen NN_K3C5 HT_K3C5) id pool_K3C5 s
def gfn {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) : BFn n :=
  fun x => A.any (fun a => x a) || E.any (fun e => x e.1 && x e.2)

def Eb_K3 : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]
def Eb_C5 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(1,3),(2,4),(3,4)]
def Eb_BOWTIE : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
def Eb_NET : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5)]
def Eb_C6 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)]
def Eb_TwoK3 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]
def Eb_K3C5 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]

theorem base_K3_gfn : ∀ s, HasCircuitSize 3 (gfn [] Eb_K3) s → 4 ≤ s := by
  have : gfn [] Eb_K3 = f_K3 := by funext x; simp [gfn, Eb_K3, f_K3, Bool.or_assoc]
  rw [this]; exact base_K3

theorem base_NET_gfn : ∀ s, HasCircuitSize 6 (gfn [] Eb_NET) s → 8 ≤ s := by
  have : gfn [] Eb_NET = f_NET := by funext x; simp [gfn, Eb_NET, f_NET, Bool.or_assoc]
  rw [this]; exact base_NET

def dedupAux {α : Type} [BEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | a :: t, acc => if acc.contains a then dedupAux t acc else dedupAux t (a :: acc)

def dedup {α : Type} [BEq α] (l : List α) : List α := dedupAux l []

def fix0A {n : ℕ} (A : List (Fin n)) (p : Fin n) : List (Fin n) :=
  A.filter (· != p)

def fix0E {n : ℕ} (E : List (Fin n × Fin n)) (p : Fin n) : List (Fin n × Fin n) :=
  E.filter (fun e => e.1 != p && e.2 != p)

def nbrs {n : ℕ} (E : List (Fin n × Fin n)) (p : Fin n) : List (Fin n) :=
  E.filterMap (fun e => if e.1 == p then some e.2 else if e.2 == p then some e.1 else none)

def fix1A {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) (p : Fin n) : List (Fin n) :=
  dedup (A ++ nbrs E p)

def fix1E {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) (p : Fin n) : List (Fin n × Fin n) :=
  let A1 := fix1A A E p
  E.filter (fun e => e.1 != p && e.2 != p && !A1.contains e.1 && !A1.contains e.2)

def depCheck {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) (p : Fin n) : Bool :=
  A.contains p ||
    (E.all (fun e => e.1 != e.2) &&
      E.any (fun e => (e.1 == p && !A.contains e.2) || (e.2 == p && !A.contains e.1)))

def isoCheck {n k : ℕ} (E : List (Fin n × Fin n)) (Eb : List (Fin k × Fin k)) (π : Fin n → Fin k) : Bool :=
  E.all (fun e => Eb.any (fun e' => (π e.1 == e'.1 && π e.2 == e'.2) || (π e.1 == e'.2 && π e.2 == e'.1))) &&
  Eb.all (fun e' => E.any (fun e => (π e.1 == e'.1 && π e.2 == e'.2) || (π e.1 == e'.2 && π e.2 == e'.1)))

theorem gfn_nc {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n))
    (h : (!A.isEmpty || !E.isEmpty) = true) :
    ∃ x y : Fin n → Bool, gfn A E x ≠ gfn A E y := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have h0 : gfn A E (fun _ => false) = false := by simp [gfn]
  have h1 : gfn A E (fun _ => true) = true := by
    cases A with
    | cons a t => simp [gfn]
    | nil =>
      cases E with
      | nil => simp at h
      | cons e t => simp [gfn]
  rw [h0, h1]; decide

theorem gfn_dep {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) (p : Fin n)
    (h : depCheck A E p = true) :
    ∃ x : Fin n → Bool, gfn A E (Function.update x p (!x p)) ≠ gfn A E x := by
  simp only [depCheck, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h with hpA | ⟨hloop, ⟨e, heE, ⟨rfl, hqA⟩ | ⟨rfl, hqA⟩⟩⟩
  · refine ⟨fun _ => false, ?_⟩
    have h0 : gfn A E (fun _ => false) = false := by simp [gfn]
    have h1 : gfn A E (Function.update (fun _ => false) p true) = true := by
      simp only [gfn, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨p, hpA, by simp⟩
    simpa [h0, h1]
  · have hne : e.1 ≠ e.2 := hloop e heE
    refine ⟨fun i => decide (i = e.2), ?_⟩
    have h0 : gfn A E (fun i => decide (i = e.2)) = false := by
      simp only [gfn, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, Bool.and_eq_true]
      refine ⟨fun a ha hEq => hqA (hEq ▸ ha), fun e' he' => ?_⟩
      intro ⟨h1, h2⟩
      exact hloop e' he' (h1.trans h2.symm)
    have h1 : gfn A E (Function.update (fun i => decide (i = e.2)) e.1 (!decide (e.1 = e.2))) = true := by
      simp only [gfn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      refine Or.inr ⟨e, heE, ?_, ?_⟩
      · simp [hne]
      · simp [Function.update_of_ne (Ne.symm hne)]
    rw [h0, h1]; decide
  · have hne : e.1 ≠ e.2 := hloop e heE
    refine ⟨fun i => decide (i = e.1), ?_⟩
    have h0 : gfn A E (fun i => decide (i = e.1)) = false := by
      simp only [gfn, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, Bool.and_eq_true]
      refine ⟨fun a ha hEq => hqA (hEq ▸ ha), fun e' he' => ?_⟩
      intro ⟨h1, h2⟩
      exact hloop e' he' (h1.trans h2.symm)
    have h1 : gfn A E (Function.update (fun i => decide (i = e.1)) e.2 (!decide (e.2 = e.1))) = true := by
      simp only [gfn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      refine Or.inr ⟨e, heE, ?_, ?_⟩
      · simp [Function.update_of_ne hne]
      · simp [Ne.symm hne]
    rw [h0, h1]; decide

theorem gfn_restrict_false {n : ℕ} (A : List (Fin n)) (E : List (Fin n × Fin n)) (p : Fin n) :
    (fun x => gfn A E (Function.update x p false)) = gfn (fix0A A p) (fix0E E p) := by
  funext x
  apply Bool.eq_iff_iff.2
  simp only [gfn, fix0A, fix0E, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro (⟨a, ha, hxa⟩ | ⟨e, he, h1, h2⟩)
    · by_cases hap : a = p
      · subst hap; simp at hxa
      · exact Or.inl ⟨a, ⟨ha, hap⟩, by simpa [Function.update_of_ne hap] using hxa⟩
    · by_cases h1p : e.1 = p
      · rw [h1p, Function.update_self] at h1; cases h1
      · by_cases h2p : e.2 = p
        · rw [h2p, Function.update_self] at h2; cases h2
        · exact Or.inr ⟨e, ⟨he, h1p, h2p⟩,
            by simpa [Function.update_of_ne h1p] using h1,
            by simpa [Function.update_of_ne h2p] using h2⟩
  · rintro (⟨a, ⟨ha, hap⟩, hxa⟩ | ⟨e, ⟨he, h1p, h2p⟩, h1, h2⟩)
    · exact Or.inl ⟨a, ha, by simpa [Function.update_of_ne hap] using hxa⟩
    · exact Or.inr ⟨e, he,
        by simpa [Function.update_of_ne h1p] using h1,
        by simpa [Function.update_of_ne h2p] using h2⟩

theorem gfn_fix0 {n : ℕ} (A : List (Fin (n + 1))) (E : List (Fin (n + 1) × Fin (n + 1)))
    (p : Fin (n + 1)) (A' : List (Fin (n + 1))) (E' : List (Fin (n + 1) × Fin (n + 1))) (k : ℕ)
    (hdep : depCheck A E p = true)
    (hA : A' = fix0A A p) (hE : E' = fix0E E p)
    (hnc : (!A'.isEmpty || !E'.isEmpty) = true)
    (ih : ∀ s, HasCircuitSize (n + 1) (gfn A' E') s → k ≤ s) :
    ∀ s, HasCircuitSize (n + 1) (gfn A E) s → k + 1 ≤ s := by
  intro s h
  have hres : (fun x => gfn A E (Function.update x p false)) = gfn A' E' := by
    rw [hA, hE]; exact gfn_restrict_false A E p
  have hnc' : ∃ x y, gfn A E (Function.update x p false) ≠ gfn A E (Function.update y p false) := by
    obtain ⟨x, y, hxy⟩ := gfn_nc A' E' hnc
    exact ⟨x, y, by simpa [congrFun hres] using hxy⟩
  obtain ⟨s', hs', h'⟩ := one_gate_at n (gfn A E) p false s (gfn_dep A E p hdep) hnc' h
  rw [hres] at h'
  have := ih s' h'
  omega

theorem gfn_iso {n k : ℕ} (E : List (Fin n × Fin n)) (Eb : List (Fin k × Fin k))
    (π : Fin n → Fin k) (hiso : isoCheck E Eb π = true) :
    (fun y : Fin k → Bool => gfn [] E (y ∘ π)) = gfn [] Eb := by
  simp only [isoCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hiso
  obtain ⟨h1, h2⟩ := hiso
  funext y
  apply Bool.eq_iff_iff.2
  simp only [gfn, List.any_nil, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨e, he, hy1, hy2⟩
    obtain ⟨e', he', ⟨a, b⟩ | ⟨a, b⟩⟩ := h1 e he
    · exact ⟨e', he', a ▸ hy1, b ▸ hy2⟩
    · exact ⟨e', he', b ▸ hy2, a ▸ hy1⟩
  · rintro ⟨e', he', hy1, hy2⟩
    obtain ⟨e, he, ⟨a, b⟩ | ⟨a, b⟩⟩ := h2 e' he'
    · exact ⟨e, he, a.symm ▸ hy1, b.symm ▸ hy2⟩
    · exact ⟨e, he, a.symm ▸ hy2, b.symm ▸ hy1⟩

theorem gfn_base {n k val : ℕ} (E : List (Fin n × Fin n)) (Eb : List (Fin k × Fin k))
    (π : Fin n → Fin k) (hiso : isoCheck E Eb π = true)
    (hb : ∀ s : ℕ, HasCircuitSize k (gfn [] Eb) s → val ≤ s) :
    ∀ s : ℕ, HasCircuitSize n (gfn [] E) s → val ≤ s := by
  intro s h
  have h' := relabel_size π (gfn [] E) s h
  rw [gfn_iso E Eb π hiso] at h'
  exact hb s h'

theorem conj_2 : ∀ t : ℕ, HasCircuitSize 3 (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) t → 4 ≤ t := by
  have heq : (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) = gfn (n := 3) [] [(0, 1), (0, 2), (1, 2)] := by
    funext x; simp [gfn, Bool.or_assoc]
  rw [heq]
  exact gfn_base (E := [(0, 1), (0, 2), (1, 2)]) (Eb := Eb_K3) (fun i : Fin 3 => match i.val with | 0 => (0 : Fin 3) | 1 => (1 : Fin 3) | 2 => (2 : Fin 3) | _ => (0 : Fin 3)) (by decide) base_K3_gfn

theorem conj_6 : ∀ t : ℕ, HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2)) t → 5 ≤ t := by
  have heq : (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2)) = gfn (n := 4) [] [(0, 1), (0, 2), (0, 3), (1, 2)] := by
    funext x; simp [gfn, Bool.or_assoc]
  rw [heq]
  exact gfn_fix0 (A := []) (E := [(0, 1), (0, 2), (0, 3), (1, 2)]) (p := (3 : Fin 4)) (A' := []) (E' := [(0, 1), (0, 2), (1, 2)]) (k := 4) (by decide) (by decide) (by decide) (by decide) (gfn_base (E := [(0, 1), (0, 2), (1, 2)]) (Eb := Eb_K3) (fun i : Fin 4 => match i.val with | 0 => (0 : Fin 3) | 1 => (1 : Fin 3) | 2 => (2 : Fin 3) | 3 => (0 : Fin 3) | _ => (0 : Fin 3)) (by decide) base_K3_gfn)

theorem conj_13 : ∀ t : ℕ, HasCircuitSize 5 (fun x : Fin 5 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4)) t → 6 ≤ t := by
  have heq : (fun x : Fin 5 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4)) = gfn (n := 5) [] [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)] := by
    funext x; simp [gfn, Bool.or_assoc]
  rw [heq]
  exact gfn_fix0 (A := []) (E := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]) (p := (3 : Fin 5)) (A' := []) (E' := [(0, 1), (0, 2), (1, 2), (1, 4)]) (k := 5) (by decide) (by decide) (by decide) (by decide) (gfn_fix0 (A := []) (E := [(0, 1), (0, 2), (1, 2), (1, 4)]) (p := (4 : Fin 5)) (A' := []) (E' := [(0, 1), (0, 2), (1, 2)]) (k := 4) (by decide) (by decide) (by decide) (by decide) (gfn_base (E := [(0, 1), (0, 2), (1, 2)]) (Eb := Eb_K3) (fun i : Fin 5 => match i.val with | 0 => (0 : Fin 3) | 1 => (1 : Fin 3) | 2 => (2 : Fin 3) | 3 => (0 : Fin 3) | 4 => (0 : Fin 3) | _ => (0 : Fin 3)) (by decide) base_K3_gfn))

theorem conj_32 : ∀ t : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5)) t → 8 ≤ t := by
  have heq : (fun x : Fin 6 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4) || (x 2 && x 5)) = gfn (n := 6) [] [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)] := by
    funext x; simp [gfn, Bool.or_assoc]
  rw [heq]
  exact gfn_base (E := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)]) (Eb := Eb_NET) (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => (0 : Fin 6)) (by decide) base_NET_gfn

end PEqualNP.Outside.L_meta_927_aux


namespace Inl.PadOr
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool, ∃ t : List Bool,
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w = w ++ t ∧
      t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [ht]; simp
    · simp [hl]

def addOr (C : Circuit) (n a : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨GateOp.or, [a, C.output]⟩], n + C.gates.length⟩

theorem addOr_eval (C : Circuit) (x : List Bool) (a : ℕ) (ha : a < x.length) :
    (addOr C x.length a).eval x = (x.getD a false || C.eval x) := by
  obtain ⟨t, ht, hl⟩ := fold_prefix C.gates x
  have hw : C.wires x = x ++ t := ht
  have hw2 : (addOr C x.length a).wires x =
      C.wires x ++ [GateOp.or.eval ([a, C.output].map fun i => (C.wires x).getD i false)] := by
    simp [addOr, Circuit.wires, List.foldl_append]
  have hlen : (C.wires x).length = x.length + C.gates.length := by
    rw [hw, List.length_append, hl]
  unfold Circuit.eval
  rw [hw2]
  have hout : (addOr C x.length a).output = (C.wires x).length := by
    simp [addOr, hlen]
  rw [hout, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  have hxa : (C.wires x).getD a false = x.getD a false := by
    rw [hw, List.getD_append _ _ _ _ ha]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, hxa,
    Bool.or_false]
  rfl

theorem pad_up (n s : ℕ) (f : (Fin n → Bool) → Bool) (h : HasCircuitSize n f s) :
    HasCircuitSize (n + 1)
      (fun x : Fin (n + 1) → Bool => x (Fin.last n) || f (fun i : Fin n => x i.castSucc))
      (s + 1) := by
  obtain ⟨C, ok, hsz, hev⟩ := relabel_size (Fin.castSucc : Fin n → Fin (n + 1)) f s h
  refine ⟨addOr C (n + 1) n, ?_, ?_, ?_⟩
  · intro g hg
    simp only [addOr, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact ok g hg
    · subst hg; simp
  · have : C.gates.length ≤ s := hsz
    simp [addOr, Circuit.size]; omega
  · intro x
    have hl : (List.ofFn x).length = n + 1 := List.length_ofFn
    have e := addOr_eval C (List.ofFn x) n (by rw [hl]; omega)
    rw [hl] at e
    rw [e, hev x]
    have : (List.ofFn x).getD n false = x (Fin.last n) := by
      rw [List.getD_eq_getElem _ _ (by rw [hl]; omega), List.getElem_ofFn]; rfl
    rw [this]; rfl

end Inl.PadOr

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

theorem size_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s t : ℕ} (h : HasCircuitSize n f s)
    (hst : s ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, ok, hs, hev⟩ := h
  exact ⟨C, ok, le_trans hs hst, hev⟩

theorem size_congr {n : ℕ} {f f' : (Fin n → Bool) → Bool} {s : ℕ} (h : HasCircuitSize n f s)
    (e : ∀ x, f x = f' x) : HasCircuitSize n f' s := by
  have : f = f' := funext e
  subst this; exact h

theorem size_zero {n : ℕ} {f : (Fin n → Bool) → Bool} (h : HasCircuitSize n f 0) :
    (∀ x, f x = false) ∨ ∃ i : Fin n, ∀ x, f x = x i := by
  obtain ⟨C, _, hs, hev⟩ := h
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (by unfold Circuit.size at hs; omega)
  have hw : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = (List.ofFn x).getD C.output false := by
    intro x; unfold Circuit.eval Circuit.wires; rw [hg]; rfl
  by_cases ho : C.output < n
  · right
    refine ⟨⟨C.output, ho⟩, fun x => ?_⟩
    rw [← hev x, hw x, List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_ofFn]
  · left
    intro x
    rw [← hev x, hw x, List.getD_eq_default _ _ (by simp; omega)]

theorem t1 {M : ℕ} (f : (Fin M → Bool) → Bool) (p : Fin M) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin M → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin M → Bool, f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize M f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize M (fun x => f (Function.update x p b)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := p.2; omega⟩
  cases s with
  | zero =>
    exfalso
    rcases size_zero h with h0 | ⟨i, hi⟩
    · obtain ⟨x, hx⟩ := hdep
      exact hx (by rw [h0, h0])
    · by_cases hip : i = p
      · subst hip
        obtain ⟨x, y, hxy⟩ := hnc
        exact hxy (by rw [hi, hi]; simp)
      · obtain ⟨x, hx⟩ := hdep
        exact hx (by rw [hi, hi, Function.update_of_ne hip])
  | succ s =>
    exact ⟨s, le_refl _, Inl.Forest.one_gate_at n f p b s hdep hnc h⟩

theorem t2 {M : ℕ} (f : (Fin M → Bool) → Bool) (p : Fin M) (s : ℕ)
    (hdep : ∃ x : Fin M → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin M → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize M f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize M (fun x => f (Function.update x p b)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := p.2; omega⟩
  exact gate_elim_at n f p s hdep hnc h

theorem pre_gate {M : ℕ} (H : (Fin (M + 1) → Bool) → Bool) (o : GateOp)
    (ho : o = GateOp.and ∨ o = GateOp.or) (i j : Fin M) (s : ℕ)
    (h : HasCircuitSize (M + 1) H s) :
    HasCircuitSize M (fun x => H (Fin.snoc x (o.eval [x i, x j]) : Fin (M + 1) → Bool))
      (s + 1) := by
  obtain ⟨C, ok, hs, hev⟩ := h
  refine ⟨⟨⟨o, [i.val, j.val]⟩ :: C.gates, C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨?_, by simp⟩
      rcases ho with rfl | rfl <;> simp
    · exact ok g hg
  · have : C.gates.length ≤ s := hs
    show (⟨o, [i.val, j.val]⟩ :: C.gates).length ≤ s + 1
    simp; omega
  · intro x
    show _ = H _
    rw [← hev]
    have hx : ∀ k : Fin M, (List.ofFn x).getD k.val false = x k := by
      intro k
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hsn : List.ofFn (Fin.snoc x (o.eval [x i, x j]) : Fin (M + 1) → Bool)
        = List.ofFn x ++ [o.eval [x i, x j]] := by
      rw [List.ofFn_succ']
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, List.map_cons, List.map_nil]
    rw [hx i, hx j, ← hsn]

theorem sub_or {M : ℕ} (H : (Fin M → Bool) → Bool) (j k : Fin M) (s : ℕ)
    (h : HasCircuitSize M H s) :
    HasCircuitSize M (fun x => H (Function.update x j (x j || x k))) (s + 1) := by
  let π : Fin M → Fin (M + 1) := fun i => if i = j then Fin.last M else i.castSucc
  have h1 := relabel_size π H s h
  have h2 := pre_gate (fun z => H (z ∘ π)) GateOp.or (Or.inr rfl) j k s h1
  refine size_congr h2 (fun x => ?_)
  show H _ = H _
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp [π, GateOp.eval]
  · simp [π, hi]

theorem or_last {M : ℕ} : ∀ (A : List (Fin M)) (H : (Fin (M + 1) → Bool) → Bool) (s : ℕ),
    A ≠ [] → HasCircuitSize (M + 1) H s →
    HasCircuitSize M (fun x => H (Fin.snoc x (A.any x) : Fin (M + 1) → Bool))
      (s + A.length - 1)
  | [], _, _, hA, _ => absurd rfl hA
  | [w], H, s, _, h => by
    have := relabel_size (Fin.lastCases w (fun i => i) : Fin (M + 1) → Fin M) H s h
    refine size_congr (size_mono this (by simp)) (fun x => ?_)
    show H _ = H _
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  | w :: w' :: A, H, s, _, h => by
    let π3 : Fin (M + 1) → Fin (M + 2) :=
      Fin.lastCases (Fin.last (M + 1)) (fun i => i.castSucc.castSucc)
    have h3 := relabel_size π3 H s h
    have h2 := pre_gate (fun z => H (z ∘ π3)) GateOp.or (Or.inr rfl) w.castSucc (Fin.last M)
      s h3
    have ih := or_last (w' :: A) _ (s + 1) (by simp) h2
    refine size_congr (size_mono ih (by simp; omega)) (fun x => ?_)
    show H _ = H _
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [π3, GateOp.eval]
    · simp [π3]

theorem any_toList {M : ℕ} (A : Finset (Fin M)) (x : Fin M → Bool) :
    A.toList.any x = decide (∃ w ∈ A, x w = true) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

theorem add_star {M : ℕ} (H : (Fin M → Bool) → Bool) (v : Fin M) (A : Finset (Fin M))
    (hA : A.Nonempty) (s : ℕ) (h : HasCircuitSize M H s) :
    HasCircuitSize M (fun x => H x || (x v && decide (∃ w ∈ A, x w = true)))
      (s + A.card + 1) := by
  have h1 := Inl.PadOr.pad_up M s H h
  let π : Fin (M + 1) → Fin (M + 2) :=
    Fin.lastCases (Fin.last (M + 1)) (fun i => i.castSucc.castSucc)
  have h1' := relabel_size π _ (s + 1) h1
  have h2 := pre_gate _ GateOp.and (Or.inl rfl) v.castSucc (Fin.last M) (s + 1) h1'
  have hne : A.toList ≠ [] := by
    intro h0
    exact hA.ne_empty (Finset.toList_eq_nil.1 h0)
  have h3 := or_last A.toList _ (s + 1 + 1) hne h2
  refine size_congr (size_mono h3 (by rw [Finset.length_toList]; omega)) (fun x => ?_)
  simp only [π, Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc, any_toList, GateOp.eval]
  cases H x <;> simp

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.Forest
open SimpleGraph

variable {N : ℕ}

def Ign (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (g : (Fin N → Bool) → Bool) : Prop :=
  ∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) →
    g x = g x'

def Sep (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r'

def GH (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) : Prop :=
  (∃ x, g x = true) ∧ (∃ x, g x = false) ∧
    (∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ g x = false) ∧
    (∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ g x = false)

noncomputable def Fg (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (x : Fin N → Bool) :
    Bool :=
  g x || F T ∅ x

noncomputable def P (N : ℕ) (g : (Fin N → Bool) → Bool) (S : Finset (Fin N))
    (z : Fin (N + N) → Bool) : Bool :=
  g (fun i => z (Fin.castAdd N i)) ||
    @decide (∃ r ∈ S, z (Fin.castAdd N r) = true ∧ z (Fin.natAdd N r) = true)
      (Classical.propDecidable _)

theorem P_true (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (z : Fin (N + N) → Bool) :
    P N g S z = true ↔ (g (fun i => z (Fin.castAdd N i)) = true ∨
      ∃ r ∈ S, z (Fin.castAdd N r) = true ∧ z (Fin.natAdd N r) = true) := by
  unfold P
  rw [Bool.or_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem Ign_mono {T T' : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hle : T' ≤ T) (h : Ign T R g) : Ign T' R g := by
  intro x x' hx
  apply h
  intro i hi
  apply hx
  rcases hi with hi | hi
  · exact Or.inl hi
  · exact Or.inr (fun j hj => hi j (hle hj))

theorem Sep_mono {T T' : SimpleGraph (Fin N)} {R : Finset (Fin N)} (hle : T' ≤ T) (h : Sep T R) :
    Sep T' R := fun r hr r' hr' hrr => h r hr r' hr' (hrr.mono hle)

theorem Ign_upd {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (h : Ign T R g) {a w : Fin N} (haR : a ∉ R) (haw : T.Adj a w) (x : Fin N → Bool) (b : Bool) :
    g (Function.update x a b) = g x := by
  apply h
  intro i hi
  have hia : i ≠ a := by
    rintro rfl
    rcases hi with hi | hi
    · exact haR hi
    · exact hi w haw
  exact Function.update_of_ne hia _ _

theorem sep_adj {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (h : Sep T R) {i j : Fin N}
    (hij : T.Adj i j) (hi : i ∈ R) (hj : j ∈ R) : False :=
  hij.ne (h i hi j hj hij.reachable)

theorem F_false_iff (T : SimpleGraph (Fin N)) (x : Fin N → Bool) :
    F T ∅ x = false ↔ ∀ i j, T.Adj i j → x i = false ∨ x j = false := by
  rw [Bool.eq_false_iff, ne_eq, F_true]
  constructor
  · intro h i j hij
    by_contra hc
    push Not at hc
    exact h (Or.inr ⟨i, j, hij, by simpa using hc.1, by simpa using hc.2⟩)
  · rintro h (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at ha
    · rcases h i j hij with h' | h'
      · rw [h'] at hi; exact Bool.false_ne_true hi
      · rw [h'] at hj; exact Bool.false_ne_true hj

noncomputable def zf (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (x0 : Fin N → Bool) :
    Fin N → Bool :=
  fun i => @ite _ (i ∉ R ∧ ∃ j, T.Adj i j) (Classical.propDecidable _) false (x0 i)

theorem zf_fresh {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (x0 : Fin N → Bool) {i j : Fin N}
    (hi : i ∉ R) (hij : T.Adj i j) : zf T R x0 i = false := by
  unfold zf
  rw [@ite_eq_left _ (Classical.propDecidable _) ⟨hi, j, hij⟩]

theorem zf_root {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (x0 : Fin N → Bool) {i : Fin N}
    (hi : i ∈ R) : zf T R x0 i = x0 i := by
  unfold zf
  rw [@ite_eq_right _ (Classical.propDecidable _) (fun h => h.1 hi)]

theorem zf_g {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (h : Ign T R g) (x0 : Fin N → Bool) : g (zf T R x0) = g x0 := by
  apply h
  intro i hi
  unfold zf
  rw [@ite_eq_right _ (Classical.propDecidable _)]
  rintro ⟨hiR, j, hij⟩
  rcases hi with hi | hi
  · exact hiR hi
  · exact hi j hij

theorem F_zf {T T1 : SimpleGraph (Fin N)} {R : Finset (Fin N)} (hsep : Sep T R) (hle : T1 ≤ T)
    (x0 : Fin N → Bool) : F T1 ∅ (zf T R x0) = false := by
  rw [F_false_iff]
  intro i j hij
  have hij' := hle hij
  by_cases hi : i ∈ R
  · by_cases hj : j ∈ R
    · exact (sep_adj hsep hij' hi hj).elim
    · exact Or.inr (zf_fresh x0 hj hij'.symm)
  · exact Or.inl (zf_fresh x0 hi hij')

theorem Fg_nc {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hG : GH g R) (hsep : Sep T R) (hign : Ign T R g) : ∃ x y, Fg g T x ≠ Fg g T y := by
  obtain ⟨x1, hx1⟩ := hG.1
  obtain ⟨x2, hx2⟩ := hG.2.1
  refine ⟨x1, zf T R x2, ?_⟩
  have e1 : Fg g T x1 = true := by unfold Fg; rw [hx1]; rfl
  have e2 : Fg g T (zf T R x2) = false := by
    unfold Fg; rw [zf_g hign, hx2, F_zf hsep le_rfl]; rfl
  rw [e1, e2]; simp

theorem Fg_ess {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hG : GH g R) (hsep : Sep T R) (hign : Ign T R g) {a l : Fin N} (hl : l ∉ R)
    (hal : T.Adj a l) :
    ∃ x, Fg g T (Function.update x l (!x l)) ≠ Fg g T x := by
  have hla : l ≠ a := hal.ne.symm
  suffices hy : ∃ y : Fin N → Bool, g y = false ∧ y a = true ∧ y l = false ∧ F T ∅ y = false by
    obtain ⟨y, hgy, hya, hyl, hFy⟩ := hy
    refine ⟨y, ?_⟩
    have h1 : Fg g T (Function.update y l (!y l)) = true := by
      unfold Fg
      rw [Bool.or_eq_true, F_true]
      right; right
      refine ⟨a, l, hal, ?_, ?_⟩
      · rw [Function.update_of_ne hla.symm]; exact hya
      · rw [hyl]; simp
    have h2 : Fg g T y = false := by unfold Fg; rw [hgy, hFy]; rfl
    rw [h1, h2]; simp
  by_cases haR : a ∈ R
  · obtain ⟨x0, hx0a, hx0g⟩ := hG.2.2.1 a haR
    exact ⟨zf T R x0, by rw [zf_g hign]; exact hx0g, by rw [zf_root x0 haR]; exact hx0a,
      zf_fresh x0 hl hal.symm, F_zf hsep le_rfl x0⟩
  · obtain ⟨x0, hx0g, hx0p⟩ : ∃ x0 : Fin N → Bool, g x0 = false ∧
        ∀ p ∈ R, T.Adj a p → x0 p = false := by
      by_cases hp : ∃ p ∈ R, T.Adj a p
      · obtain ⟨p, hpR, hap⟩ := hp
        obtain ⟨x0, hx0p, hx0g⟩ := hG.2.2.2 p hpR
        refine ⟨x0, hx0g, fun p' hp'R hap' => ?_⟩
        have : p' = p := hsep p' hp'R p hpR (hap'.symm.reachable.trans hap.reachable)
        rw [this]; exact hx0p
      · push Not at hp
        obtain ⟨x0, hx0g⟩ := hG.2.1
        exact ⟨x0, hx0g, fun p hpR hap => absurd hap (hp p hpR)⟩
    refine ⟨Function.update (zf T R x0) a true, ?_, by simp, ?_, ?_⟩
    · rw [Ign_upd hign haR hal, zf_g hign]; exact hx0g
    · rw [Function.update_of_ne hla]; exact zf_fresh x0 hl hal.symm
    · rw [F_false_iff]
      intro i j hij
      by_cases hia : i = a
      · subst hia
        right
        rw [Function.update_of_ne hij.ne.symm]
        by_cases hj : j ∈ R
        · rw [zf_root x0 hj]; exact hx0p j hj hij
        · exact zf_fresh x0 hj hij.symm
      by_cases hja : j = a
      · subst hja
        left
        rw [Function.update_of_ne hij.ne]
        by_cases hi : i ∈ R
        · rw [zf_root x0 hi]; exact hx0p i hi hij.symm
        · exact zf_fresh x0 hi hij
      rw [Function.update_of_ne hia, Function.update_of_ne hja]
      by_cases hi : i ∈ R
      · by_cases hj : j ∈ R
        · exact (sep_adj hsep hij hi hj).elim
        · exact Or.inr (zf_fresh x0 hj hij.symm)
      · exact Or.inl (zf_fresh x0 hi hij)

theorem Fg_res0 {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hign : Ign T R g) {l a : Fin N} (hl : l ∉ R) (hla : T.Adj l a)
    (hleaf : ∀ w, T.Adj l w → w = a) (x : Fin N → Bool) :
    Fg g T (Function.update x l false) = Fg g (T.deleteEdges {s(l, a)}) x := by
  unfold Fg
  rw [Ign_upd hign hl hla, restrict_false T ∅ l a (by simp) hleaf x]

theorem Fg_res1 {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hign : Ign T R g) {l a q : Fin N} (hl : l ∉ R) (hla : T.Adj l a)
    (hleaf : ∀ w, T.Adj l w → w = a) (hq : ∀ w, T.Adj a w → w = l ∨ w = q)
    (x : Fin N → Bool) :
    Fg g T (Function.update x l true) =
      (g x || F (T.deleteEdges {s(a, l), s(a, q)}) (insert a ∅) x) := by
  unfold Fg
  rw [Ign_upd hign hl hla, restrict_true T ∅ l a q (by simp) hla hleaf hq x]

theorem F_resA (T : SimpleGraph (Fin N)) (a : Fin N) (ha : ∀ i j, T.Adj i j → i ≠ a)
    (x : Fin N → Bool) : F T (insert a ∅) (Function.update x a false) = F T ∅ x := by
  apply F_eq
  constructor
  · rintro (⟨b, hb, hx⟩ | ⟨i, j, hij, hi, hj⟩)
    · rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · simp at hx
      · simp at hb
    · right
      refine ⟨i, j, hij, ?_, ?_⟩
      · rwa [Function.update_of_ne (ha i j hij)] at hi
      · rwa [Function.update_of_ne (ha j i hij.symm)] at hj
  · rintro (⟨b, hb, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at hb
    · right
      refine ⟨i, j, hij, ?_, ?_⟩
      · rwa [Function.update_of_ne (ha i j hij)]
      · rwa [Function.update_of_ne (ha j i hij.symm)]

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open SimpleGraph

variable {N : ℕ}

theorem longest_to {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V) :
    ∃ (b : V) (P : G.Walk b z), P.IsPath ∧
      ∀ (d : V) (Q : G.Walk d z), Q.IsPath → Q.length ≤ P.length := by
  by_contra hno
  push Not at hno
  have hk : ∀ k : ℕ, ∃ (b : V) (P : G.Walk b z), P.IsPath ∧ k ≤ P.length := by
    intro k
    induction k with
    | zero => exact ⟨z, Walk.nil, Walk.IsPath.nil, le_refl _⟩
    | succ k ih =>
      obtain ⟨b, P, hP, hk⟩ := ih
      obtain ⟨d, Q, hQ, hlt⟩ := hno b P hP
      exact ⟨d, Q, hQ, by omega⟩
  obtain ⟨b, P, hP, hle⟩ := hk (Fintype.card V)
  have := hP.length_lt
  omega

theorem comp2 {T : SimpleGraph (Fin N)} {z l : Fin N} (hz : ∀ w, T.Adj z w → w = l)
    (hl : ∀ w, T.Adj l w → w = z) :
    ∀ {x y : Fin N} (_ : T.Walk x y), (x = z ∨ x = l) → (y = z ∨ y = l)
  | _, _, Walk.nil, h => h
  | _, _, Walk.cons hxy W', h => by
    refine comp2 hz hl W' ?_
    rcases h with rfl | rfl
    · exact Or.inr (hz _ hxy)
    · exact Or.inl (hl _ hxy)

def IsBase (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) : Prop :=
  ∀ u v, T.Adj u v → (u ∈ R ∨ v ∈ R) ∧ (∀ w, T.Adj u w → w = v) ∧ (∀ w, T.Adj v w → w = u)

theorem config (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (hac : T.IsAcyclic)
    (hsep : Sep T R) (hnb : ¬ IsBase T R) :
    (∃ a l l' : Fin N, l' ≠ l ∧ T.Adj a l ∧ T.Adj a l' ∧ l ∉ R ∧ l' ∉ R ∧
      (∀ w, T.Adj l w → w = a) ∧ (∀ w, T.Adj l' w → w = a)) ∨
    (∃ a l q : Fin N, a ∉ R ∧ l ∉ R ∧ T.Adj a l ∧ (∀ w, T.Adj l w → w = a) ∧
      (∀ w, T.Adj a w → w = l ∨ w = q)) := by
  classical
  unfold IsBase at hnb
  push Not at hnb
  obtain ⟨u, v, huv, hbad⟩ := hnb
  obtain ⟨z, hzu, hzR⟩ : ∃ z, T.Reachable z u ∧ ∀ w, T.Reachable z w → w ∈ R → w = z := by
    by_cases hr : ∃ r ∈ R, T.Reachable u r
    · obtain ⟨r, hrR, hur⟩ := hr
      exact ⟨r, hur.symm, fun w hzw hwR => hsep w hwR r hrR hzw.symm⟩
    · push Not at hr
      exact ⟨u, Reachable.refl u, fun w huw hwR => absurd huw (hr w hwR)⟩
  obtain ⟨l, P, hP, hmax⟩ := longest_to T z
  have hlen : 1 ≤ P.length := by
    by_cases huz : u = z
    · subst huz
      have hQ : (Walk.cons huv.symm Walk.nil : T.Walk v u).IsPath := by
        simp only [Walk.cons_isPath_iff, Walk.support_nil, List.mem_singleton]
        exact ⟨Walk.IsPath.nil, fun h => huv.ne h.symm⟩
      have := hmax v _ hQ
      simpa using this
    · obtain ⟨W⟩ := hzu.symm
      have hQ := (W.toPath).2
      have h1 := hmax u _ hQ
      have h2 : (W.toPath : T.Walk u z).length ≠ 0 := by
        intro h0
        exact huz (Walk.eq_of_length_eq_zero h0)
      omega
  cases P with
  | nil => simp at hlen
  | @cons _ a _ hla P' =>
    have hP' : P'.IsPath := ((Walk.cons_isPath_iff _ _).1 hP).1
    have hlP' : l ∉ P'.support := ((Walk.cons_isPath_iff _ _).1 hP).2
    have hzl : l ≠ z := by
      rintro rfl
      exact hlP' P'.end_mem_support
    have hreach : ∀ w, w ∈ (Walk.cons hla P').support → T.Reachable z w := by
      intro w hw
      exact ⟨((Walk.cons hla P').dropUntil w hw).reverse⟩
    have hlR : l ∉ R := fun h => hzl (hzR l (hreach l (by simp)) h)
    have hleaf : ∀ w, T.Adj l w → w = a := by
      intro w hw
      by_cases hm : w ∈ (Walk.cons hla P').support
      · have := hac.eq_snd_of_adj_start hP hw hm
        simpa using this
      · exfalso
        have hQ : (Walk.cons hw.symm (Walk.cons hla P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hP, hm⟩
        have := hmax _ _ hQ
        simp at this
    cases P' with
    | nil =>

      have hstar : ∀ w, T.Adj z w → ∀ u', T.Adj w u' → u' = z := by
        intro w hw u' hu'
        by_contra hne
        have hwa : w ≠ z := hw.ne.symm
        have hQ : (Walk.cons hu'.symm (Walk.cons hw.symm Walk.nil) : T.Walk u' z).IsPath := by
          simp [Walk.cons_isPath_iff, hwa, hne, hu'.ne.symm]
        have := hmax _ _ hQ
        simp at this
      by_cases hw : ∃ w, T.Adj z w ∧ w ≠ l
      · obtain ⟨w, haw, hwl⟩ := hw
        left
        have hwR : w ∉ R := fun h => haw.ne (hzR w haw.reachable h).symm
        exact ⟨z, l, w, hwl, hla.symm, haw, hlR, hwR, hleaf, hstar w haw⟩
      · push Not at hw
        by_cases haR : z ∈ R
        · exfalso
          have hc : ∀ {x y : Fin N} (_ : T.Walk x y), (x = z ∨ x = l) → (y = z ∨ y = l) :=
            comp2 hw hleaf
          obtain ⟨W⟩ := hzu
          have hu := hc W (Or.inl rfl)
          rcases hu with hu | hu
          · rw [hu] at huv hbad
            have hv : v = l := hw v huv
            obtain ⟨w, hvw, hwu⟩ := hbad (Or.inl haR) (fun w hw' => by rw [hw w hw', hv])
            rw [hv] at hvw
            exact hwu (hleaf w hvw)
          · rw [hu] at huv hbad
            have hv : v = z := hleaf v huv
            rw [hv] at hbad
            obtain ⟨w, hvw, hwu⟩ := hbad (Or.inr haR) (fun w hw' => hleaf w hw')
            exact hwu (hw w hvw)
        · right
          exact ⟨z, l, l, haR, hlR, hla.symm, hleaf, fun w hw' => Or.inl (hw w hw')⟩
    | @cons _ b _ hab P'' =>
      have hPab : (Walk.cons hab P'').IsPath := hP'
      have haP'' : a ∉ P''.support := ((Walk.cons_isPath_iff _ _).1 hPab).2
      have haz : a ≠ z := by
        rintro rfl
        exact haP'' P''.end_mem_support
      have haR : a ∉ R := fun h => haz (hzR a (hreach a (by simp)) h)
      have hreach_a : T.Reachable z a := hreach a (by simp)

      have hoff : ∀ w, T.Adj a w → w ∉ (Walk.cons hab P'').support →
          ∀ u', T.Adj w u' → u' = a := by
        intro w hw hwm u' hu'
        have hQ : (Walk.cons hw.symm (Walk.cons hab P'')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hPab, hwm⟩
        by_cases hm : u' ∈ (Walk.cons hw.symm (Walk.cons hab P'')).support
        · have := hac.eq_snd_of_adj_start hQ hu' hm
          simpa using this
        · exfalso
          have hQ2 : (Walk.cons hu'.symm (Walk.cons hw.symm (Walk.cons hab P''))).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hQ, hm⟩
          have := hmax _ _ hQ2
          simp at this
      by_cases hw : ∃ w, T.Adj a w ∧ w ≠ l ∧ w ∉ (Walk.cons hab P'').support
      · obtain ⟨w, haw, hwl, hwm⟩ := hw
        left
        have hwz : w ≠ z := by
          rintro rfl
          exact hwm (Walk.end_mem_support _)
        have hwR : w ∉ R := fun h => hwz (hzR w (hreach_a.trans haw.reachable) h)
        exact ⟨a, l, w, hwl, hla.symm, haw, hlR, hwR, hleaf, hoff w haw hwm⟩
      · push Not at hw
        right
        refine ⟨a, l, b, haR, hlR, hla.symm, hleaf, fun w haw => ?_⟩
        by_cases hm : w ∈ (Walk.cons hab P'').support
        · right
          have := hac.eq_snd_of_adj_start hPab haw hm
          simpa using this
        · left
          by_contra hwl
          exact hm (hw w haw hwl)

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

def LowOut (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (T : SimpleGraph (Fin N))
    (m s : ℕ) : Prop :=
  ∃ (C S' : Finset (Fin N)) (s' : ℕ), Cov T C ∧ S' ⊆ C ∧ S' ⊆ R ∧
    HasCircuitSize (N + N) (P N g S') s' ∧ s' + m + C.card ≤ s + 2 * S'.card

theorem low_base {g : (Fin N → Bool) → Bool} {R : Finset (Fin N)} {T : SimpleGraph (Fin N)}
    (hsep : Sep T R) (hign : Ign T R g) (hb : IsBase T R) (s : ℕ)
    (h : HasCircuitSize N (Fg g T) s) : LowOut g R T T.edgeSet.ncard s := by
  classical
  set S' := R.filter (fun r => ∃ w, T.Adj r w) with hS'
  have huniq : ∀ i j, T.Adj i j → ∀ w, T.Adj i w → w = j := by
    intro i j hij w hw
    exact (hb i j hij).2.1 w hw
  let π : Fin N → Fin (N + N) := fun i =>
    if hi : i ∉ R ∧ ∃ j, T.Adj i j then Fin.natAdd N (Classical.choose hi.2)
    else Fin.castAdd N i
  have hπr : ∀ i, (i ∈ R ∨ ∀ j, ¬ T.Adj i j) → π i = Fin.castAdd N i := by
    intro i hi
    simp only [π]
    rw [dite_eq_right]
    rintro ⟨h1, j, hj⟩
    rcases hi with hi | hi
    · exact h1 hi
    · exact hi j hj
  have hπf : ∀ i j, i ∉ R → T.Adj i j → π i = Fin.natAdd N j := by
    intro i j hi hij
    simp only [π]
    rw [dite_eq_left ⟨hi, j, hij⟩]
    congr 1
    exact huniq i j hij _ (Classical.choose_spec (⟨j, hij⟩ : ∃ j, T.Adj i j))
  have hrel := relabel_size π (Fg g T) s h
  have heq : ∀ z, Fg g T (z ∘ π) = P N g S' z := by
    intro z
    unfold Fg P
    have hg : g (z ∘ π) = g (fun i => z (Fin.castAdd N i)) :=
      hign _ _ (fun i hi => by simp only [Function.comp]; rw [hπr i hi])
    rw [hg]
    congr 1
    rw [Bool.eq_iff_iff, F_true, @decide_eq_true_iff _ (Classical.propDecidable _)]
    constructor
    · rintro (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
      · simp at ha
      · rcases (hb i j hij).1 with hiR | hjR
        · have hjR : j ∉ R := fun h => sep_adj hsep hij hiR h
          refine ⟨i, Finset.mem_filter.2 ⟨hiR, j, hij⟩, ?_, ?_⟩
          · simpa [Function.comp, hπr i (Or.inl hiR)] using hi
          · simpa [Function.comp, hπf j i hjR hij.symm] using hj
        · have hiR : i ∉ R := fun h => sep_adj hsep hij h hjR
          refine ⟨j, Finset.mem_filter.2 ⟨hjR, i, hij.symm⟩, ?_, ?_⟩
          · simpa [Function.comp, hπr j (Or.inl hjR)] using hj
          · simpa [Function.comp, hπf i j hiR hij] using hi
    · rintro ⟨r, hr, h1, h2⟩
      obtain ⟨hrR, w, hrw⟩ := Finset.mem_filter.1 hr
      have hwR : w ∉ R := fun h => sep_adj hsep hrw hrR h
      right
      refine ⟨r, w, hrw, ?_, ?_⟩
      · show z (π r) = true
        rw [hπr r (Or.inl hrR)]; exact h1
      · show z (π w) = true
        rw [hπf w r hwR hrw.symm]; exact h2
  have hcov : Cov T S' := by
    intro u v huv
    rcases (hb u v huv).1 with hu | hv
    · exact Or.inl (Finset.mem_filter.2 ⟨hu, v, huv⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hv, u, huv.symm⟩)
  have hE : T.edgeSet.ncard ≤ S'.card := by
    let φ : Fin N → Sym2 (Fin N) := fun r =>
      if hr : ∃ w, T.Adj r w then s(r, Classical.choose hr) else s(r, r)
    have hφ : ∀ u v, T.Adj u v → φ u = s(u, v) := by
      intro u v huv
      simp only [φ]
      rw [dite_eq_left ⟨v, huv⟩]
      rw [huniq u v huv _ (Classical.choose_spec (⟨v, huv⟩ : ∃ w, T.Adj u w))]
    have hsub : T.edgeSet ⊆ ↑(S'.image φ) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at he
        rw [Finset.coe_image]
        rcases (hb u v he).1 with hu | hv
        · exact ⟨u, Finset.mem_filter.2 ⟨hu, v, he⟩, hφ u v he⟩
        · refine ⟨v, Finset.mem_filter.2 ⟨hv, u, he.symm⟩, ?_⟩
          rw [hφ v u he.symm]
          exact Sym2.eq_swap
    calc T.edgeSet.ncard ≤ (↑(S'.image φ) : Set (Sym2 (Fin N))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (S'.image φ).card := Set.ncard_coe_finset _
      _ ≤ S'.card := Finset.card_image_le
  refine ⟨S', S', s, hcov, subset_refl _, Finset.filter_subset _ _, size_congr hrel heq, ?_⟩
  omega

theorem not_mem_single {l a i j : Fin N} (he : ¬ s(i, j) = s(l, a)) :
    ¬ s(i, j) ∈ ({s(l, a)} : Set (Sym2 (Fin N))) := by
  rw [Set.mem_singleton_iff]; exact he

theorem lower (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (hG : GH g R) :
    ∀ (m : ℕ) (T : SimpleGraph (Fin N)) (s : ℕ), T.edgeSet.ncard = m → T.IsAcyclic →
      Sep T R → Ign T R g → HasCircuitSize N (Fg g T) s → LowOut g R T m s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T s hm hac hsep hign h
  by_cases hb : IsBase T R
  · rw [← hm]; exact low_base hsep hign hb s h
  rcases config T R hac hsep hb with
    ⟨a, l, l', hll', hal, hal', hlR, hl'R, hleaf, hleaf'⟩ |
    ⟨a, l, q, haR, hlR, hal, hleaf, hq⟩
  ·
    set T0 := T.deleteEdges {s(l, a)} with hT0
    have hle0 : T0 ≤ T := deleteEdges_le _
    have hm0 : T0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T l a hal.symm
    have hres : ∀ x, Fg g T (Function.update x l false) = Fg g T0 x :=
      Fg_res0 hign hlR hal.symm hleaf
    obtain ⟨s0, hs0, h0⟩ := t1 (Fg g T) l false s (Fg_ess hG hsep hign hlR hal) (by
        obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle0 hsep) (Ign_mono hle0 hign)
        exact ⟨x, y, by rw [hres, hres]; exact hxy⟩) h
    have h0' : HasCircuitSize N (Fg g T0) s0 := size_congr h0 hres
    obtain ⟨C', S', s', hC', hS'C, hS'R, hP', hineq⟩ := ih _ (by omega) T0 s0 rfl
      (hac.anti hle0) (Sep_mono hle0 hsep) (Ign_mono hle0 hign) h0'
    have hT0al' : T0.Adj a l' := by
      refine (deleteEdges_adj).2 ⟨hal', not_mem_single ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hal.ne h1
      · exact hll' h2
    refine ⟨insert a (C'.erase l'), S', s', ?_, ?_, hS'R, hP', ?_⟩
    · intro i j hij
      by_cases he : s(i, j) = s(l, a)
      · rcases Sym2.eq_iff.1 he with ⟨_, hj⟩ | ⟨hi, _⟩
        · exact Or.inr (by rw [hj]; exact Finset.mem_insert_self _ _)
        · exact Or.inl (by rw [hi]; exact Finset.mem_insert_self _ _)
      · have hij0 : T0.Adj i j := (deleteEdges_adj).2 ⟨hij, not_mem_single he⟩
        by_cases hil' : i = l'
        · rw [hil'] at hij
          exact Or.inr (by rw [hleaf' j hij]; exact Finset.mem_insert_self _ _)
        by_cases hjl' : j = l'
        · rw [hjl'] at hij
          exact Or.inl (by rw [hleaf' i hij.symm]; exact Finset.mem_insert_self _ _)
        rcases hC' i j hij0 with hi | hj
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hil', hi⟩))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjl', hj⟩))
    · intro r hr
      have hrl' : r ≠ l' := fun e => hl'R (e ▸ hS'R hr)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hrl', hS'C hr⟩)
    · have hcard : (insert a (C'.erase l')).card ≤ C'.card := by
        by_cases haC : a ∈ C'
        · have : a ∈ C'.erase l' := Finset.mem_erase.2 ⟨hal'.ne, haC⟩
          rw [Finset.insert_eq_of_mem this]
          exact Finset.card_erase_le
        · have hl'C : l' ∈ C' := by
            rcases hC' a l' hT0al' with h1 | h1
            · exact absurd h1 haC
            · exact h1
          have := Finset.card_insert_le a (C'.erase l')
          have := Finset.card_erase_add_one hl'C
          omega
      omega
  ·
    set T0 := T.deleteEdges {s(l, a)} with hT0
    set T1 := T.deleteEdges {s(a, l), s(a, q)} with hT1
    have hle0 : T0 ≤ T := deleteEdges_le _
    have hle1 : T1 ≤ T := deleteEdges_le _
    have hm0 : T0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T l a hal.symm
    obtain ⟨hm1a, hm1b⟩ := ncard_del2 T l a q hal.symm
    rw [← hT1, hm] at hm1a hm1b
    have hres0 : ∀ x, Fg g T (Function.update x l false) = Fg g T0 x :=
      Fg_res0 hign hlR hal.symm hleaf
    have hres1 : ∀ x, Fg g T (Function.update x l true) = (g x || F T1 (insert a ∅) x) :=
      Fg_res1 hign hlR hal.symm hleaf hq
    have hT1a : ∀ i j, T1.Adj i j → i ≠ a := del_p_adj T l a q hq
    obtain ⟨x1, hx1⟩ := hG.1
    obtain ⟨x2, hx2⟩ := hG.2.1
    have hza : zf T R x2 a = false := zf_fresh x2 haR hal
    have hzu : Function.update (zf T R x2) a false = zf T R x2 := by
      rw [← hza]; exact Function.update_eq_self a _
    have hFz : F T1 (insert a ∅) (zf T R x2) = false := by
      rw [← hzu, F_resA T1 a hT1a]
      exact F_zf hsep hle1 x2
    have hnc : ∀ b : Bool, ∃ x y : Fin N → Bool,
        Fg g T (Function.update x l b) ≠ Fg g T (Function.update y l b) := by
      intro b
      cases b
      · obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle0 hsep) (Ign_mono hle0 hign) (T := T0)
        exact ⟨x, y, by rw [hres0, hres0]; exact hxy⟩
      · refine ⟨x1, zf T R x2, ?_⟩
        rw [hres1, hres1, hx1, zf_g hign, hx2, hFz]
        simp
    obtain ⟨b, s', hs', h'⟩ := t2 (Fg g T) l s (Fg_ess hG hsep hign hlR hal) hnc h
    cases b
    · have h0' : HasCircuitSize N (Fg g T0) s' := size_congr h' hres0
      obtain ⟨C', S', s'', hC', hS'C, hS'R, hP', hineq⟩ := ih _ (by omega) T0 s' rfl
        (hac.anti hle0) (Sep_mono hle0 hsep) (Ign_mono hle0 hign) h0'
      refine ⟨insert a C', S', s'', ?_, fun r hr => Finset.mem_insert_of_mem (hS'C hr),
        hS'R, hP', ?_⟩
      · refine cov_insert T _ a ?_ C' hC'
        intro e he
        rw [Set.mem_singleton_iff] at he
        rw [he]; exact Sym2.mem_mk_right _ _
      · have := Finset.card_insert_le a C'
        omega
    · let hA : (Fin N → Bool) → Bool := fun x => g x || F T1 (insert a ∅) x
      have h1 : HasCircuitSize N hA s' := size_congr h' hres1
      have hresA : ∀ x, hA (Function.update x a false) = Fg g T1 x := by
        intro x
        simp only [hA, Fg]
        rw [Ign_upd hign haR hal, F_resA T1 a hT1a]
      have hdepA : ∃ x, hA (Function.update x a (!x a)) ≠ hA x := by
        refine ⟨zf T R x2, ?_⟩
        rw [hza]
        simp only [hA, Bool.not_false]
        rw [Ign_upd hign haR hal, zf_g hign, hx2, hFz]
        have : F T1 (insert a ∅) (Function.update (zf T R x2) a true) = true := by
          rw [F_true]
          exact Or.inl ⟨a, Finset.mem_insert_self _ _, by simp⟩
        rw [this]; simp
      have hncA : ∃ x y : Fin N → Bool,
          hA (Function.update x a false) ≠ hA (Function.update y a false) := by
        obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle1 hsep) (Ign_mono hle1 hign) (T := T1)
        exact ⟨x, y, by rw [hresA, hresA]; exact hxy⟩
      obtain ⟨s3, hs3, h3⟩ := t1 hA a false s' hdepA hncA h1
      have h3' : HasCircuitSize N (Fg g T1) s3 := size_congr h3 hresA
      obtain ⟨C', S', s4, hC', hS'C, hS'R, hP', hineq⟩ := ih _ hm1b T1 s3 rfl
        (hac.anti hle1) (Sep_mono hle1 hsep) (Ign_mono hle1 hign) h3'
      refine ⟨insert a C', S', s4, ?_, fun r hr => Finset.mem_insert_of_mem (hS'C hr),
        hS'R, hP', ?_⟩
      · refine cov_insert T _ a ?_ C' hC'
        intro e he
        rcases he with he | he
        · rw [he]; exact Sym2.mem_mk_left _ _
        · rw [Set.mem_singleton_iff] at he
          rw [he]; exact Sym2.mem_mk_left _ _
      · have := Finset.card_insert_le a C'
        omega

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

theorem castAdd_ne_natAdd (i r : Fin N) : Fin.castAdd N i ≠ Fin.natAdd N r := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem natAdd_inj {r r' : Fin N} (h : Fin.natAdd N r = Fin.natAdd N r') : r = r' := by
  have := congrArg Fin.val h
  simp at this
  exact Fin.ext this

theorem P_erase (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (r : Fin N)
    (z : Fin (N + N) → Bool) :
    P N g S (Function.update z (Fin.natAdd N r) false) = P N g (S.erase r) z := by
  rw [Bool.eq_iff_iff, P_true, P_true]
  have hx : (fun i => Function.update z (Fin.natAdd N r) false (Fin.castAdd N i))
      = fun i => z (Fin.castAdd N i) := by
    funext i; exact Function.update_of_ne (castAdd_ne_natAdd i r) _ _
  rw [hx]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r', hr', h1, h2⟩
    have hne : r' ≠ r := by
      rintro rfl
      simp at h2
    refine ⟨r', Finset.mem_erase.2 ⟨hne, hr'⟩, ?_, ?_⟩
    · rwa [Function.update_of_ne (castAdd_ne_natAdd r' r)] at h1
    · rwa [Function.update_of_ne (fun e => hne (natAdd_inj e))] at h2
  · rintro ⟨r', hr', h1, h2⟩
    obtain ⟨hne, hr'⟩ := Finset.mem_erase.1 hr'
    refine ⟨r', hr', ?_, ?_⟩
    · rwa [Function.update_of_ne (castAdd_ne_natAdd r' r)]
    · rwa [Function.update_of_ne (fun e => hne (natAdd_inj e))]

theorem P_nc (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (hG : GH g R) :
    ∃ z z' : Fin (N + N) → Bool, P N g S z ≠ P N g S z' := by
  obtain ⟨x1, hx1⟩ := hG.1
  obtain ⟨x2, hx2⟩ := hG.2.1
  refine ⟨Fin.append x1 (fun _ => false), Fin.append x2 (fun _ => false), ?_⟩
  have e1 : P N g S (Fin.append x1 (fun _ => false)) = true := by
    rw [P_true]; left; simpa [Fin.append_left] using hx1
  have e2 : P N g S (Fin.append x2 (fun _ => false)) = false := by
    rw [Bool.eq_false_iff, ne_eq, P_true]
    rintro (h | ⟨r, _, _, h2⟩)
    · simp [Fin.append_left, hx2] at h
    · rw [Fin.append_right] at h2; simp at h2
  rw [e1, e2]; simp

theorem pend_down (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (hG : GH g R)
    (A : Finset (Fin N)) : ∀ (D : Finset (Fin N)) (s : ℕ), D ⊆ R → Disjoint A D →
      HasCircuitSize (N + N) (P N g (A ∪ D)) s →
      ∃ s1, s1 + D.card ≤ s ∧ HasCircuitSize (N + N) (P N g A) s1 := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro s _ _ h; exact ⟨s, by simp, by simpa using h⟩
  | insert r D hrD ih =>
    intro s hDR hdisj h
    have hrR : r ∈ R := hDR (Finset.mem_insert_self _ _)
    have hrA : r ∉ A := fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_insert_self _ _)
    have hset : (A ∪ insert r D).erase r = A ∪ D := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hx
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨fun e => hrA (e ▸ h), Or.inl h⟩
        · exact ⟨fun e => hrD (e ▸ h), Or.inr (Or.inr h)⟩
    have hres : ∀ z, P N g (A ∪ insert r D) (Function.update z (Fin.natAdd N r) false)
        = P N g (A ∪ D) z := by
      intro z; rw [P_erase, hset]
    obtain ⟨x0, hx0r, hx0g⟩ := hG.2.2.1 r hrR
    have hdep : ∃ z : Fin (N + N) → Bool, P N g (A ∪ insert r D)
        (Function.update z (Fin.natAdd N r) (!z (Fin.natAdd N r))) ≠
          P N g (A ∪ insert r D) z := by
      refine ⟨Fin.append x0 (fun _ => false), ?_⟩
      have e0 : Fin.append x0 (fun _ => false) (Fin.natAdd N r) = false := by
        rw [Fin.append_right]
      rw [e0]
      have e1 : P N g (A ∪ insert r D) (Function.update (Fin.append x0 (fun _ => false))
          (Fin.natAdd N r) (!false)) = true := by
        rw [P_true]
        right
        refine ⟨r, by simp, ?_, by simp⟩
        rw [Function.update_of_ne (castAdd_ne_natAdd r r)]
        simpa [Fin.append_left] using hx0r
      have e2 : P N g (A ∪ insert r D) (Fin.append x0 (fun _ => false)) = false := by
        rw [Bool.eq_false_iff, ne_eq, P_true]
        rintro (h | ⟨r', _, _, h2⟩)
        · simp [Fin.append_left, hx0g] at h
        · rw [Fin.append_right] at h2; simp at h2
      rw [e1, e2]; simp
    have hnc : ∃ z z' : Fin (N + N) → Bool,
        P N g (A ∪ insert r D) (Function.update z (Fin.natAdd N r) false) ≠
          P N g (A ∪ insert r D) (Function.update z' (Fin.natAdd N r) false) := by
      obtain ⟨z, z', hzz⟩ := P_nc g R (A ∪ D) hG
      exact ⟨z, z', by rw [hres, hres]; exact hzz⟩
    obtain ⟨s0, hs0, h0⟩ := t1 _ (Fin.natAdd N r) false s hdep hnc h
    have h0' := size_congr h0 hres
    obtain ⟨s1, hs1, h1⟩ := ih s0 (fun x hx => hDR (Finset.mem_insert_of_mem hx))
      (Finset.disjoint_of_subset_right (Finset.subset_insert r D) hdisj) h0'
    refine ⟨s1, ?_, h1⟩
    rw [Finset.card_insert_of_notMem hrD]
    omega

theorem pend_up1 (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (r : Fin N) (s : ℕ)
    (h : HasCircuitSize (N + N) (P N g S) s) :
    HasCircuitSize (N + N) (P N g (insert r S)) (s + 2) := by
  have := add_star (P N g S) (Fin.castAdd N r) {Fin.natAdd N r} (Finset.singleton_nonempty _)
    s h
  refine size_congr (size_mono this (by simp)) (fun z => ?_)
  rw [Bool.eq_iff_iff, Bool.or_eq_true, P_true, P_true]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Finset.mem_singleton, exists_eq_left,
    Finset.mem_insert]
  constructor
  · rintro ((h | ⟨r', hr', h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r', Or.inr hr', h1, h2⟩
    · exact Or.inr ⟨r, Or.inl rfl, h1, h2⟩
  · rintro (h | ⟨r', hr' | hr', h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · subst hr'; exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)

theorem pend_up (g : (Fin N → Bool) → Bool) (A : Finset (Fin N)) (s : ℕ)
    (h : HasCircuitSize (N + N) (P N g A) s) :
    ∀ D : Finset (Fin N), HasCircuitSize (N + N) (P N g (A ∪ D)) (s + 2 * D.card) := by
  intro D
  induction D using Finset.induction_on with
  | empty => simpa using h
  | insert r D hrD ih =>
    have := pend_up1 g (A ∪ D) r _ ih
    rw [Finset.union_insert]
    refine size_mono this ?_
    rw [Finset.card_insert_of_notMem hrD]
    omega

def swp (C D K : Finset (Fin N)) : Finset (Fin N) :=
  C.filter (fun v => v ∉ K) ∪ D.filter (fun v => v ∈ K)

theorem swp_cov {T : SimpleGraph (Fin N)} {C D K : Finset (Fin N)} (hC : Cov T C)
    (hD : Cov T D) (hK : ∀ u v, T.Adj u v → u ∈ K → v ∈ K) : Cov T (swp C D K) := by
  intro u v huv
  unfold swp
  by_cases hu : u ∈ K
  · have hv : v ∈ K := hK u v huv hu
    rcases hD u v huv with h | h
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hu⟩))
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hv⟩))
  · have hv : v ∉ K := fun hv => hu (hK v u huv.symm hv)
    rcases hC u v huv with h | h
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hu⟩))
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hv⟩))

theorem swp_card (C D K : Finset (Fin N)) :
    (swp C D K).card + (C.filter (fun v => v ∈ K)).card =
      C.card + (D.filter (fun v => v ∈ K)).card := by
  unfold swp
  rw [Finset.card_union_of_disjoint]
  · have := Finset.card_filter_add_card_filter_not (s := C) (fun v => v ∈ K)
    omega
  · rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

theorem swp_mem_out {C D K : Finset (Fin N)} {v : Fin N} (hv : v ∈ C) (hK : v ∉ K) :
    v ∈ swp C D K := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hK⟩)

theorem swp_mem_in {C D K : Finset (Fin N)} {v : Fin N} (hv : v ∈ D) (hK : v ∈ K) :
    v ∈ swp C D K := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, hK⟩)

noncomputable def comp (T : SimpleGraph (Fin N)) (r : Fin N) : Finset (Fin N) :=
  @Finset.filter _ (fun v => T.Reachable r v) (Classical.decPred _) Finset.univ

theorem mem_comp {T : SimpleGraph (Fin N)} {r v : Fin N} : v ∈ comp T r ↔ T.Reachable r v := by
  unfold comp
  simp

theorem comp_closed (T : SimpleGraph (Fin N)) (r : Fin N) :
    ∀ u v, T.Adj u v → u ∈ comp T r → v ∈ comp T r := by
  intro u v huv hu
  rw [mem_comp] at hu ⊢
  exact hu.trans huv.reachable

structure CovData (T : SimpleGraph (Fin N)) (R S : Finset (Fin N)) (t : ℕ) : Prop where
  ex : ∃ C, Cov T C ∧ C.card = t
  min : ∀ C, Cov T C → t ≤ C.card
  S_iff : ∀ r, r ∈ S ↔ r ∈ R ∧ ∃ C, Cov T C ∧ C.card = t ∧ r ∈ C

theorem cov_excess {T : SimpleGraph (Fin N)} {R S : Finset (Fin N)} {t : ℕ} (hsep : Sep T R)
    (hd : CovData T R S t) : ∀ (B C : Finset (Fin N)), B ⊆ R → (∀ r ∈ B, r ∉ S) → B ⊆ C →
      Cov T C → t + B.card ≤ C.card := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro C _ _ _ hC; simpa using hd.min C hC
  | insert r B hrB ih =>
    intro C hBR hBS hBC hC
    have hrR : r ∈ R := hBR (Finset.mem_insert_self _ _)
    have hrS : r ∉ S := hBS r (Finset.mem_insert_self _ _)
    have hrC : r ∈ C := hBC (Finset.mem_insert_self _ _)
    obtain ⟨C0, hC0, hC0t⟩ := hd.ex
    set K := comp T r with hK
    have hrK : r ∈ K := mem_comp.2 (Reachable.refl r)
    have hlt : (C0.filter (fun v => v ∈ K)).card + 1 ≤ (C.filter (fun v => v ∈ K)).card := by
      by_contra hcon
      have hD := swp_cov (K := K) hC0 hC (comp_closed T r)
      have h1 := swp_card C0 C K
      have h2 := hd.min _ hD
      have hrD : r ∈ swp C0 C K := swp_mem_in hrC hrK
      exact hrS ((hd.S_iff r).2 ⟨hrR, _, hD, by omega, hrD⟩)
    have hC1 := swp_cov (K := K) hC hC0 (comp_closed T r)
    have h1 := swp_card C C0 K
    have hB1 : B ⊆ swp C C0 K := by
      intro b hb
      have hbR : b ∈ R := hBR (Finset.mem_insert_of_mem hb)
      have hbK : b ∉ K := by
        intro h
        have := hsep r hrR b hbR (mem_comp.1 h)
        exact hrB (this ▸ hb)
      exact swp_mem_out (hBC (Finset.mem_insert_of_mem hb)) hbK
    have := ih (swp C C0 K) (fun x hx => hBR (Finset.mem_insert_of_mem hx))
      (fun x hx => hBS x (Finset.mem_insert_of_mem hx)) hB1 hC1
    rw [Finset.card_insert_of_notMem hrB]
    omega

theorem cov_through {T : SimpleGraph (Fin N)} {R S : Finset (Fin N)} {t : ℕ} (hsep : Sep T R)
    (hd : CovData T R S t) : ∀ B : Finset (Fin N), B ⊆ S →
      ∃ C, Cov T C ∧ C.card = t ∧ B ⊆ C := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨C, hC, hCt⟩ := hd.ex
    exact ⟨C, hC, hCt, Finset.empty_subset _⟩
  | insert r B hrB ih =>
    intro hBS
    obtain ⟨C, hC, hCt, hBC⟩ := ih (fun x hx => hBS (Finset.mem_insert_of_mem hx))
    obtain ⟨hrR, D, hD, hDt, hrD⟩ := (hd.S_iff r).1 (hBS (Finset.mem_insert_self _ _))
    set K := comp T r with hK
    have hrK : r ∈ K := mem_comp.2 (Reachable.refl r)
    have hle : (D.filter (fun v => v ∈ K)).card ≤ (C.filter (fun v => v ∈ K)).card := by
      by_contra hcon
      have h1 := swp_card D C K
      have h2 := hd.min _ (swp_cov (K := K) hD hC (comp_closed T r))
      omega
    have hC1 := swp_cov (K := K) hC hD (comp_closed T r)
    have h1 := swp_card C D K
    have h2 := hd.min _ hC1
    refine ⟨swp C D K, hC1, by omega, ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact swp_mem_in hrD hrK
    · have hbR : b ∈ R := ((hd.S_iff b).1 (hBS (Finset.mem_insert_of_mem hb))).1
      have hbK : b ∉ K := by
        intro h
        have := hsep r hrR b hbR (mem_comp.1 h)
        exact hrB (this ▸ hb)
      exact swp_mem_out (hBC hb) hbK

theorem least_adj {T : SimpleGraph (Fin N)} {t : ℕ} (hmin : ∀ C, Cov T C → t ≤ C.card)
    {C : Finset (Fin N)} (hC : Cov T C) (hCt : C.card = t) {r : Fin N} (hr : r ∈ C) :
    ∃ w, T.Adj r w := by
  by_contra hno
  push Not at hno
  have hC' : Cov T (C.erase r) := by
    intro u v huv
    rcases hC u v huv with h | h
    · have hur : u ≠ r := by rintro rfl; exact hno v huv
      exact Or.inl (Finset.mem_erase.2 ⟨hur, h⟩)
    · have hvr : v ≠ r := by rintro rfl; exact hno u huv.symm
      exact Or.inr (Finset.mem_erase.2 ⟨hvr, h⟩)
  have := hmin _ hC'
  have := Finset.card_erase_add_one hr
  omega

theorem lower_main (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (hG : GH g R)
    (T : SimpleGraph (Fin N)) (hac : T.IsAcyclic) (hsep : Sep T R) (hign : Ign T R g) (t : ℕ)
    (hd : CovData T R S t) (s : ℕ) (h : HasCircuitSize N (Fg g T) s) :
    ∃ q, HasCircuitSize (N + N) (P N g S) q ∧ T.edgeSet.ncard + t + q ≤ s + 2 * S.card := by
  obtain ⟨C, S', s', hC, hS'C, hS'R, hP', hineq⟩ := lower g R hG _ T s rfl hac hsep hign h
  have hSR : S ⊆ R := fun r hr => ((hd.S_iff r).1 hr).1
  set A := S' ∩ S with hA
  set D1 := S' \ S with hD1
  have hAD : A ∪ D1 = S' := by
    ext x; simp only [hA, hD1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint A D1 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
  rw [← hAD] at hP'
  obtain ⟨s1, hs1, h1⟩ := pend_down g R hG A D1 s'
    (fun x hx => hS'R (Finset.mem_sdiff.1 hx).1) hdisj hP'
  have h2 := pend_up g A s1 h1 (S \ A)
  rw [Finset.union_sdiff_of_subset Finset.inter_subset_right] at h2
  have hex := cov_excess hsep hd D1 C (fun x hx => hS'R (Finset.mem_sdiff.1 hx).1)
    (fun x hx => (Finset.mem_sdiff.1 hx).2) (fun x hx => hS'C (Finset.mem_sdiff.1 hx).1) hC
  refine ⟨s1 + 2 * (S \ A).card, h2, ?_⟩
  have e1 := Finset.card_inter_add_card_sdiff S' S
  rw [← hA, ← hD1] at e1
  have e2 : (S \ A).card + A.card = S.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  omega

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

noncomputable def KK (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (z : Fin (N + N) → Bool) : Bool :=
  P N g S1 z || F T ∅ (fun i => z (Fin.castAdd N i))

theorem F_del (T : SimpleGraph (Fin N)) (Es : Set (Sym2 (Fin N)))
    (hEs : ∀ u v, s(u, v) ∈ Es → T.Adj u v) (x : Fin N → Bool) :
    F T ∅ x = true ↔ (F (T.deleteEdges Es) ∅ x = true ∨
      ∃ u v, s(u, v) ∈ Es ∧ x u = true ∧ x v = true) := by
  rw [F_true, F_true]
  constructor
  · rintro (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at ha
    · by_cases he : s(i, j) ∈ Es
      · exact Or.inr ⟨i, j, he, hi, hj⟩
      · exact Or.inl (Or.inr ⟨i, j, (deleteEdges_adj).2 ⟨hij, he⟩, hi, hj⟩)
  · rintro ((⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩) | ⟨u, v, he, hu, hv⟩)
    · simp at ha
    · exact Or.inr ⟨i, j, ((deleteEdges_adj).1 hij).1, hi, hj⟩
    · exact Or.inr ⟨u, v, hEs u v he, hu, hv⟩

theorem F_del1 (T : SimpleGraph (Fin N)) (r w : Fin N) (hrw : T.Adj r w) (x : Fin N → Bool) :
    F T ∅ x = (F (T.deleteEdges {s(r, w)}) ∅ x || (x r && x w)) := by
  rw [Bool.eq_iff_iff, F_del T {s(r, w)} (fun u v h => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrw
    · exact hrw.symm) x]
  rw [Bool.or_eq_true, Bool.and_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · rintro ⟨h1, h2⟩
    exact ⟨r, w, rfl, h1, h2⟩

theorem castAdd_comp_update (z : Fin (N + N) → Bool) (r : Fin N) (b : Bool) :
    (fun i => Function.update z (Fin.natAdd N r) b (Fin.castAdd N i)) =
      fun i => z (Fin.castAdd N i) := by
  funext i
  exact Function.update_of_ne (castAdd_ne_natAdd i r) _ _

theorem KK_or (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (r w : Fin N) (hrw : T.Adj r w) (hr1 : r ∈ S1) (z : Fin (N + N) → Bool) :
    KK g (T.deleteEdges {s(r, w)}) S1
        (Function.update z (Fin.natAdd N r) (z (Fin.natAdd N r) || z (Fin.castAdd N w))) =
      KK g T S1 z := by
  unfold KK
  rw [castAdd_comp_update, F_del1 T r w hrw, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, Bool.and_eq_true]
  rw [castAdd_comp_update]
  have hc : ∀ r', Function.update z (Fin.natAdd N r) (z (Fin.natAdd N r) || z (Fin.castAdd N w))
      (Fin.castAdd N r') = z (Fin.castAdd N r') := fun r' =>
    Function.update_of_ne (castAdd_ne_natAdd r' r) _ _
  simp only [hc]
  constructor
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | hF)
    · exact Or.inl (Or.inl hg)
    · by_cases he : r' = r
      · subst he
        rw [Function.update_self, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        · exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rw [Function.update_of_ne (fun e => he (natAdd_inj e))] at h2
        exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
    · exact Or.inr (Or.inl hF)
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | (hF | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl hg)
    · refine Or.inl (Or.inr ⟨r', hr', h1, ?_⟩)
      by_cases he : r' = r
      · subst he
        rw [Function.update_self, h2]; rfl
      · rw [Function.update_of_ne (fun e => he (natAdd_inj e))]; exact h2
    · exact Or.inr hF
    · refine Or.inl (Or.inr ⟨r, hr1, h1, ?_⟩)
      rw [Function.update_self, h2, Bool.or_true]

theorem KK_rel (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (r w : Fin N) (hrw : T.Adj r w) (hr1 : r ∉ S1) (z : Fin (N + N) → Bool) :
    KK g (T.deleteEdges {s(r, w)}) (insert r S1)
        (z ∘ fun i => if i = Fin.natAdd N r then Fin.castAdd N w else i) =
      KK g T S1 z := by
  set π : Fin (N + N) → Fin (N + N) := fun i => if i = Fin.natAdd N r then Fin.castAdd N w
    else i with hπ
  have hc : ∀ i, (z ∘ π) (Fin.castAdd N i) = z (Fin.castAdd N i) := by
    intro i
    simp only [Function.comp, hπ]
    rw [ite_eq_right (castAdd_ne_natAdd i r)]
  have hn : ∀ r', r' ≠ r → (z ∘ π) (Fin.natAdd N r') = z (Fin.natAdd N r') := by
    intro r' hne
    simp only [Function.comp, hπ]
    rw [ite_eq_right (fun e => hne (natAdd_inj e))]
  have hnr : (z ∘ π) (Fin.natAdd N r) = z (Fin.castAdd N w) := by
    simp [hπ]
  unfold KK
  rw [F_del1 T r w hrw, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, Bool.and_eq_true, hc]
  constructor
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | hF)
    · exact Or.inl (Or.inl hg)
    · rcases Finset.mem_insert.1 hr' with he | hr'
      · subst he
        rw [hnr] at h2
        exact Or.inr (Or.inr ⟨h1, h2⟩)
      · have hne : r' ≠ r := fun e => hr1 (e ▸ hr')
        rw [hn r' hne] at h2
        exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
    · exact Or.inr (Or.inl hF)
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | (hF | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl hg)
    · have hne : r' ≠ r := fun e => hr1 (e ▸ hr')
      refine Or.inl (Or.inr ⟨r', Finset.mem_insert_of_mem hr', h1, ?_⟩)
      rw [hn r' hne]; exact h2
    · exact Or.inr hF
    · refine Or.inl (Or.inr ⟨r, Finset.mem_insert_self _ _, h1, ?_⟩)
      rw [hnr]; exact h2

theorem star_iff (v0 : Fin N) (A : Finset (Fin N)) (x : Fin N → Bool) :
    (∃ u v, s(u, v) ∈ (↑(A.image fun w => s(v0, w)) : Set (Sym2 (Fin N))) ∧ x u = true ∧
      x v = true) ↔ (x v0 = true ∧ ∃ w ∈ A, x w = true) := by
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    rw [Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨w, hw, he⟩ := he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact ⟨hu, w, hw, by rw [h2]; exact hv⟩
    · exact ⟨by rw [h1]; exact hv, w, hw, by rw [h2]; exact hu⟩
  · rintro ⟨h1, w, hw, h2⟩
    exact ⟨v0, w, by rw [Finset.mem_coe, Finset.mem_image]; exact ⟨w, hw, rfl⟩, h1, h2⟩

theorem upper (g : (Fin N → Bool) → Bool) (R Sp : Finset (Fin N)) (hSpR : Sp ⊆ R) (c : ℕ)
    (hc : HasCircuitSize (N + N) (P N g Sp) c) :
    ∀ (m : ℕ) (T : SimpleGraph (Fin N)) (C S1 : Finset (Fin N)), T.edgeSet.ncard = m →
      Sep T R → Cov T C → Sp ⊆ C → S1 ⊆ Sp → (∀ r ∈ Sp, r ∉ S1 → ∃ w, T.Adj r w) →
      ∃ b, b + 2 * Sp.card ≤ c + m + C.card + S1.card ∧
        HasCircuitSize (N + N) (KK g T S1) b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T C S1 hm hsep hC hSpC hS1 hnb
  classical
  by_cases hE : ∃ u v, T.Adj u v
  swap
  · push Not at hE
    have hm0 : m = 0 := by rw [← hm]; exact noedge_ncard T hE
    have hS1e : S1 = Sp := by
      apply Finset.Subset.antisymm hS1
      intro r hr
      by_contra h
      obtain ⟨w, hw⟩ := hnb r hr h
      exact hE r w hw
    rw [hS1e]
    refine ⟨c, ?_, size_congr hc (fun z => ?_)⟩
    · have := Finset.card_le_card hSpC
      omega
    · unfold KK
      have : F T ∅ (fun i => z (Fin.castAdd N i)) = false := by
        rw [F_false_iff]; intro i j hij; exact absurd hij (hE i j)
      rw [this, Bool.or_false]
  by_cases hfree : ∃ u v, T.Adj u v ∧ u ∉ Sp ∧ v ∉ Sp
  · obtain ⟨v0, w0, hvw, hv0C, hv0S, hw0S⟩ :
        ∃ v0 w0, T.Adj v0 w0 ∧ v0 ∈ C ∧ v0 ∉ Sp ∧ w0 ∉ Sp := by
      obtain ⟨u, v, huv, hu, hv⟩ := hfree
      rcases hC u v huv with h | h
      · exact ⟨u, v, huv, h, hu, hv⟩
      · exact ⟨v, u, huv.symm, h, hv, hu⟩
    set A := Finset.univ.filter (fun w => T.Adj v0 w ∧ w ∉ Sp) with hA
    have hw0A : w0 ∈ A := by simp [hA, hvw, hw0S]
    set Es : Finset (Sym2 (Fin N)) := A.image (fun w => s(v0, w)) with hEs
    set T' := T.deleteEdges (↑Es : Set (Sym2 (Fin N))) with hT'
    have hle : T' ≤ T := deleteEdges_le _
    have hEsE : (↑Es : Set (Sym2 (Fin N))) ⊆ T.edgeSet := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_image] at he
      obtain ⟨w, hw, rfl⟩ := he
      exact (mem_edgeSet T).2 (Finset.mem_filter.1 hw).2.1
    have hEscard : Es.card = A.card :=
      Finset.card_image_of_injective _ (fun w w' h => Sym2.congr_right.1 h)
    have hm' : T'.edgeSet.ncard + A.card = m := by
      have h1 := Set.ncard_le_ncard hEsE
      rw [Set.ncard_coe_finset, hEscard] at h1
      rw [← hm, hT', edgeSet_deleteEdges, Set.ncard_sdiff hEsE, Set.ncard_coe_finset, hEscard]
      omega
    have hAne : A.Nonempty := ⟨w0, hw0A⟩
    have hAc : 0 < A.card := Finset.card_pos.2 hAne
    have hcov' : Cov T' (C.erase v0) := by
      intro i j hij
      have hij' := (deleteEdges_adj).1 hij
      by_cases hi : i = v0
      · have hjS : j ∈ Sp := by
          by_contra hj
          apply hij'.2
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨j, ?_, by rw [hi]⟩
          rw [hA, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [← hi]; exact hij'.1, hj⟩
        exact Or.inr (Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hjS), hSpC hjS⟩)
      by_cases hj : j = v0
      · have hiS : i ∈ Sp := by
          by_contra hi'
          apply hij'.2
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨i, ?_, by rw [hj]; exact Sym2.eq_swap⟩
          rw [hA, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [← hj]; exact hij'.1.symm, hi'⟩
        exact Or.inl (Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hiS), hSpC hiS⟩)
      rcases hC i j hij'.1 with h | h
      · exact Or.inl (Finset.mem_erase.2 ⟨hi, h⟩)
      · exact Or.inr (Finset.mem_erase.2 ⟨hj, h⟩)
    have hnb' : ∀ r ∈ Sp, r ∉ S1 → ∃ w, T'.Adj r w := by
      intro r hr hr1
      obtain ⟨w, hw⟩ := hnb r hr hr1
      refine ⟨w, (deleteEdges_adj).2 ⟨hw, ?_⟩⟩
      rw [Finset.mem_coe, Finset.mem_image]
      rintro ⟨w', hw', he⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv0S (h1 ▸ hr)
      · exact (Finset.mem_filter.1 hw').2.2 (h2 ▸ hr)
    obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' (C.erase v0) S1 rfl (Sep_mono hle hsep) hcov'
      (fun r hr => Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hr), hSpC hr⟩) hS1 hnb'
    have hstar := add_star (KK g T' S1) (Fin.castAdd N v0) (A.image (Fin.castAdd N))
      (hAne.image _) b' hB'
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N)] at hstar
    refine ⟨b' + A.card + 1, ?_, size_congr hstar (fun z => ?_)⟩
    · have := Finset.card_erase_add_one hv0C
      omega
    · unfold KK
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      rw [F_del T (↑Es) (fun u v h => hEsE h) (fun i => z (Fin.castAdd N i)), hEs, star_iff]
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      tauto
  · push Not at hfree
    obtain ⟨u, v, huv⟩ := hE
    obtain ⟨r, w, hrw, hrSp⟩ : ∃ r w, T.Adj r w ∧ r ∈ Sp := by
      by_cases hu : u ∈ Sp
      · exact ⟨u, v, huv, hu⟩
      · exact ⟨v, u, huv.symm, hfree u v huv hu⟩
    have hrR := hSpR hrSp
    have hwR : w ∉ R := fun h => sep_adj hsep hrw hrR h
    have hwSp : w ∉ Sp := fun h => hwR (hSpR h)
    set T' := T.deleteEdges {s(r, w)} with hT'
    have hle : T' ≤ T := deleteEdges_le _
    have hm' : T'.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T r w hrw
    have hcov' : Cov T' C := fun i j hij => hC i j (hle hij)
    have hkeep : ∀ r' ∈ Sp, r' ≠ r → ∀ w', T.Adj r' w' → T'.Adj r' w' := by
      intro r' hr' hne w' hw'
      refine (deleteEdges_adj).2 ⟨hw', ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hne h1
      · exact hwSp (h1 ▸ hr')
    by_cases hr1 : r ∈ S1
    · obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' C S1 rfl (Sep_mono hle hsep) hcov' hSpC hS1
        (fun r' hr' hr'1 => by
          obtain ⟨w', hw'⟩ := hnb r' hr' hr'1
          exact ⟨w', hkeep r' hr' (fun e => hr'1 (e ▸ hr1)) w' hw'⟩)
      have hsub := sub_or (KK g T' S1) (Fin.natAdd N r) (Fin.castAdd N w) b' hB'
      exact ⟨b' + 1, by omega, size_congr hsub (KK_or g T S1 r w hrw hr1)⟩
    · obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' C (insert r S1) rfl (Sep_mono hle hsep) hcov'
        hSpC (Finset.insert_subset hrSp hS1) (fun r' hr' hr'1 => by
          have hne : r' ≠ r := fun e => hr'1 (e ▸ Finset.mem_insert_self _ _)
          obtain ⟨w', hw'⟩ := hnb r' hr' (fun h => hr'1 (Finset.mem_insert_of_mem h))
          exact ⟨w', hkeep r' hr' hne w' hw'⟩)
      have hrel := relabel_size (fun i => if i = Fin.natAdd N r then Fin.castAdd N w else i)
        (KK g T' (insert r S1)) b' hB'
      refine ⟨b', ?_, size_congr hrel (KK_rel g T S1 r w hrw hr1)⟩
      rw [Finset.card_insert_of_notMem hr1] at hb'
      omega

theorem upper_main (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (T : SimpleGraph (Fin N))
    (hsep : Sep T R) (t : ℕ) (hd : CovData T R S t) (q : ℕ)
    (hq : HasCircuitSize (N + N) (P N g S) q) (s : ℕ)
    (hs : T.edgeSet.ncard + t + q ≤ s + 2 * S.card) : HasCircuitSize N (Fg g T) s := by
  have hSR : S ⊆ R := fun r hr => ((hd.S_iff r).1 hr).1
  obtain ⟨C, hC, hCt, hSC⟩ := cov_through hsep hd S (subset_refl _)
  obtain ⟨b, hb, hB⟩ := upper g R S hSR q hq _ T C ∅ rfl hsep hC hSC (Finset.empty_subset _)
    (fun r hr _ => least_adj hd.min hC hCt (hSC hr))
  have := relabel_size (Fin.append (fun i => i) (fun i => i) : Fin (N + N) → Fin N) _ b hB
  refine size_mono (size_congr this (fun x => ?_)) (by simp at hb; omega)
  have hx : (fun i => (x ∘ (Fin.append (fun i => i) (fun i => i) : Fin (N + N) → Fin N))
      (Fin.castAdd N i)) = x := by
    funext i; simp [Fin.append_left]
  unfold KK Fg
  rw [hx, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, hx]
  simp
end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

theorem main_core (T : SimpleGraph (Fin N)) (R S : Finset (Fin N)) (g : (Fin N → Bool) → Bool)
    (t : ℕ) (hac : T.IsAcyclic) (hsep : Sep T R) (hign : Ign T R g) (hG : GH g R)
    (hd : CovData T R S t) (s : ℕ) :
    HasCircuitSize N (Fg g T) s ↔
      ∃ q, HasCircuitSize (N + N) (P N g S) q ∧ T.edgeSet.ncard + t + q ≤ s + 2 * S.card :=
  ⟨lower_main g R S hG T hac hsep hign t hd s,
    fun ⟨q, hq, hs⟩ => upper_main g R S T hsep t hd q hq s hs⟩

theorem fg_eq (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (g : (Fin N → Bool) → Bool) :
    (fun x : Fin N → Bool =>
      g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) = Fg g T := by
  funext x
  unfold Fg
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, F_true]
  simp

theorem p_eq (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) :
    (fun x : Fin (N + N) → Bool => g (fun i : Fin N => x (Fin.castAdd N i)) ||
      decide (∃ r ∈ S, x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) = P N g S := by
  funext x
  rw [Bool.eq_iff_iff, Bool.or_eq_true, P_true, decide_eq_true_iff]

theorem edge_card (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] :
    T.edgeFinset.card = T.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

end PEqualNP.Outside.L_meta_560_aux

namespace PEqualNP.Outside.L_meta_560_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest

theorem row : ∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (R S : Finset (Fin N)) (g : (Fin N → Bool) → Bool) (t c : ℕ), T.IsAcyclic → (∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r') → (∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) → g x = g x') → (∃ x : Fin N → Bool, g x = true) → (∃ x : Fin N → Bool, g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ g x = false) → (∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t) → (∀ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C → t ≤ C.card) → (∀ r : Fin N, r ∈ S ↔ r ∈ R ∧ ∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t ∧ r ∈ C) → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool => g (fun i : Fin N => x (Fin.castAdd N i)) || decide (∃ r ∈ S, x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + t + c ≤ s + 2 * S.card) := by
  intro N T _ R S g t c hac hsep hign h1 h2 h3 h4 hex hmin hS hc s
  have hd : CovData T R S t := ⟨hex, hmin, hS⟩
  rw [fg_eq, edge_card, main_core T R S g t hac hsep hign ⟨h1, h2, h3, h4⟩ hd s]
  simp only [p_eq] at hc
  constructor
  · rintro ⟨q, hq, hle⟩
    have := (hc q).1 hq
    omega
  · intro hle
    exact ⟨c, (hc c).2 le_rfl, by omega⟩

end PEqualNP.Outside.L_meta_560_aux

theorem PEqualNP.Outside.L_meta_560 : ∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (R S : Finset (Fin N)) (g : (Fin N → Bool) → Bool) (t c : ℕ), T.IsAcyclic → (∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r') → (∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) → g x = g x') → (∃ x : Fin N → Bool, g x = true) → (∃ x : Fin N → Bool, g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ g x = false) → (∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ g x = false) → (∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t) → (∀ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C → t ≤ C.card) → (∀ r : Fin N, r ∈ S ↔ r ∈ R ∧ ∃ C : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T C ∧ C.card = t ∧ r ∈ C) → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool => g (fun i : Fin N => x (Fin.castAdd N i)) || decide (∃ r ∈ S, x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + t + c ≤ s + 2 * S.card) :=
  PEqualNP.Outside.L_meta_560_aux.row

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl

def tri {N : ℕ} (a b c : Fin N) (x : Fin N → Bool) : Bool :=
  (x a && x b) || (x b && x c) || (x a && x c)

theorem tri_swap12 {N : ℕ} (a b c : Fin N) : tri a b c = tri b a c := by
  funext x; unfold tri
  cases x a <;> cases x b <;> cases x c <;> rfl

theorem tri_swap23 {N : ℕ} (a b c : Fin N) : tri a b c = tri a c b := by
  funext x; unfold tri
  cases x a <;> cases x b <;> cases x c <;> rfl

theorem tri_rot {N : ℕ} (a b c : Fin N) : tri a b c = tri b c a := by
  funext x; unfold tri
  cases x a <;> cases x b <;> cases x c <;> rfl

theorem tri_rot2 {N : ℕ} (a b c : Fin N) : tri a b c = tri c a b := by
  funext x; unfold tri
  cases x a <;> cases x b <;> cases x c <;> rfl

def U0 (y : Fin 6 → Bool) : Bool := (y 0 && y 1) || (y 0 && y 2) || (y 1 && y 2)
def U1 (y : Fin 6 → Bool) : Bool := (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 1 && y 2)
def U2 (y : Fin 6 → Bool) : Bool :=
  (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 1 && y 2) || (y 1 && y 4)
def U3 (y : Fin 6 → Bool) : Bool :=
  (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 1 && y 2) || (y 1 && y 4) || (y 2 && y 5)

theorem can0 (q : ℕ) : HasCircuitSize 6 U0 q ↔ 4 ≤ q := by
  have e : U0 = fun x : Fin 6 → Bool => (fun x : Fin 3 → Bool =>
      (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))
      (fun i => x (Fin.castLE (by norm_num) i)) := rfl
  rw [e]
  exact (relabel_iff (fun x : Fin 3 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))
    (Fin.castLE (by norm_num)) (Fin.castLE_injective _) q).trans
    ⟨PEqualNP.Outside.L_meta_927_aux.conj_2 q,
      fun h => size_monoN PEqualNP.Outside.L_meta_926_aux.main3 h⟩

theorem can1 (q : ℕ) : HasCircuitSize 6 U1 q ↔ 5 ≤ q := by
  have e : U1 = fun x : Fin 6 → Bool => (fun x : Fin 4 → Bool =>
      (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2))
      (fun i => x (Fin.castLE (by norm_num) i)) := rfl
  rw [e]
  exact (relabel_iff (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2))
    (Fin.castLE (by norm_num)) (Fin.castLE_injective _) q).trans
    ⟨PEqualNP.Outside.L_meta_927_aux.conj_6 q,
      fun h => size_monoN PEqualNP.Outside.L_meta_926_aux.main7 h⟩

theorem can2 (q : ℕ) : HasCircuitSize 6 U2 q ↔ 6 ≤ q := by
  have e : U2 = fun x : Fin 6 → Bool => (fun x : Fin 5 → Bool =>
      (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4))
      (fun i => x (Fin.castLE (by norm_num) i)) := rfl
  rw [e]
  exact (relabel_iff (fun x : Fin 5 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 4))
    (Fin.castLE (by norm_num)) (Fin.castLE_injective _) q).trans
    ⟨PEqualNP.Outside.L_meta_927_aux.conj_13 q,
      fun h => size_monoN PEqualNP.Outside.L_meta_926_aux.main14 h⟩

theorem can3 (q : ℕ) : HasCircuitSize 6 U3 q ↔ 8 ≤ q :=
  ⟨PEqualNP.Outside.L_meta_927_aux.conj_32 q,
    fun h => size_monoN PEqualNP.Outside.L_meta_926_aux.main33 h⟩

section tab

variable {N : ℕ} (a b c : Fin N)

def w6 (i : Fin 6) : Fin (N + N) :=
  ![Fin.castAdd N a, Fin.castAdd N b, Fin.castAdd N c, Fin.natAdd N a, Fin.natAdd N b,
    Fin.natAdd N c] i

theorem w6_inj (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective (w6 a b c) := by
  have h1 : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have h2 : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have h3 : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  intro i j h
  have hv := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [w6] at hv ⊢ <;> omega

theorem w6_0 : w6 a b c 0 = Fin.castAdd N a := rfl
theorem w6_1 : w6 a b c 1 = Fin.castAdd N b := rfl
theorem w6_2 : w6 a b c 2 = Fin.castAdd N c := rfl
theorem w6_3 : w6 a b c 3 = Fin.natAdd N a := rfl
theorem w6_4 : w6 a b c 4 = Fin.natAdd N b := rfl
theorem w6_5 : w6 a b c 5 = Fin.natAdd N c := rfl

theorem tab_of (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (Uk : (Fin 6 → Bool) → Bool) (v : ℕ)
    (can : ∀ q, HasCircuitSize 6 Uk q ↔ v ≤ q) (f : (Fin (N + N) → Bool) → Bool)
    (hf : ∀ x, f x = Uk (fun i => x (w6 a b c i))) (q : ℕ) :
    HasCircuitSize (N + N) f q ↔ v ≤ q := by
  rw [show f = fun x => Uk (fun i => x (w6 a b c i)) from funext hf,
    relabel_iff Uk _ (w6_inj a b c hab hac hbc)]
  exact can q

variable (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem tab3_0 (q : ℕ) :
    HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool =>
      tri a b c (fun i : Fin N => x (Fin.castAdd N i)) ||
        decide (∃ r ∈ (∅ : Finset (Fin N)),
          x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ 4 ≤ q := by
  refine tab_of a b c hab hac hbc U0 4 can0 _ (fun x => ?_) q
  rw [Bool.eq_iff_iff]
  simp only [tri, U0, w6_0, w6_1, w6_2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    Finset.notMem_empty, false_and, exists_false, or_false]
  tauto

theorem tab3_1 (q : ℕ) :
    HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool =>
      tri a b c (fun i : Fin N => x (Fin.castAdd N i)) ||
        decide (∃ r ∈ ({a} : Finset (Fin N)),
          x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ 5 ≤ q := by
  refine tab_of a b c hab hac hbc U1 5 can1 _ (fun x => ?_) q
  rw [Bool.eq_iff_iff]
  simp only [tri, U1, w6_0, w6_1, w6_2, w6_3, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, Finset.mem_singleton, exists_eq_left]
  tauto

theorem tab3_2 (q : ℕ) :
    HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool =>
      tri a b c (fun i : Fin N => x (Fin.castAdd N i)) ||
        decide (∃ r ∈ ({a, b} : Finset (Fin N)),
          x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ 6 ≤ q := by
  refine tab_of a b c hab hac hbc U2 6 can2 _ (fun x => ?_) q
  rw [Bool.eq_iff_iff]
  simp only [tri, U2, w6_0, w6_1, w6_2, w6_3, w6_4, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  tauto

theorem tab3_3 (q : ℕ) :
    HasCircuitSize (N + N) (fun x : Fin (N + N) → Bool =>
      tri a b c (fun i : Fin N => x (Fin.castAdd N i)) ||
        decide (∃ r ∈ ({a, b, c} : Finset (Fin N)),
          x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) q ↔ 8 ≤ q := by
  refine tab_of a b c hab hac hbc U3 8 can3 _ (fun x => ?_) q
  rw [Bool.eq_iff_iff]
  simp only [tri, U3, w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  tauto

end tab

open PEqualNP.MetaComplexity.CoverPromise in
theorem c3_core (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (R S : Finset (Fin N))
    (hR : ∀ r, r ∈ R ↔ r = a ∨ r = b ∨ r = c) (t : ℕ) (hacy : T.IsAcyclic)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r')
    (hex : ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t)
    (hmin : ∀ C : Finset (Fin N), IsVertexCover T C → t ≤ C.card)
    (hS : ∀ r : Fin N, r ∈ S ↔ r ∈ R ∧ ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t ∧ r ∈ C)
    (pat : (a ∉ S ∧ b ∉ S ∧ c ∉ S) ∨ (a ∈ S ∧ b ∉ S ∧ c ∉ S) ∨ (a ∈ S ∧ b ∈ S ∧ c ∉ S) ∨
      (a ∈ S ∧ b ∈ S ∧ c ∈ S)) (s : ℕ) :
    HasCircuitSize N (fun x : Fin N → Bool => tri a b c x ||
        decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔
      T.edgeFinset.card + t + 4 ≤ s + min S.card 2 := by
  have hsub : ∀ r ∈ S, r = a ∨ r = b ∨ r = c := fun r hr => (hR r).1 ((hS r).1 hr).1
  have hign : ∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) →
      tri a b c x = tri a b c x' := by
    intro x x' hxx
    unfold tri
    rw [hxx a (Or.inl ((hR a).2 (Or.inl rfl))), hxx b (Or.inl ((hR b).2 (Or.inr (Or.inl rfl)))),
      hxx c (Or.inl ((hR c).2 (Or.inr (Or.inr rfl))))]
  have h1 : ∃ x : Fin N → Bool, tri a b c x = true := ⟨fun _ => true, rfl⟩
  have h2 : ∃ x : Fin N → Bool, tri a b c x = false := ⟨fun _ => false, rfl⟩
  have h3 : ∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ tri a b c x = false := by
    intro r hr
    refine ⟨fun i => decide (i = r), by simp, ?_⟩
    rcases (hR r).1 hr with rfl | rfl | rfl <;> simp [tri, hab, hac, hbc, Ne.symm hab, Ne.symm hac,
      Ne.symm hbc]
  have h4 : ∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ tri a b c x = false :=
    fun r _ => ⟨fun _ => false, rfl, rfl⟩
  have main := fun c0 hc => PEqualNP.Outside.L_meta_560 N T R S (tri a b c) t c0 hacy hsep hign
    h1 h2 h3 h4 hex hmin hS hc s
  rcases pat with ⟨pa, pb, pc⟩ | ⟨pa, pb, pc⟩ | ⟨pa, pb, pc⟩ | ⟨pa, pb, pc⟩
  · have e : S = ∅ := by
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      rcases hsub r hr with rfl | rfl | rfl <;> contradiction
    subst e
    rw [main 4 (tab3_0 a b c hab hac hbc)]
    simp
  · have e : S = {a} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        rcases hsub r hr with rfl | rfl | rfl
        · rfl
        · contradiction
        · contradiction
      · rintro rfl; exact pa
    subst e
    rw [main 5 (tab3_1 a b c hab hac hbc)]
    simp
  · have e : S = {a, b} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        rcases hsub r hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · contradiction
      · rintro (rfl | rfl)
        · exact pa
        · exact pb
    subst e
    rw [main 6 (tab3_2 a b c hab hac hbc), Finset.card_pair hab]
    simp
  · have e : S = {a, b, c} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        exact hsub r hr
      · rintro (rfl | rfl | rfl)
        · exact pa
        · exact pb
        · exact pc
    subst e
    have hc3 : ({a, b, c} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    rw [main 8 (tab3_3 a b c hab hac hbc), hc3]
    simp

open PEqualNP.MetaComplexity.CoverPromise in
theorem c3_unicyclic (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (S : Finset (Fin N)) (t : ℕ) (hacy : T.IsAcyclic)
    (hsep : ∀ r ∈ ({a, b, c} : Finset (Fin N)), ∀ r' ∈ ({a, b, c} : Finset (Fin N)),
      T.Reachable r r' → r = r')
    (hex : ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t)
    (hmin : ∀ C : Finset (Fin N), IsVertexCover T C → t ≤ C.card)
    (hS : ∀ r : Fin N, r ∈ S ↔ r ∈ ({a, b, c} : Finset (Fin N)) ∧
      ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t ∧ r ∈ C) (s : ℕ) :
    HasCircuitSize N (fun x : Fin N → Bool => ((x a && x b) || (x b && x c) || (x a && x c)) ||
        decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔
      T.edgeFinset.card + t + 4 ≤ s + min S.card 2 := by
  have hR : ∀ r, r ∈ ({a, b, c} : Finset (Fin N)) ↔ r = a ∨ r = b ∨ r = c := fun r => by simp
  have hRr : ∀ (a' b' c' : Fin N), (∀ r, r = a ∨ r = b ∨ r = c ↔ r = a' ∨ r = b' ∨ r = c') →
      ∀ r, r ∈ ({a, b, c} : Finset (Fin N)) ↔ r = a' ∨ r = b' ∨ r = c' := fun a' b' c' h r =>
    (hR r).trans (h r)
  show HasCircuitSize N (fun x : Fin N → Bool => tri a b c x ||
    decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ _
  by_cases pa : a ∈ S <;> by_cases pb : b ∈ S <;> by_cases pc : c ∈ S
  · exact c3_core N T a b c hab hac hbc _ S hR t hacy hsep hex hmin hS
      (Or.inr (Or.inr (Or.inr ⟨pa, pb, pc⟩))) s
  · exact c3_core N T a b c hab hac hbc _ S hR t hacy hsep hex hmin hS
      (Or.inr (Or.inr (Or.inl ⟨pa, pb, pc⟩))) s
  · rw [tri_swap23]
    exact c3_core N T a c b hac hab (Ne.symm hbc) _ S (hRr a c b (fun r => by tauto)) t hacy hsep
      hex hmin hS (Or.inr (Or.inr (Or.inl ⟨pa, pc, pb⟩))) s
  · exact c3_core N T a b c hab hac hbc _ S hR t hacy hsep hex hmin hS
      (Or.inr (Or.inl ⟨pa, pb, pc⟩)) s
  · rw [tri_rot]
    exact c3_core N T b c a hbc (Ne.symm hab) (Ne.symm hac) _ S (hRr b c a (fun r => by tauto)) t
      hacy hsep hex hmin hS (Or.inr (Or.inr (Or.inl ⟨pb, pc, pa⟩))) s
  · rw [tri_swap12]
    exact c3_core N T b a c (Ne.symm hab) hbc hac _ S (hRr b a c (fun r => by tauto)) t hacy hsep
      hex hmin hS (Or.inr (Or.inl ⟨pb, pa, pc⟩)) s
  · rw [tri_rot2]
    exact c3_core N T c a b (Ne.symm hac) (Ne.symm hbc) hab _ S (hRr c a b (fun r => by tauto)) t
      hacy hsep hex hmin hS (Or.inr (Or.inl ⟨pc, pa, pb⟩)) s
  · exact c3_core N T a b c hab hac hbc _ S hR t hacy hsep hex hmin hS
      (Or.inl ⟨pa, pb, pc⟩) s

end HypForest

namespace HypForest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Inl
open PEqualNP.MetaComplexity.CoverPromise
open PEqualNP.Outside.L_meta_560_aux (CovData cov_excess cov_through)

def Two {N : ℕ} (a b c : Fin N) (D : Finset (Fin N)) : Prop :=
  (a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)

theorem cover_insert {N : ℕ} {T : SimpleGraph (Fin N)} {C : Finset (Fin N)} (h : IsVertexCover T C)
    (v : Fin N) : IsVertexCover T (insert v C) := fun u w huw => by
  rcases h u w huw with h | h
  · exact Or.inl (Finset.mem_insert_of_mem h)
  · exact Or.inr (Finset.mem_insert_of_mem h)

theorem two_of {N : ℕ} {a b c : Fin N} {D : Finset (Fin N)} {p q : Fin N} (hpq : p ≠ q)
    (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) (hpD : p ∈ D) (hqD : q ∈ D) :
    Two a b c D := by
  unfold Two
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | tauto

theorem c3_unicyclic_F (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (τ : ℕ) (hacy : T.IsAcyclic)
    (hsep : ∀ r ∈ ({a, b, c} : Finset (Fin N)), ∀ r' ∈ ({a, b, c} : Finset (Fin N)),
      T.Reachable r r' → r = r')
    (hτex : ∃ D : Finset (Fin N), IsVertexCover T D ∧ Two a b c D ∧ D.card = τ)
    (hτmin : ∀ D : Finset (Fin N), IsVertexCover T D → Two a b c D → τ ≤ D.card) (s : ℕ) :
    HasCircuitSize N (fun x : Fin N → Bool => ((x a && x b) || (x b && x c) || (x a && x c)) ||
        decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔
      (T.edgeFinset.card + 3) + τ ≤ s + 1 := by
  classical

  have hP : ∃ k, ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = k :=
    ⟨_, Finset.univ, fun u _ _ => Or.inl (Finset.mem_univ u), rfl⟩
  set t := Nat.find hP with ht
  have hex : ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t := Nat.find_spec hP
  have hmin : ∀ C : Finset (Fin N), IsVertexCover T C → t ≤ C.card :=
    fun C hC => Nat.find_min' hP ⟨C, hC, rfl⟩
  set R : Finset (Fin N) := {a, b, c} with hRdef
  set S : Finset (Fin N) := R.filter (fun r => ∃ C : Finset (Fin N),
    IsVertexCover T C ∧ C.card = t ∧ r ∈ C) with hSdef
  have hS : ∀ r : Fin N, r ∈ S ↔ r ∈ R ∧
      ∃ C : Finset (Fin N), IsVertexCover T C ∧ C.card = t ∧ r ∈ C := fun r => by
    rw [hSdef, Finset.mem_filter]
  have hR : ∀ r, r ∈ R ↔ r = a ∨ r = b ∨ r = c := fun r => by simp [hRdef]
  have hSR : S ⊆ R := fun r hr => ((hS r).1 hr).1
  have hd : CovData T R S t := ⟨hex, hmin, hS⟩
  rw [c3_unicyclic N T a b c hab hac hbc S t hacy hsep hex hmin hS s]

  have low : t + 2 ≤ τ + min S.card 2 := by
    obtain ⟨D, hD, hTwo, hDc⟩ := hτex
    have key : ∀ p q : Fin N, p ≠ q → p ∈ R → q ∈ R → p ∈ D → q ∈ D →
        t + 2 ≤ D.card + min S.card 2 := by
      intro p q hpq hpR hqR hpD hqD
      have hB := cov_excess hsep hd (({p, q} : Finset (Fin N)).filter (fun r => r ∉ S)) D
        (fun r hr => by
          rcases Finset.mem_insert.1 (Finset.mem_filter.1 hr).1 with rfl | h
          · exact hpR
          · rw [Finset.mem_singleton.1 h]; exact hqR)
        (fun r hr => (Finset.mem_filter.1 hr).2)
        (fun r hr => by
          rcases Finset.mem_insert.1 (Finset.mem_filter.1 hr).1 with rfl | h
          · exact hpD
          · rw [Finset.mem_singleton.1 h]; exact hqD) hD
      have h2 := Finset.card_filter_add_card_filter_not
        (s := ({p, q} : Finset (Fin N))) (fun r => r ∈ S)
      rw [Finset.card_pair hpq] at h2
      have h3 : (({p, q} : Finset (Fin N)).filter (fun r => r ∈ S)).card ≤ S.card :=
        Finset.card_le_card (fun r hr => (Finset.mem_filter.1 hr).2)
      have h4 : (({p, q} : Finset (Fin N)).filter (fun r => r ∈ S)).card ≤ 2 := by
        have := Finset.card_filter_le ({p, q} : Finset (Fin N)) (fun r => r ∈ S)
        rw [Finset.card_pair hpq] at this
        exact this
      have h5 : min S.card 2 = S.card ∨ min S.card 2 = 2 := by
        rcases Nat.le_total S.card 2 with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      rcases h5 with h5 | h5 <;> omega
    rw [← hDc]
    rcases hTwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key a b hab ((hR a).2 (Or.inl rfl)) ((hR b).2 (Or.inr (Or.inl rfl))) h1 h2
    · exact key b c hbc ((hR b).2 (Or.inr (Or.inl rfl))) ((hR c).2 (Or.inr (Or.inr rfl))) h1 h2
    · exact key a c hac ((hR a).2 (Or.inl rfl)) ((hR c).2 (Or.inr (Or.inr rfl))) h1 h2

  have up : τ + min S.card 2 ≤ t + 2 := by
    rcases Nat.lt_or_ge 1 S.card with hk | hk
    ·
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hk
      obtain ⟨C, hC, hCt, hsub⟩ := cov_through hsep hd {p, q} (fun r hr => by
        rcases Finset.mem_insert.1 hr with rfl | h
        · exact hp
        · rw [Finset.mem_singleton.1 h]; exact hq)
      have := hτmin C hC (two_of hpq ((hR p).1 (hSR hp)) ((hR q).1 (hSR hq))
        (hsub (by simp)) (hsub (by simp)))
      have : min S.card 2 ≤ 2 := min_le_right _ _
      omega
    · rcases Nat.eq_zero_or_pos S.card with h0 | h1
      · obtain ⟨C, hC, hCt⟩ := hex
        have hc := hτmin (insert a (insert b C)) (cover_insert (cover_insert hC b) a)
          (Or.inl ⟨by simp, by simp⟩)
        have h1 := Finset.card_insert_le a (insert b C)
        have h2 := Finset.card_insert_le b C
        rw [h0]
        simp only [Nat.zero_min, add_zero]
        omega
      · have hk1 : S.card = 1 := by omega
        obtain ⟨p, hpS⟩ := Finset.card_eq_one.1 hk1
        have hp : p ∈ S := by rw [hpS]; simp
        obtain ⟨C, hC, hCt, hsub⟩ := cov_through hsep hd {p} (fun r hr => by
          rw [Finset.mem_singleton.1 hr]; exact hp)
        have hpC : p ∈ C := hsub (by simp)
        obtain ⟨q, hq, hqp⟩ : ∃ q, (q = a ∨ q = b ∨ q = c) ∧ q ≠ p := by
          by_cases h : p = a
          · exact ⟨b, Or.inr (Or.inl rfl), fun e => hab (h ▸ e.symm)⟩
          · exact ⟨a, Or.inl rfl, fun e => h e.symm⟩
        have hc := hτmin (insert q C) (cover_insert hC q)
          (two_of (Ne.symm hqp) ((hR p).1 (hSR hp)) hq (Finset.mem_insert_of_mem hpC)
            (Finset.mem_insert_self q C))
        have h2 := Finset.card_insert_le q C
        rw [hk1]
        simp only [show min 1 2 = 1 from rfl]
        omega
  omega

end HypForest

namespace Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity HypForest
open PEqualNP.MetaComplexity.CoverPromise

theorem rowD (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N) (τ : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hacy : T.IsAcyclic)
    (rab : ¬ T.Reachable a b) (rac : ¬ T.Reachable a c) (rbc : ¬ T.Reachable b c)
    (hτex : ∃ D : Finset (Fin N), IsVertexCover T D ∧
      ((a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)) ∧ D.card = τ)
    (hτmin : ∀ D : Finset (Fin N), IsVertexCover T D →
      ((a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)) → τ ≤ D.card) (s : ℕ) :
    HasCircuitSize N (fun x : Fin N → Bool => ((x a && x b) || (x b && x c) || (x a && x c)) ||
        decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔
      T.edgeFinset.card + 3 + τ ≤ s + 1 := by
  refine c3_unicyclic_F N T a b c hab hac hbc τ hacy ?_ hτex hτmin s
  intro r hr r' hr' h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
  rcases hr with h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
    first
      | exact absurd h rab
      | exact absurd h.symm rab
      | exact absurd h rac
      | exact absurd h.symm rac
      | exact absurd h rbc
      | exact absurd h.symm rbc

end Bridge

end PEqualNP.Outside.L_meta_171523

namespace PEqualNP.Outside.L_meta_171523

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

theorem bridgeD (old : ∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N) (τ : ℕ), a ≠ b → a ≠ c → b ≠ c → T.IsAcyclic → ¬ T.Reachable a b → ¬ T.Reachable a c → ¬ T.Reachable b c → (∃ D : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T D ∧ ((a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)) ∧ D.card = τ) → (∀ D : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T D → ((a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)) → τ ≤ D.card) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => ((x a && x b) || (x b && x c) || (x a && x c)) || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + 3 + τ ≤ s + 1)) : ∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N) (t : ℕ), T.IsAcyclic → ¬ T.Reachable a b → ¬ T.Reachable a c → ¬ T.Reachable b c → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ ((a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)) ∧ S.card = t) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → ((a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)) → t ≤ S.card) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => (x a && x b) || (x a && x c) || (x b && x c) || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + t + 2 ≤ s) := by
  intro N T inst a b c t hA hab hac hbc hex hmin s
  have h1 : a ≠ b := by rintro rfl; exact hab (SimpleGraph.Reachable.refl a)
  have h2 : a ≠ c := by rintro rfl; exact hac (SimpleGraph.Reachable.refl a)
  have h3 : b ≠ c := by rintro rfl; exact hbc (SimpleGraph.Reachable.refl b)
  have perm : ∀ D : Finset (Fin N), ((a ∈ D ∧ b ∈ D) ∨ (a ∈ D ∧ c ∈ D) ∨ (b ∈ D ∧ c ∈ D)) ↔
      ((a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (a ∈ D ∧ c ∈ D)) := fun D => by tauto
  have key := old N T a b c t h1 h2 h3 hA hab hac hbc
    (by obtain ⟨D, d1, d2, d3⟩ := hex; exact ⟨D, d1, (perm D).1 d2, d3⟩)
    (fun D hD h => hmin D hD ((perm D).2 h)) s
  have hf : (fun x : Fin N → Bool => (x a && x b) || (x a && x c) || (x b && x c) || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) =
      (fun x : Fin N → Bool => ((x a && x b) || (x b && x c) || (x a && x c)) || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) := by
    funext x; cases x a <;> cases x b <;> cases x c <;> simp
  rw [hf, key]; omega

end PEqualNP.Outside.L_meta_171523

theorem PEqualNP.Outside.L_meta_171523 : (∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (a b c : Fin N) (t : ℕ), T.IsAcyclic → ¬ T.Reachable a b → ¬ T.Reachable a c → ¬ T.Reachable b c → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ ((a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)) ∧ S.card = t) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → ((a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S)) → t ≤ S.card) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => (x a && x b) || (x a && x c) || (x b && x c) || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + t + 2 ≤ s)) :=
  PEqualNP.Outside.L_meta_171523.bridgeD PEqualNP.Outside.L_meta_171523.Bridge.rowD
