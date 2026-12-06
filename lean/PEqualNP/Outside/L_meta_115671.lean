import PEqualNP.Defs
/-
L-meta-115671, the isolated-cell step of the split of L-meta-76503. A circuit of AND and OR gates of fan-in at most
two with at most 14 gates for the 6 by 6 table 829702313 (bit 6i+j; wires 0..5 are its rows, wires 6..11 its columns)
gives one with at most 12 gates for the 4 by 5 table 834645 (bit 5u+v; wires 0..3 its rows, wires 4..8 its columns)
whose gates read only earlier wires (ReadsBack 9).
Cell (row 1, column 1) of the 6 by 6 table is alone in its row and in its column, and row 5 is empty. The input wires
of row 1, row 5 and column 1 are set to false and every gate that reads one of them is removed (an AND gate that
reads such a wire is false, an OR gate that reads one is its other operand); the wires of row 1 and column 1 both
feed the output, so at least two gates go. The gates that are kept read only earlier wires and none of the three
removed inputs; renumbering rows 0, 2, 3, 4 and columns 0, 2, 3, 4, 5 then gives the circuit for the 4 by 5 table.
The namespaces Helpers, RepReads and RepInduced are cut-down copies of this repository's library files Shannon,
RepReads and RepInduced (Apache-2.0), as lizthegrey's merged L_meta_64165 (pull request 73837) carries them. Ours: in RepInduced the definition Good,
the lemmas getD_push, st_notZ, st_good and the reads-back conclusion of kill; the namespace Iso.
Written by Claude, an AI coding agent, on behalf of the account owner, Zigler.
-/
namespace PEqualNP.Outside.L_meta_115671
namespace Helpers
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
end Helpers
namespace RepReads
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_115671.Helpers
open PEqualNP.Represents
theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl
theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩
theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i
def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)
theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]
theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega
end RepReads
namespace RepInduced
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_115671.Helpers
open PEqualNP.Represents PEqualNP.Outside.L_meta_115671.RepReads
open scoped Classical
/-- The gates of `D` read only earlier wires, and no input wire in `Z`. -/
def Good (N : ℕ) (Z : Finset ℕ) (D : Circuit) : Prop :=
  ∀ k < D.gates.length, ∀ b ∈ (D.gates.getD k ⟨GateOp.or, []⟩).inputs, b < N + k ∧ (b < N → b ∉ Z)
theorem getD_push {α : Type} (V : List α) (e d : α) (i : ℕ) :
    (V ++ [e]).getD i d = if i = V.length then e else V.getD i d := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)
def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩
noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))
def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none
theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact if_pos h
theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact if_neg h
theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _
theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)
theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih
theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)
theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [if_neg hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega
theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega
theorem st_notZ (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N → a ∉ Z := by
  induction j with
  | zero =>
    intro w a h ha
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      subst h
      exact hw.2
  | succ j ih =>
    intro w a h ha
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi ha
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h ha
    · rw [st_keep N Z gs hd] at h
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h ha
theorem st_good (j : ℕ) : ∀ k < (st N Z gs j).1.length,
    ∀ b ∈ ((st N Z gs j).1.getD k ⟨GateOp.or, []⟩).inputs, b < N + k ∧ (b < N → b ∉ Z) := by
  induction j with
  | zero => intro k hk; simp [st] at hk
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro k hk b hb
      dsimp only at hk hb
      rw [List.length_append, List.length_singleton] at hk
      rw [getD_push] at hb
      split_ifs at hb with hkl
      · subst hkl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        obtain ⟨c, hc⟩ : ∃ c, (st N Z gs j).2 i = some c := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some c => exact ⟨c, rfl⟩
        rw [hc, Option.getD_some]
        exact ⟨st_lt N Z gs j i c hc, st_notZ N Z gs j i c hc⟩
      · exact ih k (by omega) b hb
variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp
include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this
theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]
include hgs in
theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, if_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, if_false]
          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia
            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, if_neg hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, if_neg hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
        exact (H w).2 a h
def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o
theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw
include hgs in
theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega
include hgs in
theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧ Good N Z D ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, st_good N Z gs gs.length,
    fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega
end kill
end RepInduced
namespace Iso
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_115671.Helpers
open PEqualNP.Represents PEqualNP.Outside.L_meta_115671.RepReads
open PEqualNP.Outside.L_meta_115671.RepInduced
def reGates (f : ℕ → ℕ) (gs : List Gate) : List Gate := gs.map fun g => ⟨g.op, g.inputs.map f⟩
theorem renum (N N' L : ℕ) (f : ℕ → ℕ) (hf1 : ∀ t, f (N + t) = N' + t)
    (hf2 : ∀ i, i < N → f i < N' ∨ N' + L ≤ f i) (x x' : List Bool) (hx : x.length = N)
    (hx' : x'.length = N') (h : ∀ i, i < N → x.getD i false = x'.getD (f i) false) :
    ∀ gs : List Gate, gs.length ≤ L → ∀ i, (wiresFrom gs x).getD i false =
      (wiresFrom (reGates f gs) x').getD (f i) false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ i
    simp only [reGates, List.map_nil, wiresFrom, List.foldl_nil]
    by_cases hi : i < N
    · exact h i hi
    · obtain ⟨t, rfl⟩ : ∃ t, i = N + t := ⟨i - N, by omega⟩
      rw [hf1, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  | append_singleton gs g ih =>
    intro hL i
    rw [List.length_append, List.length_singleton] at hL
    have H := ih (by omega)
    have e : reGates f (gs ++ [g]) = reGates f gs ++ [⟨g.op, g.inputs.map f⟩] := by
      simp [reGates]
    have hlen : (reGates f gs).length = gs.length := by simp [reGates]
    rw [e, wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
      length_wiresFrom, hx, hx', hlen]
    have hc : f i = N' + gs.length → i = N + gs.length := by
      intro hfi
      by_cases hi : i < N
      · rcases hf2 i hi with h1 | h1 <;> omega
      · obtain ⟨t, rfl⟩ : ∃ t, i = N + t := ⟨i - N, by omega⟩
        rw [hf1] at hfi; omega
    by_cases hi : i = N + gs.length
    · rw [if_pos hi, if_pos (by rw [hi]; exact hf1 _)]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact H a
    · rw [if_neg hi, if_neg (fun h' => hi (hc h'))]
      exact H i
theorem inputs_reGates (f : ℕ → ℕ) (gs : List Gate) (k : ℕ) (hk : k < gs.length) :
    ((reGates f gs).getD k ⟨GateOp.or, []⟩).inputs = (gs.getD k ⟨GateOp.or, []⟩).inputs.map f := by
  have hk2 : k < (reGates f gs).length := by simpa [reGates] using hk
  rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hk]
  simp [reGates]
noncomputable def wmap {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) (L : ℕ) (i : ℕ) : ℕ :=
  if h : ∃ u : Fin n', (σ u : ℕ) = i then ((Classical.choose h : Fin n') : ℕ)
  else if h : ∃ v : Fin m', n + (τ v : ℕ) = i then n' + ((Classical.choose h : Fin m') : ℕ)
  else if i < n + m then n' + m' + L
  else n' + m' + (i - (n + m))
theorem wmap_gate {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) (L t : ℕ) :
    wmap σ τ L (n + m + t) = n' + m' + t := by
  have h1 : ¬ ∃ u : Fin n', (σ u : ℕ) = n + m + t := by
    rintro ⟨u, hu⟩; have := (σ u).2; omega
  have h2 : ¬ ∃ v : Fin m', n + (τ v : ℕ) = n + m + t := by
    rintro ⟨v, hv⟩; have := (τ v).2; omega
  unfold wmap
  rw [dif_neg h1, dif_neg h2, if_neg (by omega)]
  omega
theorem wmap_range {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) (L i : ℕ)
    (hi : i < n + m) : wmap σ τ L i < n' + m' ∨ n' + m' + L ≤ wmap σ τ L i := by
  unfold wmap
  split_ifs with h1 h2
  · left; have := (Classical.choose h1).2; omega
  · left; have := (Classical.choose h2).2; omega
  · right; exact le_rfl
theorem wmap_lt {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) (L i : ℕ)
    (hi : (∃ u : Fin n', (σ u : ℕ) = i) ∨ ∃ v : Fin m', n + (τ v : ℕ) = i) :
    wmap σ τ L i < n' + m' := by
  unfold wmap
  split_ifs with h1 h2
  · have := (Classical.choose h1).2; omega
  · have := (Classical.choose h2).2; omega
  · rcases hi with h | h
    · exact absurd h h1
    · exact absurd h h2
  · rcases hi with h | h
    · exact absurd h h1
    · exact absurd h h2
theorem wmap_input {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (L : ℕ) (u : Fin n') (v : Fin m')
    (i : ℕ) (hi : i < n + m) :
    (oneEach (σ u) (τ v)).getD i false = (oneEach u v).getD (wmap σ τ L i) false := by
  rw [oneEach_eq, oneEach_eq, inp_getD, inp_getD, decide_eq_decide]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have b1 := (σ u).2
  have b2 := (τ v).2
  have b3 := u.2
  have b4 := v.2
  unfold wmap
  split_ifs with h1 h2
  · have hc := Classical.choose_spec h1
    have b5 := (Classical.choose h1).2
    have b6 := (σ (Classical.choose h1)).2
    have e : ((Classical.choose h1 : Fin n') : ℕ) = u ↔ i = (σ u : ℕ) := by
      constructor
      · intro e; rw [← hc, Fin.ext e]
      · intro e; exact congrArg Fin.val (hσ (Fin.ext (hc.trans e)))
    omega
  · have hc := Classical.choose_spec h2
    have b5 := (Classical.choose h2).2
    have b6 := (τ (Classical.choose h2)).2
    have e : ((Classical.choose h2 : Fin m') : ℕ) = v ↔ i = n + (τ v : ℕ) := by
      constructor
      · intro e; rw [← hc, Fin.ext e]
      · intro e; exact congrArg Fin.val (hτ (Fin.ext (by omega)))
    have e2 : i ≠ (σ u : ℕ) := fun e' => h1 ⟨u, e'.symm⟩
    omega
  · have e1 : i ≠ (σ u : ℕ) := fun e' => h1 ⟨u, e'.symm⟩
    have e2 : i ≠ n + (τ v : ℕ) := fun e' => h2 ⟨v, e'.symm⟩
    omega
theorem sub_rep {n m n' m' : ℕ} (σ : Fin n' → Fin n) (τ : Fin m' → Fin m)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (Z : Finset ℕ)
    (hcov : ∀ i, i < n + m → i ∉ Z →
      (∃ u : Fin n', (σ u : ℕ) = i) ∨ ∃ v : Fin m', n + (τ v : ℕ) = i)
    (D : Circuit) (hD : Good (n + m) Z D) :
    ∃ D' : Circuit, D'.size = D.size ∧ (Monotone2 D → Monotone2 D') ∧
      NestedCover.ReadsBack (n' + m') D' ∧
      ∀ (u : Fin n') (v : Fin m'), D'.eval (oneEach u v) = D.eval (oneEach (σ u) (τ v)) := by
  refine ⟨⟨reGates (wmap σ τ D.gates.length) D.gates, wmap σ τ D.gates.length D.output⟩, ?_, ?_,
    ?_, ?_⟩
  · simp [Circuit.size, reGates]
  · intro hM g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have := hM g0 hg0
    simpa using this
  · intro k hk i hi
    have hk' : k < D.gates.length := by simpa [reGates] using hk
    have hi' : i ∈ ((reGates (wmap σ τ D.gates.length) D.gates).getD k ⟨GateOp.or, []⟩).inputs := hi
    rw [inputs_reGates _ _ _ hk'] at hi'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi'
    have hb' := hD k hk' b hb
    by_cases hbN : b < n + m
    · have := wmap_lt σ τ D.gates.length b (hcov b hbN (hb'.2 hbN))
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, b = n + m + t := ⟨b - (n + m), by omega⟩
      rw [wmap_gate]
      omega
  · intro u v
    exact (renum (n + m) (n' + m') D.gates.length (wmap σ τ D.gates.length) (wmap_gate σ τ _)
      (wmap_range σ τ _) _ _ (by simp [oneEach]) (by simp [oneEach])
      (wmap_input σ τ hσ hτ _ u v) D.gates le_rfl D.output).symm
theorem iso_same {n m n' m' : ℕ} (A : Fin n → Fin m → Bool) (p : Fin n) (q : Fin m)
    (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) (Z : Finset ℕ) (hpZ : (p : ℕ) ∈ Z)
    (hqZ : n + (q : ℕ) ∈ Z) (hσZ : ∀ u, ((σ u : Fin n) : ℕ) ∉ Z)
    (hτZ : ∀ v, n + ((τ v : Fin m) : ℕ) ∉ Z) (hpq : A p q = true)
    (hrow : ∀ v, A p (τ v) = false) (hcol : ∀ u, A (σ u) q = false) (s : ℕ)
    (h : RepSizeAtMost A (s + 2)) : ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ Good (n + m) Z D ∧
      ∀ (u : Fin n') (v : Fin m'), D.eval (oneEach (σ u) (τ v)) = A (σ u) (τ v) := by
  obtain ⟨⟨gs, o⟩, hC, hs, hrep⟩ := h
  by_cases hex : ∃ u v, A (σ u) (τ v) = true
  · obtain ⟨u1, v1, h1⟩ := hex
    have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
    have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
    have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
        Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
      intro P Q hPQ
      refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
      rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
      exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
    have hA : ∀ (u : Fin n) (v : Fin m),
        Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
      intro u v; rw [← oneEach_eq]; exact hrep u v
    have hoff : ∀ P w, ¬ Live (n + m) gs o w →
        Circuit.eval ⟨gs, o⟩ (inp (n + m) P) =
          Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
      intro P w hw
      have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
        (by simp [inp]) (fun i hi => by
          rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
          have : i ≠ w := fun e => hw (e ▸ hi)
          tauto) gs.length le_rfl o Relation.ReflTransGen.refl
      rw [List.take_length] at this
      exact this
    have hLp : Live (n + m) gs o (p : ℕ) := by
      by_contra hw
      have e := hoff {(p : ℕ), n + (q : ℕ)} p hw
      rw [hA, hpq] at e
      have := hmono _ {((σ u1 : Fin n) : ℕ), n + (q : ℕ)} (fun i hi => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        tauto) e.symm
      rw [hA, hcol] at this
      exact Bool.noConfusion this
    have hLq : Live (n + m) gs o (n + (q : ℕ)) := by
      by_contra hw
      have e := hoff {(p : ℕ), n + (q : ℕ)} (n + q) hw
      rw [hA, hpq] at e
      have := hmono _ {(p : ℕ), n + ((τ v1 : Fin m) : ℕ)} (fun i hi => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        tauto) e.symm
      rw [hA, hrow] at this
      exact Bool.noConfusion this
    let Z0 : Finset ℕ := {(p : ℕ), n + (q : ℕ)}
    have hZ : ∀ (u : Fin n') (v : Fin m'),
        ({((σ u : Fin n) : ℕ), n + ((τ v : Fin m) : ℕ)} : Finset ℕ) \ Z =
          {((σ u : Fin n) : ℕ), n + ((τ v : Fin m) : ℕ)} := by
      intro u v
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro i hi hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hσZ u hz
      · exact hτZ v hz
    have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
      intro i hi
      simp only [Z0, Finset.mem_insert, Finset.mem_singleton] at hi
      have := p.2
      have := q.2
      rcases hi with rfl | rfl
      · exact ⟨by omega, hpZ, hLp⟩
      · exact ⟨by omega, hqZ, hLq⟩
    have hcard : Z0.card = 2 := Finset.card_pair (by have := p.2; omega)
    obtain ⟨D, hD1, hD2, hD4, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0
      {((σ u1 : Fin n) : ℕ), n + ((τ v1 : Fin m) : ℕ)} (by rw [hZ, hA]; exact h1)
    refine ⟨D, hD1, ?_, hD4, fun u v => ?_⟩
    · have : gs.length ≤ s + 2 := hs
      omega
    · rw [oneEach_eq, hD3, hZ, hA]
  · refine ⟨⟨[], n + m⟩, fun g hg => (by cases hg), Nat.zero_le _, fun k hk => absurd hk (by simp),
      fun u v => ?_⟩
    have e : A (σ u) (τ v) = false := by
      by_contra hne
      exact hex ⟨u, v, by simpa using hne⟩
    rw [e]
    show (oneEach (σ u) (τ v)).getD (n + m) false = false
    exact List.getD_eq_default _ _ (by simp [oneEach])
/-- Rows 0, 2, 3, 4 of the 6 by 6 table. -/
def rowMap (u : Fin 4) : Fin 6 := (1 : Fin 6).succAbove u.castSucc
/-- Columns 0, 2, 3, 4, 5 of the 6 by 6 table. -/
def colMap (v : Fin 5) : Fin 6 := (1 : Fin 6).succAbove v
theorem shrink (h : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 9 C ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 4) (j : Fin 5) => Nat.testBit 834645 (5 * i.val + j.val)) C := by
  obtain ⟨C, hm, -, hs, hr⟩ := h
  obtain ⟨D, hD1, hD2, hD4, hD3⟩ := iso_same
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) 1 1 rowMap colMap
    {1, 7, 5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    12 ⟨C, hm, hs, hr⟩
  have hσ : Function.Injective rowMap := by decide
  have hτ : Function.Injective colMap := by decide
  obtain ⟨D', hl, hmn, hrb, hev⟩ := sub_rep rowMap colMap hσ hτ {1, 7, 5} (by decide) D hD4
  have htab : ∀ (u : Fin 4) (v : Fin 5),
      Nat.testBit 829702313 (6 * (rowMap u).val + (colMap v).val) =
        Nat.testBit 834645 (5 * u.val + v.val) := by decide
  refine ⟨D', hmn hD1, hrb, by rw [hl]; exact hD2, fun u v => ?_⟩
  exact (hev u v).trans ((hD3 u v).trans (htab u v))
end Iso
end PEqualNP.Outside.L_meta_115671
theorem PEqualNP.Outside.L_meta_115671 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 9 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 5) => Nat.testBit 834645 (5 * i.val + j.val)) C)) →
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C) := by
  intro hT hC
  exact hT (PEqualNP.Outside.L_meta_115671.Iso.shrink hC)
