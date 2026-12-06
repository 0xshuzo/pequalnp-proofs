import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171516_aux

open Finset
open PEqualNP.CircuitLowerBounds

private def reads (k : ℕ) (g : Gate) : Finset ℕ :=
  g.inputs.toFinset.filter (fun i => i < k)

private def beforeGate (k : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if k ∈ S then S.erase k ∪ reads k g else S

private def back (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], S => S
  | g :: gs, S => beforeGate n g (back (n + 1) gs S)

private theorem before_card (k : ℕ) (g : Gate) (S : Finset ℕ) (hf : g.inputs.length ≤ 2) :
    (beforeGate k g S).card ≤ S.card + 1 := by
  by_cases hk : k ∈ S
  · rw [beforeGate, ite_eq_left hk]
    have hcard := card_union_le (S.erase k) (reads k g)
    have hRead : (reads k g).card ≤ 2 :=
      (card_filter_le _ _).trans ((List.toFinset_card_le _).trans hf)
    rw [card_erase_of_mem hk] at hcard
    have hp := card_pos.mpr ⟨k, hk⟩
    omega
  · simp [beforeGate, hk]

private theorem before_equal (k : ℕ) (g : Gate) (S : Finset ℕ) (hf : g.inputs.length ≤ 2)
    (heq : (beforeGate k g S).card = S.card + 1) :
    k ∈ S ∧ (reads k g).card = 2 := by
  have hk : k ∈ S := by
    by_contra hn
    simp [beforeGate, hn] at heq
  refine ⟨hk, ?_⟩
  have hcard := card_union_le (S.erase k) (reads k g)
  have hRead : (reads k g).card ≤ 2 :=
    (card_filter_le _ _).trans ((List.toFinset_card_le _).trans hf)
  rw [beforeGate, ite_eq_left hk] at heq
  rw [heq, card_erase_of_mem hk] at hcard
  have hp := card_pos.mpr ⟨k, hk⟩
  omega

private theorem back_card (n : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hf : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (back n gs S).card ≤ S.card + gs.length := by
  induction gs generalizing n with
  | nil => simp [back]
  | cons g gs ih =>
    simp only [back, List.length_cons]
    have hStep := before_card n g (back (n + 1) gs S) (hf g (by simp))
    have hTail := ih (n + 1) (fun g' hg => hf g' (by simp [hg]))
    omega

private theorem back_append (n : ℕ) (gs hs : List Gate) (S : Finset ℕ) :
    back n (gs ++ hs) S = back n gs (back (n + gs.length) hs S) := by
  induction gs generalizing n with
  | nil => simp [back]
  | cons g gs ih =>
    simp only [back, List.cons_append, List.length_cons, ih, Nat.add_comm,
      Nat.add_left_comm]

private theorem before_union (k : ℕ) (g : Gate) (S T : Finset ℕ) :
    beforeGate k g (S ∪ T) = beforeGate k g S ∪ beforeGate k g T := by
  ext i
  simp only [beforeGate]
  by_cases hi : i = k
  · subst i
    by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;>
      simp [mem_union, hs, ht, mem_erase]
  · by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;>
      simp [mem_union, hs, ht, mem_erase, hi] <;> tauto

private theorem back_union (n : ℕ) (gs : List Gate) (S T : Finset ℕ) :
    back n gs (S ∪ T) = back n gs S ∪ back n gs T := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp only [back, ih, before_union]

private theorem before_disjoint (k : ℕ) (g : Gate) {S T : Finset ℕ} (dst : Disjoint S T)
    (hf : g.inputs.length ≤ 2)
    (heq : (beforeGate k g (S ∪ T)).card = (S ∪ T).card + 1) :
    Disjoint (beforeGate k g S) (beforeGate k g T) := by
  have hmem := (before_equal k g (S ∪ T) hf heq).1
  have cS := before_card k g S hf
  have cT := before_card k g T hf
  have total := card_union_add_card_inter (beforeGate k g S) (beforeGate k g T)
  rw [before_union, card_union_of_disjoint dst] at heq
  rw [heq] at total
  have zero : ((beforeGate k g S) ∩ (beforeGate k g T)).card = 0 := by
    rcases mem_union.mp hmem with hS | hT
    · have hn : k ∉ T := fun ht => disjoint_left.mp dst hS ht
      have hT' : beforeGate k g T = T := ite_eq_right hn
      rw [hT'] at total ⊢
      omega
    · have hn : k ∉ S := fun hs => disjoint_left.mp dst hs hT
      have hS' : beforeGate k g S = S := ite_eq_right hn
      rw [hS'] at total ⊢
      omega
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)

private theorem back_disjoint (n : ℕ) (gs : List Gate) {S T : Finset ℕ}
    (dst : Disjoint S T) (hf : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (heq : (back n gs (S ∪ T)).card = (S ∪ T).card + gs.length) :
    Disjoint (back n gs S) (back n gs T) := by
  induction gs generalizing n with
  | nil => exact dst
  | cons g gs ih =>
    let U := back (n + 1) gs (S ∪ T)
    have hFan : g.inputs.length ≤ 2 := hf g (by simp)
    have hTail : ∀ x ∈ gs, x.inputs.length ≤ 2 := fun x hx => hf x (by simp [hx])
    have hU := back_card (n + 1) gs (S ∪ T) hTail
    have hStep := before_card n g U hFan
    change (beforeGate n g U).card = (S ∪ T).card + (gs.length + 1) at heq
    have hUEq : U.card = (S ∪ T).card + gs.length := by
      change U.card ≤ (S ∪ T).card + gs.length at hU
      omega
    have hStepEq : (beforeGate n g U).card = U.card + 1 := by omega
    have hd := ih (n + 1) hTail hUEq
    change Disjoint (beforeGate n g _) (beforeGate n g _)
    apply before_disjoint n g hd hFan
    rw [← back_union]
    exact hStepEq

private def advance (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem advance_relation {rel : Bool → Bool → Prop} {k : ℕ} {g : Gate}
    {S : Finset ℕ} {xs ys : List Bool} (rz : rel false false) (hx : xs.length = k) (hy : ys.length = k)
    (hEval : k ∈ S → (∀ i ∈ g.inputs, rel (xs.getD i false) (ys.getD i false)) →
      rel (g.op.eval (g.inputs.map (fun i => xs.getD i false)))
        (g.op.eval (g.inputs.map (fun i => ys.getD i false))))
    (h : ∀ i ∈ beforeGate k g S, rel (xs.getD i false) (ys.getD i false)) :
    ∀ i ∈ S, rel ((advance xs g).getD i false) ((advance ys g).getD i false) := by
  intro i hi
  by_cases hw : i < k
  · unfold advance
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    apply h i
    by_cases hk : k ∈ S
    · rw [beforeGate, ite_eq_left hk]
      exact mem_union_left _ (mem_erase.mpr ⟨by omega, hi⟩)
    · simpa [beforeGate, hk] using hi
  · by_cases hk : i = k
    · subst i
      have hDeps : ∀ j ∈ g.inputs, rel (xs.getD j false) (ys.getD j false) := by
        intro j hj
        by_cases hj' : j < k
        · apply h
          rw [beforeGate, ite_eq_left hi]
          exact mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hj, hj'⟩)
        · have hx' : xs.length ≤ j := by omega
          have hy' : ys.length ≤ j := by omega
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hx',
            List.getElem?_eq_none_iff.mpr hy', Option.getD_none] using rz
      unfold advance
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simpa only [hx, hy, Nat.sub_self, List.getD_cons_zero] using hEval hi hDeps
    · unfold advance
      have hLongX : (xs ++ [g.op.eval (g.inputs.map (fun j => xs.getD j false))]).length ≤ i := by
        simpa [hx] using (show k + 1 ≤ i by omega)
      have hLongY : (ys ++ [g.op.eval (g.inputs.map (fun j => ys.getD j false))]).length ≤ i := by
        simpa [hy] using (show k + 1 ≤ i by omega)
      simp only [List.getD_eq_getElem?_getD] at hLongX hLongY
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hLongX,
        List.getElem?_eq_none_iff.mpr hLongY, Option.getD_none] using rz

private theorem back_relation {rel : Bool → Bool → Prop} {n : ℕ} {gs : List Gate}
    {S : Finset ℕ} {xs ys : List Bool} (rz : rel false false) (hx : xs.length = n) (hy : ys.length = n)
    (hEval : ∀ g ∈ gs, ∀ (x y : ℕ → Bool), (∀ i ∈ g.inputs, rel (x i) (y i)) →
       rel (g.op.eval (g.inputs.map x)) (g.op.eval (g.inputs.map y)))
    (h : ∀ i ∈ back n gs S, rel (xs.getD i false) (ys.getD i false)) :
    ∀ i ∈ S, rel ((gs.foldl advance xs).getD i false) ((gs.foldl advance ys).getD i false) := by
  induction gs generalizing n xs ys with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (by simp [advance, hx]) (by simp [advance, hy]) (fun x hx' => hEval x (by simp [hx']))
      (advance_relation rz hx hy (fun _ => hEval g (by simp) _ _) h)

private theorem back_agree {n : ℕ} {gs : List Gate} {S : Finset ℕ} {xs ys : List Bool}
    (hx : xs.length = n) (hy : ys.length = n)
    (h : ∀ i ∈ back n gs S, xs.getD i false = ys.getD i false) :
    ∀ i ∈ S, (gs.foldl advance xs).getD i false = (gs.foldl advance ys).getD i false :=
  back_relation rfl hx hy
    (fun g _ _ _ hEq => congrArg g.op.eval (List.map_congr_left hEq)) h

private theorem bool_order : ∀ a b : Bool, a ≤ b ↔ (a = true → b = true) := by decide

private theorem back_monotone {n : ℕ} {gs : List Gate} {S : Finset ℕ} {xs ys : List Bool}
    (hx : xs.length = n) (hy : ys.length = n)
    (mono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (h : ∀ i ∈ back n gs S, xs.getD i false ≤ ys.getD i false) :
    ∀ i ∈ S, (gs.foldl advance xs).getD i false ≤ (gs.foldl advance ys).getD i false := by
  apply back_relation (rel := (· ≤ ·)) le_rfl hx hy _ h
  intro g hg x y hComp
  rw [bool_order]
  rcases mono g hg with ho | ho
  · simp only [ho, GateOp.eval, List.all_map, Function.id_comp, List.all_eq_true]
    exact fun h i hi => (bool_order _ _).mp (hComp i hi) (h i hi)
  · simp only [ho, GateOp.eval, List.any_map, Function.id_comp, List.any_eq_true]
    rintro ⟨i, hi, hit⟩
    exact ⟨i, hi, (bool_order _ _).mp (hComp i hi) hit⟩

private theorem two_reads {k : ℕ} {g : Gate} (hf : g.inputs.length ≤ 2)
    (heq : (reads k g).card = 2) :
    ∃ a b, g.inputs = [a, b] ∧ a < k ∧ b < k ∧ a ≠ b ∧ reads k g = {a, b} := by
  have hSize : (reads k g).card ≤ g.inputs.length :=
    (card_filter_le _ _).trans (List.toFinset_card_le _)
  rw [heq] at hSize
  obtain ⟨a, b, hAB⟩ := List.length_eq_two.mp (le_antisymm hf hSize)
  have hset : reads k g = {i ∈ ({a, b} : Finset ℕ) | i < k} := by simp [reads, hAB]
  have da : a < k := by
    by_contra hn
    rw [hset, filter_insert, ite_eq_right hn] at heq
    by_cases hb : b < k <;> simp [filter_singleton, hb] at heq
  have db : b < k := by
    by_contra hn
    rw [hset, filter_insert, ite_eq_left da] at heq
    simp [filter_singleton, hn] at heq
  have ne : a ≠ b := by
    intro he
    subst b
    rw [hset] at heq
    simp [filter_singleton, da] at heq
  exact ⟨a, b, hAB, da, db, ne, by rw [hset, filter_insert, ite_eq_left da]; simp [filter_singleton, db]⟩

private theorem growth {n : ℕ} {g : Gate} {gs : List Gate} {S : Finset ℕ}
    (hg : g.inputs.length ≤ 2) (hf : ∀ x ∈ gs, x.inputs.length ≤ 2)
    (heq : (back n (g :: gs) S).card = S.card + (g :: gs).length) :
    let T := back (n + 1) gs S
    T.card = S.card + gs.length ∧ n ∈ T ∧ (reads n g).card = 2 := by
  let T := back (n + 1) gs S
  change (beforeGate n g T).card = S.card + (gs.length + 1) at heq
  have hT : T.card ≤ S.card + gs.length := back_card _ _ _ hf
  have hg' := before_card n g T hg
  have hTEq : T.card = S.card + gs.length := by omega
  have hs : (beforeGate n g T).card = T.card + 1 := by omega
  exact ⟨hTEq, before_equal n g T hg hs⟩

private theorem back_nonempty (n : ℕ) (gs : List Gate) {S T : Finset ℕ}
    (hs : S.Nonempty) (hf : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (heq : (back n gs T).card = T.card + gs.length) : (back n gs S).Nonempty := by
  induction gs generalizing n with
  | nil => exact hs
  | cons g gs ih =>
    have hg := hf g (by simp)
    have hf' : ∀ x ∈ gs, x.inputs.length ≤ 2 := fun x hx => hf x (by simp [hx])
    obtain ⟨hTail, _, hReads⟩ := growth hg hf' heq
    have hs' := ih (n + 1) hf' hTail
    change (beforeGate n g (back (n + 1) gs S)).Nonempty
    by_cases h : n ∈ back (n + 1) gs S
    · rw [beforeGate, ite_eq_left h]
      have pos : (reads n g).Nonempty := card_pos.mp (by omega)
      exact pos.mono subset_union_right
    · simpa [beforeGate, h] using hs'

private theorem back_false {n : ℕ} {gs : List Gate} {S : Finset ℕ} {xs : List Bool}
    (hx : xs.length = n) (hf : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (mono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (heq : (back n gs S).card = S.card + gs.length)
    (h : ∀ i ∈ back n gs S, xs.getD i false = false) :
    ∀ i ∈ S, (gs.foldl advance xs).getD i false = false := by
  induction gs generalizing n xs with
  | nil => exact h
  | cons g gs ih =>
    have hg := hf g (by simp)
    have hf' : ∀ x ∈ gs, x.inputs.length ≤ 2 := fun x hx => hf x (by simp [hx])
    obtain ⟨hTail, _, hReads⟩ := growth hg hf' heq
    obtain ⟨a, b, hab, _, _, _, _⟩ := two_reads hg hReads
    simp only [List.foldl_cons]
    refine ih (by simp [advance, hx]) hf' (fun x hx => mono x (by simp [hx])) hTail ?_
    apply advance_relation (rel := fun u _ => u = false) (ys := xs) rfl hx hx _ h
    intro _ hVals
    have ha := hVals a (by simp [hab])
    have hb := hVals b (by simp [hab])
    rcases mono g (by simp) with ho | ho <;> rw [hab, List.map_cons, List.map_cons, ha, hb, ho] <;> rfl

open PEqualNP.Represents

private def target (u v : Fin 5) : Bool := (16223232 : ℕ).testBit (5 * u.val + v.val)

private def required : Finset ℕ := {2, 3, 4, 5, 6, 7, 8}

private def requiredFin : Finset (Fin 10) := {2, 3, 4, 5, 6, 7, 8}

private def leftFin : Finset (Fin 10) := {2, 3, 4}

private def rightFin : Finset (Fin 10) := {5, 6, 7, 8}

private def asFin (S : Finset ℕ) : Finset (Fin 10) :=
  univ.filter (fun i => i.val ∈ S)

private def leftWire (u : Fin 5) : Fin 10 := ⟨u.val, by omega⟩

private def rightWire (v : Fin 5) : Fin 10 := ⟨5 + v.val, by omega⟩

private theorem read_word (u v : Fin 5) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = 5 + v.val) := by
  by_cases hi : i < 10
  · have h : ∀ u v : Fin 5, ∀ j : Fin 10,
        (oneEach u v).getD j.val false = decide (j.val = u.val ∨ j.val = 5 + v.val) := by decide
    exact h u v ⟨i, hi⟩
  · have hlen : (oneEach u v).length ≤ i := by simp [oneEach]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hlen]
    simp [show i ≠ u.val by omega, show i ≠ 5 + v.val by omega]

set_option maxRecDepth 10000 in
private theorem mandatory_example :
    ∀ i : Fin 10, i.val ∈ required →
      ∃ u v a b : Fin 5, target u v = true ∧ target a b = false ∧
        ∀ j : Fin 10, j ≠ i → (oneEach u v).getD j.val false ≤ (oneEach a b).getD j.val false := by
  decide

private theorem required_bound (i : ℕ) (hi : i ∈ required) : i < 10 := by
  simp [required] at hi
  omega

private theorem fin_arrays : asFin required = requiredFin := by decide

private theorem left_indices : ∀ i : Fin 10, i ∈ leftFin → i.val < 5 := by decide

private theorem right_indices : ∀ i : Fin 10, i ∈ rightFin → 5 ≤ i.val := by decide

private theorem right_complement : requiredFin \ leftFin = rightFin := by decide

private theorem left_complement : requiredFin \ rightFin = leftFin := by decide

private theorem zeroRow : ∀ v : Fin 5, target 0 v = false := by decide

private theorem zeroCol : ∀ u : Fin 5, target u 4 = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem and_split :
    ∀ P : Finset (Fin 10), P ⊆ requiredFin →
      (∀ u v, target u v = true →
        (leftWire u ∈ P ∨ rightWire v ∈ P) ∧
          (leftWire u ∈ requiredFin \ P ∨ rightWire v ∈ requiredFin \ P)) →
        P = leftFin ∨ P = rightFin := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem no_or_split :
    ∀ P : Finset (Fin 10), P ⊆ requiredFin → P.Nonempty → (requiredFin \ P).Nonempty →
      ¬ (∀ u v, target u v = true →
        (leftWire u ∈ P ∧ rightWire v ∈ P) ∨
          (leftWire u ∈ requiredFin \ P ∧ rightWire v ∈ requiredFin \ P)) := by
  decide

private def observes (S : Finset ℕ) (f : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ u v a b, (∀ i ∈ S, (oneEach u v).getD i false = (oneEach a b).getD i false) →
    f u v = f a b

private theorem or_needs_both {S : Finset ℕ} {f : Fin 5 → Fin 5 → Bool}
    (hS : S ⊆ required) (observe : observes S f)
    (hBad : ∀ u v, target u v = false → f u v = false)
    {u v : Fin 5} (h : f u v = true) : u.val ∈ S ∧ 5 + v.val ∈ S := by
  constructor
  · by_contra hu
    have eq := observe u v 0 v (fun i hi => by
      have hn : i ≠ u.val := fun he => hu (he ▸ hi)
      have hz : i ≠ 0 := fun he => (by decide : (0 : ℕ) ∉ required) (he ▸ hS hi)
      rw [read_word, read_word]
      simp [hn, hz])
    rw [h, hBad _ _ (zeroRow _)] at eq
    contradiction
  · by_contra hv
    have eq := observe u v u 4 (fun i hi => by
      have hn : i ≠ 5 + v.val := fun he => hv (he ▸ hi)
      have hz : i ≠ 9 := fun he => (by decide : (9 : ℕ) ∉ required) (he ▸ hS hi)
      rw [read_word, read_word]
      simp [hn, hz])
    rw [h, hBad _ _ (zeroCol _)] at eq
    contradiction

private theorem no_rectangle {S T : Finset ℕ} {f g : Fin 5 → Fin 5 → Bool}
    (ofS : observes S f) (ofT : observes T g) (onlyS : ∀ i ∈ S, i < 5)
    (onlyT : ∀ i ∈ T, 5 ≤ i) (h : ∀ u v, target u v = (f u v && g u v)) : False := by
  have hR : f 2 0 = true := (Bool.and_eq_true_iff.mp ((h 2 0).symm.trans (by decide))).1
  have hC : g 3 2 = true := (Bool.and_eq_true_iff.mp ((h 3 2).symm.trans (by decide))).2
  have eqS : f 2 2 = f 2 0 := ofS 2 2 2 0 (fun i hi => by
    have hlt := onlyS i hi
    rw [read_word, read_word]
    simp [show i ≠ 7 by omega, show i ≠ 5 by omega])
  have eqT : g 2 2 = g 3 2 := ofT 2 2 3 2 (fun i hi => by
    have hge := onlyT i hi
    rw [read_word, read_word]
    simp [show i ≠ 2 by omega, show i ≠ 3 by omega])
  have bad := h 2 2
  rw [show target 2 2 = false by decide, eqS, hR, eqT, hC, Bool.true_and] at bad
  contradiction

private theorem impossible_split {S T : Finset ℕ} {f g : Fin 5 → Fin 5 → Bool}
    (cover : S ∪ T = required) (disj : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (ofS : observes S f) (ofT : observes T g)
    (emptyS : ∀ u v, u.val ∉ S → 5 + v.val ∉ S → f u v = false)
    (emptyT : ∀ u v, u.val ∉ T → 5 + v.val ∉ T → g u v = false) :
    ¬ ((∀ u v, target u v = (f u v && g u v)) ∨
      (∀ u v, target u v = (f u v || g u v))) := by
  let P := asFin S
  let Q := asFin T
  have hs : S ⊆ required := cover ▸ subset_union_left
  have ht : T ⊆ required := cover ▸ subset_union_right
  have hp : P ⊆ requiredFin := by
    rw [← fin_arrays]
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, hs (mem_filter.mp hi).2⟩
  have hq : Q = requiredFin \ P := by
    rw [← fin_arrays]
    ext i
    have eq : i.val ∈ S ∪ T ↔ i.val ∈ required := by rw [cover]
    have notBoth : ¬ (i.val ∈ S ∧ i.val ∈ T) := fun h => disjoint_left.mp disj h.1 h.2
    simp only [P, Q, asFin, mem_filter, mem_univ, true_and, mem_sdiff, mem_union] at eq ⊢
    tauto
  have hp' : P.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨⟨i, required_bound i (hs hi)⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hq' : Q.Nonempty := by
    obtain ⟨i, hi⟩ := hT
    exact ⟨⟨i, required_bound i (ht hi)⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have needA {u v} (hf : f u v = true) : leftWire u ∈ P ∨ rightWire v ∈ P := by
    by_contra h
    have hL : u.val ∉ S := fun hi => h (Or.inl (mem_filter.mpr ⟨mem_univ _, hi⟩))
    have hR : 5 + v.val ∉ S := fun hi => h (Or.inr (mem_filter.mpr ⟨mem_univ _, hi⟩))
    exact Bool.false_ne_true ((emptyS _ _ hL hR).symm.trans hf)
  have needB {u v} (hg : g u v = true) : leftWire u ∈ Q ∨ rightWire v ∈ Q := by
    by_contra h
    have hL : u.val ∉ T := fun hi => h (Or.inl (mem_filter.mpr ⟨mem_univ _, hi⟩))
    have hR : 5 + v.val ∉ T := fun hi => h (Or.inr (mem_filter.mpr ⟨mem_univ _, hi⟩))
    exact Bool.false_ne_true ((emptyT _ _ hL hR).symm.trans hg)
  have onlyLeft {W : Finset ℕ} (hw : W ⊆ required) (he : asFin W = leftFin) :
      ∀ i ∈ W, i < 5 := by
    intro i hi
    exact left_indices ⟨i, required_bound i (hw hi)⟩
      (he ▸ mem_filter.mpr ⟨mem_univ _, hi⟩)
  have onlyRight {W : Finset ℕ} (hw : W ⊆ required) (he : asFin W = rightFin) :
      ∀ i ∈ W, 5 ≤ i := by
    intro i hi
    exact right_indices ⟨i, required_bound i (hw hi)⟩
      (he ▸ mem_filter.mpr ⟨mem_univ _, hi⟩)
  intro split
  rcases split with h | h
  · have split : P = leftFin ∨ P = rightFin := and_split P hp (fun u v ht' => by
      obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp ((h u v).symm.trans ht')
      exact ⟨needA hf, hq ▸ needB hg⟩)
    rcases split with hpLeft | hpRight
    · have hqRight : Q = rightFin := by rw [hq, hpLeft, right_complement]
      exact no_rectangle ofS ofT (onlyLeft hs hpLeft) (onlyRight ht hqRight) h
    · have hqLeft : Q = leftFin := by rw [hq, hpRight, left_complement]
      exact no_rectangle ofT ofS (onlyLeft ht hqLeft) (onlyRight hs hpRight)
        (fun u v => (h u v).trans (Bool.and_comm _ _))
  · have forbids (u v : Fin 5) (hf : target u v = false) :
        f u v = false ∧ g u v = false := Bool.or_eq_false_iff.mp ((h u v).symm.trans hf)
    apply no_or_split P hp hp' (hq ▸ hq')
    intro u v ht'
    rcases Bool.or_eq_true_iff.mp ((h u v).symm.trans ht') with hf | hg
    · obtain ⟨hr, hc⟩ := or_needs_both hs ofS (fun u v hBad => (forbids u v hBad).1) hf
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hr⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    · obtain ⟨hr, hc⟩ := or_needs_both ht ofT (fun u v hBad => (forbids u v hBad).2) hg
      have pair : leftWire u ∈ Q ∧ rightWire v ∈ Q :=
        ⟨mem_filter.mpr ⟨mem_univ _, hr⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      exact Or.inr (hq ▸ pair)


private theorem fold_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl advance xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [advance]; omega

private theorem zero_get (n i : ℕ) : (List.replicate n false).getD i false = false := by
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    simp
  · have h : (List.replicate n false).length ≤ i := by simpa using (Nat.le_of_not_lt hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h, Option.getD_none]

private theorem one_length (u v : Fin 5) : (oneEach u v).length = 10 := by simp [oneEach]

theorem main : ¬ RepSizeAtMost target 6 := by
  rintro ⟨C, mono, bound, rep⟩
  have hf : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := fun g hg => (mono g hg).2
  have ho : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    simpa using (mono g hg).1
  let deps := back 10 C.gates {C.output}
  have needed : required ⊆ deps := by
    intro i hi
    by_contra hn
    let j : Fin 10 := ⟨i, required_bound i hi⟩
    obtain ⟨u, v, a, b, good, bad, witness⟩ := mandatory_example j hi
    have comp : ∀ k ∈ deps, (oneEach u v).getD k false ≤ (oneEach a b).getD k false := by
      intro k hk
      by_cases hk' : k < 10
      · exact witness ⟨k, hk'⟩ (fun he => by
          have e : k = i := congrArg Fin.val he
          exact hn (e ▸ hk))
      · rw [read_word, read_word]
        simp [show k ≠ u.val by omega, show k ≠ 5 + v.val by omega,
          show k ≠ a.val by omega, show k ≠ 5 + b.val by omega]
    have he := back_monotone (S := {C.output}) (one_length u v) (one_length a b) ho comp
      C.output (by simp)
    change C.eval (oneEach u v) ≤ C.eval (oneEach a b) at he
    rw [rep u v, rep a b, good, bad] at he
    exact (by decide : ¬ (true ≤ false)) he
  have enough := card_le_card needed
  have cap : deps.card ≤ 1 + C.gates.length := by
    simpa using back_card 10 C.gates {C.output} hf
  have hSix : required.card = 7 := by decide
  have len : C.gates.length = 6 := by
    change C.gates.length ≤ 6 at bound
    omega
  have deps_eq : deps = required :=
    (eq_of_subset_of_card_le needed (by omega)).symm
  have hne : C.gates ≠ [] := by
    intro hempty
    simp [hempty] at len
  let pre := C.gates.dropLast
  let root := C.gates.getLast hne
  have listed : C.gates = pre ++ [root] := (List.dropLast_append_getLast hne).symm
  have hpre : pre.length = 5 := by
    rw [listed, List.length_append, List.length_singleton] at len
    omega
  have root_mem : root ∈ C.gates := by simp [listed]
  have hfPre : ∀ g ∈ pre, g.inputs.length ≤ 2 := fun g hg => hf g (listed ▸ (by simp [hg]))
  have hoPre : ∀ g ∈ pre, g.op = .and ∨ g.op = .or := fun g hg => ho g (listed ▸ (by simp [hg]))
  let R := beforeGate (10 + pre.length) root {C.output}
  have back_R : back 10 pre R = required := by
    simpa only [deps, listed, back_append, back, R] using deps_eq
  have Rcard : R.card = 2 := by
    have hBack := back_card 10 pre R hfPre
    have hBefore : R.card ≤ 2 := by simpa [R] using before_card (10 + pre.length) root {C.output} (hf root root_mem)
    rw [back_R] at hBack
    omega
  have hRoot := before_equal (10 + pre.length) root {C.output} (hf root root_mem)
    (by simpa only [card_singleton] using Rcard)
  have out : C.output = 10 + pre.length := (mem_singleton.mp hRoot.1).symm
  obtain ⟨a, b, inputs, _, _, ne, hReads⟩ := two_reads (hf root root_mem) hRoot.2
  have pair : ({a} ∪ {b} : Finset ℕ) = reads (10 + pre.length) root := by rw [hReads]; rfl
  have hp : R = ({a} ∪ {b} : Finset ℕ) := by
    dsimp only [R]
    rw [beforeGate, ite_eq_left hRoot.1, out, erase_singleton, empty_union, pair]
  have union_eq : back 10 pre ({a} ∪ {b}) = required := by rwa [← hp]
  have full : (back 10 pre ({a} ∪ {b})).card = ({a} ∪ {b} : Finset ℕ).card + pre.length := by
    rw [union_eq, hSix, pair, hRoot.2, hpre]
  let S := back 10 pre {a}
  let T := back 10 pre {b}
  have cover : S ∪ T = required := by simpa only [back_union, S, T] using union_eq
  have disj : Disjoint S T := back_disjoint 10 pre (by simpa using ne) hfPre full
  have sn : S.Nonempty := back_nonempty 10 pre (by simp) hfPre full
  have tn : T.Nonempty := back_nonempty 10 pre (by simp) hfPre full
  let branch (w : ℕ) (u v : Fin 5) := (pre.foldl advance (oneEach u v)).getD w false
  have observe (w : ℕ) : observes (back 10 pre {w}) (branch w) := by
    intro u v u' v' agree
    exact back_agree (one_length u v) (one_length u' v') agree w (by simp)
  have no_bits (w : ℕ) (hw : w = a ∨ w = b) (u v : Fin 5)
      (hu : u.val ∉ back 10 pre {w}) (hv : 5 + v.val ∉ back 10 pre {w}) :
      branch w u v = false := by
    let z := List.replicate 10 false
    have hLen : z.length = 10 := List.length_replicate
    have zero := back_false (S := ({a} ∪ {b})) hLen hfPre hoPre full
      (fun i _ => zero_get 10 i) w (by simpa using hw)
    refine (back_agree (S := {w}) (one_length u v) hLen ?_ w (by simp)).trans zero
    intro i hi
    rw [read_word, zero_get]
    simp [show i ≠ u.val from fun he => hu (he ▸ hi),
      show i ≠ 5 + v.val from fun he => hv (he ▸ hi)]
  have root_value (u v : Fin 5) :
      C.eval (oneEach u v) = root.op.eval [branch a u v, branch b u v] := by
    change (C.gates.foldl advance (oneEach u v)).getD C.output false = _
    rw [listed, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let xs := pre.foldl advance (oneEach u v)
    change (xs ++ [root.op.eval (root.inputs.map (fun i => xs.getD i false))]).getD C.output false = _
    have hlen : xs.length = 10 + pre.length := by
      dsimp only [xs]
      rw [fold_length, one_length]
    rw [out, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self,
      List.getD_cons_zero, inputs]
    rfl
  apply impossible_split cover disj sn tn (observe a) (observe b)
    (no_bits a (Or.inl rfl)) (no_bits b (Or.inr rfl))
  rcases ho root root_mem with hAnd | hOr
  · exact Or.inl (fun u v => by simpa [hAnd, GateOp.eval] using (rep u v).symm.trans (root_value u v))
  · exact Or.inr (fun u v => by simpa [hOr, GateOp.eval] using (rep u v).symm.trans (root_value u v))

end PEqualNP.Outside.L_meta_171516_aux


theorem PEqualNP.Outside.L_meta_171516 :
  ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (16223232 : ℕ).testBit (5 * u.val + v.val)) 6) := by
  exact PEqualNP.Outside.L_meta_171516_aux.main
