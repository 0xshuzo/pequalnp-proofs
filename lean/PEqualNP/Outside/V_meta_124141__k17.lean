import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124141__k17

/-
Copyright 2026 LocalSymmetry. Adapted under the Apache License, Version 2.0
from PEqualNP PR 144453 (V_meta_124538__k17.lean).
Licensed under the Apache License, Version 2.0 (the Apache License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/

namespace SparseFoundation

namespace Group4.Fanout

open Finset
open Relation
open scoped BigOperators

structure OrderedCircuit (N : Nat) where
  input : Finset (Fin N)
  parents : Fin N → Finset (Fin N)
  isOr : Fin N → Bool
  inputParents : ∀ w ∈ input, parents w = ∅
  parentsCard : ∀ w ∉ input, (parents w).card = 2
  earlier : ∀ {w v}, v ∈ parents w → v < w
  value : Finset (Fin N) → Fin N → Bool
  inputValue : ∀ P w, w ∈ input → value P w = decide (w ∈ P)
  gateValue : ∀ P w, w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w, value P v = true)
    else decide (∀ v ∈ parents w, value P v = true)

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

def users (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => x ∈ D.parents w

def outdeg (x : Fin N) : Nat := (D.users x).card

theorem mem_users {v w : Fin N} : w ∈ D.users v ↔ v ∈ D.parents w := by
  simp [users]

def orStep (v w : Fin N) : Prop :=
  D.users v = {w} ∧ D.isOr w = true

abbrev orPath := ReflTransGen D.orStep

def OrEnd (v w : Fin N) : Prop :=
  D.orPath v w ∧ ¬ ∃ z, D.orStep w z

theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
    z = w := by
  have h := (D.mem_users).mpr hz
  rwa [hx, mem_singleton] at h

theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
  D.earlier (D.successor_parent h)

theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
  D.unique_user hw.1 (D.successor_parent hz)

theorem path_le {v w : Fin N} (h : D.orPath v w) : v ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (D.successor_lt hs))

theorem find_end (v : Fin N) : ∃ w, D.OrEnd v w := by
  induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next : ∃ z, D.orStep v z
    · obtain ⟨z, hz⟩ := next
      have lt := D.successor_lt hz
      have hlt : N - z.val < N - v.val := by
        have hzN := z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w, hp, hf⟩ := ih z hlt
      exact ⟨w, hp.head hz, hf⟩
    · exact ⟨v, .refl, next⟩

theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → a = w ∨ ∃ b, D.orStep a b := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact Or.inr ⟨_, hst⟩
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → D.orPath a w := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst htail ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact htail.head hst
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (h : ∀ v ∈ D.parents w, D.value P v = D.value Q v) :
    D.value P w = D.value Q w := by
  rw [D.gateValue P w hw, D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])

theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (ha : ∃ v ∈ D.parents w, D.value P v = true)
    (hall : D.isOr w = false → ∀ v ∈ D.parents w, D.value P v = true) :
    D.value P w = true := by
  rw [D.gateValue P w hw]
  cases hwop : D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha

theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
    D.value P w = true → D.value Q w = true := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw : w ∈ D.input
    · simp only [D.inputValue _ _ hw, decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form : D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v, hv, hv'⟩ := yes
        exact ⟨v, hv, ih v (D.earlier hv) hv'⟩

theorem value_zero (w : Fin N) : D.value ∅ w = false := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw : w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a, ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
      cases form : D.isOr w
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true, decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)

theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
    (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm := D.successor_parent hs
    have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw, if_pos hs.2]
    exact decide_eq_true ⟨_, hm, ih⟩

theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) :
    ∀ w, ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source : w ∈ D.input
    · rw [D.inputValue P _ source, D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach : D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b, hab⟩
        · exact stop
        · have hb := D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach

theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) (hw : ¬ D.orPath x w) :
    D.value P w = D.value Q w := D.stable_outside h differ stop w hw

end OrderedCircuit

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

noncomputable def endWire (x : Fin N) : Fin N :=
  Classical.choose (D.find_end x)

theorem end_spec (x : Fin N) : D.OrEnd x (D.endWire x) :=
  Classical.choose_spec (D.find_end x)

theorem paths_join_at_end {x y w : Fin N}
    (hx : D.orPath x w) (hy : D.orPath y w) :
    D.endWire x = D.endWire y := by
  have hyToX := hy.trans (D.suffix_to_end (D.end_spec x) w hx)
  rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
  · exact endEq
  · exact False.elim ((D.end_spec x).2 next)

structure Sparse where
  output : Fin N
  outputNoUsers : D.users output = ∅
  everyWireUsed : ∀ w, w ≠ output → 0 < D.outdeg w
  singletonFalse : ∀ x ∈ D.input, D.value {x} output = false

namespace Sparse

variable {D} (S : D.Sparse)

def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true

theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
  simpa [Adj, Finset.pair_comm] using h

theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
  simp [Adj, S.singletonFalse _ hx]

theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)

theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
  intro ht
  have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction

theorem end_not_output {x} (hx : x ∈ D.input) : D.endWire x ≠ S.output :=
  fun he => S.no_output_path hx (he ▸ (D.end_spec x).1)

theorem support_dominates {x y} (hx : x ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) :
    ∀ z, S.Adj x z → S.Adj y z := by
  intro z h
  let P : Finset (Fin N) := {y,z}
  let Q : Finset (Fin N) := insert x P
  have hboth : D.value P (D.endWire x) = D.value Q (D.endWire x) :=
    (D.value_mono (P := {y}) (Q := P) (by simp [P]) _ signal).trans
      (D.value_mono (P := {y}) (Q := Q) (by simp [P,Q]) _ signal).symm
  have e := D.stable_off_end (D.end_spec x)
    (P := P) (Q := Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
  have positive : D.value Q S.output = true :=
    D.value_mono (P := {x,z}) (Q := Q) (by simp [P,Q,insert_subset_iff]) _ h
  exact e.trans positive

theorem path_support_dominates {x y w} (hx : x ∈ D.input)
    (pending : D.orPath x w) (signal : D.value {y} w = true) :
    ∀ z, S.Adj x z → S.Adj y z :=
  S.support_dominates hx (D.good_or_path (D.suffix_to_end (D.end_spec x) w pending) signal)

theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)

theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (eq : D.endWire x = D.endWire y) : ∀ z, S.Adj x z ↔ S.Adj y z := by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
    rw [← eq]
    exact S.own_end hx

theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
    D.endWire x ≠ D.endWire y :=
  fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)

def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 ≤ D.outdeg (D.endWire x)

end Sparse

def AndExit (x g : Fin N) : Prop :=
  D.users (D.endWire x) = {g} ∧ D.isOr g = false

theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem exit_not_input {x g} (h : D.AndExit x g) : g ∉ D.input := by
  intro hn
  have hp := D.exit_parent h
  simp [D.inputParents _ hn] at hp

theorem other_parent {x g} (h : D.AndExit x g) :
    ∃ z ∈ D.parents g, z ≠ D.endWire x := by
  have H := card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩

theorem no_path_to_partner {x g z} (h : D.AndExit x g)
    (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) : ¬ D.orPath x z := by
  intro path
  rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
  · exact hne he
  · have hg := D.unique_user hw.1 hz
    have eq : D.isOr g = true := hg.symm ▸ hw.2
    rw [h.2] at eq
    contradiction

theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region : Fin N → Prop)
    (earlierRegion : ∀ {w v}, region w → v ∈ D.parents w → region v)
    (gateEqual : region g → D.value P g = D.value Q g) :
    ∀ w, region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi : w ∈ D.input
    · rw [D.inputValue P _ wi, D.inputValue Q _ wi, decide_eq_decide]
      exact diff w wi (fun e => hpath (e ▸ .refl))
    · by_cases he : w = g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach : D.orPath x a
        · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
          · subst a
            exact False.elim (he (D.unique_user h.1 ha))
          · have eb := D.unique_user hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.earlier ha) (earlierRegion hw ha) reach

theorem stable_before_and {x g z} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (earlier : z < g) (hpath : ¬ D.orPath x z) :
    D.value P z = D.value Q z :=
  D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
    (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath

theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
    D.value {x} w = true ↔ D.orPath x w := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩ := D.other_parent h
    have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
        a ∈ (∅ : Finset (Fin N))) := by
      intro a _ ha
      simp [ha]
    have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff : D.value {x} g = false := by
      rw [D.gateValue {x} g (D.exit_not_input h), if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame : D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero, ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)

namespace Sparse

variable {D} (S : D.Sparse)

theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
    (hy : y ∈ D.input) (adj : S.Adj x y) :
    ∃ g, D.AndExit x g := by
  have pos : 0 < D.outdeg (D.endWire x) := by
    by_contra! dead
    have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w : Fin N) : ¬ D.orPath x w → D.value {x,y} w = D.value {y} w := by
      induction w using (measure (fun v : Fin N => v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw : w ∈ D.input
        · have ne : w ≠ x := fun e => off (e ▸ .refl)
          simp [D.inputValue _ _ hw, ne]
        · apply D.gate_congr hw
          intro a ha
          apply ih a (D.earlier ha)
          intro path
          rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
          · have mem := D.mem_users.mpr ha
            rw [eq,empty] at mem
            exact Finset.notMem_empty _ mem
          · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
    exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
  have one : (D.users (D.endWire x)).card = 1 := by
    unfold Branch outdeg at hb
    unfold outdeg at pos
    omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have hop : D.isOr g = false := by
    cases e : D.isOr g
    · rfl
    · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
    D.value {y} z = true := by
  by_contra! no
  let P : Finset (Fin N) := {y}
  let Q : Finset (Fin N) := {x,y}
  have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q) := by
    intro a _ ha
    simp [P,Q,ha]
  have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
  have hzQ : D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
    rw [D.gateValue R g (D.exit_not_input he), if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy, adj] at e
  contradiction

theorem matching_exits {x y g h} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) (ey : D.AndExit y h) : g = h := by
  obtain ⟨z,hz,hne⟩ := D.other_parent ex
  have ht := S.exit_guard hx hy adj ex hz hne
  have walk := (D.unbranch_singleton hy ey z).mp ht
  rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
  · subst z
    exact D.unique_user ey.1 hz
  · have same := D.unique_user step.1 hz
    have e : D.isOr g = true := same ▸ step.2
    rw [ex.2] at e
    contradiction

theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
    (diff : D.endWire x ≠ D.endWire y) :
    D.parents g = {D.endWire x, D.endWire y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact D.exit_parent ex
    · exact D.exit_parent ey
  · rw [D.parentsCard g (D.exit_not_input ex)]
    simp [diff]

theorem unbranch_neighbors_same_end {x y z gx gy gz}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (hxy : S.Adj x y) (hxz : S.Adj x z)
    (xx : D.AndExit x gx) (yy : D.AndExit y gy) (zz : D.AndExit z gz) :
    D.endWire y = D.endWire z := by
  have gxy := S.matching_exits hx hy hxy xx yy
  have gxz := S.matching_exits hx hz hxz xx zz
  subst gy
  subst gz
  have p := parents_pair (D := D) xx zz (S.pos_distinct_ends hx hz hxz)
  have em := D.exit_parent yy
  rw [p, mem_insert, mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm

theorem unbranch_neighbors_cross {x y gx gy : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input)
    (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
    ∀ {a b}, a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
  intro a b ha _ hxa hyb
  have same := S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner := D.exit_parent yy
  have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb

theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g, D.value {y} z = true := by
  obtain ⟨z,hz,hd⟩ := D.other_parent ex
  have no : D.value {y} (D.endWire x) = false := by
    cases e : D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_, z, hz, S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex), if_neg (by simp [ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))

theorem single_exit_injective {a x y g} (ha : a ∈ D.input) (hx : x ∈ D.input)
    (hy : y ∈ D.input) (hax : S.Adj a x) (hay : S.Adj a y)
    (ex : D.AndExit x g) (ey : D.AndExit y g) : D.endWire x = D.endWire y := by
  by_contra distinct
  have px := D.exit_parent ex
  have py := D.exit_parent ey
  have yes := S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
  exact S.support_not_adj hy ha yes (S.adj_symm hay)

theorem first_meet {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (h : S.Adj x y) :
    ∃ g, D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true := by
  classical
  let interesting := univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem : ∀ (w : Fin N), w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
    simp [interesting]
  have nonempty : interesting.Nonempty :=
    ⟨S.output, (hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g := interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
  have input : g ∉ D.input := by
    intro hg
    rw [D.inputValue _ _ hg, decide_eq_true_eq, mem_insert, mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex, D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey, D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on : ∀ a ∈ D.parents g, D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true := by
    intro a ha hpair
    by_contra! hn
    have amem := (hmem a).mpr ⟨hpair, Bool.eq_false_iff.mpr hn.1, Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate : D.isOr g = false := by
    cases f : D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input, if_pos f, decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩ := gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop : ¬ D.isOr g = true := by simp [andGate]
  rw [D.gateValue _ _ input, if_neg aop, decide_eq_true_eq] at gxy
  have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
      ∃ a ∈ D.parents g, D.value P a = false := by
    rw [D.gateValue _ _ input, if_neg aop, decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv => by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩ := some_fails {y} gy
  obtain ⟨b,bh,bx⟩ := some_fails {x} gx
  have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
  have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
  have ab : a ≠ b := by
    rintro rfl
    rw [atx] at bx
    contradiction
  exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Fanout.OrderedBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_init [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)

abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

private def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
  univ.filter fun w => w.val < n

private def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
  gateAt C (w.val - n)

private def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs

private def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false

def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
  List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)

private def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false

private theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
  simp [raw]

private theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
    w.val - n < C.gates.length := by
  have hw : w.val < n + C.gates.length := w.isLt
  omega

private theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
    ∃ a b : Wire n C, (actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
  obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
  have hxw : x < w.val := by omega
  have hyw : y < w.val := by omega
  let a : Wire n C := ⟨x, hxw.trans w.isLt⟩
  let b : Wire n C := ⟨y, hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents, actualGate, Nat.not_lt_of_ge hw, hxy, a,b,Fin.ext_iff]

private theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
    (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
  have small := raw_iff.mp hw
  have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs, List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
  rw [eq]

private theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
    (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a, circuitValue n C P b] := by
  let j := w.val - n
  have hj : j < C.gates.length := gate_index w hw
  have hwj : w.val = n + j := by dsimp [j]; omega
  have hlen : (fromInputs n C P).length = n := by simp [fromInputs]
  have hg : C.gates[j]'hj = actualGate n C w := by
    unfold actualGate gateAt
    exact (List.getD_eq_getElem _ _ hj).symm
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false =
    (actualGate n C w).op.eval
      [(run C.gates (fromInputs n C P)).getD a.val false,
        (run C.gates (fromInputs n C P)).getD b.val false]
  have ix : w.val = (fromInputs n C P).length + j :=
    hwj.trans (congrArg (· + j) hlen.symm)
  rw [ix, run_gate _ _ j hj, hg, inp]
  simp [← ix, show a.val < w.val from ha, show b.val < w.val from hb]

def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input := raw n C
  parents := parents n C
  isOr := isOr n C
  inputParents := by
    intro w hw
    simp [parents, raw_iff.mp hw]
  parentsCard := by
    intro w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
    simp [he, hne]
  earlier := by
    intro w v hv
    by_cases less : w.val < n
    · simp [parents, less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
      rw [he, mem_insert, mem_singleton] at hv
      exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  value := circuitValue n C
  inputValue := value_of_input
  gateValue := by
    intro P w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,inp,ha,hb,hne,he⟩ := two_parents sh after
    have hgc : actualGate n C w ∈ C.gates := by
      unfold actualGate gateAt
      rw [List.getD_eq_getElem _ _ (gate_index w after)]
      exact List.getElem_mem (gate_index w after)
    have hop := (hmono (actualGate n C w) hgc).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp, he]
    rcases hop with hop | hop <;> simp [isOr, hop, GateOp.eval]

def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i

def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair (C : Circuit) (i j : Fin 6) :
    fromInputs 12 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
  outputNoUsers := by
    apply eq_empty_of_forall_notMem
    intro v hp
    have p := (OrderedCircuit.mem_users _).mp hp
    have q := (toOrdered 12 C hm hs).earlier p
    change C.output < v.val at q
    have w := v.isLt
    omega
  everyWireUsed := by
    intro v h
    have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
    obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
    let t : Wire 12 C := ⟨12+j,by simp [Circuit.size]; omega⟩
    apply card_pos.mpr
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 12 C t
    simp [parents, actualGate, t, hread]
  singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol

end Group4.Fanout.OrderedBridge

namespace Group4.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
    (valid : Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step := gateBit k roots (valid g (by simp))
    have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]

def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws

inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
  | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)

inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
  | base : Built roots 0 roots
  | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])

theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)

theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ (k : Nat) (ys : List (BitVec width)), k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n, ws, by simp, hb, h⟩
  | cons g gs ih =>
    have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
        (hay : ∀ w ∈ p ++ [gateWord p g], Available ys w) :
        ∃ (t : Nat) (zs : List (BitVec width)), t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p, Available zs w := by
      obtain ⟨t, zs, ht, hz, hzmem⟩ := ih _ _ _ hy hay
      exact ⟨t, zs, by simp [List.length_cons] at *; omega, hz, hzmem⟩
    by_cases ha : Available ws (gateWord p g)
    · apply finish (k := n) (ys := ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs := (gateWord_available h g).resolve_left ha
      apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩ := ih
    obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
    obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
    have oldLength := builtLength prior
    have different : i ≠ j := by
      intro same
      subst j
      have swap : a = b := v_i.symm.trans v_j
      have eqW : w = a := by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op : GateOp := if mode then .or else .and
    let g : Gate := ⟨op,[i,j]⟩
    let grown : Circuit := ⟨C.gates ++ [g],0⟩
    have evaluated : gateWord ws g = w := by
      have argI : ws.getD i 0 = a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ : ws.getD j 0 = b := by
        rw [List.getD_eq_getElem _ _ hj]
        exact v_j
      rw [equation]
      cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
        if_false,if_true,argI,argJ]
    refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

private theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
    (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
    (minimal : ∀ j < k, ¬∃ ys, Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen := builtLength run
    have onlyLast : target = w := by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega, ?_⟩
    have ix : roots.length+(k+1)-1 = starting.length := by omega
    rw [ix, getD_at']
    exact onlyLast.symm

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
    (roots : List (BitVec width)) (length : roots.length = n)
    (real : ∀ p : Fin width, roots.map (readBit p.val) = List.ofFn (input p))
    (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
    ∃ D : Circuit, Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E : Circuit, Monotone2 E → represents input target E → D.size ≤ E.size := by
  classical
  have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
      ∃ k ≤ F.size, ∃ ys, Built roots k ys ∧ target ∈ ys := by
    have output : (wordRun F.gates roots).getD F.output 0 = target := by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i : Fin width := ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD, wordRunBit F.gates i roots ok, real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
      (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail := available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
  let good (k : Nat) := ∃ ys, Built roots k ys ∧ target ∈ ys
  have goodSome : ∃ k, good k := ⟨k,ys,run,hit⟩
  let k₀ := Nat.find goodSome
  have kCap : k₀ ≤ C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
  obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
  have last := lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
  obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
  let D : Circuit := ⟨A.gates,n+k₀-1⟩
  have dlen : D.size = k₀ := len
  have kpos : 0 < k₀ := last.1
  have dOut : D.output+1 = n+D.size := by
    change n+k₀-1+1 = _
    omega
  have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
    have eq := wordRunBit A.gates i roots mono
    rw [tab,real i] at eq
    have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
    have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
    rw [← read_getD,hitLast] at value
    exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
    have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper

end Group4.Sized

namespace PEqualNP.CircuitMoves

open PEqualNP.CircuitLowerBounds

def eraseRedirect (n m p i : ℕ) : ℕ :=
  if i = n + m then p else if n + m < i then i - 1 else i

def eraseGate (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
  if m < C.gates.length then
    { gates := C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩)
      output := eraseRedirect n m p C.output }
  else C

end PEqualNP.CircuitMoves

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private def renamed (n m : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (eraseRedirect n m 0)⟩

private theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl

private theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size := by
  simp only [Circuit.size, drop_gates n m C hm, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
  intro g hg
  rw [drop_gates n m C hm, List.mem_append, List.mem_map] at hg
  rcases hg with l | ⟨u, hu, rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h := hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1, by simpa [renamed] using h.2⟩

private theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have : 1 ≤ i - w.length := by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl

private theorem unread_suffix (n m : ℕ) (gs : List Gate)
    (no : ∀ g ∈ gs, n + m ∉ g.inputs) (before after : List Bool)
    (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
    (agree : ∀ i, i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i, i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => before.getD j false)
    let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i, i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc : b = c := by
      simp only [b, c, renamed, List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he := agree i hi
    have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
      simp [eraseRedirect, hi]
    rw [read_append, read_append]
    by_cases early : i < before.length
    · have ee : eraseRedirect n m 0 i < after.length := by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early, ite_eq_left ee] using he
    · by_cases here : i = before.length
      · have ee : eraseRedirect n m 0 i = after.length := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_left here, ite_eq_right (by omega), ite_eq_left ee]
        exact bc
      · have ee : after.length < eraseRedirect n m 0 i := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_right here, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj

private theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (ho : C.output ≠ n + m)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs)
    (xs : List Bool) (len : xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs := by
  let pre := C.gates.take m
  let gs := C.gates.drop (m + 1)
  let a := run pre xs
  let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen : a.length = n + m := by
    simp [a, pre, run_length, len, Nat.min_eq_left hm.le]
  have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
    simp [pre, gs]
  have old : run C.gates xs = run gs (a ++ [b]) := by
    rw [gc]
    have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
      simp [run, List.foldl_append]
    rw [happ, run_snoc]
  have new : run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a := by
    simp [drop_gates n m C hm, run, List.foldl_append, gs, a, pre]
  have out : (eraseGate n C m 0).output = eraseRedirect n m 0 C.output := by
    simp [eraseGate, hm]
  have noSuffix : ∀ g ∈ gs, n + m ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have small : m + 1 + j < C.gates.length := by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no' := no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs, List.getElem_drop] using no'
  have inputAgree : ∀ i, i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false := by
    intro i hi
    rw [read_append, alen]
    by_cases h : i < n + m
    · simp [h, hi, eraseRedirect, show ¬n + m < i by omega]
    · rw [ite_eq_right h, ite_eq_right hi, eraseRedirect, ite_eq_right hi, ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old, new, out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho

private theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (shape : earlierBinary n C)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0) := by
  let D := eraseGate n C m 0
  have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
  have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre : j < m
  · have old : j < C.gates.length := by omega
    have eq : gateAt D j = gateAt C j := by
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = gateAt C j
      rw [gs, List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take, Nat.min_eq_left hm.le] using pre),
        List.getElem_take, gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old : j + 1 < C.gates.length := by omega
    have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
      have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = renamed n m (gateAt C (j+1))
      rw [gs, List.getD_eq_getElem _ _ all, List.getElem_append_right after,
        List.getElem_map, List.getElem_drop, gateAt_eq old]
      congr 2
      simp only [List.length_take, Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
    have an : a ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    have bn : b ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs = _
      rw [eq]
      change ((gateAt C (j+1)).inputs.map _) = _
      rw [hp]
      rfl
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega

theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ n + m)
    (unused : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs := by
  let D := eraseGate n C m 0
  have sizes : D.size + 1 = C.size := drop_size n m C bound
  have above : n + m < C.output := by
    change m < C.size at bound
    omega
  refine ⟨D, sizes, drop_mono n m C bound hm, drop_binary n m C bound hs unused, ?_, ?_⟩
  · have output : D.output = C.output - 1 := by
      simp [D, eraseGate, bound, eraseRedirect, notOutput, above]
    omega
  · exact drop_eval n m C bound notOutput unused

theorem erase_unused {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ 12 + m)
    (unused : ∀ j < C.gates.length, 12 + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary 12 D ∧
      D.output + 1 = 12 + D.size ∧ ∀ xs : List Bool, xs.length = 12 → C.eval xs = D.eval xs :=
  erase_unused_at hm hs last m bound notOutput unused

private theorem run_ignores (gs : List Gate) (w : ℕ)
    (no : ∀ g ∈ gs, w ∉ g.inputs) (x y : List Bool)
    (lengths : x.length = y.length)
    (agree : ∀ j, j ≠ w → x.getD j false = y.getD j false) :
    ∀ j, j ≠ w → (run gs x).getD j false = (run gs y).getD j false := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    let a := g.op.eval (g.inputs.map fun j => x.getD j false)
    let b := g.op.eval (g.inputs.map fun j => y.getD j false)
    have same : a = b := congrArg g.op.eval (List.map_congr_left fun j hj =>
      agree j (fun eq => no g List.mem_cons_self (eq ▸ hj)))
    change ∀ j, j ≠ w → (run gs (x ++ [a])).getD j false =
      (run gs (y ++ [b])).getD j false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
    intro j ne
    rw [read_append, read_append, lengths, same]
    split_ifs <;> first | exact agree j ne | rfl

theorem unread_input_eval {n : ℕ} {C : Circuit} {i : Fin n}
    (out : C.output ≠ i.val)
    (no : ∀ j < C.gates.length, i.val ∉ (gateAt C j).inputs)
    {x y : Fin n → Bool} (agree : ∀ j, j ≠ i → x j = y j) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have noGate : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    simpa only [gateAt_eq hj] using no j hj
  have same : ∀ j, j ≠ i.val →
      (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j ne
    by_cases small : j < n
    · have hx : j < (List.ofFn x).length := by simpa using small
      have hy : j < (List.ofFn y).length := by simpa using small
      rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
        List.getElem_ofFn, List.getElem_ofFn]
      exact agree ⟨j,small⟩ (fun eq => ne (congrArg Fin.val eq))
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
  exact run_ignores C.gates i.val noGate _ _ (by simp) same _ out

theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
    (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size)
    (inUse : ∀ w < n, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (preserve : ∀ D : Circuit, (∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  intro w hw hne
  by_cases h : w < n
  · exact inUse w h hne
  · by_contra! no
    let m := w-n
    have eq : n+m=w := by dsimp [m]; omega
    have small : m < C.gates.length := by change m < C.size; omega
    obtain ⟨D, ds, dm, db, dl, same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc := minimal D dm db dl (preserve D same)
    omega

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

end Group4.Fanout.NoDeadWire

namespace Group4.Fanout

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def uses (pred : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v ∈ pred w

def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires, v ∈ pred w

theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
    (∑ v ∈ wires, (uses pred v).card) =
      ∑ w : V, (pred w ∩ wires).card := by
  classical
  calc
    _ = ∑ v ∈ wires, ∑ w : V, if v ∈ pred w then 1 else 0 := by
      simp [uses, sum_boole]
    _ = ∑ w : V, ∑ v ∈ wires, if v ∈ pred w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]

theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
    (hs : source ∈ wires)
    (reachable : ∀ v ∈ wires, v ≠ source → (pred v ∩ wires).Nonempty)
    :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires, ((uses pred v).card - 1) := by
  classical
  let boundary := leaving pred wires
  have dis : Disjoint wires boundary := by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard : boundary.card ≤ ∑ v ∈ boundary, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a', mem_inter.mpr ⟨hpred, ha'⟩⟩)
    simpa using h
  have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
      (g := fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis, ← sum_uses pred wires] at both
  have outSum : (∑ v ∈ wires, (uses pred v).card) ≤
      (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end Group4.Fanout

namespace Group4.Fanout

open Finset
open scoped BigOperators

private theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred : V → Finset V} {A : Finset V} {w : V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A, v ∈ pred w := by
  simp [leaving]

namespace OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N}

theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
    (hb : b ∈ D.parents g) (hne : a ≠ b) :
    D.parents g = {a,b} := by
  have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · rw [D.parentsCard _ hgi]
    simp [hne]

namespace Sparse

variable (S : D.Sparse)

noncomputable def excess (_S : D.Sparse) : Nat :=
  ∑ w : Fin N, (D.outdeg w - 1)

theorem excess_count (hn : 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card) := by
  classical
  have hsum := sum_uses D.parents (univ : Finset (Fin N))
  change (∑ w : Fin N, D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec : ∀ w, (D.parents w).card = if w ∈ D.input then 0 else 2 := by
    intro w
    by_cases hw : w ∈ D.input
    · simp [hw, D.inputParents _ hw]
    · simp [hw, D.parentsCard _ hw]
  have totalOut : (∑ w : Fin N, D.outdeg w) = 2 * (N - D.input.card) := by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  let nonoutput : Finset (Fin N) := univ.erase S.output
  have output0 : D.outdeg S.output = 0 := by simp [outdeg, S.outputNoUsers]
  have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0, Nat.zero_sub, Nat.add_zero] at hrem1 hrem2
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput, D.outdeg x := by
    rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos := S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, hs, hrem2, totalOut]

def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true

theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
  simp [active]

theorem active_parent {x} (hx : x ∈ D.input) :
    ∀ w ∈ S.active x, w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
  intro w hw hne
  have val := S.active_eq.mp hw
  have hin : w ∉ D.input := by
    intro q
    simpa [D.inputValue _ _ q, hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p : D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v, hv, yes⟩ := val
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr yes⟩⟩

theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
    (ht : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card) := by
  classical
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx)
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x, (D.outdeg w - 1) at general
  let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
  let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
  have split (A : Finset (Fin N)) :
      (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, remainder w := by
    have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
      by_cases hT : w ∈ T
      · have pos := ht w hT
        simp only [fee, hT, ite_true, remainder]
        omega
      · simp [fee, hT, remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check : A.filter (fun w => w ∈ T) = A ∩ T := by
      ext w
      simp
    congr 1
    simp only [fee, sum_boole, check, Nat.cast_id]
  have limits := sum_le_sum_of_subset (f := remainder) (subset_univ (S.active x))
  have total := split univ
  change S.excess = _ at total
  rw [univ_inter] at total
  rw [split] at general
  omega

instance decidableAdj (v w) : Decidable (S.Adj v w) := by
  unfold Adj
  infer_instance

noncomputable instance decidableBranch (w) : Decidable (S.Branch w) := by
  unfold Branch
  infer_instance

noncomputable def branchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter S.Branch

noncomputable def unbranchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun w => ¬ S.Branch w

def dominates (R : Finset (Fin N)) (v w : Fin N) : Prop :=
  ∀ z ∈ R, S.Adj w z → S.Adj v z

instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
  unfold dominates
  infer_instance

noncomputable def dominated (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  ((S.branchReps R).erase v).filter (S.dominates R v)

noncomputable def unbranchNbrs (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)

noncomputable def branchWires (R : Finset (Fin N)) : Finset (Fin N) :=
  (S.branchReps R).image D.endWire

theorem branch_count_le_excess {R : Finset (Fin N)}
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess := by
  classical
  let T := S.branchWires R
  have same : T.card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid : T.card ≤ ∑ w ∈ T, (D.outdeg w - 1) := by
    rw [card_eq_sum_ones T]
    apply sum_le_sum
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have take : 2 ≤ D.outdeg (D.endWire v) := (mem_filter.mp hv).2
    omega
  rw [←same]
  exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))

theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
    (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card := by
  classical
  have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    have vi : v ∈ D.input := sub ((mem_filter.mp hv).1)
    have sig := S.active_eq.mp (mem_inter.mp hw).1
    have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
    apply mem_image.mpr
    refine ⟨v, ?_,rfl⟩
    by_cases e : v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩, dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
    {v : Fin N} (hv : v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
  have hT : ∀ w ∈ S.branchWires R, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi := S.boundary_le_branch_excess (sub hv) _ hT
  have hc := S.active_branch_card sub (x := v)
  omega

def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
  ∃ p ∈ S.branchReps R, S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v, ¬ S.dominates R p u

noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance

theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      (leaving D.parents (S.active v)).card := by
  classical
  let U := S.unbranchNbrs R v
  let L := leaving D.parents (S.active v)
  have hvI := sub hv
  have parts (u : Fin N) (hu : u ∈ U) : u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨hu,hn⟩ := mem_filter.mp h₁
    exact ⟨hu,hn,h₂⟩
  have found (u : Fin N) (hu : u ∈ U) : ∃ g, D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
  let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
  have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
    simp only [ex, dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub : U.image ex ⊆ L := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have hi := parts u hu
    obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_, z, S.active_eq.mpr on, hz⟩
    intro yes
    exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
  have hsame : (U.image ex).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have hA := parts a ha
    have hB := parts b hb
    apply separate hA.1 hB.1
    have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb
    exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
  by_cases need : S.needsNewExit R v
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩ := need
    have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
    have hg : g ∈ L := by
      apply mem_leaving_iff.mpr
      refine ⟨?_, a, S.active_eq.mpr ona, ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh : g ∉ U.image ex := by
      intro same
      obtain ⟨u,hu,eq⟩ := mem_image.mp same
      have exit : D.AndExit u g := eq ▸ hx u hu
      have m := D.exit_parent exit
      rw [parent_pair_of_card ha hb diff, mem_insert, mem_singleton] at m
      have uh := parts u hu
      rcases m with ea | eb
      · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct := card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh, hsame] at ct
    exact ct
  · have facts := card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts

theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
  have hi := S.branch_exit_requirement sub separate hv
  have hc := S.branch_compact_capacity sub hv
  have eq : (S.branchWires R).card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw [eq] at hc
  exact hi.trans hc

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Finite

abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat

def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit

def members (n w : Nat) : List Nat := (List.range n).filter w.testBit

def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0

def full (n : Nat) : Nat := (1 <<< n)-1

def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0

def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)

def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0

def pays (g z : Graph) (u limit : Nat) : Bool :=
  let n := g.length
  let b := full n ^^^ u
  let bCount := countBits n b
  bCount ≤ limit && (members n b).all fun v =>
    let peers := ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
    let demand := members n (neighborhoods g v &&& u)
    let branchEdge := (members n (neighborhoods g v &&& b)).any (fun w =>
      demand.all (fun j => !possibleDominates g z w j))
    demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers

def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)

def complement (g : Graph) : Graph :=
  g.map (fun mask => full g.length ^^^ mask)

end Group4.Finite
namespace Group4.Finite

theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
  simp [members]

theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
  simp [members, countBits, List.countP_eq_length_filter]

private theorem maskFold_bit (l : List Nat) (i acc : Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, one_shift_test]
    simp [Bool.or_assoc]

theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, maskFold_bit]

private def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc

private def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)

private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance

private theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁ : a = i
  · have eq : (j=b) ↔ endpoints i j (a,b) := by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
  · by_cases h₂ : b = i
    · have eq : (j=a) ↔ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁, if_pos h₂, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
    · have neq : ¬ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]

private theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih, touch_bit, Bool.or_assoc, List.any_cons]

theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g, arcs_fold_bit, endpoints]

end Group4.Finite

namespace Group4.Finite

def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q

def pairConflict (g z : Graph) (p q : Nat) : Bool :=
  arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
    (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)

def conflictMasks (g z : Graph) : Graph :=
  (List.range g.length).map fun p =>
    maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)

def canAdd (g forbidden : Graph) (p chosen : Nat) : Bool :=
  let ns := neighborhoods g p &&& chosen
  (neighborhoods forbidden p &&& chosen) == 0 &&
    (ns == 0 ||
      ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))

def grow (g forbidden : Graph) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)

def passingFast (g z : Graph) (cap : Nat) : List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)

def consume (bits : List Bool) (p chosen : Nat) : Nat :=
  match bits with
  | [] => chosen
  | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)

def validSteps (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
  match bits with
  | [] => True
  | use :: rest =>
    if use then
      canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
    else validSteps g bad rest (p+1) chosen

theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
    (budget : bits.count false ≤ skip)
    (follows : validSteps g bad bits p chosen) :
    consume bits p chosen ∈ grow g bad bits.length p skip chosen := by
  induction bits generalizing p chosen skip with
  | nil => simp [consume, grow]
  | cons x xs ih =>
    cases x
    · have positive : skip ≠ 0 := by simp at budget; omega
      simp only [List.count_cons_self, List.length_cons] at budget ⊢
      simp only [consume, grow, Bool.false_eq_true, ↓reduceIte, if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h : canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
        simpa [validSteps] using follows
      simp only [List.count_cons, Bool.false_eq_true, beq_false, List.length_cons] at budget ⊢
      simp only [consume, grow, ↓reduceIte, if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2

end Group4.Finite

namespace Group4.Finite

theorem and_mask_zero {m : Nat} {l : List Nat}
    (h : ∀ i ∈ l, m.testBit i = false) : m &&& maskOf l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p : i ∈ l
  · simp [p,h i p]
  · simp [p]

theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
    (hq : q ∈ l) (on : m.testBit q = true)
    (unique : ∀ i ∈ l, m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩

theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
    (compatible : ∀ q ∈ selected, (neighborhoods forbidden p).testBit q = false)
    (oneNbr : ∀ q ∈ selected, ∀ r ∈ selected, arc g p q = true → arc g p r = true → q=r)
    (disconnected : ∀ q ∈ selected, arc g p q = true → ∀ r ∈ selected, arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true := by
  have noBad := and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h : ∃ q ∈ selected, arc g p q = true
  · obtain ⟨q,hq,hx⟩ := h
    have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq, Nat.log2_two_pow]
    have qnone := and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero : neighborhoods g p &&& maskOf selected = 0 := by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]

def selectedIndices : Nat → List Bool → List Nat
  | _, [] => []
  | p, b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs

theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]

theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
  simp [maskOf]

theorem mask_append_single (l : List Nat) (p : Nat) : maskOf (l++[p]) = maskOf l ||| (1 <<< p) := by
  rw [maskOf_append,maskOf_singleton]

theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
    consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits) := by
  induction bits generalizing p prior with
  | nil => simp [consume,selectedIndices]
  | cons b tail ih =>
    cases b
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl

theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
    (R : Nat → Prop) (prev : ∀ q ∈ prior, q < p ∧ R q)
    (future : ∀ q ∈ selectedIndices p bits, R q)
    (can : ∀ r, R r → ∀ known : List Nat, (∀ q ∈ known, q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior) := by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩ := prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp : R p := future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩ := prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])

theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
    (R : Nat → Prop) (budget : bits.count false ≤ cap)
    (future : ∀ q ∈ selectedIndices 0 bits, R q)
    (can : ∀ p, R p → ∀ prior : List Nat, (∀ q ∈ prior, q < p ∧ R q) →
      canAdd g bad p (maskOf prior) = true) :
    maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
  have steps := valid_selected_steps g bad bits 0 [] R (by simp) future can
  have yes := grow_complete g bad bits 0 (maskOf []) cap budget steps
  rw [consume_selected] at yes
  simpa [maskOf] using yes

theorem selectedIndices_filter (p count : Nat) (f : Nat → Bool) :
    selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f := by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.filter_cons]
    by_cases h : f p = true <;> simp [selectedIndices,h,ih]

theorem branch_count_false (n u : Nat) :
    ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u) := by
  simp only [List.count_eq_countP,List.countP_map,countBits]
  apply List.countP_congr
  intro j hj
  have lt := List.mem_range.mp hj
  have fullBit : (full n).testBit j = true := by simp [full,Nat.shiftLeft_eq,lt]
  rw [Nat.testBit_xor,fullBit,Bool.true_xor]
  change (u.testBit j == false) = true ↔ (!u.testBit j) = true
  cases u.testBit j <;> decide

theorem maskOf_members {n u : Nat} (outside : ∀ i, n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih : i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction

theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
    (outside : ∀ i, g.length ≤ i → u.testBit i = false)
    (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
    (can : ∀ p, p < g.length → u.testBit p = true →
      ∀ known : List Nat, (∀ q ∈ known, q < p ∧ q < g.length ∧ u.testBit q = true) →
        canAdd g (conflictMasks g z) p (maskOf known) = true)
    (payment : pays g z u cap = true) :
    u ∈ passingFast g z cap := by
  let n := g.length
  let bs := (List.range n).map u.testBit
  have hselected : selectedIndices 0 bs = members n u := by
    simp only [bs,members,List.range_eq_range']
    exact selectedIndices_filter 0 n u.testBit
  have hfuel : bs.count false ≤ cap := by
    exact (branch_count_false n u).trans_le budget
  have selection : ∀ q ∈ selectedIndices 0 bs, q<n ∧ u.testBit q = true := by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h := grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length : bs.length = g.length := by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩

end Group4.Finite

namespace Group4.Finite

theorem pairConflict_false {g z : Graph} {p q : Nat}
    (rowBound : ∀ j, g.length ≤ j → arc g q j = false)
    (compatible : arc g p q = true →
      ∀ a b, a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false := by
  by_cases hit : arc g p q = true
  · have all :
        (members g.length (neighborhoods g p)).all
          (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨hr,onA⟩ := members_mem.mp ha
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
      by_cases hb : b < g.length
      · by_cases onB : arc g q b = true
        · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
          have bne : b ≠ a := fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off, bne]
        · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
          simp [no]
      · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no := Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]

theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
    (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]

end Group4.Finite

namespace Group4.Finite

theorem possibleDominates_relax {g z G Z : Graph}
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {v r : Nat} (strong : possibleDominates G Z v r = true) :
    possibleDominates g z v r = true := by
  have final : neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bad
  have L := keptTrue r bit left
  unfold arc at L
  have R : ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true := by
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
  rw [← Nat.testBit_or, ← Nat.testBit_and, final, Nat.zero_testBit] at truth
  contradiction

theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
  let n := G.length
  let b := full n ^^^ u
  let bCount := countBits n b
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
  refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
  intro v vb
  have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
  let d := members n (neighborhoods g v &&& u)
  let D := members n (neighborhoods G v &&& u)
  let p := (members n (b &&& others n v)).filter (possibleDominates g z v)
  let P := (members n (b &&& others n v)).filter (possibleDominates G Z v)
  let extra (g z : Graph) (l : List Nat) :=
    (members n (neighborhoods g v &&& b)).any fun w =>
      l.all fun j => !possibleDominates g z w j
  have adjSubset (mask : Nat) :
      members n (neighborhoods g v &&& mask) ⊆
        members n (neighborhoods G v &&& mask) := by
    intro a ha
    rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds : d ⊆ D := adjSubset u
  have nd : d.Nodup := members_nodup _ _
  have bigNodup : D.Nodup := members_nodup _ _
  have pNodup : P.Nodup := (members_nodup _ _).filter _
  have peer_included : P ⊆ p := by
    intro a ha
    obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
  have peer_count := pNodup.length_le_of_subset peer_included
  have deg_count := nd.length_le_of_subset ds
  have strictCount :
      d.length + (if extra g z d then 1 else 0) ≤
        D.length + (if extra G Z D then 1 else 0) := by
    by_cases eq : d.length = D.length
    · have memEq : ∀ a ∈ D, a ∈ d := by
        have inc : d.toFinset ⊆ D.toFinset := fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card : D.toFinset.card ≤ d.toFinset.card := by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF := Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset, eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh : extra g z d = true
      · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
        have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no := List.all_eq_true.mp yes j (memEq j hj)
          cases e : possibleDominates G Z w j
          · rfl
          · have := possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt : d.length < D.length := by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega

end Group4.Finite

namespace Group4.Fanout

open Finset OrderedCircuit
open Group4.Finite

structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
  classWire : Fin n → Fin N
  classWire_raw : ∀ q, classWire q ∈ D.input
  classWire_end_injective : Function.Injective (D.endWire ∘ classWire)

namespace Numbered

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)

set_option maxHeartbeats 1500000 in
abbrev Class (_K : Numbered S n) := Fin n

set_option maxHeartbeats 1500000 in
noncomputable def classBank : Finset (Fin N) := Finset.univ.image K.classWire

set_option maxHeartbeats 1500000 in
theorem classBank_subset : K.classBank ⊆ D.input := by
  intro w hw
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact K.classWire_raw q

set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w : Fin N} (hv : v ∈ K.classBank) (hw : w ∈ K.classBank)
    (eq : D.endWire v = D.endWire w) : v = w := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact congrArg K.classWire (K.classWire_end_injective eq)

set_option maxHeartbeats 1500000 in
abbrev classAdj (v w : K.Class) : Prop :=
  S.Adj (K.classWire v) (K.classWire w)

set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v : K.Class) : List Nat :=
  ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val

set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w : K.Class) : w.val ∈ K.neighbors v ↔ K.classAdj v w := by
  unfold neighbors
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h := List.mem_filter.mp hc
    exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
  List.ofFn fun v : K.Class => maskOf (K.neighbors v)

set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
  simp [actualGraph]

set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph, List.getElem_ofFn, maskOf_bit, decide_eq_true_eq]
  exact K.neighbor_mem v w

set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
  ⟨S.adj_symm,S.adj_symm⟩

set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
  S.not_loop (K.classWire_raw v)

set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
  maskOf (((List.finRange n).filter
    fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)

set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
    K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
  simp only [unbranchMask, maskOf_bit, decide_eq_true_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
  fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)

set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec : ∀ v : K.Class, mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card := by
  let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
  let integers := members n mask
  have equalFirst : integers.toFinset = chosen.image Fin.val := by
    ext w
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩ := members_mem.mp hw
      let v : Fin n := ⟨w,hi⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
    ext w
    change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
  calc
    countBits n mask = integers.length := (members_count _ _).symm
    _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
    _ = (chosen.image Fin.val).card := by rw [equalFirst]
    _ = chosen.card := card_image_of_injective _ Fin.val_injective
    _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
    _ = (K.classBank.filter pred).card := by rw [equalLast]

set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
    ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
      S.Branch (K.classWire v) := by
  have hi : (full n).testBit v.val = true := by
    simp [full, Nat.shiftLeft_eq, v.isLt]
  rw [Nat.testBit_xor, hi, Bool.true_xor]
  calc
    _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
      cases K.unbranchMask.testBit v.val <;> decide
    _ ↔ _ := by simp [K.unbranch_mask_bit]

set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
    countBits n
        (full n ^^^ K.unbranchMask) =
      (S.branchReps K.classBank).card :=
  K.count_class_predicate _ S.Branch K.branch_mask_bit

set_option maxHeartbeats 1500000 in
private theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
  simp [full,Nat.shiftLeft_eq,h]

set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
    (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
  have hv : v.val < K.actualGraph.length := by rw [K.graph_length]; exact v.isLt
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
  simp only [complement,List.getElem_map]
  rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
  have hx := K.graph_bit v w
  unfold neighborhoods at hx
  rw [List.getD_eq_getElem _ _ hv] at hx
  cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
  · exact hx
  · simp [hx]

set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n ≤ w) :
    (neighborhoods K.actualGraph v.val).testBit w = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
  intro hit
  obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
  have lt := w'.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem actual_possible_iff (v r : K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r) := by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    have yes := (K.graph_bit r w).mpr hrq
    have bad := congrArg (fun x : Nat => x.testBit w.val) e
    rw [Nat.testBit_and, Nat.testBit_or, yes, Bool.true_and, Nat.zero_testBit] at bad
    have off := (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope : w < n
    · let q : K.Class := ⟨w,inScope⟩
      by_cases hit : K.classAdj r q
      · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
        have neq : w ≠ v.val := by
          intro e
          have E : q = v := Fin.ext e
          rw [E] at h
          exact K.not_class_loop v h
        simp [no,neq]
      · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
        simp [off]
    · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]

set_option maxHeartbeats 1500000 in
private theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
    {n : Nat} (scope : ∀ w ∈ l, w<n) : countBits n (maskOf l) = l.length := by
  let p := members n (maskOf l)
  have eq : ∀ w, w ∈ p ↔ w ∈ l := by
    intro w
    change w ∈ members n (maskOf l) ↔ w ∈ l
    rw [members_mem,maskOf_bit,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
  have np : p.Nodup := (List.nodup_range (n := n)).filter _
  have len : p.length = l.length := Nat.le_antisymm
    (np.length_le_of_subset fun w h => (eq w).mp h)
    (nodup.length_le_of_subset fun w h => (eq w).mpr h)
  exact (members_count n (maskOf l)).symm.trans len

set_option maxHeartbeats 1500000 in
private theorem demand_count (v : K.Class) :
    (members n
      (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
      (S.unbranchNbrs K.classBank (K.classWire v)).card := by
  rw [members_count]
  have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
    (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
      rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
  rw [e]
  simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]

set_option maxHeartbeats 1500000 in
private theorem other_bit (v w : K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v := by
  have hi := full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h : w = v
  · simp [h]
  · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h,h']

set_option maxHeartbeats 1500000 in
private theorem peer_count (v : K.Class) (b : Nat)
    (branch : ∀ w : K.Class, b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card := by
  let list := (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
  have scope : ∀ w ∈ list, w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
  have count := count_of_nodup list nd scope
  have matchesBit (w : K.Class) : (maskOf list).testBit w.val = true ↔
      (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
      S.dominates K.classBank (K.classWire v) (K.classWire w) := by
    rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
    have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
      ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
    rw [one]
    exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
  change list.length = _
  rw [←count,K.count_class_predicate _ (fun w =>
    (S.Branch w ∧ w ≠ K.classWire v) ∧ S.dominates K.classBank (K.classWire v) w) matchesBit]
  congr 1
  ext w
  simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
    fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩

set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess ≤ cap) :
    pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true := by
  classical
  let b := full n ^^^ K.unbranchMask
  have bcount : countBits n b = (S.branchReps K.classBank).card := K.count_branch_mask
  have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch := S.branch_count_le_excess K.classBank_end_unique
  simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
  intro index hi
  let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
  let demand := members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  let peers := ((members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
  let extra := (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
    demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
  apply decide_eq_true
  change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
  have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
  have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
    obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex
    obtain ⟨hj',hit⟩ := members_mem.mp hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    let w : K.Class := ⟨j,hj'⟩
    refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
      (K.graph_bit v w).mp hit.1,?_⟩
    intro u hu dom
    obtain ⟨hu,huAdj⟩ := mem_filter.mp hu
    obtain ⟨hu,huBranch⟩ := mem_filter.mp hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    have amem : a.val ∈ demand := by
      apply members_mem.mpr
      refine ⟨a.isLt,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
    have fail := List.all_eq_true.mp yes a.val amem
    have success := (K.actual_possible_iff w a).mpr dom
    change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
    simp [success] at fail
  have extra_le : (if extra then (1 : Nat) else 0) ≤
      (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
    by_cases h : extra = true
    · simp [h,extra_necessary h]
    · simp [h]
  have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
    K.peer_count v b K.branch_mask_bit
  rw [bcount,K.demand_count v,peerEq]
  omega

set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n ≤ i) :
    K.unbranchMask.testBit i = false := by
  unfold unbranchMask
  rw [maskOf_bit,decide_eq_false_iff_not]
  intro h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  have lt := v.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_unique {v w r : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r))
    (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) {a b : K.Class}
    (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb

set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
    (outside : ∀ (v : K.Class) j, g.length ≤ j → arc g v.val j = false)
    (on : ∀ v w : K.Class, arc g v.val w.val = true → K.classAdj v w)
    (off : ∀ v w : K.Class, arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
    K.unbranchMask ∈ passingFast g z cap := by
  apply passingFast_of_cap _ _ _ payment
  · intro i h
    rw [width] at h
    exact K.unbranch_outside i h
  · rw [width,K.count_branch_mask]
    exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
  · intro p hp useP selected prior
    let v : K.Class := ⟨p,width ▸ hp⟩
    have vUn := (K.unbranch_mask_bit v).mp useP
    have idx (q : Nat) (hq : q ∈ selected) : q < n :=
      width ▸ (prior q hq).2.1
    let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
    have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
      (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
    have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
        (bUn : ¬ S.Branch (K.classWire b)) : pairConflict g z a.val b.val = false := by
      apply pairConflict_false (outside b)
      intro hab i j hi hj hai hbj
      let x : K.Class := ⟨i,width ▸ hi⟩
      let y : K.Class := ⟨j,width ▸ hj⟩
      have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
      refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
      intro eq
      have coincide : y = x := Fin.ext eq.symm
      rw [coincide] at hxy
      exact K.not_class_loop x hxy
    apply canAdd_of_relation
    · intro q hq
      exact conflict_mask_bit_false hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr
      intro hqr
      have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
        ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
      have earlier := (prior r hr).1
      omega

set_option maxHeartbeats 1500000 in
theorem actual_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.unbranchMask ∈ passingFast K.actualGraph (complement K.actualGraph) cap := by
  apply K.passing_of_arcs K.graph_length _ _ _ bound (K.actual_pays bound)
  · intro v j hj
    rw [K.graph_length] at hj
    exact K.graph_off_scope v j hj
  · intro v w h
    exact (K.graph_bit v w).mp h
  · intro v w h
    exact (K.complement_graph_bit v w).mp h

end Numbered

end Group4.Fanout

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
  D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
    ∀ other ∈ D.parents gate, other ≠ parent → D.value {vertex} other = false

theorem side_unique {g v a b : Fin N} (ha : S.OnSide g v a) (hb : S.OnSide g v b) : a = b := by
  by_contra ne
  have notB := ha.2.2.2 b hb.2.1 (Ne.symm ne)
  exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)

private theorem side_of_parents {g v a b : Fin N} (hg : D.isOr g = false)
    (ha : a ∈ D.parents g) (hb : b ∈ D.parents g) (neq : a ≠ b)
    (yes : D.value {v} a = true) (no : D.value {v} b = false) :
    S.OnSide g v a := by
  refine ⟨hg,ha,yes,?_⟩
  intro w hw hn
  rw [parent_pair_of_card ha hb neq, mem_insert, mem_singleton] at hw
  exact (hw.resolve_left hn) ▸ no

theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
    ∃ g a b, a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b := by
  obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩ := S.first_meet hv hw h
  exact ⟨g,a,b,ne,S.side_of_parents op ha hb ne vA vB,
    S.side_of_parents op hb ha ne.symm wB wA⟩

theorem pin_occupies_side {u g : Fin N} (hu : u ∈ D.input) (exit : D.AndExit u g) :
    S.OnSide g u (D.endWire u) := by
  refine ⟨exit.2,D.exit_parent exit,S.own_end hu,?_⟩
  intro w hw hne
  apply Bool.eq_false_iff.mpr
  intro yes
  exact D.no_path_to_partner exit hw hne ((D.unbranch_singleton hu exit w).mp yes)

theorem pin_neighbors_cross {u v g : Fin N} (hu : u ∈ D.input) (hv : v ∈ D.input)
    (edge : S.Adj u v) (exit : D.AndExit u g) :
    ∃ parent, parent ≠ D.endWire u ∧ S.OnSide g v parent := by
  obtain ⟨z,hz,ne⟩ := D.other_parent exit
  have zero : D.value {v} (D.endWire u) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (S.support_not_adj hu hv yes) edge
  exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
    (S.exit_guard hu hv edge exit hz ne) zero⟩

theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
    (h : S.OnSide g v (D.endWire u)) :
    ∀ w, S.Adj u w → S.Adj v w := S.support_dominates hu h.2.2.1

theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
    g ∈ leaving D.parents (S.active v) := by
  rcases side with ⟨op,ha,active,other⟩
  have gi : g ∉ D.input := by
    intro gi
    simp [D.inputParents _ gi] at ha
  have ne : ∃ b ∈ D.parents g, b ≠ a := by
    have card := D.parentsCard _ gi
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
      rw [card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩ := ne
  have off : g ∉ S.active v := by
    intro live
    have yes := S.active_eq.mp live
    rw [D.gateValue _ _ gi, if_neg (by simp [op]), decide_eq_true_eq] at yes
    exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only [leaving, mem_filter, mem_univ, true_and]
  exact ⟨off,a,S.active_eq.mpr active,ha⟩

theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
    (eachBranch : ∀ w ∈ branch, 2 ≤ D.outdeg w) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ parent, S.OnSide g v parent) :
    gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
  apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
  apply card_le_card
  intro g hg
  obtain ⟨p,hp⟩ := counted g hg
  exact S.onSide_boundary hp

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.CutCheck

structure Cut where
  posA : Nat
  posB : Nat
  negA : Nat
  negB : Nat
  pinA : Nat
  pinB : Nat
deriving DecidableEq

def flip (c : Cut) : Cut :=
  ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩

def aligned (v : Nat) (c : Cut) : Cut :=
  if c.posA.testBit v then c else flip c

def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v

def merge (a b : Cut) : Option Cut :=
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
  then none else some r

def selectEach {α : Type} : List α → List (α × List α)
  | [] => []
  | h :: t => (h,t) :: (selectEach t).map fun (x, rest) => (x,h :: rest)

def selectPairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (selectEach rest).map (fun (b, others) => (a,b,others)) ++
    (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))

def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
  let used := cuts.filter (touches v)
  let other := cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)

def excessAt (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
  ((cuts.filter (touches v)).length - cap.getD v 0)

def maxVertex (cap : List Nat) (cuts : List Cut) : Nat :=
  (List.range cap.length).foldl (fun best u =>
    if excessAt cap cuts best < excessAt cap cuts u then u else best) 0

def rejects (cap : List Nat) : Nat → List Cut → Bool
  | 0, _ => false
  | steps + 1, cuts =>
    let v := maxVertex cap cuts
    if excessAt cap cuts v == 0 then false
    else (next v cuts).all (rejects cap steps)

theorem selectEach_complete {α : Type} (prior after : List α) (chosen : α) :
    (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after) := by
  induction prior with
  | nil => simp [selectEach]
  | cons a rest ih =>
    rw [List.cons_append, List.cons_append, selectEach]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩

theorem selectPairs_complete {α : Type} (prior between after : List α) (a b : α) :
    (a,b,prior ++ between ++ after) ∈
      selectPairs (prior ++ a :: (between ++ b :: after)) := by
  induction prior with
  | nil =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(b,between ++ after),selectEach_complete between after b,rfl⟩
  | cons x rest ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, selectPairs]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩

theorem rejects_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {cuts v}, P cuts → 0 < excessAt cap cuts v → ∃ child ∈ next v cuts, P child)
    {fuel : Nat} {cuts : List Cut} (rejection : rejects cap fuel cuts = true) : ¬ P cuts := by
  induction fuel generalizing cuts with
  | zero => simp [rejects] at rejection
  | succ fuel ih =>
    intro possible
    let vertex := maxVertex cap cuts
    by_cases exhausted : excessAt cap cuts vertex = 0
    · simp [rejects,vertex,exhausted] at rejection
    · have ready : 0 < excessAt cap cuts vertex := Nat.pos_of_ne_zero exhausted
      obtain ⟨child,inChild,good⟩ := cover possible ready
      have children : (next vertex cuts).all (rejects cap fuel) = true := by
        simpa [rejects,vertex,exhausted] using rejection
      exact ih (List.all_eq_true.mp children child inChild) good

end Group4.CutCheck

namespace Group4.CutCheck

def key (c : Cut) : Nat × Nat × Nat × Nat := (c.posA,c.posB,c.negA,c.negB)

def noLater (a b : Cut) : Bool :=
  if a.posA ≠ b.posA then decide (a.posA < b.posA)
  else if a.posB ≠ b.posB then decide (a.posB < b.posB)
  else if a.negA ≠ b.negA then decide (a.negA < b.negA)
  else decide (a.negB ≤ b.negB)

def insert (x : Cut) : List Cut → List Cut
  | [] => [x]
  | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys

def canonical (cuts : List Cut) : List Cut :=
  cuts.foldr (fun c rest => let d := flip c; insert (if noLater c d then c else d) rest) []

def walkChildren (step : List Cut → List Nat → Option (List Nat)) :
    List (List Cut) → List Nat → Option (List Nat)
  | [], history => some history
  | current :: rest, history => (step current history).bind (walkChildren step rest)

def check (cap : List Nat) : Nat → List Cut → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, board, v :: history =>
    if excessAt cap board v == 0 then none
    else walkChildren (check cap fuel) ((next v board).map canonical) history

private theorem anyChecked {step : List Cut → List Nat → Option (List Nat)}
    {all : List (List Cut)} {input output : List Nat}
    (checked : walkChildren step all input = some output) {want : List Cut} (hw : want ∈ all) :
    ∃ before after, step want before = some after := by
  induction all generalizing input with
  | nil => cases hw
  | cons top rest ih =>
    simp only [walkChildren] at checked
    cases hs : step top input with
    | none => simp [hs] at checked
    | some mid =>
      rw [hs] at checked
      rcases List.mem_cons.mp hw with same | tail
      · subst want
        exact ⟨input,mid,hs⟩
      · exact ih checked tail

theorem check_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {board v}, P board → 0 < excessAt cap board v →
      ∃ child ∈ next v board, P (canonical child))
    {fuel : Nat} {board : List Cut} {trace remainder : List Nat}
    (checked : check cap fuel board trace = some remainder) : ¬ P board := by
  induction fuel generalizing board trace remainder with
  | zero => simp [check] at checked
  | succ fuel ih =>
    intro possible
    cases trace with
    | nil => simp [check] at checked
    | cons vertex past =>
      by_cases empty : excessAt cap board vertex = 0
      · simp [check,empty] at checked
      · have over : 0 < excessAt cap board vertex := Nat.pos_of_ne_zero empty
        obtain ⟨child,mem,yes⟩ := cover possible over
        have ok : walkChildren (check cap fuel) ((next vertex board).map canonical) past = some remainder := by
          simpa [check,empty] using checked
        obtain ⟨front,back,run⟩ := anyChecked ok (List.mem_map_of_mem mem)
        exact ih run yes

end Group4.CutCheck

namespace Group4.CutCheck

structure Model (cap : List Nat) where
  side : Nat → Nat → Bool → Bool
  opposite : ∀ gate v, side gate v false = true → side gate v true = false
  capacity : ∀ (v : Nat) (gates : List Nat), gates.Nodup →
    (∀ g ∈ gates, ∃ b, side g v b = true) → gates.length ≤ cap.getD v 0

structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
  left : ∀ v, c.posA.testBit v = true → M.side g v o = true
  right : ∀ v, c.posB.testBit v = true → M.side g v (!o) = true
  forbidsLeft : ∀ v, c.negA.testBit v = true → M.side g v o = false
  forbidsRight : ∀ v, c.negB.testBit v = true → M.side g v (!o) = false

def Bare (c : Cut) : Prop := c.pinA = 0 ∧ c.pinB = 0

def Feasible {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∀ c ∈ board, Bare c ∧ ∃ code : Nat × Bool, Paints M c code.1 code.2

private theorem noDouble {cap : List Nat} (M : Model cap)
    {g v : Nat} {o : Bool} (a : M.side g v o = true)
    (b : M.side g v (!o) = true) : False := by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)

private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) : Paints M (flip c) g (!o) := by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [flip] using h.left
  · simpa [flip] using h.forbidsLeft

private theorem paintedAlign {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
    ∃ color : Bool, Paints M (aligned v c) g color ∧ M.side g v color = true := by
  rw [touches, Nat.testBit_or, Bool.or_eq_true] at touch
  by_cases yes : c.posA.testBit v = true
  · exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
  · have other := touch.resolve_left yes
    exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩

private theorem bareAlign {c : Cut} (base : Bare c) (v : Nat) : Bare (aligned v c) := by
  rcases base with ⟨a,b⟩
  by_cases has : c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
  have cross : r.posA &&& r.posB = 0 := noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA : r.posA &&& r.negA = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB : r.posB &&& r.negB = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem insert_mem {x a : Cut} {board : List Cut}
    (h : x ∈ insert a board) : x = a ∨ x ∈ board := by
  induction board with
  | nil => simpa [insert] using h
  | cons y ys ih =>
    unfold insert at h
    split at h
    · exact List.mem_cons.mp h
    · rcases List.mem_cons.mp h with same | later
      · exact Or.inr (same ▸ List.mem_cons_self)
      · rcases ih later with head | rest
        · exact Or.inl head
        · exact Or.inr (List.mem_cons_of_mem _ rest)

theorem feasible_canonical {cap : List Nat} {M : Model cap} {board : List Cut}
    (h : Feasible M board) : Feasible M (canonical board) := by
  induction board with
  | nil => intro x hx; cases hx
  | cons a list ih =>
    have tail : Feasible M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
      rw [new]
      by_cases earlier : noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier, ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
    · exact ih tail c old

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha : f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
      obtain ⟨mid,post,form⟩ := List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest : ¬List.Nodup (old.map f) := by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩

theorem stepCovers {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
    (possible : Feasible M board) (over : 0 < excessAt cap board v) :
    ∃ child ∈ next v board, Feasible M child := by
  classical
  let used := board.filter (touches v)
  let code (c : Cut) : Nat × Bool :=
    if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
  have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    have chosen := Classical.choose_spec (possible c hc).2
    simpa [code,hc] using chosen
  have isOn (c : Cut) (hc : c ∈ used) : ∃ o, M.side (code c).1 v o = true := by
    have test := List.mem_filter.mp hc
    obtain ⟨color,_,positive⟩ := paintedAlign (paint c test.1) test.2
    exact ⟨color,positive⟩
  let batch := used.map (fun c => (code c).1)
  have duplicate : ¬batch.Nodup := by
    intro no
    have less := M.capacity v batch no (by
      intro g hg
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
      exact isOn c hc)
    have hf : batch.length = used.length := by simp [batch]
    change 0 < used.length - cap.getD v 0 at over
    omega
  obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision (fun c => (code c).1) used duplicate
  have ha : a ∈ used := by simp [shape]
  have hb : b ∈ used := by simp [shape]
  have aTest := List.mem_filter.mp ha
  have bTest := List.mem_filter.mp hb
  obtain ⟨oa,pa,ta⟩ := paintedAlign (paint a aTest.1) aTest.2
  obtain ⟨ob,pb,tb⟩ := paintedAlign (paint b bTest.1) bTest.2
  rw [← same] at pb tb
  have color : oa = ob := by
    cases oa <;> cases ob
    · rfl
    · exact False.elim (noDouble M (o := false) ta tb)
    · exact False.elim (noDouble M (o := true) ta tb)
    · rfl
  rw [← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
    (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
  let other := board.filter (fun c => !touches v c)
  let tail := pre ++ mid ++ post
  refine ⟨out :: (tail ++ other),?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(a,b,tail),?_,?_⟩
    · change (a,b,tail) ∈ selectPairs used
      rw [shape]
      exact selectPairs_complete pre mid post a b
    · change ((merge (aligned v a) (aligned v b)).map (fun c => c :: (tail ++ other))) =
        some (out :: (tail ++ other))
      rw [existsMerge]
      rfl
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
    · apply possible
      rcases List.mem_append.mp rest with before | elsewhere
      · have enters : c ∈ used := by
          change c ∈ (pre ++ mid) ++ post at before
          rw [shape]
          rcases List.mem_append.mp before with earlier | later
          · rcases List.mem_append.mp earlier with first | middle
            · exact List.mem_append_left _ first
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
        exact (List.mem_filter.mp enters).1
      · exact (List.mem_filter.mp elsewhere).1

theorem model_excluded {cap : List Nat} {fuel : Nat} {board : List Cut} {recipe : List Nat}
    (checked : check cap fuel board recipe = some []) (M : Model cap) : ¬Feasible M board := by
  apply check_sound (P := Feasible M) ?_ checked
  intro board v possible over
  obtain ⟨child,listed,good⟩ := stepCovers M possible over
  exact ⟨child,listed,feasible_canonical good⟩

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

def rootMask (n : Nat) (p : Nat → Bool) : Nat :=
  maskOf ((List.range n).filter p)

theorem rootMask_bit {n v : Nat} {p : Nat → Bool} :
    (rootMask n p).testBit v = true ↔ v < n ∧ p v = true := by
  simp [rootMask, maskOf_bit]

def rootEdge (graph : Graph) (a b : Nat) : Bool :=
  (neighborhoods graph a).testBit b

def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))

def pairCut (a b : Nat) : Cut := ⟨1 <<< a, 1 <<< b, 0, 0, 0, 0⟩

def knownZero (zeros : Graph) (a b : Nat) : Bool :=
  (a == b) || rootEdge zeros a b

def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)

def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
  ⟨1 <<< a, rootMask n (rootEdge graph a), rootMask n (pinBlocked n graph zeros u a), 0, 0, 0⟩

def rootCuts (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph zeros u a) else none)

theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
    (member : c ∈ rootCuts n graph zeros u) :
    (∃ a b : Fin n, branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a : Fin n, u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val) := by
  rcases List.mem_append.mp member with edge | pin
  · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
    have aLt : a < n := List.mem_range.mp ha
    have bLt : b < n := List.mem_range.mp hb
    by_cases h : branchPair graph u a b = true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
  · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
    have aLt : a < n := List.mem_range.mp ha
    by_cases h : u.testBit a = true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found

def rootBranchCount (n u : Nat) : Nat :=
  (List.range n).countP (fun w => !u.testBit w)

def rootEligible (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
  !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || !knownZero zeros v z)

def rootCap (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
  if u.testBit v then 1 else
    1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph zeros u v)

def rootCaps (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
  (List.range n).map (rootCap n maxExcess graph zeros u)

theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
    (rootCaps n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v := by
  rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
  simp [rootCaps]

private theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k : p j.val = true := (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
  calc
    (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card := by rw [eq]
    _ = indices.card := card_image_of_injective _ Fin.val_injective

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

noncomputable def wireColor (D : OrderedCircuit N) (g p : Fin N) : Bool := by
  classical
  exact decide (∃ a ∈ D.parents g, a < p)

theorem wireColor_other {g p q : Fin N} (hp : p ∈ D.parents g)
    (hq : q ∈ D.parents g) (ne : p ≠ q) : wireColor D g q = !wireColor D g p := by
  classical
  unfold wireColor
  rw [parent_pair_of_card hp hq ne]
  by_cases less : p < q
  · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
    simp [less,notLess]
  · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp [less,reverse]

noncomputable def actualSide (rep : Fin n → Fin N) (g v : Nat) (b : Bool) : Bool := by
  classical
  exact if hg : g < N then
    if hv : v < n then
      decide (∃ p, S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
    else false
  else false

theorem actualSide_iff (rep : Fin n → Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
    actualSide S rep g.val v.val b = true ↔
      ∃ p, S.OnSide g (rep v) p ∧ wireColor D g p = b := by
  simp [actualSide,g.isLt,v.isLt]

theorem actualSide_bounds (rep : Fin n → Fin N) {g v : Nat} {b : Bool}
    (h : actualSide S rep g v b = true) : g < N ∧ v < n := by
  by_cases gOk : g < N
  · by_cases vOk : v < n
    · exact ⟨gOk,vOk⟩
    · simp [actualSide,gOk,vOk] at h
  · simp [actualSide,gOk] at h

theorem actualSide_opposite (rep : Fin n → Fin N) (g v : Nat)
    (h : actualSide S rep g v false = true) : actualSide S rep g v true = false := by
  obtain ⟨gOk,vOk⟩ := actualSide_bounds S rep h
  let g' : Fin N := ⟨g,gOk⟩
  let v' : Fin n := ⟨v,vOk⟩
  obtain ⟨a,sideA,colorA⟩ := (actualSide_iff S rep g' v' false).mp h
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨b,sideB,colorB⟩ := (actualSide_iff S rep g' v' true).mp both
  have e := S.side_unique sideA sideB
  rw [← e,colorA] at colorB
  contradiction

theorem unbranch_onSide_gate {v ex g p : Fin N} (vi : v ∈ D.input)
    (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
  have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
  rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
  · rw [last] at on
    exact D.unique_user exit.1 on.2.1
  · have eq := D.unique_user hnext.1 on.2.1
    have op := on.1
    rw [eq,hnext.2] at op
    contradiction

theorem root_capacity (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0 := by
  classical
  rw [rootCaps_get _ _ _ _ v.isLt]
  by_cases noFork : u.testBit v.val = true
  · obtain ⟨w,adj⟩ := neighbors v
    obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
    have sub : gates ⊆ {ex} := by
      intro g hg
      obtain ⟨p,hp⟩ := counted g hg
      exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
    have count := card_le_card sub
    simpa [rootCap,noFork] using count
  · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
    let terminal (w : Fin n) := D.endWire (rep w)
    let branch := forked.image terminal
    have cardBranch : branch.card = rootBranchCount n u := by
      rw [card_image_of_injective forked separate]
      exact (count_range_mask n (fun w => !u.testBit w)).symm
    have each : ∀ w ∈ branch, 2 ≤ D.outdeg w := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have off : !u.testBit j.val = true := (mem_filter.mp hj).2
      have warm : S.Branch (rep j) := by
        by_contra no
        rw [(unbranchSpec j).mpr no] at off
        contradiction
      exact warm
    let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
    have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      have sig := S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
          (!knownZero zeros v.val z.val) = true := by
        cases off : knownZero zeros v.val z.val
        · rfl
        exfalso
        have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2, List.all_eq_true.mpr ?_⟩
        intro z hz
        let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
        by_cases alt : rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩, rfl⟩
    have sigCount : (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph zeros u v.val) := by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((count_range_mask n (rootEligible n graph zeros u v.val)).symm.le))
    have spend := S.cut_budget (input v) branch each gates counted
    have extra : S.excess - branch.card ≤ maxExcess - rootBranchCount n u := by
      rw [cardBranch]
      exact Nat.sub_le_sub_right excessBound _
    simp only [rootCap,noFork,Bool.false_eq_true,ite_false]
    omega

end Actual

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem actualSide_capacity (rep : Fin n → Fin N) (cap : List Nat)
    (bound : ∀ v : Fin n, ∀ gates : Finset (Fin N),
      (∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
    (v : Nat) (gates : List Nat) (unique : gates.Nodup)
    (hit : ∀ g ∈ gates, ∃ b, actualSide S rep g v b = true) :
    gates.length ≤ cap.getD v 0 := by
  classical
  by_cases vOk : v < n
  · let j : Fin n := ⟨v,vOk⟩
    have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
      obtain ⟨b,hb⟩ := hit g hg
      exact (actualSide_bounds S rep hb).1
    let actual := (univ : Finset (Fin N)).filter fun g => g.val ∈ gates
    have mapEq : actual.image Fin.val = gates.toFinset := by
      ext k
      rw [mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (mem_filter.mp hg).2
      · intro hk
        let g : Fin N := ⟨k,bounded k hk⟩
        exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have count : actual.card = gates.length := by
      rw [← List.toFinset_card_of_nodup unique, ← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used := bound j actual (by
      intro g hg
      obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
      obtain ⟨p,on,_⟩ := (actualSide_iff S rep g j b).mp ok
      exact ⟨p,on⟩)
    simpa [count,j] using used
  · cases gates with
    | nil => exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩ := hit g List.mem_cons_self
      exact (vOk (actualSide_bounds S rep ok).2).elim

noncomputable def numberedRootModel (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph zeros u) where
  side := actualSide S rep
  opposite := actualSide_opposite S rep
  capacity := actualSide_capacity S rep _
    (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [one_shift_test] at h
  exact of_decide_eq_true h

theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
      excessBound) (rootCuts n graph zeros u) := by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on : rootEdge graph a.val b.val = true := by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same : v = b.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp [pairCut] at absent
    · intro v absent
      simp [pairCut] at absent
  · obtain ⟨w,adj⟩ := neighbors a
    obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
    let endParent := D.endWire (rep a)
    have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
        (edgeSpec a b neighbor) exit
      exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
    · intro v vbit
      obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      apply Bool.eq_false_iff.mpr
      intro pos
      obtain ⟨p,active,color⟩ := (actualSide_iff S rep g b (wireColor D g endParent)).mp pos
      have equality : p = endParent := by
        by_contra nonsame
        have reverse : endParent ≠ p := fun same => nonsame same.symm
        have oth := wireColor_other own.2.1 active.2.1 reverse
        have impossible : wireColor D g endParent = !wireColor D g endParent :=
          color.symm.trans oth
        cases eval : wireColor D g endParent <;> simp [eval] at impossible
      have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
        rw [equality] at active
        exact active
      unfold pinBlocked at forbidden
      rw [Bool.or_eq_true] at forbidden
      rcases forbidden with alt | alt
      · rw [Bool.and_eq_true] at alt
        have noBranch : u.testBit b.val = true := alt.1
        have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
        obtain ⟨w',adj'⟩ := neighbors b
        obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
        have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
        have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
        exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
        let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
        rw [Bool.and_eq_true] at collision
        obtain ⟨aEdge,bAbsent⟩ := collision
        have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
        rcases Bool.or_eq_true_iff.mp bAbsent with same | known
        · have eq : b = c := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ reached)
        · exact noEdge b c known reached
    · intro v vbit
      simp [pinCut] at vbit

end Actual

def widenActualModel {cap wider : List Nat} (M : Model cap)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) : Model wider where
  side := M.side
  opposite := M.opposite
  capacity := fun v gates hd hp => (M.capacity v gates hd hp).trans (more v)

theorem feasible_subboard {cap wider : List Nat} {M : Model cap} {full board : List Cut}
    (possible : Feasible M full) (subset : ∀ c ∈ board, c ∈ full)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) :
    Feasible (widenActualModel M more) board := by
  intro c hc
  obtain ⟨hBare,k,painted⟩ := possible c (subset c hc)
  exact ⟨hBare,k,⟨painted.left,painted.right,painted.forbidsLeft,painted.forbidsRight⟩⟩

end Group4.CutCheck

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def activeExcess (x : Fin N) : Nat :=
  ∑ w ∈ S.active x, (D.outdeg w - 1)

def TightBoundary (x : Fin N) : Prop :=
  (leaving D.parents (S.active x)).card = 1 + S.activeExcess x

private theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A, 1 ≤ D.outdeg w) :
    (∑ g : Fin N, (D.parents g ∩ A).card) =
      (∑ w ∈ A, (D.outdeg w - 1)) + A.card := by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A, D.outdeg w) = _
  rw [card_eq_sum_ones A, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm

theorem active_used {x : Fin N} (hx : x ∈ D.input) {w : Fin N}
    (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
  have hn : w ≠ S.output := by
    intro eq
    have on := S.active_eq.mp hw
    rw [eq, S.singletonFalse x hx] at on
    contradiction
  exact S.everyWireUsed w hn

private theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
    (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g := by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h

theorem tight_parent_count {x g : Fin N} (hx : x ∈ D.input)
    (t : S.TightBoundary x) (hg : g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1 := by
  classical
  by_cases eq : g = x
  · subst g
    simp [D.inputParents _ hx]
  let A := S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 ≤ f w :=
    card_pos.mpr (S.active_parent hx w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w : Fin N) (hw : w ∈ B) : 1 ≤ f w := by
    obtain ⟨_,p,hp,hread⟩ := leaving_parent (D := D) hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis : Disjoint (A.erase x) B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact (leaving_parent (D := D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict : A.card - 1 < ∑ w ∈ A.erase x, f w := by
    have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa [card_erase_of_mem xIn] using grow
  have bCount : B.card ≤ ∑ w ∈ B, f w := by
    simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
  have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
  rw [sum_union dis] at fit
  have total : ∑ w : Fin N, f w = S.activeExcess x + A.card :=
    edge_count A (fun w hw => S.active_used hx  hw)
  have budget : B.card = 1 + S.activeExcess x := t
  have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
  omega

private theorem gate_not_input {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
  intro h
  simpa [D.inputParents _ h] using read

theorem active_or_of_tight {x g : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
    (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
  by_contra! hop
  have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
  have all : D.parents g ⊆ S.active x := by
    have value := S.active_eq.mp on
    rw [D.gateValue _ _ gInput] at value
    intro p hp
    exact S.active_eq.mpr ((by simpa [no] using value :
      ∀ q ∈ D.parents g, D.value {x} q = true) p hp)
  have one := S.tight_parent_count hx t on
  rw [inter_eq_left.mpr all, D.parentsCard _ gInput] at one
  omega

theorem tight_onSide {x g p : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
    (op : D.isOr g = false) (read : p ∈ D.parents g) (active : p ∈ S.active x) :
    S.OnSide g x p := by
  refine ⟨op,read,S.active_eq.mp active,?_⟩
  intro q hq diff
  apply Bool.eq_false_iff.mpr
  intro qon
  have inputs := parent_pair_of_card read hq diff.symm
  have gInput := gate_not_input read
  have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
    intro _
    rw [inputs]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact S.active_eq.mp active
    · have eq : w = q := mem_singleton.mp hw
      subst w
      exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))

theorem tight_common_boundary_two {x y z p : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (tx : S.TightBoundary x) (ty : S.TightBoundary y) (tz : S.TightBoundary z)
    (px : p ∈ S.active x) (py : p ∈ S.active y) (pz : p ∈ S.active z)
    (branch : 2 ≤ D.outdeg p) :
    ∃ g h, g ≠ h ∧
      (∃ a, S.OnSide g x a ∧ S.OnSide g y a ∧ S.OnSide g z a) ∧
      (∃ a, S.OnSide h x a ∧ S.OnSide h y a ∧ S.OnSide h z a) := by
  classical
  let A := S.active x ∩ (S.active y ∩ S.active z)
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have pIn : p ∈ A := mem_inter.mpr ⟨px,mem_inter.mpr ⟨py,pz⟩⟩
  have parts {w : Fin N} (hw : w ∈ A) :
      w ∈ S.active x ∧ w ∈ S.active y ∧ w ∈ S.active z := by
    simpa only [A,mem_inter] using hw
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active x := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2).1⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2).1
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2).1))
    have small := S.tight_parent_count hx tx gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active x := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,(parts (mem_inter.mp hv).2).1⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used hx  (parts hw).1)
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, S.OnSide v x a ∧ S.OnSide v y a ∧ S.OnSide v z a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    obtain ⟨ax,ay,az⟩ := parts inside
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      have orPass {k : Fin N} (kOn : a ∈ S.active k) : v ∈ S.active k := by
        apply S.active_eq.mpr
        apply D.gate_true vInput ⟨a,read,S.active_eq.mp kOn⟩
        intro conflict
        rw [isOr] at conflict
        contradiction
      exact out (mem_inter.mpr ⟨orPass ax,mem_inter.mpr ⟨orPass ay,orPass az⟩⟩)
    exact ⟨a,S.tight_onSide hx tx isAnd read ax,S.tight_onSide hy ty isAnd read ay,
      S.tight_onSide hz tz isAnd read az⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)

private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, otherExcess D T w := by
  have split (w : Fin N) : (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + otherExcess D T w := by
    by_cases hit : w ∈ T
    · have pos := hT w hit
      simp only [otherExcess,hit,ite_true]
      omega
    · simp [otherExcess,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp

theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
    (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x := by
  have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)

theorem common_branch_of_four (T X : Finset (Fin N)) {cap : Nat} (count : T.card + 1 = cap)
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (limited : ∀ v ∈ X, (S.active v ∩ T).card ≤ 1)
    (enough : ∀ v ∈ X, 3 ≤ (leaving D.parents (S.active v)).card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  classical
  let fee := otherExcess D T
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  have budget : ∑ w : Fin N, fee w ≤ 1 := by
    change (∑ w : Fin N, (D.outdeg w - 1)) ≤ cap at within
    exact (by dsimp only [fee]; omega)
  have data (v : Fin N) (hv : v ∈ X) :
      S.TightBoundary v ∧ ∃ w ∈ S.active v, 0 < fee w := by
    have activeFee : ∑ w ∈ S.active v, fee w ≤ 1 :=
      (Finset.sum_le_sum_of_subset (f := fee) (subset_univ _)).trans budget
    have activeSplit : S.activeExcess v = (S.active v ∩ T).card + ∑ w ∈ S.active v, fee w :=
      split_excess (S.active v) T hT
    have under := S.boundary_le_active_excess (input hv)
    have lower := enough v hv
    have cap := limited v hv
    constructor
    · unfold TightBoundary
      omega
    · by_contra! uncharged
      have none : ∑ w ∈ S.active v, fee w = 0 := Finset.sum_eq_zero fun w hw =>
        Nat.eq_zero_of_le_zero (uncharged w hw)
      omega
  obtain ⟨a,aIn⟩ := nonempty
  obtain ⟨_,p,_,paid⟩ := data a aIn
  have big : 2 ≤ D.outdeg p := by
    dsimp [fee,otherExcess] at paid
    omega
  refine ⟨p,big,?_⟩
  intro v hv
  obtain ⟨tight,q,qIn,other⟩ := data v hv
  have same : p = q := by
    by_contra neq
    have few : fee p + fee q ≤ ∑ w : Fin N, fee w := by
      simpa [Finset.sum_insert,neq] using
        Finset.sum_le_sum_of_subset (f := fee) (subset_univ ({p,q} : Finset (Fin N)))
    omega
  exact ⟨same.symm ▸ qIn,tight⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem tight_group_boundaries (X : Finset (Fin N)) (p : Fin N)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (branch : 2 ≤ D.outdeg p)
    (each : ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x) :
    ∃ g h, g ≠ h ∧
      (∃ a, ∀ x ∈ X, S.OnSide g x a) ∧
      (∃ a, ∀ x ∈ X, S.OnSide h x a) := by
  classical
  obtain ⟨seed,seedIn⟩ := nonempty
  let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X, w ∈ S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
      w ∈ S.active x := (mem_filter.mp hw).2 x hx
  have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2 seed seedIn)
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2 seed seedIn)))
    have small := S.tight_parent_count (input seedIn) (each seed seedIn).2 gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used (input seedIn)  (parts hw seed seedIn))
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, ∀ x ∈ X, S.OnSide v x a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      apply out
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      apply S.active_eq.mpr
      apply D.gate_true vInput ⟨a,read,S.active_eq.mp (parts inside x hx)⟩
      intro conflict
      rw [isOr] at conflict
      contradiction
    exact ⟨a,fun x hx => S.tight_onSide (input hx) (each x hx).2 isAnd read (parts inside x hx)⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

end SparseFoundation

namespace BScr
open SparseFoundation

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def certificateCap : Nat := 5

def table : Nat := 2502750519

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def rowRange : List Nat := List.range 6

def colRange : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  rowRange.flatMap (fun r => colRange.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def possible (cap : Nat) : List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty

def compatiblePair (left right : Nat × Nat) : Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2

def ready (lo span : Nat) (past future : Matching) : Prop :=
  (∀ a ∈ future, lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past, ∀ b ∈ future, compatiblePair a b

theorem matchingsFrom_complete (span lo : Nat) (past future : Matching)
    (valid : ready lo span past future) : past ++ future ∈ matchingsFrom span lo past := by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil => simp [matchingsFrom]
    | cons a tail =>
      have needs := valid.1 a (by simp)
      omega
  | succ span ih =>
    rcases future with _ | ⟨head, tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec := valid.1 head (by simp)
      have split := List.pairwise_cons.mp valid.2.1
      by_cases atHead : head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2, List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible := fun a m => valid.2.2 a m head (by simp)
        have good : matchingExtension past lo head.2 = true := by
          simp only [matchingExtension, Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩ := oldCompatible a m
          simpa [Bool.and_eq_true, ← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
        apply ih (lo+1) (past ++ [head]) tail
        refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h := valid.1 b (List.mem_cons_of_mem _ hb)
          have strict := (split.1 b hb).1
          exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old | hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl := List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h := valid.1 b mb
        have bottom : lo+1 ≤ b.1 := by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict := (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩

theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 12) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 12) (hw : w < 12) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 12 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 6, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩

theorem forcedGraph_length (m : Matching) (label : Bool) :
    (forcedGraph m label).length = (classes m).length := by
  simp [forcedGraph,arcMasks]

theorem forcedGraph_outside {m : Matching} (hm : m ∈ matchings) {label i j}
    (hi : i < (classes m).length) (hj : (classes m).length ≤ j) :
    (neighborhoods (forcedGraph m label) i).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨⟨a,b⟩, he, side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx : locate (classes m) (6+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
    have idx : locate (classes m) r < (classes m).length :=
      class_index_lt hm (by omega)
    rw [ea,x] at idx
    omega

theorem forcedGraph_scope {m : Matching} (hm : m ∈ matchings) {label i j}
    (on : (neighborhoods (forcedGraph m label) i).testBit j = true) :
    i < (classes m).length ∧ j < (classes m).length := by
  have hi : i < (classes m).length := by
    by_contra! h
    unfold neighborhoods at on
    have o := List.getD_eq_default (forcedGraph m label) 0 (n := i)
      (by simpa [forcedGraph_length] using h)
    rw [o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw [forcedGraph_outside hm hi hj] at on
  contradiction

section EndMatching

variable {α : Type}

noncomputable def mateInEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Fin 6) := by
  classical
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 6 → α) : Matching :=
  (List.finRange 6).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 6 → α} {right : Fin 6 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 6, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 6 → α} (inj : Function.Injective right)
    (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩ := entry_sound hr
    have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
    have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r, by simp, ?_⟩
    simp [entryFromEnds, mate_complete inj h]

theorem matching_ready {left : Fin 6 → α} {right : Fin 6 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 6 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩ := entry_sound hp
    obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh : c' = c := Fin.ext same
    have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 → Fin N} {right : Fin 6 → Fin N}
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 6, r ≠ r' → ∃ c : Fin 6, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 6, c ≠ c' → ∃ r : Fin 6, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
  decide +kernel

include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
  intro r r' same
  by_contra ne
  obtain ⟨c, bad⟩ := rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)

include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
  intro c c' same
  by_contra ne
  obtain ⟨r, bad⟩ := cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r c']
  have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
  exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
    fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩

include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 6) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq

include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 6)
    (eq : D.endWire (left r) = D.endWire (right c))
    (eq' : D.endWire (left r') = D.endWire (right c')) :
    bitEdge r.val c'.val = bitEdge r'.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c', ← agreesPairs r' c]
  have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
  have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
  exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
    fun h => a.mpr (S.adj_symm (b.mp h))⟩

include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 6 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)

include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c

end EndMatching

structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
  wire : Fin 12 → Fin N
  wire_input : ∀ v, wire v ∈ D.input
  table_agreement : ∀ (r : Fin 6) (c : Fin 6),
    S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c)) ↔ bitEdge r.val c.val = true

namespace Realization

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 6 c)

noncomputable def matching : Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)

theorem matching_ready : ready 0 6 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement

theorem matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c

theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement

theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement

theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready

private theorem row_of_raw (v : Fin 12) (hv : v.val < 6) :
    v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl

private theorem col_of_raw (v : Fin 12) (hv : ¬ v.val < 6) :
    v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 6) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 6 := ⟨p.1, by simpa using pr⟩
      let c : Fin 6 := ⟨p.2, pc⟩
      have same := (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
        have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
        have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm

theorem endpoints_class_eq (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 12) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

noncomputable def classRaw (q : K.Class) : Fin 12 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩

theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2

theorem classRaw_end (v : Fin 12) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))

noncomputable def numbered : Numbered S (classes K.matching).length where
  classWire q := K.wire (K.classRaw q)
  classWire_raw q := K.wire_input (K.classRaw q)
  classWire_end_injective := by
    intro p q eq
    have same := (K.endpoints_class_eq _ _).mp eq
    have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

theorem class_adj_on_original (v w : Fin 12) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w) := by
  have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩

theorem graph_sample_bit (r : Fin 6) (c : Fin 6) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
        (K.classIndex (Fin.natAdd 6 c)).val = bitEdge r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)

theorem forced_arc_correct {label : Bool} {v w : K.Class}
    (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
  obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
  let rr : Fin 6 := ⟨r,hr⟩
  let cc : Fin 6 := ⟨c,hc⟩
  have aidx : (K.classIndex (Fin.castAdd 6 rr)).val = a := ea
  have bidx : (K.classIndex (Fin.natAdd 6 cc)).val = b := eb
  have direct := K.graph_sample_bit rr cc
  rw [aidx,bidx] at direct
  have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
  rcases side with ⟨x,y⟩ | ⟨x,y⟩
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev, K.numbered.graph_bit, K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _

theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
  have width := forcedGraph_length K.matching true
  have htrue : ∀ a b, arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  have hfalse : ∀ a b, arc (forcedGraph K.matching false) a b = true →
      arc (complement K.numbered.actualGraph) a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction
  have payment := pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
    (K.numbered.actual_pays bound)
  apply K.numbered.passing_of_arcs width _ _ _ bound payment
  · intro v j hj
    rw [width] at hj
    exact forcedGraph_outside K.matching_listed v.isLt hj
  · intro v w h
    exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)

end Realization
open Group4.Finite Group4.Fanout
private structure RowData where
  matching : Matching
  pos : Graph
  neg : Graph
  bad : Graph
  passing : List Nat
private def RowData.check (r : RowData) : Bool := decide
  (forcedGraph r.matching true = r.pos ∧ forcedGraph r.matching false = r.neg ∧
   conflictMasks r.pos r.neg = r.bad ∧
   (grow r.pos r.bad r.pos.length 0 5 0).filter (fun u => pays r.pos r.neg u 5) = r.passing)
private theorem RowData.correct {r : RowData} (checked : r.check = true) :
    passingFast (forcedGraph r.matching true) (forcedGraph r.matching false) 5 = r.passing := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true (show decide _ = true from checked)
  unfold passingFast
  rwa [a,b,c]


private def batch0 : List RowData := [
⟨[],[3520,256,960,704,1344,128,29,45,23,12,17,1],[512,3776,3072,3328,2688,3904,34,18,40,51,46,62],[1472,0,960,192,320,0,29,13,21,4,1,0],[3642,3882]⟩,
⟨[(5,0)],[122,1729,128,449,321,641,27,46,24,34,2],[1925,256,1857,1536,1664,1344,36,17,39,29,61],[122,705,0,449,65,129,27,42,8,2,0],[1844,1940]⟩,
⟨[(5,2)],[174,1729,1,449,448,577,58,27,24,34,2],[1873,256,1984,1536,1537,1408,5,36,39,29,61],[170,705,0,449,192,65,58,27,8,2,0],[1813,1844]⟩,
⟨[(5,3)],[152,1984,256,449,193,832,58,27,46,34,2],[1895,1,1729,1536,1792,1153,5,36,17,29,61],[152,960,0,449,193,320,58,27,42,2,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch0Passed : batch0.all RowData.check = true := by decide +kernel

private def batch1 : List RowData := [
⟨[(5,4)],[162,1473,256,960,704,321,58,27,46,24,2],[1885,512,1729,1025,1281,1664,5,36,17,39,61],[130,449,0,960,192,320,58,27,42,8,0],[1813]⟩,
⟨[(5,5)],[130,1473,256,960,704,1344,58,27,46,24,34],[1917,512,1729,1025,1281,641,5,36,17,39,29],[130,1473,0,960,192,320,58,27,42,8,2],[]⟩,
⟨[(4,1)],[762,1729,128,449,321,1,27,15,24,3,2],[1285,256,1857,1536,1664,1984,36,48,39,60,61],[730,705,0,449,65,0,27,11,8,3,0],[]⟩,
⟨[(4,1),(5,0)],[374,53,835,64,195,131,29,48,5,4],[649,970,128,899,768,832,34,15,58,59],[374,53,323,0,195,3,21,16,5,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch1Passed : batch1.all RowData.check = true := by decide +kernel

private def batch2 : List RowData := [
⟨[(4,1),(5,2)],[374,29,835,2,195,193,53,48,5,4],[649,994,128,961,768,770,10,15,58,59],[374,21,323,0,195,65,53,16,5,0],[]⟩,
⟨[(4,1),(5,4)],[246,5,707,128,449,321,53,29,48,4],[777,1018,256,835,514,642,10,34,15,59],[246,5,195,0,449,65,53,21,16,0],[]⟩,
⟨[(4,3)],[856,1984,256,449,193,128,27,58,15,3,2],[1191,1,1729,1536,1792,1857,36,5,48,60,61],[344,960,0,449,193,0,27,26,11,2,0],[]⟩,
⟨[(4,3),(5,5)],[880,132,962,256,449,193,53,54,29,5],[143,891,1,707,514,770,10,9,34,58],[368,132,962,0,449,193,53,54,21,4],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch2Passed : batch2.all RowData.check = true := by decide +kernel

private def batch3 : List RowData := [
⟨[(4,5)],[1346,1473,256,960,704,128,27,58,15,24,3],[701,512,1729,1025,1281,1857,36,5,48,39,60],[1346,1473,0,960,192,0,27,26,11,8,3],[]⟩,
⟨[(4,5),(5,3)],[836,176,961,256,450,194,53,54,29,5],[187,847,2,707,513,769,10,9,34,58],[836,176,961,0,450,194,53,54,21,5],[]⟩,
⟨[(3,2)],[478,1729,1,449,577,128,27,43,9,18,2],[1569,256,1984,1536,1408,1857,36,20,54,45,61],[474,705,0,449,65,0,27,11,9,2,0],[]⟩,
⟨[(3,2),(5,4)],[508,164,707,1,449,67,53,23,17,4],[515,859,256,962,514,896,10,40,46,59],[500,132,195,0,449,65,53,23,17,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch3Passed : batch3.all RowData.check = true := by decide +kernel

private def batch4 : List RowData := [
⟨[(3,2),(5,5)],[508,132,707,1,449,577,53,23,17,36],[515,891,256,962,514,386,10,40,46,27],[500,132,707,0,449,65,53,23,17,4],[]⟩,
⟨[(3,2),(4,1)],[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],[214,341,323,0,195,0,23,17,6,0],[809,682,572,684,824,1000,744,872,936]⟩,
⟨[(3,2),(4,1),(5,4)],[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],[234,109,10,71,0,195,43,33,0],[277,402,308,468,340,404,312,408,464]⟩,
⟨[(3,2),(4,3)],[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],[214,81,449,0,195,0,23,21,4,0],[809,558,938,682,810,906,572,824,1000,744,872,936,968]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch4Passed : batch4.all RowData.check = true := by decide +kernel

private def batch5 : List RowData := [
⟨[(3,2),(4,3),(5,5)],[250,353,136,453,1,195,43,45,10],[261,158,375,2,454,260,20,18,53],[234,97,136,453,0,195,43,45,8],[308]⟩,
⟨[(3,4)],[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61],[210,449,0,960,321,0,27,11,26,8,0],[1829,2020,1892,1956]⟩,
⟨[(3,4),(5,2)],[484,188,707,2,450,67,53,23,17,4],[539,835,256,961,513,896,10,40,46,59],[228,180,195,0,450,67,53,23,16,0],[779,842]⟩,
⟨[(3,4),(5,5)],[740,132,451,256,960,321,53,23,60,17],[283,891,512,707,3,642,10,40,3,46],[228,132,451,0,960,321,53,23,52,16],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch5Passed : batch5.all RowData.check = true := by decide +kernel

private def batch6 : List RowData := [
⟨[(3,4),(4,1)],[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],[70,213,195,0,450,0,23,22,16,0],[569,937,681,809,929,810,572,812,1000,744,872,936,992]⟩,
⟨[(3,4),(4,1),(5,2)],[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],[74,109,42,71,0,198,43,32,0],[405,277,389,305,401,402,468,340,404,452,408,464]⟩,
⟨[(3,4),(4,3)],[198,337,961,256,450,128,23,53,30,4],[825,686,2,707,513,835,40,10,33,59],[198,337,449,0,450,0,23,21,22,0],[1000,936]⟩,
⟨[(3,4),(4,3),(5,5)],[202,353,136,453,256,450,43,45,58],[309,158,375,2,199,5,20,18,5],[202,353,136,453,0,450,43,45,42],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch6Passed : batch6.all RowData.check = true := by decide +kernel

private def batch7 : List RowData := [
⟨[(3,5)],[706,1473,256,960,1344,128,27,43,30,9,18],[1341,512,1729,1025,641,1857,36,20,33,54,45],[194,1473,0,960,320,0,27,11,26,8,2],[]⟩,
⟨[(3,5),(5,2)],[452,188,707,2,450,578,53,23,17,36],[571,835,256,961,513,385,10,40,46,27],[196,180,707,0,450,66,53,23,16,4],[]⟩,
⟨[(3,5),(5,4)],[708,164,451,256,960,322,53,23,60,17],[315,859,512,707,3,641,10,40,3,46],[196,132,451,0,960,320,53,23,52,16],[]⟩,
⟨[(2,4)],[978,1473,256,704,321,128,27,43,23,9,2],[1069,512,1729,1281,1664,1857,36,20,40,54,61],[978,449,0,192,321,0,27,11,19,1,0],[1836,2020,1892,1956]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch7Passed : batch7.all RowData.check = true := by decide +kernel

private def batch8 : List RowData := [
⟨[(2,4),(5,5)],[996,132,451,256,704,321,53,23,45,17],[27,891,512,707,259,642,10,40,18,46],[996,132,451,0,192,321,53,23,37,1],[794]⟩,
⟨[(2,4),(4,1)],[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],[454,213,195,0,66,0,23,7,1,0],[569,810,828,316,572,812,820,952,440,696,824,1000,744,872,936,944,992]⟩,
⟨[(2,4),(4,3)],[454,337,961,256,194,128,23,53,15,4],[569,686,2,707,769,835,40,10,48,59],[454,337,449,0,194,0,23,21,7,0],[1000,936]⟩,
⟨[(2,4),(4,3),(5,5)],[458,353,136,453,256,194,43,45,27],[53,158,375,2,199,261,20,18,36],[458,353,136,453,0,194,43,45,11],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch8Passed : batch8.all RowData.check = true := by decide +kernel

private def batch9 : List RowData := [
⟨[(2,4),(3,5)],[980,708,451,256,321,128,23,39,29,3],[43,315,512,707,642,835,40,24,34,60],[980,196,451,0,321,0,23,7,21,1],[]⟩,
⟨[(2,5)],[962,1473,256,704,1344,128,27,43,23,9,18],[1085,512,1729,1281,641,1857,36,20,40,54,45],[962,1473,0,192,320,0,27,11,19,1,2],[1596,1836]⟩,
⟨[(2,5),(5,4)],[964,164,451,256,704,322,53,23,45,17],[59,859,512,707,259,641,10,40,18,46],[964,132,451,0,192,320,53,23,37,1],[794]⟩,
⟨[(2,5),(3,4)],[964,724,451,256,322,128,23,39,29,3],[59,299,512,707,641,835,40,24,34,60],[964,724,451,0,322,0,23,7,21,3],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch9Passed : batch9.all RowData.check = true := by decide +kernel

private def batch10 : List RowData := [
⟨[(1,0)],[158,1729,449,321,641,64,46,23,12,18,2],[1889,256,1536,1664,1344,1921,17,40,51,45,61],[158,705,449,65,129,0,14,23,4,2,0],[1848]⟩,
⟨[(1,0),(5,3)],[188,88,961,195,67,385,30,45,36,4],[835,935,2,768,896,578,33,18,27,59],[188,88,449,195,67,129,30,45,4,0],[]⟩,
⟨[(1,0),(5,4)],[188,100,707,449,321,131,30,45,24,4],[835,923,256,514,642,832,33,18,39,59],[188,100,195,449,65,131,30,45,8,0],[]⟩,
⟨[(1,0),(5,5)],[188,68,707,449,321,641,30,45,24,36],[835,955,256,514,642,322,33,18,39,27],[188,68,707,449,65,129,30,45,8,4],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch10Passed : batch10.all RowData.check = true := by decide +kernel

private def batch11 : List RowData := [
⟨[(1,0),(3,2)],[30,221,835,195,259,64,46,10,20,4],[993,802,128,768,704,899,17,53,43,59],[30,221,323,195,3,0,14,10,4,0],[]⟩,
⟨[(1,0),(3,2),(5,4)],[58,249,104,327,195,7,30,18,8],[453,262,407,128,260,448,33,45,55],[58,249,104,71,195,7,30,18,0],[]⟩,
⟨[(1,0),(3,2),(5,5)],[58,249,72,327,195,259,30,18,40],[453,262,439,128,260,196,33,45,23],[58,249,72,327,195,3,30,18,8],[]⟩,
⟨[(1,1)],[174,1729,449,321,704,1,30,23,12,18,2],[1873,256,1536,1664,1281,1984,33,40,51,45,61],[142,705,449,65,192,0,30,23,4,2,0],[1848]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch11Passed : batch11.all RowData.check = true := by decide +kernel

private def batch12 : List RowData := [
⟨[(1,1),(5,2)],[30,45,835,195,193,322,60,24,36,4],[993,978,128,768,770,641,3,39,27,59],[30,45,323,195,65,66,60,8,4,0],[944]⟩,
⟨[(1,1),(4,3)],[188,472,961,195,67,1,30,15,6,4],[835,551,2,768,896,962,33,48,57,59],[156,216,449,195,67,0,30,15,4,0],[]⟩,
⟨[(1,1),(4,5)],[188,708,707,449,321,1,30,15,24,6],[835,315,256,514,642,962,33,48,39,57],[156,708,707,449,65,0,30,15,8,6],[]⟩,
⟨[(1,1),(3,2)],[46,221,835,195,322,1,30,10,20,4],[977,802,128,768,641,962,33,53,43,59],[14,221,323,195,66,0,30,10,4,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch12Passed : batch12.all RowData.check = true := by decide +kernel

private def batch13 : List RowData := [
⟨[(1,1),(3,2),(4,3)],[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],[26,93,82,195,71,0,30,8,0],[421,293,389,481,353,417,449,418,300,420,432,480]⟩,
⟨[(1,3)],[268,1984,449,193,832,128,30,46,23,18,2],[1779,1,1536,1792,1153,1857,33,17,40,45,61],[260,960,449,192,320,0,30,14,23,2,0],[]⟩,
⟨[(1,3),(5,0)],[152,124,962,195,67,386,30,45,36,4],[871,899,1,768,896,577,33,18,27,59],[152,124,450,195,67,130,30,45,4,0],[]⟩,
⟨[(1,3),(5,4)],[280,164,962,449,193,322,60,30,45,4],[743,859,1,514,770,641,3,33,18,59],[264,132,450,449,192,320,60,30,45,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch13Passed : batch13.all RowData.check = true := by decide +kernel

private def batch14 : List RowData := [
⟨[(1,3),(5,5)],[280,132,962,449,193,832,60,30,45,36],[743,891,1,514,770,131,3,33,18,27],[264,132,962,449,192,320,60,30,45,4],[]⟩,
⟨[(1,3),(4,1)],[152,508,962,195,67,2,30,15,6,4],[871,515,1,768,896,961,33,48,57,59],[136,476,450,195,66,0,30,15,6,0],[]⟩,
⟨[(1,3),(4,1),(5,0)],[112,252,58,454,71,7,27,10,8],[399,259,453,1,384,448,36,53,55],[112,252,58,198,71,7,27,10,0],[]⟩,
⟨[(1,3),(4,1),(5,4)],[176,252,10,454,195,67,58,27,8],[335,259,501,1,260,388,5,36,55],[144,252,10,198,195,66,58,27,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch14Passed : batch14.all RowData.check = true := by decide +kernel

private def batch15 : List RowData := [
⟨[(1,3),(4,5)],[280,836,962,449,193,128,30,60,15,6],[743,187,1,514,770,835,33,3,48,57],[264,836,962,449,192,0,30,28,15,6],[]⟩,
⟨[(1,3),(3,2)],[10,221,962,195,322,128,30,46,20,4],[1013,802,1,768,641,835,33,17,43,59],[10,221,450,195,66,0,30,14,4,0],[]⟩,
⟨[(1,3),(3,2),(5,4)],[18,249,168,454,195,70,58,30,8],[493,262,343,1,260,385,5,33,55],[18,249,136,198,195,66,58,30,0],[]⟩,
⟨[(1,3),(3,2),(5,5)],[18,249,136,454,195,322,58,30,40],[493,262,375,1,260,133,5,33,23],[18,249,136,454,195,66,58,30,8],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch15Passed : batch15.all RowData.check = true := by decide +kernel

private def batch16 : List RowData := [
⟨[(1,3),(3,2),(4,1)],[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],[18,93,218,198,71,0,30,12,0],[293,297,481,353,417,418,312,432,480]⟩,
⟨[(1,3),(3,2),(4,1),(5,4)],[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],[34,117,122,20,78,71,54,0],[133,201,137,145,193,138,168,200,176]⟩,
⟨[(1,4)],[274,1473,960,704,321,128,30,46,23,12,2],[1773,512,1025,1281,1664,1857,33,17,40,51,61],[274,449,960,192,321,0,30,14,23,4,0],[]⟩,
⟨[(1,4),(5,0)],[164,124,707,450,322,131,30,45,24,4],[859,899,256,513,641,832,33,18,39,59],[164,124,195,450,66,131,30,45,8,0],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch16Passed : batch16.all RowData.check = true := by decide +kernel

private def batch17 : List RowData := [
⟨[(1,4),(5,3)],[292,152,961,450,194,321,60,30,45,4],[731,871,2,513,769,642,3,33,18,59],[292,152,449,450,194,321,60,30,45,0],[]⟩,
⟨[(1,4),(5,5)],[292,132,451,960,704,321,60,30,45,24],[731,891,512,3,259,642,3,33,18,39],[292,132,451,960,192,321,60,30,45,8],[]⟩,
⟨[(1,4),(3,5)],[276,708,451,960,321,128,30,46,29,10],[747,315,512,3,642,835,33,17,34,53],[276,196,451,960,321,0,30,14,29,8],[]⟩,
⟨[(1,4),(2,5)],[276,964,451,704,321,128,30,46,23,10],[747,59,512,259,642,835,33,17,40,53],[276,964,451,192,321,0,30,14,23,2],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch17Passed : batch17.all RowData.check = true := by decide +kernel

private def batch18 : List RowData := [
⟨[(1,5)],[258,1473,960,704,1344,128,30,46,23,12,18],[1789,512,1025,1281,641,1857,33,17,40,51,45],[258,1473,960,192,320,0,30,14,23,4,2],[1593]⟩,
⟨[(1,5),(5,0)],[132,124,707,450,322,642,30,45,24,36],[891,899,256,513,641,321,33,18,39,27],[132,124,707,450,66,130,30,45,8,4],[817]⟩,
⟨[(1,5),(5,3)],[260,152,961,450,194,832,60,30,45,36],[763,871,2,513,769,131,3,33,18,27],[260,152,961,450,194,320,60,30,45,4],[]⟩,
⟨[(1,5),(5,4)],[260,164,451,960,704,322,60,30,45,24],[763,859,512,3,259,641,3,33,18,39],[260,132,451,960,192,320,60,30,45,8],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch18Passed : batch18.all RowData.check = true := by decide +kernel

private def batch19 : List RowData := [
⟨[(1,5),(4,1)],[132,764,707,450,322,2,30,15,24,6],[891,259,256,513,641,961,33,48,39,57],[132,732,707,450,66,0,30,15,8,6],[]⟩,
⟨[(1,5),(4,1),(5,0)],[72,380,58,327,198,134,27,48,10],[439,131,453,128,257,321,36,15,53],[72,380,58,327,198,6,27,16,10],[]⟩,
⟨[(1,5),(4,1),(5,4)],[136,252,10,199,450,322,58,27,48],[375,259,501,256,5,133,5,36,15],[136,252,10,199,450,66,58,27,16],[]⟩,
⟨[(1,5),(4,3)],[260,856,961,450,194,128,30,60,15,6],[763,167,2,513,769,835,33,3,48,57],[260,344,961,450,194,0,30,28,15,4],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch19Passed : batch19.all RowData.check = true := by decide +kernel

private def batch20 : List RowData := [
⟨[(1,5),(3,4)],[260,724,451,960,322,128,30,46,29,10],[763,299,512,3,641,835,33,17,34,53],[260,212,451,960,322,0,30,14,29,8],[]⟩,
⟨[(1,5),(3,4),(4,1)],[136,332,250,199,452,4,30,29,18],[375,179,261,256,3,451,33,34,45],[136,76,218,199,452,0,30,29,16],[291]⟩,
⟨[(1,5),(3,4),(4,3)],[264,204,338,451,452,128,30,58,29],[247,307,173,4,3,327,33,5,34],[264,204,338,451,452,0,30,26,29],[]⟩,
⟨[(1,5),(2,4)],[260,980,451,704,322,128,30,46,23,10],[763,43,512,259,641,835,33,17,40,53],[260,980,451,192,322,0,30,14,23,2],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch20Passed : batch20.all RowData.check = true := by decide +kernel

private def batch21 : List RowData := [
⟨[(1,5),(2,4),(4,1)],[136,460,250,199,324,4,30,15,18],[375,51,261,256,131,451,33,48,45],[136,460,218,199,68,0,30,15,2],[305,312,432]⟩,
⟨[(1,5),(2,4),(4,3)],[264,460,338,451,196,128,30,58,15],[247,51,173,4,259,327,33,5,48],[264,460,338,451,196,0,30,26,15],[]⟩,
⟨[(0,3)],[1996,256,449,193,832,128,29,45,23,17,1],[51,1729,1536,1792,1153,1857,34,18,40,46,62],[972,0,449,193,320,0,29,13,21,1,0],[]⟩,
⟨[(0,3),(3,2)],[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],[458,217,0,195,66,0,27,11,1,0],[565,806,828,572,796,812,948,692,820,916,996,740,868,932,964]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch21Passed : batch21.all RowData.check = true := by decide +kernel

private def batch22 : List RowData := [
⟨[(0,3),(3,4)],[970,209,256,449,322,128,27,43,29,1],[53,814,707,514,641,835,36,20,34,62],[458,209,0,449,322,0,27,11,25,0],[996,932]⟩,
⟨[(0,3),(3,5)],[970,193,256,449,832,128,27,43,29,17],[53,830,707,514,131,835,36,20,34,46],[970,193,0,449,320,0,27,11,25,1],[]⟩,
⟨[(0,3),(2,4)],[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],[458,465,0,193,322,0,27,11,19,0],[572,812,692,996,932]⟩,
⟨[(0,3),(2,4),(3,5)],[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],[454,465,193,0,322,0,23,7,19],[60,300,184,488,424]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch22Passed : batch22.all RowData.check = true := by decide +kernel

private def batch23 : List RowData := [
⟨[(0,3),(2,5)],[970,449,256,193,832,128,27,43,23,17],[53,574,707,770,131,835,36,20,40,46],[970,449,0,193,320,0,27,11,19,1],[]⟩,
⟨[(0,3),(2,5),(3,4)],[454,449,209,256,324,128,23,39,27],[57,62,302,199,131,327,40,24,36],[454,449,209,0,324,0,23,7,19],[]⟩]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch23Passed : batch23.all RowData.check = true := by decide +kernel


private def data := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23

private theorem allRows : data.all RowData.check = true := by
  simp only [data, List.all_append,batch0Passed,batch1Passed,batch2Passed,batch3Passed,batch4Passed,batch5Passed,batch6Passed,batch7Passed,batch8Passed,batch9Passed,batch10Passed,batch11Passed,batch12Passed,batch13Passed,batch14Passed,batch15Passed,batch16Passed,batch17Passed,batch18Passed,batch19Passed,batch20Passed,batch21Passed,batch22Passed,batch23Passed,Bool.and_self]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem dataEnumerates : matchings = data.map RowData.matching := by decide +kernel

abbrev EndpointCase := Matching × Nat

def cases : List EndpointCase := [([],3642),([],3882),([(5,0)],1844),([(5,0)],1940),([(5,2)],1813),([(5,2)],1844),([(5,4)],1813),([(3,2),(4,1)],809),([(3,2),(4,1)],682),([(3,2),(4,1)],572),([(3,2),(4,1)],684),([(3,2),(4,1)],824),([(3,2),(4,1)],1000),([(3,2),(4,1)],744),([(3,2),(4,1)],872),([(3,2),(4,1)],936),([(3,2),(4,1),(5,4)],277),([(3,2),(4,1),(5,4)],402),([(3,2),(4,1),(5,4)],308),([(3,2),(4,1),(5,4)],468),([(3,2),(4,1),(5,4)],340),([(3,2),(4,1),(5,4)],404),([(3,2),(4,1),(5,4)],312),([(3,2),(4,1),(5,4)],408),([(3,2),(4,1),(5,4)],464),([(3,2),(4,3)],809),([(3,2),(4,3)],558),([(3,2),(4,3)],938),([(3,2),(4,3)],682),([(3,2),(4,3)],810),([(3,2),(4,3)],906),([(3,2),(4,3)],572),([(3,2),(4,3)],824),([(3,2),(4,3)],1000),([(3,2),(4,3)],744),([(3,2),(4,3)],872),([(3,2),(4,3)],936),([(3,2),(4,3)],968),([(3,2),(4,3),(5,5)],308),([(3,4)],1829),([(3,4)],2020),([(3,4)],1892),([(3,4)],1956),([(3,4),(5,2)],779),([(3,4),(5,2)],842),([(3,4),(4,1)],569),([(3,4),(4,1)],937),([(3,4),(4,1)],681),([(3,4),(4,1)],809),([(3,4),(4,1)],929),([(3,4),(4,1)],810),([(3,4),(4,1)],572),([(3,4),(4,1)],812),([(3,4),(4,1)],1000),([(3,4),(4,1)],744),([(3,4),(4,1)],872),([(3,4),(4,1)],936),([(3,4),(4,1)],992),([(3,4),(4,1),(5,2)],405),([(3,4),(4,1),(5,2)],277),([(3,4),(4,1),(5,2)],389),([(3,4),(4,1),(5,2)],305),([(3,4),(4,1),(5,2)],401),([(3,4),(4,1),(5,2)],402),([(3,4),(4,1),(5,2)],468),([(3,4),(4,1),(5,2)],340),([(3,4),(4,1),(5,2)],404),([(3,4),(4,1),(5,2)],452),([(3,4),(4,1),(5,2)],408),([(3,4),(4,1),(5,2)],464),([(3,4),(4,3)],1000),([(3,4),(4,3)],936),([(2,4)],1836),([(2,4)],2020),([(2,4)],1892),([(2,4)],1956),([(2,4),(5,5)],794),([(2,4),(4,1)],569),([(2,4),(4,1)],810),([(2,4),(4,1)],828),([(2,4),(4,1)],316),([(2,4),(4,1)],572),([(2,4),(4,1)],812),([(2,4),(4,1)],820),([(2,4),(4,1)],952),([(2,4),(4,1)],440),([(2,4),(4,1)],696),([(2,4),(4,1)],824),([(2,4),(4,1)],1000),([(2,4),(4,1)],744),([(2,4),(4,1)],872),([(2,4),(4,1)],936),([(2,4),(4,1)],944),([(2,4),(4,1)],992),([(2,4),(4,3)],1000),([(2,4),(4,3)],936),([(2,5)],1596),([(2,5)],1836),([(2,5),(5,4)],794),([(1,0)],1848),([(1,1)],1848),([(1,1),(5,2)],944),([(1,1),(3,2),(4,3)],421),([(1,1),(3,2),(4,3)],293),([(1,1),(3,2),(4,3)],389),([(1,1),(3,2),(4,3)],481),([(1,1),(3,2),(4,3)],353),([(1,1),(3,2),(4,3)],417),([(1,1),(3,2),(4,3)],449),([(1,1),(3,2),(4,3)],418),([(1,1),(3,2),(4,3)],300),([(1,1),(3,2),(4,3)],420),([(1,1),(3,2),(4,3)],432),([(1,1),(3,2),(4,3)],480),([(1,3),(3,2),(4,1)],293),([(1,3),(3,2),(4,1)],297),([(1,3),(3,2),(4,1)],481),([(1,3),(3,2),(4,1)],353),([(1,3),(3,2),(4,1)],417),([(1,3),(3,2),(4,1)],418),([(1,3),(3,2),(4,1)],312),([(1,3),(3,2),(4,1)],432),([(1,3),(3,2),(4,1)],480),([(1,3),(3,2),(4,1),(5,4)],133),([(1,3),(3,2),(4,1),(5,4)],201),([(1,3),(3,2),(4,1),(5,4)],137),([(1,3),(3,2),(4,1),(5,4)],145),([(1,3),(3,2),(4,1),(5,4)],193),([(1,3),(3,2),(4,1),(5,4)],138),([(1,3),(3,2),(4,1),(5,4)],168),([(1,3),(3,2),(4,1),(5,4)],200),([(1,3),(3,2),(4,1),(5,4)],176),([(1,5)],1593),([(1,5),(5,0)],817),([(1,5),(3,4),(4,1)],291),([(1,5),(2,4),(4,1)],305),([(1,5),(2,4),(4,1)],312),([(1,5),(2,4),(4,1)],432),([(0,3),(3,2)],565),([(0,3),(3,2)],806),([(0,3),(3,2)],828),([(0,3),(3,2)],572),([(0,3),(3,2)],796),([(0,3),(3,2)],812),([(0,3),(3,2)],948),([(0,3),(3,2)],692),([(0,3),(3,2)],820),([(0,3),(3,2)],916),([(0,3),(3,2)],996),([(0,3),(3,2)],740),([(0,3),(3,2)],868),([(0,3),(3,2)],932),([(0,3),(3,2)],964),([(0,3),(3,4)],996),([(0,3),(3,4)],932),([(0,3),(2,4)],572),([(0,3),(2,4)],812),([(0,3),(2,4)],692),([(0,3),(2,4)],996),([(0,3),(2,4)],932),([(0,3),(2,4),(3,5)],60),([(0,3),(2,4),(3,5)],300),([(0,3),(2,4),(3,5)],184),([(0,3),(2,4),(3,5)],488),([(0,3),(2,4),(3,5)],424)]

private theorem flatten : data.flatMap (fun r => r.passing.map fun v => (r.matching,v)) = cases := by decide +kernel

theorem coversAll {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (budget : S.excess ≤ 5) :
    (K.matching,K.numbered.unbranchMask) ∈ cases := by
  have h := K.matching_listed
  rw [dataEnumerates, List.mem_map] at h
  obtain ⟨r,hr,eqn⟩ := h
  have actual := K.forced_passing budget
  have checked := RowData.correct (List.all_eq_true.mp allRows r hr)
  have eqpass := congrArg (fun m => passingFast (forcedGraph m true) (forcedGraph m false) 5) eqn
  rw [← eqpass,checked] at actual
  rw [← flatten]
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_map.mpr ?_⟩
  exact ⟨_,actual,by rw [eqn]⟩
end Target
end BScr

namespace POrd

abbrev Pair := Nat × Nat

inductive Closure (history : List Nat) : Nat → Prop where
  | zero : Closure history 0
  | prev {v} : v ∈ history → Closure history v
  | join {a b} : Closure history a → Closure history b → Closure history (a ||| b)
  | meet {a b} : Closure history a → Closure history b → Closure history (a &&& b)

theorem Closure.zeroAt {ws : List Nat} {w p : Nat} (g : Closure ws w)
    (empty : ∀ a ∈ ws, a.testBit p = false) : w.testBit p = false := by
  induction g with
  | zero => simp
  | prev mem => exact empty _ mem
  | join _ _ x y => simp [Nat.testBit_or,x,y]
  | meet _ _ x y => simp [Nat.testBit_and,x,y]

theorem Closure.monoAt {ws : List Nat} {w p n : Nat} (g : Closure ws w)
    (inc : ∀ a ∈ ws, a.testBit p = true → a.testBit n = true) :
    w.testBit p = true → w.testBit n = true := by
  induction g with
  | zero => simp
  | prev mem => exact inc _ mem
  | join _ _ x y => simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.imp x y
  | meet _ _ x y => simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.imp x y

inductive Generated : List Pair → List Nat → Prop where
  | nil : Generated [] []
  | gate {old s a b u v} : Generated old s → Closure s u → Closure s v →
    Generated ((a,b)::old) (((a ||| u) &&& (b ||| v))::s)

def survey (p n : Nat) : List Pair → Bool × Bool
  | [] => (false,true)
  | (a,b)::more =>
    let (was,good) := survey p n more
    let possible := was || (a.testBit p && b.testBit p)
    let keeps := (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
    (possible, good && (!possible || keeps))

theorem survey_sound {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
    ((survey p n ss).1 = false → ∀ w ∈ words, w.testBit p = false) ∧
    ((survey p n ss).2 = true → ∀ w ∈ words, w.testBit p = true → w.testBit n = true) := by
  induction g with
  | nil => simp
  | @gate old h a b u v g lu rv ih =>
    rcases e : survey p n old with ⟨was,good⟩
    simp only [e] at ih
    let z := (a ||| u) &&& (b ||| v)
    have zero (notWas : was = false) (no : (a.testBit p && b.testBit p) = false) :
        z.testBit p = false := by
      have x := lu.zeroAt (ih.1 notWas)
      have y := rv.zeroAt (ih.1 notWas)
      simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
    have mono (hg : good = true) (keepA : a.testBit p = true → a.testBit n = true)
        (keepB : b.testBit p = true → b.testBit n = true) :
        z.testBit p = true → z.testBit n = true := by
      have x := lu.monoAt (ih.2 hg)
      have y := rv.monoAt (ih.2 hg)
      simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
      exact And.imp (Or.imp keepA x) (Or.imp keepB y)
    simp only [survey,e]
    constructor
    · intro impossible w hw
      have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using impossible
      rcases List.mem_cons.mp hw with rfl | rest
      · exact zero h0.1 h0.2
      · exact ih.1 h0.1 _ rest
    · intro ok w hw
      simp only [Bool.and_eq_true] at ok
      have good0 : good = true := ok.1
      rcases List.mem_cons.mp hw with rfl | rest
      · by_cases can : (was || (a.testBit p && b.testBit p)) = true
        · have keep := ok.2
          simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep
          apply mono good0
          · cases aa : a.testBit p <;> simp_all
          · cases bb : b.testBit p <;> simp_all
        · have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using can
          intro on
          have off := zero h0.1 h0.2
          change z.testBit p = true at on
          rw [off] at on
          contradiction
      · exact ih.2 good0 _ rest

def tagCheck (rev : List Pair) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 2502750519 p && !Nat.testBit 2502750519 n && (survey p n rev).2

theorem tag_excludes {rev : List Pair} {tag : Nat} (checked : tagCheck rev tag = true)
    {ws : List Nat} (g : Generated rev ws) : ¬ Closure ws 2502750519 := by
  intro final
  simp only [tagCheck,Bool.and_eq_true,Bool.not_eq_true'] at checked
  obtain ⟨⟨pos,neg⟩,good⟩ := checked
  have inc := (survey_sound g (tag / 36) (tag % 36)).2 good
  have yes := final.monoAt inc pos
  simp_all

end POrd

namespace PWir
open SparseFoundation.Group4.Fanout
open BScr.Target POrd Finset

def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => bits f n ||| (if f n then 2^n else 0)

theorem bits_test (f : Nat → Bool) (n i : Nat) :
    (bits f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · have h1 : i < n+1 := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h,h1,h2]
    · subst i
      cases f n <;> simp
    · have h1 : ¬ i < n+1 := by omega
      have h0 : ¬ i < n := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h1,h0,h2]

def packed (f : Fin 6 → Fin 6 → Bool) : Nat :=
  bits (fun k => f ⟨k / 6 % 6, Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36

theorem packed_or (f g : Fin 6 → Fin 6 → Bool) :
    packed (fun r c => f r c || g r c) = packed f ||| packed g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_or,bits_test]
  cases decide (i < 36) <;> simp

theorem packed_and (f g : Fin 6 → Fin 6 → Bool) :
    packed (fun r c => f r c && g r c) = packed f &&& packed g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_and,bits_test]
  cases decide (i < 36) <;> simp

theorem packed_zero : packed (fun _ _ => false) = 0 := by decide +kernel

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

def reading (w : Fin N) : Nat := packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w : Fin N) : Nat := packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)

theorem raw_reading (w : Fin N) : raw K w ||| reading K w = reading K w := by
  rw [raw,reading,←packed_or]
  congr 1
  funext r c
  have a : D.value {K.row r} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  have b : D.value {K.col c} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all

theorem raw_input {w : Fin N} (hw : w ∈ D.input) : raw K w = reading K w := by
  unfold raw reading
  congr 1
  funext r c
  simp [D.inputValue _ _ hw]

theorem output_raw : raw K S.output = 0 := by
  unfold raw
  convert packed_zero using 2
  funext r c
  simp [S.singletonFalse _ (K.wire_input _)]

theorem output_reading : reading K S.output = 2502750519 := by
  have eqn : (fun r c => D.value {K.row r,K.col c} S.output) =
      (fun r c => bitEdge r.val c.val) := by
    funext r c
    exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
  rw [reading,eqn]
  decide +kernel

noncomputable def unoriented (w : Fin N) : Fin N × Fin N :=
  if h : w ∉ D.input then
    let ex := Finset.card_eq_two.mp (D.parentsCard w h)
    (ex.choose,ex.choose_spec.choose)
  else (w,w)

theorem unoriented_parents {w : Fin N} (hw : w ∉ D.input) :
    D.parents w = {(unoriented (D:=D) w).1,(unoriented (D:=D) w).2} := by
  simpa [unoriented,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2

noncomputable def sides (w : Fin N) : Fin N × Fin N :=
  let p := unoriented (D:=D) w
  if raw K p.1 ≤ raw K p.2 then p else (p.2,p.1)

theorem sides_parents {w : Fin N} (hw : w ∉ D.input) :
    D.parents w = {(sides K w).1,(sides K w).2} := by
  by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using unoriented_parents (D:=D) hw
  · simpa [sides,h,Finset.pair_comm] using unoriented_parents (D:=D) hw

theorem sides_sorted (w : Fin N) : raw K (sides K w).1 ≤ raw K (sides K w).2 := by
  by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using h
  · simpa [sides,h] using le_of_not_ge h

noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)

private theorem op_value {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
    D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
      else D.value P (sides K w).1 && D.value P (sides K w).2 := by
  rw [D.gateValue P w hw, sides_parents K hw]
  cases D.isOr w <;> simp

theorem reading_gate {w : Fin N} (hw : w ∉ D.input) :
    reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
      else reading K (sides K w).1 &&& reading K (sides K w).2 := by
  cases form : D.isOr w
  · change reading K w = reading K _ &&& reading K _
    simp only [reading,←packed_and]
    apply congrArg packed
    funext r c
    simpa only [form,Bool.false_eq_true,ite_false] using op_value K hw {K.row r,K.col c}
  · change reading K w = reading K _ ||| reading K _
    simp only [reading,←packed_or]
    apply congrArg packed
    funext r c
    simpa only [form,ite_true] using op_value K hw {K.row r,K.col c}

theorem raw_or {w : Fin N} (hw : w ∉ D.input) (isOr : D.isOr w = true) :
    raw K w = raw K (sides K w).1 ||| raw K (sides K w).2 := by
  simp only [raw,←packed_or]
  congr 1
  funext r c
  simp only [op_value K hw,isOr,ite_true]
  ac_rfl

end PWir

namespace Endp
open SparseFoundation.Group4.Fanout
open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem exactFanout (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) (w : Fin N) :
    D.outdeg w - 1 = if w ∈ T then 1 else 0 := by
  classical
  have fee (v : Fin N) : (if v ∈ T then 1 else 0) ≤ D.outdeg v - 1 := by
    split_ifs with hv
    · have := branch v hv
      omega
    · omega
  apply Nat.le_antisymm _ (fee w)
  by_contra! greater
  have more := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin N)))
    (f := fun v => if v ∈ T then 1 else 0) (g := fun v => D.outdeg v - 1)
    (fun v _ => fee v) ⟨w, mem_univ w, greater⟩
  have total : (∑ v : Fin N, if v ∈ T then 1 else 0) = T.card := by simp
  rw [total] at more
  change T.card < S.excess at more
  omega

theorem excessSaturated (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∀ w ∈ T, D.outdeg w = 2) ∧ (∀ w ∉ T, D.outdeg w ≤ 1) := by
  constructor
  · intro w hw
    have e := exactFanout S T spends branch w
    simp [hw] at e
    omega
  · intro w hw
    have e := exactFanout S T spends branch w
    simp [hw] at e
    omega

theorem joinsAndBoundary (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
    (J : Finset (Fin N)) (joins : ∀ w ∈ J, w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + (S.active x ∩ T).card := by
  classical
  let A := S.active x
  let L := leaving D.parents A
  have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A, q ∈ D.parents v := by simp [L,leaving]
  have root : x ∈ A := by simp [A, OrderedCircuit.Sparse.active, D.inputValue _ _ hx]
  have tally := sum_le_sum (s := (univ : Finset (Fin N)))
    (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
        (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
      intro v _
      by_cases hv : v ∈ A.erase x
      · have va := mem_of_mem_erase hv
        have notL : v ∉ L := fun h => ((memL v).mp h).1 va
        by_cases j : v ∈ J
        · simpa [hv,j,notL] using (joins v j).2
        · have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
          simpa [hv,j,notL] using pos
      · have nj : v ∉ J := fun j => hv (joins v j).1
        by_cases lv : v ∈ L
        · obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
          have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
          simpa [hv,nj,lv] using pos
        · simp [hv,nj,lv])
  simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A, D.outdeg w at tally
  have total : (∑ w ∈ A, D.outdeg w) ≤ A.card + (A ∩ T).card := by
    calc
      _ ≤ ∑ w ∈ A, (1 + (if w ∈ T then 1 else 0)) := by
        apply sum_le_sum
        intro w _
        have e := exactFanout S T spends branch w
        omega
      _ = _ := by simp [sum_add_distrib]
  have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + (A ∩ T).card
  omega

theorem singletonHeredity {x y a h : Fin N} (trigger : D.value {y} (D.endWire x) = true)
    (parent : a ∈ D.parents h) (isAnd : D.isOr h = false)
    (active : D.value {x} a = true) : D.value {y} a = true := by
  classical
  by_cases path : D.orPath x a
  · rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,hb⟩
    · rwa [eq]
    · have hb' := D.unique_user hb.1 parent
      have impossible := hb.2
      rw [← hb', isAnd] at impossible
      contradiction
  · have sup : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
    have sup' : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
    have eq : D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x) := by
      rw [D.value_mono sup' _ trigger, trigger]
    have same := D.stable_off_end (P := {x,y}) (Q := {y}) (D.end_spec x)
      (fun z _ ne => by simp [ne]) eq path
    exact same ▸ D.value_mono sup _ active

end Endp

namespace PWir
open SparseFoundation.Group4.Fanout
open SparseFoundation.Group4.Finite
open BScr.Target Endp

def physical (m : Matching) (b : Nat) : Nat := packed (fun r c =>
  b.testBit (locate (classes m) r.val) || b.testBit (locate (classes m) (6+c.val)))

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem parent_class_value {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
    (i : Fin 12) :
    D.value {K.wire i} w = D.value {K.numbered.classWire (K.classIndex i)} w := by
  apply Bool.eq_iff_iff.mpr
  have ends := K.classRaw_end i
  change D.endWire (K.numbered.classWire (K.classIndex i)) = D.endWire (K.wire i) at ends
  constructor
  · apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
    rw [←ends]
    exact S.own_end (K.numbered.classWire_raw _)
  · apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
    rw [ends]
    exact S.own_end (K.wire_input i)

theorem raw_of_mask {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
    (b : Nat) (spec : ∀ v : K.Class, b.testBit v.val = D.value {K.numbered.classWire v} w) :
    raw K w = physical K.matching b := by
  unfold raw physical
  apply congrArg packed
  funext r c
  have x := (parent_class_value K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.classIndex (Fin.castAdd 6 r))).symm
  have y := (parent_class_value K parent isAnd (Fin.natAdd 6 c)).trans (spec (K.classIndex (Fin.natAdd 6 c))).symm
  exact congrArg₂ (· || ·) x y

end PWir

namespace POrd
inductive Shape where
  | zero | left | right | both | either
  deriving DecidableEq
def Shape.word (a b : Nat) : Shape → Nat
  | .zero => 0
  | .left => a
  | .right => b
  | .both => a &&& b
  | .either => a ||| b
def combine : Bool → Shape → Shape → Shape
  | false, .zero, .zero => .zero
  | false, .zero, .left => .zero
  | false, .zero, .right => .zero
  | false, .zero, .both => .zero
  | false, .zero, .either => .zero
  | false, .left, .zero => .zero
  | false, .left, .left => .left
  | false, .left, .right => .both
  | false, .left, .both => .both
  | false, .left, .either => .left
  | false, .right, .zero => .zero
  | false, .right, .left => .both
  | false, .right, .right => .right
  | false, .right, .both => .both
  | false, .right, .either => .right
  | false, .both, .zero => .zero
  | false, .both, .left => .both
  | false, .both, .right => .both
  | false, .both, .both => .both
  | false, .both, .either => .both
  | false, .either, .zero => .zero
  | false, .either, .left => .left
  | false, .either, .right => .right
  | false, .either, .both => .both
  | false, .either, .either => .either
  | true, .zero, .zero => .zero
  | true, .zero, .left => .left
  | true, .zero, .right => .right
  | true, .zero, .both => .both
  | true, .zero, .either => .either
  | true, .left, .zero => .left
  | true, .left, .left => .left
  | true, .left, .right => .either
  | true, .left, .both => .left
  | true, .left, .either => .either
  | true, .right, .zero => .right
  | true, .right, .left => .either
  | true, .right, .right => .right
  | true, .right, .both => .right
  | true, .right, .either => .either
  | true, .both, .zero => .both
  | true, .both, .left => .left
  | true, .both, .right => .right
  | true, .both, .both => .both
  | true, .both, .either => .either
  | true, .either, .zero => .either
  | true, .either, .left => .either
  | true, .either, .right => .either
  | true, .either, .both => .either
  | true, .either, .either => .either

theorem combine_word (op : Bool) (a b : Nat) (x y : Shape) :
    (combine op x y).word a b = if op then x.word a b ||| y.word a b
      else x.word a b &&& y.word a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases op <;> cases x <;> cases y <;>
    simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
  all_goals cases a.testBit i <;> cases b.testBit i <;> decide

private theorem asShape {ws : List Nat} {a b w : Nat} (raw : ∀ v ∈ ws, v = a ∨ v = b)
    (h : Closure ws w) : ∃ k : Shape, w = k.word a b := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | prev m => rcases raw _ m with rfl | rfl
              · exact ⟨.left,rfl⟩
              · exact ⟨.right,rfl⟩
  | join _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine true x y,(combine_word true a b x y).symm⟩
  | meet _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine false x y,(combine_word false a b x y).symm⟩

def small : List Nat → List Nat
  | [] => [0]
  | [a] => [0,a]
  | a::b::_ => [0,a,b,a &&& b,a ||| b]

theorem in_small {ws : List Nat} (len : ws.length ≤ 2) {w : Nat} (h : Closure ws w) :
    w ∈ small ws := by
  rcases ws with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · obtain ⟨k,hk⟩ := asShape (a:=0) (b:=0) (by simp) h
    cases k <;> simpa [small,Shape.word] using hk
  · obtain ⟨k,hk⟩ := asShape (a:=a) (b:=a) (by simp) h
    cases k <;> simp_all [small,Shape.word]
  · have tl : tail = [] := by simpa using len
    subst tail
    obtain ⟨k,rfl⟩ := asShape (a:=a) (b:=b) (by simp) h
    cases k <;> simp [small,Shape.word]

def completions : List Pair → List (List Nat)
  | [] => [[]]
  | (a,b)::older => (completions older).flatMap fun ws =>
      (small ws).flatMap fun u => (small ws).map fun v => (((a ||| u) &&& (b ||| v))::ws)

theorem Generated.length_eq {rs : List Pair} {ws : List Nat} (g : Generated rs ws) :
    ws.length = rs.length := by induction g <;> simp_all

theorem Generated.in_completions {rs : List Pair} {ws : List Nat} (g : Generated rs ws)
    (len : rs.length ≤ 3) : ws ∈ completions rs := by
  induction g with
  | nil => simp [completions]
  | @gate old ws a b u v h hu hv ih =>
    have prev : old.length ≤ 2 := by simp only [List.length_cons] at len; omega
    have bound : ws.length ≤ 2 := h.length_eq ▸ prev
    apply List.mem_flatMap.mpr
    refine ⟨ws,ih (by omega),List.mem_flatMap.mpr ?_⟩
    exact ⟨u,in_small bound hu,List.mem_map.mpr ⟨v,in_small bound hv,rfl⟩⟩

def flatCheck (words : List Nat) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 2502750519 p && !Nat.testBit 2502750519 n &&
    words.all fun w => !w.testBit p || w.testBit n

theorem flat_excludes {ws : List Nat} {tag : Nat} (h : flatCheck ws tag = true) :
    ¬ Closure ws 2502750519 := by
  intro out
  simp only [flatCheck,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨yes,no⟩,all⟩ := h
  have inc := out.monoAt (p := tag/36) (n := tag % 36) (fun x hx on => by simpa [on] using all x hx) yes
  simp_all

end POrd

namespace POrd
theorem Closure.monoList {ws1 ws2 : List Nat} (hsub : ∀ x ∈ ws1, x ∈ ws2) {w : Nat}
    (h : Closure ws1 w) : Closure ws2 w := by
  induction h with
  | zero => exact .zero
  | prev m => exact .prev (hsub _ m)
  | join _ _ ha hb => exact .join ha hb
  | meet _ _ ha hb => exact .meet ha hb

def lineMask (i : Nat) : Nat :=
  if i < 6 then 63 <<< (6 * i) else 1090785345 <<< (i - 6)

def hasLine (w i : Nat) : Bool :=
  (w &&& lineMask i) == lineMask i

theorem lineMask_bit : ∀ (i : Fin 12) (r c : Fin 6),
    (lineMask i.val).testBit (6 * r.val + c.val) =
      if i.val < 6 then decide (r.val = i.val) else decide (6 + c.val = i.val) := by
  decide +kernel

theorem lineMask_lt : ∀ (i : Fin 12), lineMask i.val < 2 ^ 36 := by
  decide +kernel

theorem lineMask_ne_zero : ∀ (i : Fin 12), lineMask i.val ≠ 0 := by
  decide +kernel

theorem testBit_of_lt_pow {x k : Nat} (h : x < 2 ^ k) : x.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

def small3Masks : List Nat :=
  [0, 128, 136, 160, 192, 168, 200, 224, 232, 170, 204, 240, 234, 236, 248, 238, 250, 252, 254]

def eval3 (a b c m : Nat) : Nat :=
  (if m.testBit 1 then a else 0) |||
  (if m.testBit 2 then b else 0) |||
  (if m.testBit 3 then a &&& b else 0) |||
  (if m.testBit 4 then c else 0) |||
  (if m.testBit 5 then a &&& c else 0) |||
  (if m.testBit 6 then b &&& c else 0) |||
  (if m.testBit 7 then a &&& b &&& c else 0)

def bitIdx3 (x y z : Bool) : Nat :=
  (if x then 1 else 0) + (if y then 2 else 0) + (if z then 4 else 0)

private theorem ite_testBit (p : Bool) (x k : Nat) :
    (if p = true then x else 0).testBit k = if p = true then x.testBit k else false := by
  cases p <;> simp

private theorem eval3_bit_all :
    small3Masks.all (fun m =>
      [false, true].all fun x => [false, true].all fun y => [false, true].all fun z =>
        (((if m.testBit 1 = true then x else false) ||
          (if m.testBit 2 = true then y else false) ||
          (if m.testBit 3 = true then x && y else false) ||
          (if m.testBit 4 = true then z else false) ||
          (if m.testBit 5 = true then x && z else false) ||
          (if m.testBit 6 = true then y && z else false) ||
          (if m.testBit 7 = true then x && y && z else false)) == m.testBit (bitIdx3 x y z))) = true := by
  decide +kernel

private theorem mem_bool2 (b : Bool) : b ∈ [false, true] := by cases b <;> simp

private theorem eval3_bit_aux {m : Nat} (hm : m ∈ small3Masks) (x y z : Bool) :
    ((if m.testBit 1 = true then x else false) ||
     (if m.testBit 2 = true then y else false) ||
     (if m.testBit 3 = true then x && y else false) ||
     (if m.testBit 4 = true then z else false) ||
     (if m.testBit 5 = true then x && z else false) ||
     (if m.testBit 6 = true then y && z else false) ||
     (if m.testBit 7 = true then x && y && z else false)) = m.testBit (bitIdx3 x y z) := by
  have h1 := List.all_eq_true.mp eval3_bit_all m hm
  have h2 := List.all_eq_true.mp h1 x (mem_bool2 x)
  have h3 := List.all_eq_true.mp h2 y (mem_bool2 y)
  exact beq_iff_eq.mp (List.all_eq_true.mp h3 z (mem_bool2 z))

private theorem small3Masks_closed :
    small3Masks.all (fun m1 => small3Masks.all (fun m2 =>
      small3Masks.contains (m1 ||| m2) && small3Masks.contains (m1 &&& m2))) = true := by
  decide +kernel

theorem eval3_testBit {m : Nat} (hm : m ∈ small3Masks) (a b c k : Nat) :
    (eval3 a b c m).testBit k = m.testBit (bitIdx3 (a.testBit k) (b.testBit k) (c.testBit k)) := by
  have h := eval3_bit_aux hm (a.testBit k) (b.testBit k) (c.testBit k)
  simpa only [eval3, Nat.testBit_or, Nat.testBit_and, ite_testBit] using h

private theorem eval3_zero (a b c : Nat) : eval3 a b c 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [eval3_testBit (by decide : 0 ∈ small3Masks)]; simp

private theorem eval3_a (a b c : Nat) : eval3 a b c 170 = a := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [eval3_testBit (by decide : 170 ∈ small3Masks)]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

private theorem eval3_b (a b c : Nat) : eval3 a b c 204 = b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [eval3_testBit (by decide : 204 ∈ small3Masks)]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

private theorem eval3_c (a b c : Nat) : eval3 a b c 240 = c := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [eval3_testBit (by decide : 240 ∈ small3Masks)]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

private theorem eval3_or {m1 m2 : Nat} (h1 : m1 ∈ small3Masks) (h2 : m2 ∈ small3Masks) (a b c : Nat) :
    eval3 a b c m1 ||| eval3 a b c m2 = eval3 a b c (m1 ||| m2) := by
  have h12 : (m1 ||| m2) ∈ small3Masks := by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp small3Masks_closed m1 h1) m2 h2
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, eval3_testBit h1, eval3_testBit h2, eval3_testBit h12, Nat.testBit_or]

private theorem eval3_and {m1 m2 : Nat} (h1 : m1 ∈ small3Masks) (h2 : m2 ∈ small3Masks) (a b c : Nat) :
    eval3 a b c m1 &&& eval3 a b c m2 = eval3 a b c (m1 &&& m2) := by
  have h12 : (m1 &&& m2) ∈ small3Masks := by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp small3Masks_closed m1 h1) m2 h2
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).2
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, eval3_testBit h1, eval3_testBit h2, eval3_testBit h12, Nat.testBit_and]

private theorem asMask3 {ws : List Nat} {a b c w : Nat}
    (raw : ∀ v ∈ ws, v = a ∨ v = b ∨ v = c) (h : Closure ws w) :
    ∃ m ∈ small3Masks, w = eval3 a b c m := by
  induction h with
  | zero => exact ⟨0, by decide, (eval3_zero a b c).symm⟩
  | prev mem =>
    rcases raw _ mem with rfl | rfl | rfl
    · exact ⟨170, by decide, (eval3_a _ b c).symm⟩
    · exact ⟨204, by decide, (eval3_b a _ c).symm⟩
    · exact ⟨240, by decide, (eval3_c a b _).symm⟩
  | join _ _ ih1 ih2 =>
    obtain ⟨m1, hm1, rfl⟩ := ih1
    obtain ⟨m2, hm2, rfl⟩ := ih2
    have h12 : (m1 ||| m2) ∈ small3Masks := by
      have hc := List.all_eq_true.mp (List.all_eq_true.mp small3Masks_closed m1 hm1) m2 hm2
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1
    exact ⟨m1 ||| m2, h12, eval3_or hm1 hm2 a b c⟩
  | meet _ _ ih1 ih2 =>
    obtain ⟨m1, hm1, rfl⟩ := ih1
    obtain ⟨m2, hm2, rfl⟩ := ih2
    have h12 : (m1 &&& m2) ∈ small3Masks := by
      have hc := List.all_eq_true.mp (List.all_eq_true.mp small3Masks_closed m1 hm1) m2 hm2
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).2
    exact ⟨m1 &&& m2, h12, eval3_and hm1 hm2 a b c⟩

def fast3List (base a b c : Nat) : List Nat :=
  let ab := a &&& b; let ac := a &&& c; let bc := b &&& c; let abc := ab &&& c
  [base, abc, ab, ac, bc, ab ||| ac, ab ||| bc, ac ||| bc, ab ||| ac ||| bc,
   a, b, c, a ||| bc, b ||| ac, c ||| ab, a ||| b, a ||| c, b ||| c, a ||| b ||| c]

private theorem fast3_eq_eval3 (base a b c : Nat) (ha : base ||| a = a) (hb : base ||| b = b) (hc : base ||| c = c) :
    fast3List base a b c = small3Masks.map (fun m => base ||| eval3 a b c m) := by
  have hbit (k : Nat) : base.testBit k = true → a.testBit k = true ∧ b.testBit k = true ∧ c.testBit k = true := by
    intro hk
    exact ⟨by rw [← ha, Nat.testBit_or, hk]; rfl, by rw [← hb, Nat.testBit_or, hk]; rfl, by rw [← hc, Nat.testBit_or, hk]; rfl⟩
  simp only [fast3List, small3Masks, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_and]
    rw [eval3_testBit (by decide)]
    by_cases hk : base.testBit k = true
    · obtain ⟨h1, h2, h3⟩ := hbit k hk; simp [hk, h1, h2, h3, bitIdx3]
    · have hf : base.testBit k = false := Bool.eq_false_iff.mpr hk
      rw [hf]; cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

private def dedupNatAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if seen.contains x then dedupNatAux seen xs else x :: dedupNatAux (x :: seen) xs

private theorem dedupNatAux_length_le : ∀ (seen xs : List Nat), (dedupNatAux seen xs).length ≤ xs.length
  | _, [] => Nat.le_refl 0
  | seen, x :: xs => by
    unfold dedupNatAux; split
    · exact Nat.le_trans (dedupNatAux_length_le seen xs) (Nat.le_succ _)
    · exact Nat.succ_le_succ (dedupNatAux_length_le (x :: seen) xs)

private theorem dedupNatAux_mem : ∀ (seen xs : List Nat) {a : Nat}, a ∈ xs → a ∉ seen → a ∈ dedupNatAux seen xs
  | _, [], _, h, _ => by cases h
  | seen, x :: xs, a, h, hns => by
    unfold dedupNatAux
    cases hc : seen.contains x
    · simp only [Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact List.mem_cons_self
      · by_cases hax : a = x
        · subst hax; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (dedupNatAux_mem (x :: seen) xs hxs (fun hm => (List.mem_cons.mp hm).elim hax hns))
    · simp only [ite_true]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact (hns (List.contains_iff_mem.mp hc)).elim
      · exact dedupNatAux_mem seen xs hxs hns

private theorem dedupNatAux_sub : ∀ (seen xs : List Nat) {a : Nat}, a ∈ dedupNatAux seen xs → a ∈ xs
  | _, [], _, h => by cases h
  | seen, x :: xs, a, h => by
    unfold dedupNatAux at h; split at h
    · exact List.mem_cons_of_mem _ (dedupNatAux_sub seen xs h)
    · rcases List.mem_cons.mp h with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupNatAux_sub (x :: seen) xs hxs)

def closeBase (base : Nat) (ws : List Nat) : List Nat :=
  let gs := dedupNatAux [] ((ws.map (base ||| ·)).filter (· != base))
  match gs with
  | [] => [base]
  | [x] => [base, x]
  | [x, y] => ([base, x, y, x &&& y, x ||| y]).eraseDups
  | a :: b :: c :: _ => (fast3List base a b c).eraseDups

private theorem or_dist_or (b x y : Nat) : b ||| (x ||| y) = (b ||| x) ||| (b ||| y) := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
  cases b.testBit k <;> cases x.testBit k <;> cases y.testBit k <;> rfl

private theorem or_dist_and (b x y : Nat) : b ||| (x &&& y) = (b ||| x) &&& (b ||| y) := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or, Nat.testBit_and]
  cases b.testBit k <;> cases x.testBit k <;> cases y.testBit k <;> rfl

private theorem or_idem_left (b x : Nat) : b ||| (b ||| x) = b ||| x := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
  cases b.testBit k <;> cases x.testBit k <;> rfl

private theorem closure_or_base (base : Nat) {ws : List Nat} {w : Nat} (h : Closure ws w) :
    ∃ u, Closure (dedupNatAux [] ((ws.map (base ||| ·)).filter (· != base))) u ∧ base ||| w = base ||| u := by
  induction h with
  | zero => exact ⟨0, .zero, rfl⟩
  | @prev v hv =>
    by_cases hb : base ||| v = base
    · exact ⟨0, .zero, by simpa using hb⟩
    · exact ⟨base ||| v, .prev (dedupNatAux_mem [] _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v, hv, rfl⟩, bne_iff_ne.mpr hb⟩) (by simp)), (or_idem_left base v).symm⟩
  | @join x y _ _ ih1 ih2 =>
    obtain ⟨u1, cu1, e1⟩ := ih1; obtain ⟨u2, cu2, e2⟩ := ih2
    exact ⟨u1 ||| u2, .join cu1 cu2, by rw [or_dist_or, e1, e2, ← or_dist_or]⟩
  | @meet x y _ _ ih1 ih2 =>
    obtain ⟨u1, cu1, e1⟩ := ih1; obtain ⟨u2, cu2, e2⟩ := ih2
    exact ⟨u1 &&& u2, .meet cu1 cu2, by rw [or_dist_and, e1, e2, ← or_dist_and]⟩

private theorem in_closeBase (base : Nat) {ws : List Nat} (hlen : ws.length ≤ 3) {w : Nat} (h : Closure ws w) :
    base ||| w ∈ closeBase base ws := by
  obtain ⟨u, cu, heq⟩ := closure_or_base base h
  rw [heq]
  unfold closeBase
  generalize hgs : dedupNatAux [] ((ws.map (base ||| ·)).filter (· != base)) = gs
  have hbase_mem : ∀ v ∈ gs, base ||| v = v := by
    intro v hv; rw [← hgs] at hv
    have hm := (List.mem_filter.mp (dedupNatAux_sub [] _ hv)).1
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    exact or_idem_left base x
  have hgs_len : gs.length ≤ 3 := by
    rw [← hgs]
    have h1 := dedupNatAux_length_le [] ((ws.map (base ||| ·)).filter (· != base))
    have h2 := List.length_filter_le (· != base) (ws.map (base ||| ·))
    simp only [List.length_map] at h2; omega
  rw [hgs] at cu
  rcases gs with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
  · have hu := in_small (by simp) cu; simp [small] at hu; subst hu; simp
  · have hu := in_small (by simp) cu; simp [small] at hu
    have hx := hbase_mem x List.mem_cons_self
    rcases hu with rfl | rfl
    · simp
    · rw [hx]; simp
  · have hu := in_small (by simp) cu; simp [small] at hu
    have hx := hbase_mem x List.mem_cons_self
    have hy := hbase_mem y (List.mem_cons_of_mem _ List.mem_cons_self)
    apply List.mem_eraseDups.mpr
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [hx]; simp
    · rw [hy]; simp
    · rw [or_dist_and, hx, hy]; simp
    · rw [or_dist_or, hx, hy]; simp
  · have hnil : tail = [] := by cases tail with | nil => rfl | cons _ _ => simp only [List.length_cons] at hgs_len; omega
    subst hnil
    have hx := hbase_mem x List.mem_cons_self
    have hy := hbase_mem y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz := hbase_mem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨m, hm, rfl⟩ := asMask3 (a := x) (b := y) (c := z) (by intro v hv; simp at hv; exact hv) cu
    apply List.mem_eraseDups.mpr
    rw [fast3_eq_eval3 base x y z hx hy hz]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩

abbrev Item := Nat × Option Nat

def lineCount : List Pair → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, i => (if hasLine a i then 1 else 0) + (if hasLine b i then 1 else 0) + lineCount rest i

def candModes (future : List Pair) : List (Option Nat) :=
  none :: ((List.range 12).filter (fun i => decide (2 ≤ lineCount future i))).map some

inductive SplitStep (a b : Nat) : List Item → List Item → List Nat → List Nat → Prop where
  | nil : SplitStep a b [] [] [] []
  | keepNone {w rest rest' L R} : SplitStep a b rest rest' L R →
      SplitStep a b ((w, none) :: rest) ((w, none) :: rest') L R
  | takeL {w rest rest' L R} : SplitStep a b rest rest' L R →
      SplitStep a b ((w, none) :: rest) rest' (w :: L) R
  | takeR {w rest rest' L R} : SplitStep a b rest rest' L R →
      SplitStep a b ((w, none) :: rest) rest' L (w :: R)
  | viaLine {w i rest rest' L R} : SplitStep a b rest rest' L R →
      SplitStep a b ((w, some i) :: rest) ((w, some i) :: rest')
        (if hasLine a i then w :: L else L) (if hasLine b i then w :: R else R)

def splitChoices (a b : Nat) : List Item → List (List Item × List Nat × List Nat)
  | [] => [([], [], [])]
  | (w, none) :: rest =>
    (splitChoices a b rest).flatMap fun (r', L, R) =>
      [ ((w, none) :: r', L, R), (r', w :: L, R), (r', L, w :: R) ]
  | (w, some i) :: rest =>
    (splitChoices a b rest).map fun (r', L, R) =>
      ((w, some i) :: r',
       if hasLine a i then w :: L else L,
       if hasLine b i then w :: R else R)

theorem SplitStep.lengths {a b : Nat} {it it' : List Item} {L R : List Nat}
    (h : SplitStep a b it it' L R) :
    it'.length ≤ it.length ∧ L.length ≤ it.length ∧ R.length ≤ it.length := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | keepNone _ ih => simp only [List.length_cons]; omega
  | takeL _ ih => simp only [List.length_cons]; omega
  | takeR _ ih => simp only [List.length_cons]; omega
  | viaLine _ ih =>
    simp only [List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem SplitStep.in_choices {a b : Nat} {it it' : List Item} {L R : List Nat}
    (h : SplitStep a b it it' L R) : (it', L, R) ∈ splitChoices a b it := by
  induction h with
  | nil => exact List.mem_cons_self
  | @keepNone w rest rest' L R _ ih =>
    exact List.mem_flatMap.mpr ⟨(rest', L, R), ih, List.mem_cons_self⟩
  | @takeL w rest rest' L R _ ih =>
    exact List.mem_flatMap.mpr ⟨(rest', L, R), ih, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | @takeR w rest rest' L R _ ih =>
    exact List.mem_flatMap.mpr ⟨(rest', L, R), ih, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | @viaLine w i rest rest' L R _ ih =>
    exact List.mem_map.mpr ⟨(rest', L, R), ih, rfl⟩

def pruneItems (future : List Pair) (items : List Item) : List Item :=
  items.filter fun (_, md) => match md with | none => true | some i => lineCount future i != 0

theorem lineCount_mem_side {ps : List Pair} {p : Pair} {i : Nat} (h : p ∈ ps)
    (hs : hasLine p.1 i = true ∨ hasLine p.2 i = true) : 1 ≤ lineCount ps i := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · rcases hs with h1 | h2
      · simp [lineCount, h1]; omega
      · simp [lineCount, h2]; omega
    · have := ih hrest; simp only [lineCount]; omega

theorem lineCount_two_same {ps : List Pair} {p : Pair} {i : Nat} (h : p ∈ ps)
    (h1 : hasLine p.1 i = true) (h2 : hasLine p.2 i = true) : 2 ≤ lineCount ps i := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · simp [lineCount, h1, h2]
    · have := ih hrest; simp only [lineCount]; omega

theorem pruneItems_cons_none (ps : List Pair) (w : Nat) (its : List Item) :
    pruneItems ps ((w, none) :: its) = (w, none) :: pruneItems ps its := by
  simp [pruneItems]

theorem pruneItems_cons_some (ps : List Pair) (w i : Nat) (its : List Item) :
    pruneItems ps ((w, some i) :: its) =
      if (lineCount ps i != 0) = true then (w, some i) :: pruneItems ps its else pruneItems ps its := by
  simp only [pruneItems, List.filter_cons]

def outWords (items : List Item) : List Nat :=
  items.filterMap fun (w, md) => if md == none then some w else none

def stepStates (a b : Nat) (future : List Pair) (states : List (List Item)) : List (List Item) :=
  let modes := candModes future
  let raw := states.flatMap fun items =>
    (splitChoices a b items).flatMap fun (items', L, R) =>
      let it2 := pruneItems future items'
      let aL := closeBase a L
      let bR := closeBase b R
      let nws := (aL.flatMap fun x => bR.map fun y => x &&& y).eraseDups
      nws.flatMap fun nw => modes.map fun md => (nw, md) :: it2
  raw.eraseDups

def restrictedRun : List Pair → List (List Item) → List (List Item)
  | [], states => states
  | (a, b) :: future, states => restrictedRun future (stepStates a b future states)

def restrictedOuts (ord : List Pair) : List (List Nat) :=
  ((restrictedRun ord [[]]).map outWords).eraseDups

inductive RestrictedExec : List Pair → List Item → List Item → Prop where
  | nil {st} : RestrictedExec [] st st
  | cons {a b future st st' L R x y md final} :
      SplitStep a b st st' L R →
      Closure L x →
      Closure R y →
      md ∈ candModes future →
      RestrictedExec future (((a ||| x) &&& (b ||| y), md) :: pruneItems future st') final →
      RestrictedExec ((a, b) :: future) st final

theorem RestrictedExec.in_run {ord : List Pair} {st final : List Item}
    (h : RestrictedExec ord st final) :
    ∀ (states : List (List Item)), st ∈ states → st.length + ord.length ≤ 4 →
      final ∈ restrictedRun ord states := by
  induction h with
  | nil => intro states hst _; exact hst
  | @cons a b future st st' L R x y md final hsp hx hy hmd _ ih =>
    intro states hst hlen
    have hsz := hsp.lengths
    have hL3 : L.length ≤ 3 := by simp only [List.length_cons] at hlen; omega
    have hR3 : R.length ≤ 3 := by simp only [List.length_cons] at hlen; omega
    have hpr : (pruneItems future st').length ≤ st'.length := List.length_filter_le _ _
    apply ih (stepStates a b future states)
    · unfold stepStates
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨st, hst, List.mem_flatMap.mpr ⟨(st', L, R), hsp.in_choices, ?_⟩⟩
      apply List.mem_flatMap.mpr
      refine ⟨(a ||| x) &&& (b ||| y), ?_, List.mem_map.mpr ⟨md, hmd, rfl⟩⟩
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨a ||| x, in_closeBase a hL3 hx, List.mem_map.mpr ⟨b ||| y, in_closeBase b hR3 hy, rfl⟩⟩
    · simp only [List.length_cons] at hlen ⊢; omega

theorem RestrictedExec.in_outs {ord : List Pair} {final : List Item}
    (h : RestrictedExec ord [] final) (hlen : ord.length ≤ 4) :
    outWords final ∈ restrictedOuts ord := by
  unfold restrictedOuts
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨final, h.in_run [[]] List.mem_cons_self (by simpa using hlen), rfl⟩

inductive Cert where
  | single : Nat → Cert
  | multiple : List Nat → Cert
  | restricted : List Nat → Cert

def paired {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => test a b && paired test as bs
  | _, _ => false

theorem paired_sound {α β : Type} {test : α → β → Bool} {xs : List α} {ys : List β}
    (yes : paired test xs ys = true) {a : α} (mem : a ∈ xs) : ∃ b, test a b = true := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons x xs ih =>
    cases ys with
    | nil => simp [paired] at yes
    | cons y ys =>
      simp only [paired, Bool.and_eq_true] at yes
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨y, yes.1⟩
      · exact ih yes.2 rest

def Cert.checkOrd (ord : List Pair) : Cert → Bool
  | .single k => tagCheck ord.reverse k
  | .multiple tags => decide (ord.length ≤ 3) && paired flatCheck (completions ord.reverse) tags
  | .restricted tags => decide (ord.length ≤ 4) && paired flatCheck (restrictedOuts ord) tags

theorem Cert.sound {ord : List Pair} {c : Cert} (yes : c.checkOrd ord = true)
    {ws : List Nat} (g : Generated ord.reverse ws) (hc : Closure ws 2502750519)
    {final : List Item} (gr : RestrictedExec ord [] final) (hcr : Closure (outWords final) 2502750519) : False := by
  cases c with
  | single k => exact tag_excludes yes g hc
  | multiple tags =>
    simp only [checkOrd, Bool.and_eq_true, decide_eq_true_eq] at yes
    have hlen : ord.reverse.length ≤ 3 := by simpa using yes.1
    obtain ⟨tag, ok⟩ := paired_sound yes.2 (g.in_completions hlen)
    exact flat_excludes ok hc
  | restricted tags =>
    simp only [checkOrd, Bool.and_eq_true, decide_eq_true_eq] at yes
    obtain ⟨tag, ok⟩ := paired_sound yes.2 (gr.in_outs yes.1)
    exact flat_excludes ok hcr

structure FamRow where
  family : List Pair
  certs : List Cert

def FamRow.check (r : FamRow) : Bool :=
  paired (fun order c => c.checkOrd order) r.family.permutations' r.certs

theorem FamRow.excludes {r : FamRow} (yes : r.check = true) {order : List Pair}
    (perm : order.Perm r.family) {ws : List Nat} (g : Generated order.reverse ws) (hc : Closure ws 2502750519)
    {final : List Item} (gr : RestrictedExec order [] final) (hcr : Closure (outWords final) 2502750519) : False := by
  obtain ⟨c, h⟩ := paired_sound yes (List.mem_permutations'.mpr perm)
  exact Cert.sound h g hc gr hcr



private def familyBatch0 : List FamRow := [
⟨[(262080,4363141380),(16773120,11998638795),(1056964671,22906492245),(37086701730,67645734975)],[.single 71,.single 71,.single 71,.single 71,.single 71,.single 71,.single 71,.single 71,.single 215,.single 215,.single 215,.single 215,.single 1151,.single 1151,.single 1151,.single 1151,.restricted [71,71,71,39,39,39,1119,435,471,71,71,71,71,71,71,39,39,39,39,39,39,291,1119,291,291,435,471,183,183,183,183,183,183,71,71,39,39,291,291,183],.restricted [71,71,71,71,71,71,71,71,71,39,39,39,39,39,39,39,39,39,1119,435,471,291,1119,291,291,435,471,71,71,39,39,291,291,183,183,183,183,183,183,183],.restricted [71,71,71,71,71,71,71,71,71,39,39,39,39,39,39,39,39,39,1119,291,1119,435,471,291,435,291,471,71,71,39,39,651,471,71,39,651,183,183,183,183,183,183,183,183,183,183,183],.restricted [71,3,3,71,3,3,71,3,3,39,3,3,39,3,3,39,3,3,71,3,39,3,1119,435,651,471,183,3,3,183,183,3,183,3,3,3,183,3,3,3,3],.restricted [71,3,71,39,183,3,39,3,75,71,3,71,39,183,3,39,3,75,71,3,71,39,183,3,39,3,75,1119,75,291,75,291,75,71,39,183,1119,75,75,75],.restricted [71,3,71,71,3,71,71,3,71,39,183,3,39,3,75,39,183,3,39,3,75,39,183,3,39,3,75,71,39,183,1119,75,291,75,291,75,1119,75,75,75],.restricted [71,71,71,3,71,3,71,3,71,39,183,39,183,39,183,3,39,3,75,3,39,3,75,3,39,3,75,3,3,3,71,71,39,147,39,147,1119,291,291,75,75,75,147,147,75,75,75,147,147,3,3,147],.restricted [71,71,71,3,3,3,3,3,3,39,39,39,3,3,3,3,3,3,71,39,183,3,3,75,71,71,39,39,147,1119,435,651,75,147,147,183,3,3,147,75,147,147,3,3,3,3,147,3]]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem familyBatch0Passed : familyBatch0.all FamRow.check = true := by decide +kernel

private def familyBatch1 : List FamRow := [
⟨[(16773120,11998638795),(1056964671,18543350865),(1057226751,4363141380),(37086701730,67645734975)],[.single 71,.single 71,.single 71,.single 215,.single 71,.single 71,.single 71,.single 215,.single 1151,.single 1151,.restricted [71,71,71,39,39,39,1119,435,471,71,71,71,39,39,39,75,75,75,71,71,71,39,39,39,291,291,291,183,183,75,75,183,183,71,39,75,75,71,71,71,291,291,291,71,71,39,39,291,291,183,71,291,183,183],.restricted [71,3,71,39,183,3,39,3,147,71,3,71,39,75,3,39,3,75,71,3,71,39,75,3,39,3,75,1119,147,75,75,75,75,71,39,183,291,147,75,75,71,3,71,291,147,71,71,39,183,39,147,291,147,147,71,3,71,183,3,147,291,147,147,147],.single 1151,.single 1151,.restricted [71,71,71,39,39,39,1119,435,651,3,3,3,3,3,3,3,3,3,71,71,71,39,39,39,1119,435,651,183,183,3,3,183,183,71,71,39,39,147,147,147,147,183,3,183,147,35,35,35,867,435,651,147,147,147,183,183,183],.restricted [71,71,71,39,183,39,75,39,75,3,71,3,71,3,71,3,3,39,147,3,3,39,75,3,3,39,75,1119,75,3,147,3,75,71,39,183,1119,35,35,35,147,75,75,867,75,183,75,75,75],.single 1151,.restricted [71,3,71,71,3,71,71,3,71,39,3,39,39,3,39,39,3,39,1119,3,1119,435,3,435,651,3,651,71,71,39,39,471,471,1119,435,651,471,71,39,471,183,3,183,183,3,183,183,183,183,3,183],.restricted [71,71,71,3,3,3,71,71,71,39,39,39,3,3,3,39,39,39,1119,435,651,3,3,3,1119,435,651,71,71,39,39,147,147,183,183,3,3,183,183,147,147,1119,435,651,147,183,3,183,147,147],.restricted [71,71,71,3,71,3,71,3,71,39,183,39,75,39,75,3,39,3,147,3,39,3,75,3,39,3,75,71,39,183,1119,75,3,147,3,75,1119,1119,75,75,147,75,147,75,75],.single 1151,.restricted [71,71,71,71,71,71,71,71,71,39,39,39,39,39,39,39,39,39,1119,75,291,435,471,75,75,291,291,71,71,39,39,651,75,1119,435,471,651,183,75,183,183,75,183,183,183],.restricted [71,71,71,71,71,71,71,71,71,39,39,39,39,39,39,39,39,39,1119,435,471,75,75,75,291,291,291,71,39,75,183,183,75,75,183,183,75,71,71,39,39,291,291,183,1119,435,471,75],.restricted [71,3,71,71,3,71,71,3,71,39,183,3,39,3,147,39,75,3,39,3,75,39,75,3,39,3,75,71,39,183,1119,147,75,75,75,75,291,71,71,39,183,39,147,291,147,1119,3,147,75,3,147,147,75,75]]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem familyBatch1Passed : familyBatch1.all FamRow.check = true := by decide +kernel

private def familyBatch2 : List FamRow := [
⟨[(16773120,11998638795),(1056964671,22906492245),(37086822370,67713909055)],[.single 71,.single 71,.single 215,.single 1151,.multiple [71,71,323,71,323,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,35,71,35,215,215,323,215,323,215,215,323,215,323,215,215,35,215,35,215,215,323,215,323,215,215,35,215,35,71,323,323,323,323,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35],.multiple [71,71,71,71,71,71,71,71,71,71,215,215,71,215,71,71,71,71,71,71,215,215,71,215,71,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,71,71,71,71,71,71,71,71,71,71,215,215,71,215,71,71,71,71,71,71,215,215,71,215,71,35,35,35,35,35,107,35,35,35,35,35,35,35,35,35,35,35,35,35,35,107,35,35,35,35]]⟩,
⟨[(16773120,11998642123),(1056964671,22906492245),(37086822370,67713909055)],[.single 71,.single 71,.single 215,.single 1151,.multiple [71,71,323,71,323,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,35,71,35,215,215,539,215,539,215,215,539,215,539,215,215,35,215,35,215,215,539,215,539,215,215,35,215,35,71,323,323,323,323,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35],.multiple [71,71,71,71,71,71,71,71,71,71,215,215,71,215,71,71,71,71,71,71,215,215,71,215,71,323,323,323,323,323,323,323,323,323,323,539,539,323,539,323,323,323,323,323,323,539,539,323,539,323,71,71,71,71,71,71,71,71,71,71,215,215,71,215,71,71,71,71,71,71,215,215,71,215,71,35,35,35,35,35,107,35,35,35,35,35,35,35,35,35,35,35,35,35,35,107,35,35,35,35]]⟩,
⟨[(16773120,11998642123),(1056964671,68003648853),(37086822370,67713909055)],[.single 71,.single 71,.single 215,.single 323,.multiple [71,71,323,71,323,71,71,323,71,323,35,35,35,35,35,71,71,323,71,323,35,35,35,35,35,71,71,323,71,323,71,71,323,71,323,35,35,35,35,35,71,71,323,71,323,35,35,35,35,35,215,215,539,215,539,215,215,539,215,539,35,35,35,35,35,215,215,539,215,539,35,35,35,35,35,71,323,323,323,323,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35],.multiple [71,71,71,71,71,71,71,71,71,71,215,215,71,215,71,71,71,71,71,71,215,215,71,215,71,323,323,323,323,323,323,323,323,323,323,539,539,323,539,323,323,323,323,323,323,539,539,323,539,323,35,35,35,35,35,71,35,35,35,35,35,35,35,35,35,35,35,35,35,35,107,35,35,35,35,35,35,35,35,35,107,35,35,35,35,35,35,35,35,35,35,35,35,35,35,107,35,35,35,35]]⟩,
⟨[(1056964671,22906492245),(11998638795,34913384480),(37086822370,67713909055)],[.single 71,.single 71,.single 1151,.single 215,.multiple [71,71,215,71,215,71,71,215,71,215,71,71,71,71,71,71,71,215,71,215,71,71,71,71,71,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,71,71,215,71,215,71,71,215,71,215,71,71,71,71,71,71,71,215,71,215,71,71,71,71,71,35,107,35,35,107,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35],.multiple [71,71,323,71,323,71,71,323,71,323,71,71,35,71,35,71,71,323,71,323,71,71,35,71,35,215,215,323,215,323,215,215,323,215,323,215,215,35,215,35,215,215,323,215,323,215,215,35,215,35,71,71,323,71,323,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35,71,323,323,323,323,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35,71,35,35,35,35]]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem familyBatch2Passed : familyBatch2.all FamRow.check = true := by decide +kernel

private def allRows := familyBatch0 ++ familyBatch1 ++ familyBatch2

private theorem checked : allRows.all FamRow.check = true := by
  simp only [allRows, List.all_append,familyBatch0Passed,familyBatch1Passed,familyBatch2Passed,Bool.and_self]

def families : List (List Pair) := allRows.map FamRow.family

theorem excludes_family {family chronological : List Pair} (hf : family ∈ families)
    (order : chronological.Perm family)
    {words : List Nat} (g : Generated chronological.reverse words) (hc : Closure words 2502750519)
    {final : List Item} (gr : RestrictedExec chronological [] final) (hcr : Closure (outWords final) 2502750519) : False := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
  exact FamRow.excludes (List.all_eq_true.mp checked r hr) order g hc gr hcr
end POrd

namespace PWir
open SparseFoundation.Group4.Fanout
open BScr.Target POrd Finset

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

noncomputable def producers : Finset (Fin N) :=
  univ.filter fun w => w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0)

noncomputable def reverseWires : List (Fin N) := (producers K).sort (· ≥ ·)

noncomputable def chronological : List Pair := ((reverseWires K).map (pairWord K)).reverse

theorem sides_earlier {w : Fin N} (hw : w ∉ D.input) :
    (sides K w).1 < w ∧ (sides K w).2 < w := by
  constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp

theorem enriched (w : Fin N) (history : List (Fin N))
    (covers : ∀ i ∈ producers K, i ≤ w → i ∈ history) :
    ∃ x, Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases input : w ∈ D.input
    · exact ⟨0,.zero,by simp [raw_input K input]⟩
    by_cases used : w ∈ producers K
    · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
    let a := (sides K w).1
    let b := (sides K w).2
    have ea : a < w := (sides_earlier K input).1
    have eb : b < w := (sides_earlier K input).2
    obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
    obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
    cases op : D.isOr w
    · have empty : raw K a = 0 ∧ raw K b = 0 := by
        simpa [producers,input,op,a,b] using used
      have val : reading K w = x &&& y := by
        rw [reading_gate K input]
        simp only [op,Bool.false_eq_true,ite_false]
        change reading K a &&& reading K b = _
        rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
      refine ⟨_,.meet cx cy,?_⟩
      rw [←val]
      exact (raw_reading K w).symm
    · refine ⟨_,.join cx cy,?_⟩
      rw [reading_gate K input,raw_or K input op]
      simp only [op,ite_true]
      change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
      rw [ax,byy]
      ac_rfl

private theorem generated_aux (ws : List (Fin N))
    (all : ∀ w ∈ ws, w ∈ producers K) (sorted : ws.Pairwise (· > ·))
    (initial : ∀ w ∈ ws, ∀ j ∈ producers K, j < w → j ∈ ws) :
    Generated (ws.map (pairWord K)) (ws.map (reading K)) := by
  induction ws with
  | nil => exact .nil
  | cons w rest ih =>
    have known := all w (by simp)
    have spec : w ∉ D.input ∧ D.isOr w = false ∧
        (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0) := by
      simpa [producers] using known
    obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
    have earlier (j : Fin N) (hj : j ∈ producers K) (lt : j < w) : j ∈ rest := by
      rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
      · exact (lt.ne eq).elim
      · exact mem
    have prior := ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj hlt =>
      earlier j hj (hlt.trans (below v hv)))
    have left := (sides_earlier K spec.1).1
    have right := (sides_earlier K spec.1).2
    obtain ⟨x,cx,ax⟩ := enriched K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
    obtain ⟨y,cy,byy⟩ := enriched K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
    have value := reading_gate K spec.1
    simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
    simp only [List.map_cons,pairWord,value]
    exact Generated.gate prior cx cy

theorem generated : Generated (chronological K).reverse ((reverseWires K).map (reading K)) := by
  rw [chronological,List.reverse_reverse]
  apply generated_aux
  · intro w hw
    simpa [reverseWires] using hw
  · exact (producers K).sortedGT_sort.pairwise
  · intro w hw j hj lt
    simpa [reverseWires] using hj

theorem final_in_closure : Closure ((reverseWires K).map (reading K)) 2502750519 := by
  obtain ⟨x,cx,eq⟩ := enriched K S.output (reverseWires K)
    (fun j hj _ => by simpa [reverseWires] using hj)
  rw [output_raw,output_reading,Nat.zero_or] at eq
  exact eq ▸ cx


theorem raw_hasLine {w : Fin N} {i : Fin 12} (h : D.value {K.wire i} w = true) :
    hasLine (raw K w) i.val = true := by
  unfold hasLine
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 36
  · let r : Fin 6 := ⟨k / 6, by omega⟩
    let c : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩
    have hkeq : k = 6 * r.val + c.val := by simp [r, c]; omega
    rw [hkeq, lineMask_bit i r c]
    have hraw : (raw K w).testBit (6 * r.val + c.val) = (D.value {K.row r} w || D.value {K.col c} w) := by
      have hlt : 6 * r.val + c.val < 36 := by have := r.isLt; have := c.isLt; omega
      have hr' : (⟨(6 * r.val + c.val) / 6 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := Fin.ext (by have := r.isLt; have := c.isLt; dsimp; omega)
      have hc' : (⟨(6 * r.val + c.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := Fin.ext (by have := r.isLt; have := c.isLt; dsimp; omega)
      simp only [raw, packed, bits_test, hlt, decide_true, Bool.true_and, hr', hc']
    rw [hraw]
    split_ifs with hi
    · by_cases hr : r.val = i.val
      · have hwi : K.row r = K.wire i := congrArg K.wire (Fin.ext (by simp [Fin.castAdd]; omega))
        simp [hr, hwi, h]
      · simp [hr]
    · by_cases hc : 6 + c.val = i.val
      · have hwi : K.col c = K.wire i := congrArg K.wire (Fin.ext (by simp [Fin.natAdd]; omega))
        simp [hc, hwi, h]
      · simp [hc]
  · have hlt := lineMask_lt i
    have hfalse : (lineMask i.val).testBit k = false :=
      testBit_of_lt_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hfalse]

private theorem raw_ne_zero_of_val {w : Fin N} {i : Fin 12} (h : D.value {K.wire i} w = true) :
    raw K w ≠ 0 := by
  intro h0
  have hl := raw_hasLine K h
  rw [h0] at hl
  simp only [hasLine, Nat.zero_and, beq_iff_eq] at hl
  exact lineMask_ne_zero i hl.symm

inductive DirectDep (g : Fin N) : Fin N → Prop where
  | self : DirectDep g g
  | step {u w} : DirectDep g u → w ∉ producers K → u ∈ D.parents w → DirectDep g w

private theorem DirectDep.le {g w : Fin N} (h : DirectDep K g w) : g ≤ w := by
  induction h with
  | self => exact le_rfl
  | step _ _ hp ih => exact ih.trans (D.earlier hp).le

private theorem DirectDep.trans {a b c : Fin N} (h1 : DirectDep K a b) (h2 : DirectDep K b c) :
    DirectDep K a c := by
  induction h2 with
  | self => exact h1
  | step _ hnp hp ih => exact .step ih hnp hp

private theorem DirectDep.cases_head {g w : Fin N} (h : DirectDep K g w) :
    g = w ∨ ∃ v, v ∉ producers K ∧ g ∈ D.parents v ∧ DirectDep K v w := by
  induction h with
  | self => exact Or.inl rfl
  | @step u v _ hnv huv ih =>
    rcases ih with rfl | ⟨x, hnx, hgx, hxu⟩
    · exact Or.inr ⟨v, hnv, huv, .self⟩
    · exact Or.inr ⟨x, hnx, hgx, .step hxu hnv huv⟩

private theorem DirectDep.val_prop {e w : Fin N} {i : Fin 12} (he : D.value {K.wire i} e = true)
    (hd : DirectDep K e w) : D.value {K.wire i} w = true := by
  induction hd with
  | self => exact he
  | @step u v _ hnp hp ih =>
    have hv_ni : v ∉ D.input := fun hinp => by simp [D.inputParents v hinp] at hp
    have hv_or : D.isOr v = true := by
      cases hop : D.isOr v
      · exfalso
        have hpar : u = (sides K v).1 ∨ u = (sides K v).2 := by
          rw [sides_parents K hv_ni] at hp; simpa using hp
        have hnz := raw_ne_zero_of_val K ih
        apply hnp
        refine mem_filter.mpr ⟨mem_univ _, hv_ni, hop, ?_⟩
        rcases hpar with rfl | rfl
        · exact Or.inl hnz
        · exact Or.inr hnz
      · rfl
    rw [D.gateValue _ v hv_ni, if_pos hv_or, decide_eq_true_eq]
    exact ⟨u, hp, ih⟩

private theorem enrichedDirect (w : Fin N) (avail : List (Fin N))
    (covers : ∀ g ∈ producers K, DirectDep K g w → g ∈ avail) :
    ∃ x, Closure (avail.map (reading K)) x ∧ reading K w = raw K w ||| x := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases input : w ∈ D.input
    · exact ⟨0, .zero, by simp [raw_input K input]⟩
    by_cases used : w ∈ producers K
    · exact ⟨_, .prev (List.mem_map.mpr ⟨_, covers w used .self, rfl⟩), (raw_reading K w).symm⟩
    let a := (sides K w).1
    let b := (sides K w).2
    have ea : a < w := (sides_earlier K input).1
    have eb : b < w := (sides_earlier K input).2
    have ha_par : a ∈ D.parents w := by rw [sides_parents K input]; simp [a]
    have hb_par : b ∈ D.parents w := by rw [sides_parents K input]; simp [b]
    obtain ⟨x, cx, ax⟩ := ih a ea (fun g hg hd => covers g hg (.step hd used ha_par))
    obtain ⟨y, cy, byy⟩ := ih b eb (fun g hg hd => covers g hg (.step hd used hb_par))
    cases op : D.isOr w
    · have empty : raw K a = 0 ∧ raw K b = 0 := by
        simpa [producers, input, op, a, b] using used
      have val : reading K w = x &&& y := by
        rw [reading_gate K input]
        simp only [op, Bool.false_eq_true, ite_false]
        change reading K a &&& reading K b = _
        rw [ax, byy, empty.1, empty.2, Nat.zero_or, Nat.zero_or]
      refine ⟨_, .meet cx cy, ?_⟩
      rw [← val]
      exact (raw_reading K w).symm
    · refine ⟨_, .join cx cy, ?_⟩
      rw [reading_gate K input, raw_or K input op]
      simp only [op, ite_true]
      change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
      rw [ax, byy]
      ac_rfl

private theorem outdeg_le_one_eq {u v1 v2 : Fin N} (hle : D.outdeg u ≤ 1)
    (h1 : u ∈ D.parents v1) (h2 : u ∈ D.parents v2) : v1 = v2 := by
  have m1 : v1 ∈ D.users u := mem_filter.mpr ⟨mem_univ _, h1⟩
  have m2 : v2 ∈ D.users u := mem_filter.mpr ⟨mem_univ _, h2⟩
  exact Finset.card_le_one.mp hle v1 m1 v2 m2

private theorem output_not_parent (v : Fin N) : S.output ∉ D.parents v := by
  intro hp
  have hm : v ∈ D.users S.output := mem_filter.mpr ⟨mem_univ _, hp⟩
  rw [S.outputNoUsers] at hm
  exact Finset.notMem_empty v hm

private theorem sides_ne {h : Fin N} (hn : h ∉ D.input) : (sides K h).1 ≠ (sides K h).2 := by
  intro eq
  have hc := D.parentsCard h hn
  rw [sides_parents K hn, eq] at hc
  simp at hc

private theorem directDep_cmp {a b c : Fin N} (hab : DirectDep K a b) (hac : DirectDep K a c)
    (hno : ∀ z, DirectDep K a z → z < b → z < c → D.outdeg z ≤ 1) :
    DirectDep K b c ∨ DirectDep K c b := by
  induction a using (measure (fun x : Fin N => N - x.val)).wf.induction with
  | h a ih =>
    rcases hab.cases_head with rfl | ⟨v1, hnv1, hp1, hv1b⟩
    · exact Or.inl hac
    · rcases hac.cases_head with rfl | ⟨v2, hnv2, hp2, hv2c⟩
      · exact Or.inr hab
      · have ha1 : a < b := lt_of_lt_of_le (D.earlier hp1) hv1b.le
        have ha2 : a < c := lt_of_lt_of_le (D.earlier hp2) hv2c.le
        have hle := hno a .self ha1 ha2
        have hv : v1 = v2 := outdeg_le_one_eq hle hp1 hp2
        subst hv
        have hlt : N - v1.val < N - a.val := by have h1 : a.val < v1.val := D.earlier hp1; have h2 := v1.isLt; omega
        exact ih v1 hlt hv1b hv2c (fun z hz hzb hzc => hno z (DirectDep.trans K (DirectDep.step .self hnv1 hp1) hz) hzb hzc)

noncomputable def wireSide (h : Fin N) (s : Bool) : Fin N := if s then (sides K h).2 else (sides K h).1

private theorem wireSide_parent {h : Fin N} (hh : h ∈ producers K) (s : Bool) : wireSide K h s ∈ D.parents h := by
  have hni : h ∉ D.input := (mem_filter.mp hh).2.1
  rw [sides_parents K hni]
  cases s <;> simp [wireSide]

private def ReadOnce (g : Fin N) (future : List (Fin N)) : Prop :=
  (DirectDep K g S.output → ∀ h ∈ future, ¬ DirectDep K g (sides K h).1 ∧ ¬ DirectDep K g (sides K h).2) ∧
  (∀ h1 ∈ future, ∀ h2 ∈ future, ∀ s1 s2 : Bool,
    DirectDep K g (wireSide K h1 s1) → DirectDep K g (wireSide K h2 s2) → h1 = h2 ∧ s1 = s2)

private theorem readOnce_of_unbranched (g : Fin N) (future : List (Fin N))
    (hfut : ∀ h ∈ future, h ∈ producers K)
    (hno : ∀ z, DirectDep K g z → D.outdeg z ≤ 1) : ReadOnce K g future := by
  constructor
  · intro hout h hh
    have hp := hfut h hh
    have noSide (s : Bool) : ¬ DirectDep K g (wireSide K h s) := by
      intro hgs
      have hpar := wireSide_parent K hp s
      rcases directDep_cmp K hgs hout (fun z hz _ _ => hno z hz) with h1 | h2
      · rcases h1.cases_head with heq | ⟨v, hnv, hpv, _⟩
        · exact output_not_parent h (heq ▸ hpar)
        · have heq := outdeg_le_one_eq (hno _ hgs) hpv hpar
          exact hnv (heq ▸ hp)
      · rcases h2.cases_head with heq | ⟨v, _, hpv, _⟩
        · exact output_not_parent h (heq.symm ▸ hpar)
        · exact output_not_parent v hpv
    exact ⟨noSide false, noSide true⟩
  · intro h1 hh1 h2 hh2 s1 s2 hd1 hd2
    have hp1 := hfut h1 hh1
    have hp2 := hfut h2 hh2
    have hpar1 := wireSide_parent K hp1 s1
    have hpar2 := wireSide_parent K hp2 s2
    have heqP : wireSide K h1 s1 = wireSide K h2 s2 := by
      rcases directDep_cmp K hd1 hd2 (fun z hz _ _ => hno z hz) with h12 | h21
      · rcases h12.cases_head with heq | ⟨v, hnv, hpv, _⟩
        · exact heq
        · have heq := outdeg_le_one_eq (hno _ hd1) hpv hpar1
          exact (hnv (heq ▸ hp1)).elim
      · rcases h21.cases_head with heq | ⟨v, hnv, hpv, _⟩
        · exact heq.symm
        · have heq := outdeg_le_one_eq (hno _ hd2) hpv hpar2
          exact (hnv (heq ▸ hp2)).elim
    have hh : h1 = h2 := outdeg_le_one_eq (hno _ hd1) hpar1 (heqP ▸ hpar2)
    subst hh
    refine ⟨rfl, ?_⟩
    have hni : h1 ∉ D.input := (mem_filter.mp hp1).2.1
    have hne := sides_ne K hni
    cases s1 <;> cases s2 <;> simp only [wireSide, Bool.false_eq_true, ite_false, ite_true] at heqP
    · rfl
    · exact (hne heqP).elim
    · exact (hne heqP.symm).elim
    · rfl

private theorem exit_of_branched (branch_is_end : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i))
    (g : Fin N) (hex : ∃ z, DirectDep K g z ∧ 2 ≤ D.outdeg z) :
    ∃ i : Fin 12, ¬ DirectDep K g S.output ∧
      ∀ h ∈ producers K, (DirectDep K g (sides K h).1 → hasLine (raw K (sides K h).1) i.val = true) ∧
        (DirectDep K g (sides K h).2 → hasLine (raw K (sides K h).2) i.val = true) := by
  classical
  let B : Finset (Fin N) := univ.filter fun z => DirectDep K g z ∧ 2 ≤ D.outdeg z
  have hBne : B.Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := hex
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, hz1, hz2⟩⟩
  let e : Fin N := B.min' hBne
  have heB : e ∈ B := Finset.min'_mem B hBne
  obtain ⟨hge, hbr⟩ := (mem_filter.mp heB).2
  have hmin : ∀ z, DirectDep K g z → z < e → D.outdeg z ≤ 1 := by
    intro z hz hlt
    by_contra! h2
    have hzB : z ∈ B := mem_filter.mpr ⟨mem_univ _, hz, by omega⟩
    exact absurd (Finset.min'_le B z hzB) (not_le.mpr hlt)
  obtain ⟨i, hei⟩ := branch_is_end e hbr
  have heval : D.value {K.wire i} e = true := hei ▸ S.own_end (K.wire_input i)
  refine ⟨i, ?_, ?_⟩
  · intro hout
    rcases directDep_cmp K hout hge (fun z hz _ hze => hmin z hz hze) with h1 | h2
    · rcases h1.cases_head with heq | ⟨v, _, hpv, _⟩
      · rw [← heq] at heval
        rw [S.singletonFalse _ (K.wire_input i)] at heval
        contradiction
      · exact output_not_parent v hpv
    · have hv := DirectDep.val_prop K heval h2
      rw [S.singletonFalse _ (K.wire_input i)] at hv
      contradiction
  · intro h hh
    have eachSide (s : Bool) (hd : DirectDep K g (wireSide K h s)) :
        hasLine (raw K (wireSide K h s)) i.val = true := by
      have hpar := wireSide_parent K hh s
      have hep : DirectDep K e (wireSide K h s) := by
        rcases directDep_cmp K hd hge (fun z hz _ hze => hmin z hz hze) with h1 | h2
        · rcases h1.cases_head with heq | ⟨v, hnv, hpv, hve⟩
          · exact heq ▸ .self
          · have hlt : wireSide K h s < e := lt_of_lt_of_le (D.earlier hpv) hve.le
            have heq := outdeg_le_one_eq (hmin _ hd hlt) hpv hpar
            exact (hnv (heq ▸ hh)).elim
        · exact h2
      exact raw_hasLine K (DirectDep.val_prop K heval hep)
    exact ⟨eachSide false, eachSide true⟩

private theorem lineCount_two_diff {ws : List (Fin N)} (nd : ws.Nodup) {h1 h2 : Fin N}
    (m1 : h1 ∈ ws) (m2 : h2 ∈ ws) (hne : h1 ≠ h2) {i : Nat}
    (s1 : hasLine (raw K (sides K h1).1) i = true ∨ hasLine (raw K (sides K h1).2) i = true)
    (s2 : hasLine (raw K (sides K h2).1) i = true ∨ hasLine (raw K (sides K h2).2) i = true) :
    2 ≤ lineCount (ws.map (pairWord K)) i := by
  induction ws with
  | nil => cases m1
  | cons w rest ih =>
    obtain ⟨_, nd_r⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m1 with rfl | m1r <;> rcases List.mem_cons.mp m2 with rfl | m2r
    · exact (hne rfl).elim
    · have hr := lineCount_mem_side (p := pairWord K h2) (List.mem_map.mpr ⟨h2, m2r, rfl⟩) s2
      rcases s1 with h1a | h1b
      · simp only [List.map_cons, pairWord, lineCount, h1a, ite_true]; omega
      · simp only [List.map_cons, pairWord, lineCount, h1b, ite_true]; omega
    · have hr := lineCount_mem_side (p := pairWord K h1) (List.mem_map.mpr ⟨h1, m1r, rfl⟩) s1
      rcases s2 with h2a | h2b
      · simp only [List.map_cons, pairWord, lineCount, h2a, ite_true]; omega
      · simp only [List.map_cons, pairWord, lineCount, h2b, ite_true]; omega
    · have hr := ih nd_r m1r m2r
      simp only [List.map_cons, lineCount]; omega

private def ItemOk (future : List (Fin N)) (g : Fin N) (it : Item) : Prop :=
  it.1 = reading K g ∧
  match it.2 with
  | none => ReadOnce K g future
  | some i => ¬ DirectDep K g S.output ∧
      ∀ h ∈ future, (DirectDep K g (sides K h).1 → hasLine (raw K (sides K h).1) i = true) ∧
        (DirectDep K g (sides K h).2 → hasLine (raw K (sides K h).2) i = true)

private def Live (future : List (Fin N)) (g : Fin N) : Prop :=
  DirectDep K g S.output ∨ ∃ h ∈ future, DirectDep K g (sides K h).1 ∨ DirectDep K g (sides K h).2

private theorem split_build (h : Fin N) (rest : List (Fin N)) (hnot : h ∉ rest)
    (done : List (Fin N)) (st : List Item)
    (hok : List.Forall₂ (ItemOk K (h :: rest)) done st) :
    ∃ done' st' L R, SplitStep (raw K (sides K h).1) (raw K (sides K h).2) st st' L R ∧
      List.Forall₂ (ItemOk K rest) done' st' ∧
      (∀ g ∈ done, Live K rest g → g ∈ done') ∧
      (∀ g ∈ done, DirectDep K g (sides K h).1 → reading K g ∈ L) ∧
      (∀ g ∈ done, DirectDep K g (sides K h).2 → reading K g ∈ R) := by
  classical
  induction hok with
  | nil => exact ⟨[], [], [], [], .nil, .nil, (fun _ hm _ => by cases hm), (fun _ hm _ => by cases hm), (fun _ hm _ => by cases hm)⟩
  | @cons g it gs its hitem _ ih =>
    obtain ⟨done', st', L, R, hsp, hok', hlive, hL, hR⟩ := ih
    rcases it with ⟨w, md⟩
    obtain ⟨rfl, hmd⟩ := hitem
    cases md with
    | none =>
      obtain ⟨hroOut, hroSide⟩ := hmd
      by_cases hdL : DirectDep K g (sides K h).1
      · have hnoOut : ¬ DirectDep K g S.output := fun ho => (hroOut ho h List.mem_cons_self).1 hdL
        have hnoR : ¬ DirectDep K g (sides K h).2 := fun hdR => by
          have hc := (hroSide h List.mem_cons_self h List.mem_cons_self false true hdL hdR).2; cases hc
        have hdead : ¬ Live K rest g := by
          rintro (ho | ⟨x, hx, h1 | h2⟩)
          · exact hnoOut ho
          · exact hnot ((hroSide h List.mem_cons_self x (List.mem_cons_of_mem _ hx) false false hdL h1).1 ▸ hx)
          · exact hnot ((hroSide h List.mem_cons_self x (List.mem_cons_of_mem _ hx) false true hdL h2).1 ▸ hx)
        refine ⟨done', st', reading K g :: L, R, .takeL hsp, hok', ?_, ?_, ?_⟩
        · intro x hx hlx
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact (hdead hlx).elim
          · exact hlive x hxs hlx
        · intro x hx hd
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hL x hxs hd)
        · intro x hx hd
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact (hnoR hd).elim
          · exact hR x hxs hd
      · by_cases hdR : DirectDep K g (sides K h).2
        · have hnoOut : ¬ DirectDep K g S.output := fun ho => (hroOut ho h List.mem_cons_self).2 hdR
          have hdead : ¬ Live K rest g := by
            rintro (ho | ⟨x, hx, h1 | h2⟩)
            · exact hnoOut ho
            · exact hnot ((hroSide h List.mem_cons_self x (List.mem_cons_of_mem _ hx) true false hdR h1).1 ▸ hx)
            · exact hnot ((hroSide h List.mem_cons_self x (List.mem_cons_of_mem _ hx) true true hdR h2).1 ▸ hx)
          refine ⟨done', st', L, reading K g :: R, .takeR hsp, hok', ?_, ?_, ?_⟩
          · intro x hx hlx
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact (hdead hlx).elim
            · exact hlive x hxs hlx
          · intro x hx hd
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact (hdL hd).elim
            · exact hL x hxs hd
          · intro x hx hd
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hR x hxs hd)
        · have hroRest : ReadOnce K g rest :=
            ⟨fun ho x hx => hroOut ho x (List.mem_cons_of_mem _ hx),
             fun x1 hx1 x2 hx2 s1 s2 => hroSide x1 (List.mem_cons_of_mem _ hx1) x2 (List.mem_cons_of_mem _ hx2) s1 s2⟩
          refine ⟨g :: done', (reading K g, none) :: st', L, R, .keepNone hsp, List.Forall₂.cons ⟨rfl, hroRest⟩ hok', ?_, ?_, ?_⟩
          · intro x hx hlx
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hlive x hxs hlx)
          · intro x hx hd
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact (hdL hd).elim
            · exact hL x hxs hd
          · intro x hx hd
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact (hdR hd).elim
            · exact hR x hxs hd
    | some i =>
      obtain ⟨hnoOut, hlines⟩ := hmd
      have hlineH := hlines h List.mem_cons_self
      refine ⟨g :: done', (reading K g, some i) :: st',
        if hasLine (raw K (sides K h).1) i then reading K g :: L else L,
        if hasLine (raw K (sides K h).2) i then reading K g :: R else R,
        .viaLine hsp, List.Forall₂.cons ⟨rfl, hnoOut, fun x hx => hlines x (List.mem_cons_of_mem _ hx)⟩ hok', ?_, ?_, ?_⟩
      · intro x hx hlx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hlive x hxs hlx)
      · intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxs
        · simp [hlineH.1 hd]
        · split_ifs
          · exact List.mem_cons_of_mem _ (hL x hxs hd)
          · exact hL x hxs hd
      · intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxs
        · simp [hlineH.2 hd]
        · split_ifs
          · exact List.mem_cons_of_mem _ (hR x hxs hd)
          · exact hR x hxs hd

private theorem prune_build (rest : List (Fin N)) (done : List (Fin N)) (st : List Item)
    (hok : List.Forall₂ (ItemOk K rest) done st) :
    ∃ done2, List.Forall₂ (ItemOk K rest) done2 (pruneItems (rest.map (pairWord K)) st) ∧
      (∀ g ∈ done, Live K rest g → g ∈ done2) := by
  induction hok with
  | nil => exact ⟨[], .nil, fun _ h => by cases h⟩
  | @cons g it gs its hitem _ ih =>
    obtain ⟨done2, hok2, hlive⟩ := ih
    rcases it with ⟨w, md⟩
    cases md with
    | none =>
      rw [pruneItems_cons_none]
      refine ⟨g :: done2, List.Forall₂.cons hitem hok2, ?_⟩
      intro x hx hlx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hlive x hxs hlx)
    | some i =>
      rw [pruneItems_cons_some]
      cases hcnt : (lineCount (rest.map (pairWord K)) i != 0)
      · simp only [Bool.false_eq_true, ite_false]
        have hzero : lineCount (rest.map (pairWord K)) i = 0 := by simpa using hcnt
        refine ⟨done2, hok2, ?_⟩
        intro x hx hlx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exfalso
          obtain ⟨_, hnoOut, hlines⟩ := hitem
          rcases hlx with ho | ⟨y, hy, h1 | h2⟩
          · exact hnoOut ho
          · have hge := lineCount_mem_side (p := pairWord K y) (i := i) (List.mem_map.mpr ⟨y, hy, rfl⟩) (Or.inl ((hlines y hy).1 h1)); omega
          · have hge := lineCount_mem_side (p := pairWord K y) (i := i) (List.mem_map.mpr ⟨y, hy, rfl⟩) (Or.inr ((hlines y hy).2 h2)); omega
        · exact hlive x hxs hlx
      · simp only [ite_true]
        refine ⟨g :: done2, List.Forall₂.cons hitem hok2, ?_⟩
        intro x hx hlx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hlive x hxs hlx)

private theorem choose_mode (branch_is_end : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i))
    (g : Fin N) (rest : List (Fin N)) (nd : rest.Nodup) (hrest : ∀ x ∈ rest, x ∈ producers K) :
    ∃ md ∈ candModes (rest.map (pairWord K)), ItemOk K rest g (reading K g, md) := by
  classical
  by_cases hex : ∃ z, DirectDep K g z ∧ 2 ≤ D.outdeg z
  · obtain ⟨i, hnoOut, hlines⟩ := exit_of_branched K branch_is_end g hex
    by_cases h2 : 2 ≤ lineCount (rest.map (pairWord K)) i.val
    · refine ⟨some i.val, ?_, rfl, hnoOut, fun x hx => hlines x (hrest x hx)⟩
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, decide_eq_true h2⟩, rfl⟩
    · refine ⟨none, List.mem_cons_self, rfl, fun ho => (hnoOut ho).elim, ?_⟩
      intro h1 hh1 h2m hh2 s1 s2 hd1 hd2
      have hl1 : hasLine (raw K (wireSide K h1 s1)) i.val = true := by
        cases s1
        · exact (hlines h1 (hrest h1 hh1)).1 hd1
        · exact (hlines h1 (hrest h1 hh1)).2 hd1
      have hl2 : hasLine (raw K (wireSide K h2m s2)) i.val = true := by
        cases s2
        · exact (hlines h2m (hrest h2m hh2)).1 hd2
        · exact (hlines h2m (hrest h2m hh2)).2 hd2
      by_cases heq : h1 = h2m
      · subst heq
        refine ⟨rfl, ?_⟩
        cases s1 <;> cases s2
        · rfl
        · exfalso; exact h2 (lineCount_two_same (List.mem_map.mpr ⟨h1, hh1, rfl⟩) (by simpa [pairWord, wireSide] using hl1) (by simpa [pairWord, wireSide] using hl2))
        · exfalso; exact h2 (lineCount_two_same (List.mem_map.mpr ⟨h1, hh1, rfl⟩) (by simpa [pairWord, wireSide] using hl2) (by simpa [pairWord, wireSide] using hl1))
        · rfl
      · exfalso
        have hs1 : hasLine (raw K (sides K h1).1) i.val = true ∨ hasLine (raw K (sides K h1).2) i.val = true := by
          cases s1
          · exact Or.inl hl1
          · exact Or.inr hl1
        have hs2 : hasLine (raw K (sides K h2m).1) i.val = true ∨ hasLine (raw K (sides K h2m).2) i.val = true := by
          cases s2
          · exact Or.inl hl2
          · exact Or.inr hl2
        exact h2 (lineCount_two_diff K nd hh1 hh2 heq hs1 hs2)
  · have hno : ∀ z, DirectDep K g z → D.outdeg z ≤ 1 := by
      intro z hz; by_contra! hgt; exact hex ⟨z, hz, by omega⟩
    exact ⟨none, List.mem_cons_self, rfl, readOnce_of_unbranched K g rest hrest hno⟩

private theorem zip_outWords : ∀ (done : List (Fin N)) (st : List Item),
    List.Forall₂ (ItemOk K []) done st →
    ∃ (avail : List (Fin N)), (∀ g ∈ done, DirectDep K g S.output → g ∈ avail) ∧
      (∀ w ∈ avail.map (reading K), w ∈ outWords st)
  | [], [], _ => ⟨[], (fun _ h _ => by cases h), (fun _ h => by cases h)⟩
  | g :: gs, it :: its, List.Forall₂.cons hitem hrest => by
    obtain ⟨avail, hcov, hsub⟩ := zip_outWords gs its hrest
    rcases it with ⟨w, md⟩
    obtain ⟨rfl, hmd⟩ := hitem
    cases md with
    | none =>
      refine ⟨g :: avail, ?_, ?_⟩
      · intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcov x hxs hd)
      · intro y hy
        rw [List.map_cons] at hy; rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_filterMap.mpr ⟨(reading K g, none), List.mem_cons_self, by simp⟩
        · obtain ⟨z, hz, heq⟩ := List.mem_filterMap.mp (hsub y hy')
          exact List.mem_filterMap.mpr ⟨z, List.mem_cons_of_mem _ hz, heq⟩
    | some i =>
      refine ⟨avail, ?_, ?_⟩
      · intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact (hmd.1 hd).elim
        · exact hcov x hxs hd
      · intro y hy
        obtain ⟨z, hz, heq⟩ := List.mem_filterMap.mp (hsub y hy)
        exact List.mem_filterMap.mpr ⟨z, List.mem_cons_of_mem _ hz, heq⟩

private theorem restricted_aux (branch_is_end : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i))
    (future : List (Fin N)) :
    ∀ (done : List (Fin N)) (st : List Item),
      future.Nodup →
      future.Pairwise (· < ·) →
      (∀ w ∈ future, w ∈ producers K) →
      (∀ g ∈ producers K, Live K future g → g ∈ done ∨ g ∈ future) →
      List.Forall₂ (ItemOk K future) done st →
      ∃ final, RestrictedExec (future.map (pairWord K)) st final ∧ Closure (outWords final) 2502750519 := by
  classical
  induction future with
  | nil =>
    intro done st _ _ _ hcov hok
    obtain ⟨avail, hav, hsub⟩ := zip_outWords K done st hok
    obtain ⟨x, cx, eq⟩ := enrichedDirect K S.output avail (fun g hg hd => hav g ((hcov g hg (Or.inl hd)).resolve_right (by simp)) hd)
    rw [output_raw, output_reading, Nat.zero_or] at eq
    exact ⟨st, .nil, eq ▸ cx.monoList hsub⟩
  | cons h rest ih =>
    intro done st nd sorted hprods hcov hok
    obtain ⟨hnot, nd_r⟩ := List.nodup_cons.mp nd
    obtain ⟨hbelow, sort_r⟩ := List.pairwise_cons.mp sorted
    have hmem : h ∈ producers K := hprods h List.mem_cons_self
    have hspec : h ∉ D.input ∧ D.isOr h = false := by have := (mem_filter.mp hmem).2; exact ⟨this.1, this.2.1⟩
    obtain ⟨done', st', L, R, hsp, hok', hlive1, hL, hR⟩ := split_build K h rest hnot done st hok
    obtain ⟨done2, hok2, hlive2⟩ := prune_build K rest done' st' hok'
    have inDone_of_lt : ∀ g ∈ producers K, Live K (h :: rest) g → g < h → g ∈ done := by
      intro g hg hlg hlt
      rcases hcov g hg hlg with hd | hf
      · exact hd
      · rcases List.mem_cons.mp hf with rfl | hr
        · exact (lt_irrefl g hlt).elim
        · exact (lt_asymm hlt (hbelow g hr)).elim
    let availL := done.filter fun g => decide (DirectDep K g (sides K h).1)
    let availR := done.filter fun g => decide (DirectDep K g (sides K h).2)
    have hcovL : ∀ g ∈ producers K, DirectDep K g (sides K h).1 → g ∈ availL := by
      intro g hg hd
      have hlt : g < h := lt_of_le_of_lt hd.le (sides_earlier K hspec.1).1
      exact List.mem_filter.mpr ⟨inDone_of_lt g hg (Or.inr ⟨h, List.mem_cons_self, Or.inl hd⟩) hlt, decide_eq_true hd⟩
    have hcovR : ∀ g ∈ producers K, DirectDep K g (sides K h).2 → g ∈ availR := by
      intro g hg hd
      have hlt : g < h := lt_of_le_of_lt hd.le (sides_earlier K hspec.1).2
      exact List.mem_filter.mpr ⟨inDone_of_lt g hg (Or.inr ⟨h, List.mem_cons_self, Or.inr hd⟩) hlt, decide_eq_true hd⟩
    have hsubL : ∀ w ∈ availL.map (reading K), w ∈ L := by
      intro w hw; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hgd, hdd⟩ := List.mem_filter.mp hg
      exact hL g hgd (of_decide_eq_true hdd)
    have hsubR : ∀ w ∈ availR.map (reading K), w ∈ R := by
      intro w hw; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hgd, hdd⟩ := List.mem_filter.mp hg
      exact hR g hgd (of_decide_eq_true hdd)
    obtain ⟨x, cx, ax⟩ := enrichedDirect K (sides K h).1 availL hcovL
    obtain ⟨y, cy, byy⟩ := enrichedDirect K (sides K h).2 availR hcovR
    have hval := reading_gate K hspec.1
    simp only [hspec.2, Bool.false_eq_true, ite_false, ax, byy] at hval
    obtain ⟨md, hmd, hokH⟩ := choose_mode K branch_is_end h rest nd_r (fun w hw => hprods w (List.mem_cons_of_mem _ hw))
    have hcov' : ∀ g ∈ producers K, Live K rest g → g ∈ h :: done2 ∨ g ∈ rest := by
      intro g hg hlg
      have hlgH : Live K (h :: rest) g := by
        rcases hlg with ho | ⟨y, hy, hs⟩
        · exact Or.inl ho
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hs⟩
      rcases hcov g hg hlgH with hd | hf
      · exact Or.inl (List.mem_cons_of_mem _ (hlive2 g (hlive1 g hd hlg) hlg))
      · rcases List.mem_cons.mp hf with rfl | hr
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hr
    obtain ⟨final, hexec, hcl⟩ := ih (h :: done2) ((reading K h, md) :: pruneItems (rest.map (pairWord K)) st') nd_r sort_r
      (fun w hw => hprods w (List.mem_cons_of_mem _ hw)) hcov' (List.Forall₂.cons hokH hok2)
    refine ⟨final, ?_, hcl⟩
    simp only [List.map_cons, pairWord]
    exact RestrictedExec.cons hsp (cx.monoList hsubL) (cy.monoList hsubR) hmd (hval ▸ hexec)

theorem restricted_exec (branch_is_end : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i)) :
    ∃ final, RestrictedExec (chronological K) [] final ∧ Closure (outWords final) 2502750519 := by
  let cw : List (Fin N) := (reverseWires K).reverse
  have hmap : cw.map (pairWord K) = chronological K := by simp [cw, chronological]
  rw [← hmap]
  apply restricted_aux K branch_is_end cw [] []
  · exact List.nodup_reverse.mpr (Finset.sort_nodup _ _)
  · exact List.pairwise_reverse.mpr ((producers K).sortedGT_sort.pairwise)
  · intro w hw; simpa [cw, reverseWires] using hw
  · intro g hg _; right; simpa [cw, reverseWires] using hg
  · exact .nil

theorem impossible (branch_is_end : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i))
    (family : List Pair) (listed : family ∈ families)
    (perm : (chronological K).Perm family) : False := by
  obtain ⟨final, gr, hcr⟩ := restricted_exec K branch_is_end
  exact excludes_family listed perm (generated K) (final_in_closure K) gr hcr
end PWir

namespace BScr
open SparseFoundation
namespace Target

open Group4.Fanout OrderedCircuit
open Group4.Finite

def Extends {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
    (g z : Graph) : Prop :=
  g.length = n ∧ z.length = n ∧
  (∀ i j, arc g i j = true → arc K.actualGraph i j = true) ∧
  (∀ i j, arc z i j = true → arc (complement K.actualGraph) i j = true)

section PartialGraph

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {K : Numbered S n}
variable {g z : Graph}

theorem Extends.on (fit : Extends K g z) (v w : Fin n) (hit : arc g v.val w.val = true) :
    K.classAdj v w :=
  (K.graph_bit v w).mp (fit.2.2.1 _ _ hit)

theorem Extends.off (fit : Extends K g z) (v w : Fin n) (hit : arc z v.val w.val = true) :
    ¬ K.classAdj v w :=
  (K.complement_graph_bit v w).mp (fit.2.2.2 _ _ hit)

theorem Extends.outside (fit : Extends K g z) (v : Fin n) (j : Nat) (hj : g.length ≤ j) :
    arc g v.val j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := fit.2.2.1 _ _ hit
  have out := K.graph_off_scope v j (fit.1 ▸ hj)
  rw [show arc K.actualGraph v.val j = false from out] at h
  contradiction

theorem Extends.payment (fit : Extends K g z) {cap : Nat} (bound : S.excess ≤ cap) :
    pays g z K.unbranchMask cap = true :=
  pays_relax (fit.1.trans K.graph_length.symm) fit.2.2.1 fit.2.2.2 (K.actual_pays bound)

private theorem classExit_unique (K : Numbered S n) {v w r : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r)) (hvw : K.classAdj v w) (hvr : K.classAdj v r) :
    w = r := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_, rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
    (K.classWire_raw r) hvw hvr vg wg rg

private theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
    K.classAdj a b := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w) hvw vg wg
    (K.classWire_raw a) (K.classWire_raw b) hva hwb

def singleSpill (g z : Graph) (u : Nat) : Bool :=
  let us := members g.length u
  us.all fun a => us.all fun b =>
    !pairConflict g z a b &&
      (!arc g a b || us.all fun c => !arc g a c || c == b)

theorem Extends.spill (fit : Extends K g z) : singleSpill g z K.unbranchMask = true := by
  unfold singleSpill
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨ha, ua⟩ := members_mem.mp ha
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  have AUn := (K.unbranch_mask_bit A).mp ua
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨hb, ub⟩ := members_mem.mp hb
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  have BUn := (K.unbranch_mask_bit B).mp ub
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Bool.not_eq_true']
    apply pairConflict_false (fit.outside B)
    intro hit i j hi hj hai hbj
    let I : Fin n := ⟨i,fit.1 ▸ hi⟩
    let J : Fin n := ⟨j,fit.1 ▸ hj⟩
    have cross := classExit_cross K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
    constructor
    · exact Bool.eq_false_iff.mpr fun off => fit.off I J off cross
    · intro same
      have eq : I = J := Fin.ext same
      exact K.not_class_loop J (eq ▸ cross)
  · by_cases hit : arc g a b = true
    · simp only [hit,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨hc, uc⟩ := members_mem.mp hc
      let C : Fin n := ⟨c,fit.1 ▸ hc⟩
      have CUn := (K.unbranch_mask_bit C).mp uc
      by_cases other : arc g a c = true
      · have same := classExit_unique K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
        have eq : c = b := congrArg Fin.val same.symm
        simp [other, eq]
      · simp [Bool.eq_false_iff.mpr other]
    · simp [Bool.eq_false_iff.mpr hit]

def addEdge (g : Graph) (a b : Nat) : Graph :=
  g.zipWith (· ||| ·) (arcMasks g.length [(a,b)])

@[simp] theorem addEdge_length (g : Graph) (a b : Nat) :
    (addEdge g a b).length = g.length := by
  simp [addEdge,arcMasks]

private theorem arc_add_cases {a b i j : Nat} (hit : arc (addEdge g a b) i j = true) :
    arc g i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  let h := arcMasks g.length [(a,b)]
  have len : h.length = g.length := by simp [h,arcMasks]
  have domain : i < g.length := by
    by_contra! out
    unfold arc neighborhoods at hit
    rw [List.getD_eq_default _ _ (n := i) (by simpa using out),
      Nat.zero_testBit] at hit
    contradiction
  have bit : arc g i j = true ∨ arc h i j = true := by
    unfold arc neighborhoods at hit ⊢
    change ((g.zipWith (· ||| ·) h).getD i 0).testBit j = true at hit
    rw [List.getD_eq_getElem _ _ (by simp [len, domain]), List.getElem_zipWith,
      Nat.testBit_or, Bool.or_eq_true] at hit
    rwa [List.getD_eq_getElem _ _ domain, List.getD_eq_getElem _ _ (by simpa [len] using domain)]
  rcases bit with yes | added
  · exact Or.inl yes
  · have ⟨e, mem, same⟩ := (arcs_testBit [(a,b)] domain).mp added
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr (same.imp (fun p => ⟨p.1.symm,p.2.symm⟩)
      (fun p => ⟨p.1.symm,p.2.symm⟩))

theorem Extends.split (fit : Extends K g z) {a b : Nat} (ha : a < g.length) (hb : b < g.length) :
    Extends K g (addEdge z a b) ∨ Extends K (addEdge g a b) z := by
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  by_cases e : K.classAdj A B
  · apply Or.inr
    refine ⟨by simp [fit.1],fit.2.1,?_,fit.2.2.2⟩
    intro i j h
    rcases arc_add_cases h with yes | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.1 _ _ yes
    · rw [hia,hjb]
      exact (K.graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.graph_bit B A).mpr ((K.class_adj_symm _ _).mp e)
  · apply Or.inl
    refine ⟨fit.1,by simp [fit.2.1],fit.2.2.1,?_⟩
    intro i j h
    rcases arc_add_cases h with no | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.2 _ _ no
    · rw [hia,hjb]
      exact (K.complement_graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.complement_graph_bit B A).mpr (fun h' => e ((K.class_adj_symm _ _).mp h'))

end PartialGraph

theorem Realization.extends_forced {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : Extends K.numbered (forcedGraph K.matching true)
      (forcedGraph K.matching false) := by
  refine ⟨forcedGraph_length _ _,forcedGraph_length _ _,?_,?_⟩
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction

end Target

namespace Target

open Group4.Fanout
open Group4.Finite Group4.CutCheck
open OrderedCircuit Finset

theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k : p j.val = true := (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
  calc
    (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card := by rw [eq]
    _ = indices.card := card_image_of_injective _ Fin.val_injective

def capOverride (n : Nat) (caps : List Nat) (v replacement : Nat) : List Nat :=
  (List.range n).map fun i => if i = v then replacement else caps.getD i 0

theorem getCapOverride {n i : Nat} (caps : List Nat) (v replacement : Nat) (inside : i < n) :
    (capOverride n caps v replacement).getD i 0 =
      if i = v then replacement else caps.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [capOverride] using inside)]
  simp [capOverride]

private noncomputable def actualModel {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :=
  numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem actualFeasible {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :
    Feasible (actualModel fit neighbors within) (rootCuts n g z K.unbranchMask) :=
  rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

def cutLt (a b : Cut) : Bool :=
  if a.posA != b.posA then decide (a.posA < b.posA)
  else if a.posB != b.posB then decide (a.posB < b.posB)
  else if a.negA != b.negA then decide (a.negA < b.negA)
  else if a.negB != b.negB then decide (a.negB < b.negB)
  else if a.pinA != b.pinA then decide (a.pinA < b.pinA)
  else decide (a.pinB < b.pinB)

def boardCmp : List Cut → List Cut → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => if a == b then boardCmp as bs else if cutLt a b then .lt else .gt

def mergeDedupAux (x : List Cut) (xs : List (List Cut)) (rec_xs : List (List Cut) → List (List Cut)) :
    List (List Cut) → List (List Cut)
  | [] => x :: xs
  | y :: ys =>
    match boardCmp x y with
    | .lt => x :: rec_xs (y :: ys)
    | .eq => x :: rec_xs ys
    | .gt => y :: mergeDedupAux x xs rec_xs ys

def mergeDedup : List (List Cut) → List (List Cut) → List (List Cut)
  | [], ys => ys
  | x :: xs, ys => mergeDedupAux x xs (mergeDedup xs) ys

def mergePairs : List (List (List Cut)) → List (List (List Cut))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeDedup x y :: mergePairs rest

def mergeAll : Nat → List (List (List Cut)) → List (List Cut)
  | 0, xs => xs.flatten
  | fuel + 1, xs => match xs with | [] => [] | [x] => x | _ => mergeAll fuel (mergePairs xs)

def sortDedup (xs : List (List Cut)) : List (List Cut) := mergeAll xs.length (xs.map fun x => [x])

def bestStep (cap : List Nat) (b : List Cut) : Option (Nat × List (List Cut)) :=
  (List.range cap.length).foldl (fun best v =>
    if excessAt cap b v == 0 then best
    else let ch := Group4.CutCheck.next v b; match best with | none => some (v, ch) | some (_, bch) => if ch.length < bch.length then some (v, ch) else best) none

def firstStep (cap : List Nat) (b : List Cut) : List (List Cut) :=
  match bestStep cap b with | none => [b] | some (_, ch) => ch.map canonical

def frontier (cap : List Nat) : Nat → List (List Cut) → List (List Cut)
  | 0, bs => bs
  | k + 1, bs => let nxt := sortDedup (bs.flatMap (firstStep cap)); if nxt == bs then bs else frontier cap k nxt

def pickOrder (cap : List Nat) (b : List Cut) : List Nat → Option Nat
  | [] => none
  | v :: vs => if excessAt cap b v != 0 then some v else pickOrder cap b vs

def firstStepOrd (cap : List Nat) (ord : List Nat) (b : List Cut) : List (List Cut) :=
  match pickOrder cap b ord with | none => [b] | some v => (Group4.CutCheck.next v b).map canonical

def frontierOrd (cap : List Nat) (ord : List Nat) : Nat → List (List Cut) → List (List Cut)
  | 0, bs => bs
  | k + 1, bs => let nxt := sortDedup (bs.flatMap (firstStepOrd cap ord)); if nxt == bs then bs else frontierOrd cap ord k nxt

private theorem boardCmp_eq : ∀ {x y : List Cut}, boardCmp x y = .eq → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [boardCmp] at h
  | _ :: _, [], h => by simp [boardCmp] at h
  | a :: as, b :: bs, h => by
    simp only [boardCmp] at h; split at h
    · rename_i heq; rw [beq_iff_eq.mp heq, boardCmp_eq h]
    · split at h <;> cases h

private theorem mergeDedupAux_mem {x : List Cut} {xs : List (List Cut)}
    {rec_xs : List (List Cut) → List (List Cut)} (hrec : ∀ ys a, (a ∈ xs ∨ a ∈ ys) → a ∈ rec_xs ys) :
    ∀ ys a, (a = x ∨ a ∈ xs ∨ a ∈ ys) → a ∈ mergeDedupAux x xs rec_xs ys
  | [], a, h => by
    rcases h with rfl | hxs | hnil
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hxs
    · cases hnil
  | y :: ys, a, h => by
    unfold mergeDedupAux; cases hc : boardCmp x y
    · rcases h with rfl | hxs | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hrec (y :: ys) a (Or.inl hxs))
      · exact List.mem_cons_of_mem _ (hrec (y :: ys) a (Or.inr hy))
    · have hxy := boardCmp_eq hc; subst hxy
      rcases h with rfl | hxs | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hrec ys a (Or.inl hxs))
      · rcases List.mem_cons.mp hy with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hrec ys a (Or.inr hys))
    · rcases h with rfl | hxs | hy
      · exact List.mem_cons_of_mem _ (mergeDedupAux_mem hrec ys a (Or.inl rfl))
      · exact List.mem_cons_of_mem _ (mergeDedupAux_mem hrec ys a (Or.inr (Or.inl hxs)))
      · rcases List.mem_cons.mp hy with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mergeDedupAux_mem hrec ys a (Or.inr (Or.inr hys)))

private theorem mergeDedup_mem : ∀ (xs ys : List (List Cut)) (a : List Cut), (a ∈ xs ∨ a ∈ ys) → a ∈ mergeDedup xs ys
  | [], ys, a, h => by
    rcases h with hnil | hys
    · cases hnil
    · exact hys
  | x :: xs, ys, a, h => by
    unfold mergeDedup; apply mergeDedupAux_mem (mergeDedup_mem xs) ys a
    rcases h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
    · exact Or.inr (Or.inr h2)

private theorem mergePairs_mem : ∀ (xs : List (List (List Cut))) (a : List Cut), (∃ l ∈ xs, a ∈ l) → ∃ l ∈ mergePairs xs, a ∈ l
  | [], _, ⟨_, h, _⟩ => by cases h
  | [x], a, ⟨l, hl, ha⟩ => ⟨l, hl, ha⟩
  | x :: y :: rest, a, ⟨l, hl, ha⟩ => by
    rcases List.mem_cons.mp hl with hlx | hl'
    · subst hlx; exact ⟨mergeDedup l y, List.mem_cons_self, mergeDedup_mem l y a (Or.inl ha)⟩
    · rcases List.mem_cons.mp hl' with hly | hrest
      · subst hly; exact ⟨mergeDedup x l, List.mem_cons_self, mergeDedup_mem x l a (Or.inr ha)⟩
      · obtain ⟨l', hl', ha'⟩ := mergePairs_mem rest a ⟨l, hrest, ha⟩; exact ⟨l', List.mem_cons_of_mem _ hl', ha'⟩

private theorem mergeAll_mem : ∀ (fuel : Nat) (xs : List (List (List Cut))) (a : List Cut), (∃ l ∈ xs, a ∈ l) → a ∈ mergeAll fuel xs
  | 0, xs, a, ⟨l, hl, ha⟩ => List.mem_flatten.mpr ⟨l, hl, ha⟩
  | fuel + 1, xs, a, h => by
    unfold mergeAll; cases xs with
    | nil => obtain ⟨_, hnil, _⟩ := h; cases hnil
    | cons x rest =>
      cases rest with
      | nil =>
        obtain ⟨l, hl, ha⟩ := h; rcases List.mem_cons.mp hl with rfl | hnil
        · exact ha
        · cases hnil
      | cons y more => exact mergeAll_mem fuel (mergePairs (x :: y :: more)) a (mergePairs_mem _ a h)

theorem sortDedup_mem {xs : List (List Cut)} {a : List Cut} (h : a ∈ xs) : a ∈ sortDedup xs :=
  mergeAll_mem xs.length (xs.map fun x => [x]) a ⟨[a], List.mem_map.mpr ⟨a, h, rfl⟩, List.mem_cons_self⟩

private theorem bestStep_aux (cap : List Nat) (b : List Cut) (vs : List Nat)
    (init : Option (Nat × List (List Cut)))
    (hinit : ∀ v ch, init = some (v, ch) → 0 < excessAt cap b v ∧ ch = Group4.CutCheck.next v b) :
    ∀ v ch, vs.foldl (fun best u =>
      if excessAt cap b u == 0 then best
      else let c := Group4.CutCheck.next u b; match best with | none => some (u, c) | some (_, bc) => if c.length < bc.length then some (u, c) else best) init = some (v, ch) →
      0 < excessAt cap b v ∧ ch = Group4.CutCheck.next v b := by
  induction vs generalizing init with
  | nil => exact hinit
  | cons u us ih =>
    apply ih; intro v ch hv; dsimp only at hv
    cases h0 : (excessAt cap b u == 0)
    · rw [h0] at hv; simp only [Bool.false_eq_true, ite_false] at hv
      have hpos : 0 < excessAt cap b u := Nat.pos_of_ne_zero (fun heq => by simp [heq] at h0)
      cases hi : init with
      | none => rw [hi] at hv; injection hv with hp; injection hp with hv1 hv2; subst hv1; subst hv2; exact ⟨hpos, rfl⟩
      | some p =>
        rw [hi] at hv; dsimp only at hv; split at hv
        · injection hv with hp; injection hp with hv1 hv2; subst hv1; subst hv2; exact ⟨hpos, rfl⟩
        · exact hinit v ch (hi ▸ hv)
    · rw [h0] at hv; exact hinit v ch hv

private theorem bestStep_spec {cap : List Nat} {b : List Cut} {v : Nat} {ch : List (List Cut)}
    (h : bestStep cap b = some (v, ch)) : 0 < excessAt cap b v ∧ ch = Group4.CutCheck.next v b :=
  bestStep_aux cap b (List.range cap.length) none (fun _ _ hn => by cases hn) v ch h

private theorem pickOrder_pos (cap : List Nat) (b : List Cut) :
    ∀ (ord : List Nat) {v : Nat}, pickOrder cap b ord = some v → 0 < excessAt cap b v
  | [], _, h => by simp [pickOrder] at h
  | u :: us, v, h => by
    unfold pickOrder at h; cases hu : (excessAt cap b u != 0)
    · rw [hu] at h; exact pickOrder_pos cap b us h
    · rw [hu] at h; injection h with huv; subst huv; exact Nat.pos_of_ne_zero (bne_iff_ne.mp hu)

private theorem firstStep_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b) :
    ∃ q ∈ firstStep cap b, Feasible M q := by
  unfold firstStep; cases h : bestStep cap b with
  | none => exact ⟨b, List.mem_cons_self, p⟩
  | some p2 =>
    rcases p2 with ⟨v, ch⟩; obtain ⟨hpos, hch⟩ := bestStep_spec h; subst hch
    obtain ⟨c, mc, fc⟩ := stepCovers M p hpos
    exact ⟨canonical c, List.mem_map.mpr ⟨c, mc, rfl⟩, feasible_canonical fc⟩

theorem frontier_cover {cap : List Nat} (M : Model cap) :
    ∀ (k : Nat) {bs : List (List Cut)}, (∃ b ∈ bs, Feasible M b) → ∃ q ∈ frontier cap k bs, Feasible M q
  | 0, _, h => h
  | k + 1, bs, ⟨b, hb, pb⟩ => by
    unfold frontier; dsimp only
    obtain ⟨q, hq, pq⟩ := firstStep_cover M pb
    have hmem : q ∈ sortDedup (bs.flatMap (firstStep cap)) := sortDedup_mem (List.mem_flatMap.mpr ⟨b, hb, hq⟩)
    cases hst : (sortDedup (bs.flatMap (firstStep cap)) == bs)
    · simp only [Bool.false_eq_true, ite_false]; exact frontier_cover M k ⟨q, hmem, pq⟩
    · simp only [ite_true]; exact ⟨b, hb, pb⟩

private theorem firstStepOrd_cover {cap : List Nat} (M : Model cap) (ord : List Nat)
    {b : List Cut} (p : Feasible M b) : ∃ q ∈ firstStepOrd cap ord b, Feasible M q := by
  unfold firstStepOrd; cases h : pickOrder cap b ord with
  | none => exact ⟨b, List.mem_cons_self, p⟩
  | some v =>
    obtain ⟨c, mc, fc⟩ := stepCovers M p (pickOrder_pos cap b ord h)
    exact ⟨canonical c, List.mem_map.mpr ⟨c, mc, rfl⟩, feasible_canonical fc⟩

theorem frontierOrd_cover {cap : List Nat} (M : Model cap) (ord : List Nat) :
    ∀ (k : Nat) {bs : List (List Cut)}, (∃ b ∈ bs, Feasible M b) → ∃ q ∈ frontierOrd cap ord k bs, Feasible M q
  | 0, _, h => h
  | k + 1, bs, ⟨b, hb, pb⟩ => by
    unfold frontierOrd; dsimp only
    obtain ⟨q, hq, pq⟩ := firstStepOrd_cover M ord pb
    have hmem : q ∈ sortDedup (bs.flatMap (firstStepOrd cap ord)) := sortDedup_mem (List.mem_flatMap.mpr ⟨b, hb, hq⟩)
    cases hst : (sortDedup (bs.flatMap (firstStepOrd cap ord)) == bs)
    · simp only [Bool.false_eq_true, ite_false]; exact frontierOrd_cover M ord k ⟨q, hmem, pq⟩
    · simp only [ite_true]; exact ⟨b, hb, pb⟩

private def selectCuts (board : List Cut) (mask : Nat) : List Cut :=
  board.filter (fun c => mask.testBit (board.idxOf c))

private def replayCuts (cap : List Nat) (board : List Cut) : List Nat → Option (List Nat)
  | [] => if frontier cap board.length [board] == [] then some [] else none
  | mask :: tr => let core := selectCuts board mask; Group4.CutCheck.check cap (core.length + 1) core tr

private theorem replayCuts_excluded {cap : List Nat} {board : List Cut} {recipe : List Nat}
    (checked : replayCuts cap board recipe = some []) (M : Model cap) (possible : Feasible M board) : False := by
  cases recipe with
  | nil =>
    simp only [replayCuts] at checked; split at checked
    next hfr =>
      obtain ⟨b, hb, _⟩ := frontier_cover M board.length (bs := [board]) ⟨board, by simp, possible⟩
      rw [beq_iff_eq.mp hfr] at hb; cases hb
    next => cases checked
  | cons mask tr =>
    have smaller : Feasible M (selectCuts board mask) := fun c member => possible c (List.mem_filter.mp member).1
    exact model_excluded checked M smaller
private theorem demand_from_cut {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b) (within : S.excess ≤ certificateCap) (v : Fin n) (trace : List Nat)
    (replay :
      let board := canonical (rootCuts n g z K.unbranchMask)
      let caps := rootCaps n certificateCap g z K.unbranchMask
      replayCuts (capOverride n caps v.val 2) board trace = some []) :
    3 ≤ (leaving D.parents (S.active (K.classWire v))).card := by
  by_contra! small
  let caps := rootCaps n certificateCap g z K.unbranchMask
  let model : Model (capOverride n caps v.val 2) := {
    side := actualSide S K.classWire
    opposite := actualSide_opposite S K.classWire
    capacity := actualSide_capacity S K.classWire _ (by
      intro w gates counted
      rw [getCapOverride caps _ _ w.isLt]
      by_cases equal : w.val = v.val
      · have same : w = v := Fin.ext equal
        subst w
        rw [if_pos rfl]
        have sub : gates ⊆ leaving D.parents (S.active (K.classWire v)) := by
          intro g hg
          obtain ⟨a, on⟩ := counted g hg
          exact S.onSide_boundary on
        exact (card_le_card sub).trans (by omega)
      · rw [if_neg equal]
        exact root_capacity S K.classWire K.classWire_raw
          K.classWire_end_injective neighbors g z K.unbranchMask
          certificateCap fit.on fit.off K.unbranch_mask_bit within w gates counted)
  }
  have possible : Feasible model (rootCuts n g z K.unbranchMask) := by
    intro cut member
    obtain ⟨bare, witness, paint⟩ := actualFeasible fit neighbors within cut member
    exact ⟨bare,witness,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
  exact replayCuts_excluded replay model (feasible_canonical possible)

private theorem tagged_caps {cap : List Nat} (i : Nat) :
    cap.getD i 0 ≤ (cap ++ [1]).getD i 0 := by
  by_cases h : i < cap.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _
      (by simp; omega : i < (cap ++ [1]).length)]
    rw [List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega : cap.length ≤ i)]
    exact Nat.zero_le _

private theorem tagged_cap {cap : List Nat} :
    (cap ++ [1]).getD cap.length 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [List.getElem_append_right]

private def taggedModel {cap : List Nat} (M : Model cap) (gate : Nat) (color : Bool) :
    Model (cap ++ [1]) where
  side := fun g v b => if v = cap.length then decide (g = gate ∧ b = color) else M.side g v b
  opposite := by
    intro g v on
    by_cases h : v = cap.length
    · simp [h] at on ⊢
      simp [on.2.symm]
    · simpa [h] using M.opposite g v (by simpa [h] using on)
  capacity := by
    intro v gates unique hit
    by_cases last : v = cap.length
    · rw [last,tagged_cap]
      have subset : gates.toFinset ⊆ {gate} := by
        intro g hg
        obtain ⟨b,on⟩ := hit g (List.mem_toFinset.mp hg)
        simp [last] at on
        simpa using on.1
      simpa [List.toFinset_card_of_nodup unique] using card_le_card subset
    · exact (M.capacity v gates unique (by simpa [last] using hit)).trans (tagged_caps v)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [Group4.Finite.one_shift_test] at h
  exact of_decide_eq_true h

private theorem rootCutInRange {n : Nat} {graph zeros : Graph} {u : Nat} {c : Cut}
    (h : c ∈ rootCuts n graph zeros u) (v : Nat) (out : n ≤ v) :
    c.posA.testBit v = false ∧ c.posB.testBit v = false ∧
      c.negA.testBit v = false ∧ c.negB.testBit v = false := by
  rcases rootCuts_cases h with ⟨a,b,_,rfl⟩ | ⟨a,_,rfl⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have neB : v ≠ b.val := by have := b.isLt; omega
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    have hB : (1 <<< b.val).testBit v = false := Bool.eq_false_iff.mpr (neB ∘ oneBit_hit)
    exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have masks (p : Nat → Bool) : (rootMask n p).testBit v = false :=
      Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge out) (rootMask_bit.mp yes).1)
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    exact ⟨hA,masks _,masks _,Nat.zero_testBit v⟩

private theorem taggedFeasible {n : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n) (gate : Nat) (color : Bool)
    (positive : Feasible M (rootCuts n graph zeros u)) :
    Feasible (taggedModel M gate color) (rootCuts n graph zeros u) := by
  intro c hc
  obtain ⟨bare, witness, paint⟩ := positive c hc
  have noTag := rootCutInRange hc caps.length (by omega)
  refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.left v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.right v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsLeft v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsRight v h

def positiveTag (n mask : Nat) : Cut := ⟨mask ||| (1 <<< n),0,0,0,0,0⟩
def negativeTag (n mask : Nat) : Cut := ⟨mask,0,1 <<< n,0,0,0⟩

private theorem sharedCuts_feasible {n mask : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n)
    (scope : ∀ v, mask.testBit v = true → v < n)
    (positive : Feasible M (rootCuts n graph zeros u)) {g h : Nat} (different : g ≠ h)
    {colorG colorH : Bool}
    (sharedG : ∀ v, mask.testBit v = true → M.side g v colorG = true)
    (sharedH : ∀ v, mask.testBit v = true → M.side h v colorH = true) :
    Feasible (taggedModel M g colorG)
      (positiveTag n mask :: negativeTag n mask :: rootCuts n graph zeros u) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | tail
  · refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v bit
      rw [positiveTag,Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with original | tag
      · have ne : v ≠ caps.length := by have := scope v original; omega
        simpa [taggedModel,ne] using sharedG v original
      · have equal : v = n := oneBit_hit tag
        simp [taggedModel,equal,size]
    · simp [positiveTag]
    · simp [positiveTag]
    · simp [positiveTag]
  · rcases List.mem_cons.mp tail with rfl | rest
    · refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
      · intro v bit
        have ne : v ≠ caps.length := by have := scope v bit; omega
        simpa [taggedModel,ne] using sharedH v bit
      · simp [negativeTag]
      · intro v bit
        have equal : v = n := oneBit_hit bit
        simp [taggedModel,equal,size,Ne.symm different]
      · simp [negativeTag]
    · exact taggedFeasible M size g colorG positive c rest

structure DemandTrace where
  vertex : Nat
  trace : List Nat

structure SharedCore where
  demands : List DemandTrace
  trace : List Nat

def SharedCore.mask (c : SharedCore) : Nat := maskOf (c.demands.map DemandTrace.vertex)

def SharedCore.check (g z : Graph) (u : Nat) (c : SharedCore) : Bool :=
  let n := g.length
  let board := rootCuts n g z u
  let caps := rootCaps n certificateCap g z u
  let basic := canonical board
  let tagged := canonical (positiveTag n c.mask :: negativeTag n c.mask :: board)
  decide (rootBranchCount n u + 1 = certificateCap) &&
    !c.demands.isEmpty &&
    c.demands.all (fun e => decide (e.vertex < n ∧
      (∀ j ∈ List.range n, rootEligible n g z u e.vertex j = true → j = e.vertex)) &&
      replayCuts (capOverride n caps e.vertex 2) basic e.trace == some []) &&
    replayCuts (caps ++ [1]) tagged c.trace == some []

theorem SharedCore.excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (c : SharedCore) {K : Numbered S n} {G Z : Graph} (fit : Extends K G Z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap)
    (good : c.check G Z K.unbranchMask = true) : False := by
  classical
  have width := fit.1
  subst n
  cases c with
  | mk demands trace =>
    dsimp only [SharedCore.check] at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good
    obtain ⟨⟨⟨count,nonempty⟩,tests⟩,done⟩ := good
    let B : Finset (Fin G.length) := univ.filter fun a => !K.unbranchMask.testBit a.val = true
    let terminal (a : Fin G.length) := D.endWire (K.classWire a)
    let T := B.image terminal
    let mask := maskOf (demands.map DemandTrace.vertex)
    let indices : Finset (Fin G.length) := univ.filter fun a => mask.testBit a.val = true
    let X : Finset (Fin N) := indices.image K.classWire
    have cardT : T.card + 1 = certificateCap := by
      have eq : T.card = rootBranchCount G.length K.unbranchMask := by
        have inj : Function.Injective terminal := fun a b same => K.classWire_end_injective same
        change (B.image terminal).card = _
        rw [card_image_of_injective B inj]
        exact (count_range_mask G.length (fun a => !K.unbranchMask.testBit a)).symm
      omega
    have branch (q : Fin N) (hq : q ∈ T) : 2 ≤ D.outdeg q := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      have no : !K.unbranchMask.testBit a.val = true := (mem_filter.mp ha).2
      by_contra! small
      have un : ¬ S.Branch (K.classWire a) := by
        unfold Sparse.Branch
        exact not_le.mpr small
      rw [(K.unbranch_mask_bit a).mpr un] at no
      contradiction
    have single (x : Fin G.length)
        (only : ∀ j ∈ List.range G.length,
          rootEligible G.length G Z K.unbranchMask x.val j = true → j = x.val) :
        (S.active (K.classWire x) ∩ T).card ≤ 1 := by
      have sub : S.active (K.classWire x) ∩ T ⊆ {terminal x} := by
        intro q hq
        obtain ⟨active,hit⟩ := mem_inter.mp hq
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
        have on := S.active_eq.mp active
        have eligible : rootEligible G.length G Z K.unbranchMask x.val a.val = true := by
          unfold rootEligible
          apply Bool.and_eq_true_iff.mpr
          refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩
          intro j hj
          let y : Fin G.length := ⟨j,List.mem_range.mp hj⟩
          by_cases edge : rootEdge G a.val y.val = true
          · apply Bool.or_eq_true_iff.mpr
            right
            cases off : knownZero Z x.val y.val
            · rfl
            exfalso
            have hit := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
            rcases Bool.or_eq_true_iff.mp off with same | known
            · have eq : x = y := Fin.ext (beq_iff_eq.mp same)
              exact S.not_loop (K.classWire_raw y) (eq ▸ hit)
            · exact fit.off x y known hit
          · simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
        have same : a = x := Fin.ext (only a.val (List.mem_range.mpr a.isLt) eligible)
        simp [same]
      simpa using card_le_card sub
    have demandInfo (e : DemandTrace) (he : e ∈ demands) :
        e.vertex < G.length ∧
        (∀ j ∈ List.range G.length, rootEligible G.length G Z K.unbranchMask e.vertex j = true → j = e.vertex) ∧
        let board := canonical (rootCuts G.length G Z K.unbranchMask)
        let caps := rootCaps G.length certificateCap G Z K.unbranchMask
        replayCuts (capOverride G.length caps e.vertex 2) board e.trace = some [] := by
      have he' := List.all_eq_true.mp tests e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he'
      rcases he' with ⟨⟨inside,one⟩,replay⟩
      exact ⟨inside,one,replay⟩
    have toDemand (v : Nat) (h : mask.testBit v = true) :
        ∃ e ∈ demands, e.vertex = v := by
      change (maskOf (demands.map DemandTrace.vertex)).testBit v = true at h
      rw [maskOf_bit,decide_eq_true_eq] at h
      exact List.mem_map.mp h
    have nonemptyX : X.Nonempty := by
      cases demands with
      | nil => simp at nonempty
      | cons head tail =>
        have h : head ∈ head :: tail := List.mem_cons_self
        let a : Fin G.length := ⟨head.vertex,(demandInfo head h).1⟩
        refine ⟨K.classWire a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
        change (maskOf ((head :: tail).map DemandTrace.vertex)).testBit head.vertex = true
        rw [maskOf_bit,decide_eq_true_eq]
        exact List.mem_map_of_mem h
    have hasDemand (a : Fin G.length) (ha : a ∈ indices) :
        ∃ e ∈ demands, e.vertex = a.val := toDemand _ (mem_filter.mp ha).2
    have input : X ⊆ D.input := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact K.classWire_raw a
    have limited (x : Fin N) (hx : x ∈ X) : (S.active x ∩ T).card ≤ 1 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      exact single a (equal ▸ (demandInfo e he).2.1)
    have enough (x : Fin N) (hx : x ∈ X) : 3 ≤ (leaving D.parents (S.active x)).card := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      exact demand_from_cut fit neighbors within a e.trace (equal ▸ (demandInfo e he).2.2)
    obtain ⟨shared,big,each⟩ := S.common_branch_of_four T X cardT within branch nonemptyX input limited enough
    obtain ⟨g,h,different,⟨a,onG⟩,⟨b,onH⟩⟩ :=
      S.tight_group_boundaries X shared nonemptyX input big each
    let M := actualModel fit neighbors within
    let caps := rootCaps G.length certificateCap G Z K.unbranchMask
    have size : caps.length = G.length := by simp [caps,rootCaps]
    have scope (v : Nat) (bit : mask.testBit v = true) : v < G.length := by
      obtain ⟨e,he,rfl⟩ := toDemand v bit
      exact (demandInfo e he).1
    let colorG := wireColor D g a
    let colorH := wireColor D h b
    have sharedG (v : Nat) (bit : mask.testBit v = true) : M.side g.val v colorG = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire g q colorG).mpr ⟨a,onG _ hit,rfl⟩
    have sharedH (v : Nat) (bit : mask.testBit v = true) : M.side h.val v colorH = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire h q colorH).mpr ⟨b,onH _ hit,rfl⟩
    have positive := sharedCuts_feasible M size scope (actualFeasible fit neighbors within)
      (fun eq => different (Fin.ext eq)) sharedG sharedH
    exact replayCuts_excluded done _ (feasible_canonical positive)

end Target

namespace Target

open Group4.Fanout Group4.Finite Group4.CutCheck

private theorem line_neighbors_row : ∀ r : Fin 6, ∃ c : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem line_neighbors_col : ∀ c : Fin 6, ∃ r : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

theorem Realization.neighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b := by
  let v := K.classRaw a
  have eq : K.classIndex v = a := K.classIndex_raw a
  by_cases isRow : v.val < 6
  · let r : Fin 6 := ⟨v.val,isRow⟩
    have vr : v = Fin.castAdd 6 r := Fin.ext rfl
    obtain ⟨c,edge⟩ := line_neighbors_row r
    refine ⟨K.classIndex (Fin.natAdd 6 c), ?_⟩
    rw [← eq, vr]
    exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
  · let c : Fin 6 := ⟨v.val-6,by have := v.isLt; omega⟩
    have vc : v = Fin.natAdd 6 c := by
      apply Fin.ext
      simp [c]
      omega
    obtain ⟨r,edge⟩ := line_neighbors_col c
    refine ⟨K.classIndex (Fin.castAdd 6 r), ?_⟩
    rw [← eq, vc]
    exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))

structure CutCore where
  cuts : List Cut
  trace : List Nat

def CutCore.check (g z : Graph) (u : Nat) (c : CutCore) : Bool :=
  c.cuts.all (fun cut => (canonical (rootCuts g.length g z u)).contains cut) &&
    (Group4.CutCheck.check (rootCaps g.length certificateCap g z u)
      (c.cuts.length + 1) c.cuts c.trace == some [])

theorem CutCore.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (bound : S.excess ≤ certificateCap) {core : CutCore}
    (checked : core.check g z K.unbranchMask = true) : False := by
  have width := fit.1
  subst n
  let separate := K.classWire_end_injective
  let pos := fun a b h => fit.on a b h
  let neg := fun a b h => fit.off a b h
  let label := fun a => K.unbranch_mask_bit a
  let model := numberedRootModel S K.classWire K.classWire_raw separate neighbors g z
    K.unbranchMask certificateCap pos neg label bound
  have good : Feasible model (rootCuts g.length g z K.unbranchMask) :=
    rootCuts_feasible S K.classWire K.classWire_raw separate neighbors g z
      K.unbranchMask certificateCap pos neg label bound
  have checks := Bool.and_eq_true_iff.mp checked
  have subset (c : Cut) (hc : c ∈ core.cuts) :
      c ∈ canonical (rootCuts g.length g z K.unbranchMask) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 c hc)
  have base := feasible_canonical good
  have reduced : Feasible model core.cuts := fun c hc => base c (subset c hc)
  exact model_excluded (beq_iff_eq.mp checks.2) model reduced


abbrev ResidualLeaf := Matching × Nat × Graph × Graph

inductive Coverage where
  | blocked
  | cut (core : CutCore)
  | shared (core : SharedCore)
  | front
  | subfront (cuts : List Cut) (ord : List Nat)
  | leaf
  | split (a b : Nat) (negative positive : Coverage)

def Coverage.check (leaves : List ResidualLeaf) (m : Matching) (g z : Graph) (u : Nat) : Coverage → Bool
  | .blocked => !(singleSpill g z u && pays g z u certificateCap)
  | .cut core => core.check g z u
  | .shared core => core.check g z u
  | .front => let board := rootCuts g.length g z u; let caps := rootCaps g.length certificateCap g z u; frontier caps board.length [canonical board] == []
  | .subfront cuts ord => let canon := canonical (rootCuts g.length g z u); let caps := rootCaps g.length certificateCap g z u; cuts.all (fun c => canon.contains c) && (frontierOrd caps ord cuts.length [canonical cuts] == [])
  | .leaf => leaves.contains (m, u, g, z)
  | .split a b no yes => decide (a < g.length ∧ b < g.length) && (no.check leaves m g (addEdge z a b) u && yes.check leaves m (addEdge g a b) z u)

theorem Coverage.reaches {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ certificateCap)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    {leaves : List ResidualLeaf} {m : Matching}
    (tree : Coverage) {g z : Graph} (fit : Extends K g z)
    (checked : tree.check leaves m g z K.unbranchMask = true) :
    ∃ G Z, (m, K.unbranchMask, G, Z) ∈ leaves ∧ Extends K G Z := by
  induction tree generalizing g z with
  | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at checked
  | cut core => exact (CutCore.excludes fit neighbors bound checked).elim
  | shared core => exact (core.excluded fit neighbors bound checked).elim
  | front =>
    have width := fit.1; subst n
    let model := numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors g z K.unbranchMask certificateCap (fun a b h => fit.on a b h) (fun a b h => fit.off a b h) (fun a => K.unbranch_mask_bit a) bound
    have good := rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors g z K.unbranchMask certificateCap (fun a b h => fit.on a b h) (fun a b h => fit.off a b h) (fun a => K.unbranch_mask_bit a) bound
    have hfr : frontier (rootCaps g.length certificateCap g z K.unbranchMask) (rootCuts g.length g z K.unbranchMask).length [canonical (rootCuts g.length g z K.unbranchMask)] = [] := beq_iff_eq.mp checked
    obtain ⟨b, hb, _⟩ := frontier_cover model (rootCuts g.length g z K.unbranchMask).length (bs := [canonical (rootCuts g.length g z K.unbranchMask)]) ⟨canonical (rootCuts g.length g z K.unbranchMask), by simp, feasible_canonical good⟩
    rw [hfr] at hb; cases hb
  | subfront cuts ord =>
    have width := fit.1; subst n
    simp only [Coverage.check, Bool.and_eq_true, beq_iff_eq] at checked
    let model := numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors g z K.unbranchMask certificateCap (fun a b h => fit.on a b h) (fun a b h => fit.off a b h) (fun a => K.unbranch_mask_bit a) bound
    have good := rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors g z K.unbranchMask certificateCap (fun a b h => fit.on a b h) (fun a b h => fit.off a b h) (fun a => K.unbranch_mask_bit a) bound
    have base := feasible_canonical good
    have sub : Feasible model cuts := fun c hc => base c (List.contains_iff_mem.mp (List.all_eq_true.mp checked.1 c hc))
    obtain ⟨b, hb, _⟩ := frontierOrd_cover model ord cuts.length (bs := [canonical cuts]) ⟨canonical cuts, List.mem_cons_self, feasible_canonical sub⟩
    rw [checked.2] at hb; cases hb
  | leaf => exact ⟨g, z, List.contains_iff_mem.mp checked, fit⟩
  | split a b no yes noSound yesSound =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    rcases fit.split checked.1.1 checked.1.2 with left | right
    · exact noSound left checked.2.1
    · exact yesSound right checked.2.2

structure CutRow where
  key : EndpointCase
  pos : Graph
  neg : Graph
  tree : Coverage

def CutRow.check (leaves : List ResidualLeaf) (r : CutRow) : Bool := decide (forcedGraph r.key.1 true = r.pos ∧ forcedGraph r.key.1 false = r.neg) && r.tree.check leaves r.key.1 r.pos r.neg r.key.2

theorem CutRow.reaches {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (hcap : S.excess ≤ 5) {leaves : List ResidualLeaf} {r : CutRow} (eq : r.key = (K.matching,K.numbered.unbranchMask))
    (ok : r.check leaves = true) : ∃ G Z, (K.matching, K.numbered.unbranchMask, G, Z) ∈ leaves ∧ Extends K.numbered G Z := by
  simp only [CutRow.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pos := ok.1.1; have neg := ok.1.2; rw [eq] at pos neg
  have support := K.extends_forced; rw [pos,neg] at support
  have cert := ok.2; rw [eq] at cert
  exact r.tree.reaches hcap K.neighbors support cert
end Target
end BScr

namespace BScr.Target
open SparseFoundation.Group4.Fanout
private def cP (a b : Nat) : SparseFoundation.Group4.CutCheck.Cut := ⟨a,b,0,0,0,0⟩
private def cZ (a b c d : Nat) : SparseFoundation.Group4.CutCheck.Cut := ⟨a,b,c,d,0,0⟩
private def cK (a b c d e f : Nat) : SparseFoundation.Group4.CutCheck.Cut := ⟨a,b,c,d,e,f⟩
def residualLeaves : List ResidualLeaf := [
([],3642,[3520,256,960,704,1344,128,29,45,23,12,17,1],[574,3837,3131,3383,2735,3935,4002,3922,3816,3571,3054,2046]),
([],3882,[3520,256,960,704,1344,128,29,45,23,12,17,1],[512,3776,3072,3328,2688,3904,34,18,40,51,46,62]),
([(5,2)],1813,[174,1729,1,449,448,577,58,27,24,34,2],[1873,256,1984,1536,1537,1408,5,36,39,29,61]),
([(5,4)],1813,[162,1473,256,960,704,321,58,27,46,24,2],[1885,512,1729,1025,1281,1664,5,36,17,39,61]),
([(3,4)],1829,[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61]),
([(3,4),(5,2)],779,[484,188,707,2,450,67,53,23,17,4],[539,835,256,961,513,896,10,40,46,59]),
([(2,4),(4,1)],316,[454,245,707,128,322,2,23,15,17,4],[569,778,312,887,685,989,936,880,750,507]),
([(2,4),(4,1)],316,[454,245,707,128,322,2,151,335,145,4],[569,778,312,887,685,989,808,560,622,507]),
([(2,5)],1596,[962,1473,256,704,1344,128,27,299,151,9,18],[1085,572,1787,1335,687,1887,1956,1620,1640,1526,1005]),
([(2,5)],1596,[962,1477,258,704,1344,128,27,299,151,9,18],[1085,568,1785,1335,687,1887,1956,1620,1640,1526,1005]),
([(1,1)],1848,[174,1733,451,321,704,1,30,23,12,18,2],[1873,312,1592,1718,1327,2014,1953,1896,1779,1517,1021]),
([(1,1)],1848,[174,1733,451,321,704,1,30,1047,12,18,130],[1873,312,1592,1718,1327,2014,1953,872,1779,1517,893]),
([(1,1)],1848,[174,1733,483,321,704,5,30,23,12,18,2],[1873,312,1560,1718,1327,2010,1953,1896,1779,1517,1021]),
([(1,1)],1848,[174,1733,483,321,704,5,30,1047,12,18,130],[1873,312,1560,1718,1327,2010,1953,872,1779,1517,893]),
([(1,1),(5,2)],944,[30,45,843,199,193,322,60,24,36,4],[993,978,176,816,814,669,899,871,731,507]),
([(1,5)],1593,[258,1477,962,704,1344,128,30,302,151,12,18],[1789,568,1081,1335,687,1887,1953,1617,1640,1523,1005]),
([(1,5)],1593,[258,1477,994,704,1344,132,30,302,151,12,18],[1789,568,1049,1335,687,1883,1953,1617,1640,1523,1005])]

private def cutBatch0 : List CutRow := [
⟨([],3642),[3520,256,960,704,1344,128,29,45,23,12,17,1],[512,3776,3072,3328,2688,3904,34,18,40,51,46,62],(.split 1 3 (.split 1 4 (.split 1 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 9 10 (.split 9 11 (.split 10 11 (.split 0 1 (.split 0 3 (.split 0 4 (.split 0 5 (.split 1 2 (.split 2 3 (.split 2 4 (.split 2 5 (.split 6 9 (.split 6 10 (.split 6 11 (.split 7 9 (.split 7 10 (.split 7 11 (.split 8 9 (.split 8 10 (.split 8 11 (.split 0 2 (.split 6 7 (.split 6 8 (.split 7 8 .leaf .front) .blocked) .blocked) (.cut ⟨[cP 1 4,cZ 1 2048 0 1595,cZ 2 256 3896 0,cP 4 256,cZ 12 512 0 3391,cZ 16 1344 4078 0,cZ 17 1024 0 2751],[0,2,8]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) (.cut ⟨[cP 1 128,cZ 1 2048 0 1595,cZ 2 256 3896 0,cP 4 256,cZ 8 704 3827 0,cZ 12 512 0 3391,cZ 16 1344 3950 0,cZ 17 1024 0 2751,cZ 32 132 3742 0],[3,0,2,4,7,8]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) (.cut ⟨[cP 1 128,cZ 1 2048 0 1595,cZ 2 288 3960 0,cZ 8 704 3827 0,cZ 17 1024 0 2747,cZ 32 130 3802 0],[0,7]⟩)) .blocked) .blocked)⟩,
⟨([],3882),[3520,256,960,704,1344,128,29,45,23,12,17,1],[512,3776,3072,3328,2688,3904,34,18,40,51,46,62],.leaf⟩,
⟨([(5,0)],1844),[122,1729,128,449,321,641,27,46,24,34,2],[1925,256,1857,1536,1664,1344,36,17,39,29,61],(.cut ⟨[cP 1 64,cP 2 64,cP 2 128,cZ 2 1024 0 822,cZ 16 321 2023 0,cZ 32 641 1949 0,cZ 34 512 0 1398],[0,5,6]⟩)⟩,
⟨([(5,0)],1940),[122,1729,128,449,321,641,27,46,24,34,2],[1925,256,1857,1536,1664,1344,36,17,39,29,61],(.split 2 4 (.split 7 8 (.split 7 9 (.split 7 10 (.split 8 9 (.split 8 10 (.split 9 10 (.split 2 3 (.split 3 4 (.split 1 2 (.split 1 4 (.split 2 5 (.split 4 5 (.split 6 7 (.cut ⟨[cP 1 32,cP 1 64,cP 2 64,cZ 16 321 2023 0,cZ 34 512 0 1526,cZ 46 128 0 1919],[0,5,6]⟩) (.cut ⟨[cP 1 32,cP 1 64,cP 2 64,cZ 16 321 2023 0,cZ 34 512 0 1526,cZ 110 128 0 1919],[0,5,6]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(5,2)],1813),[174,1729,1,449,448,577,58,27,24,34,2],[1873,256,1984,1536,1537,1408,5,36,39,29,61],.leaf⟩,
⟨([(5,2)],1844),[174,1729,1,449,448,577,58,27,24,34,2],[1873,256,1984,1536,1537,1408,5,36,39,29,61],(.cut ⟨[cZ 1 4 0 1905,cP 1 8,cP 1 128,cP 2 128,cZ 2 1024 0 822,cZ 16 448 2023 0,cZ 32 577 1885 0,cZ 34 512 0 1462],[1,5,7,0,0,0]⟩)⟩,
⟨([(5,4)],1813),[162,1473,256,960,704,321,58,27,46,24,2],[1885,512,1729,1025,1281,1664,5,36,17,39,61],.leaf⟩,
⟨([(3,2),(4,1)],809),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.cut ⟨[cZ 1 222 1022 0,cP 2 4,cP 2 16,cP 2 64,cP 4 64,cZ 4 512 0 429,cZ 6 256 0 687,cP 16 64,cP 16 128],[4,4,6,1,1,2,1,2,1,2,2,2,4,6,1,1,2,1,2,1,2,2,2,4,6,1,1,2,1,2,1,2,2,2]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch0Passed : cutBatch0.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch1 : List CutRow := [
⟨([(3,2),(4,1)],682),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.split 3 5 (.split 7 9 (.split 2 3 (.split 2 5 (.split 7 8 (.split 8 9 (.split 3 4 (.split 4 5 (.split 6 7 (.split 6 9 (.split 2 4 .blocked (.subfront [cP 1 4,cP 1 16,cP 1 64,cZ 2 373 1021 0,cP 4 16,cP 4 64,cP 16 64] [0,2,4,6,1,5,8])) .blocked) (.cut ⟨[cP 1 16,cP 1 64,cZ 2 373 1021 0,cP 16 64,cZ 81 128 0 891],[0,4]⟩)) .blocked) .blocked) .blocked) (.cut ⟨[cP 1 16,cP 1 64,cZ 2 373 1021 0,cP 4 64,cP 4 256,cP 16 64,cZ 128 273 827 0],[2,8,0,4]⟩)) .blocked) .blocked) (.cut ⟨[cP 1 16,cP 1 64,cZ 2 373 1021 0,cP 4 64,cP 16 64,cZ 128 529 827 0,cZ 132 512 0 174],[2,7,0,4]⟩)) .blocked)⟩,
⟨([(3,2),(4,1)],572),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],.front⟩,
⟨([(3,2),(4,1)],684),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.subfront [cP 1 2,cP 1 16,cP 1 64,cP 2 16,cP 2 64,cZ 4 835 1019 0,cP 16 64] [0,1,6,2,4,8,9])⟩,
⟨([(3,2),(4,1)],824),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.subfront [cP 1 2,cP 1 4,cP 1 64,cP 2 4,cP 2 64,cP 4 64,cZ 16 195 1007 0] [0,1,6,2,4,7])⟩,
⟨([(3,2),(4,1)],1000),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.split 3 5 (.split 6 7 (.split 6 8 (.split 6 9 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 (.split 4 5 (.split 2 4 .front (.shared ⟨[⟨0,[]⟩,⟨1,[]⟩,⟨2,[]⟩,⟨4,[4095,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩],[]⟩)) .front) .blocked) .blocked) .blocked) .blocked) .blocked) (.split 7 9 (.split 8 9 (.split 2 3 (.split 2 5 (.split 3 4 (.split 4 5 (.split 2 4 .blocked (.shared ⟨[⟨0,[]⟩,⟨1,[]⟩,⟨2,[]⟩,⟨4,[4095,7,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩],[16383,7,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩)) (.cut ⟨[cZ 1 8 0 993,cP 1 16,cP 2 4,cZ 4 512 0 492,cZ 18 32 0 986,cZ 23 64 0 959,cZ 128 273 889 0,cZ 134 256 0 750],[0,1,2,4]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked) .blocked) .blocked) .front)⟩,
⟨([(3,2),(4,1)],744),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],.front⟩,
⟨([(3,2),(4,1)],872),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],.front⟩,
⟨([(3,2),(4,1)],936),[222,373,835,1,195,2,23,17,6,4],[801,650,128,962,768,961,40,46,57,59],(.split 3 5 (.split 7 8 (.split 7 9 (.split 8 9 (.subfront [cP 1 2,cP 1 16,cP 1 64,cP 2 4,cP 2 16,cP 2 64,cP 4 64,cZ 4 512 0 428,cZ 6 256 0 686,cP 16 64,cZ 17 128 0 825] [2,0,4,6,1,7,8,9]) .blocked) .blocked) (.subfront [cP 1 16,cP 1 64,cP 2 4,cP 2 64,cP 4 64,cP 16 64,cZ 128 273 825 0,cZ 134 256 0 686] [8,7,6,4,2,1,0])) (.split 7 8 (.split 7 9 (.split 8 9 (.subfront [cP 1 2,cP 1 16,cP 1 64,cP 2 16,cP 2 64,cZ 10 32 0 970,cP 16 64,cZ 17 128 0 825] [0,1,6,4,3,5,7]) .blocked) .blocked) (.subfront [cP 1 16,cP 1 64,cP 2 4,cP 2 64,cP 4 64,cP 16 64,cZ 128 273 825 0,cZ 134 256 0 686] [8,7,6,4,2,1,0])))⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch1Passed : cutBatch1.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch2 : List CutRow := [
⟨([(3,2),(4,1),(5,4)],277),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.cut ⟨[cZ 1 250 510 0,cP 2 8,cP 2 32,cP 2 64,cZ 4 10 411 0,cP 8 64,cZ 8 256 0 157,cP 32 64,cP 32 128],[5,5,6,1,1,3,1,3,1,3,3,3,5,6,1,1,3,1,3,1,3,3,3,5,6,1,1,3,1,3,1,3,3,3]⟩)⟩,
⟨([(3,2),(4,1),(5,4)],402),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.split 7 8 (.split 3 4 (.split 4 5 (.split 6 7 (.split 6 8 (.split 3 5 .blocked (.subfront [cP 1 8,cP 1 32,cP 1 64,cZ 2 109 509 0,cP 8 32,cP 8 64,cP 32 64] [0,3,5,6,1,2])) .blocked) (.cut ⟨[cP 1 32,cP 1 64,cZ 2 109 509 0,cP 32 64,cZ 97 128 0 375],[0,5]⟩)) .blocked) .blocked) .blocked)⟩,
⟨([(3,2),(4,1),(5,4)],308),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.subfront [cP 1 2,cP 1 8,cP 1 64,cP 2 8,cP 2 64,cP 8 64,cZ 32 195 479 0] [0,1,6,3,5,7])⟩,
⟨([(3,2),(4,1),(5,4)],468),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.split 6 7 (.split 6 8 (.split 7 8 (.split 3 4 (.split 4 5 (.split 3 5 (.cut ⟨[cP 1 2,cP 1 32,cP 2 8,cP 2 32,cZ 4 10 506 0,cZ 8 256 0 252,cZ 33 128 0 381,cZ 43 64 0 447],[3,0,5,1,1,1,1,1]⟩) (.shared ⟨[⟨0,[]⟩,⟨1,[2047,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨3,[]⟩,⟨5,[2047,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]⟩],[]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(3,2),(4,1),(5,4)],340),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.cut ⟨[cP 1 32,cP 1 128,cP 32 128,cZ 43 64 0 447],[0,5]⟩)⟩,
⟨([(3,2),(4,1),(5,4)],404),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.split 7 8 (.split 3 4 (.split 4 5 (.split 6 7 (.subfront [cP 1 2,cP 1 32,cP 1 64,cP 2 8,cP 2 32,cP 2 64,cZ 4 10 410 0,cP 8 64,cZ 8 256 0 156,cP 32 64,cZ 33 128 0 309] [3,0,5,6,1,2,7,8]) .front) .blocked) .blocked) .blocked)⟩,
⟨([(3,2),(4,1),(5,4)],312),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.cut ⟨[cP 1 2,cP 1 64,cP 2 64,cZ 8 327 503 0,cZ 32 195 479 0],[0,1]⟩)⟩,
⟨([(3,2),(4,1),(5,4)],408),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],(.subfront [cP 1 2,cP 1 32,cP 1 64,cP 2 32,cP 2 64,cZ 8 327 503 0,cP 32 64] [0,1,6,2,3,5,8])⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch2Passed : cutBatch2.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch3 : List CutRow := [
⟨([(3,2),(4,1),(5,4)],464),[250,109,10,327,1,195,43,33,8],[261,402,501,128,454,260,20,30,55],.front⟩,
⟨([(3,2),(4,3)],809),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cZ 1 222 1022 0,cP 2 64,cZ 6 256 0 687,cP 16 64,cP 16 128],[1,4,6]⟩)⟩,
⟨([(3,2),(4,3)],558),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 16,cP 1 64,cZ 2 337 893 0,cZ 4 961 1019 0,cP 16 64],[0,6]⟩)⟩,
⟨([(3,2),(4,3)],938),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 16,cP 1 64,cZ 2 337 1017 0,cP 16 64,cZ 53 128 0 895],[0,4]⟩)⟩,
⟨([(3,2),(4,3)],682),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 16,cP 1 64,cZ 2 337 1017 0,cP 16 64,cZ 53 128 0 895],[0,4]⟩)⟩,
⟨([(3,2),(4,3)],810),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 4,cP 1 16,cP 1 64,cP 1 128,cZ 2 337 889 0,cP 4 128,cZ 4 512 0 302,cP 16 64],[4,6]⟩)⟩,
⟨([(3,2),(4,3)],906),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 16,cP 1 64,cZ 2 337 1017 0,cP 16 64,cZ 53 128 0 895],[0,4]⟩)⟩,
⟨([(3,2),(4,3)],572),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 64,cP 1 128,cP 2 64,cZ 4 961 1019 0,cZ 16 195 1007 0,cZ 32 128 670 0],[0,6,7]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch3Passed : cutBatch3.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch4 : List CutRow := [
⟨([(3,2),(4,3)],824),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 2,cP 1 64,cP 4 64,cZ 6 256 0 702,cZ 16 195 1007 0],[0,1,6]⟩)⟩,
⟨([(3,2),(4,3)],1000),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 4,cP 1 16,cP 2 16,cZ 4 512 0 494,cZ 6 256 0 750,cZ 23 64 0 959,cZ 53 128 0 895],[0,4,2]⟩)⟩,
⟨([(3,2),(4,3)],744),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 2,cP 1 4,cP 1 16,cP 2 16,cZ 23 64 0 959,cZ 53 128 0 895],[1,4]⟩)⟩,
⟨([(3,2),(4,3)],872),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 2,cP 1 4,cP 1 16,cZ 6 256 0 750,cP 16 128,cZ 23 64 0 959],[1,4,0,0,0]⟩)⟩,
⟨([(3,2),(4,3)],936),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cP 1 2,cP 1 16,cP 2 16,cZ 53 128 0 895],[0,4]⟩)⟩,
⟨([(3,2),(4,3)],968),[222,337,961,1,195,128,23,53,6,4],[801,686,2,962,768,835,40,10,57,59],(.cut ⟨[cZ 1 8 0 993,cP 1 16,cP 2 16,cZ 6 256 0 750,cZ 23 64 0 959,cZ 53 128 0 895],[0,1,4]⟩)⟩,
⟨([(3,2),(4,3),(5,5)],308),[250,353,136,453,1,195,43,45,10],[261,158,375,2,454,260,20,18,53],(.cut ⟨[cP 1 2,cP 1 128,cZ 4 136 442 0,cP 8 128,cZ 10 256 0 190,cZ 32 195 479 0],[0,1,7]⟩)⟩,
⟨([(3,4)],1829),[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61],.leaf⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch4Passed : cutBatch4.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch5 : List CutRow := [
⟨([(3,4)],2020),[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61],(.shared ⟨[⟨0,[511,2,1,5,0,0,0,0,0,0,0,0,0,0]⟩,⟨4,[511,2,4]⟩],[2047,2,1,5,4,4,4]⟩)⟩,
⟨([(3,4)],1892),[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61],(.cut ⟨[cP 1 2,cP 2 128,cP 8 128,cZ 9 512 0 1389,cZ 27 64 0 1983,cZ 30 256 0 1791],[0,1,3]⟩)⟩,
⟨([(3,4)],1956),[722,1473,256,960,321,128,27,43,30,9,2],[1325,512,1729,1025,1664,1857,36,20,33,54,61],(.cut ⟨[cP 1 16,cP 2 64,cZ 2 1024 0 934,cP 8 64,cZ 9 512 0 1453,cP 16 64,cZ 30 256 0 1791,cZ 43 128 0 1903],[1,3,4,0,6]⟩)⟩,
⟨([(3,4),(5,2)],779),[484,188,707,2,450,67,53,23,17,4],[539,835,256,961,513,896,10,40,46,59],.leaf⟩,
⟨([(3,4),(5,2)],842),[484,188,707,2,450,67,53,23,17,4],[539,835,256,961,513,896,10,40,46,59],(.cut ⟨[cP 1 4,cZ 2 188 1021 0,cP 4 128,cP 16 128,cZ 17 256 0 603,cZ 53 64 0 959],[0,2,4]⟩)⟩,
⟨([(3,4),(4,1)],569),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cZ 1 326 894 0,cP 2 4,cP 2 64,cP 4 64,cZ 16 450 1007 0],[1,6]⟩)⟩,
⟨([(3,4),(4,1)],937),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.shared ⟨[⟨2,[2047,0,3,2,2,2,2,2,2,2]⟩,⟨4,[2047,0,3,2,2,4,4,1,1,1,4,1,1,1,4,1,1,1,2,4,4,1,1,1,4,1,1,1,4,1,1,1,2,4,4,1,1,1,4,1,1,1,4,1,1,1]⟩,⟨6,[2047,0,3,2,2,6,6,6,6,2,6,6,6,6,2,6,6,6,6]⟩],[8191,0,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩)⟩,
⟨([(3,4),(4,1)],681),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cZ 1 326 1006 0,cP 2 4,cP 2 64,cP 4 64,cZ 30 128 0 895],[1,2]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch5Passed : cutBatch5.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch6 : List CutRow := [
⟨([(3,4),(4,1)],809),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],.front⟩,
⟨([(3,4),(4,1)],929),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cZ 1 326 1006 0,cP 2 4,cP 2 64,cP 4 64,cZ 30 128 0 895],[1,2]⟩)⟩,
⟨([(3,4),(4,1)],810),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 64,cZ 2 245 1021 0,cP 4 64,cZ 4 512 0 302,cZ 17 256 0 699],[0,2,6]⟩)⟩,
⟨([(3,4),(4,1)],572),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 64,cP 2 64,cP 2 128,cZ 4 707 1019 0,cZ 8 128 693 0,cZ 16 450 1007 0],[1,6,7]⟩)⟩,
⟨([(3,4),(4,1)],812),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 2,cP 1 64,cP 2 64,cZ 4 707 1019 0],[0,1]⟩)⟩,
⟨([(3,4),(4,1)],1000),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 2,cP 1 4,cP 2 4,cZ 23 64 0 959,cZ 30 128 0 895],[1,2]⟩)⟩,
⟨([(3,4),(4,1)],744),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 2 4,cP 2 16,cZ 4 512 0 492,cP 16 256,cZ 23 64 0 959,cZ 30 128 0 895],[1,2,4]⟩)⟩,
⟨([(3,4),(4,1)],872),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 4,cP 2 16,cZ 2 32 0 842,cP 2 128,cZ 4 512 0 364,cP 16 128,cZ 17 256 0 761,cZ 23 64 0 959],[0,2,4,1,1,1,1,1,1]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch6Passed : cutBatch6.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch7 : List CutRow := [
⟨([(3,4),(4,1)],936),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.subfront [cP 2 4,cP 2 64,cP 4 64,cZ 30 128 0 895] [1,2,3,4,6,7])⟩,
⟨([(3,4),(4,1)],992),[326,245,707,128,450,2,23,30,17,4],[697,778,256,835,513,961,40,33,46,59],(.cut ⟨[cP 1 2,cP 1 4,cP 2 4,cZ 23 64 0 959,cZ 30 128 0 895],[0,1]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],405),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cZ 1 202 478 0,cP 2 8,cP 2 64,cZ 4 58 507 0,cP 8 64],[1,3]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],277),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cZ 1 202 478 0,cP 2 8,cP 2 64,cZ 4 58 507 0,cP 8 64],[1,3]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],389),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cZ 1 202 478 0,cP 2 8,cP 2 64,cZ 4 58 507 0,cP 8 64],[1,6]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],305),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cZ 1 202 510 0,cP 2 8,cP 2 64,cP 8 64,cZ 32 198 479 0],[1,6]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],401),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cZ 1 202 478 0,cP 2 4,cP 2 8,cP 2 64,cP 8 64],[3,6]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],402),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 1 64,cZ 2 109 509 0,cP 8 64,cZ 8 256 0 154,cZ 33 128 0 311],[0,3,6]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch7Passed : cutBatch7.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch8 : List CutRow := [
⟨([(3,4),(4,1),(5,2)],468),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 1 2,cP 1 8,cP 2 8,cZ 4 58 507 0,cZ 43 64 0 447],[1,3]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],340),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 2 8,cP 2 32,cZ 4 58 507 0,cZ 8 256 0 220,cP 32 128,cZ 43 64 0 447],[1,3,5]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],404),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.subfront [cP 2 8,cP 2 64,cZ 4 58 507 0,cP 8 64] [1,3,2,4,5,6])⟩,
⟨([(3,4),(4,1),(5,2)],452),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 1 8,cP 2 8,cP 2 32,cZ 4 58 507 0,cZ 33 128 0 373,cZ 43 64 0 447],[0,1,3]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],408),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 2 32,cP 2 64,cZ 8 327 503 0,cP 32 64],[1,6]⟩)⟩,
⟨([(3,4),(4,1),(5,2)],464),[202,109,58,327,4,198,43,33,8],[309,402,453,128,451,257,20,30,55],(.cut ⟨[cP 1 8,cP 2 4,cP 2 8,cP 2 32,cP 4 32,cZ 33 128 0 373,cZ 43 64 0 447],[0,3,1,1]⟩)⟩,
⟨([(3,4),(4,3)],1000),[198,337,961,256,450,128,23,53,30,4],[825,686,2,707,513,835,40,10,33,59],(.shared ⟨[⟨0,[511,3,0,0]⟩,⟨1,[511,3,1,1]⟩],[2047,3,2,5,0,0,0,0,0,0,0,0]⟩)⟩,
⟨([(3,4),(4,3)],936),[198,337,961,256,450,128,23,53,30,4],[825,686,2,707,513,835,40,10,33,59],(.cut ⟨[cP 2 16,cP 2 64,cP 16 64,cZ 30 256 0 767,cZ 53 128 0 895],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch8Passed : cutBatch8.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch9 : List CutRow := [
⟨([(2,4)],1836),[978,1473,256,704,321,128,27,43,23,9,2],[1069,512,1729,1281,1664,1857,36,20,40,54,61],(.split 2 3 (.split 2 5 (.split 3 5 (.split 8 9 (.split 8 10 (.split 9 10 (.split 6 8 (.split 6 9 (.split 6 10 (.split 1 2 (.split 1 3 .blocked (.split 1 5 (.split 2 4 (.split 3 4 .blocked (.split 4 5 .blocked .blocked)) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,4)],2020),[978,1473,256,704,321,128,27,43,23,9,2],[1069,512,1729,1281,1664,1857,36,20,40,54,61],(.shared ⟨[⟨3,[511,2,3]⟩,⟨4,[511,2,4]⟩],[2047,2,5,1,0,0,3,3,3,0,3,3,3,0,4,4,4,0,4,4,4,3,3,3]⟩)⟩,
⟨([(2,4)],1892),[978,1473,256,704,321,128,27,43,23,9,2],[1069,512,1729,1281,1664,1857,36,20,40,54,61],(.cut ⟨[cP 1 2,cP 2 128,cP 8 128,cZ 9 512 0 1389,cZ 23 256 0 1791,cZ 27 64 0 1983],[0,1,3]⟩)⟩,
⟨([(2,4)],1956),[978,1473,256,704,321,128,27,43,23,9,2],[1069,512,1729,1281,1664,1857,36,20,40,54,61],(.cut ⟨[cP 1 16,cP 2 64,cZ 2 1024 0 934,cP 8 64,cZ 9 512 0 1453,cP 16 64,cZ 23 256 0 1791,cZ 43 128 0 1903],[3,1,4,0,6]⟩)⟩,
⟨([(2,4),(5,5)],794),[996,132,451,256,704,321,53,23,45,17],[27,891,512,707,259,642,10,40,18,46],(.cut ⟨[cP 1 32,cZ 16 704 1006 0,cZ 17 512 0 283,cP 32 64,cZ 45 256 0 767],[0,4,5]⟩)⟩,
⟨([(2,4),(4,1)],569),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cZ 1 454 1022 0,cP 2 4,cP 2 64,cP 4 64,cZ 16 322 879 0],[1,6]⟩)⟩,
⟨([(2,4),(4,1)],810),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cZ 2 245 1021 0,cP 4 64,cZ 4 512 0 302,cP 16 64,cZ 17 256 0 699],[2,4,6]⟩)⟩,
⟨([(2,4),(4,1)],828),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.split 2 3 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 8 9 (.split 6 8 (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 (.shared ⟨[⟨0,[2047,2,4,6,0,0,0,0,0,0,0,0,0]⟩,⟨1,[2047,2,4,6,0,0,0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨6,[2047,2,4,6,6,6]⟩],[8191,2,4,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩) (.cut ⟨[cP 2 64,cP 2 128,cZ 4 707 1019 0,cZ 16 322 1006 0,cP 64 128],[1,6]⟩)) .blocked) (.split 7 9 (.split 6 7 .blocked (.shared ⟨[⟨0,[4095,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,[]⟩,⟨6,[4095,2,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,⟨7,[]⟩],[16383,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩)) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch9Passed : cutBatch9.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch10 : List CutRow := [
⟨([(2,4),(4,1)],316),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.split 2 3 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 8 9 (.split 6 8 (.split 7 8 (.split 6 9 (.split 7 9 (.split 6 7 .leaf (.cut ⟨[cP 2 64,cP 2 128,cZ 4 707 1019 0,cZ 16 322 1006 0,cP 64 128],[1,6]⟩)) (.split 6 7 .blocked (.cut ⟨[cP 2 64,cP 2 128,cZ 4 707 1019 0,cZ 16 322 1006 0,cP 64 128],[1,7]⟩))) .blocked) (.split 6 9 (.split 7 9 (.split 6 7 .blocked .leaf) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,4),(4,1)],572),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cP 1 128,cP 1 256,cZ 2 32 0 798,cP 2 128,cZ 4 707 1019 0,cZ 16 322 878 0],[0,7,1]⟩)⟩,
⟨([(2,4),(4,1)],812),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],.front⟩,
⟨([(2,4),(4,1)],820),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.split 2 4 (.split 2 5 (.split 4 5 (.split 8 9 (.split 2 3 (.split 3 4 (.split 3 5 (.split 7 8 (.split 7 9 (.split 6 8 (.split 6 9 (.split 6 7 .blocked (.cut ⟨[cP 2 64,cP 2 128,cZ 4 707 1019 0,cZ 16 322 1006 0,cP 64 128],[1,7]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) (.split 3 4 (.split 3 5 (.split 7 8 (.split 7 9 (.split 6 8 (.split 6 9 (.split 6 7 .blocked (.cut ⟨[cP 2 64,cP 2 128,cZ 4 715 1019 0,cZ 16 322 1006 0,cP 64 128],[1,7]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,4),(4,1)],952),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.split 3 4 (.split 3 5 (.split 4 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 3 (.split 2 4 (.split 2 5 (.split 6 7 (.split 6 8 (.split 6 9 (.shared ⟨[⟨0,[4095,3,4,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,[4095,3,4,6,0,0,0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[4095,3,4,6,0,0,0,1,1,2,2,2,1,2,2,2,1,2,2,2,0,1,1,2,2,2,1,2,2,2,1,2,2,2,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩,⟨6,[4095,3,4,6,6,0,0,0,6,0,0,0,6,0,1,1,1,1,1,1,1,1,1,1,1,1,1,6,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩],[16383,3,4,6,6,6,6,6,6,6,6,6,6]⟩) (.shared ⟨[⟨0,[4095,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,[4095,3,4,0,0,2,2,6,2,6,2,6,2,2,1,1,1,2,2,1,1,1,2,2,1,1,1,2,2,1,1,1,0,2,2,6,2,6,2,6,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,6,1,1,1,1,1,1,1,1,1,1,0,2,2,6,2,6,2,1,1,1,1,1,1,1,0,6,2,2,1,1,1,2,2,1,1,1,2,2,1,1,1,2,2,1,1,1,6,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[4095,3,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩,⟨6,[4095,3,4,0,0,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,0,1,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,1,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6]⟩],[16383,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩)) .blocked) (.cut ⟨[cP 1 4,cP 2 4,cP 2 64,cP 4 64,cZ 16 322 1006 0,cZ 79 128 0 895],[1,6]⟩)) .blocked) (.subfront [cP 2 4,cP 2 64,cP 4 64,cZ 15 128 0 895,cZ 16 326 1006 0] [1,2,0,3,4,6,7,8])) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,4),(4,1)],440),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],.front⟩,
⟨([(2,4),(4,1)],696),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],.front⟩,
⟨([(2,4),(4,1)],824),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.subfront [cP 2 4,cP 2 64,cP 4 64,cZ 16 322 878 0] [1,6,2,4,8])⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch10Passed : cutBatch10.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch11 : List CutRow := [
⟨([(2,4),(4,1)],1000),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cP 1 2,cP 1 4,cP 2 4,cZ 15 128 0 895,cZ 23 64 0 959],[1,2]⟩)⟩,
⟨([(2,4),(4,1)],744),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cP 2 4,cP 2 16,cZ 4 512 0 492,cZ 15 128 0 895,cP 16 256,cZ 23 64 0 959],[1,2,4]⟩)⟩,
⟨([(2,4),(4,1)],872),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],.front⟩,
⟨([(2,4),(4,1)],936),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.subfront [cP 2 4,cP 2 64,cP 4 64,cZ 15 128 0 895] [1,2,0,3,6,7])⟩,
⟨([(2,4),(4,1)],944),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.split 4 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 3 4 (.split 3 5 (.split 2 4 (.split 2 5 (.split 6 7 (.cut ⟨[cP 1 4,cP 2 4,cP 2 64,cP 4 64,cZ 15 128 0 895,cZ 16 322 1006 0],[1,6]⟩) (.cut ⟨[cP 1 4,cP 2 4,cP 2 64,cP 4 64,cZ 16 322 1006 0,cZ 79 128 0 895],[1,6]⟩)) .blocked) (.subfront [cP 2 4,cP 2 64,cP 4 64,cZ 15 128 0 895,cZ 16 326 1006 0] [1,2,0,3,4,6,7,8])) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,4),(4,1)],992),[454,245,707,128,322,2,23,15,17,4],[569,778,256,835,641,961,40,48,46,59],(.cut ⟨[cP 2 4,cP 2 16,cZ 4 512 0 484,cZ 15 128 0 895,cZ 17 256 0 761,cZ 23 64 0 959],[1,2,4]⟩)⟩,
⟨([(2,4),(4,3)],1000),[454,337,961,256,194,128,23,53,15,4],[569,686,2,707,769,835,40,10,48,59],(.shared ⟨[⟨1,[511,3,1,1]⟩,⟨4,[511,3,4]⟩],[2047,3,0,2,5,4,4,4]⟩)⟩,
⟨([(2,4),(4,3)],936),[454,337,961,256,194,128,23,53,15,4],[569,686,2,707,769,835,40,10,48,59],(.cut ⟨[cP 2 16,cP 2 64,cZ 15 256 0 767,cP 16 64,cZ 53 128 0 895],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch11Passed : cutBatch11.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch12 : List CutRow := [
⟨([(2,5)],1596),[962,1473,256,704,1344,128,27,43,23,9,18],[1085,512,1729,1281,641,1857,36,20,40,54,45],(.split 2 3 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 9 10 (.split 1 2 (.split 1 3 (.split 1 4 (.split 1 5 (.split 6 9 (.split 6 10 (.split 7 9 (.split 7 10 (.split 8 9 (.split 8 10 (.split 6 7 (.split 6 8 (.split 7 8 (.cut ⟨[cP 1 2,cP 1 256,cP 2 128,cZ 8 704 2038 0,cZ 9 512 0 1343,cZ 18 1024 0 703,cZ 32 128 2012 0],[0,1,7]⟩) .leaf) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) (.split 1 3 (.split 1 4 (.split 1 5 (.split 6 9 (.split 6 10 (.split 7 9 (.split 7 10 (.split 8 9 (.split 8 10 (.split 6 7 (.split 6 8 (.split 7 8 .blocked .leaf) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(2,5)],1836),[962,1473,256,704,1344,128,27,43,23,9,18],[1085,512,1729,1281,641,1857,36,20,40,54,45],(.cut ⟨[cP 1 2,cP 2 128,cZ 8 704 2038 0,cZ 9 512 0 1341,cZ 18 1024 0 959,cZ 23 256 0 1791],[0,1,3]⟩)⟩,
⟨([(2,5),(5,4)],794),[964,164,451,256,704,322,53,23,45,17],[59,859,512,707,259,641,10,40,18,46],(.cut ⟨[cP 1 4,cZ 2 164 957 0,cP 4 128,cZ 16 704 1006 0,cZ 17 512 0 315,cZ 45 256 0 767],[0,2,4]⟩)⟩,
⟨([(1,0)],1848),[158,1729,449,321,641,64,46,23,12,18,2],[1889,256,1536,1664,1344,1921,17,40,51,45,61],.front⟩,
⟨([(1,1)],1848),[174,1729,449,321,704,1,30,23,12,18,2],[1873,256,1536,1664,1281,1984,33,40,51,45,61],(.split 3 4 (.split 3 5 (.split 4 5 (.split 8 9 (.split 8 10 (.split 9 10 (.split 1 3 (.split 1 4 (.split 1 5 (.split 2 3 (.split 2 4 (.split 2 5 (.split 6 8 (.split 6 9 (.split 6 10 (.split 7 8 (.split 7 9 (.split 7 10 (.split 1 2 (.cut ⟨[cP 1 2,cP 1 128,cZ 2 1024 0 830,cP 4 128,cZ 8 321 2035 0,cZ 16 704 2029 0,cZ 18 512 0 1343],[0,1,7]⟩) (.split 6 7 .leaf .blocked)) (.split 1 2 .blocked (.split 6 7 .leaf .blocked))) .blocked) .blocked) .blocked) .blocked) .blocked) (.split 6 8 (.split 6 9 (.split 6 10 (.split 7 8 (.split 7 9 (.split 7 10 (.split 1 2 .blocked (.split 6 7 .leaf .blocked)) (.split 1 2 .blocked (.split 6 7 .leaf .blocked))) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,1),(5,2)],944),[30,45,835,195,193,322,60,24,36,4],[993,978,128,768,770,641,3,39,27,59],(.split 4 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 6 7 (.split 6 8 (.split 6 9 (.split 2 3 (.cut ⟨[cP 1 2,cP 1 4,cP 2 8,cZ 4 512 0 444,cZ 16 193 999 0,cZ 32 322 987 0,cZ 36 256 0 701],[0,1,2]⟩) .leaf) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,1),(3,2),(4,3)],421),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 16,cP 2 64,cZ 4 210 499 0,cP 16 64],[1,4]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],293),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 16,cP 2 64,cZ 4 210 499 0,cP 16 64],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch12Passed : cutBatch12.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch13 : List CutRow := [
⟨([(1,1),(3,2),(4,3)],389),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 16,cP 2 64,cZ 4 210 499 0,cP 16 64],[1,6]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],481),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 8,cP 2 16,cP 4 16,cZ 8 256 0 237,cZ 12 128 0 365,cZ 30 64 0 447],[1,4,3]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],353),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 4,cP 2 16,cP 4 16,cZ 30 64 0 447],[1,2]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],417),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 16,cP 2 64,cP 16 64],[1,4]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],449),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 1 58 510 0,cP 2 8,cP 2 16,cP 4 16,cZ 12 128 0 365,cZ 30 64 0 447],[1,2,4]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],418),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cZ 2 93 509 0,cP 4 16,cP 8 64,cZ 12 128 0 303,cP 16 64],[2,4,6]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],300),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cP 2 16,cP 2 64,cZ 4 210 507 0,cZ 8 451 503 0,cP 16 64],[1,6]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],420),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cP 2 16,cP 2 64,cZ 4 210 499 0,cP 16 64],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch13Passed : cutBatch13.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch14 : List CutRow := [
⟨([(1,1),(3,2),(4,3)],432),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cP 2 8,cP 2 64,cP 8 64,cZ 16 71 495 0],[1,6]⟩)⟩,
⟨([(1,1),(3,2),(4,3)],480),[58,93,210,451,71,1,30,12,8],[453,418,301,4,384,454,33,51,55],(.cut ⟨[cP 1 8,cP 2 8,cP 2 16,cP 4 16,cZ 12 128 0 365,cZ 30 64 0 447],[1,2,4]⟩)⟩,
⟨([(1,3),(3,2),(4,1)],293),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.split 3 5 (.split 7 8 (.split 4 5 (.split 6 8 (.split 3 4 .blocked (.subfront [cP 2 8,cP 2 16,cP 2 64,cZ 4 250 507 0,cP 8 16,cP 8 64,cP 16 64] [1,3,4,6,2,5,7])) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,3),(3,2),(4,1)],297),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.subfront [cP 2 4,cP 2 16,cP 2 64,cP 4 16,cP 4 64,cZ 8 454 503 0,cP 16 64] [1,2,6,3,4,7,8])⟩,
⟨([(1,3),(3,2),(4,1)],481),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.split 6 7 (.split 6 8 (.split 7 8 (.split 3 5 (.split 4 5 (.split 3 4 (.cut ⟨[cZ 1 18 506 0,cP 2 4,cP 2 16,cP 4 8,cP 4 16,cZ 8 256 0 249,cZ 12 128 0 381,cZ 30 64 0 447],[3,1,2,2,2,4,2,2]⟩) (.shared ⟨[⟨1,[2047,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[]⟩,⟨3,[]⟩,⟨4,[2047,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩],[]⟩)) (.split 3 4 .blocked (.shared ⟨[⟨1,[2047,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[]⟩,⟨3,[]⟩,⟨4,[]⟩],[]⟩))) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,3),(3,2),(4,1)],353),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.subfront [cP 4 8,cP 4 128,cP 8 128,cZ 30 64 0 447] [2,3,1,4,6,7])⟩,
⟨([(1,3),(3,2),(4,1)],417),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.split 7 8 (.split 3 5 (.split 4 5 (.split 6 7 (.subfront [cZ 1 18 434 0,cP 2 4,cP 2 16,cP 2 64,cP 4 8,cP 4 16,cP 4 64,cP 8 64,cZ 8 256 0 169,cZ 12 128 0 301,cP 16 64] [3,1,4,6,2,0,7,8]) (.subfront [cP 4 8,cP 4 64,cP 8 64,cZ 76 128 0 365] [2,3,6,7])) (.split 6 7 (.subfront [cP 2 4,cP 2 8,cP 2 16,cP 2 64,cP 4 8,cP 4 16,cP 4 64,cP 8 64,cZ 12 128 0 301,cP 16 64,cZ 20 32 0 405] [2,3,1,4,6,5,7]) .front)) .blocked) .blocked)⟩,
⟨([(1,3),(3,2),(4,1)],418),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.cut ⟨[cP 1 16,cZ 2 93 509 0,cP 4 8,cP 4 16,cP 4 64,cP 8 64,cZ 8 256 0 171,cZ 12 128 0 303,cP 16 64],[4,4,6,2,2,3,2,3,2,3,3,3,4,6,2,2,3,2,3,2,3,3,3,4,6,2,2,3,2,3,2,3,3,3]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch14Passed : cutBatch14.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch15 : List CutRow := [
⟨([(1,3),(3,2),(4,1)],312),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.cut ⟨[cP 2 4,cP 2 64,cP 4 64,cZ 8 454 503 0,cZ 16 71 495 0],[1,2]⟩)⟩,
⟨([(1,3),(3,2),(4,1)],432),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],.front⟩,
⟨([(1,3),(3,2),(4,1)],480),[18,93,250,454,71,4,30,12,8],[493,418,261,1,384,451,33,51,55],(.cut ⟨[cP 2 4,cP 2 16,cP 4 16,cZ 30 64 0 447],[1,4]⟩)⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],133),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.split 6 7 (.split 4 5 .blocked (.subfront [cP 2 16,cP 2 32,cP 2 64,cZ 4 122 251 0,cP 16 32,cP 16 64,cP 32 64] [1,4,5,6,2,3])) .blocked)⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],201),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.split 6 7 (.split 4 5 (.cut ⟨[cZ 1 34 250 0,cP 2 4,cP 2 32,cP 4 16,cP 4 32,cZ 8 20 245 0,cZ 16 128 0 121,cZ 54 64 0 191],[4,1,2,2,2,5,2,2]⟩) (.shared ⟨[⟨1,[1023,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩,⟨2,[1023,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩,⟨4,[]⟩,⟨5,[1023,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]⟩],[]⟩)) .blocked)⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],137),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.split 6 7 (.split 4 5 (.subfront [cZ 1 34 186 0,cP 2 4,cP 2 32,cP 4 16,cP 4 32,cZ 8 20 181 0,cZ 16 128 0 57] [1,2,4,5,0,3,7]) (.subfront [cP 2 4,cP 2 16,cP 2 32,cP 2 64,cP 4 16,cP 4 32,cP 4 64,cP 16 32,cP 16 64,cP 32 64] [1,2,4,5,6])) (.split 4 5 (.subfront [cZ 1 34 186 0,cP 4 16,cP 4 32,cZ 8 20 181 0,cP 16 64,cP 32 64,cZ 80 128 0 121] [2,4,5,6,0,1,3,7]) (.subfront [cP 2 4,cP 2 16,cP 2 32,cP 2 64,cP 4 16,cP 4 32,cP 4 64,cP 16 32,cP 16 64,cP 32 64] [1,2,4,5,6])))⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],145),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.subfront [cP 2 4,cP 2 32,cP 2 64,cP 4 32,cP 4 64,cZ 16 206 239 0,cP 32 64] [1,2,6,3,4,5,7])⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],193),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],.front⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch15Passed : cutBatch15.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch16 : List CutRow := [
⟨([(1,3),(3,2),(4,1),(5,4)],138),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.cut ⟨[cP 1 32,cZ 2 117 253 0,cP 4 16,cP 4 32,cP 4 64,cZ 8 20 151 0,cP 16 64,cZ 16 128 0 27,cP 32 64],[5,5,6,2,2,4,2,4,2,4,4,4,5,6,2,2,4,2,4,2,4,4,4,5,6,2,2,4,2,4,2,4,4,4]⟩)⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],168),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.subfront [cP 2 4,cP 2 16,cP 2 64,cP 4 16,cP 4 64,cP 16 64,cZ 32 71 223 0] [1,2,6,0,4,5])⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],200),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.cut ⟨[cP 2 4,cP 2 32,cP 4 32,cZ 54 64 0 191],[1,5]⟩)⟩,
⟨([(1,3),(3,2),(4,1),(5,4)],176),[34,117,122,20,206,71,54,16],[221,138,133,235,1,136,9,47],(.cut ⟨[cP 2 4,cP 2 64,cP 4 64,cZ 16 206 239 0,cZ 32 71 223 0],[1,2]⟩)⟩,
⟨([(1,5)],1593),[258,1473,960,704,1344,128,30,46,23,12,18],[1789,512,1025,1281,641,1857,33,17,40,51,45],(.split 3 4 (.split 3 5 (.split 4 5 (.split 9 10 (.split 1 3 (.split 1 4 (.split 1 5 (.split 2 3 (.split 2 4 (.split 2 5 (.split 6 9 (.split 6 10 (.split 7 9 (.split 7 10 (.split 8 9 (.split 8 10 (.split 1 2 .blocked (.split 6 7 (.split 6 8 (.split 7 8 .blocked .leaf) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) (.split 6 9 (.split 6 10 (.split 7 9 (.split 7 10 (.split 8 9 (.split 8 10 (.split 1 2 .blocked (.split 6 7 (.split 6 8 (.split 7 8 .blocked .leaf) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,5),(5,0)],817),[132,124,707,450,322,642,30,45,24,36],[891,899,256,513,641,321,33,18,39,27],(.cut ⟨[cZ 1 132 950 0,cP 2 64,cP 4 64,cZ 16 322 999 0,cZ 32 642 923 0,cZ 36 512 0 373],[1,2,6]⟩)⟩,
⟨([(1,5),(3,4),(4,1)],291),[136,332,250,199,452,4,30,29,18],[375,179,261,256,3,451,33,34,45],.front⟩,
⟨([(1,5),(2,4),(4,1)],305),[136,460,250,199,324,4,30,15,18],[375,51,261,256,131,451,33,48,45],(.subfront [cP 4 8,cP 4 64,cP 8 64,cZ 16 324 365 0] [2,6,3,4,8])⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch16Passed : cutBatch16.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch17 : List CutRow := [
⟨([(1,5),(2,4),(4,1)],312),[136,460,250,199,324,4,30,15,18],[375,51,261,256,131,451,33,48,45],(.split 3 4 (.split 3 5 (.split 4 5 (.split 7 8 (.split 6 8 (.split 6 7 .blocked (.cut ⟨[cP 4 64,cP 4 128,cZ 8 199 503 0,cZ 16 324 493 0,cP 64 128],[2,7]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(1,5),(2,4),(4,1)],432),[136,460,250,199,324,4,30,15,18],[375,51,261,256,131,451,33,48,45],.front⟩,
⟨([(0,3),(3,2)],565),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cZ 1 970 1022 0,cP 2 8,cP 2 64,cP 8 64,cZ 16 322 879 0],[1,6]⟩)⟩,
⟨([(0,3),(3,2)],806),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cZ 2 221 1021 0,cP 8 64,cP 8 128,cP 16 64,cZ 17 256 0 695],[3,4,6]⟩)⟩,
⟨([(0,3),(3,2)],828),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.split 2 3 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 8 9 (.split 6 8 (.split 6 9 (.split 7 8 (.split 7 9 (.split 6 7 (.shared ⟨[⟨0,[2047,4,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,[]⟩,⟨6,[2047,4,6,6,6]⟩,⟨7,[2047,4,6,7,7,0,0,0,0,0,1,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,0,1,0,1,7,0,0,0,0,0,1,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,0,1,0,1,7,0,0,0,0,0,1,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,0,1,0,1,7,7,0,0,0,1,1,1,0,1,1,1,7,0,0,0,1,1,1,0,1,1,1,7,0,0,0,1,1,1,0,1,1,1]⟩],[8191,4,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩) .front) .blocked) (.split 7 9 (.split 6 7 .blocked (.shared ⟨[⟨0,[]⟩,⟨1,[]⟩,⟨6,[4095,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,⟨7,[]⟩],[16383,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩)) .blocked)) (.cut ⟨[cP 1 128,cZ 2 4 0 826,cP 2 64,cP 2 128,cZ 8 195 1015 0,cZ 16 322 878 0,cZ 17 256 0 701,cZ 32 128 924 0,cZ 65 512 0 381],[0,4,6,7,1,1,1,1,1,1]⟩)) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(0,3),(3,2)],572),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],.front⟩,
⟨([(0,3),(3,2)],796),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cP 1 128,cZ 1 512 0 317,cZ 2 4 0 826,cP 2 128,cZ 8 195 1015 0,cZ 16 322 878 0,cZ 17 256 0 701],[0,4,7,1]⟩)⟩,
⟨([(0,3),(3,2)],812),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],.front⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch17Passed : cutBatch17.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch18 : List CutRow := [
⟨([(0,3),(3,2)],948),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.split 2 4 (.split 2 5 (.split 4 5 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 3 (.split 3 4 (.split 3 5 (.split 6 7 (.split 6 8 (.split 6 9 (.shared ⟨[⟨0,[]⟩,⟨1,[]⟩,⟨3,[4095,4,5,3,3,6,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,3,6,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,3,6,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1]⟩,⟨6,[4095,4,5,3,6,6,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,6,0,0,0,1,1,0,1,1,6,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,6,6,6,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,1,1,1,6,0,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,1,1,1,6,6,6,6]⟩],[16383,4,5,3,3,3,3,3,3,3]⟩) (.shared ⟨[⟨0,[]⟩,⟨1,[]⟩,⟨3,[4095,4,5,3,3,6,6,0,0,6,0,0,0,0,1,1,6,0,0,0,6,0,0,0,1,1,3,6,6,0,0,6,0,0,0,0,1,1,6,0,0,0,6,0,0,0,1,1,3,6,6,0,0,6,0,0,0,0,1,1,6,0,0,0,6,0,0,0,1,1]⟩,⟨6,[4095,4,5,3,0,0,0,1,1,0,1,1,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1,1,1,0,1,1,6,6,6,6,6,0,1,1,1,1,1,1,6,0,1,1,1,1,1,1,6,0,1,1,1,1,1,1,6,6,0,1,1,1,1,1,1,6,0,1,1,1,1,1,1,6,6,0,1,1,1,1,1,1,6,0,1,1,1,1,1,1,6,6,6,0,1,1,1,1,1,1,6,0,1,1,1,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩],[16383,4,5,3,3,3,3,3,3,3]⟩)) .blocked) (.cut ⟨[cP 2 8,cP 2 64,cP 8 64,cZ 16 322 1006 0,cZ 107 128 0 895],[1,6]⟩)) .blocked) .front) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(0,3),(3,2)],692),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.subfront [cP 1 2,cP 1 8,cP 1 64,cP 2 8,cP 2 64,cP 8 64,cZ 43 128 0 895] [0,1,3,5,6,7])⟩,
⟨([(0,3),(3,2)],820),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.subfront [cP 2 8,cP 2 64,cP 8 64,cZ 16 322 878 0] [1,6,3,4,8])⟩,
⟨([(0,3),(3,2)],916),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.split 2 4 (.split 7 8 (.split 7 9 (.split 8 9 (.split 2 5 (.split 4 5 (.split 2 3 (.split 3 4 (.split 6 7 (.cut ⟨[cP 2 8,cP 2 64,cP 8 64,cZ 16 322 1006 0,cZ 43 128 0 895],[1,6]⟩) (.cut ⟨[cP 2 8,cP 2 64,cP 8 64,cZ 16 322 1006 0,cZ 107 128 0 895],[1,6]⟩)) .front) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)⟩,
⟨([(0,3),(3,2)],996),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cP 1 8,cZ 1 512 0 501,cP 2 8,cP 2 16,cZ 17 256 0 757,cZ 27 64 0 959,cZ 43 128 0 895],[1,3,0]⟩)⟩,
⟨([(0,3),(3,2)],740),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cP 1 8,cZ 1 512 0 245,cP 2 8,cP 2 16,cZ 27 64 0 959,cZ 43 128 0 895],[0,1,3]⟩)⟩,
⟨([(0,3),(3,2)],868),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],.front⟩,
⟨([(0,3),(3,2)],932),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],.front⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch18Passed : cutBatch18.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch19 : List CutRow := [
⟨([(0,3),(3,2)],964),[970,221,2,195,322,128,27,43,17,1],[53,802,961,768,641,835,36,20,46,62],(.cut ⟨[cP 1 8,cP 2 8,cP 2 16,cZ 17 256 0 757,cZ 27 64 0 959,cZ 43 128 0 895],[1,3,4]⟩)⟩,
⟨([(0,3),(3,4)],996),[970,209,256,449,322,128,27,43,29,1],[53,814,707,514,641,835,36,20,34,62],(.shared ⟨[⟨1,[511,2,1,1]⟩,⟨4,[511,2,4]⟩],[2047,2,5,4,4,4]⟩)⟩,
⟨([(0,3),(3,4)],932),[970,209,256,449,322,128,27,43,29,1],[53,814,707,514,641,835,36,20,34,62],(.cut ⟨[cP 2 16,cP 2 64,cP 16 64,cZ 29 256 0 767,cZ 43 128 0 895],[1,4]⟩)⟩,
⟨([(0,3),(2,4)],572),[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],.front⟩,
⟨([(0,3),(2,4)],812),[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],(.cut ⟨[cP 1 64,cP 1 128,cZ 1 512 0 317,cP 2 16,cP 2 64,cP 16 64,cZ 23 256 0 767],[1,4]⟩)⟩,
⟨([(0,3),(2,4)],692),[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],(.cut ⟨[cP 1 8,cP 1 256,cP 2 64,cP 2 256,cP 8 64,cZ 16 322 1006 0,cZ 43 128 0 895],[0,1,3,6]⟩)⟩,
⟨([(0,3),(2,4)],996),[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],(.shared ⟨[⟨3,[511,2,3]⟩,⟨4,[511,2,4]⟩],[2047,2,5,1,0,0,3,3,3,0,3,3,3,0,3,3,3]⟩)⟩,
⟨([(0,3),(2,4)],932),[970,465,256,193,322,128,27,43,23,1],[53,558,707,770,641,835,36,20,40,62],(.cut ⟨[cP 2 16,cP 2 64,cP 16 64,cZ 23 256 0 767,cZ 43 128 0 895],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch19Passed : cutBatch19.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutBatch20 : List CutRow := [
⟨([(0,3),(2,4),(3,5)],60),[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],.front⟩,
⟨([(0,3),(2,4),(3,5)],300),[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],(.cut ⟨[cP 2 16,cP 2 64,cP 16 64,cZ 27 256 0 255],[1,4]⟩)⟩,
⟨([(0,3),(2,4),(3,5)],184),[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],(.cut ⟨[cP 1 4,cP 1 256,cP 2 64,cP 2 256,cP 4 64,cZ 16 322 494 0,cZ 39 128 0 383],[0,1,2,6]⟩)⟩,
⟨([(0,3),(2,4),(3,5)],488),[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],(.shared ⟨[⟨2,[255,3,2]⟩,⟨4,[255,3,4]⟩],[1023,3,5,0,1,2,2,2]⟩)⟩,
⟨([(0,3),(2,4),(3,5)],424),[454,465,193,256,322,128,23,39,27],[57,46,318,199,133,327,40,24,36],(.cut ⟨[cP 2 16,cP 2 64,cP 16 64,cZ 27 256 0 255,cZ 39 128 0 383],[1,4]⟩)⟩]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cutBatch20Passed : cutBatch20.all (CutRow.check residualLeaves) = true := by decide +kernel

private def cutRows := cutBatch0 ++ cutBatch1 ++ cutBatch2 ++ cutBatch3 ++ cutBatch4 ++ cutBatch5 ++ cutBatch6 ++ cutBatch7 ++ cutBatch8 ++ cutBatch9 ++ cutBatch10 ++ cutBatch11 ++ cutBatch12 ++ cutBatch13 ++ cutBatch14 ++ cutBatch15 ++ cutBatch16 ++ cutBatch17 ++ cutBatch18 ++ cutBatch19 ++ cutBatch20

private theorem cutsChecked : cutRows.all (CutRow.check residualLeaves) = true := by
  simp only [cutRows, List.all_append,cutBatch0Passed,cutBatch1Passed,cutBatch2Passed,cutBatch3Passed,cutBatch4Passed,cutBatch5Passed,cutBatch6Passed,cutBatch7Passed,cutBatch8Passed,cutBatch9Passed,cutBatch10Passed,cutBatch11Passed,cutBatch12Passed,cutBatch13Passed,cutBatch14Passed,cutBatch15Passed,cutBatch16Passed,cutBatch17Passed,cutBatch18Passed,cutBatch19Passed,cutBatch20Passed,Bool.and_self]

set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem allListed : cases.all (fun k => (cutRows.map CutRow.key).contains k) = true := by decide +kernel

theorem twelveResidual {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (cap : S.excess ≤ 5) :
    ∃ G Z, (K.matching, K.numbered.unbranchMask, G, Z) ∈ residualLeaves ∧ Extends K.numbered G Z := by
  have listed := List.all_eq_true.mp allListed _ (coversAll K cap)
  obtain ⟨r, hr, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp listed)
  exact r.reaches K cap e (List.all_eq_true.mp cutsChecked _ hr)
end BScr.Target

namespace BScr
open SparseFoundation

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 2502750519 (6 * i.val + j.val)

private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

private theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff.mpr v.isLt

private theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

private def targetWord : BitVec 36 := 2502750519

private def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

private def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

private def sample (r c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel

private theorem filters_at : ∀ (r c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36,
    roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val / 6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

private theorem exactSamples {C : Circuit} :
    Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

private theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents Table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents Table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

namespace InputProof

open Group4.Fanout.OrderedBridge PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents Finset

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

end InputProof


def ResidualClassified : Prop := ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  (K : Realization S) {g z : Group4.Finite.Graph}, S.excess ≤ 5 →
  (K.matching, K.numbered.unbranchMask, g, z) ∈ residualLeaves →
  Extends K.numbered g z →
  (∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i)) ∧
  ∃ fam ∈ POrd.families, (PWir.chronological K).Perm fam

set_option maxHeartbeats 800000 in
theorem lower (classify : ResidualClassified) {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) : 17 ≤ C.size := by
  obtain ⟨D, legal, answer, size, binary, last, minimal⟩ := normal mono rep
  have used : ∀ w < 12 + D.size, w ≠ D.output →
      ∃ j < D.gates.length, w ∈ (gateAt D j).inputs := by
    refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents Table) ?_ ?_ ?_
    · exact InputProof.every_input legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp [oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := inputLift D
    wire_input := lifted_input
    table_agreement := by
      intro r c
      change (toOrdered 12 D legal binary).value {rowLift D r,colLift D c} ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair legal binary, answer r c]; rfl
  }
  have bound : 5 < S.excess := by
    by_contra! small
    obtain ⟨g, z, mem, fit⟩ := twelveResidual K small
    obtain ⟨hbr, fam, hf, hp⟩ := classify K small mem fit
    exact PWir.impossible K hbr fam hf hp
  have count := S.excess_count (by omega : 0 < 12 + D.size)
  rw [raw_inputs_count] at count
  omega

end Target
end BScr

namespace PNrm

open SparseFoundation.Group4.Fanout
open Finset

variable {N : Nat} (D : OrderedCircuit N)

def literal (w : Fin N) (P : Finset (Fin N)) : Prop :=
  ∃ x ∈ D.input, x ∈ P ∧ D.value {x} w = true

def readings (T P : Finset (Fin N)) : Finset (Fin N) :=
  T.filter fun v => D.value P v = true

def localMono (T : Finset (Fin N)) (w : Fin N) (f : Finset (Fin N) → Prop) : Prop :=
  ∀ A B, (∀ e ∈ T, e ≤ w → e ∈ A → e ∈ B) → f A → f B

def AllProducers (T : Finset (Fin N)) : Prop :=
  ∀ w ∉ D.input, w ∉ T → D.isOr w = false → ∀ v ∈ D.parents w,
    ∀ x ∈ D.input, D.value {x} v = false

private theorem literal_mono {w : Fin N} {P : Finset (Fin N)} (h : literal D w P) :
    D.value P w = true := by
  obtain ⟨x,_,inP,yes⟩ := h
  exact D.value_mono (singleton_subset_iff.mpr inP) w yes

private theorem literal_or {w : Fin N} (input : w ∉ D.input) (form : D.isOr w = true)
    {P : Finset (Fin N)} : literal D w P ↔ ∃ v ∈ D.parents w, literal D v P := by
  constructor
  · rintro ⟨x,hx,xP,on⟩
    rw [D.gateValue _ _ input] at on
    simp [form] at on
    obtain ⟨v,hv,yes⟩ := on
    exact ⟨v,hv,x,hx,xP,yes⟩
  · rintro ⟨v,hv,x,hx,xP,on⟩
    refine ⟨x,hx,xP,?_⟩
    rw [D.gateValue _ _ input]
    simpa [form] using (show ∃ t ∈ D.parents w, D.value {x} t = true from ⟨v,hv,on⟩)

theorem normalForm (T : Finset (Fin N)) (complete : AllProducers D T) (w : Fin N) :
    ∃ f : Finset (Fin N) → Prop, localMono T w f ∧ ¬ f ∅ ∧
      ∀ P, D.value P w = true ↔ literal D w P ∨ f (readings D T P) := by
  classical
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases inp : w ∈ D.input
    · refine ⟨fun _ => False,fun _ _ _ h => h,id,?_⟩
      intro P
      constructor
      · intro on
        have xP : w ∈ P := by simpa [D.inputValue _ _ inp] using on
        exact Or.inl ⟨w,inp,xP,by simp [D.inputValue _ _ inp]⟩
      · rintro (raw | elim)
        · exact literal_mono D raw
        · exact elim.elim
    by_cases name : w ∈ T
    · refine ⟨fun A => w ∈ A,fun _ _ h x => h w name le_rfl x,by simp,?_⟩
      intro P
      simp only [readings,mem_filter,name,true_and]
      exact ⟨Or.inr, fun h => h.elim (literal_mono D) id⟩
    let f (v : Fin N) (hv : v ∈ D.parents w) := (ih v (D.earlier hv)).choose
    have spec (v : Fin N) (hv : v ∈ D.parents w) := (ih v (D.earlier hv)).choose_spec
    have mono {A B : Finset (Fin N)} (agree : ∀ e ∈ T, e ≤ w → e ∈ A → e ∈ B)
        (v : Fin N) (hv : v ∈ D.parents w) : f v hv A → f v hv B :=
      (spec v hv).1 _ _ (fun e he bound => agree e he (bound.trans (D.earlier hv).le))
    cases form : D.isOr w
    · let G (A : Finset (Fin N)) := ∀ v, (hv : v ∈ D.parents w) → f v hv A
      refine ⟨G,fun _ _ agree all v hv => mono agree v hv (all v hv),?_,?_⟩
      · obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard w inp]; decide : 0 < (D.parents w).card)
        intro all
        exact (spec v hv).2.1 (all v hv)
      · intro P
        constructor
        · intro on
          rw [D.gateValue _ _ inp] at on
          simp [form] at on
          right
          intro v hv
          rcases ((spec v hv).2.2 P).mp (on v hv) with raw | term
          · obtain ⟨x,xin,_,yes⟩ := raw
            rw [complete w inp name form v hv x xin] at yes
            contradiction
          · exact term
        · rintro (raw | all)
          · exact literal_mono D raw
          · rw [D.gateValue _ _ inp]
            simp [form]
            exact fun v hv => ((spec v hv).2.2 P).mpr (Or.inr (all v hv))
    · let G (A : Finset (Fin N)) := ∃ v, ∃ hv : v ∈ D.parents w, f v hv A
      refine ⟨G,?_,?_,?_⟩
      · rintro A B agree ⟨v,hv,term⟩
        exact ⟨v,hv,mono agree v hv term⟩
      · rintro ⟨v,hv,h⟩
        exact (spec v hv).2.1 h
      · intro P
        constructor
        · intro on
          rw [D.gateValue _ _ inp] at on
          simp [form] at on
          obtain ⟨v,hv,yes⟩ := on
          rcases ((spec v hv).2.2 P).mp yes with raw | term
          · exact Or.inl ((literal_or D inp form).mpr ⟨v,hv,raw⟩)
          · exact Or.inr ⟨v,hv,term⟩
        · rintro (raw | ⟨v,hv,term⟩)
          · exact literal_mono D raw
          · rw [D.gateValue _ _ inp]
            simp [form]
            exact ⟨v,hv,((spec v hv).2.2 P).mpr (Or.inr term)⟩

end PNrm

namespace PCov
open SparseFoundation.Group4
open CutCheck

private theorem noDouble {cap : List Nat} (M : Model cap)
    {g v : Nat} {o : Bool} (a : M.side g v o = true)
    (b : M.side g v (!o) = true) : False := by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)

private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) : Paints M (CutCheck.flip c) g (!o) := by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [CutCheck.flip] using h.left
  · simpa [CutCheck.flip] using h.forbidsLeft

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
  have cross : r.posA &&& r.posB = 0 := noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA : r.posA &&& r.negA = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB : r.posB &&& r.negB = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha : f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
      obtain ⟨mid,post,form⟩ := List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest : ¬List.Nodup (old.map f) := by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩

def Identified {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∃ code : Cut → Nat × Bool, (board.map (fun c => (code c).1)).Nodup ∧
    ∀ c ∈ board, Bare c ∧ Paints M c (code c).1 (code c).2

def coalesce (board : List Cut) : List (List Cut) :=
  (selectPairs board).flatMap fun (a,b,tail) =>
    [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => canonical (w :: tail))

theorem coalesce_or_distinct {cap : List Nat} {M : Model cap} {board : List Cut}
    (possible : Feasible M board) : Identified M board ∨
    ∃ child ∈ coalesce board, child.length < board.length ∧ Feasible M child := by
  classical
  let code (c : Cut) : Nat × Bool :=
    if hc : c ∈ board then (possible c hc).2.choose else (0,false)
  have paint (c : Cut) (mem : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    simpa [code,mem] using (possible c mem).2.choose_spec
  by_cases sep : (board.map (fun c => (code c).1)).Nodup
  · exact Or.inl ⟨code,sep,fun c m => ⟨(possible c m).1,paint c m⟩⟩
  right
  obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision _ _ sep
  let tail := pre ++ mid ++ post
  have ma : a ∈ board := by simp [shape]
  have mb : b ∈ board := by simp [shape]
  have rest {v : Cut} (h : v ∈ tail) : v ∈ board := by simp [tail] at h; simp [shape]; tauto
  have common : ∃ z ∈ [b,CutCheck.flip b], Bare z ∧ Paints M z (code a).1 (code a).2 := by
    by_cases eq : (code a).2 = (code b).2
    · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
    · have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
      exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
        same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
  obtain ⟨z,mz,bare,pz⟩ := common
  obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
  refine ⟨canonical (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
  · rw [shape]
    exact selectPairs_complete pre mid post a b
  · apply List.mem_filterMap.mpr
    exact ⟨z,mz,by simpa [mer]⟩
  · have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold CutCheck.insert; split <;> simp [ih]
    have can (l : List Cut) : (canonical l).length = l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => simpa [canonical,ins] using ih
    simp [can,shape,tail,List.length_append]
    omega
  · apply feasible_canonical
    intro c mc
    rcases List.mem_cons.mp mc with rfl|h
    · exact ⟨bw,code a,pw⟩
    · exact possible c (rest h)

def closure : Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b => b :: (coalesce b).flatMap (closure n)

theorem closure_identified {cap : List Nat} {M : Model cap} {board : List Cut} (p : Feasible M board)
    {fuel : Nat} (room : board.length ≤ fuel) : ∃ b ∈ closure fuel board, Identified M b := by
  induction fuel generalizing board with
  | zero =>
    have z : board = [] := List.length_eq_zero_iff.mp (by omega)
    subst board
    exact ⟨[],by simp [closure],fun c => (0,false),by simp,by simp⟩
  | succ n ih =>
    rcases coalesce_or_distinct p with distinct|⟨child,mc,smaller,g⟩
    · exact ⟨board,List.mem_cons_self,distinct⟩
    · obtain ⟨r,mr,codes⟩ := ih g (by omega)
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩

end PCov

namespace PCov
open SparseFoundation.Group4 CutCheck BScr.Target
def seeds (cap : List Nat) (b : List Cut) : List (List Cut) :=
  ((frontier cap b.length [canonical b]).flatMap fun q => closure q.length q).eraseDups

theorem seeds_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b) :
    ∃ q ∈ seeds cap b, Identified M q := by
  obtain ⟨fit,first,possible⟩ := frontier_cover M b.length (bs:=[canonical b])
    ⟨canonical b,by simp,feasible_canonical p⟩
  obtain ⟨q,last,codes⟩ := closure_identified possible (le_refl _)
  exact ⟨q,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨fit,first,last⟩),codes⟩
end PCov

namespace PCov
open Finset
open SparseFoundation.Group4

theorem extraBound {G V : Type} [DecidableEq G] [DecidableEq V] (vertices : Finset V)
    (extra : Finset G) (seen forced : V → Finset G) (cap : V → Nat)
    (required : ∀ v ∈ vertices, forced v ⊆ seen v)
    (capacity : ∀ v ∈ vertices, (seen v).card ≤ cap v)
    (unused : ∀ v ∈ vertices, Disjoint extra (forced v))
    (active : ∀ w ∈ extra, ∃ v ∈ vertices, w ∈ seen v) :
    extra.card ≤ ∑ v ∈ vertices, (cap v - (forced v).card) := by
  have subset : extra ⊆ vertices.biUnion (fun v => seen v \ forced v) := by
    intro w hit
    obtain ⟨v,mv,on⟩ := active w hit
    exact mem_biUnion.mpr ⟨v,mv,mem_sdiff.mpr ⟨on,fun h => Finset.disjoint_left.mp (unused v mv) hit h⟩⟩
  calc
    _ ≤ _ := card_le_card subset
    _ ≤ ∑ v ∈ vertices, (seen v \ forced v).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro v mv
      rw [card_sdiff_of_subset (required v mv)]
      exact Nat.sub_le_sub_right (capacity v mv) _

structure Constraint where
  posL : Nat
  posR : Nat
  pureL : Nat
  pureR : Nat
  negL : Nat
  negR : Nat
deriving DecidableEq

def Constraint.empty : Constraint := ⟨0,0,0,0,0,0⟩

def allows (c : Constraint) (v x : Nat) : Bool :=
  (!c.posL.testBit v || x.testBit 0) && (!c.posR.testBit v || x.testBit 1) &&
  (!c.pureL.testBit v || x == 1) && (!c.pureR.testBit v || x == 2) &&
  (!c.negL.testBit v || x != 1) && (!c.negR.testBit v || x != 2)

def column (v : Nat) : List Constraint → Nat → List (List Nat)
  | [],_ => [[]]
  | c :: more,k =>
    (List.range 4).flatMap fun x =>
      if allows c v x && (x==0 || k>0) then
        (column v more (if x==0 then k else k-1)).map (x :: ·)
      else []

def used : List Nat → Nat
  | [] => 0
  | x::xs => (if x==0 then 0 else 1)+used xs

theorem column_complete {v k : Nat} {rows : List Constraint} {xs : List Nat}
    (fit : List.Forall₂ (fun c x => x < 4 ∧ allows c v x = true) rows xs)
    (budget : used xs ≤ k) : xs ∈ column v rows k := by
  induction fit generalizing k with
  | nil => simp [column]
  | @cons c x cs xs ok tail ih =>
    simp only [used] at budget
    have has : x=0 ∨ k>0 := by by_cases eq : x = 0 <;> simp_all <;> omega
    have rest : used xs ≤ (if x==0 then k else k-1) := by by_cases eq : x = 0 <;> simp_all <;> omega
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr ok.1,?_⟩
    have yes : (allows c v x && (x==0 || decide (k>0))) = true := by simpa [ok.2] using has
    simp only [yes,ite_true]
    exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩

def allColumns (rows : List Constraint) : List (Nat × Nat) → List (List (List Nat))
  | [] => [[]]
  | vk::others => (column vk.1 rows vk.2).flatMap fun c =>
    (allColumns rows others).map (c :: ·)

theorem columns_complete {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
    (fit : List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
    cs ∈ allColumns rows caps := by
  induction fit with
  | nil => simp [allColumns]
  | cons ok _ ih =>
    exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def allowedArcs (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
  arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
    a &&& b == a

def nonemptyRows (m : Nat) (cols : List (List Nat)) : Bool :=
  (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0


def minTargets (n : Nat) (arcs : List (Nat × Nat)) (v : Nat) : List Nat :=
  (List.range n).filter fun w =>
    arcs.contains (v, w) && !(List.range n).any (fun z => z != w && arcs.contains (v, z) && arcs.contains (z, w))

def tightArcs (n u : Nat) (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
  (List.range n).all fun v =>
    if u.testBit v then true
    else
      let colV := cols.getD v []
      let mv := minTargets n arcs v
      if mv.isEmpty || colV.any (· == 3) then true
      else
        let uncov := (List.range colV.length).countP fun r =>
          colV.getD r 0 != 0 && mv.all (fun w => (cols.getD w []).getD r 0 == 0)
        decide (mv.length + uncov ≤ 2)

def completed (n u : Nat) (caps : List (Nat × Nat)) (arcs : List (Nat × Nat)) (seed : List Constraint)
    (slack : Nat) : List (List (List Nat)) :=
  (List.range (slack+1)).flatMap fun extra =>
    let rows := seed ++ List.replicate extra Constraint.empty
    (allColumns rows caps).filter (fun mat => allowedArcs arcs mat && nonemptyRows rows.length mat && tightArcs n u arcs mat)

theorem completed_cover {n u caps arcs seed slack extra cs}
    (size : extra ≤ slack)
    (fits : List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
    (arcsOk : allowedArcs arcs cs = true) (bits : nonemptyRows (seed.length+extra) cs = true)
    (tight : tightArcs n u arcs cs = true) :
    cs ∈ completed n u caps arcs seed slack := by
  apply List.mem_flatMap.mpr
  refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
  simpa [arcsOk, tight] using bits

end PCov

namespace PCov
open SparseFoundation.Group4
open CutCheck
open BScr.Target
open POrd

abbrev Arcs := List (Nat × Nat)
def inheritMask (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
  bits ||| rootMask n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)

def term (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
  ⟨inheritMask n arcs c.posA,inheritMask n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩

def actualCap (u : Nat) (arcs : Arcs) (v : Nat) :=
  (if u.testBit v then 1 else 2) + arcs.countP (fun vw=>vw.1==v)

def demand (qs : List Constraint) (v : Nat) := qs.countP (fun c => (c.posL ||| c.posR).testBit v)

def decodeRow (cols : List (List Nat)) (j : Nat) : Pair :=
  (rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
   rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))

def knownRaw (m : Finite.Matching) (mask : Nat) : Nat :=
  rootMask 36 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
    mask.testBit (Finite.locate (classes m) (6+(i % 6)))

def canonicalPair (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)

def insertPair (x : Pair) : List Pair → List Pair
  | [] => [x]
  | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) then x::y::ys
      else y::insertPair x ys

def sortedFamily (ps : List Pair) : List Pair := ps.foldr insertPair []

theorem insertPair_perm (x : Pair) (ps : List Pair) : (insertPair x ps).Perm (x::ps) := by
  induction ps with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertPair
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sortedFamily_perm (ps : List Pair) : (sortedFamily ps).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons x tail ih => exact (insertPair_perm x (sortedFamily tail)).trans (List.Perm.cons x ih)

def physical (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
  let rows := (cols.head?.getD []).length
  sortedFamily ((List.range rows).map fun j =>
    let (a,b) := decodeRow cols j
    canonicalPair (knownRaw m a,knownRaw m b))


def allSupports (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : List (List Pair) :=
  let n := (classes m).length
  let tags := qs.map (term n arcs)
  let caps := (List.range n).map (fun v => (v,actualCap u arcs v))
  if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
    caps.any (fun (v,c) => demand tags v > c) then []
  else
    let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
    (completed n u caps arcs tags spare).map (physical m)

def certifiedSeeds (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) (arcs : Arcs) : List (List Cut) :=
  let n := (classes m).length
  seeds ((List.range n).map (actualCap u arcs)) (rootCuts n g z u)

def screen (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) (arcs : Arcs) : Bool :=
  (certifiedSeeds m g z u arcs).all fun qs => (allSupports m u arcs qs).all families.contains

end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset Endp
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def RawTouch (x g : Fin N) : Prop :=
  D.isOr g = false ∧ ∃ p ∈ D.parents g, D.value {x} p = true

theorem rawGate {x g : Fin N} (hit : RawTouch (D:=D) x g) : g ∉ D.input := by
  intro inp
  obtain ⟨_,p,mem,_⟩ := hit
  simp [D.inputParents g inp] at mem

theorem countsRaw (T : Finset (Fin N)) (sat : S.excess ≤ T.card)
    (forks : ∀ t ∈ T, 2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) x g) :
    gates.card ≤ 1+(S.active x ∩ T).card := by
  classical
  let A := S.active x
  let J := gates ∩ A
  let L := leaving D.parents A
  have meets (g : Fin N) (mem : g ∈ J) :
      g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card := by
    obtain ⟨mg,inside⟩ := mem_inter.mp mem
    have h := hit g mg
    have notInput := rawGate h
    have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
    have on := S.active_eq.mp inside
    rw [D.gateValue _ _ notInput] at on
    have all : D.parents g ⊆ S.active x := by
      simp [h.1] at on
      intro p mp
      exact S.active_eq.mpr (on p mp)
    exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
  have budget := joinsAndBoundary S T sat forks inp J meets
  have leaves : gates \ A ⊆ L := by
    intro g mg
    obtain ⟨atG,off⟩ := mem_sdiff.mp mg
    obtain ⟨_,p,mp,on⟩ := hit g atG
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less := card_le_card leaves
  have total := Finset.card_sdiff_add_card_inter gates A
  change L.card + (gates ∩ A).card ≤ _ at budget
  omega

theorem unbranchRaw {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (hit : RawTouch (D:=D) x g) : g=w := by
  obtain ⟨op,p,mp,on⟩ := hit
  have path := (D.unbranch_singleton inp exit p).mp on
  rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
  · rw [last] at mp
    exact D.unique_user exit.1 mp
  · have eq := D.unique_user mq.1 mp
    rw [eq,mq.2] at op
    contradiction

theorem countsUnbranch {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (gs : Finset (Fin N)) (h : ∀ g ∈ gs, RawTouch (D:=D) x g) : gs.card ≤ 1 := by
  have sub : gs ⊆ {w} := by intro g mem; simpa using unbranchRaw inp exit (h g mem)
  simpa using Finset.card_le_card sub

end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset Endp
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def Trigger (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true

theorem activeAfter {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
    D.orPath x w ∨ D.endWire x ≤ w := by
  induction w using (measure (fun y : Fin N => y.val)).wf.induction with
  | h w ih =>
    by_cases eq : w=x
    · exact Or.inl (eq ▸ .refl)
    obtain ⟨p,mem⟩ := S.active_parent inp w on eq
    obtain ⟨mp,act⟩ := mem_inter.mp mem
    rcases ih p (D.earlier mp) act with path | le
    · rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
      · exact Or.inr (eqEnd ▸ (D.earlier mp).le)
      · exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
    · exact Or.inr (le.trans (D.earlier mp).le)

include S in
theorem triggerOrder {x y : Fin N} (inp : x ∈ D.input)
    (on : Trigger (D:=D) x y) : D.endWire x ≤ D.endWire y := by
  rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
  · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
  · exact le

theorem triggerTrans {x y z : Fin N} (xy : Trigger (D:=D) x y) (yz : Trigger (D:=D) y z) :
    Trigger (D:=D) x z := by
  by_cases path : D.orPath y (D.endWire z)
  · have eq := D.paths_join_at_end path (D.end_spec z).1
    simpa [Trigger,←eq] using xy
  · have xp : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
    have yp : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
    have agree : D.value {x,y} (D.endWire y) = D.value {x} (D.endWire y) :=
      (D.value_mono xp _ xy).trans xy.symm
    have eq := D.stable_off_end (P:={x,y}) (Q:={x}) (D.end_spec y)
      (fun v _ ne => by simp [ne]) agree path
    exact eq.symm.trans (D.value_mono yp _ yz)

theorem triggerPure {x y p g : Fin N} (xy : Trigger (D:=D) x y)
    (pure : S.OnSide g y p) : D.value {x} p = true :=
  singletonHeredity xy pure.2.1 pure.1 pure.2.2.1

theorem triggeredRaw {x y g : Fin N} (xy : Trigger (D:=D) x y) (hit : RawTouch (D:=D) y g) :
    RawTouch (D:=D) x g := by
  obtain ⟨op,p,mp,on⟩ := hit
  exact ⟨op,p,mp,singletonHeredity xy mp op on⟩

end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset CutCheck BScr.Target
def opportunities (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
  (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
    if v != w && !u.testBit v && rootEligible n g z u v w then some (v,w) else none
def consistent (arcs : Arcs) : Bool :=
  arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def options (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) : List Arcs :=
  (opportunities (classes m).length g z u).sublists.filter consistent

theorem chance {n g z u v w} :
    (v,w) ∈ opportunities n g z u ↔ v<n ∧ w<n ∧ v ≠ w ∧ u.testBit v=false ∧
      rootEligible n g z u v w = true := by
  simp only [opportunities,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,entry⟩
    split at entry
    next hit =>
      obtain ⟨rfl,rfl⟩ : a=v ∧ b=w := by simpa using entry
      have good := hit
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
      exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
    next => contradiction
  · rintro ⟨ha,hb,ne,un,eligible⟩
    exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev BranchClass (a : K.Class) := S.Branch (K.numbered.classWire a)
abbrev Activate (a b : K.Class) := Trigger (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem branching {v : K.Class} : K.numbered.unbranchMask.testBit v.val = false ↔ BranchClass K v := by
  classical
  have bit := K.numbered.unbranch_mask_bit v
  cases h : K.numbered.unbranchMask.testBit v.val <;> simp_all [BranchClass]


theorem eligible {g z : Finite.Graph} (fit : Extends K.numbered g z) {a b : K.Class}
    (branch : BranchClass K b) (act : Activate K a b) :
    rootEligible (classes K.matching).length g z K.numbered.unbranchMask a.val b.val = true := by
  have un : (!K.numbered.unbranchMask.testBit b.val) = true := by
    simp [(branching K).mpr branch]
  apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
  intro j mem
  let t : K.Class := ⟨j,List.mem_range.mp mem⟩
  by_cases on : rootEdge g b.val j = true
  · have edge := fit.on b t on
    have dom : K.numbered.classAdj a t :=
      S.support_dominates (K.numbered.classWire_raw b) act _ edge
    have ne : a.val ≠ j := by
      intro h
      have eq : a = t := Fin.ext h
      exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
    have off : rootEdge z a.val j = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      exact fit.off a t hz dom
    simp [on,knownZero,ne,off]
  · simp [on]

noncomputable def actualArcs (g z : Finite.Graph) : Arcs := by
  classical
  let n := (classes K.matching).length
  exact (opportunities n g z K.numbered.unbranchMask).filter fun (v,w) =>
    if vi : v<n then if wi : w<n then decide (Activate K ⟨v,vi⟩ ⟨w,wi⟩) else false else false

theorem actual_arc {g z : Finite.Graph} (fit : Extends K.numbered g z) {a b : K.Class} :
    (a.val,b.val) ∈ actualArcs K g z ↔ a ≠ b ∧ BranchClass K a ∧ BranchClass K b ∧ Activate K a b := by
  classical
  simp only [actualArcs,List.mem_filter,chance,dif_pos a.isLt,dif_pos b.isLt,decide_eq_true_eq]
  have ua := K.numbered.unbranch_mask_bit a
  have ub := K.numbered.unbranch_mask_bit b
  constructor
  · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
    have notB := (Bool.and_eq_true_iff.mp el).1
    exact ⟨fun eq => ne (congrArg Fin.val eq),(branching K).mp un,(branching K).mp (by simpa using notB),active⟩
  · rintro ⟨ne,ba,bb,act⟩
    exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(branching K).mpr ba,eligible K fit bb act⟩,act⟩

theorem actual_bounds {g z : Finite.Graph} {v w : Nat} (h : (v,w) ∈ actualArcs K g z) :
    v < (classes K.matching).length ∧ w < (classes K.matching).length := by
  obtain ⟨ch,_⟩ := List.mem_filter.mp h
  have bounds := chance.mp ch
  exact ⟨bounds.1,bounds.2.1⟩

theorem actual_option {g z : Finite.Graph} (fit : Extends K.numbered g z) :
    actualArcs K g z ∈ options K.matching g z K.numbered.unbranchMask := by
  classical
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_sublists.mpr (List.filter_sublist ..)
  · apply List.all_eq_true.mpr
    rintro ⟨v,w⟩ edge
    obtain ⟨vb,wb⟩ := actual_bounds K edge
    let a : K.Class := ⟨v,vb⟩
    let b : K.Class := ⟨w,wb⟩
    obtain ⟨ne,ba,bb,act⟩ := (actual_arc K fit (a:=a) (b:=b)).mp edge
    have slt {x y : K.Class} (h : Activate K x y) (diff : x ≠ y) :
        D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
      lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw x) h)
        (fun eq => diff (K.numbered.classWire_end_injective eq))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [Bool.not_eq_true',Bool.eq_false_iff]
      intro mem
      obtain ⟨_,_,_,other⟩ := (actual_arc K fit (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
      exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
    · apply List.all_eq_true.mpr
      rintro ⟨x,y⟩ elem
      by_cases eq : x = w
      · subst x
        obtain ⟨_,yb⟩ := actual_bounds K elem
        let c : K.Class := ⟨y,yb⟩
        obtain ⟨diff,_,bc,second⟩ := (actual_arc K fit (a:=b) (b:=c)).mp elem
        have neq : a ≠ c := by
          intro e
          exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
        have secondHit := (actual_arc K fit (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
        simpa using (List.contains_iff_mem.mpr secondHit)
      · simp [eq]
end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset CutCheck BScr.Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

noncomputable def forkClasses : Finset K.Class := by classical exact univ.filter (BranchClass K)
noncomputable def exits : Finset (Fin N) := (forkClasses K).image (D.endWire ∘ K.numbered.classWire)

theorem allExits {t : Fin N} (m : t ∈ exits K) : 2 ≤ D.outdeg t := by
  classical
  obtain ⟨v,vt,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp vt).2

theorem sixBranches : residualLeaves.all (fun p => rootBranchCount (classes p.1).length p.2.1 == 5) = true := by decide +kernel

theorem exits_card (bound : S.excess ≤ 5) : (exits K).card = 5 := by
  classical
  let n := (classes K.matching).length
  let p (i : Nat) := !K.numbered.unbranchMask.testBit i
  let marks := (List.range n).filter p
  have eq : marks.toFinset = (forkClasses K).image Fin.val := by
    ext i
    constructor
    · intro h
      have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
      let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
      apply mem_image.mpr
      refine ⟨q,mem_filter.mpr ⟨mem_univ _,(branching K).mp ?_⟩,rfl⟩
      simpa [p,q] using inR.2
    · intro h
      obtain ⟨q,m,rfl⟩ := mem_image.mp h
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr q.isLt,by simp [p,(branching K).mpr (mem_filter.mp m).2]⟩
  have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
  obtain ⟨g, z, hleaf, _⟩ := twelveResidual K bound
  have count := beq_iff_eq.mp (List.all_eq_true.mp sixBranches _ hleaf)
  change (List.range n).countP p = 5 at count
  rw [List.countP_eq_length_filter] at count
  change marks.length = 5 at count
  rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
  exact (card_image_of_injective _ K.numbered.classWire_end_injective).trans count

theorem rowCapacity {g z : Finite.Graph} (fit : Extends K.numbered g z) (cap : S.excess ≤ 5) (a : K.Class) (gates : Finset (Fin N))
    (hit : ∀ h ∈ gates, RawTouch (D:=D) (K.numbered.classWire a) h) :
    gates.card ≤ actualCap K.numbered.unbranchMask (actualArcs K g z) a.val := by
  classical
  by_cases ba : BranchClass K a
  · let W : Finset K.Class := (forkClasses K).filter fun b => Activate K a b
    have same : S.active (K.numbered.classWire a) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire) := by
      ext w
      constructor
      · intro m
        obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
      · intro m
        obtain ⟨v,hv,rfl⟩ := mem_image.mp m
        obtain ⟨f,on⟩ := mem_filter.mp hv
        exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
    have within := countsRaw S (exits K) ((exits_card K cap) ▸ cap) (fun _ h => allExits K h)
      (K.numbered.classWire_raw a) gates hit
    rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
    let ls := (actualArcs K g z).filter fun vw => vw.1 == a.val
    have sub : (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset := by
      intro p h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨ne,inW⟩ := mem_erase.mp hb
      obtain ⟨br,active⟩ := mem_filter.mp inW
      have arc := (actual_arc K fit (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
    have inject : Function.Injective (fun b : K.Class => (a.val,b.val)) := fun _ _ h => Fin.ext (congrArg Prod.snd h)
    have le := (card_le_card sub).trans ls.toFinset_card_le
    rw [card_image_of_injective _ inject] at le
    have compare : W.card ≤ (W.erase a).card + 1 := by
      by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem] <;> omega
    unfold actualCap
    rw [(branching K).mpr ba,List.countP_eq_length_filter]
    change gates.card ≤ 2 + ls.length
    omega
  · have no : K.numbered.unbranchMask.testBit a.val = true := (K.numbered.unbranch_mask_bit a).mpr ba
    obtain ⟨b,adj⟩ := K.neighbors a
    obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
    have le := countsUnbranch (K.numbered.classWire_raw a) ex gates hit
    simp [actualCap,no]
    omega

noncomputable def capList (g z : Finite.Graph) := (List.range (classes K.matching).length).map (actualCap K.numbered.unbranchMask (actualArcs K g z))
theorem capAt (g z : Finite.Graph) (a : K.Class) : (capList K g z).getD a.val 0 =
    actualCap K.numbered.unbranchMask (actualArcs K g z) a.val := by
  rw [List.getD_eq_getElem _ _ (by simpa [capList] using a.isLt)]
  simp [capList]
noncomputable def exactModel {g z : Finite.Graph} (fit : Extends K.numbered g z) (bound : S.excess ≤ 5) : Model (capList K g z) where
  side := actualSide S K.numbered.classWire
  opposite := actualSide_opposite S K.numbered.classWire
  capacity := actualSide_capacity S K.numbered.classWire (capList K g z) (by
    intro v gs hit
    rw [capAt]
    apply rowCapacity K fit bound v gs
    intro h mem
    obtain ⟨p,hp⟩ := hit h mem
    exact ⟨hp.1,p,hp.2.1,hp.2.2.1⟩)
theorem physicalSeed {g z : Finite.Graph} (fit : Extends K.numbered g z) (bound : S.excess ≤ 5) :
    ∃ q ∈ certifiedSeeds K.matching g z K.numbered.unbranchMask (actualArcs K g z), Identified (exactModel K fit bound) q := by
  let rep := K.numbered.classWire
  have on (a b : K.Class) (h : rootEdge g a.val b.val = true) : S.Adj (rep a) (rep b) := fit.on a b h
  have off (a b : K.Class) (h : rootEdge z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := fit.off a b h
  have weak := rootCuts_feasible S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
    K.neighbors g z K.numbered.unbranchMask 5 on off K.numbered.unbranch_mask_bit bound
  apply seeds_cover (exactModel K fit bound)
  intro c mem
  obtain ⟨bare,code,p⟩ := weak c mem
  exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
end PCov

namespace PCov
open SparseFoundation.Group4
open BScr.Target
open PWir (packed bits raw pairWord sides sides_parents)
open Fanout

theorem physical_eq_known (m : Finite.Matching) (b : Nat) :
    PWir.physical m b = knownRaw m b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [knownRaw,CutCheck.rootMask_bit]
  simp only [PWir.physical,packed,PWir.bits_test,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases lt : i < 36
  · have sm : i / 6 < 6 := by omega
    simp [lt,Nat.mod_eq_of_lt sm]
  · simp [lt]

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem raw_known {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
    (b : Nat) (bs : ∀ q : K.Class, b.testBit q.val = D.value {K.numbered.classWire q} p) :
    raw K p = knownRaw K.matching b :=
  (PWir.raw_of_mask K par op b bs).trans (physical_eq_known _ _)

theorem packed_nonzero (f : Fin 6 → Fin 6 → Bool) :
    packed f ≠ 0 ↔ ∃ r c, f r c = true := by
  constructor
  · contrapose!
    intro none
    have eq : f = fun _ _ => false := by funext r c; simpa using none r c
    rw [eq]
    exact PWir.packed_zero
  · rintro ⟨r,c,yes⟩ no
    let k := 6*r.val+c.val
    have bit := congrArg (fun n : Nat => n.testBit k) no
    have bound : k < 36 := by dsimp [k]; omega
    have rr : (⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext; dsimp [k]; omega
    have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext; dsimp [k]; omega
    simp only [packed,PWir.bits_test,Nat.zero_testBit,bound,
      decide_true,Bool.true_and,rr,cc,yes] at bit
    contradiction

theorem raw_nonzero {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
    raw K p ≠ 0 ↔ ∃ q : K.Class, D.value {K.numbered.classWire q} p = true := by
  rw [raw,packed_nonzero]
  constructor
  · rintro ⟨r,c,on⟩
    simp only [Bool.or_eq_true] at on
    rcases on with a | b
    · exact ⟨_,(PWir.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
    · exact ⟨_,(PWir.parent_class_value K par op (Fin.natAdd 6 c)).symm.trans b⟩
  · rintro ⟨q,on⟩
    let j := K.classRaw q
    have val : D.value {K.wire j} p = true := on
    by_cases lt : j.val < 6
    · let r := (⟨j.val,lt⟩ : Fin 6)
      have e : Fin.castAdd 6 r = j := Fin.ext rfl
      exact ⟨r,0, Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
    · let c := (⟨j.val-6,by have := j.isLt; omega⟩ : Fin 6)
      have e : Fin.natAdd 6 c = j := by apply Fin.ext; simp [c]; omega
      refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      change D.value {K.wire (Fin.natAdd 6 c)} p = true
      rw [e]
      exact val

theorem producer_iff_touch (g : Fin N) :
    g ∈ PWir.producers K ↔ ∃ q : K.Class, RawTouch (D:=D) (K.numbered.classWire q) g := by
  simp only [PWir.producers,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨gate,op,h⟩
    have pr := sides_parents K gate
    rcases h with h | h
    · have hp : (sides K g).1 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
    · have hp : (sides K g).2 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
  · rintro ⟨q,h⟩
    have gate := rawGate h
    obtain ⟨op,p,hp,on⟩ := h
    have nz := (raw_nonzero K hp op).mpr ⟨q,on⟩
    refine ⟨gate,op,?_⟩
    rw [sides_parents K gate] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl nz
    · exact Or.inr nz

end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset CutCheck BScr.Target PWir
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def chosen (g : Fin N) (o : Bool) : Fin N :=
  let lr := sides K g
  if wireColor D g lr.1 = o then lr.1 else lr.2
theorem chosen_spec {g : Fin N} (inp : g ∉ D.input) (o : Bool) :
    chosen K g o ∈ D.parents g ∧ wireColor D g (chosen K g o) = o ∧
    chosen K g (!o) ≠ chosen K g o ∧ D.parents g = {chosen K g o,chosen K g (!o)} := by
  classical
  let a := (sides K g).1
  let b := (sides K g).2
  have pars : D.parents g={a,b} := sides_parents K inp
  have diff : a ≠ b := by
    intro eq
    have count := D.parentsCard g inp
    simp [pars,eq] at count
  have wa : a ∈ D.parents g := by rw [pars]; simp
  have wb : b ∈ D.parents g := by rw [pars]; simp
  have color := wireColor_other (D:=D) wa wb diff
  change (if wireColor D g a = o then a else b) ∈ D.parents g ∧ _
  cases x : wireColor D g a <;> cases o <;>
    simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
  all_goals first | exact ⟨wa,(by simpa [a] using x),diff.symm,pars⟩ | skip
  all_goals simp_all [a,b,Finset.pair_comm]
  all_goals exact fun e => diff e.symm

theorem pure_eq {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
    actualSide S K.numbered.classWire g.val v.val o = true ↔
      D.value {K.numbered.classWire v} (chosen K g o)=true ∧
      D.value {K.numbered.classWire v} (chosen K g (!o))=false := by
  rw [actualSide_iff]
  have ⟨pa,ca,ne,parents⟩ := chosen_spec K inp o
  have ⟨pb,cb,_,_⟩ := chosen_spec K inp (!o)
  constructor
  · rintro ⟨p,h,code⟩
    have mem := h.2.1
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    have eq : p=chosen K g o := mem.resolve_right (by intro e; rw [e,cb] at code; cases o <;> contradiction)
    subst p
    exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
  · rintro ⟨yes,no⟩
    refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
    intro p mem diff
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    exact (mem.resolve_left diff) ▸ no

def binaryLabel (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g : Fin N × Bool) (v : K.Class) : Nat :=
  binaryLabel (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
    (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))

theorem label_bits (g : Fin N × Bool) (v : K.Class) :
    (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
    (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) ∧ label K g v < 4 := by
  unfold label
  cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
    cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide

theorem pureLabels {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
    (actualSide S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
    (actualSide S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2) := by
  rw [pure_eq K inp op v o,pure_eq K inp op v (!o)]
  simp only [Bool.not_not,label]
  cases D.value {K.numbered.classWire v} (chosen K g o) <;>
    cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide

theorem labelTouch {g : Fin N × Bool} (inp : g.1 ∉ D.input) (op : D.isOr g.1=false) (v : K.Class) :
    label K g v ≠ 0 ↔ RawTouch (D:=D) (K.numbered.classWire v) g.1 := by
  obtain ⟨pl,_,_,ps⟩ := chosen_spec K inp g.2
  unfold RawTouch label
  simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
    · exact ⟨_,Or.inl rfl,l⟩
    · refine ⟨_,Or.inr rfl,?_⟩
      cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [binaryLabel]
  · rintro ⟨p,eq,on⟩
    rcases eq with rfl|rfl <;> simp [binaryLabel,on]
    all_goals split <;> decide

end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset CutCheck BScr.Target PWir POrd Endp
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem inherited {g z : Finite.Graph} (fit : Extends K.numbered g z) {b : Nat} {v : K.Class} {h p : Fin N}
    (par : p ∈ D.parents h) (op : D.isOr h = false)
    (base : ∀ a : K.Class, b.testBit a.val = true → D.value {K.numbered.classWire a} p = true)
    (yes : (inheritMask (classes K.matching).length (actualArcs K g z) b).testBit v.val = true) :
    D.value {K.numbered.classWire v} p = true := by
  rcases Bool.or_eq_true_iff.mp (by simpa only [inheritMask,Nat.testBit_or] using yes) with own | prev
  · exact base v own
  · obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
    obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny
    obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit
    have iv : i = v.val := beq_iff_eq.mp src
    subst i
    let w : K.Class := ⟨j,(actual_bounds K arc).2⟩
    have activation := ((actual_arc K fit (a:=v) (b:=w)).mp arc).2.2.2
    exact Endp.singletonHeredity activation par op (base w hitTarget)

theorem rowAllows {g z : Finite.Graph} (fit : Extends K.numbered g z) {h : Fin N} (inp : h ∉ D.input) (op : D.isOr h = false)
    {u : Bool} {bound : S.excess ≤ 5} {c : Cut} (hp : Paints (exactModel K fit bound) c h.val u) (v : K.Class) :
    allows (term (classes K.matching).length (actualArcs K g z) c) v.val (label K (h,u) v) = true := by
  let n := (classes K.matching).length
  have p1 (w : K.Class) (p : c.posA.testBit w.val = true) : label K (h,u) w = 1 :=
    (pureLabels K inp op w u).1.mp (hp.left _ p)
  have p2 (w : K.Class) (p : c.posB.testBit w.val = true) : label K (h,u) w = 2 :=
    (pureLabels K inp op w u).2.mp (hp.right _ p)
  have left (p : (inheritMask n (actualArcs K g z) c.posA).testBit v.val = true) :
      (label K (h,u) v).testBit 0 = true := by
    rw [(label_bits K (h,u) v).1]
    apply inherited K fit (chosen_spec K inp u).1 op _ p
    intro w hw
    rw [←(label_bits K (h,u) w).1,p1 w hw]
    decide
  have right (p : (inheritMask n (actualArcs K g z) c.posB).testBit v.val = true) :
      (label K (h,u) v).testBit 1 = true := by
    rw [(label_bits K (h,u) v).2.1]
    apply inherited K fit (chosen_spec K inp (!u)).1 op _ p
    intro w hw
    rw [←(label_bits K (h,u) w).2.1,p2 w hw]
    decide
  have nl (p : c.negA.testBit v.val = true) : label K (h,u) v ≠ 1 := by
    intro eq
    have y := (pureLabels K inp op v u).1.mpr eq
    exact Bool.false_ne_true ((hp.forbidsLeft _ p).symm.trans y)
  have nr (p : c.negB.testBit v.val = true) : label K (h,u) v ≠ 2 := by
    intro eq
    exact Bool.false_ne_true ((hp.forbidsRight _ p).symm.trans ((pureLabels K inp op v u).2.mpr eq))
  simp only [allows,term,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
  simp only [n] at left right
  grind

noncomputable def encode (rs : List (Fin N × Bool)) : List (List Nat) :=
  List.ofFn (fun v : K.Class => rs.map fun g => label K g v)
theorem encodeAt (rs : List (Fin N × Bool)) (v : K.Class) :
    (encode K rs).getD v.val [] = rs.map (fun g => label K g v) := by
  rw [List.getD_eq_getElem _ _ (by simpa [encode] using v.isLt)]
  simp [encode]
theorem encodeBit (rs : List (Fin N × Bool)) (v : K.Class) (j : Fin rs.length) :
    ((encode K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v := by
  rw [encodeAt,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp
theorem encodeHeight (rs : List (Fin N × Bool)) : ((encode K rs).head?.getD []).length = rs.length := by
  have pos := (K.classIndex 0).isLt
  have n0 : 0 < (classes K.matching).length := by omega
  have e := encodeAt K rs ⟨0,n0⟩
  simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e

theorem encodePhysical (rs : List (Fin N × Bool))
    (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    (PCov.physical K.matching (encode K rs)).Perm (rs.map (fun g => pairWord K g.1)) := by
  let cols := encode K rs
  have same (j : Fin rs.length) :
      (let (a,b) := decodeRow cols j.val; canonicalPair (knownRaw K.matching a,knownRaw K.matching b)) =
      pairWord K rs[j.val].1 := by
    let g := rs[j.val].1
    let o := rs[j.val].2
    have isProd := valid rs[j.val] (List.getElem_mem j.isLt)
    obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp isProd).2
    let dl := (decodeRow cols j.val).1
    let dr := (decodeRow cols j.val).2
    have sz : cols.length = (classes K.matching).length := by simp [cols,encode]
    have lc : raw K (chosen K g o) = knownRaw K.matching dl := by
      apply raw_known K (chosen_spec K inp o).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).1,g,o]
    have rc : raw K (chosen K g (!o)) = knownRaw K.matching dr := by
      apply raw_known K (chosen_spec K inp (!o)).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).2.1,g,o]
    change canonicalPair (knownRaw K.matching dl,knownRaw K.matching dr) = pairWord K g
    rw [←lc,←rc]
    have ord := sides_sorted K g
    by_cases h : wireColor D g (sides K g).1=o
    · have ne : wireColor D g (sides K g).1 ≠ !o := by rw [h]; cases o <;> decide
      simp [canonicalPair,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
    · have yes : wireColor D g (sides K g).1 = !o := by
        have gen (x y : Bool) : x ≠ y → x = !y := by cases x <;> cases y <;> decide
        exact gen _ _ h
      simp [canonicalPair,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
  unfold PCov.physical
  rw [encodeHeight]
  apply (sortedFamily_perm _).trans
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have inR : j<rs.length := by simpa using hj'
    simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout CutCheck BScr.Target PWir Endp

private theorem labelSubset (a b c d : Bool) (ac : a = true → c = true) (bd : b = true → d = true) :
    binaryLabel a b &&& binaryLabel c d = binaryLabel a b := by
  revert a b c d
  decide +kernel
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem matrices_arcs {g z : Finite.Graph} (fit : Extends K.numbered g z) (rs : List (Fin N × Bool)) (valid : ∀ h ∈ rs, h.1 ∈ producers K) :
    allowedArcs (actualArcs K g z) (encode K rs) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ arc
  let a : K.Class := ⟨i,(actual_bounds K arc).1⟩
  let b : K.Class := ⟨j,(actual_bounds K arc).2⟩
  have act := ((actual_arc K fit (a:=a) (b:=b)).mp arc).2.2.2
  change (((encode K rs).getD b.val []).zip ((encode K rs).getD a.val [])).all _ = true
  rw [encodeAt,encodeAt]
  induction rs with
  | nil => simp
  | cons gate others ih =>
    have mem := valid gate (by simp)
    obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp mem).2
    have one := singletonHeredity act (chosen_spec K inp gate.2).1 op
    have two := singletonHeredity act (chosen_spec K inp (!gate.2)).1 op
    have step : label K gate b &&& label K gate a = label K gate b := labelSubset _ _ _ _ one two
    have rest := ih (fun h hh => valid h (by simp [hh]))
    simp [step,rest]

theorem matrices_nonempty (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    nonemptyRows rs.length (encode K rs) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  let gate := rs[j]'hj'
  have mem : gate.1 ∈ producers K := valid gate (List.getElem_mem hj')
  obtain ⟨q,hq⟩ := (producer_iff_touch K gate.1).mp mem
  have inp := rawGate hq
  obtain ⟨_,p,par,yes⟩ := hq
  have pair := (chosen_spec K inp gate.2).2.2.2
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
  let col := rs.map fun g => label K g q
  have isin : col ∈ encode K rs := List.mem_ofFn.mpr ⟨q,rfl⟩
  apply List.any_eq_true.mpr
  refine ⟨col,isin,?_⟩
  have elem : col.getD j 0 = label K gate q := by
    rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')]
    simp [col,gate]
  rw [elem]
  apply bne_iff_ne.mpr
  intro zero
  rcases par with left | right
  · rw [left] at yes
    have e := (label_bits K gate q).1
    rw [yes,zero] at e
    contradiction
  · rw [right] at yes
    have e := (label_bits K gate q).2.1
    rw [yes,zero] at e
    contradiction



private theorem nodup_getElem_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, nd, 0, 0, _, _, _ => rfl
  | x :: xs, nd, 0, j + 1, _, hj, h => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    exact absurd (h ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) (List.nodup_cons.mp nd).1
  | x :: xs, nd, i + 1, 0, hi, _, h => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    exact absurd (h.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) (List.nodup_cons.mp nd).1
  | x :: xs, nd, i + 1, j + 1, hi, hj, h =>
    congrArg Nat.succ (nodup_getElem_inj (List.nodup_cons.mp nd).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h)

set_option maxHeartbeats 1600000 in
theorem matrices_tightArcs {g z : Finite.Graph} (fit : Extends K.numbered g z) (bound : S.excess ≤ 5)
    (rs : List (Fin N × Bool)) (nd : (rs.map Prod.fst).Nodup)
    (prods : ∀ h ∈ rs, h.1 ∈ producers K) (allProds : (rs.map Prod.fst).Perm (reverseWires K)) :
    tightArcs (classes K.matching).length K.numbered.unbranchMask (actualArcs K g z) (encode K rs) = true := by
  classical
  let n := (classes K.matching).length
  let arcs := actualArcs K g z
  let u := K.numbered.unbranchMask
  let cols := encode K rs
  apply List.all_eq_true.mpr
  intro vi hvi
  let v : K.Class := ⟨vi, List.mem_range.mp hvi⟩
  by_cases hu : u.testBit v.val = true
  · simp [u, v, hu]
  · have huF : u.testBit v.val = false := Bool.eq_false_iff.mpr hu
    have bv : BranchClass K v := (branching K).mp huF
    let colV := cols.getD v.val []
    let mv := minTargets n arcs v.val
    change (if u.testBit v.val then true else if mv.isEmpty || colV.any (· == 3) then true else _) = true
    rw [if_neg hu]
    by_cases hskip : (mv.isEmpty || colV.any (· == 3)) = true
    · simp [hskip]
    · rw [if_neg hskip]
      apply decide_eq_true
      have hno3 : colV.any (· == 3) = false := by
        apply Bool.eq_false_iff.mpr
        intro h3
        exact hskip (by simp [h3])
      have hcolV : colV = rs.map fun p => label K p v := encodeAt K rs v
      let x : Fin N := K.numbered.classWire v
      have hx : x ∈ D.input := K.numbered.classWire_raw v
      have noAndActive : ∀ h : Fin N, h ∈ S.active x → h = x ∨ (h ∉ D.input ∧ D.isOr h = true) := by
        intro h hm
        by_cases heq : h = x
        · exact Or.inl heq
        · right
          have hni : h ∉ D.input := by
            intro hinp
            have hv := S.active_eq.mp hm
            rw [D.inputValue _ _ hinp] at hv
            simp at hv
            exact heq hv
          refine ⟨hni, ?_⟩
          cases hop : D.isOr h
          · exfalso
            have hon := S.active_eq.mp hm
            rw [D.gateValue _ _ hni] at hon
            simp [hop] at hon
            have hp1 := (chosen_spec K hni true).1
            have hrt : RawTouch (D := D) x h := ⟨hop, chosen K h true, hp1, hon _ hp1⟩
            have hmemP : h ∈ producers K := (producer_iff_touch K h).mpr ⟨v, hrt⟩
            have hmemR : h ∈ reverseWires K := (Finset.mem_sort _).mpr hmemP
            have hmemM : h ∈ rs.map Prod.fst := allProds.symm.mem_iff.mp hmemR
            obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmemM
            have hni' : p.1 ∉ D.input := hpf.symm ▸ hni
            have hon' : ∀ q ∈ D.parents p.1, D.value {x} q = true := hpf.symm ▸ hon
            have h1 := hon' _ (chosen_spec K hni' p.2).1
            have h2 := hon' _ (chosen_spec K hni' (!p.2)).1
            have hl3 : label K p v = 3 := by
              unfold label binaryLabel
              dsimp only [x] at h1 h2
              rw [h1, h2]
              decide
            have hbad : colV.any (· == 3) = true := by
              rw [hcolV]
              exact List.any_eq_true.mpr ⟨3, List.mem_map.mpr ⟨p, hp, hl3⟩, rfl⟩
            rw [hno3] at hbad
            contradiction
          · rfl
      let M : Finset K.Class := univ.filter fun w => w.val ∈ mv
      have mv_mem : ∀ wi ∈ mv, wi < n ∧ (v.val, wi) ∈ arcs := by
        intro wi hwi
        obtain ⟨hr, hcond⟩ := List.mem_filter.mp hwi
        exact ⟨List.mem_range.mp hr, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hcond).1⟩
      have M_spec : ∀ w ∈ M, v ≠ w ∧ BranchClass K w ∧ Activate K v w := by
        intro w hw
        have hmem := (mv_mem w.val (mem_filter.mp hw).2).2
        have hact := (actual_arc K fit (a := v) (b := w)).mp hmem
        exact ⟨hact.1, hact.2.2.1, hact.2.2.2⟩
      have M_incomp : ∀ w1 ∈ M, ∀ w2 ∈ M, w1 ≠ w2 → ¬ Activate K w1 w2 := by
        intro w1 hw1 w2 hw2 hne hact
        have hcond := (List.mem_filter.mp (mem_filter.mp hw2).2).2
        have hno := (Bool.and_eq_true_iff.mp hcond).2
        simp only [Bool.not_eq_true', Bool.eq_false_iff] at hno
        apply hno
        apply List.any_eq_true.mpr
        refine ⟨w1.val, List.mem_range.mpr w1.isLt, ?_⟩
        have h12 : (w1.val, w2.val) ∈ arcs := (actual_arc K fit (a := w1) (b := w2)).mpr
          ⟨hne, (M_spec w1 hw1).2.1, (M_spec w2 hw2).2.1, hact⟩
        have hv1 : (v.val, w1.val) ∈ arcs := (mv_mem w1.val (mem_filter.mp hw1).2).2
        have hneV : w1.val ≠ w2.val := fun eq => hne (Fin.ext eq)
        simp only [bne_iff_ne.mpr hneV, List.contains_iff_mem.mpr hv1, List.contains_iff_mem.mpr h12, Bool.and_self]
      have M_card : M.card = mv.length := by
        have eqF : mv.toFinset = M.image Fin.val := by
          ext i
          rw [List.mem_toFinset, mem_image]
          constructor
          · intro h
            exact ⟨⟨i, (mv_mem i h).1⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
          · rintro ⟨w, hw, rfl⟩
            exact (mem_filter.mp hw).2
        have hnd : mv.Nodup := (List.nodup_range (n := n)).filter _
        rw [← List.toFinset_card_of_nodup hnd, eqF, card_image_of_injective _ Fin.val_injective]
      have M_complete : ∀ z : K.Class, z ≠ v → BranchClass K z → Activate K v z →
          ∃ w ∈ M, w = z ∨ Activate K w z := by
        intro z
        induction z using (measure (fun y : K.Class => (D.endWire (K.numbered.classWire y)).val)).wf.induction with
        | h z ih =>
          intro hne bz act
          by_cases hmem : z ∈ M
          · exact ⟨z, hmem, Or.inl rfl⟩
          · have hcz : arcs.contains (v.val, z.val) = true :=
              List.contains_iff_mem.mpr ((actual_arc K fit (a := v) (b := z)).mpr ⟨hne.symm, bv, bz, act⟩)
            have hnot : (List.range n).any (fun y => y != z.val && arcs.contains (v.val, y) && arcs.contains (y, z.val)) = true := by
              by_contra! hno
              have hf : (List.range n).any (fun y => y != z.val && arcs.contains (v.val, y) && arcs.contains (y, z.val)) = false :=
                Bool.eq_false_iff.mpr hno
              exact hmem (mem_filter.mpr ⟨mem_univ _, List.mem_filter.mpr ⟨List.mem_range.mpr z.isLt, by rw [hcz, hf]; rfl⟩⟩)
            obtain ⟨yi, hyr, hyok⟩ := List.any_eq_true.mp hnot
            simp only [Bool.and_eq_true, bne_iff_ne] at hyok
            let y : K.Class := ⟨yi, List.mem_range.mp hyr⟩
            have hy1 := (actual_arc K fit (a := v) (b := y)).mp (List.contains_iff_mem.mp hyok.1.2)
            have hy2 := (actual_arc K fit (a := y) (b := z)).mp (List.contains_iff_mem.mp hyok.2)
            have hlt : D.endWire (K.numbered.classWire y) < D.endWire (K.numbered.classWire z) :=
              lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw y) hy2.2.2.2)
                (fun eq => hy2.1 (K.numbered.classWire_end_injective eq))
            obtain ⟨w, hwM, hw⟩ := ih y hlt hy1.1.symm hy1.2.2.1 hy1.2.2.2
            rcases hw with rfl | hwy
            · exact ⟨y, hwM, Or.inr hy2.2.2.2⟩
            · exact ⟨w, hwM, Or.inr (triggerTrans hwy hy2.2.2.2)⟩
      let U : Finset (Fin N) := M.biUnion fun w => S.active (K.numbered.classWire w)
      let A : Finset (Fin N) := S.active x \ U
      let L : Finset (Fin N) := leaving D.parents A
      have hxU : x ∉ U := by
        intro h
        obtain ⟨w, hwM, hxw⟩ := mem_biUnion.mp h
        have hv := S.active_eq.mp hxw
        rw [D.inputValue _ _ hx] at hv
        simp at hv
        exact (M_spec w hwM).1 (K.numbered.classWire_injective hv)
      have rootA : x ∈ A := mem_sdiff.mpr ⟨by simp [OrderedCircuit.Sparse.active, D.inputValue _ _ hx], hxU⟩
      have hAT : (A ∩ exits K).card ≤ 1 := by
        have sub : A ∩ exits K ⊆ {D.endWire x} := by
          intro t ht
          obtain ⟨htA, htE⟩ := mem_inter.mp ht
          obtain ⟨htx, htU⟩ := mem_sdiff.mp htA
          obtain ⟨z, hzF, rfl⟩ := mem_image.mp htE
          by_cases hzv : z = v
          · subst hzv; simp [x]
          · obtain ⟨w, hwM, hw⟩ := M_complete z hzv (mem_filter.mp hzF).2 (S.active_eq.mp htx)
            have htw : D.endWire (K.numbered.classWire z) ∈ S.active (K.numbered.classWire w) := by
              rcases hw with rfl | hact
              · exact S.active_eq.mpr (S.own_end (K.numbered.classWire_raw w))
              · exact S.active_eq.mpr hact
            exact (htU (mem_biUnion.mpr ⟨w, hwM, htw⟩)).elim
        simpa using card_le_card sub
      have hL2 : L.card ≤ 2 := by
        have memL (q : Fin N) : q ∈ L ↔ q ∉ A ∧ ∃ p ∈ A, p ∈ D.parents q := by simp [L, leaving]
        have tally := sum_le_sum (s := (univ : Finset (Fin N)))
          (f := fun q => (if q ∈ A.erase x then 1 else 0) + (if q ∈ L then 1 else 0))
          (g := fun q => (D.parents q ∩ A).card) (by
            intro q _
            by_cases hq : q ∈ A.erase x
            · have qa := mem_of_mem_erase hq
              have notL : q ∉ L := fun h => ((memL q).mp h).1 qa
              obtain ⟨qax, qnU⟩ := mem_sdiff.mp qa
              have qor := (noAndActive q qax).resolve_left (ne_of_mem_erase hq)
              obtain ⟨p, hp⟩ := S.active_parent hx q qax (ne_of_mem_erase hq)
              obtain ⟨hpar, hpx⟩ := mem_inter.mp hp
              have hpA : p ∈ A := by
                refine mem_sdiff.mpr ⟨hpx, fun hpU => qnU ?_⟩
                obtain ⟨w, hwM, hpw⟩ := mem_biUnion.mp hpU
                refine mem_biUnion.mpr ⟨w, hwM, S.active_eq.mpr ?_⟩
                rw [D.gateValue _ _ qor.1, if_pos qor.2, decide_eq_true_eq]
                exact ⟨p, hpar, S.active_eq.mp hpw⟩
              have pos : 0 < (D.parents q ∩ A).card := card_pos.mpr ⟨p, mem_inter.mpr ⟨hpar, hpA⟩⟩
              simpa [hq, notL] using pos
            · by_cases lq : q ∈ L
              · obtain ⟨p, hpA, hpar⟩ := ((memL q).mp lq).2
                have pos : 0 < (D.parents q ∩ A).card := card_pos.mpr ⟨p, mem_inter.mpr ⟨hpar, hpA⟩⟩
                simpa [hq, lq] using pos
              · simp [hq, lq])
        simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id, card_erase_of_mem rootA] at tally
        rw [← sum_uses D.parents A] at tally
        change _ ≤ ∑ w ∈ A, D.outdeg w at tally
        have spends : S.excess ≤ (exits K).card := (exits_card K bound) ▸ bound
        have total : (∑ w ∈ A, D.outdeg w) ≤ A.card + (A ∩ exits K).card := by
          calc
            _ ≤ ∑ w ∈ A, (1 + (if w ∈ exits K then 1 else 0)) := by
              apply sum_le_sum
              intro w _
              have e := exactFanout S (exits K) spends (fun _ h => allExits K h) w
              omega
            _ = _ := by simp [sum_add_distrib]
        have nonempty : 0 < A.card := card_pos.mpr ⟨x, rootA⟩
        omega
      have first_in_U : ∀ t : Fin N, t ∈ S.active x → t ∈ U →
          ∃ q ∈ L, q ∈ S.active x ∧ q ∈ U ∧
            ∀ w ∈ M, q ∈ S.active (K.numbered.classWire w) → t ∈ S.active (K.numbered.classWire w) := by
        intro t
        induction t using (measure (fun y : Fin N => y.val)).wf.induction with
        | h t ih =>
          intro htx htU
          have hne : t ≠ x := fun eq => hxU (eq ▸ htU)
          have htor := (noAndActive t htx).resolve_left hne
          obtain ⟨p, hp⟩ := S.active_parent hx t htx hne
          obtain ⟨hpar, hpx⟩ := mem_inter.mp hp
          by_cases hpU : p ∈ U
          · obtain ⟨q, hqL, hqx, hqU, hqprop⟩ := ih p (D.earlier hpar) hpx hpU
            refine ⟨q, hqL, hqx, hqU, fun w hwM hqw => ?_⟩
            have hpw := hqprop w hwM hqw
            apply S.active_eq.mpr
            rw [D.gateValue _ _ htor.1, if_pos htor.2, decide_eq_true_eq]
            exact ⟨p, hpar, S.active_eq.mp hpw⟩
          · refine ⟨t, ?_, htx, htU, fun _ _ h => h⟩
            have htA : t ∉ A := fun h => (mem_sdiff.mp h).2 htU
            have hpA : p ∈ A := mem_sdiff.mpr ⟨hpx, hpU⟩
            simpa [L, leaving] using (show t ∉ A ∧ ∃ a ∈ A, a ∈ D.parents t from ⟨htA, p, hpA, hpar⟩)
      have hq_exists (w : K.Class) (hw : w ∈ M) :
          ∃ q ∈ L, q ∈ S.active x ∧ q ∈ U ∧ q ∈ S.active (K.numbered.classWire w) ∧
            ∀ w' ∈ M, q ∈ S.active (K.numbered.classWire w') → w' = w := by
        have htx : D.endWire (K.numbered.classWire w) ∈ S.active x := S.active_eq.mpr (M_spec w hw).2.2
        have htU : D.endWire (K.numbered.classWire w) ∈ U :=
          mem_biUnion.mpr ⟨w, hw, S.active_eq.mpr (S.own_end (K.numbered.classWire_raw w))⟩
        obtain ⟨q, hqL, hqx, hqU, hqprop⟩ := first_in_U _ htx htU
        obtain ⟨w0, hw0M, hqw0⟩ := mem_biUnion.mp hqU
        have hw0_eq : w0 = w := by
          by_contra hne
          exact M_incomp w0 hw0M w hw hne (S.active_eq.mp (hqprop w0 hw0M hqw0))
        subst hw0_eq
        refine ⟨q, hqL, hqx, hqU, hqw0, fun w' hw' hqw' => ?_⟩
        by_contra hne
        exact M_incomp w' hw' w0 hw0M hne (S.active_eq.mp (hqprop w' hw' hqw'))
      let fQ (w : K.Class) : Fin N := if hw : w ∈ M then (hq_exists w hw).choose else x
      let Q : Finset (Fin N) := M.image fQ
      have hQ_card : Q.card = M.card := by
        apply card_image_of_injOn
        intro a ha b hb hab
        have haM : a ∈ M := ha
        have hbM : b ∈ M := hb
        have haS := (hq_exists a haM).choose_spec
        have hbS := (hq_exists b hbM).choose_spec
        have eqQ : (hq_exists a haM).choose = (hq_exists b hbM).choose := by
          dsimp only [fQ] at hab
          rw [dif_pos haM, dif_pos hbM] at hab
          exact hab
        exact hbS.2.2.2.2 a haM (eqQ ▸ haS.2.2.2.1)
      have hQ_sub : Q ⊆ L := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
        dsimp only [fQ]; rw [dif_pos hw]; exact (hq_exists w hw).choose_spec.1
      have hQ_or : ∀ q ∈ Q, D.isOr q = true := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
        have hS := (hq_exists w hw).choose_spec
        have hne : (hq_exists w hw).choose ≠ x := fun eq => hxU (eq ▸ hS.2.2.1)
        dsimp only [fQ]; rw [dif_pos hw]; exact ((noAndActive _ hS.2.1).resolve_left hne).2
      let uncovPred (r : Nat) : Bool :=
        colV.getD r 0 != 0 && mv.all (fun wi => (cols.getD wi []).getD r 0 == 0)
      have hlen_colV : colV.length = rs.length := by simp [hcolV]
      let G_idx : Finset (Fin rs.length) := univ.filter fun r => uncovPred r.val = true
      have hG_idx_card : (List.range colV.length).countP uncovPred = G_idx.card := by
        rw [hlen_colV]
        exact BScr.Target.count_range_mask rs.length uncovPred
      let G : Finset (Fin N) := G_idx.image fun r : Fin rs.length => rs[r.val].1
      have hG_card : G.card = G_idx.card := by
        apply card_image_of_injective
        intro a b hab
        have h1 : (rs.map Prod.fst)[a.val]'(by simp) = (rs.map Prod.fst)[b.val]'(by simp) := by simpa using hab
        exact Fin.ext (nodup_getElem_inj nd (by simp) (by simp) h1)
      have hG_and : ∀ h ∈ G, D.isOr h = false := by
        intro h hh
        obtain ⟨r, _, rfl⟩ := mem_image.mp hh
        exact (mem_filter.mp (prods rs[r.val] (List.getElem_mem r.isLt))).2.2.1
      have hG_sub : G ⊆ L := by
        intro h hh
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hh
        have hpr := prods rs[r.val] (List.getElem_mem r.isLt)
        obtain ⟨hni, hop, _⟩ := (mem_filter.mp hpr).2
        have hup := (mem_filter.mp hr).2
        simp only [uncovPred, Bool.and_eq_true, bne_iff_ne] at hup
        have hlv : label K rs[r.val] v ≠ 0 := by
          have hb : colV.getD r.val 0 = label K rs[r.val] v := encodeBit K rs v r
          rw [← hb]
          exact hup.1
        have hrt := (labelTouch K hni hop v).mp hlv
        obtain ⟨_, p, hpar, hpx⟩ := hrt
        have hpA : p ∈ A := by
          refine mem_sdiff.mpr ⟨S.active_eq.mpr hpx, fun hpU => ?_⟩
          obtain ⟨w, hwM, hpw⟩ := mem_biUnion.mp hpU
          have hzero := List.all_eq_true.mp hup.2 w.val (mem_filter.mp hwM).2
          have hbw : (cols.getD w.val []).getD r.val 0 = label K rs[r.val] w := encodeBit K rs w r
          have hlw0 : label K rs[r.val] w = 0 := hbw.symm.trans (beq_iff_eq.mp hzero)
          have hrtw : RawTouch (D := D) (K.numbered.classWire w) rs[r.val].1 := ⟨hop, p, hpar, S.active_eq.mp hpw⟩
          exact ((labelTouch K hni hop w).mpr hrtw) hlw0
        have hhA : rs[r.val].1 ∉ A := by
          intro hha
          have hhx := (mem_sdiff.mp hha).1
          rcases noAndActive _ hhx with heq | ⟨_, hor⟩
          · exact hni (heq ▸ hx)
          · rw [hop] at hor; contradiction
        simpa [L, leaving] using (show rs[r.val].1 ∉ A ∧ ∃ a ∈ A, a ∈ D.parents rs[r.val].1 from ⟨hhA, p, hpA, hpar⟩)
      have hDisj : Disjoint Q G := by
        rw [Finset.disjoint_left]
        intro q hq hqG
        have h1 := hQ_or q hq
        have h2 := hG_and q hqG
        rw [h1] at h2
        contradiction
      have hUnion : Q ∪ G ⊆ L := by
        intro q hq
        rcases mem_union.mp hq with h1 | h2
        · exact hQ_sub h1
        · exact hG_sub h2
      have hSum : Q.card + G.card ≤ L.card := by
        rw [← card_union_of_disjoint hDisj]
        exact card_le_card hUnion
      change mv.length + (List.range colV.length).countP uncovPred ≤ 2
      omega
end PCov

namespace PCov
open SparseFoundation.Group4
open Fanout Finset CutCheck BScr.Target PWir
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem used_filter {A : Type} (f : A → Nat) (xs : List A) : used (xs.map f) = (xs.filter (fun a => f a != 0)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]

theorem used_append (xs ys : List Nat) : used (xs++ys)=used xs+used ys := by
  induction xs with
  | nil => simp [used]
  | cons a xs ih => simp [used,ih,Nat.add_assoc]


theorem columnCap {g z : Finite.Graph} (fit : Extends K.numbered g z) (bound : S.excess ≤ 5) (rs : List (Fin N × Bool))
    (nd : (rs.map Prod.fst).Nodup) (prods : ∀ h ∈ rs, h.1 ∈ producers K) (v : K.Class) :
    used (rs.map (fun h => label K h v)) ≤ actualCap K.numbered.unbranchMask (actualArcs K g z) v.val := by
  classical
  let ls := (rs.filter (fun h => label K h v != 0)).map Prod.fst
  have unique : ls.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
  have good (h : Fin N) (mem : h ∈ ls.toFinset) : RawTouch (D:=D) (K.numbered.classWire v) h := by
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : h ∈ ls)
    obtain ⟨mr,on⟩ := List.mem_filter.mp hit
    obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp (prods p mr)).2
    exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
  have h := rowCapacity K fit bound v ls.toFinset good
  rw [List.toFinset_card_of_nodup unique] at h
  simpa [used_filter,ls] using h

def requiredAt (c : Constraint) (v : Nat) : Bool := (c.posL ||| c.posR).testBit v

theorem payment (v : Nat) {ts : List Constraint} {xs : List Nat}
    (ok : List.Forall₂ (fun t x => allows t v x = true) ts xs) :
    demand ts v ≤ used xs := by
  induction ok with
  | nil => simp [demand,used]
  | @cons a x as xs hit rest ih =>
    have claim : requiredAt a v = true → x≠0 := by
      intro att zero
      subst x
      simp [allows] at hit
      simp [requiredAt,Nat.testBit_or,hit] at att
    change (a::as).countP (fun c => requiredAt c v) ≤ _
    simp only [List.countP_cons,used]
    change as.countP (fun c => requiredAt c v) ≤ _ at ih
    by_cases empty : x=0
    · have no : requiredAt a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
      simp [no,empty,ih]
    · cases w : requiredAt a v <;> simp [empty,w] <;> omega

theorem extraPaid (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs, g.1 ∈ producers K) :
    rs.length ≤ ((List.ofFn fun v : K.Class => used (rs.map (fun g => label K g v))) : List Nat).sum := by
  induction rs with
  | nil => simp [used]
  | cons g rs ih =>
    have pg := prods g List.mem_cons_self
    obtain ⟨v,hit⟩ := (producer_iff_touch K _).mp pg
    obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp pg).2
    have nonzero := (labelTouch K ni op v).mpr hit
    have old := ih (fun x h => prods x (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢
    rw [Finset.sum_add_distrib]
    have cost : (1 : Nat) ≤ ∑ i : K.Class, if label K g i==0 then 0 else 1 := by
      exact le_trans (by simp [nonzero] : 1 ≤ (if label K g v==0 then 0 else 1))
        (Finset.single_le_sum (f:=fun i => if label K g i==0 then 0 else 1) (fun _ _ => Nat.zero_le _) (mem_univ v))
    simpa [Nat.add_comm] using Nat.add_le_add cost old

structure Roster (g z : Finite.Graph) (cuts : List Cut) where
  first : List (Fin N × Bool)
  more : List (Fin N × Bool)
  nodups : ((first ++ more).map Prod.fst).Nodup
  sameGates : ((first ++ more).map Prod.fst).Perm (reverseWires K)
  producers : ∀ h ∈ first ++ more, h.1 ∈ PWir.producers K
  painted : ∀ v : K.Class,
    List.Forall₂ (fun c h => allows (term (classes K.matching).length (actualArcs K g z) c) v.val (label K h v) = true) cuts first

theorem roster {g z : Finite.Graph} (fit : Extends K.numbered g z) {cap : S.excess ≤ 5} {cuts : List Cut} (ids : Identified (exactModel K fit cap) cuts)
    (inScope : ∀ c ∈ cuts, ∃ v : K.Class, touches v.val c = true) : Nonempty (Roster K g z cuts) := by
  classical
  obtain ⟨code,separate,paint⟩ := ids
  have inGate (c : Cut) (mc : c ∈ cuts) :
      ∃ h : Fin N, h.val = (code c).1 ∧ h ∈ producers K := by
    obtain ⟨v,took⟩ := inScope c mc
    have pa := (paint c mc).2
    have active : ∃ o, actualSide S K.numbered.classWire (code c).1 v.val o = true := by
      rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l | r
      · exact ⟨_,pa.left _ l⟩
      · exact ⟨_,pa.right _ r⟩
    obtain ⟨o,h⟩ := active
    let h0 : Fin N := ⟨(code c).1,(actualSide_bounds S K.numbered.classWire h).1⟩
    obtain ⟨p,side,_⟩ := (actualSide_iff S K.numbered.classWire h0 v o).mp h
    exact ⟨h0,rfl,(producer_iff_touch K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
  let tag (c : Cut) : Fin N × Bool :=
    (if h : c ∈ cuts then (inGate c h).choose else K.wire 0,(code c).2)
  have ident (c : Cut) (h : c ∈ cuts) : (tag c).1.val = (code c).1 ∧ (tag c).1 ∈ producers K := by
    simpa [tag,h] using (inGate c h).choose_spec
  let front := cuts.map tag
  let gs := front.map Prod.fst
  have distinct : gs.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [show gs.map Fin.val = cuts.map (fun c => (code c).1) by
      simp only [gs,front,List.map_map]; exact List.map_congr_left fun c h => (ident c h).1]
    exact separate
  have present {h : Fin N} (mem : h ∈ gs) : h ∈ producers K := by
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
    exact (ident c mc).2
  let extras := ((producers K) \ gs.toFinset).sort (· ≤ ·)
  let longer := extras.map (fun h => (h,false))
  have allgs : (front++longer).map Prod.fst = gs++extras := by simp [gs,longer,Function.comp_def]
  have newMem (h : Fin N) : h ∈ extras ↔ h ∈ producers K ∧ h ∉ gs := by simp [extras]
  have nd : (gs++extras).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
  have same : (gs++extras).Perm (reverseWires K) := by
    apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
    intro x
    simp only [List.mem_append,reverseWires,Finset.mem_sort,newMem]
    tauto
  refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
  · intro h m
    have hit := (same.mem_iff).mp (show h.1 ∈ gs++extras by rw [←allgs]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    simpa [reverseWires] using hit
  · intro v
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [front],?_⟩
    intro i hi hr
    let c := cuts[i]
    have cm : c ∈ cuts := List.getElem_mem hi
    have p := (paint c cm).2
    have real := ident c cm
    obtain ⟨gate,op,_⟩ := (mem_filter.mp real.2).2
    have p' : Paints (exactModel K fit cap) c (tag c).1.val (tag c).2 := real.1 ▸ p
    simpa [front,c] using rowAllows K fit gate op p' v

theorem noOverlapNat {a b : Nat} (h : ∀ i, a.testBit i=true → b.testBit i=true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim


theorem price {g z : Finite.Graph} (fit : Extends K.numbered g z) {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K g z qs) (v : K.Class) :
    demand (qs.map (term (classes K.matching).length (actualArcs K g z))) v.val ≤
      actualCap K.numbered.unbranchMask (actualArcs K g z) v.val := by
  have allowed := r.painted v
  have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
    List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (term _ _)) (r.first.map fun h => label K h v))
  have cap := columnCap K fit bound _ r.nodups r.producers v
  rw [List.map_append,used_append] at cap
  omega

theorem conflictsClear {g z : Finite.Graph} (fit : Extends K.numbered g z) {cap : S.excess ≤ 5} {qs : List Cut} (ids : Identified (exactModel K fit cap) qs) :
    ((qs.map (term (classes K.matching).length (actualArcs K g z))).any (fun t =>
      t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0)) = false := by
  classical
  obtain ⟨code,_,paint⟩ := ids
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨t,mem,wrong⟩ := List.any_eq_true.mp bad
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  have h := (paint c hc).2
  let n := (classes K.matching).length
  have no (pos pure : Nat) (o : Bool) (co : Bool)
      (base : ∀ i, pos.testBit i = true → actualSide S K.numbered.classWire (code c).1 i o = true)
      (single : ∀ i, pure.testBit i = true → actualSide S K.numbered.classWire (code c).1 i co = true)
      (opposite : co = !o) : inheritMask n (actualArcs K g z) pos &&& pure = 0 := by
    apply noOverlapNat
    intro i inheritedI own
    have real := single i own
    obtain ⟨gi,vi⟩ := actualSide_bounds S K.numbered.classWire real
    let h0 : Fin N := ⟨(code c).1,gi⟩
    let v : K.Class := ⟨i,vi⟩
    obtain ⟨q,pureSide,_⟩ := (actualSide_iff S K.numbered.classWire h0 v co).mp real
    have ni := rawGate (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩
    have conj := (pure_eq K ni pureSide.1 v co).mp real
    have refute : D.value {K.numbered.classWire v} (chosen K h0 o) = false := by
      simpa [opposite] using conj.2
    have yep : D.value {K.numbered.classWire v} (chosen K h0 o) = true := by
      apply inherited K fit (chosen_spec K ni o).1 pureSide.1 _ inheritedI
      intro a hit
      exact ((pure_eq K ni pureSide.1 a o).mp (base a.val hit)).1
    exact Bool.false_ne_true (refute.symm.trans yep)
  have l := no c.posA c.posB _ _ h.left h.right rfl
  have r := no c.posB c.posA _ _ h.right h.left (by simp)
  simpa [term,n,l,r] using wrong

theorem fullBudgetGuard {g z : Finite.Graph} (fit : Extends K.numbered g z) {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K g z qs) :
    (((List.range (classes K.matching).length).map (fun v => (v,actualCap K.numbered.unbranchMask (actualArcs K g z) v))).any
      (fun (v,c) => demand (qs.map (term (classes K.matching).length (actualArcs K g z))) v > c)) = false := by
  apply Bool.eq_false_iff.mpr
  intro wrong
  obtain ⟨_,inR,greater⟩ := List.any_eq_true.mp wrong
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inR
  exact Nat.not_lt_of_ge (price K fit bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)

noncomputable def rowCaps (g z : Finite.Graph) :=
  (List.range (classes K.matching).length).map (fun v => (v,actualCap K.numbered.unbranchMask (actualArcs K g z) v))
noncomputable def rowTerms (g z : Finite.Graph) (qs : List Cut) :=
  qs.map (term (classes K.matching).length (actualArcs K g z))
def clear (g z : Finite.Graph) (qs : List Cut) :=
  ((rowTerms K g z qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   (rowCaps K g z).any (fun (v,c) => demand (rowTerms K g z qs) v > c)) = false

private theorem fitsFirst {g z : Finite.Graph} {qs : List Cut} (R : Roster K g z qs) (v : K.Class) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (rowTerms K g z qs) (R.first.map (fun h => label K h v)) := by
  have p := R.painted v
  apply List.forall₂_iff_get.mpr
  refine ⟨by simpa [rowTerms] using p.length_eq,?_⟩
  intro i a b
  have iq : i < qs.length := by simpa [rowTerms] using a
  have ir : i < R.first.length := by simpa using b
  have good := p.get iq ir
  simpa [rowTerms] using And.intro (label_bits K R.first[i] v).2.2 good

private theorem fitsMore (v : K.Class) (xs : List (Fin N × Bool)) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (List.replicate xs.length Constraint.empty) (xs.map (fun h => label K h v)) := by
  induction xs with
  | nil => exact .nil
  | cons h xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    apply List.Forall₂.cons _ ih
    exact ⟨(label_bits K h v).2.2,by simp [allows,Constraint.empty]⟩

theorem roster_completed {g z : Finite.Graph} (fit : Extends K.numbered g z) {qs : List Cut} (R : Roster K g z qs) (bound : S.excess ≤ 5) :
    encode K (R.first++R.more) ∈ completed (classes K.matching).length K.numbered.unbranchMask (rowCaps K g z) (actualArcs K g z) (rowTerms K g z qs)
      (((rowCaps K g z).map (fun (v,c) => c - demand (rowTerms K g z qs) v)).sum) := by
  let rs := R.first++R.more
  have lengths : qs.length = R.first.length := (R.painted (K.classIndex 0)).length_eq
  have cap (v : K.Class) := columnCap K fit bound rs R.nodups R.producers v
  have fee (v : K.Class) : demand (rowTerms K g z qs) v.val ≤ used (R.first.map (fun h => label K h v)) :=
    payment v.val ((fitsFirst K R v).imp fun _ _ ⟨_,h⟩ => h)
  have spare (v : K.Class) : used (R.more.map (fun h => label K h v)) ≤
      actualCap K.numbered.unbranchMask (actualArcs K g z) v.val - demand (rowTerms K g z qs) v.val := by
    have total := cap v
    rw [show rs = R.first ++ R.more from rfl,List.map_append,used_append] at total
    have owed := fee v
    omega
  have slack_eq : ((rowCaps K g z).map (fun (v,c) => c - demand (rowTerms K g z qs) v)) =
      List.ofFn (fun v : K.Class => actualCap K.numbered.unbranchMask (actualArcs K g z) v.val - demand (rowTerms K g z qs) v.val) := by
    apply List.ext_getElem <;> simp [rowCaps]
  have extra := extraPaid K R.more (fun h hh => R.producers h (by simp [hh]))
  apply completed_cover (extra := R.more.length)
  · rw [slack_eq,List.sum_ofFn]
    rw [List.sum_ofFn] at extra
    exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [encode,rowCaps],?_⟩
    intro i h₁ h₂
    have hi : i < (classes K.matching).length := by simpa [rowCaps] using h₁
    let v : K.Class := ⟨i,hi⟩
    have f := List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
    have cf := column_complete f (k := actualCap K.numbered.unbranchMask (actualArcs K g z) v.val)
      (by simpa [rs] using cap v)
    simpa [rowCaps,encode,rs,v] using cf
  · exact matrices_arcs K fit rs R.producers
  · simpa [rowTerms,lengths,rs] using matrices_nonempty K rs R.producers
  · exact matrices_tightArcs K fit bound rs R.nodups R.producers R.sameGates

theorem roster_support {g z : Finite.Graph} (fit : Extends K.numbered g z) {qs : List Cut} (R : Roster K g z qs) (bound : S.excess ≤ 5) (good : clear K g z qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K g z) qs,
      (chronological K).Perm fam := by
  let rs := R.first ++ R.more
  refine ⟨PCov.physical K.matching (encode K rs),?_,?_⟩
  · unfold clear rowTerms rowCaps at good
    unfold allSupports
    simp only [good,Bool.false_eq_true,ite_false]
    exact List.mem_map.mpr ⟨_,roster_completed K fit R bound,rfl⟩
  · have pr := encodePhysical K rs R.producers
    have pg := R.sameGates.map (pairWord K)
    simp only [List.map_map] at pg
    exact ((List.reverse_perm _).trans pg.symm).trans pr.symm

theorem roster_exhibits {g z : Finite.Graph} (fit : Extends K.numbered g z) {cap : S.excess ≤ 5} {qs : List Cut} (R : Roster K g z qs) (identified : Identified (exactModel K fit cap) qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K g z) qs,
      (chronological K).Perm fam := by
  apply roster_support K fit R cap
  unfold clear rowTerms rowCaps
  rw [conflictsClear K fit identified,fullBudgetGuard K fit cap R]
  rfl
end PCov



namespace PCov
open SparseFoundation.Group4 BScr.Target POrd
def touched (m : Finite.Matching) (q : List CutCheck.Cut) := q.all fun c =>
  (List.range (classes m).length).any fun v => CutCheck.touches v c

def touchedSeeds (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) (a : Arcs) : Bool :=
  (certifiedSeeds m g z u a).all (touched m)

def replay (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) (a : Arcs) : Bool :=
  screen m g z u a && touchedSeeds m g z u a

def fastReplay (m : Finite.Matching) (g z : Finite.Graph) (u : Nat) (a : Arcs) : Bool :=
  (certifiedSeeds m g z u a).eraseDups.all fun q =>
    (allSupports m u a q).all families.contains && touched m q

theorem replay_fast {m : Finite.Matching} {g z : Finite.Graph} {u : Nat} {a : Arcs} (ok : fastReplay m g z u a = true) :
    replay m g z u a = true := by
  have each (q : List CutCheck.Cut) (hq : q ∈ certifiedSeeds m g z u a) :=
    List.all_eq_true.mp ok q (List.mem_eraseDups.mpr hq)
  simp only [Bool.and_eq_true] at each
  apply Bool.and_eq_true_iff.mpr
  exact ⟨List.all_eq_true.mpr (fun q hq => (each q hq).1),
    List.all_eq_true.mpr (fun q hq => (each q hq).2)⟩

def m0 : Finite.Matching := []
def g0 : Finite.Graph := [3520,256,960,704,1344,128,29,45,23,12,17,1]
def z0 : Finite.Graph := [574,3837,3131,3383,2735,3935,4002,3922,3816,3571,3054,2046]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass0 : (options m0 g0 z0 3642).all (fun a => fastReplay m0 g0 z0 3642 a) = true := by decide +kernel

private theorem good0 {a : Arcs} (h : a ∈ options m0 g0 z0 3642) : replay m0 g0 z0 3642 a = true :=
  replay_fast (List.all_eq_true.mp pass0 a h)

def m1 : Finite.Matching := []
def g1 : Finite.Graph := [3520,256,960,704,1344,128,29,45,23,12,17,1]
def z1 : Finite.Graph := [512,3776,3072,3328,2688,3904,34,18,40,51,46,62]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass1 : (options m1 g1 z1 3882).all (fun a => fastReplay m1 g1 z1 3882 a) = true := by decide +kernel

private theorem good1 {a : Arcs} (h : a ∈ options m1 g1 z1 3882) : replay m1 g1 z1 3882 a = true :=
  replay_fast (List.all_eq_true.mp pass1 a h)

def m2 : Finite.Matching := [(5,2)]
def g2 : Finite.Graph := [174,1729,1,449,448,577,58,27,24,34,2]
def z2 : Finite.Graph := [1873,256,1984,1536,1537,1408,5,36,39,29,61]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass2 : (options m2 g2 z2 1813).all (fun a => fastReplay m2 g2 z2 1813 a) = true := by decide +kernel

private theorem good2 {a : Arcs} (h : a ∈ options m2 g2 z2 1813) : replay m2 g2 z2 1813 a = true :=
  replay_fast (List.all_eq_true.mp pass2 a h)

def m3 : Finite.Matching := [(5,4)]
def g3 : Finite.Graph := [162,1473,256,960,704,321,58,27,46,24,2]
def z3 : Finite.Graph := [1885,512,1729,1025,1281,1664,5,36,17,39,61]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass3 : (options m3 g3 z3 1813).all (fun a => fastReplay m3 g3 z3 1813 a) = true := by decide +kernel

private theorem good3 {a : Arcs} (h : a ∈ options m3 g3 z3 1813) : replay m3 g3 z3 1813 a = true :=
  replay_fast (List.all_eq_true.mp pass3 a h)

def m4 : Finite.Matching := [(3,4)]
def g4 : Finite.Graph := [722,1473,256,960,321,128,27,43,30,9,2]
def z4 : Finite.Graph := [1325,512,1729,1025,1664,1857,36,20,33,54,61]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass4 : (options m4 g4 z4 1829).all (fun a => fastReplay m4 g4 z4 1829 a) = true := by decide +kernel

private theorem good4 {a : Arcs} (h : a ∈ options m4 g4 z4 1829) : replay m4 g4 z4 1829 a = true :=
  replay_fast (List.all_eq_true.mp pass4 a h)

def m5 : Finite.Matching := [(3,4),(5,2)]
def g5 : Finite.Graph := [484,188,707,2,450,67,53,23,17,4]
def z5 : Finite.Graph := [539,835,256,961,513,896,10,40,46,59]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass5 : (options m5 g5 z5 779).all (fun a => fastReplay m5 g5 z5 779 a) = true := by decide +kernel

private theorem good5 {a : Arcs} (h : a ∈ options m5 g5 z5 779) : replay m5 g5 z5 779 a = true :=
  replay_fast (List.all_eq_true.mp pass5 a h)

def m6 : Finite.Matching := [(2,4),(4,1)]
def g6 : Finite.Graph := [454,245,707,128,322,2,23,15,17,4]
def z6 : Finite.Graph := [569,778,312,887,685,989,936,880,750,507]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass6 : (options m6 g6 z6 316).all (fun a => fastReplay m6 g6 z6 316 a) = true := by decide +kernel

private theorem good6 {a : Arcs} (h : a ∈ options m6 g6 z6 316) : replay m6 g6 z6 316 a = true :=
  replay_fast (List.all_eq_true.mp pass6 a h)

def m7 : Finite.Matching := [(2,4),(4,1)]
def g7 : Finite.Graph := [454,245,707,128,322,2,151,335,145,4]
def z7 : Finite.Graph := [569,778,312,887,685,989,808,560,622,507]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass7 : (options m7 g7 z7 316).all (fun a => fastReplay m7 g7 z7 316 a) = true := by decide +kernel

private theorem good7 {a : Arcs} (h : a ∈ options m7 g7 z7 316) : replay m7 g7 z7 316 a = true :=
  replay_fast (List.all_eq_true.mp pass7 a h)

def m8 : Finite.Matching := [(2,5)]
def g8 : Finite.Graph := [962,1473,256,704,1344,128,27,299,151,9,18]
def z8 : Finite.Graph := [1085,572,1787,1335,687,1887,1956,1620,1640,1526,1005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass8 : (options m8 g8 z8 1596).all (fun a => fastReplay m8 g8 z8 1596 a) = true := by decide +kernel

private theorem good8 {a : Arcs} (h : a ∈ options m8 g8 z8 1596) : replay m8 g8 z8 1596 a = true :=
  replay_fast (List.all_eq_true.mp pass8 a h)

def m9 : Finite.Matching := [(2,5)]
def g9 : Finite.Graph := [962,1477,258,704,1344,128,27,299,151,9,18]
def z9 : Finite.Graph := [1085,568,1785,1335,687,1887,1956,1620,1640,1526,1005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass9 : (options m9 g9 z9 1596).all (fun a => fastReplay m9 g9 z9 1596 a) = true := by decide +kernel

private theorem good9 {a : Arcs} (h : a ∈ options m9 g9 z9 1596) : replay m9 g9 z9 1596 a = true :=
  replay_fast (List.all_eq_true.mp pass9 a h)

def m10 : Finite.Matching := [(1,1)]
def g10 : Finite.Graph := [174,1733,451,321,704,1,30,23,12,18,2]
def z10 : Finite.Graph := [1873,312,1592,1718,1327,2014,1953,1896,1779,1517,1021]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass10 : (options m10 g10 z10 1848).all (fun a => fastReplay m10 g10 z10 1848 a) = true := by decide +kernel

private theorem good10 {a : Arcs} (h : a ∈ options m10 g10 z10 1848) : replay m10 g10 z10 1848 a = true :=
  replay_fast (List.all_eq_true.mp pass10 a h)

def m11 : Finite.Matching := [(1,1)]
def g11 : Finite.Graph := [174,1733,451,321,704,1,30,1047,12,18,130]
def z11 : Finite.Graph := [1873,312,1592,1718,1327,2014,1953,872,1779,1517,893]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass11 : (options m11 g11 z11 1848).all (fun a => fastReplay m11 g11 z11 1848 a) = true := by decide +kernel

private theorem good11 {a : Arcs} (h : a ∈ options m11 g11 z11 1848) : replay m11 g11 z11 1848 a = true :=
  replay_fast (List.all_eq_true.mp pass11 a h)

def m12 : Finite.Matching := [(1,1)]
def g12 : Finite.Graph := [174,1733,483,321,704,5,30,23,12,18,2]
def z12 : Finite.Graph := [1873,312,1560,1718,1327,2010,1953,1896,1779,1517,1021]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass12 : (options m12 g12 z12 1848).all (fun a => fastReplay m12 g12 z12 1848 a) = true := by decide +kernel

private theorem good12 {a : Arcs} (h : a ∈ options m12 g12 z12 1848) : replay m12 g12 z12 1848 a = true :=
  replay_fast (List.all_eq_true.mp pass12 a h)

def m13 : Finite.Matching := [(1,1)]
def g13 : Finite.Graph := [174,1733,483,321,704,5,30,1047,12,18,130]
def z13 : Finite.Graph := [1873,312,1560,1718,1327,2010,1953,872,1779,1517,893]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass13 : (options m13 g13 z13 1848).all (fun a => fastReplay m13 g13 z13 1848 a) = true := by decide +kernel

private theorem good13 {a : Arcs} (h : a ∈ options m13 g13 z13 1848) : replay m13 g13 z13 1848 a = true :=
  replay_fast (List.all_eq_true.mp pass13 a h)

def m14 : Finite.Matching := [(1,1),(5,2)]
def g14 : Finite.Graph := [30,45,843,199,193,322,60,24,36,4]
def z14 : Finite.Graph := [993,978,176,816,814,669,899,871,731,507]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass14 : (options m14 g14 z14 944).all (fun a => fastReplay m14 g14 z14 944 a) = true := by decide +kernel

private theorem good14 {a : Arcs} (h : a ∈ options m14 g14 z14 944) : replay m14 g14 z14 944 a = true :=
  replay_fast (List.all_eq_true.mp pass14 a h)

def m15 : Finite.Matching := [(1,5)]
def g15 : Finite.Graph := [258,1477,962,704,1344,128,30,302,151,12,18]
def z15 : Finite.Graph := [1789,568,1081,1335,687,1887,1953,1617,1640,1523,1005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass15 : (options m15 g15 z15 1593).all (fun a => fastReplay m15 g15 z15 1593 a) = true := by decide +kernel

private theorem good15 {a : Arcs} (h : a ∈ options m15 g15 z15 1593) : replay m15 g15 z15 1593 a = true :=
  replay_fast (List.all_eq_true.mp pass15 a h)

def m16 : Finite.Matching := [(1,5)]
def g16 : Finite.Graph := [258,1477,994,704,1344,132,30,302,151,12,18]
def z16 : Finite.Graph := [1789,568,1049,1335,687,1883,1953,1617,1640,1523,1005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass16 : (options m16 g16 z16 1593).all (fun a => fastReplay m16 g16 z16 1593 a) = true := by decide +kernel

private theorem good16 {a : Arcs} (h : a ∈ options m16 g16 z16 1593) : replay m16 g16 z16 1593 a = true :=
  replay_fast (List.all_eq_true.mp pass16 a h)

private theorem enumerated : residualLeaves = [(m0,3642,g0,z0),(m1,3882,g1,z1),(m2,1813,g2,z2),(m3,1813,g3,z3),(m4,1829,g4,z4),(m5,779,g5,z5),(m6,316,g6,z6),(m7,316,g7,z7),(m8,1596,g8,z8),(m9,1596,g9,z9),(m10,1848,g10,z10),(m11,1848,g11,z11),(m12,1848,g12,z12),(m13,1848,g13,z13),(m14,944,g14,z14),(m15,1593,g15,z15),(m16,1593,g16,z16)] := by decide +kernel

theorem replay_all {m : Finite.Matching} {u : Nat} {g z : Finite.Graph} (hc : (m,u,g,z) ∈ residualLeaves)
    {a : Arcs} (opt : a ∈ options m g z u) : replay m g z u a = true := by
  rw [enumerated] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact good0 opt
  · exact good1 opt
  · exact good2 opt
  · exact good3 opt
  · exact good4 opt
  · exact good5 opt
  · exact good6 opt
  · exact good7 opt
  · exact good8 opt
  · exact good9 opt
  · exact good10 opt
  · exact good11 opt
  · exact good12 opt
  · exact good13 opt
  · exact good14 opt
  · exact good15 opt
  · exact good16 opt

theorem screen_all {m : Finite.Matching} {u : Nat} {g z : Finite.Graph} (hc : (m,u,g,z) ∈ residualLeaves)
    {a : Arcs} (opt : a ∈ options m g z u) : screen m g z u a = true := by
  have eq := replay_all hc opt
  simp only [replay,Bool.and_eq_true] at eq; exact eq.1

theorem seed_has_vertex {m : Finite.Matching} {u : Nat} {g z : Finite.Graph} (hc : (m,u,g,z) ∈ residualLeaves)
    {a : Arcs} (opt : a ∈ options m g z u) {qs : List CutCheck.Cut} (seed : qs ∈ certifiedSeeds m g z u a)
    {c : CutCheck.Cut} (seen : c ∈ qs) : ∃ v < (classes m).length, CutCheck.touches v c = true := by
  have eq := replay_all hc opt
  simp only [replay,Bool.and_eq_true] at eq
  have ok := List.all_eq_true.mp (List.all_eq_true.mp eq.2 qs seed) c seen
  obtain ⟨v,inRange,on⟩ := List.any_eq_true.mp ok
  exact ⟨v,List.mem_range.mp inRange,on⟩

theorem residual_classified : ResidualClassified := by
  intro N D S K g z cap residual fit
  have hbr : ∀ w : Fin N, 2 ≤ D.outdeg w → ∃ i : Fin 12, w = D.endWire (K.wire i) := by
    intro w hw
    have sat := (Endp.excessSaturated S (exits K) ((exits_card K cap) ▸ cap) (fun _ h => allExits K h)).2
    have hmem : w ∈ exits K := by
      by_contra hnot
      have hle := sat w hnot
      omega
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨K.classRaw v, rfl⟩
  let arcs := actualArcs K g z
  have opt := actual_option K fit
  obtain ⟨qs,seed,ids⟩ := physicalSeed K fit cap
  obtain ⟨R⟩ := roster K fit ids (fun c mc => by
    obtain ⟨v,bound,yes⟩ := seed_has_vertex residual opt seed mc
    exact ⟨⟨v,bound⟩,yes⟩)
  obtain ⟨fam,among,chron⟩ := roster_exhibits K fit R ids
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (screen_all residual opt) qs seed) fam among
  exact ⟨hbr, fam, List.contains_iff_mem.mp tested, chron⟩
end PCov

end PEqualNP.Outside.V_meta_124141__k17

namespace PEqualNP.Outside.V_meta_124141__k17

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [18, 22]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.and, [17, 23]⟩,
    ⟨.and, [14, 20]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 27]⟩], 28⟩, ?_, by decide, by decide, by decide +kernel⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124141__k17

theorem PEqualNP.Outside.V_meta_124141__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C →
  17 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124141__k17.upper, fun _ mono _ rep => PEqualNP.Outside.V_meta_124141__k17.BScr.Target.lower PEqualNP.Outside.V_meta_124141__k17.PCov.residual_classified mono rep⟩
