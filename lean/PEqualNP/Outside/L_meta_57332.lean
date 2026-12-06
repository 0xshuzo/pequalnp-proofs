import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57332
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step]; omega

theorem fold_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [step]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def Good (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

def Has {X : Type} (L : List (X → Bool)) (gs : List Gate) (f : X → Bool) : Prop :=
  ∃ j < L.length + gs.length, ∀ x, (gs.foldl step (L.map (fun g => g x))).getD j false = f x

def Reach {X : Type} (L : List (X → Bool)) (s : ℕ) (P : (X → Bool) → Prop) : Prop :=
  ∃ gs : List Gate, Good L.length gs ∧ gs.length = s ∧ ∀ f, P f → Has L gs f

theorem reach_zero {X : Type} (L : List (X → Bool)) : Reach L 0 (fun f => f ∈ L) := by
  refine ⟨[], ⟨by simp, by simp⟩, rfl, ?_⟩
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨j, by simpa using hj, fun x => ?_⟩
  simp [List.getD_eq_getElem?_getD, hj]

theorem reach_weaken {X : Type} {L : List (X → Bool)} {s : ℕ} {P Q : (X → Bool) → Prop}
    (h : Reach L s P) (hq : ∀ f, Q f → P f) : Reach L s Q := by
  obtain ⟨gs, g1, g2, g3⟩ := h
  exact ⟨gs, g1, g2, fun f hf => g3 f (hq f hf)⟩

theorem reach_le {X : Type} {L : List (X → Bool)} {s t : ℕ} {P : (X → Bool) → Prop}
    (h : Reach L s P) (hst : s = t) : Reach L t P := hst ▸ h

theorem reach_gate {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (h : Reach L s P) (f g : X → Bool) (hf : P f) (hg : P g) :
    Reach L (s+1) (fun u => P u ∨ u = fun x => op.eval [f x, g x]) := by
  obtain ⟨gs, ⟨gm, gr⟩, glen, gh⟩ := h
  obtain ⟨jf, hjf, ef⟩ := gh f hf
  obtain ⟨jg, hjg, eg⟩ := gh g hg
  refine ⟨gs ++ [⟨op, [jf, jg]⟩], ⟨?_, ?_⟩, by simp [glen], ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h' | h'
    · exact gm g' h'
    · simp only [List.mem_singleton] at h'
      subst h'
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with hl | hl
    · have : (gs ++ [(⟨op, [jf, jg]⟩ : Gate)]).getD j (⟨GateOp.or, []⟩ : Gate) = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      rw [this] at hi
      exact gr j hl i hi
    · have hj' : j = gs.length := by omega
      subst hj'
      have : (gs ++ [(⟨op, [jf, jg]⟩ : Gate)]).getD gs.length (⟨GateOp.or, []⟩ : Gate) = ⟨op, [jf, jg]⟩ := by
        simp
      rw [this] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · have keep : ∀ u, Has L gs u → Has L (gs ++ [⟨op, [jf, jg]⟩]) u := by
      rintro u ⟨j, hj, e⟩
      refine ⟨j, by simp; omega, fun x => ?_⟩
      rw [List.foldl_append, fold_prefix _ _ _ (by rw [fold_length]; simpa using hj)]
      exact e x
    rintro u (hu | rfl)
    · exact keep u (gh u hu)
    · refine ⟨L.length + gs.length, by simp, fun x => ?_⟩
      have hlen : (gs.foldl step (L.map (fun g => g x))).length = L.length + gs.length := by
        rw [fold_length]; simp
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step]
      rw [← hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
      have a1 := ef x
      have a2 := eg x
      simp only [List.getD_eq_getElem?_getD] at a1 a2
      rw [a1, a2]

theorem ev_and (p q : Bool) : GateOp.eval GateOp.and [p, q] = (p && q) := by
  cases p <;> cases q <;> rfl
theorem ev_or (p q : Bool) : GateOp.eval GateOp.or [p, q] = (p || q) := by
  cases p <;> cases q <;> rfl

theorem has_input {X : Type} {L : List (X → Bool)} (gs : List Gate) {f : X → Bool} (hf : f ∈ L) :
    Has L gs f := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨j, by omega, fun x => ?_⟩
  rw [fold_prefix _ _ _ (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem reach_addL {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (h : Reach L s P) : Reach L s (fun u => P u ∨ u ∈ L) := by
  obtain ⟨gs, g1, g2, g3⟩ := h
  exact ⟨gs, g1, g2, fun f hf => hf.elim (g3 f) (has_input gs)⟩

inductive Gen {X : Type} (L : List (X → Bool)) : (X → Bool) → Prop
  | base (f : X → Bool) : f ∈ L → Gen L f
  | and (f g : X → Bool) : Gen L f → Gen L g → Gen L (fun x => GateOp.and.eval [f x, g x])
  | or (f g : X → Bool) : Gen L f → Gen L g → Gen L (fun x => GateOp.or.eval [f x, g x])

theorem reach_gen {X : Type} {L : List (X → Bool)} {f : X → Bool} (hf : Gen L f) :
    ∀ {s : ℕ} {P : (X → Bool) → Prop}, Reach L s P → ∃ t, Reach L t (fun u => P u ∨ u = f) := by
  induction hf with
  | base f hf =>
    intro s P h
    exact ⟨s, reach_weaken (reach_addL h) (fun u hu => hu.elim Or.inl (fun e => Or.inr (e ▸ hf)))⟩
  | and f g _ _ ihf ihg =>
    intro s P h
    obtain ⟨t1, h1⟩ := ihf h
    obtain ⟨t2, h2⟩ := ihg h1
    have h3 := reach_gate GateOp.and (Or.inl rfl) h2 f g (Or.inl (Or.inr rfl)) (Or.inr rfl)
    exact ⟨t2+1, reach_weaken h3 (fun u hu => hu.elim (fun e => Or.inl (Or.inl (Or.inl e)))
      (fun e => Or.inr e))⟩
  | or f g _ _ ihf ihg =>
    intro s P h
    obtain ⟨t1, h1⟩ := ihf h
    obtain ⟨t2, h2⟩ := ihg h1
    have h3 := reach_gate GateOp.or (Or.inr rfl) h2 f g (Or.inl (Or.inr rfl)) (Or.inr rfl)
    exact ⟨t2+1, reach_weaken h3 (fun u hu => hu.elim (fun e => Or.inl (Or.inl (Or.inl e)))
      (fun e => Or.inr e))⟩

theorem reach_list {X : Type} {L : List (X → Bool)} (l : List (X → Bool)) (hl : ∀ g ∈ l, Gen L g) :
    ∃ s, Reach L s (fun u => u ∈ l) := by
  induction l with
  | nil => exact ⟨0, reach_weaken (reach_zero L) (fun u hu => by simp at hu)⟩
  | cons g l ih =>
    obtain ⟨s, h⟩ := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨t, h'⟩ := reach_gen (hl g List.mem_cons_self) h
    refine ⟨t, reach_weaken h' (fun u hu => ?_)⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inr rfl
    · exact Or.inl hu

theorem sel {X : Type} {L : List (X → Bool)} (htrue : (fun _ => true) ∈ L) (a : X) (T : Finset X) :
    (∀ b ∈ T, ∃ g ∈ L, g a = true ∧ g b = false) →
      ∃ g, Gen L g ∧ g a = true ∧ ∀ b ∈ T, g b = false := by
  classical
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨_, Gen.base _ htrue, rfl, by simp⟩
  | insert b T hb ih =>
    intro h
    obtain ⟨g, hg, ga, gT⟩ := ih (fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))
    obtain ⟨g', hg', ga', gb'⟩ := h b (Finset.mem_insert_self _ _)
    refine ⟨_, Gen.and g g' hg (Gen.base _ hg'), by simp [ev_and, ga, ga'], ?_⟩
    intro b'' hb''
    rcases Finset.mem_insert.mp hb'' with rfl | hb''
    · simp [ev_and, gb']
    · simp [ev_and, gT b'' hb'']

theorem uni {X : Type} {L : List (X → Bool)} (hfalse : (fun _ => false) ∈ L) (A : Finset X)
    (ind : ∀ a ∈ A, ∃ g, Gen L g ∧ g a = true ∧ ∀ b ∈ A, b ≠ a → g b = false) (U : Finset X) :
    U ⊆ A → ∃ g, Gen L g ∧ ∀ x ∈ A, (g x = true ↔ x ∈ U) := by
  classical
  induction U using Finset.induction_on with
  | empty => intro _; exact ⟨_, Gen.base _ hfalse, by simp⟩
  | insert a U ha ih =>
    intro hsub
    obtain ⟨g, hg, hgU⟩ := ih (fun z hz => hsub (Finset.mem_insert_of_mem hz))
    obtain ⟨g', hg', ga, gb⟩ := ind a (hsub (Finset.mem_insert_self _ _))
    refine ⟨_, Gen.or g g' hg hg', fun x hx => ?_⟩
    rw [ev_or, Bool.or_eq_true, hgU x hx, Finset.mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp [ga]
    · simp [hxa, gb x hx hxa]

theorem dnf {X : Type} {L : List (X → Bool)} (htrue : (fun _ => true) ∈ L)
    (hfalse : (fun _ => false) ∈ L) (A : Finset X)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ g ∈ L, g a = true ∧ g b = false) (f : X → Bool) :
    ∃ g, Gen L g ∧ ∀ x ∈ A, g x = f x := by
  classical
  have ind : ∀ a ∈ A, ∃ g, Gen L g ∧ g a = true ∧ ∀ b ∈ A, b ≠ a → g b = false := by
    intro a ha
    obtain ⟨g, hg, ga, gb⟩ := sel htrue a (A.erase a) (fun b hb =>
      hsep a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm)
    exact ⟨g, hg, ga, fun b hb hba => gb b (Finset.mem_erase.mpr ⟨hba, hb⟩)⟩
  obtain ⟨g, hg, hgU⟩ := uni hfalse A ind (A.filter (fun x => f x = true)) (Finset.filter_subset _ _)
  refine ⟨g, hg, fun x hx => ?_⟩
  rw [Bool.eq_iff_iff, hgU x hx, Finset.mem_filter]
  simp [hx]

theorem build {X : Type} {L : List (X → Bool)} (htrue : (fun _ => true) ∈ L)
    (hfalse : (fun _ => false) ∈ L) (A : Finset X)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ g ∈ L, g a = true ∧ g b = false) (N : Finset (X → Bool)) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      ∀ f ∈ N, ∃ j < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  choose rep hrep1 hrep2 using dnf htrue hfalse A hsep
  obtain ⟨s, gs, hgood, -, hhas⟩ := reach_list (N.toList.map rep)
    (fun g hg => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hg
      exact hrep1 f)
  refine ⟨⟨gs, 0⟩, hgood.1, hgood.2, ?_, ?_⟩
  · have : 0 < L.length := List.length_pos_of_mem htrue
    show 0 < L.length + gs.length
    omega
  · intro f hf
    obtain ⟨j, hj, e⟩ := hhas (rep f) (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩)
    refine ⟨j, hj, fun x hx => ?_⟩
    rw [← hrep2 f x hx]
    exact e x

theorem cells {X : Type} {L : List (X → Bool)} (T : Finset (X → Bool))
    (hT : ∀ f ∈ T, ∃ g1 ∈ L, ∃ g2 ∈ L, f = fun x => GateOp.and.eval [g1 x, g2 x]) :
    Reach L T.card (fun u => u ∈ T ∨ u ∈ L) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact reach_weaken (reach_zero L) (fun u hu => hu.elim (by simp) id)
  | insert f T hf ih =>
    have IH := ih (fun f' hf' => hT f' (Finset.mem_insert_of_mem hf'))
    obtain ⟨g1, h1, g2, h2, rfl⟩ := hT _ (Finset.mem_insert_self _ _)
    have h := reach_gate GateOp.and (Or.inl rfl) IH g1 g2 (Or.inr h1) (Or.inr h2)
    rw [Finset.card_insert_of_notMem hf]
    refine reach_weaken h (fun u hu => ?_)
    rcases hu with hu | hu
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inr rfl
      · exact Or.inl (Or.inl hu)
    · exact Or.inl (Or.inr hu)

theorem drop {X : Type} {L : List (X → Bool)} (htrue : (fun _ => true) ∈ L) (A : Finset X)
    (T : Finset (X → Bool))
    (hT : ∀ f ∈ T, ∃ g1 ∈ L, ∃ g2 ∈ L, f = fun x => GateOp.and.eval [g1 x, g2 x])
    (f g : X → Bool) (hf : f ∈ T) (hg : (g ∈ T ∧ g ≠ f) ∨ g ∈ L) (hA : ∀ x ∈ A, g x = f x) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      C.size + 1 ≤ T.card ∧ ∀ h, (h ∈ T ∨ h ∈ L) →
        ∃ j < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = h x := by
  classical
  obtain ⟨gs, hgood, hlen, hhas⟩ := cells (L := L) (T.erase f)
    (fun f' hf' => hT f' (Finset.mem_of_mem_erase hf'))
  refine ⟨⟨gs, 0⟩, hgood.1, hgood.2, ?_, ?_, ?_⟩
  · have : 0 < L.length := List.length_pos_of_mem htrue
    show 0 < L.length + gs.length
    omega
  · show gs.length + 1 ≤ T.card
    rw [hlen, Finset.card_erase_of_mem hf]
    have := Finset.card_pos.mpr ⟨f, hf⟩
    omega
  · intro h hh
    by_cases hhf : h = f
    · subst hhf
      have hg' : g ∈ T.erase h ∨ g ∈ L := by
        rcases hg with ⟨hg1, hg2⟩ | hg
        · exact Or.inl (Finset.mem_erase.mpr ⟨hg2, hg1⟩)
        · exact Or.inr hg
      obtain ⟨j, hj, e⟩ := hhas g hg'
      exact ⟨j, hj, fun x hx => (e x).trans (hA x hx)⟩
    · have hh' : h ∈ T.erase f ∨ h ∈ L := by
        rcases hh with hh | hh
        · exact Or.inl (Finset.mem_erase.mpr ⟨hhf, hh⟩)
        · exact Or.inr hh
      obtain ⟨j, hj, e⟩ := hhas h hh'
      exact ⟨j, hj, fun x _ => e x⟩

theorem fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hl : a.length = b.length)
    (h : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl step a).getD i false = true → (gs.foldl step b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · have hev : g.op.eval (g.inputs.map fun i => a.getD i false) = true →
          g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
        rcases hg g (List.mem_cons_self) with ho | ho <;> rw [ho] <;>
          simp only [GateOp.eval, List.all_eq_true, List.any_eq_true, List.mem_map, id_eq] <;>
          intro hh
        · rintro _ ⟨i, hi, rfl⟩
          exact h i (hh _ ⟨i, hi, rfl⟩)
        · obtain ⟨_, ⟨i, hi, rfl⟩, hv⟩ := hh
          exact ⟨_, ⟨i, hi, rfl⟩, h i hv⟩
      intro i hi
      simp only [step, List.getD_eq_getElem?_getD] at hi ⊢
      rcases Nat.lt_or_ge i a.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (hl ▸ hlt)]
        have := h i
        simp only [List.getD_eq_getElem?_getD] at this
        exact this hi
      · rw [List.getElem?_append_right hge] at hi
        rw [List.getElem?_append_right (hl ▸ hge), ← hl]
        rcases Nat.eq_or_lt_of_le hge with he | hlt2
        · subst he
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi ⊢
          exact hev hi
        · have : 0 < i - a.length := by omega
          obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi
          simp at hi

theorem no_pair {X : Type} (A : Finset X) (L : List (X → Bool)) (C : Circuit)
    (hC : Monotone2 C) (x y : X) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : ∀ g ∈ L, g x = true → g y = true) (f : X → Bool) (hfx : f x = true) (hfy : f y = false)
    (j : ℕ) (hj : ∀ z ∈ A, (C.wires (L.map (fun g => g z))).getD j false = f z) : False := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hC g hg).1
    simpa using this
  have key := fold_mono C.gates hg (L.map (fun g => g x)) (L.map (fun g => g y)) (by simp) (by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hi ⊢
    rcases hgi : L[i]? with _ | g
    · rw [hgi] at hi; simp at hi
    · rw [hgi] at hi
      simp only [Option.map_some, Option.getD_some] at hi ⊢
      exact hxy g (List.mem_of_getElem? hgi) hi) j
  have e1 := hj x hx
  have e2 := hj y hy
  have := key (by rw [← e1] at hfx; exact hfx)
  change (C.wires _).getD j false = true at this
  rw [e2, hfy] at this
  exact absurd this (by simp)

theorem fwd {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (a b : X → Bool) (kb : Bool) (h : Reach L s P)
    (hna : P (fun x => !a x)) (ha : P a) (hsm : P (fun x => a x == b x))
    (hdf : P (fun x => !(a x == b x))) (hnb : kb = true → P (fun x => !b x)) :
    Reach L (s + (4 - kb.toNat)) (fun u => P u ∨ u = (fun x => !b x) ∨
      u = (fun x => !a x && !b x) ∨ u = (fun x => a x && !b x) ∨ u = (fun x => !a x && b x)) := by
  have h1 := reach_gate GateOp.and (Or.inl rfl) h _ _ hna hsm
  have h2 := reach_gate GateOp.and (Or.inl rfl) h1 _ _ (Or.inl ha) (Or.inl hdf)
  have h3 := reach_gate GateOp.and (Or.inl rfl) h2 _ _ (Or.inl (Or.inl hna)) (Or.inl (Or.inl hdf))
  have e1 : (fun x => GateOp.and.eval [!a x, a x == b x]) = (fun x => !a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e2 : (fun x => GateOp.and.eval [a x, !(a x == b x)]) = (fun x => a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e3 : (fun x => GateOp.and.eval [!a x, !(a x == b x)]) = (fun x => !a x && b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  cases kb with
  | true =>
    refine reach_weaken (reach_le h3 (by simp)) ?_
    rintro u (hu | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inl (Or.inl (hnb rfl)))
    · exact Or.inl (Or.inl (Or.inr e1.symm))
    · exact Or.inl (Or.inr e2.symm)
    · exact Or.inr e3.symm
  | false =>
    have h4 := reach_gate GateOp.or (Or.inr rfl) h3 _ _ (Or.inl (Or.inl (Or.inr rfl)))
      (Or.inl (Or.inr rfl))
    have e4 : (fun x => GateOp.or.eval [GateOp.and.eval [!a x, a x == b x],
        GateOp.and.eval [a x, !(a x == b x)]]) = (fun x => !b x) := by
      funext x; rw [ev_and, ev_and, ev_or]; cases a x <;> cases b x <;> rfl
    refine reach_weaken (reach_le h4 (by simp)) ?_
    rintro u (hu | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hu)))
    · exact Or.inr e4.symm
    · exact Or.inl (Or.inl (Or.inl (Or.inr e1.symm)))
    · exact Or.inl (Or.inl (Or.inr e2.symm))
    · exact Or.inl (Or.inr e3.symm)

theorem bwd {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (a b : X → Bool) (h : Reach L s P)
    (hnb : P (fun x => !b x)) (hb : P b) (hsm : P (fun x => a x == b x))
    (hdf : P (fun x => !(a x == b x))) :
    Reach L (s + 4) (fun u => P u ∨ u = (fun x => !a x) ∨
      u = (fun x => !a x && !b x) ∨ u = (fun x => a x && !b x) ∨ u = (fun x => !a x && b x)) := by
  have h1 := reach_gate GateOp.and (Or.inl rfl) h _ _ hnb hsm
  have h2 := reach_gate GateOp.and (Or.inl rfl) h1 _ _ (Or.inl hnb) (Or.inl hdf)
  have h3 := reach_gate GateOp.and (Or.inl rfl) h2 _ _ (Or.inl (Or.inl hb)) (Or.inl (Or.inl hdf))
  have h4 := reach_gate GateOp.or (Or.inr rfl) h3 _ _ (Or.inl (Or.inl (Or.inr rfl)))
      (Or.inr rfl)
  have e1 : (fun x => GateOp.and.eval [!b x, a x == b x]) = (fun x => !a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e2 : (fun x => GateOp.and.eval [!b x, !(a x == b x)]) = (fun x => a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e3 : (fun x => GateOp.and.eval [b x, !(a x == b x)]) = (fun x => !a x && b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e4 : (fun x => GateOp.or.eval [GateOp.and.eval [!b x, a x == b x],
      GateOp.and.eval [b x, !(a x == b x)]]) = (fun x => !a x) := by
    funext x; rw [ev_and, ev_and, ev_or]; cases a x <;> cases b x <;> rfl
  refine reach_weaken (reach_le h4 (by simp)) ?_
  rintro u (hu | rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hu)))
  · exact Or.inr e4.symm
  · exact Or.inl (Or.inl (Or.inl (Or.inr e1.symm)))
  · exact Or.inl (Or.inl (Or.inr e2.symm))
  · exact Or.inl (Or.inr e3.symm)

theorem beq_any (inst : DecidableEq Bool) (a b : Bool) :
    @BEq.beq Bool (@instBEqOfDecidableEq Bool inst) a b =
      @BEq.beq Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) a b := by
  cases a <;> cases b <;> simp [BEq.beq]

def pat (t : Fin 3) (a b : Bool) : Bool :=
  if t = 0 then (!a && !b) else if t = 1 then (a && !b) else (!a && b)

def negv {s : ℕ} (v : Fin s) (x : Finset (Fin s)) : Bool := !(decide (v ∈ x))
def bitv {s : ℕ} (v : Fin s) (x : Finset (Fin s)) : Bool := decide (v ∈ x)
def patf {s : ℕ} (t : Fin 3) (e : Fin s × Fin s) (x : Finset (Fin s)) : Bool :=
  pat t (decide (e.1 ∈ x)) (decide (e.2 ∈ x))
def samef {s : ℕ} (e : Fin s × Fin s) (x : Finset (Fin s)) : Bool := decide (e.1 ∈ x ↔ e.2 ∈ x)
def difff {s : ℕ} (e : Fin s × Fin s) (x : Finset (Fin s)) : Bool := !decide (e.1 ∈ x ↔ e.2 ∈ x)

abbrev Item (s : ℕ) (G : Finset (Fin s × Fin s)) := Fin s ⊕ (G × Fin 3)

def val {s : ℕ} {G : Finset (Fin s × Fin s)} : Item s G → Finset (Fin s) → Bool
  | Sum.inl v => negv v
  | Sum.inr (e, t) => patf t e.1

def RawF {s : ℕ} (G : Finset (Fin s × Fin s)) (g : Finset (Fin s) → Bool) : Prop :=
  g = (fun _ => false) ∨ g = (fun _ => true) ∨ (∃ i, g = bitv i) ∨ (∃ e ∈ G, g = samef e) ∨
    ∃ e ∈ G, g = difff e

noncomputable def LS (s : Nat) (G : Finset (Fin s × Fin s)) (S : Finset (Fin s)) : List (Finset (Fin s) → Bool) :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    let same := fun (e : Fin s × Fin s) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
      G.image same ∪ G.image (fun e x => !(same e x))
    (raw ∪ S.image neg).toList

def KeepsAt (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s)))
    (S : Finset (Fin s)) (p : ℕ) : Prop :=
  (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (LS s G S).length C ∧
    C.output < (LS s G S).length + C.size ∧ C.size ≤ p ∧ ∀ k : Item s G,
      ∃ j < (LS s G S).length + C.size, ∀ x ∈ A,
        (C.wires ((LS s G S).map (fun g => g x))).getD j false = val k x) ↔
  S.Nonempty ∧ s + 3 * G.card - S.card ≤ p

def Keeps (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))) : Prop :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    let same := fun (e : Fin s × Fin s) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
      G.image same ∪ G.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ G.image (fun e x => neg e.1 x && neg e.2 x) ∪
      G.image (fun e x => bit e.1 x && neg e.2 x) ∪ G.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧ C.output < L.length+C.size ∧
        C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      S.Nonempty ∧ s+3*G.card-S.card ≤ p

theorem dec_cl {p : Prop} (i1 i2 : Decidable p) : @decide p i1 = @decide p i2 := by
  cases i1 <;> cases i2 <;> simp_all

theorem memLS {s : ℕ} {G : Finset (Fin s × Fin s)} {S : Finset (Fin s)} (g : Finset (Fin s) → Bool) :
    g ∈ LS s G S ↔ RawF G g ∨ ∃ i ∈ S, g = negv i := by
  unfold LS RawF
  simp only [Finset.mem_toList, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  have hb : ∀ i : Fin s, (fun x : Finset (Fin s) => @decide (i ∈ x) (Classical.propDecidable _)) = bitv i := by
    intro i; funext x; unfold bitv; exact dec_cl _ _
  have hn : ∀ i : Fin s, (fun x : Finset (Fin s) => !(@decide (i ∈ x) (Classical.propDecidable _))) = negv i := by
    intro i; funext x; unfold negv; rw [dec_cl (Classical.propDecidable _)]
  have hs : ∀ e : Fin s × Fin s, (fun x : Finset (Fin s) =>
      @BEq.beq Bool (@instBEqOfDecidableEq Bool (fun a b => Classical.propDecidable (a = b)))
        (@decide (e.1 ∈ x) (Classical.propDecidable _)) (@decide (e.2 ∈ x) (Classical.propDecidable _))) = samef e := by
    intro e; funext x; unfold samef; rw [beq_any]
    rw [dec_cl (Classical.propDecidable _) (Finset.decidableMem _ _), dec_cl (Classical.propDecidable (e.2 ∈ x)) (Finset.decidableMem _ _)]
    by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [h1, h2]
  have hd : ∀ e : Fin s × Fin s, (fun x : Finset (Fin s) => !
      @BEq.beq Bool (@instBEqOfDecidableEq Bool (fun a b => Classical.propDecidable (a = b)))
        (@decide (e.1 ∈ x) (Classical.propDecidable _)) (@decide (e.2 ∈ x) (Classical.propDecidable _))) = difff e := by
    intro e; funext x; have := congrFun (hs e) x; unfold difff; rw [this]; rfl
  simp only [hb, hn, hs, hd]
  constructor <;> intro h <;> aesop

noncomputable def needSet (s : Nat) (G : Finset (Fin s × Fin s)) : Finset (Finset (Fin s) → Bool) :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    Finset.univ.image neg ∪ G.image (fun e x => neg e.1 x && neg e.2 x) ∪
      G.image (fun e x => bit e.1 x && neg e.2 x) ∪ G.image (fun e x => neg e.1 x && bit e.2 x)

def KeepsN (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))) : Prop :=
  ∀ (S : Finset (Fin s)) (p : ℕ),
  (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (LS s G S).length C ∧
    C.output < (LS s G S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needSet s G,
      ∃ j < (LS s G S).length + C.size, ∀ x ∈ A,
        (C.wires ((LS s G S).map (fun g => g x))).getD j false = f x) ↔
  S.Nonempty ∧ s + 3 * G.card - S.card ≤ p

theorem keeps_eq {s : ℕ} {G : Finset (Fin s × Fin s)} {A : Finset (Finset (Fin s))} :
    Keeps s G A ↔ KeepsN s G A := Iff.rfl

theorem mem_need {s : ℕ} {G : Finset (Fin s × Fin s)} (f : Finset (Fin s) → Bool) :
    f ∈ needSet s G ↔ ∃ k : Item s G, f = val k := by
  unfold needSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have hn : ∀ i : Fin s, (fun x : Finset (Fin s) => !(@decide (i ∈ x) (Classical.propDecidable _))) = negv i := by
    intro i; funext x; unfold negv; rw [dec_cl (Classical.propDecidable _)]
  have h0 : ∀ e : Fin s × Fin s, (fun x : Finset (Fin s) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) &&
      !(@decide (e.2 ∈ x) (Classical.propDecidable _))) = patf 0 e := by
    intro e; funext x; unfold patf pat
    rw [dec_cl (Classical.propDecidable _) (Finset.decidableMem _ _), dec_cl (Classical.propDecidable (e.2 ∈ x)) (Finset.decidableMem _ _)]; simp
  have h1 : ∀ e : Fin s × Fin s, (fun x : Finset (Fin s) => (@decide (e.1 ∈ x) (Classical.propDecidable _)) &&
      !(@decide (e.2 ∈ x) (Classical.propDecidable _))) = patf 1 e := by
    intro e; funext x; unfold patf pat
    rw [dec_cl (Classical.propDecidable _) (Finset.decidableMem _ _), dec_cl (Classical.propDecidable (e.2 ∈ x)) (Finset.decidableMem _ _)]; simp
  have h2 : ∀ e : Fin s × Fin s, (fun x : Finset (Fin s) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) &&
      (@decide (e.2 ∈ x) (Classical.propDecidable _))) = patf 2 e := by
    intro e; funext x; unfold patf pat
    rw [dec_cl (Classical.propDecidable _) (Finset.decidableMem _ _), dec_cl (Classical.propDecidable (e.2 ∈ x)) (Finset.decidableMem _ _)]; simp
  simp only [hn, h0, h1, h2]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (⟨e, he⟩, 0), rfl⟩
    · exact ⟨Sum.inr (⟨e, he⟩, 1), rfl⟩
    · exact ⟨Sum.inr (⟨e, he⟩, 2), rfl⟩
  · rintro ⟨k, rfl⟩
    rcases k with i | ⟨⟨e, he⟩, t⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · fin_cases t
      · exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))
      · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩

theorem keeps_iff {s : ℕ} {G : Finset (Fin s × Fin s)} {A : Finset (Finset (Fin s))} :
    Keeps s G A ↔ ∀ S p, KeepsAt s G A S p := by
  rw [keeps_eq]
  unfold KeepsN KeepsAt
  have hq : ∀ (P : (Finset (Fin s) → Bool) → Prop), (∀ f ∈ needSet s G, P f) ↔ ∀ k : Item s G, P (val k) := by
    intro P
    constructor
    · intro h k; exact h _ ((mem_need _).mpr ⟨k, rfl⟩)
    · intro h f hf; obtain ⟨k, rfl⟩ := (mem_need f).mp hf; exact h k
  simp only [hq]

theorem reach_circ {X : Type} {L : List (X → Bool)} {m : ℕ} {P : (X → Bool) → Prop}
    (hL : (fun _ => true) ∈ L) (h : Reach L m P) (A : Finset X) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      C.size = m ∧ ∀ f, P f → ∃ j < L.length + C.size, ∀ x ∈ A,
        (C.wires (L.map (fun g => g x))).getD j false = f x := by
  obtain ⟨gs, hgood, hlen, hhas⟩ := h
  refine ⟨⟨gs, 0⟩, hgood.1, hgood.2, ?_, hlen, ?_⟩
  · have : 0 < L.length := List.length_pos_of_mem hL
    show 0 < L.length + gs.length
    omega
  · intro f hf
    obtain ⟨j, hj, e⟩ := hhas f hf
    exact ⟨j, hj, fun x _ => e x⟩

section gen
variable {s : ℕ} {G : Finset (Fin s × Fin s)}

theorem L_true (S : Finset (Fin s)) : (fun _ => true) ∈ LS s G S :=
  (memLS _).mpr (Or.inl (Or.inr (Or.inl rfl)))
theorem L_false (S : Finset (Fin s)) : (fun _ => false) ∈ LS s G S :=
  (memLS _).mpr (Or.inl (Or.inl rfl))
theorem L_bit (S : Finset (Fin s)) (i : Fin s) : bitv i ∈ LS s G S :=
  (memLS _).mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
theorem L_same (S : Finset (Fin s)) (e) (he : e ∈ G) : samef e ∈ LS s G S :=
  (memLS _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩)))))
theorem L_diff (S : Finset (Fin s)) (e) (he : e ∈ G) : difff e ∈ LS s G S :=
  (memLS _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩)))))
theorem L_neg (S : Finset (Fin s)) (i) (hi : i ∈ S) : negv i ∈ LS s G S :=
  (memLS _).mpr (Or.inr ⟨i, hi, rfl⟩)

theorem and_dec (S : Finset (Fin s)) (e) (he : e ∈ G) (hS : e.1 ∈ S ∨ e.2 ∈ S) (t : Fin 3) :
    ∃ g1 ∈ LS s G S, ∃ g2 ∈ LS s G S, patf t e = fun x => GateOp.and.eval [g1 x, g2 x] := by
  rcases hS with h | h
  · fin_cases t
    · refine ⟨_, L_neg S _ h, _, L_same S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, negv, samef]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
    · refine ⟨_, L_bit S e.1, _, L_diff S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, bitv, difff]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
    · refine ⟨_, L_neg S _ h, _, L_diff S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, negv, difff]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
  · fin_cases t
    · refine ⟨_, L_neg S _ h, _, L_same S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, negv, samef]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
    · refine ⟨_, L_neg S _ h, _, L_diff S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, negv, difff]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
    · refine ⟨_, L_bit S e.2, _, L_diff S e he, ?_⟩
      funext x; rw [ev_and]; simp only [patf, pat, bitv, difff]
      by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]

noncomputable def Tedge (G : Finset (Fin s × Fin s)) : Finset (Finset (Fin s) → Bool) :=
  (Finset.univ : Finset (G × Fin 3)).image (fun k => val (Sum.inr k : Item s G))

theorem Tedge_card : (Tedge G).card ≤ 3 * G.card := by
  unfold Tedge
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_prod, mul_comm]

theorem Tedge_dec (hlt : ∀ e ∈ G, e.1 < e.2) (S : Finset (Fin s))
    (hS : ∀ e ∈ G, e.1 ∈ S ∨ e.2 ∈ S) :
    ∀ f ∈ Tedge G, ∃ g1 ∈ LS s G S, ∃ g2 ∈ LS s G S, f = fun x => GateOp.and.eval [g1 x, g2 x] := by
  intro f hf
  unfold Tedge at hf
  obtain ⟨⟨⟨e, he⟩, t⟩, -, rfl⟩ := Finset.mem_image.mp hf
  exact and_dec S e he (hS e he) t

theorem mem_Tedge (k : G × Fin 3) : val (Sum.inr k : Item s G) ∈ Tedge G :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem small {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (S : Finset (Fin s))
    (C : Circuit) (h1 : Monotone2 C) (h2 : NestedCover.ReadsBack (LS s G S).length C)
    (h3 : C.output < (LS s G S).length + C.size)
    (h5 : ∀ k : Item s G, ∃ j < (LS s G S).length + C.size, ∀ x ∈ A,
        (C.wires ((LS s G S).map (fun g => g x))).getD j false = val k x) :
    S.Nonempty ∧ s + 3 * G.card - S.card ≤ C.size :=
  ((keeps_iff.mp hk) S C.size).mp ⟨C, h1, h2, h3, le_rfl, h5⟩

theorem dist_edge {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (hlt : ∀ e ∈ G, e.1 < e.2)
    (k : G × Fin 3) (g : Finset (Fin s) → Bool)
    (hg : (g ∈ Tedge G ∧ g ≠ val (Sum.inr k : Item s G)) ∨ g ∈ LS s G Finset.univ)
    (hA : ∀ x ∈ A, g x = val (Sum.inr k : Item s G) x) : False := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := drop (L_true Finset.univ) A (Tedge G)
    (Tedge_dec hlt Finset.univ (fun e _ => Or.inl (Finset.mem_univ _))) _ g (mem_Tedge k) hg hA
  have := small hk Finset.univ C h1 h2 h3 (fun k' => h5 _ (by
    rcases k' with i | k'
    · exact Or.inr (L_neg _ i (Finset.mem_univ _))
    · exact Or.inl (mem_Tedge k')))
  have := this.2
  have := Tedge_card (G := G)
  simp only [Finset.card_univ, Fintype.card_fin] at *
  omega

theorem Tedge_inj {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (hlt : ∀ e ∈ G, e.1 < e.2) :
    Function.Injective (fun k : G × Fin 3 => val (Sum.inr k : Item s G)) := by
  by_contra hni
  have hlt' : (Tedge G).card < 3 * G.card := by
    have hle := Tedge_card (G := G)
    rcases Nat.lt_or_ge (Tedge G).card (3 * G.card) with h | h
    · exact h
    · exfalso; apply hni
      have heq : (Tedge G).card = (Finset.univ : Finset (G × Fin 3)).card := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]; omega
      have := Finset.card_image_iff.mp heq
      intro a b hab
      exact this (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  have hR := cells (L := LS s G Finset.univ) (Tedge G)
    (Tedge_dec hlt Finset.univ (fun e _ => Or.inl (Finset.mem_univ _)))
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := reach_circ (L_true Finset.univ) hR A
  have := small hk Finset.univ C h1 h2 h3 (fun k' => h5 _ (by
    rcases k' with i | k'
    · exact Or.inr (L_neg _ i (Finset.mem_univ _))
    · exact Or.inl (mem_Tedge k')))
  have := this.2
  simp only [Finset.card_univ, Fintype.card_fin] at *
  omega

theorem dist_neg {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (hlt : ∀ e ∈ G, e.1 < e.2)
    (i : Fin s) (g : Finset (Fin s) → Bool)
    (hg : g ∈ Tedge G ∨ g ∈ LS s G (Finset.univ.erase i))
    (hA : ∀ x ∈ A, g x = negv i x) : False := by
  have hR := cells (L := LS s G (Finset.univ.erase i)) (Tedge G)
    (Tedge_dec hlt _ (fun e he => by
      by_cases h : e.1 = i
      · right; have := hlt e he; exact Finset.mem_erase.mpr ⟨fun h' => by rw [h, h'] at this; exact lt_irrefl _ this, Finset.mem_univ _⟩
      · left; exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := reach_circ (L_true _) hR A
  have := small hk _ C h1 h2 h3 (fun k' => by
    rcases k' with j | k'
    · by_cases hj : j = i
      · subst hj
        obtain ⟨w, hw, e⟩ := h5 g (hg.elim Or.inl Or.inr)
        exact ⟨w, hw, fun x hx => (e x hx).trans (hA x hx)⟩
      · exact h5 _ (Or.inr (L_neg _ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)))
    · exact h5 _ (Or.inl (mem_Tedge k')))
  have hb := this.2
  have ht := Tedge_card (G := G)
  have hc : (Finset.univ.erase i).card = s - 1 := by simp
  have hs : 1 ≤ s := by have := i.2; omega
  rw [hc, h4] at hb
  omega

theorem dist_items {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (hlt : ∀ e ∈ G, e.1 < e.2)
    (k k' : Item s G) (hA : ∀ x ∈ A, val k x = val k' x) : k = k' := by
  by_contra hne
  rcases k with i | k1
  · apply dist_neg hk hlt i (val k') ?_ (fun x hx => (hA x hx).symm)
    rcases k' with j | k2
    · have hj : j ≠ i := fun h => hne (by rw [h])
      exact Or.inr (L_neg _ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
    · exact Or.inl (mem_Tedge k2)
  · rcases k' with j | k2
    · apply dist_neg hk hlt j (val (Sum.inr k1 : Item s G)) (Or.inl (mem_Tedge k1)) hA
    · by_cases hf : val (Sum.inr k1 : Item s G) = val (Sum.inr k2 : Item s G)
      · exact hne (by rw [Tedge_inj hk hlt hf])
      · exact dist_edge hk hlt k1 (val (Sum.inr k2 : Item s G)) (Or.inl ⟨mem_Tedge k2, Ne.symm hf⟩)
          (fun x hx => (hA x hx).symm)

theorem dist_raw {A : Finset (Finset (Fin s))} (hk : Keeps s G A) (hlt : ∀ e ∈ G, e.1 < e.2)
    (k : Item s G) (g : Finset (Fin s) → Bool) (hg : RawF G g)
    (hA : ∀ x ∈ A, val k x = g x) : False := by
  rcases k with i | k1
  · exact dist_neg hk hlt i g (Or.inr ((memLS _).mpr (Or.inl hg))) (fun x hx => (hA x hx).symm)
  · exact dist_edge hk hlt k1 g (Or.inr ((memLS _).mpr (Or.inl hg))) (fun x hx => (hA x hx).symm)

theorem ends_of_keeps {A : Finset (Finset (Fin s))} (hk : Keeps s G A)
    (hconn : ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) :
    ∅ ∈ A ∧ Finset.univ ∈ A := by
  by_contra hno
  have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ g ∈ LS s G ∅, g a = true ∧ g b = false := by
    intro a ha b hb hab
    by_cases h1 : ∃ i ∈ a, i ∉ b
    · obtain ⟨i, hia, hib⟩ := h1
      exact ⟨bitv i, L_bit _ i, by simp [bitv, hia], by simp [bitv, hib]⟩
    push Not at h1
    by_cases h2 : ∃ e ∈ G, samef e a ≠ samef e b
    · obtain ⟨e, he, hne⟩ := h2
      cases hsa : samef e a
      · have hsb : samef e b = true := by
          cases h : samef e b
          · rw [hsa, h] at hne; exact absurd rfl hne
          · rfl
        refine ⟨difff e, L_diff _ e he, ?_, ?_⟩
        · simp only [samef] at hsa; simp only [difff, hsa]; rfl
        · simp only [samef] at hsb; simp only [difff, hsb]; rfl
      · have hsb : samef e b = false := by
          cases h : samef e b
          · rfl
          · rw [hsa, h] at hne; exact absurd rfl hne
        exact ⟨samef e, L_same _ e he, hsa, hsb⟩
    push Not at h2
    have hcl : ∀ e ∈ G, e.1 ∈ b \ a ↔ e.2 ∈ b \ a := by
      intro e he
      have h := h2 e he
      simp only [samef] at h
      have h' : (e.1 ∈ a ↔ e.2 ∈ a) ↔ (e.1 ∈ b ↔ e.2 ∈ b) := by
        constructor
        · intro hh; exact of_decide_eq_true (h ▸ decide_eq_true hh)
        · intro hh; exact of_decide_eq_true (h.symm ▸ decide_eq_true hh)
      have i1 := h1 e.1
      have i2 := h1 e.2
      simp only [Finset.mem_sdiff]
      tauto
    exfalso
    rcases hconn _ hcl with h | h
    · apply hab
      apply Finset.Subset.antisymm h1
      intro i hi
      by_contra hia
      have : i ∈ b \ a := Finset.mem_sdiff.mpr ⟨hi, hia⟩
      rw [h] at this; simp at this
    · apply hno
      have hb' : b = Finset.univ := by
        apply Finset.eq_univ_of_forall; intro i
        have : i ∈ b \ a := by rw [h]; exact Finset.mem_univ _
        exact (Finset.mem_sdiff.mp this).1
      have ha' : a = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro i hi
        have : i ∈ b \ a := by rw [h]; exact Finset.mem_univ _
        exact (Finset.mem_sdiff.mp this).2 hi
      subst hb' ha'
      exact ⟨ha, hb⟩
  obtain ⟨C, h1, h2, h3, h5⟩ := build (L_true _) (L_false _) A hsep
    ((Finset.univ : Finset (Item s G)).image val)
  have := small hk ∅ C h1 h2 h3 (fun k => h5 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  exact Finset.not_nonempty_empty this.1

theorem fn_neg (v : Fin s) : (fun x => !bitv v x) = negv v := rfl
theorem fn_same (e : Fin s × Fin s) : (fun x => bitv e.1 x == bitv e.2 x) = samef e := by
  funext x; simp only [bitv, samef]
  by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
theorem fn_diff (e : Fin s × Fin s) : (fun x => !(bitv e.1 x == bitv e.2 x)) = difff e := by
  funext x; simp only [bitv, difff]
  by_cases a : e.1 ∈ x <;> by_cases b : e.2 ∈ x <;> simp [a, b]
theorem fn_p0 (e : Fin s × Fin s) : (fun x => !bitv e.1 x && !bitv e.2 x) = patf 0 e := by
  funext x; simp [bitv, patf, pat]
theorem fn_p1 (e : Fin s × Fin s) : (fun x => bitv e.1 x && !bitv e.2 x) = patf 1 e := by
  funext x; simp [bitv, patf, pat]
theorem fn_p2 (e : Fin s × Fin s) : (fun x => !bitv e.1 x && bitv e.2 x) = patf 2 e := by
  funext x; simp [bitv, patf, pat]

def PP (L : List (Finset (Fin s) → Bool)) (R : Finset (Fin s)) (D : Finset (Fin s × Fin s))
    (u : Finset (Fin s) → Bool) : Prop :=
  u ∈ L ∨ (∃ v ∈ R, u = negv v) ∨ ∃ e ∈ D, ∃ t, u = patf t e

theorem phase2 (S : Finset (Fin s)) (m : ℕ) (D : Finset (Fin s × Fin s))
    (h : Reach (LS s G S) m (PP (LS s G S) Finset.univ D)) (X : Finset (Fin s × Fin s)) (hX : X ⊆ G) :
    Reach (LS s G S) (m + 3 * X.card) (PP (LS s G S) Finset.univ (D ∪ X)) := by
  classical
  induction X using Finset.induction_on with
  | empty => simpa using h
  | insert e X he ih =>
    have IH := ih (fun y hy => hX (Finset.mem_insert_of_mem hy))
    have heG : e ∈ G := hX (Finset.mem_insert_self _ _)
    have hr := fwd (bitv e.1) (bitv e.2) true IH
      (by rw [fn_neg]; exact Or.inr (Or.inl ⟨e.1, Finset.mem_univ _, rfl⟩))
      (Or.inl (L_bit _ _)) (by rw [fn_same]; exact Or.inl (L_same _ e heG))
      (by rw [fn_diff]; exact Or.inl (L_diff _ e heG))
      (fun _ => by rw [fn_neg]; exact Or.inr (Or.inl ⟨e.2, Finset.mem_univ _, rfl⟩))
    rw [Finset.card_insert_of_notMem he]
    refine reach_le (reach_weaken hr ?_) (by simp; ring)
    intro u hu
    rw [fn_neg, fn_p0, fn_p1, fn_p2]
    rcases hu with hu | ⟨v, _, rfl⟩ | ⟨e', he', t, rfl⟩
    · exact Or.inl (Or.inl hu)
    · exact Or.inl (Or.inr (Or.inl ⟨v, Finset.mem_univ _, rfl⟩))
    · rcases Finset.mem_union.mp he' with h' | h'
      · exact Or.inl (Or.inr (Or.inr ⟨e', Finset.mem_union_left _ h', t, rfl⟩))
      · rcases Finset.mem_insert.mp h' with rfl | h'
        · fin_cases t
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr (Or.inr ⟨e', Finset.mem_union_right _ h', t, rfl⟩))

theorem phase1 (hconn : ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (S : Finset (Fin s)) (hS : S.Nonempty) :
    ∀ (m : ℕ) (R : Finset (Fin s)) (D : Finset (Fin s × Fin s)), S ⊆ R → D ⊆ G →
      (∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) → R.card + m = s →
      Reach (LS s G S) (R.card - S.card + 3 * D.card) (PP (LS s G S) R D) →
      ∃ D', D' ⊆ G ∧ Reach (LS s G S) (s - S.card + 3 * D'.card) (PP (LS s G S) Finset.univ D') := by
  classical
  intro m
  induction m with
  | zero =>
    intro R D hSR hDG _ hc h
    have hR : R = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hc)
    subst hR
    exact ⟨D, hDG, by simpa using h⟩
  | succ m ih =>
    intro R D hSR hDG hDR hc h
    have hSc : S.card ≤ R.card := Finset.card_le_card hSR
    obtain ⟨e, heG, hx⟩ : ∃ e ∈ G, ¬(e.1 ∈ R ↔ e.2 ∈ R) := by
      by_contra hno
      have hno' : ∀ e ∈ G, (e.1 ∈ R ↔ e.2 ∈ R) := fun e he => by
        by_contra hh; exact hno ⟨e, he, hh⟩
      rcases hconn R hno' with h' | h'
      · obtain ⟨v, hv⟩ := hS
        have := hSR hv
        rw [h'] at this; simp at this
      · rw [h'] at hc; simp at hc
    have heD : e ∉ D := fun hd => hx (by have := hDR e hd; tauto)
    by_cases h1 : e.1 ∈ R
    · have h2 : e.2 ∉ R := fun h2 => hx (by tauto)
      have hr := fwd (bitv e.1) (bitv e.2) false h
        (by rw [fn_neg]; exact Or.inr (Or.inl ⟨e.1, h1, rfl⟩))
        (Or.inl (L_bit _ _)) (by rw [fn_same]; exact Or.inl (L_same _ e heG))
        (by rw [fn_diff]; exact Or.inl (L_diff _ e heG)) (fun h => by simp at h)
      apply ih (insert e.2 R) (insert e D) (hSR.trans (Finset.subset_insert _ _))
        (Finset.insert_subset heG hDG)
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_self _ _⟩
        · have := hDR e' he'
          exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
      · rw [Finset.card_insert_of_notMem h2]; omega
      · rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem heD]
        refine reach_le (reach_weaken hr ?_) (by simp; omega)
        intro u hu
        rw [fn_neg, fn_p0, fn_p1, fn_p2]
        rcases hu with hu | ⟨v, hv, rfl⟩ | ⟨e', he', t, rfl⟩
        · exact Or.inl (Or.inl hu)
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl ⟨v, hv, rfl⟩))
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · fin_cases t
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inl (Or.inr (Or.inr ⟨e', he', t, rfl⟩))
    · have h2 : e.2 ∈ R := by tauto
      have hr := bwd (bitv e.1) (bitv e.2) h
        (by rw [fn_neg]; exact Or.inr (Or.inl ⟨e.2, h2, rfl⟩))
        (Or.inl (L_bit _ _)) (by rw [fn_same]; exact Or.inl (L_same _ e heG))
        (by rw [fn_diff]; exact Or.inl (L_diff _ e heG))
      apply ih (insert e.1 R) (insert e D) (hSR.trans (Finset.subset_insert _ _))
        (Finset.insert_subset heG hDG)
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
        · have := hDR e' he'
          exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
      · rw [Finset.card_insert_of_notMem h1]; omega
      · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem heD]
        refine reach_le (reach_weaken hr ?_) (by omega)
        intro u hu
        rw [fn_neg, fn_p0, fn_p1, fn_p2]
        rcases hu with hu | ⟨v, hv, rfl⟩ | ⟨e', he', t, rfl⟩
        · exact Or.inl (Or.inl hu)
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl ⟨v, hv, rfl⟩))
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · fin_cases t
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inl (Or.inr (Or.inr ⟨e', he', t, rfl⟩))

theorem upper (hconn : ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (S : Finset (Fin s)) (hS : S.Nonempty) :
    Reach (LS s G S) (s - S.card + 3 * G.card) (fun u => ∃ k : Item s G, u = val k) := by
  classical
  have h0 : Reach (LS s G S) (S.card - S.card + 3 * (∅ : Finset (Fin s × Fin s)).card)
      (PP (LS s G S) S ∅) := by
    refine reach_le (reach_weaken (reach_zero _) ?_) (by simp)
    rintro u (hu | ⟨v, hv, rfl⟩ | ⟨e, he, _⟩)
    · exact hu
    · exact L_neg _ v hv
    · simp at he
  have hSs : S.card ≤ s := by simpa using Finset.card_le_univ S
  obtain ⟨D, hDG, hD⟩ := phase1 hconn S hS (s - S.card) S ∅ subset_rfl (Finset.empty_subset _)
    (by simp) (by omega) h0
  have h2 := phase2 S _ D hD (G \ D) Finset.sdiff_subset
  have hc : D.card + (G \ D).card = G.card := by
    rw [Finset.card_sdiff_of_subset hDG]; have := Finset.card_le_card hDG; omega
  refine reach_le (reach_weaken h2 ?_) (by rw [← hc]; ring)
  rintro u ⟨k, rfl⟩
  rcases k with v | ⟨⟨e, he⟩, t⟩
  · exact Or.inr (Or.inl ⟨v, Finset.mem_univ _, rfl⟩)
  · refine Or.inr (Or.inr ⟨e, ?_, t, rfl⟩)
    by_cases h : e ∈ D
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩)

theorem keeps_of_dist {A : Finset (Finset (Fin s))}
    (hconn : ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (hne : G.Nonempty) (h0 : ∅ ∈ A) (h1 : Finset.univ ∈ A)
    (D1 : ∀ k k' : Item s G, (∀ x ∈ A, val k x = val k' x) → k = k')
    (D2 : ∀ (k : Item s G) g, RawF G g → (∀ x ∈ A, val k x = g x) → False) : Keeps s G A := by
  classical
  rw [keeps_iff]
  intro S p
  unfold KeepsAt
  constructor
  · rintro ⟨C, c1, c2, c3, c4, c5⟩
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      obtain ⟨e, -⟩ := hne
      obtain ⟨j, -, hj⟩ := c5 (Sum.inl e.1)
      refine no_pair A _ C c1 ∅ Finset.univ h0 h1 ?_ (val (Sum.inl e.1 : Item s G))
        (by simp [val, negv]) (by simp [val, negv]) j hj
      intro g hg hg0
      rcases (memLS g).mp hg with h | ⟨i, hi, _⟩
      · rcases h with rfl | rfl | ⟨i, rfl⟩ | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
        · exact hg0
        · rfl
        · simp [bitv] at hg0
        · simp [samef]
        · simp [difff] at hg0
      · simp at hi
    refine ⟨hSne, ?_⟩
    choose φ hφ1 hφ2 using c5
    let U : Finset (Item s G) := Finset.univ \ S.map ⟨Sum.inl, Sum.inl_injective⟩
    have hU : U.card = s + 3 * G.card - S.card := by
      simp only [U]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map, Finset.card_univ]
      simp [Fintype.card_sum, Fintype.card_prod, mul_comm]
    have hmaps : ∀ k ∈ U, φ k ∈ Finset.Ico (LS s G S).length ((LS s G S).length + C.size) := by
      intro k hk
      rw [Finset.mem_Ico]
      refine ⟨?_, hφ1 k⟩
      by_contra hlt
      rw [not_le] at hlt
      have hw : ∀ x ∈ A, (LS s G S)[φ k] x = val k x := by
        intro x hx
        rw [← hφ2 k x hx]
        change _ = (C.gates.foldl step _).getD _ false
        rw [fold_prefix _ _ _ (by simpa using hlt)]
        simp [List.getD_eq_getElem?_getD, hlt]
      rcases (memLS _).mp (List.getElem_mem hlt) with h | ⟨i, hi, he⟩
      · exact D2 k _ h (fun x hx => (hw x hx).symm)
      · rw [he] at hw
        have := D1 k (Sum.inl i) (fun x hx => (hw x hx).symm)
        subst this
        simp [U, hi] at hk
    have hinj : Set.InjOn φ (U : Set (Item s G)) := by
      intro k _ k' _ he
      exact D1 k k' (fun x hx => by rw [← hφ2 k x hx, ← hφ2 k' x hx, he])
    have := Finset.card_le_card_of_injOn φ hmaps hinj
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    omega
  · rintro ⟨hS, hp⟩
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := reach_circ (L_true S) (upper hconn S hS) A
    have hSs : S.card ≤ s := by simpa using Finset.card_le_univ S
    exact ⟨C, c1, c2, c3, by omega, fun k => c5 _ ⟨k, rfl⟩⟩

end gen

theorem keeps_congr {s : ℕ} {G : Finset (Fin s × Fin s)} (Z Y : Finset (Finset (Fin s)))
    (h : ∀ r, r ∈ Z ↔ r ∈ Y) (hk : Keeps s G Z) : Keeps s G Y := by
  have : Z = Y := Finset.ext h
  rw [← this]; exact hk

section lift
variable {n N : ℕ}

def liftF (π : Fin N → Fin n) (z : Finset (Fin n)) : Finset (Fin N) :=
  Finset.univ.filter (fun v => π v ∈ z)
def fiberF (π : Fin N → Fin n) (x : Fin n) : Finset (Fin N) :=
  Finset.univ.filter (fun v => π v = x)
def sw (t : Fin 3) : Fin 3 := if t = 0 then 0 else if t = 1 then 2 else 1
theorem pat_sw (t : Fin 3) (a b : Bool) : pat (sw t) a b = pat t b a := by
  fin_cases t <;> cases a <;> cases b <;> rfl
theorem sw_sw (t : Fin 3) : sw (sw t) = t := by fin_cases t <;> rfl
def keyF (π : Fin N → Fin n) (e : Fin N × Fin N) : Fin n × Fin n :=
  (min (π e.1) (π e.2), max (π e.1) (π e.2))

def iota {E : Finset (Fin n × Fin n)} {F : Finset (Fin N × Fin N)} (π : Fin N → Fin n)
    (hkey : ∀ e ∈ F, keyF π e ∈ E) : Item N F → Item n E
  | Sum.inl v => Sum.inl (π v)
  | Sum.inr (e, t) => Sum.inr (⟨keyF π e.1, hkey e.1 e.2⟩, if π e.1.1 < π e.1.2 then t else sw t)

theorem mem_liftF (π : Fin N → Fin n) (z : Finset (Fin n)) (v : Fin N) : v ∈ liftF π z ↔ π v ∈ z := by
  simp [liftF]

theorem key_ne {E : Finset (Fin n × Fin n)} (hltE : ∀ e ∈ E, e.1 < e.2) (π : Fin N → Fin n)
    (e : Fin N × Fin N) (h : keyF π e ∈ E) : π e.1 ≠ π e.2 := by
  intro h'
  have := hltE _ h
  simp [keyF, h'] at this

theorem lift_val {E : Finset (Fin n × Fin n)} {F : Finset (Fin N × Fin N)} (π : Fin N → Fin n)
    (hkey : ∀ e ∈ F, keyF π e ∈ E) (hltE : ∀ e ∈ E, e.1 < e.2) (k : Item N F) (a : Finset (Fin n)) :
    val k (liftF π a) = val (iota π hkey k) a := by
  rcases k with v | ⟨⟨e, he⟩, t⟩
  · simp [val, iota, negv, mem_liftF]
  · simp only [val, iota, patf, mem_liftF]
    have hne := key_ne hltE π e (hkey e he)
    split_ifs with h
    · simp [keyF, min_eq_left h.le, max_eq_right h.le]
    · have h2 : π e.2 < π e.1 := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      simp only [keyF, min_eq_right h2.le, max_eq_left h2.le]
      rw [pat_sw]

theorem lift_raw {E : Finset (Fin n × Fin n)} {F : Finset (Fin N × Fin N)} (π : Fin N → Fin n)
    (hkey : ∀ e ∈ F, keyF π e ∈ E) (g : Finset (Fin N) → Bool) (hg : RawF F g) :
    ∃ gE, RawF E gE ∧ ∀ a, g (liftF π a) = gE a := by
  rcases hg with rfl | rfl | ⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact ⟨_, Or.inl rfl, fun _ => rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), fun _ => rfl⟩
  · exact ⟨bitv (π i), Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), fun a => by simp [bitv, mem_liftF]⟩
  · refine ⟨samef (keyF π e), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hkey e he, rfl⟩))), fun a => ?_⟩
    simp only [samef, mem_liftF, keyF]
    rcases le_total (π e.1) (π e.2) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]; tauto
  · refine ⟨difff (keyF π e), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hkey e he, rfl⟩))), fun a => ?_⟩
    simp only [difff, mem_liftF, keyF]
    rcases le_total (π e.1) (π e.2) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]; tauto

noncomputable def code (π : Fin N → Fin n) (u : Fin N) : ℕ :=
  ((fiberF π (π u)).filter (fun w => w < u)).card

theorem code_lt (π : Fin N → Fin n) (u : Fin N) : code π u < (fiberF π (π u)).card := by
  unfold code
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have : u ∈ (fiberF π (π u)) := by simp [fiberF]
  have := h this
  simp at this

theorem code_ne (π : Fin N → Fin n) (u u' : Fin N) (h : π u = π u') (hne : u ≠ u') :
    code π u ≠ code π u' := by
  wlog hlt : u < u' generalizing u u'
  · exact (this u' u h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))).symm
  unfold code
  rw [← h]
  apply Nat.ne_of_lt
  apply Finset.card_lt_card
  refine ⟨fun w hw => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hlt⟩
  · have : u ∈ (fiberF π (π u)).filter (fun w => w < u') := by simp [fiberF, hlt]
    have := hs this
    simp at this

abbrev big (π : Fin N → Fin n) (u : Fin N) : Prop := 1 < (fiberF π (π u)).card

noncomputable def row (π : Fin N → Fin n) (b : ℕ) (c : Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun u => if big π u then (code π u).testBit b = true else c = true)

noncomputable def rowsB (π : Fin N → Fin n) (k : ℕ) : Finset (Finset (Fin N)) :=
  ((Finset.range k) ×ˢ (Finset.univ : Finset Bool)).image (fun p => row π p.1 p.2)

theorem rowsB_card (π : Fin N → Fin n) (k : ℕ) : (rowsB π k).card ≤ 2 * k := by
  unfold rowsB
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product, mul_comm]

theorem row_mem (π : Fin N → Fin n) (k b : ℕ) (hb : b < k) (c : Bool) : row π b c ∈ rowsB π k :=
  Finset.mem_image.mpr ⟨(b, c), by simp [hb], rfl⟩

theorem mem_row_big (π : Fin N → Fin n) (b : ℕ) (c : Bool) (u : Fin N) (hu : big π u) :
    decide (u ∈ row π b c) = (code π u).testBit b := by
  simp [row, hu]

theorem mem_row_small (π : Fin N → Fin n) (b : ℕ) (c : Bool) (u : Fin N) (hu : ¬ big π u) :
    decide (u ∈ row π b c) = c := by
  simp [row, hu]

theorem big_of (π : Fin N → Fin n) (u u' : Fin N) (h : π u = π u') (hne : u ≠ u') : big π u := by
  unfold big
  have : ({u, u'} : Finset (Fin N)) ⊆ fiberF π (π u) := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [fiberF, h]
  have := Finset.card_le_card this
  rw [Finset.card_pair hne] at this
  omega

theorem sep (π : Fin N → Fin n) (k : ℕ) (hk : ∀ x, (fiberF π x).card ≤ 2 ^ k)
    (u u' : Fin N) (h : π u = π u') (hne : u ≠ u') :
    ∃ b < k, (code π u).testBit b ≠ (code π u').testBit b := by
  by_contra hno
  push Not at hno
  apply code_ne π u u' h hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact hno i hi
  · have h1 : code π u < 2 ^ i := lt_of_lt_of_le (code_lt π u)
      ((hk _).trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
    have h2 : code π u' < 2 ^ i := lt_of_lt_of_le (code_lt π u')
      ((hk _).trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem pat_l (t : Fin 3) : ∃ c, ∀ x y : Bool, x ≠ y → pat t x c ≠ pat t y c := by
  fin_cases t
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
theorem pat_r (t : Fin 3) : ∃ c, ∀ x y : Bool, x ≠ y → pat t c x ≠ pat t c y := by
  fin_cases t
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩

theorem single_eq (π : Fin N → Fin n) (u u' : Fin N) (h : π u = π u')
    (h1 : (fiberF π (π u)).card = 1) : u = u' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hu : u ∈ fiberF π (π u) := by simp [fiberF]
  have hu' : u' ∈ fiberF π (π u) := by simp [fiberF, h]
  rw [ha] at hu hu'
  simp at hu hu'
  rw [hu, hu']

theorem edge_sep (π : Fin N → Fin n) (k : ℕ) (hk : ∀ x, (fiberF π x).card ≤ 2 ^ k)
    (a1 a2 b1 b2 : Fin N) (h1 : π a1 = π b1) (h2 : π a2 = π b2)
    (hs : (fiberF π (π a1)).card = 1 ∨ (fiberF π (π a2)).card = 1)
    (hne : ¬(a1 = b1 ∧ a2 = b2)) (t : Fin 3)
    (hag : ∀ r ∈ rowsB π k, pat t (decide (a1 ∈ r)) (decide (a2 ∈ r)) =
      pat t (decide (b1 ∈ r)) (decide (b2 ∈ r))) : False := by
  by_cases ha : a1 = b1
  · subst ha
    have hb : a2 ≠ b2 := fun h => hne ⟨rfl, h⟩
    have big2 := big_of π a2 b2 h2 hb
    have big2' := big_of π b2 a2 h2.symm (Ne.symm hb)
    have hs1 : (fiberF π (π a1)).card = 1 := hs.resolve_right (by unfold big at big2; omega)
    have nb1 : ¬ big π a1 := by unfold big; omega
    obtain ⟨b, hbk, hbit⟩ := sep π k hk a2 b2 h2 hb
    obtain ⟨c, hc⟩ := pat_r t
    have := hag _ (row_mem π k b hbk c)
    rw [mem_row_small π b c a1 nb1, mem_row_big π b c a2 big2, mem_row_big π b c b2 big2'] at this
    exact hc _ _ hbit this
  · have big1 := big_of π a1 b1 h1 ha
    have big1' := big_of π b1 a1 h1.symm (Ne.symm ha)
    have hs2 : (fiberF π (π a2)).card = 1 := hs.resolve_left (by unfold big at big1; omega)
    have hb : a2 = b2 := single_eq π a2 b2 h2 hs2
    subst hb
    have nb2 : ¬ big π a2 := by unfold big; omega
    obtain ⟨b, hbk, hbit⟩ := sep π k hk a1 b1 h1 ha
    obtain ⟨c, hc⟩ := pat_l t
    have := hag _ (row_mem π k b hbk c)
    rw [mem_row_small π b c a2 nb2, mem_row_big π b c a1 big1, mem_row_big π b c b1 big1'] at this
    exact hc _ _ hbit this

theorem D1F {E : Finset (Fin n × Fin n)} {F : Finset (Fin N × Fin N)} (π : Fin N → Fin n)
    (hkey : ∀ e ∈ F, keyF π e ∈ E) (hltE : ∀ e ∈ E, e.1 < e.2) (hltF : ∀ e ∈ F, e.1 < e.2)
    (hsing : ∀ e ∈ F, (fiberF π (π e.1)).card = 1 ∨ (fiberF π (π e.2)).card = 1)
    (k : ℕ) (hk : ∀ x, (fiberF π x).card ≤ 2 ^ k) (A' : Finset (Finset (Fin N)))
    (hB : rowsB π k ⊆ A') (k1 k2 : Item N F) (hι : iota π hkey k1 = iota π hkey k2)
    (hag : ∀ x ∈ A', val k1 x = val k2 x) : k1 = k2 := by
  rcases k1 with v | ⟨⟨e, he⟩, t⟩ <;> rcases k2 with w | ⟨⟨e', he'⟩, t'⟩
  · simp only [iota, Sum.inl.injEq] at hι
    by_contra hvw
    have hvw' : v ≠ w := fun h => hvw (by rw [h])
    obtain ⟨b, hbk, hbit⟩ := sep π k hk v w hι hvw'
    have := hag _ (hB (row_mem π k b hbk true))
    simp only [val, negv] at this
    rw [mem_row_big π b true v (big_of π v w hι hvw'),
      mem_row_big π b true w (big_of π w v hι.symm (Ne.symm hvw'))] at this
    exact hbit (by simpa using this)
  · simp [iota] at hι
  · simp [iota] at hι
  · simp only [iota, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, keyF] at hι
    obtain ⟨⟨hmin, hmax⟩, ht⟩ := hι
    have n1 := key_ne hltE π e (hkey e he)
    have n2 := key_ne hltE π e' (hkey e' he')
    have hagr : ∀ r ∈ rowsB π k, pat t (decide (e.1 ∈ r)) (decide (e.2 ∈ r)) =
        pat t' (decide (e'.1 ∈ r)) (decide (e'.2 ∈ r)) := fun r hr => hag r (hB hr)
    have hsg := hsing e he

    have par : (π e.1 = π e'.1 ∧ π e.2 = π e'.2 ∧ t = t') ∨
        (π e.1 = π e'.2 ∧ π e.2 = π e'.1 ∧ t' = sw t) := by
      rcases lt_or_gt_of_ne n1 with c1 | c1 <;> rcases lt_or_gt_of_ne n2 with c2 | c2
      · simp only [min_eq_left c1.le, max_eq_right c1.le, min_eq_left c2.le, max_eq_right c2.le,
          if_pos c1, if_pos c2] at hmin hmax ht
        exact Or.inl ⟨hmin, hmax, ht⟩
      · simp only [min_eq_left c1.le, max_eq_right c1.le, min_eq_right c2.le, max_eq_left c2.le,
          if_pos c1, if_neg (not_lt.mpr c2.le)] at hmin hmax ht
        exact Or.inr ⟨hmin, hmax, by rw [ht, sw_sw]⟩
      · simp only [min_eq_right c1.le, max_eq_left c1.le, min_eq_left c2.le, max_eq_right c2.le,
          if_neg (not_lt.mpr c1.le), if_pos c2] at hmin hmax ht
        exact Or.inr ⟨hmax, hmin, ht.symm⟩
      · simp only [min_eq_right c1.le, max_eq_left c1.le, min_eq_right c2.le, max_eq_left c2.le,
          if_neg (not_lt.mpr c1.le), if_neg (not_lt.mpr c2.le)] at hmin hmax ht
        refine Or.inl ⟨hmax, hmin, ?_⟩
        rw [← sw_sw t, ht, sw_sw]
    rcases par with ⟨p1, p2, rfl⟩ | ⟨p1, p2, rfl⟩
    · by_cases hee : e.1 = e'.1 ∧ e.2 = e'.2
      · have : e = e' := Prod.ext hee.1 hee.2
        subst this; rfl
      · exact (edge_sep π k hk e.1 e.2 e'.1 e'.2 p1 p2 hsg hee t hagr).elim
    · exfalso
      have hee : ¬(e.1 = e'.2 ∧ e.2 = e'.1) := by
        rintro ⟨q1, q2⟩
        have a := hltF e he
        have b := hltF e' he'
        rw [q1, q2] at a
        exact lt_asymm a b
      refine edge_sep π k hk e.1 e.2 e'.2 e'.1 p1 p2 hsg hee t (fun r hr => ?_)
      rw [hagr r hr, pat_sw]

theorem patf_vz {N : ℕ} (v z : Fin N) (hvz : v ≠ z) (c : Bool) (r : Finset (Fin N)) :
    patf (if c then (if v < z then 2 else 1) else 0) (min v z, max v z) r =
      (!decide (v ∈ r) && (decide (z ∈ r) == c)) := by
  rcases lt_or_gt_of_ne hvz with h | h
  · simp only [min_eq_left h.le, max_eq_right h.le, patf, pat, if_pos h]
    cases c <;> by_cases a : v ∈ r <;> by_cases b : z ∈ r <;> simp [a, b]
  · simp only [min_eq_right h.le, max_eq_left h.le, patf, pat, if_neg (not_lt.mpr h.le)]
    cases c <;> by_cases a : v ∈ r <;> by_cases b : z ∈ r <;> simp [a, b]

theorem minmax_inj {N : ℕ} (v w z : Fin N) (h : (min v z, max v z) = (min w z, max w z)) : v = w := by
  simp only [Prod.mk.injEq] at h
  apply Fin.ext
  have h1 := congrArg Fin.val h.1
  have h2 := congrArg Fin.val h.2
  rw [Fin.val_min, Fin.val_min] at h1
  rw [Fin.val_max, Fin.val_max] at h2
  omega

theorem nec_c (F : Finset (Fin N × Fin N)) (π : Fin N → Fin n)
    (hltF : ∀ e ∈ F, e.1 < e.2) (A' B : Finset (Finset (Fin N))) (hk : Keeps N F A')
    (hL : ∀ r ∈ A', r ∉ B → ∀ v w, π v = π w → (v ∈ r ↔ w ∈ r)) (x : Fin n) (z : Fin N)
    (hz : ∀ v ∈ fiberF π x, (min v z, max v z) ∈ F) (c : Bool) :
    (fiberF π x).card ≤ 2 ^ (B.filter (fun r => decide (z ∈ r) = c)).card := by
  classical
  let Bc := B.filter (fun r => decide (z ∈ r) = c)
  have hvz : ∀ v ∈ fiberF π x, v ≠ z := by
    intro v hv h
    have := hltF _ (hz v hv)
    subst h; simp at this
  let it : ∀ v ∈ fiberF π x, Item N F := fun v hv =>
    Sum.inr (⟨(min v z, max v z), hz v hv⟩, if c then (if v < z then 2 else 1) else 0)
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun v => Bc.filter (fun r => v ∈ r)) ?_ ?_
  · intro v _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro v hv w hw hvw
    simp only [Finset.mem_coe] at hv hw
    have hvw' : Bc.filter (fun r => v ∈ r) = Bc.filter (fun r => w ∈ r) := hvw
    have hπ : π v = π w := by
      simp [fiberF] at hv hw; rw [hv, hw]
    have heq := dist_items hk hltF (it v hv) (it w hw) (by
      intro r hr
      simp only [it, val]
      rw [patf_vz v z (hvz v hv), patf_vz w z (hvz w hw)]
      by_cases hrB : r ∈ B
      · by_cases hc : decide (z ∈ r) = c
        · have hrc : r ∈ Bc := Finset.mem_filter.mpr ⟨hrB, hc⟩
          have : v ∈ r ↔ w ∈ r := by
            constructor
            · intro h
              have : r ∈ Bc.filter (fun r => v ∈ r) := Finset.mem_filter.mpr ⟨hrc, h⟩
              rw [hvw'] at this; exact (Finset.mem_filter.mp this).2
            · intro h
              have : r ∈ Bc.filter (fun r => w ∈ r) := Finset.mem_filter.mpr ⟨hrc, h⟩
              rw [← hvw'] at this; exact (Finset.mem_filter.mp this).2
          simp [this]
        · have : (decide (z ∈ r) == c) = false := by cases h : decide (z ∈ r) <;> cases c <;> simp_all
          simp [this]
      · have := hL r hr hrB v w hπ
        simp [this])
    simp only [it, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at heq
    exact minmax_inj v w z (by rw [heq.1.1, heq.1.2])

end lift

end PEqualNP.Outside.L_meta_57332

open PEqualNP.Outside.L_meta_57332 in
theorem PEqualNP.Outside.L_meta_57332 :
∀ (n N : Nat) (E : Finset (Fin n × Fin n)) (F : Finset (Fin N × Fin N)) (π : Fin N → Fin n),
  E.Nonempty → F.Nonempty →
  let connected := fun (s : Nat) (G : Finset (Fin s × Fin s)) =>
    (∀ e ∈ G, e.1 < e.2) ∧
    ∀ Z : Finset (Fin s), (∀ e ∈ G, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ
  connected n E → connected N F →
  let key := fun e : Fin N × Fin N => (min (π e.1) (π e.2), max (π e.1) (π e.2))
  (∀ e ∈ F, key e ∈ E) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let keeps := fun (s : Nat) (G : Finset (Fin s × Fin s)) (A : Finset (Finset (Fin s))) =>
    let W := Finset (Fin s)
    let bit := fun (i : Fin s) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin s) (x : W) => !(bit i x)
    let same := fun (e : Fin s × Fin s) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
      G.image same ∪ G.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ G.image (fun e x => neg e.1 x && neg e.2 x) ∪
      G.image (fun e x => bit e.1 x && neg e.2 x) ∪ G.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧ C.output < L.length+C.size ∧
        C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      S.Nonempty ∧ s+3*G.card-S.card ≤ p
  ∀ A : Finset (Finset (Fin n)), keeps n E A →
    let liftRows := A.image (fun z => (Finset.univ : Finset (Fin N)).filter (fun v => π v ∈ z))
    let fiber := fun x : Fin n => (Finset.univ : Finset (Fin N)).filter (fun v => π v = x)
    (∀ e ∈ F, (fiber (π e.1)).card = 1 ∨ (fiber (π e.2)).card = 1) →
    (∀ x, 1 < (fiber x).card → ∃ z : Fin N, ∀ v ∈ fiber x, (min v z, max v z) ∈ F) →
    ∀ q : Nat,
      (∃ B : Finset (Finset (Fin N)), B.card ≤ q ∧ keeps N F (liftRows ∪ B)) ↔
      ∀ x, (fiber x).card ≤ 2^(q/2) := by
  intro n N E F π hEne hFne connected hcE hcF key hkey keeps A hA liftRows fiber hsing hcomm q
  have hkE : Keeps n E A := hA
  obtain ⟨hltE, hconnE⟩ := hcE
  obtain ⟨hltF, hconnF⟩ := hcF
  have hkey' : ∀ e ∈ F, keyF π e ∈ E := hkey
  have hfib : ∀ x, fiber x = fiberF π x := fun x => by
    ext v; simp [fiber, fiberF]
  have hsing' : ∀ e ∈ F, (fiberF π (π e.1)).card = 1 ∨ (fiberF π (π e.2)).card = 1 := by
    intro e he; rw [← hfib, ← hfib]; exact hsing e he
  constructor
  · rintro ⟨B, hBq, hkB0⟩ x
    have hkB1 : Keeps N F _ := hkB0
    have hkB : Keeps N F (A.image (liftF π) ∪ B) := by
      refine keeps_congr _ _ (fun r => ?_) hkB1
      simp only [Finset.mem_union, Finset.mem_image, liftRows]
      constructor <;> rintro (⟨a, ha, rfl⟩ | h) <;>
        first | exact Or.inr h | exact Or.inl ⟨a, ha, by ext v; simp [liftF]⟩
    rw [hfib]
    by_cases h1 : (fiberF π x).card ≤ 1
    · exact h1.trans Nat.one_le_two_pow
    have h1' : 1 < (fiber x).card := by rw [hfib]; omega
    obtain ⟨z, hz⟩ := hcomm x h1'
    have hz' : ∀ v ∈ fiberF π x, (min v z, max v z) ∈ F := fun v hv => hz v (by rw [hfib]; exact hv)
    have hL : ∀ r ∈ A.image (liftF π) ∪ B, r ∉ B → ∀ v w, π v = π w → (v ∈ r ↔ w ∈ r) := by
      intro r hr hrB v w hvw
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
        simp [mem_liftF, hvw]
      · exact absurd hr hrB
    have c0 := nec_c F π hltF _ B hkB hL x z hz' false
    have c1 := nec_c F π hltF _ B hkB hL x z hz' true
    have hsum := Finset.card_filter_add_card_filter_not (s := B) (fun r => decide (z ∈ r) = false)
    have hneg : (B.filter (fun r => ¬ decide (z ∈ r) = false)) = B.filter (fun r => decide (z ∈ r) = true) := by
      ext r; simp
    rw [hneg] at hsum
    rcases le_total (B.filter (fun r => decide (z ∈ r) = false)).card
      (B.filter (fun r => decide (z ∈ r) = true)).card with h | h
    · exact c0.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact c1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro hb0
    have hb : ∀ x, (fiberF π x).card ≤ 2 ^ (q / 2) := fun x => hfib x ▸ hb0 x
    refine ⟨rowsB π (q / 2), (rowsB_card π _).trans (by omega), ?_⟩
    suffices hK : Keeps N F (A.image (liftF π) ∪ rowsB π (q / 2)) by
      show Keeps N F _
      refine keeps_congr _ _ (fun r => ?_) hK
      simp only [Finset.mem_union, Finset.mem_image, liftRows]
      constructor <;> rintro (⟨a, ha, rfl⟩ | h) <;>
        first | exact Or.inr h | exact Or.inl ⟨a, ha, by ext v; simp [liftF]⟩
    obtain ⟨h0, h1⟩ := ends_of_keeps hkE hconnE
    have hD1E := dist_items hkE hltE
    have hD2E := dist_raw hkE hltE
    apply keeps_of_dist hconnF hFne
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨∅, h0, ?_⟩)
      ext v; simp [mem_liftF]
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ, h1, ?_⟩)
      ext v; simp [mem_liftF]
    · intro k1 k2 hag
      apply D1F π hkey' hltE hltF hsing' (q / 2) hb _ Finset.subset_union_right k1 k2 _ hag
      apply hD1E
      intro a ha
      rw [← lift_val π hkey' hltE, ← lift_val π hkey' hltE]
      exact hag _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    · intro k g hg hag
      obtain ⟨gE, hgE, hgl⟩ := lift_raw π hkey' g hg
      apply hD2E (iota π hkey' k) gE hgE
      intro a ha
      rw [← lift_val π hkey' hltE, ← hgl]
      exact hag _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
