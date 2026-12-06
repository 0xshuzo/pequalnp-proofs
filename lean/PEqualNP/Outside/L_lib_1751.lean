import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1751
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

theorem forest {α β ι γ : Type} [DecidableEq α] (A : Finset α) (φ : α → β) (x y : ι → α)
    (hx : ∀ k, x k ∈ A) (hy : ∀ k, y k ∈ A) (hφ : ∀ k, φ (x k) = φ (y k))
    (sp : ι → α → γ) (h1 : ∀ k, sp k (x k) ≠ sp k (y k))
    (h2 : ∀ k k', k ≠ k' → sp k' (x k) = sp k' (y k)) (P : Finset ι) :
    ∃ (D : Finset α) (r : α → α), (∀ a ∈ A, r a ∈ D) ∧ D.card + P.card ≤ A.card ∧
      (∀ a ∈ A, φ a = φ (r a)) ∧ ∀ a ∈ A, ∀ b ∈ A, r a = r b → ∀ k ∉ P, sp k a = sp k b := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨A, id, fun a ha => ha, by simp, fun a _ => rfl, fun a _ b _ h _ _ => by rw [show a = b from h]⟩
  | insert k P hk ih =>
    obtain ⟨D, r, hr, hcard, hφr, hsp⟩ := ih
    have huv : r (x k) ≠ r (y k) := fun e => h1 k (hsp _ (hx k) _ (hy k) e k hk)
    refine ⟨D.erase (r (y k)), fun z => if r z = r (y k) then r (x k) else r z, ?_, ?_, ?_, ?_⟩
    · intro a ha
      dsimp only
      split_ifs with h
      · exact Finset.mem_erase.mpr ⟨huv, hr _ (hx k)⟩
      · exact Finset.mem_erase.mpr ⟨h, hr a ha⟩
    · rw [Finset.card_erase_of_mem (hr _ (hy k)), Finset.card_insert_of_notMem hk]
      have := Finset.card_pos.mpr ⟨_, hr _ (hy k)⟩
      omega
    · intro a ha
      dsimp only
      split_ifs with h
      · rw [hφr a ha, h, ← hφr _ (hy k), ← hφ k, hφr _ (hx k)]
      · exact hφr a ha
    · intro a ha b hb hab k' hk'
      rw [Finset.mem_insert, not_or] at hk'
      have hkk : k ≠ k' := fun e => hk'.1 e.symm
      dsimp only at hab
      split_ifs at hab with ha' hb' hb'
      · exact hsp a ha b hb (ha'.trans hb'.symm) k' hk'.2
      · rw [hsp a ha _ (hy k) ha' k' hk'.2, ← h2 k k' hkk, hsp _ (hx k) b hb hab k' hk'.2]
      · rw [hsp a ha _ (hx k) hab k' hk'.2, h2 k k' hkk, hsp _ (hy k) b hb hb'.symm k' hk'.2]
      · exact hsp a ha b hb hab k' hk'.2

theorem beq_any (inst : DecidableEq Bool) (a b : Bool) :
    @BEq.beq Bool (@instBEqOfDecidableEq Bool inst) a b =
      @BEq.beq Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) a b := by
  cases a <;> cases b <;> simp [BEq.beq]

theorem prop1 (a1 a2 b1 b2 : Prop) (q1 : a1 → b1) (q2 : a2 → b2)
    (h : (a1 ↔ a2) ↔ (b1 ↔ b2)) : (b1 ∧ ¬a1) ↔ (b2 ∧ ¬a2) := by
  tauto

theorem cnt (b10 b01 s : Bool) (p1 p2 : Prop) (h10 : b10 = true ↔ p1 ∧ ¬p2)
    (h01 : b01 = true ↔ ¬p1 ∧ p2) (hs : s = true ↔ (p1 ↔ p2)) {inst : Decidable (s = false)} :
    b10.toNat + b01.toNat ≤ @ite _ (s = false) inst 1 0 := by
  split_ifs with h
  · subst h
    cases b10 <;> cases b01 <;> simp_all
  · have hs' : s = true := by cases s <;> simp_all
    have := hs.mp hs'
    cases b10 <;> cases b01 <;> simp_all

theorem toNat_eq (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl

theorem count {α δ : Type} [DecidableEq α] (Δ : Finset δ) (D : Finset α) (val : δ → α → Bool)
    (d B q : ℕ) (hD : D.card ≤ d)
    (hinj : ∀ a ∈ Δ, ∀ b ∈ Δ, (∀ z ∈ D, val a z = val b z) → a = b)
    (hnz : ∀ a ∈ Δ, ∃ z ∈ D, val a z = true)
    (hcol : ∀ z ∈ D, ∑ a ∈ Δ, (val a z).toNat ≤ B) :
    Δ.card * q ≤ d*B + ∑ i ∈ Finset.range d, (q-(i+1))*Nat.choose d (i+1) := by
  classical
  let s : δ → Finset α := fun a => D.filter (fun z => val a z = true)
  let g : ℕ → ℕ := fun m => if m = 0 then 0 else q - m
  have hs : ∀ a, (s a).card = ∑ z ∈ D, (val a z).toNat := by
    intro a
    simp only [s, Finset.card_filter, toNat_eq]
  have hsinj : ∀ a ∈ Δ, ∀ b ∈ Δ, s a = s b → a = b := by
    intro a ha b hb hab
    apply hinj a ha b hb
    intro z hz
    have := congrArg (fun t => z ∈ t) hab
    simp only [s, Finset.mem_filter, hz, true_and, eq_iff_iff] at this
    rw [Bool.eq_iff_iff]; exact this
  have hpos : ∀ a ∈ Δ, 0 < (s a).card := by
    intro a ha
    obtain ⟨z, hz, hv⟩ := hnz a ha
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hv⟩⟩
  have step1 : Δ.card * q ≤ ∑ a ∈ Δ, (s a).card + ∑ a ∈ Δ, g (s a).card := by
    rw [← Finset.sum_add_distrib, show Δ.card * q = ∑ a ∈ Δ, q by simp [mul_comm]]
    apply Finset.sum_le_sum
    intro a ha
    have := hpos a ha
    simp only [g]
    split_ifs <;> omega
  have step2 : ∑ a ∈ Δ, (s a).card ≤ d * B := by
    simp only [hs]
    rw [Finset.sum_comm]
    calc ∑ z ∈ D, ∑ a ∈ Δ, (val a z).toNat ≤ ∑ z ∈ D, B := Finset.sum_le_sum hcol
      _ = D.card * B := by simp
      _ ≤ d * B := Nat.mul_le_mul_right _ hD
  have step3 : ∑ a ∈ Δ, g (s a).card ≤ ∑ t ∈ D.powerset, g t.card := by
    rw [← Finset.sum_image (f := fun t : Finset α => g t.card) (fun a ha b hb h => hsinj a ha b hb h)]
    apply Finset.sum_le_sum_of_subset
    intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have step4 : ∑ t ∈ D.powerset, g t.card =
      ∑ i ∈ Finset.range D.card, (q-(i+1))*Nat.choose D.card (i+1) := by
    rw [Finset.sum_powerset_apply_card, Finset.sum_range_succ']
    simp only [g, smul_eq_mul]
    simp [mul_comm]
  have step5 : ∑ i ∈ Finset.range D.card, (q-(i+1))*Nat.choose D.card (i+1) ≤
      ∑ i ∈ Finset.range d, (q-(i+1))*Nat.choose d (i+1) := by
    calc _ ≤ ∑ i ∈ Finset.range D.card, (q-(i+1))*Nat.choose d (i+1) :=
          Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hD))
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hD)
  omega

theorem inj10 {n : ℕ} (e e' : Fin n × Fin n) (he : e.1 < e.2) (he' : e'.1 < e'.2)
    (H : ∀ x : Finset (Fin n), (e.1 ∈ x ∧ e.2 ∉ x) ↔ (e'.1 ∈ x ∧ e'.2 ∉ x)) : e = e' := by
  classical
  have n1 := Fin.ne_of_lt he
  have n2 := Fin.ne_of_lt he'
  have a := H {e.1}
  simp only [Finset.mem_singleton, true_and] at a
  have h1 : e'.1 = e.1 := (a.mp (Ne.symm n1)).1
  have b := H {e.1, e'.2}
  simp only [Finset.mem_insert, Finset.mem_singleton] at b
  have h2 : e.2 = e'.2 := by
    by_contra hc
    have := (b.mp ⟨Or.inl trivial, by rintro (h | h) <;> [exact n1 h.symm; exact hc h]⟩).2
    exact this (Or.inr trivial)
  exact Prod.ext h1.symm h2

theorem inj01 {n : ℕ} (e e' : Fin n × Fin n) (he : e.1 < e.2) (he' : e'.1 < e'.2)
    (H : ∀ x : Finset (Fin n), (e.1 ∉ x ∧ e.2 ∈ x) ↔ (e'.1 ∉ x ∧ e'.2 ∈ x)) : e = e' := by
  classical
  have n1 := Fin.ne_of_lt he
  have n2 := Fin.ne_of_lt he'
  have a := H {e.2}
  simp only [Finset.mem_singleton, and_true] at a
  have h1 : e'.2 = e.2 := by
    have := a.mp n1
    exact this.2
  have b := H {e.2, e'.1}
  simp only [Finset.mem_insert, Finset.mem_singleton] at b
  have h2 : e.1 = e'.1 := by
    by_contra hc
    have := (b.mp ⟨by rintro (h | h) <;> [exact n1 h; exact hc h], Or.inl trivial⟩).1
    exact this (Or.inr trivial)
  exact Prod.ext h2 h1.symm

theorem inj1001 {n : ℕ} (e e' : Fin n × Fin n) (he : e.1 < e.2) (he' : e'.1 < e'.2)
    (H : ∀ x : Finset (Fin n), (e.1 ∈ x ∧ e.2 ∉ x) ↔ (e'.1 ∉ x ∧ e'.2 ∈ x)) : False := by
  classical
  have n1 := Fin.ne_of_lt he
  have a := H {e.1}
  simp only [Finset.mem_singleton, true_and] at a
  have h1 : e'.2 = e.1 := (a.mp (Ne.symm n1)).2
  have b := H {e.1, e'.1}
  simp only [Finset.mem_insert, Finset.mem_singleton] at b
  have hlt : e'.1 < e.2 := lt_trans he' (h1 ▸ he)
  have := (b.mp ⟨Or.inl trivial, by
    rintro (h | h)
    · exact n1 h.symm
    · exact (Fin.ne_of_lt hlt) h.symm⟩).1
  exact this (Or.inr trivial)

end PEqualNP.Outside.L_lib_1751

open PEqualNP.Outside.L_lib_1751 PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_lib_1751 :
∀ (n c d B q : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  (∃ A : Finset W, A.card ≤ c+1+d ∧ keeps A) →
  ∀ (j : Fin c) (F : Finset (Fin n × Fin n)), F ⊆ E → (∀ e ∈ F, color e.1=j) →
  (∀ x : W, (F.filter fun e => same e x = false).card ≤ B) →
  2*F.card*q ≤ d*B + ∑ i ∈ Finset.range d, (q-(i+1))*Nat.choose d (i+1) := by
  intro n c d B q E color hlt hsurj hZ W bit neg same raw need keeps hAex j F hFE hFj hB
  obtain ⟨A, hAc, hk⟩ := hAex
  let _ : DecidableEq (W → Bool) := fun a b => Classical.propDecidable (a = b)
  have hbit : ∀ i x, bit i x = true ↔ i ∈ x := fun i x => by simp [bit]
  have hneg : ∀ i x, neg i x = true ↔ i ∉ x := fun i x => by simp [neg, bit]
  have hsame : ∀ e x, same e x = true ↔ (e.1 ∈ x ↔ e.2 ∈ x) := by
    intro e x
    have h := beq_any (fun a b => Classical.propDecidable (a = b)) (bit e.1 x) (bit e.2 x)
    have h' : same e x = (bit e.1 x == bit e.2 x) := h
    rw [h', ← hbit, ← hbit]
    cases bit e.1 x <;> cases bit e.2 x <;> simp
  have hcolE : ∀ e ∈ E, color e.2 = color e.1 := by
    intro e he
    have := (hZ (Finset.univ.filter (fun i => color i = color e.1))).mpr
      (by intro i i' h; simp [h]) e he
    simpa using this
  have rfalse : (fun _ => false) ∈ raw :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _)))
  have rtrue : (fun _ => true) ∈ raw :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have rbit : ∀ i, bit i ∈ raw := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have rsame : ∀ e ∈ E, same e ∈ raw := fun e he =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have rdiff : ∀ e ∈ E, (fun x => !(same e x)) ∈ raw := fun e he =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have memL : ∀ (S : W) (g : W → Bool), g ∈ raw ∨ g ∈ S.image neg →
      g ∈ (raw ∪ S.image neg).toList :=
    fun S g h => Finset.mem_toList.mpr (Finset.mem_union.mpr h)

  let c00 := fun (e : Fin n × Fin n) (x : W) => neg e.1 x && neg e.2 x
  let c10 := fun (e : Fin n × Fin n) (x : W) => bit e.1 x && neg e.2 x
  let c01 := fun (e : Fin n × Fin n) (x : W) => neg e.1 x && bit e.2 x
  have hv10 : ∀ e x, c10 e x = true ↔ e.1 ∈ x ∧ e.2 ∉ x := fun e x => by
    simp only [c10, Bool.and_eq_true, hbit, hneg]
  have hv01 : ∀ e x, c01 e x = true ↔ e.1 ∉ x ∧ e.2 ∈ x := fun e x => by
    simp only [c01, Bool.and_eq_true, hbit, hneg]
  let T : Finset (W → Bool) := E.image c00 ∪ E.image c10 ∪ E.image c01
  have hTcard : T.card ≤ 3 * E.card := by
    have a1 := Finset.card_union_le (E.image c00 ∪ E.image c10) (E.image c01)
    have a2 := Finset.card_union_le (E.image c00) (E.image c10)
    have a3 := Finset.card_image_le (s := E) (f := c00)
    have a4 := Finset.card_image_le (s := E) (f := c10)
    have a5 := Finset.card_image_le (s := E) (f := c01)
    show (E.image c00 ∪ E.image c10 ∪ E.image c01).card ≤ 3 * E.card
    omega
  have negL0 : ∀ i, neg i ∈ (raw ∪ (Finset.univ : W).image neg).toList := fun i =>
    memL _ _ (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have bitL0 : ∀ i, bit i ∈ (raw ∪ (Finset.univ : W).image neg).toList := fun i =>
    memL _ _ (Or.inl (rbit i))
  have hT : ∀ f ∈ T, ∃ g1 ∈ (raw ∪ (Finset.univ : W).image neg).toList,
      ∃ g2 ∈ (raw ∪ (Finset.univ : W).image neg).toList,
        f = fun x => GateOp.and.eval [g1 x, g2 x] := by
    intro f hf
    simp only [T, Finset.mem_union, Finset.mem_image] at hf
    rcases hf with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact ⟨_, negL0 e.1, _, negL0 e.2, by funext x; rw [ev_and]⟩
    · exact ⟨_, bitL0 e.1, _, negL0 e.2, by funext x; rw [ev_and]⟩
    · exact ⟨_, negL0 e.1, _, bitL0 e.2, by funext x; rw [ev_and]⟩
  have hdrop : ∀ f ∈ T, ∀ g, ((g ∈ T ∧ g ≠ f) ∨ g ∈ (raw ∪ (Finset.univ : W).image neg).toList) →
      (∀ x ∈ A, g x = f x) → False := by
    intro f hf g hg hA
    obtain ⟨C, h1, h2, h3, h4, h5⟩ := drop (memL _ _ (Or.inl rtrue)) A T hT f g hf hg hA
    have key := (hk Finset.univ C.size).1 ⟨C, h1, h2, h3, le_rfl, fun f' hf' => h5 f' (by
      simp only [need, Finset.mem_union, Finset.mem_image] at hf'
      rcases hf' with ((⟨i, -, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · exact Or.inr (negL0 i)
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c00 he)))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c10 he)))
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem c01 he)))⟩
    have hcu : (Finset.univ : Finset (Fin n)).card = n := by simp
    have := key.2
    rw [hcu] at this
    omega
  have hsepT : ∀ f ∈ T, ∀ g ∈ T, (∀ x ∈ A, f x = g x) → f = g := by
    intro f hf g hg hA
    by_contra h
    exact hdrop f hf g (Or.inl ⟨hg, Ne.symm h⟩) (fun x hx => (hA x hx).symm)
  have hnzT : ∀ f ∈ T, ∃ x ∈ A, f x = true := by
    intro f hf
    by_contra h
    push Not at h
    exact hdrop f hf (fun _ => false) (Or.inr (memL _ _ (Or.inl rfalse)))
      (fun x hx => by simpa using (h x hx).symm)

  have pairs : ∀ k : Fin c, ∃ x ∈ A, ∃ y ∈ A, (∀ i, color i = k → i ∉ x) ∧
      (∀ i, i ∈ y ↔ i ∈ x ∨ color i = k) := by
    intro k
    by_contra hno
    let S : W := Finset.univ.filter (fun i => color i ≠ k)
    have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ g ∈ (raw ∪ S.image neg).toList,
        g a = true ∧ g b = false := by
      intro a ha b hb hab
      by_cases h1 : ∃ i ∈ a, i ∉ b
      · obtain ⟨i, hia, hib⟩ := h1
        exact ⟨bit i, memL _ _ (Or.inl (rbit i)), (hbit i a).mpr hia, by
          rw [Bool.eq_false_iff]; intro h; exact hib ((hbit i b).mp h)⟩
      push Not at h1
      by_cases h2 : ∃ e ∈ E, same e a ≠ same e b
      · obtain ⟨e, he, hne⟩ := h2
        cases hsa : same e a
        · have hsb : same e b = true := by
            cases h : same e b
            · rw [hsa, h] at hne; exact absurd rfl hne
            · rfl
          exact ⟨fun x => !(same e x), memL _ _ (Or.inl (rdiff e he)), by simp [hsa], by simp [hsb]⟩
        · have hsb : same e b = false := by
            cases h : same e b
            · rfl
            · rw [hsa, h] at hne; exact absurd rfl hne
          exact ⟨same e, memL _ _ (Or.inl (rsame e he)), hsa, hsb⟩
      push Not at h2
      by_cases h3 : ∃ i ∈ b, i ∉ a ∧ color i ≠ k
      · obtain ⟨i, hib, hia, hc⟩ := h3
        refine ⟨neg i, memL _ _ (Or.inr (Finset.mem_image_of_mem _ ?_)), (hneg i a).mpr hia, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
        · rw [Bool.eq_false_iff]; intro h; exact ((hneg i b).mp h) hib
      push Not at h3
      exfalso
      apply hno
      have hclosed : ∀ e ∈ E, e.1 ∈ b.filter (fun i => i ∉ a) ↔ e.2 ∈ b.filter (fun i => i ∉ a) := by
        intro e he
        have hh : (e.1 ∈ a ↔ e.2 ∈ a) ↔ (e.1 ∈ b ↔ e.2 ∈ b) := by
          rw [← hsame, ← hsame, h2 e he]
        simp only [Finset.mem_filter]
        exact prop1 _ _ _ _ (h1 e.1) (h1 e.2) hh
      have hcl := (hZ _).mp hclosed
      obtain ⟨i0, hi0b, hi0a⟩ : ∃ i ∈ b, i ∉ a := by
        by_contra hh
        push Not at hh
        exact hab (Finset.Subset.antisymm h1 hh)
      have hc0 := h3 i0 hi0b hi0a
      have inZ : ∀ i, color i = k → i ∈ b ∧ i ∉ a := by
        intro i hi
        have := (hcl i i0 (hi.trans hc0.symm)).mpr (Finset.mem_filter.mpr ⟨hi0b, hi0a⟩)
        exact Finset.mem_filter.mp this
      refine ⟨a, ha, b, hb, fun i hi => (inZ i hi).2, fun i => ⟨fun hib => ?_, fun h => ?_⟩⟩
      · by_cases hia : i ∈ a
        · exact Or.inl hia
        · exact Or.inr (h3 i hib hia)
      · rcases h with h | h
        · exact h1 i h
        · exact (inZ i h).1
    obtain ⟨C, h1, h2, h3, h4⟩ := build (memL _ _ (Or.inl rtrue)) (memL _ _ (Or.inl rfalse)) A hsep need
    have key := (hk S C.size).1 ⟨C, h1, h2, h3, le_rfl, h4⟩
    obtain ⟨i, hi, hik⟩ := key.1 k
    exact (Finset.mem_filter.mp hi).2 hik
  choose xk hxA yk hyA hxy using pairs
  have hx0 : ∀ k i, color i = k → i ∉ xk k := fun k => (hxy k).1
  have hy0 : ∀ k i, i ∈ yk k ↔ i ∈ xk k ∨ color i = k := fun k => (hxy k).2

  let Δ : Finset ((Fin n × Fin n) × Bool) := F ×ˢ (Finset.univ : Finset Bool)
  let val : (Fin n × Fin n) × Bool → W → Bool := fun a x => cond a.2 (c10 a.1 x) (c01 a.1 x)
  have hΔ : ∀ a ∈ Δ, a.1 ∈ E ∧ color a.1.1 = j ∧ color a.1.2 = j := by
    intro a ha
    have hF : a.1 ∈ F := (Finset.mem_product.mp ha).1
    have hE := hFE hF
    exact ⟨hE, hFj _ hF, (hcolE _ hE).trans (hFj _ hF)⟩
  have valT : ∀ a ∈ Δ, val a ∈ T := by
    rintro ⟨e, b⟩ ha
    have hE := (hΔ _ ha).1
    cases b
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem c01 hE)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c10 hE))
  have valinj : ∀ a ∈ Δ, ∀ b ∈ Δ, val a = val b → a = b := by
    rintro ⟨e, b⟩ ha ⟨e', b'⟩ hb h
    have l1 := hlt _ (hΔ _ ha).1
    have l2 := hlt _ (hΔ _ hb).1
    have H : ∀ x, val (e, b) x = true ↔ val (e', b') x = true := fun x => by rw [h]
    cases b <;> cases b'
    · rw [inj01 e e' l1 l2 (fun x => by have := H x; simp only [val, cond] at this; rwa [hv01, hv01] at this)]
    · exact (inj1001 e' e l2 l1 (fun x => by
        have := H x; simp only [val, cond] at this; rw [hv01, hv10] at this; exact this.symm)).elim
    · exact (inj1001 e e' l1 l2 (fun x => by
        have := H x; simp only [val, cond] at this; rwa [hv10, hv01] at this)).elim
    · rw [inj10 e e' l1 l2 (fun x => by have := H x; simp only [val, cond] at this; rwa [hv10, hv10] at this)]
  have vtrue : ∀ a : (Fin n × Fin n) × Bool, ∀ x, val a x = true ↔
      (cond a.2 (a.1.1 ∈ x ∧ a.1.2 ∉ x) (a.1.1 ∉ x ∧ a.1.2 ∈ x) : Prop) := by
    rintro ⟨e, b⟩ x
    cases b
    · exact hv01 e x
    · exact hv10 e x
  have vzero : ∀ a ∈ Δ, val a (xk j) = false := by
    intro a ha
    obtain ⟨-, c1, c2⟩ := hΔ a ha
    rw [Bool.eq_false_iff]
    intro h
    rw [vtrue] at h
    have n1 := hx0 j _ c1
    have n2 := hx0 j _ c2
    cases hb : a.2 <;> rw [hb] at h <;> simp only [cond] at h
    · exact n2 h.2
    · exact n1 h.1
  let φ : W → ({a // a ∈ Δ} → Bool) := fun z a => val a.1 z
  have hφ : ∀ k, φ (xk k) = φ (yk k) := by
    intro k
    funext ⟨a, ha⟩
    obtain ⟨-, c1, c2⟩ := hΔ a ha
    show val a (xk k) = val a (yk k)
    rw [Bool.eq_iff_iff, vtrue, vtrue]
    by_cases hkj : k = j
    · subst hkj
      have n1 := hx0 _ _ c1
      have n2 := hx0 _ _ c2
      have m1 := (hy0 _ a.1.1).mpr (Or.inr c1)
      have m2 := (hy0 _ a.1.2).mpr (Or.inr c2)
      cases a.2
      · exact ⟨fun h => absurd h.2 n2, fun h => absurd m1 h.1⟩
      · exact ⟨fun h => absurd h.1 n1, fun h => absurd m2 h.2⟩
    · have m1 : a.1.1 ∈ yk k ↔ a.1.1 ∈ xk k := by
        rw [hy0]; constructor
        · rintro (h | h); exact h; exact absurd (c1.symm.trans h) (Ne.symm hkj)
        · exact Or.inl
      have m2 : a.1.2 ∈ yk k ↔ a.1.2 ∈ xk k := by
        rw [hy0]; constructor
        · rintro (h | h); exact h; exact absurd (c2.symm.trans h) (Ne.symm hkj)
        · exact Or.inl
      rw [m1, m2]
  let sp : Fin c → W → (Fin n → Prop) := fun k z i => color i = k ∧ i ∈ z
  have h1 : ∀ k, sp k (xk k) ≠ sp k (yk k) := by
    intro k h
    obtain ⟨i, hi⟩ := hsurj k
    have := iff_of_eq (congrFun h i)
    exact hx0 k i hi (this.mpr ⟨hi, (hy0 k i).mpr (Or.inr hi)⟩).2
  have h2 : ∀ k k', k ≠ k' → sp k' (xk k) = sp k' (yk k) := by
    intro k k' hkk
    funext i
    apply propext
    constructor
    · rintro ⟨hc, hm⟩; exact ⟨hc, (hy0 k i).mpr (Or.inl hm)⟩
    · rintro ⟨hc, hm⟩
      refine ⟨hc, ?_⟩
      rcases (hy0 k i).mp hm with h | h
      · exact h
      · exact absurd (h.symm.trans hc) hkk
  obtain ⟨D, r, hr, hcard, hφr, -⟩ := forest A φ xk yk hxA hyA hφ sp h1 h2 Finset.univ
  have hφr' : ∀ a ∈ Δ, ∀ w ∈ A, val a w = val a (r w) :=
    fun a ha w hw => congrFun (hφr w hw) ⟨a, ha⟩
  have hz0 : ∀ a ∈ Δ, val a (r (xk j)) = false := fun a ha =>
    (hφr' a ha _ (hxA j)).symm.trans (vzero a ha)
  have hD' : (D.erase (r (xk j))).card ≤ d := by
    rw [Finset.card_erase_of_mem (hr _ (hxA j))]
    have : (Finset.univ : Finset (Fin c)).card = c := by simp
    omega
  have res := count Δ (D.erase (r (xk j))) val d B q hD'
    (fun a ha b hb H => valinj a ha b hb (hsepT _ (valT a ha) _ (valT b hb) (fun w hw => by
      rw [hφr' a ha w hw, hφr' b hb w hw]
      by_cases hz : r w = r (xk j)
      · rw [hz, hz0 a ha, hz0 b hb]
      · exact H (r w) (Finset.mem_erase.mpr ⟨hz, hr w hw⟩))))
    (fun a ha => by
      obtain ⟨w, hw, hv⟩ := hnzT _ (valT a ha)
      refine ⟨r w, Finset.mem_erase.mpr ⟨fun hz => ?_, hr w hw⟩, by rw [← hφr' a ha w hw]; exact hv⟩
      have := hz0 a ha
      rw [← hz, ← hφr' a ha w hw, hv] at this
      exact absurd this (by simp))
    (fun z _ => by
      refine le_trans ?_ (hB z)
      rw [Finset.sum_product, Finset.card_filter]
      apply Finset.sum_le_sum
      intro e he
      rw [Fintype.sum_bool]
      exact cnt (c10 e z) (c01 e z) (same e z) _ _ (hv10 e z) (hv01 e z) (hsame e z))
  have hΔc : Δ.card = 2 * F.card := by
    simp [Δ, Finset.card_product, mul_comm]
  rw [hΔc] at res
  exact res
