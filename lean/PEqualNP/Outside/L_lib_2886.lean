import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2886_aux

def med (m a b c : Fin 3) : Fin 3 :=
  if a = b ∨ a = c then a else if b = c then b else m

def turn (q : Bool) (a : Fin 3) : Fin 3 := if q then a + 1 else a

def Ok {P : Type} (H : Finset (P × Fin 3)) (m : P → Fin 3)
    (i j : P) (f : Fin 3 → Fin 3) : Prop :=
  ∃ T : Fin 3 → Fin 3 → Prop, (∀ a, T a (f a)) ∧
    (∀ a y, T a y → y ≠ f a → (i,a) ∈ H ∨ (j,y) ∈ H) ∧
    ∀ a c d x y z, T a x → T c y → T d z →
      T (med (m i) a c d) (med (m j) x y z)

def repair (q : Bool) (s t a b : Fin 3) : Prop := b = turn q a ∨ (a = s ∧ b = t)

lemma repair_closed : ∀ q s t a c d x y z,
    repair q s t a x → repair q s t c y → repair q s t d z →
      repair q s t (med s a c d) (med t x y z) := by
  unfold repair
  decide +kernel

lemma allow {P : Type} {H : Finset (P × Fin 3)} {m : P → Fin 3} (i j : P) (q : Bool)
    (h : m j = turn q (m i) ∨ (i,m i) ∈ H ∨ (j,m j) ∈ H) : Ok H m i j (turn q) := by
  refine ⟨repair q (m i) (m j), fun a => Or.inl rfl, ?_, repair_closed q (m i) (m j)⟩
  intro a y hy ne
  obtain ⟨rfl,rfl⟩ := hy.resolve_left ne
  exact h.resolve_left ne

lemma med_image : ∀ q m, med m (turn q 0) (turn q 1) (turn q 2) = m := by decide +kernel

lemma forced {P : Type} {H : Finset (P × Fin 3)} {m : P → Fin 3} {i j : P}
    (q : Bool) (h : Ok H m i j (turn q))
    (hi : ∀ a, (i,a) ∉ H) (hj : ∀ y, (j,y) ∉ H) : m j = turn q (m i) := by
  obtain ⟨T, ht, extra, closed⟩ := h
  have this := closed 0 1 2 (turn q 0) (turn q 1) (turn q 2) (ht 0) (ht 1) (ht 2)
  rw [med_image q, show med (m i) 0 1 2 = m i from med_image false _] at this
  by_contra ne
  exact (extra _ _ this ne).elim (hi _) (hj _)

lemma no_fixed : ∀ m : Fin 3, m ≠ m + 1 := by decide +kernel

end PEqualNP.Outside.L_lib_2886_aux

theorem PEqualNP.Outside.L_lib_2886 :
    ∀ n : Nat, let I := Fin n
  let C := Fin 3
  let P := Sum I (I × I)
  let med := fun (m a b c : C) => if a = b ∨ a = c then a else if b = c then b else m
  ∀ (E : Finset (I × I)), (∀ e ∈ E, e.1 < e.2) → ∀ b : Nat,
    (∃ D : Finset I, D.card ≤ b ∧ ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) ↔
    ∃ (H : Finset (P × C)) (m : P → C), H.card ≤ b ∧
      let ok := fun (i j : P) (f : C → C) =>
        ∃ T : C → C → Prop, (∀ a, T a (f a)) ∧
          (∀ a y, T a y → y ≠ f a → (i,a) ∈ H ∨ (j,y) ∈ H) ∧
          ∀ a c d x y z, T a x → T c y → T d z →
            T (med (m i) a c d) (med (m j) x y z)
      ∀ e ∈ E, ok (Sum.inl e.1) (Sum.inl e.2) id ∧
        ok (Sum.inl e.2) (Sum.inr e) id ∧
        ok (Sum.inr e) (Sum.inl e.1) (fun a => a + 1) := by
  intro n I C P med E _ b
  constructor
  · rintro ⟨D, size, cover⟩
    let H : Finset (P × C) := D.image (fun v => (Sum.inl v, 0))
    let m : P → C := Sum.elim (fun _ => 0) (fun e => if e.1 ∈ D then 0 else 2)
    have mark {v : I} (hv : v ∈ D) : (Sum.inl v, (0:C)) ∈ H := Finset.mem_image_of_mem _ hv
    refine ⟨H, m, Finset.card_image_le.trans size, ?_⟩
    intro _ok e he
    refine ⟨PEqualNP.Outside.L_lib_2886_aux.allow (Sum.inl e.1) (Sum.inl e.2) false (Or.inl rfl), ?_, ?_⟩
    · apply PEqualNP.Outside.L_lib_2886_aux.allow (Sum.inl e.2) (Sum.inr e) false
      by_cases h : e.1 ∈ D
      · left
        simp [m, h, PEqualNP.Outside.L_lib_2886_aux.turn]
      · exact Or.inr (Or.inl (mark ((cover e he).resolve_left h)))
    · apply PEqualNP.Outside.L_lib_2886_aux.allow (Sum.inr e) (Sum.inl e.1) true
      by_cases h : e.1 ∈ D
      · exact Or.inr (Or.inr (mark h))
      · left
        simp [m, h, PEqualNP.Outside.L_lib_2886_aux.turn] <;> rfl
  · rintro ⟨H, m, size, rules⟩
    let source : P → I := Sum.elim id Prod.fst
    let D := H.image (fun p => source p.1)
    have no {v : P} (hv : source v ∉ D) (a : C) : (v,a) ∉ H :=
      fun h => hv (Finset.mem_image_of_mem _ h)
    refine ⟨D, Finset.card_image_le.trans size, ?_⟩
    intro e he
    by_cases hu : e.1 ∈ D
    · exact Or.inl hu
    by_cases hv : e.2 ∈ D
    · exact Or.inr hv
    exfalso
    have hu' := no (v := Sum.inl e.1) hu
    have hv' := no (v := Sum.inl e.2) hv
    have hw' := no (v := Sum.inr e) hu
    obtain ⟨h₁,h₂,h₃⟩ := rules e he
    have eq₁ : m (Sum.inl e.2) = m (Sum.inl e.1) :=
      PEqualNP.Outside.L_lib_2886_aux.forced false h₁ hu' hv'
    have eq₂ : m (Sum.inr e) = m (Sum.inl e.2) :=
      PEqualNP.Outside.L_lib_2886_aux.forced false h₂ hv' hw'
    have eq₃ : m (Sum.inl e.1) = m (Sum.inr e) + 1 :=
      PEqualNP.Outside.L_lib_2886_aux.forced true h₃ hw' hu'
    rw [eq₂, eq₁] at eq₃
    exact PEqualNP.Outside.L_lib_2886_aux.no_fixed _ eq₃
