import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2025_aux

abbrev Site (a b : Nat) := Fin a ⊕ Fin b
abbrev Pin (a b : Nat) := Site a b → Option Bool
abbrev Mask (a b : Nat) := Finset (Site a b)
abbrev Board (a b : Nat) := Finset (Fin a × Fin b)

noncomputable def pos {a b : Nat} (u : Pin a b) : Finset (Fin a) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => u (.inl i) = some true)

noncomputable def neg {a b : Nat} (u : Pin a b) : Finset (Fin b) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun j => u (.inr j) = some false)

theorem mem_pos {a b : Nat} (u : Pin a b) (i : Fin a) :
    i ∈ pos u ↔ u (.inl i) = some true := by
  simp [pos]

theorem mem_neg {a b : Nat} (u : Pin a b) (j : Fin b) :
    j ∈ neg u ↔ u (.inr j) = some false := by
  simp [neg]

def rect {a b : Nat} (D : Board a b) (u : Pin a b) :=
  (pos u).product (neg u) ⊆ D

theorem rect_iff {a b : Nat} (D : Board a b) (u : Pin a b) :
    rect D u ↔ ∀ i ∈ pos u, ∀ j ∈ neg u, (i,j) ∈ D := by
  constructor
  · exact fun h i hi j hj => h (Finset.mem_product.mpr ⟨hi,hj⟩)
  · rintro h ⟨i,j⟩ e
    exact h i (Finset.mem_product.mp e).1 j (Finset.mem_product.mp e).2

def good {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
  ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W

theorem fit_pin (q : Option Bool) (p : Prop) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (q = none ∨ q = some (decide p)) ↔
      (q = some true → p) ∧ (q = some false → ¬p) := by
  rcases q with _ | q
  · simp
  · cases q <;> by_cases h : p <;> simp [h]

theorem none_of {q : Option Bool} (ht : q ≠ some true) (hf : q ≠ some false) :
    q = none := by
  rcases q with _ | q
  · rfl
  · cases q <;> simp_all

noncomputable def low {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b := by
  classical
  exact Finset.univ.filter (fun v => match v with
    | Sum.inl i => i ∈ pos u
    | Sum.inr j => u (.inr j) = some true ∨ ∃ i ∈ pos u, (i,j) ∉ D)

noncomputable def high {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b := by
  classical
  exact Finset.univ.filter (fun v => match v with
    | Sum.inl i => u (.inl i) ≠ some false ∧ ∀ j ∈ neg u, (i,j) ∈ D
    | Sum.inr j => j ∉ neg u)

theorem low_l {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ low D u ↔ i ∈ pos u := by simp [low]

theorem low_r {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ low D u ↔ u (.inr j) = some true ∨ ∃ i ∈ pos u, (i,j) ∉ D := by
  simp [low]

theorem high_l {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ high D u ↔ u (.inl i) ≠ some false ∧ ∀ j ∈ neg u, (i,j) ∈ D := by
  simp [high]

theorem high_r {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ high D u ↔ j ∉ neg u := by simp [high]

theorem low_good {a b : Nat} {D : Board a b} {u : Pin a b} (h : rect D u) :
    good D u (low D u) := by
  refine ⟨fun v => fit_pin _ _ |>.mpr ?_, ?_⟩
  · cases v with
    | inl i => simp [low_l, mem_pos]; intro hf; simp [hf]
    | inr j =>
      rw [low_r]
      refine ⟨Or.inl, fun hf hl => ?_⟩
      obtain ht | ⟨i,hi,he⟩ := hl
      · simp [hf] at ht
      · exact he ((rect_iff D u).mp h i hi j ((mem_neg u j).mpr hf))
  · intro i j he hi
    exact (low_r D u j).mpr (Or.inr ⟨i,(low_l D u i).mp hi,he⟩)

theorem high_good {a b : Nat} {D : Board a b} {u : Pin a b} (h : rect D u) :
    good D u (high D u) := by
  refine ⟨fun v => fit_pin _ _ |>.mpr ?_, ?_⟩
  · cases v with
    | inl i =>
      rw [high_l]
      refine ⟨fun ht => ⟨by simp [ht], (rect_iff D u).mp h i ((mem_pos u i).mpr ht)⟩, ?_⟩
      exact fun hf hi => hi.1 hf
    | inr j =>
      rw [high_r, mem_neg]
      exact ⟨fun ht => by simp [ht], fun hf hn => hn hf⟩
  · intro i j he hi
    exact (high_r D u j).mpr (fun hj => he ((high_l D u i).mp hi |>.2 j hj))

theorem good_rect {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (h : good D u W) : rect D u := by
  apply (rect_iff D u).mpr
  intro i hi j hj
  by_contra he
  have hl := (fit_pin _ _).mp (h.1 (.inl i)) |>.1 ((mem_pos u i).mp hi)
  exact ((fit_pin _ _).mp (h.1 (.inr j)) |>.2 ((mem_neg u j).mp hj)) (h.2 i j he hl)

theorem low_le_high {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (h : good D u W) : low D u ⊆ W ∧ W ⊆ high D u := by
  constructor
  · intro v hv
    cases v with
    | inl i =>
      exact (fit_pin _ _).mp (h.1 _) |>.1 ((mem_pos u i).mp ((low_l D u i).mp hv))
    | inr j =>
      obtain hj | ⟨i,hi,he⟩ := (low_r D u j).mp hv
      · exact (fit_pin _ _).mp (h.1 _) |>.1 hj
      · exact h.2 i j he ((fit_pin _ _).mp (h.1 _) |>.1 ((mem_pos u i).mp hi))
  · intro v hv
    cases v with
    | inr j =>
      exact (high_r D u j).mpr (fun hj => (fit_pin _ _).mp (h.1 _) |>.2 ((mem_neg u j).mp hj) hv)
    | inl i =>
      apply (high_l D u i).mpr
      refine ⟨fun hf => (fit_pin _ _).mp (h.1 _) |>.2 hf hv, ?_⟩
      intro j hj
      by_contra he
      exact (fit_pin _ _).mp (h.1 _) |>.2 ((mem_neg u j).mp hj) (h.2 i j he hv)

noncomputable def fam {a b : Nat} (D : Board a b) (u : Pin a b) : Finset (Mask a b) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (good D u)

noncomputable def ans {a b : Nat} (D : Board a b) (u : Pin a b) : Option (Mask a b × Mask a b) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if (fam D u).Nonempty then some (
    Finset.univ.filter (fun v => ∀ W ∈ fam D u, v ∈ W),
    Finset.univ.filter (fun v => ∃ W ∈ fam D u, v ∈ W))
  else none

theorem mem_fam {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) :
    W ∈ fam D u ↔ good D u W := by simp [fam]

theorem ans_yes {a b : Nat} {D : Board a b} {u : Pin a b} (h : rect D u) :
    ans D u = some (low D u, high D u) := by
  have hl := (mem_fam D u _).mpr (low_good h)
  have hh := (mem_fam D u _).mpr (high_good h)
  unfold ans
  rw [ite_eq_left (show (fam D u).Nonempty from ⟨_,hl⟩)]
  congr 1
  apply Prod.ext
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun HV => HV _ hl, fun hv _ hW => (low_le_high ((mem_fam D u _).mp hW)).1 hv⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨W,hW,hv⟩ => (low_le_high ((mem_fam D u W).mp hW)).2 hv,
      fun hv => ⟨_,hh,hv⟩⟩

theorem ans_no {a b : Nat} {D : Board a b} {u : Pin a b} (h : ¬rect D u) :
    ans D u = none := by
  unfold ans
  apply ite_eq_right
  rintro ⟨W,hW⟩
  exact h (good_rect ((mem_fam D u W).mp hW))

theorem low_antitone {a b : Nat} {D D' : Board a b} {u : Pin a b} (h : D ⊆ D') :
    low D' u ⊆ low D u := by
  rintro (i | j) hv
  · exact (low_l D u i).mpr ((low_l D' u i).mp hv)
  · apply (low_r D u j).mpr
    rcases (low_r D' u j).mp hv with ht | ⟨i,hi,hm⟩
    · exact Or.inl ht
    · exact Or.inr ⟨i,hi,fun hi => hm (h hi)⟩

theorem high_monotone {a b : Nat} {D D' : Board a b} {u : Pin a b} (h : D ⊆ D') :
    high D u ⊆ high D' u := by
  rintro (i | j) hv
  · obtain ⟨ht,hN⟩ := (high_l D u i).mp hv
    exact (high_l D' u i).mpr ⟨ht,fun j hj => h (hN j hj)⟩
  · exact (high_r D' u j).mpr ((high_r D u j).mp hv)

def visible {a b : Nat} (H : Board a b) (u : Pin a b) (e : Fin a × Fin b) : Prop :=
  (e.1 ∈ pos u ∧ e.2 ∈ neg u) ∨
  (e.1 ∈ pos u ∧ u (.inr e.2) = none ∧ ∀ i ∈ pos u, (i,e.2) ∈ H) ∨
  (e.2 ∈ neg u ∧ u (.inl e.1) = none ∧ ∀ j ∈ neg u, (e.1,j) ∈ H)

theorem changed {a b : Nat} {H D : Board a b} {u : Pin a b} {e : Fin a × Fin b}
    (hDH : D ⊆ H) (hE : e ∈ H) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ans D u ≠ ans (insert e D) u → visible H u e := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro hd
  by_cases he : e.1 ∈ pos u ∧ e.2 ∈ neg u
  · exact Or.inl he
  have hr (h : rect (insert e D) u) : rect D u := by
    intro f hf
    rcases Finset.mem_insert.mp (h hf) with hfe | hd
    · subst f
      exact False.elim (he (Finset.mem_product.mp hf))
    · exact hd
  by_cases hdR : rect D u
  · rw [ans_yes hdR, ans_yes (fun _ hf => Finset.mem_insert_of_mem (hdR hf))] at hd
    have ht : insert e D ⊆ H := Finset.insert_subset_iff.mpr ⟨hE,hDH⟩
    have hs : D ⊆ insert e D := Finset.subset_insert _ _
    by_cases hLo : low D u ⊆ low (insert e D) u
    · have hHi : ¬high (insert e D) u ⊆ high D u := by
        intro hh
        apply hd
        rw [Finset.Subset.antisymm hLo (low_antitone hs),
          Finset.Subset.antisymm hh (high_monotone hs)]
      obtain ⟨i|j,hm,hn⟩ := Finset.not_subset.mp hHi
      · obtain ⟨hf,hall⟩ := (high_l _ _ i).mp hm
        have hw : ∃ j ∈ neg u, (i,j) ∉ D := by
          by_contra! hh
          exact hn ((high_l _ _ i).mpr ⟨hf,hh⟩)
        obtain ⟨j,hj,hmj⟩ := hw
        have hEq : (i,j) = e := (Finset.mem_insert.mp (hall j hj)).resolve_right hmj
        subst e
        exact Or.inr (Or.inr ⟨hj,none_of (fun h => he ⟨(mem_pos u i).mpr h,hj⟩) hf,
          fun j hj => ht (hall j hj)⟩)
      · exact False.elim (hn ((high_r _ _ j).mpr ((high_r _ _ j).mp hm)))
    · obtain ⟨i|j,hm,hn⟩ := Finset.not_subset.mp hLo
      · exact False.elim (hn ((low_l _ _ i).mpr ((low_l _ _ i).mp hm)))
      · obtain hP | ⟨i,hi,heD⟩ := (low_r _ _ j).mp hm
        · exact False.elim (hn ((low_r _ _ j).mpr (Or.inl hP)))
        · have hall (i' : Fin a) (hP : i' ∈ pos u) : (i',j) ∈ insert e D :=
            Classical.byContradiction (fun h => hn ((low_r _ _ j).mpr (Or.inr ⟨i',hP,h⟩)))
          have hEq : (i,j) = e := (Finset.mem_insert.mp (hall i hi)).resolve_right heD
          subst e
          exact Or.inr (Or.inl ⟨hi,none_of (fun h => hn ((low_r _ _ j).mpr (Or.inl h)))
            (fun h => he ⟨hi,(mem_neg u j).mpr h⟩), fun i hi => ht (hall i hi)⟩)
  · exact False.elim (hd ((ans_no hdR).trans (ans_no (fun h => hdR (hr h))).symm))

theorem exposed {a b : Nat} {H : Board a b} {u : Pin a b} {e : Fin a × Fin b}
    (hH : rect H u) (hE : e ∈ H) (hV : visible H u e) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∃ D ⊆ H, e ∉ D ∧ ans D u ≠ ans (insert e D) u := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let D := H.erase e
  have hnot : e ∉ D := by simp [D]
  refine ⟨D,Finset.erase_subset _ _,hnot,?_⟩
  rw [show insert e D = H from Finset.insert_erase hE, ans_yes hH]
  by_cases hr : rect D u
  · rw [ans_yes hr]
    intro heq
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ := hV
    · exact hnot (hr (Finset.mem_product.mpr ⟨h₁,h₂⟩))
    · have hl : low D u = low H u := congrArg Prod.fst (Option.some.inj heq)
      have hm : Sum.inr e.2 ∈ low D u := (low_r _ _ _).mpr (Or.inr ⟨e.1,h₁,hnot⟩)
      have hh := (low_r H u e.2).mp (hl ▸ hm)
      obtain h | ⟨i,hi,h⟩ := hh
      · simp [h₂] at h
      · exact h (h₃ i hi)
    · have hh : high D u = high H u := congrArg Prod.snd (Option.some.inj heq)
      have hm : Sum.inl e.1 ∈ high H u := (high_l _ _ _).mpr ⟨by simp [h₂],h₃⟩
      exact hnot ((high_l D u e.1).mp (hh.symm ▸ hm) |>.2 e.2 h₁)
  · rw [ans_no hr]
    simp

theorem solve {a b : Nat} (H : Board a b) (u : Pin a b) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    H.filter (fun e => ∃ D ⊆ H, e ∉ D ∧ ans D u ≠ ans (insert e D) u) =
      if rect H u then H.filter (visible H u) else ∅ := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  by_cases h : rect H u
  · rw [ite_eq_left h]
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨he,D,hD,_,hd⟩ => ⟨he,changed hD he hd⟩,
      fun ⟨he,hv⟩ => ⟨he,exposed h he hv⟩⟩
  · rw [ite_eq_right h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hf := (Finset.mem_filter.mp he)
    obtain ⟨D,hD,_,hd⟩ := hf.2
    have hD' : insert e D ⊆ H := Finset.insert_subset_iff.mpr ⟨hf.1,hD⟩
    exact hd ((ans_no (fun hr => h (hr.trans hD))).trans (ans_no (fun hr => h (hr.trans hD'))).symm)

end PEqualNP.Outside.L_lib_2025_aux

theorem PEqualNP.Outside.L_lib_2025 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b : Nat,
let L := Fin a
  let R := Fin b
  let Board := Finset (L × R)
  let Site := Sum L R
  let Mask := Finset Site
  let Pin := Site → Option Bool
  let Reply := Option (Mask × Mask)
  let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
  ∀ (H : Board) (u : Pin),
let P := (Finset.univ : Finset L).filter (fun i => u (Sum.inl i) = some true)
  let N := (Finset.univ : Finset R).filter (fun j => u (Sum.inr j) = some false)
  let essential := H.filter (fun h => ∃ D ⊆ H, h ∉ D ∧ ans D u ≠ ans (insert h D) u)
  let visible := H.filter (fun h =>
  (h.1 ∈ P ∧ h.2 ∈ N) ∨
  (h.1 ∈ P ∧ u (Sum.inr h.2) = none ∧ ∀ i ∈ P, (i,h.2) ∈ H) ∨
  (h.2 ∈ N ∧ u (Sum.inl h.1) = none ∧ ∀ j ∈ N, (h.1,j) ∈ H))
  essential = if P.product N ⊆ H then visible else ∅ := by
  intro a b
  dsimp only
  intro H u
  exact PEqualNP.Outside.L_lib_2025_aux.solve H u
