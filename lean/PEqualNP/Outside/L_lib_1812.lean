import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1812

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem wiresSnoc (G : List Gate) (g : Gate) (o o' : Nat) (x : List Bool) :
    Circuit.wires ⟨G ++ [g], o⟩ x = Circuit.wires ⟨G, o'⟩ x ++
      [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨G, o'⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wiresNil (o : Nat) (x : List Bool) : Circuit.wires ⟨[], o⟩ x = x := by
  simp [Circuit.wires]

theorem wiresLen (G : List Gate) (o : Nat) (x : List Bool) :
    (Circuit.wires ⟨G, o⟩ x).length = x.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [wiresNil]
  | append_singleton G g ih => rw [wiresSnoc G g o o, List.length_append, ih]; simp; omega

theorem wiresPre (G G' : List Gate) (o : Nat) (x : List Bool) :
    ∃ t, Circuit.wires ⟨G ++ G', o⟩ x = Circuit.wires ⟨G, o⟩ x ++ t := by
  induction G' using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton G' g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨G ++ G', o⟩ x).getD i false)], ?_⟩
    rw [← List.append_assoc, wiresSnoc _ g o o, ht, List.append_assoc]

theorem getDPre {l t : List Bool} {j : Nat} (h : j < l.length) : (l ++ t).getD j false = l.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem wiresInput (C : Circuit) (x : List Bool) (j : Nat) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  obtain ⟨G, o⟩ := C
  obtain ⟨t, ht⟩ := wiresPre [] G o x
  simp only [List.nil_append] at ht
  rw [ht, wiresNil, getDPre hj]

theorem mapGetD {X : Type} (L : List (X → Bool)) (x : X) (j : Nat) (hj : j < L.length) :
    (L.map (fun g => g x)).getD j false = L[j] x := by
  simp [List.getD_eq_getElem?_getD, hj]

def val {X : Type} (L : List (X → Bool)) (G : List Gate) (j : Nat) (x : X) : Bool :=
  (Circuit.wires ⟨G, 0⟩ (L.map (fun g => g x))).getD j false

def Has {X : Type} (L : List (X → Bool)) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ j < L.length + G.length, ∀ x, val L G j x = f x

def Good {X : Type} (L : List (X → Bool)) (G : List Gate) : Prop :=
  Monotone2 ⟨G, 0⟩ ∧ NestedCover.ReadsBack L.length ⟨G, 0⟩

theorem hasInput {X : Type} {L : List (X → Bool)} {f : X → Bool} (G : List Gate) (hf : f ∈ L) : Has L G f := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  refine ⟨j, by omega, fun x => ?_⟩
  simp only [val]
  rw [wiresInput _ _ _ (by simpa using hj), mapGetD _ _ _ hj]

theorem hasMono {X : Type} {L : List (X → Bool)} {G : List Gate} {f : X → Bool} (h : Has L G f) (G' : List Gate) :
    Has L (G ++ G') f := by
  obtain ⟨j, hj, hv⟩ := h
  refine ⟨j, by simp; omega, fun x => ?_⟩
  obtain ⟨t, ht⟩ := wiresPre G G' 0 (L.map (fun g => g x))
  simp only [val] at hv ⊢
  rw [ht, getDPre (by rw [wiresLen]; simpa using hj)]
  exact hv x

theorem hasEq {X : Type} {L : List (X → Bool)} {G : List Gate} {f f' : X → Bool} (h : Has L G f)
    (he : ∀ x, f x = f' x) : Has L G f' := by
  obtain ⟨j, hj, hv⟩ := h
  exact ⟨j, hj, fun x => (hv x).trans (he x)⟩

theorem valNew {X : Type} (L : List (X → Bool)) (G : List Gate) (g : Gate) (x : X) :
    val L (G ++ [g]) (L.length + G.length) x = g.op.eval (g.inputs.map fun i => val L G i x) := by
  simp only [val]
  rw [wiresSnoc G g 0 0]
  have lx := wiresLen G 0 (L.map (fun g => g x))
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [lx])]
  simp [lx]

theorem gateStep {X : Type} {L : List (X → Bool)} {G : List Gate} {f f' : X → Bool} (op : GateOp)
    (hop : op = .and ∨ op = .or) (hG : Good L G) (h1 : Has L G f) (h2 : Has L G f') :
    ∃ g, Good L (G ++ [g]) ∧ Has L (G ++ [g]) (fun x => op.eval [f x, f' x]) := by
  obtain ⟨a, ha, hav⟩ := h1
  obtain ⟨b, hb, hbv⟩ := h2
  refine ⟨⟨op, [a, b]⟩, ⟨?_, ?_⟩, ⟨L.length + G.length, by simp, fun x => ?_⟩⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hG.1 g' h
    · simp only [List.mem_singleton] at h
      subst h
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < G.length
    · have : NestedCover.gateAt ⟨G ++ [⟨op, [a, b]⟩], 0⟩ j = NestedCover.gateAt ⟨G, 0⟩ j := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [this] at hi
      exact hG.2 j hlt i hi
    · have hj' : j = G.length := by omega
      subst hj'
      have : NestedCover.gateAt ⟨G ++ [⟨op, [a, b]⟩], 0⟩ G.length = ⟨op, [a, b]⟩ := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD]
      rw [this] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · rw [valNew]
    simp [hav, hbv]

theorem andStep {X : Type} {L : List (X → Bool)} {G : List Gate} {f f' : X → Bool}
    (hG : Good L G) (h1 : Has L G f) (h2 : Has L G f') :
    ∃ g, Good L (G ++ [g]) ∧ Has L (G ++ [g]) (fun x => f x && f' x) := by
  obtain ⟨g, hg, hh⟩ := gateStep .and (Or.inl rfl) hG h1 h2
  exact ⟨g, hg, hasEq hh (fun x => by simp [GateOp.eval])⟩

theorem orStep {X : Type} {L : List (X → Bool)} {G : List Gate} {f f' : X → Bool}
    (hG : Good L G) (h1 : Has L G f) (h2 : Has L G f') :
    ∃ g, Good L (G ++ [g]) ∧ Has L (G ++ [g]) (fun x => f x || f' x) := by
  obtain ⟨g, hg, hh⟩ := gateStep .or (Or.inr rfl) hG h1 h2
  exact ⟨g, hg, hasEq hh (fun x => by simp [GateOp.eval])⟩

theorem goodNil {X : Type} (L : List (X → Bool)) : Good L [] :=
  ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

def Ext {X : Type} (L : List (X → Bool)) (f : X → Bool) : Prop :=
  ∀ G, Good L G → ∃ G', Good L (G ++ G') ∧ Has L (G ++ G') f

theorem extInput {X : Type} {L : List (X → Bool)} {f : X → Bool} (hf : f ∈ L) : Ext L f :=
  fun G hG => ⟨[], by simpa using hG, hasInput _ hf⟩

theorem extEq {X : Type} {L : List (X → Bool)} {f f' : X → Bool} (h : Ext L f)
    (he : ∀ x, f x = f' x) : Ext L f' := by
  intro G hG
  obtain ⟨G', h1, h2⟩ := h G hG
  exact ⟨G', h1, hasEq h2 he⟩

theorem extAnd {X : Type} {L : List (X → Bool)} {f f' : X → Bool} (h1 : Ext L f) (h2 : Ext L f') :
    Ext L (fun x => f x && f' x) := by
  intro G hG
  obtain ⟨G1, g1, a1⟩ := h1 G hG
  obtain ⟨G2, g2, a2⟩ := h2 _ g1
  obtain ⟨g, gg, ag⟩ := andStep g2 (hasMono a1 G2) a2
  exact ⟨G1 ++ G2 ++ [g], by simpa using gg, by simpa using ag⟩

theorem extOr {X : Type} {L : List (X → Bool)} {f f' : X → Bool} (h1 : Ext L f) (h2 : Ext L f') :
    Ext L (fun x => f x || f' x) := by
  intro G hG
  obtain ⟨G1, g1, a1⟩ := h1 G hG
  obtain ⟨G2, g2, a2⟩ := h2 _ g1
  obtain ⟨g, gg, ag⟩ := orStep g2 (hasMono a1 G2) a2
  exact ⟨G1 ++ G2 ++ [g], by simpa using gg, by simpa using ag⟩

theorem extAll {X : Type} [DecidableEq (X → Bool)] {L : List (X → Bool)} (F : Finset (X → Bool))
    (h : ∀ f ∈ F, Ext L f) : ∃ G, Good L G ∧ ∀ f ∈ F, Has L G f := by
  induction F using Finset.induction_on with
  | empty => exact ⟨[], goodNil L, by simp⟩
  | insert a F ha ih =>
    obtain ⟨G, hG, hF⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
    obtain ⟨G', g', a'⟩ := h a (Finset.mem_insert_self _ _) G hG
    refine ⟨G ++ G', g', fun f hf => ?_⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact a'
    · exact hasMono (hF f hf) G'

theorem extBigOr {X ι : Type} [DecidableEq ι] {L : List (X → Bool)} (hfalse : (fun _ => false) ∈ L)
    (w : ι → X → Bool) (J : Finset ι) (h : ∀ j ∈ J, Ext L (w j)) :
    Ext L (fun x => decide (∃ j ∈ J, w j x = true)) := by
  induction J using Finset.induction_on with
  | empty => exact extEq (extInput hfalse) (fun x => by simp)
  | insert a J ha ih =>
    have := extOr (h a (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    refine extEq this (fun x => ?_)
    by_cases hw : w a x = true
    · simp [hw]
    · simp [hw]

theorem buildFin {X : Type} [DecidableEq (X → Bool)] {L : List (X → Bool)} (T : Finset (X → Bool))
    (h : ∀ t ∈ T, ∃ f ∈ L, ∃ f' ∈ L, ∀ x, t x = (f x && f' x)) :
    ∃ G, Good L G ∧ G.length = T.card ∧ ∀ t ∈ T, Has L G t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], goodNil L, rfl, by simp⟩
  | insert a T ha ih =>
    obtain ⟨G, hG, hl, hT⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    obtain ⟨f, hf, f', hf', he⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨g, gg, ag⟩ := andStep hG (hasInput G hf) (hasInput G hf')
    refine ⟨G ++ [g], gg, by simp [hl, Finset.card_insert_of_notMem ha], fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hasEq ag (fun x => (he x).symm)
    · exact hasMono (hT t ht) _

def res {W : Type} (A : Finset W) (f : W → Bool) : {x // x ∈ A} → Bool := fun x => f x.1

theorem toKeeps {W : Type} (A : Finset W) (L : List (W → Bool)) (hL : L ≠ [])
    (need : Finset (W → Bool)) (G : List Gate)
    (hG : Good (L.map (res A)) G) (hh : ∀ f ∈ need, Has (L.map (res A)) G (res A f)) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ G.length ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  refine ⟨⟨G, 0⟩, hG.1, by simpa using hG.2, ?_, le_refl _, fun f hf => ?_⟩
  · have : 0 < L.length := List.length_pos_of_ne_nil hL
    simp [Circuit.size]; omega
  · obtain ⟨j, hj, hv⟩ := hh f hf
    refine ⟨j, by simpa [Circuit.size] using hj, fun x hx => ?_⟩
    have := hv ⟨x, hx⟩
    simp only [val, res, List.map_map] at this
    exact this

theorem boolFlip : ∀ a b c d : Bool,
    (!a).toNat + (!b).toNat = (!c).toNat + (!d).toNat → a.toNat + b.toNat = c.toNat + d.toNat := by
  decide

theorem boolSwap : ∀ a b c d : Bool,
    a.toNat + b.toNat = c.toNat + d.toNat → (a && !c) = (d && !b) := by
  decide

theorem boolDouble : ∀ a c d : Bool, a.toNat + a.toNat = c.toNat + d.toNat → a = c := by
  decide

theorem boolCancelL : ∀ a b d : Bool, a.toNat + b.toNat = a.toNat + d.toNat → b = d := by
  decide

theorem boolCancelR : ∀ a b c : Bool, a.toNat + b.toNat = c.toNat + b.toNat → a = c := by
  decide

theorem boolDiag : ∀ a b : Bool, (a && !b) = true → a ≠ b := by
  decide

theorem combi {n : ℕ} (hn : 2 ≤ n) (dec : ∀ P : Prop, Decidable P) (A : Finset (Finset (Fin n)))
    (bit : Fin n → Finset (Fin n) → Bool)
    (hbit : ∀ i x, bit i x = true ↔ i ∈ x) (h0 : ∅ ∈ A)
    (hnz : ∀ a b : Fin n, a ≠ b → ∃ x ∈ A, (bit a x && !bit b x) = true)
    (hsep : ∀ a b c d : Fin n, a ≠ b → c ≠ d → a ≠ c →
      ∃ x ∈ A, (bit a x && !bit b x) ≠ (bit c x && !bit d x))
    (pivot : Fin n) :
    letI : ∀ Q : Prop, Decidable Q := dec
    ∃ R : Finset (Finset (Fin n)),
    (∀ x ∈ R, x.Nonempty ∧ pivot ∉ x ∧ (x ∈ A ∨ xᶜ ∈ A)) ∧
    (∀ x ∈ A, x = ∅ ∨ x = Finset.univ ∨ x ∈ R ∨ xᶜ ∈ R) ∧
    2*R.card+2 = A.card+(A.filter (fun x => xᶜ ∉ A)).card ∧
    ∀ i j k l : Fin n, (∀ x ∈ R,
      (bit i x).toNat + (bit j x).toNat = (bit k x).toNat + (bit l x).toNat) →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  letI : ∀ Q : Prop, Decidable Q := dec
  have hcb : ∀ i x, bit i xᶜ = !bit i x := by
    intro i x
    cases h : bit i x
    · have : i ∉ x := fun hi => by simp [(hbit i x).2 hi] at h
      simpa [hbit] using this
    · have : i ∈ x := (hbit i x).1 h
      simp [Bool.eq_false_iff, hbit, this]
  let nm : Finset (Fin n) → Finset (Fin n) := fun x => if pivot ∈ x then xᶜ else x
  let R := (A.filter (fun x => x ≠ ∅ ∧ x ≠ Finset.univ)).image nm
  have memR : ∀ y, y ∈ R ↔ ∃ x ∈ A, x ≠ ∅ ∧ x ≠ Finset.univ ∧ nm x = y := by
    intro y; simp [R, and_assoc]
  have hu : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : (⟨0, hn0⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ _
    simp at this
  have nmP : ∀ x, pivot ∉ nm x := by
    intro x; by_cases hp : pivot ∈ x
    · simp [nm, hp]
    · simp [nm, hp]
  have nmC : ∀ x, nm x = x ∨ nm x = xᶜ := by
    intro x; by_cases hp : pivot ∈ x
    · right; simp [nm, hp]
    · left; simp [nm, hp]
  have Rprop : ∀ y ∈ R, y ≠ ∅ ∧ pivot ∉ y ∧ (y ∈ A ∨ yᶜ ∈ A) := by
    intro y hy
    obtain ⟨x, hx, h1, h2, rfl⟩ := (memR y).1 hy
    refine ⟨?_, nmP x, ?_⟩
    · rcases nmC x with h | h <;> rw [h]
      · exact h1
      · intro he; exact h2 ((Finset.compl_eq_empty_iff x).1 he)
    · rcases nmC x with h | h <;> rw [h]
      · exact Or.inl hx
      · right; simpa using hx
  refine ⟨R, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := Rprop x hx
    exact ⟨Finset.nonempty_iff_ne_empty.2 a, b, c⟩
  · by_cases h1 : x = ∅
    · exact Or.inl h1
    by_cases h2 : x = Finset.univ
    · exact Or.inr (Or.inl h2)
    have : nm x ∈ R := (memR _).2 ⟨x, hx, h1, h2, rfl⟩
    rcases nmC x with h | h <;> rw [h] at this
    · exact Or.inr (Or.inr (Or.inl this))
    · exact Or.inr (Or.inr (Or.inr this))
  ·
    let A' := A ∪ A.image compl
    have c1 : A'.card = A.card + (A.filter (fun x => xᶜ ∉ A)).card := by
      have hsub : A ⊆ A' := Finset.subset_union_left
      have e : A' \ A = (A.filter (fun x => xᶜ ∉ A)).image compl := by
        ext y
        simp only [A', Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨h | ⟨x, hx, rfl⟩, hn⟩
          · exact absurd h hn
          · exact ⟨x, ⟨hx, hn⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
          exact ⟨Or.inr ⟨x, hx, rfl⟩, hn⟩
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [e, Finset.card_image_of_injective _ compl_injective] at this
      rw [← this, Nat.add_comm]
    have c2 : A' = insert ∅ (insert Finset.univ (R ∪ R.image compl)) := by
      ext y
      simp only [A', Finset.mem_union, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro (hy | ⟨x, hx, rfl⟩)
        · by_cases h1 : y = ∅
          · exact Or.inl h1
          by_cases h2 : y = Finset.univ
          · exact Or.inr (Or.inl h2)
          have : nm y ∈ R := (memR _).2 ⟨y, hy, h1, h2, rfl⟩
          rcases nmC y with h | h <;> rw [h] at this
          · exact Or.inr (Or.inr (Or.inl this))
          · exact Or.inr (Or.inr (Or.inr ⟨_, this, compl_compl y⟩))
        · by_cases h1 : x = ∅
          · subst h1; right; left; simp
          by_cases h2 : x = Finset.univ
          · subst h2; left; simp
          have : nm x ∈ R := (memR _).2 ⟨x, hx, h1, h2, rfl⟩
          rcases nmC x with h | h <;> rw [h] at this
          · exact Or.inr (Or.inr (Or.inr ⟨_, this, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl this))
      · rintro (rfl | rfl | hy | ⟨x, hx, rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨∅, h0, by simp⟩
        · rcases (Rprop y hy).2.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨_, h, compl_compl y⟩
        · rcases (Rprop x hx).2.2 with h | h
          · exact Or.inr ⟨x, h, rfl⟩
          · exact Or.inl h
    have d1 : Disjoint R (R.image compl) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
      apply (Rprop _ hy).2.1
      have := (Rprop x hx).2.1
      simpa using this
    have n1 : Finset.univ ∉ R ∪ R.image compl := by
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact (Rprop _ h).2.1 (Finset.mem_univ _)
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.1 h
        exact (Rprop _ hx).1 ((Finset.compl_eq_univ_iff x).1 he)
    have n0 : (∅ : Finset (Fin n)) ∉ insert Finset.univ (R ∪ R.image compl) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hu h
      rcases Finset.mem_union.1 h with h | h
      · exact (Rprop _ h).1 rfl
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.1 h
        exact (Rprop _ hx).2.1 (by rw [(Finset.compl_eq_empty_iff x).1 he]; exact Finset.mem_univ _)
    have c3 : A'.card = 2 * R.card + 2 := by
      rw [c2, Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
        Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ compl_injective]
      ring
    rw [← c3, c1]
  ·
    intro i j k l hR
    have hA : ∀ x ∈ A, (bit i x).toNat + (bit j x).toNat = (bit k x).toNat + (bit l x).toNat := by
      intro x hx
      by_cases h1 : x = ∅
      · subst h1
        have : ∀ t, bit t ∅ = false := fun t => by
          rw [Bool.eq_false_iff]; intro h; simpa using (hbit t ∅).1 h
        simp [this]
      by_cases h2 : x = Finset.univ
      · subst h2
        have : ∀ t, bit t Finset.univ = true := fun t => (hbit t _).2 (Finset.mem_univ _)
        simp [this]
      have hm : nm x ∈ R := (memR _).2 ⟨x, hx, h1, h2, rfl⟩
      have := hR _ hm
      rcases nmC x with h | h <;> rw [h] at this
      · exact this
      · simp only [hcb] at this
        exact boolFlip _ _ _ _ this
    have eqPair : ∀ p q : Fin n, p ≠ q → (∀ x ∈ A, bit p x = bit q x) → False := by
      intro p q hpq he
      obtain ⟨x, hx, hv⟩ := hnz p q hpq
      exact boolDiag _ _ hv (he x hx)
    by_contra hne
    by_cases hik : i = k
    · subst hik
      apply eqPair j l (fun h => hne (Or.inl ⟨rfl, h⟩))
      intro x hx; exact boolCancelL _ _ _ (hA x hx)
    by_cases hil : i = l
    · subst hil
      apply eqPair j k (fun h => hne (Or.inr ⟨rfl, h⟩))
      intro x hx; have := hA x hx; rw [Nat.add_comm (bit k x).toNat] at this
      exact boolCancelL _ _ _ this
    by_cases hjk : j = k
    · subst hjk
      apply eqPair i l hil
      intro x hx; have := hA x hx; rw [Nat.add_comm (bit i x).toNat] at this
      exact boolCancelL _ _ _ this
    by_cases hjl : j = l
    · subst hjl
      apply eqPair i k hik
      intro x hx; exact boolCancelR _ _ _ (hA x hx)
    by_cases hij : i = j
    · subst hij
      apply eqPair i k hik
      intro x hx; exact boolDouble _ _ _ (hA x hx)
    by_cases hkl : k = l
    · subst hkl
      apply eqPair k i (Ne.symm hik)
      intro x hx; exact boolDouble _ _ _ (hA x hx).symm
    obtain ⟨x, hx, hv⟩ := hsep i k l j hik (Ne.symm hjl) hil
    exact hv (boolSwap _ _ _ _ (hA x hx))

theorem arA (n e s : ℕ) (he : 1 ≤ e) (hs : s = n) (h : n + 3 * e - s ≤ 3 * e - 1) : False := by
  omega

theorem arB (a b c : ℕ) (h1 : a = b - 1) (hb : 1 ≤ b) (h2 : b ≤ c) : a + 1 ≤ c := by omega

theorem arC (a b c d : ℕ) (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ d) : a + 1 ≤ d := by omega

theorem arD (a b c e : ℕ) (h1 : a ≤ b) (h2 : b = c) (h3 : c + 1 ≤ e) : a ≤ e - 1 := by omega

theorem ar3 (a b c d : ℕ) (h1 : a ≤ b + c + d) (hb : b ≤ e) (hc : c ≤ e) (hd : d ≤ e) :
    a ≤ 3 * e := by omega

end PEqualNP.Outside.L_lib_1812

open PEqualNP.Outside.L_lib_1812 in
theorem PEqualNP.Outside.L_lib_1812 :
∀ (n : Nat), 2 ≤ n →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
  let color : Fin n → Fin 1 := fun _ => 0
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
  ∀ A : Finset W, keeps A → ∀ pivot : Fin n, ∃ R : Finset W,
    (∀ x ∈ R, x.Nonempty ∧ pivot ∉ x ∧ (x ∈ A ∨ xᶜ ∈ A)) ∧
    (∀ x ∈ A, x = ∅ ∨ x = Finset.univ ∨ x ∈ R ∨ xᶜ ∈ R) ∧
    2*R.card+2 = A.card+(A.filter (fun x => xᶜ ∉ A)).card ∧
    ∀ i j k l : Fin n, (∀ x ∈ R,
      (bit i x).toNat + (bit j x).toNat = (bit k x).toNat + (bit l x).toNat) →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  intro n hn E color W bit neg same raw need keeps A hA pivot
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hbit : ∀ i x, bit i x = true ↔ i ∈ x := fun i x => by simp [bit]
  have hE : ∀ a b : Fin n, (a, b) ∈ E ↔ a < b := fun a b => by simp [E]
  have hfalseR : (fun _ => false) ∈ raw := by simp [raw]
  have hbitR : ∀ i, bit i ∈ raw := fun i => by simp [raw]
  have hxorR : ∀ i j : Fin n, i ≠ j → ∃ g ∈ raw, ∀ x, (g x = true ↔ (i ∈ x ↔ j ∉ x)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨fun x => !(same (i, j) x), ?_, fun x => ?_⟩
      · simp only [raw, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨(i, j), (hE i j).2 h, rfl⟩
      · by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;> simp [same, bit, hi, hj]
    · refine ⟨fun x => !(same (j, i) x), ?_, fun x => ?_⟩
      · simp only [raw, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨(j, i), (hE j i).2 h, rfl⟩
      · by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;> simp [same, bit, hi, hj]

  have h0 : ∅ ∈ A := by
    by_contra h0
    have hk := hA ∅
    let L := (raw ∪ (∅ : W).image neg).toList
    have memL : ∀ g ∈ raw, g ∈ L := fun g hg => Finset.mem_toList.2 (Finset.mem_union_left _ hg)
    let L' := L.map (res A)
    have inL' : ∀ g ∈ raw, Ext L' (res A g) := fun g hg => extInput (List.mem_map_of_mem (memL g hg))
    have eb : ∀ i, Ext L' (res A (bit i)) := fun i => inL' _ (hbitR i)
    have ex : ∀ i j : Fin n, i ≠ j → Ext L' (fun x => decide (i ∈ x.1 ↔ j ∉ x.1)) := by
      intro i j hij
      obtain ⟨g, hg, he⟩ := hxorR i j hij
      refine extEq (inL' g hg) (fun x => ?_)
      rw [Bool.eq_iff_iff]
      show g x.1 = true ↔ _
      rw [he x.1]
      by_cases hi : i ∈ x.1 <;> by_cases hj : j ∈ x.1 <;> simp [hi, hj]
    have en : ∀ i, Ext L' (res A (neg i)) := by
      intro i
      have := extBigOr (List.mem_map_of_mem (memL _ hfalseR))
        (fun j (x : {x // x ∈ A}) => decide (i ∈ x.1 ↔ j ∉ x.1) && bit j x.1) (Finset.univ.erase i)
        (fun j hj => extAnd (ex i j (Ne.symm (Finset.ne_of_mem_erase hj))) (eb j))
      refine extEq this (fun x => ?_)
      have hx : x.1 ≠ ∅ := fun h => h0 (h ▸ x.2)
      rw [Bool.eq_iff_iff]
      simp only [res, neg, bit, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        Bool.and_eq_true, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, _, hij, hj⟩ hi
        exact (hij.1 hi) hj
      · intro hi
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hx
        exact ⟨j, fun e => hi (e ▸ hj), by simp [hi, hj], hj⟩
    have eneed : ∀ f ∈ need, Ext L' (res A f) := by
      intro f hf
      simp only [need, Finset.mem_union, Finset.mem_image] at hf
      rcases hf with ((⟨i, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
      · exact en i
      · exact extAnd (en e.1) (en e.2)
      · exact extAnd (eb e.1) (en e.2)
      · exact extAnd (en e.1) (eb e.2)
    obtain ⟨G, hG, hh⟩ := extAll (need.image (res A)) (fun f hf => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf; exact eneed g hg)
    have hL : L ≠ [] := List.ne_nil_of_mem (memL _ hfalseR)
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := toKeeps A L hL need G hG
      (fun f hf => hh _ (Finset.mem_image_of_mem _ hf))
    have := ((hk G.length).1 ⟨C, c1, c2, c3, c4, c5⟩).1 0
    obtain ⟨i, hi, _⟩ := this
    exact Finset.notMem_empty i hi
  let T0 : Finset (W → Bool) := E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  have hT0card : T0.card ≤ 3 * E.card := by
    refine ar3 _ (E.image (fun e x => neg e.1 x && neg e.2 x)).card
      (E.image (fun e x => bit e.1 x && neg e.2 x)).card
      (E.image (fun e x => neg e.1 x && bit e.2 x)).card ?_
      Finset.card_image_le Finset.card_image_le Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hEpos : 1 ≤ E.card := by
    refine Finset.card_pos.2 ⟨(⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩, ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩), ?_⟩
    rw [hE]; exact Fin.mk_lt_mk.2 Nat.zero_lt_one
  have key : ((T0.image (res A)).erase (res A (fun _ => false))).card + 1 ≤ 3 * E.card → False := by
    intro hlt
    have hk := hA Finset.univ
    let L := (raw ∪ (Finset.univ : W).image neg).toList
    have memL : ∀ g ∈ raw, g ∈ L := fun g hg => Finset.mem_toList.2 (Finset.mem_union_left _ hg)
    have memN : ∀ i, neg i ∈ L := fun i => Finset.mem_toList.2
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    let L' := L.map (res A)
    have rN : ∀ i, res A (neg i) ∈ L' := fun i => List.mem_map_of_mem (memN i)
    have rB : ∀ i, res A (bit i) ∈ L' := fun i => List.mem_map_of_mem (memL _ (hbitR i))
    let T := (T0.image (res A)).erase (res A fun _ => false)
    have hT : ∀ t ∈ T, ∃ f ∈ L', ∃ f' ∈ L', ∀ x, t x = (f x && f' x) := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase ht)
      simp only [T0, Finset.mem_union, Finset.mem_image] at hc
      rcases hc with (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
      · exact ⟨_, rN e.1, _, rN e.2, fun x => rfl⟩
      · exact ⟨_, rB e.1, _, rN e.2, fun x => rfl⟩
      · exact ⟨_, rN e.1, _, rB e.2, fun x => rfl⟩
    obtain ⟨G, hG, hlen, hHas⟩ := buildFin T hT
    have hh : ∀ f ∈ need, Has L' G (res A f) := by
      intro f hf
      have hf' : f ∈ Finset.univ.image neg ∨ f ∈ T0 := by
        simp only [need, T0, Finset.mem_union] at hf ⊢; tauto
      rcases hf' with hf' | hf'
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hf'
        exact hasInput G (rN i)
      · by_cases he : res A f = res A (fun _ => false)
        · rw [he]; exact hasInput G (List.mem_map_of_mem (memL _ hfalseR))
        · exact hHas _ (Finset.mem_erase.2 ⟨he, Finset.mem_image_of_mem _ hf'⟩)
    have hL : L ≠ [] := List.ne_nil_of_mem (memL _ hfalseR)
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := toKeeps A L hL need G hG hh
    have := ((hk (3 * E.card - 1)).1 ⟨C, c1, c2, c3, arD _ _ _ _ c4 hlen hlt, c5⟩).2
    exact arA n E.card _ hEpos (by simp) this
  have hdT : ∀ a b : Fin n, a ≠ b → (fun x => bit a x && neg b x) ∈ T0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · simp only [T0, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨(a, b), (hE a b).2 h, rfl⟩)
    · simp only [T0, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(b, a), (hE b a).2 h, funext fun x => Bool.and_comm _ _⟩
  have hnz : ∀ a b : Fin n, a ≠ b → ∃ x ∈ A, (bit a x && !bit b x) = true := by
    intro a b hab
    by_contra hc
    push Not at hc
    apply key
    have hmem : res A (fun _ => false) ∈ T0.image (res A) := Finset.mem_image.2
      ⟨_, hdT a b hab, funext fun x => by simpa [res, neg] using hc x.1 x.2⟩
    exact arB _ _ _ (Finset.card_erase_of_mem hmem) (Finset.card_pos.2 ⟨_, hmem⟩)
      (Finset.card_image_le.trans hT0card)
  have hsep : ∀ a b c d : Fin n, a ≠ b → c ≠ d → a ≠ c →
      ∃ x ∈ A, (bit a x && !bit b x) ≠ (bit c x && !bit d x) := by
    intro a b c d hab hcd hac
    by_contra hc
    push Not at hc
    apply key
    have hne : (fun x => bit a x && neg b x) ≠ (fun x => bit c x && neg d x) := by
      intro he
      have := congrFun he {a}
      have h1 : bit a {a} = true := (hbit a {a}).2 (Finset.mem_singleton_self a)
      have h2 : bit b {a} = false := by
        rw [Bool.eq_false_iff]; intro h; exact hab (Finset.mem_singleton.1 ((hbit b {a}).1 h)).symm
      have h3 : bit c {a} = false := by
        rw [Bool.eq_false_iff]; intro h; exact hac (Finset.mem_singleton.1 ((hbit c {a}).1 h)).symm
      simp only [neg, h1, h2, h3] at this
      simp at this
    have hlt : (T0.image (res A)).card < T0.card := by
      refine lt_of_le_of_ne Finset.card_image_le (fun he => hne ?_)
      exact Finset.card_image_iff.1 he (hdT a b hab) (hdT c d hcd)
        (funext fun x => by simpa [res, neg] using hc x.1 x.2)
    exact arC _ _ _ _ (Finset.card_erase_le) hlt hT0card
  exact combi hn Classical.propDecidable A bit hbit h0 hnz hsep pivot
