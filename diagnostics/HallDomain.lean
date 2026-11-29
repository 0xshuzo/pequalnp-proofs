import PEqualNP.Defs
namespace ShorePoset
open Finset
abbrev I := Fin 14
abbrev J := Fin 7
abbrev S := Fin 37
abbrev B := Fin 64
def board (x : I → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def atRow (s : Bool) (a : Nat) (j : J) : I → Bool := fun i =>
  if i.val < 7 then if s then decide (i.val=j.val) else a.testBit i.val
  else if s then a.testBit (i.val-7) else decide (i.val-7 = j.val)
def sub (a b : Nat) : Bool := (a &&& b) == a
def nodes : Array Nat := #[0, 1, 2, 4, 8, 16, 32, 64, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 29, 39, 58, 78, 83, 105, 116, 127, 0, 1, 2, 4, 8, 16, 32, 64, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 29, 39, 58, 78, 83, 105, 116, 127]
def site (s : Bool) (i : S) : Nat := nodes[(if s then 37 else 0)+i.val]!
def code (s : Bool) (i : S) (j : J) := board (atRow s (site s i) j)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
theorem diff (s : Bool) (i : S) : ∀ j : S, i≠j → ∃ p : J, code s i p ≠ code s j p := by
  cases s <;> fin_cases i <;> decide +kernel
def above (s : Bool) (i : S) := univ.filter fun j : S => sub (site s i) (site s j) = true
def below (s : Bool) (i : S) := univ.filter fun j : S => sub (site s j) (site s i) = true
def atom (p : J) : S := ⟨1+p.val, by omega⟩
def cap (p : J) : S := ⟨29+p.val, by omega⟩
theorem intervals : ∀ (s : Bool) (p : J), (above s (atom p)).card=12 ∧
    (below s (cap p)).card=12 := by decide +kernel
def high (x : B) := univ.filter fun y : B => sub x.val y.val = true
def low (x : B) := univ.filter fun y : B => sub y.val x.val = true
def weight (x : B) := (univ.filter fun j : Fin 6 => x.val.testBit j.val).card
theorem volumes : ∀ x : B, (12 ≤ (high x).card → weight x ≤ 2) ∧
    (12 ≤ (low x).card → 4 ≤ weight x) := by decide +kernel

structure Embedding (s : Bool) where
  label : S → B
  injective : Function.Injective label
  iso : ∀ i j, sub (site s i) (site s j) = true → sub (label i).val (label j).val = true

theorem restrictToSites (s : Bool) (enc : Nat → B) (dec : B → J → Bool)
    (positive : ∀ a b, sub a b = true → sub (enc a).val (enc b).val = true)
    (faith : ∀ (a : Nat) j, dec (enc a) j = board (atRow s a j)) : Nonempty (Embedding s) := by
  refine ⟨⟨fun i => enc (site s i), ?_, ?_⟩⟩
  · intro i j h
    by_contra hn
    obtain ⟨p,ne⟩ := diff s i j hn
    apply ne
    change board (atRow s (site s i) p) = board (atRow s (site s j) p)
    rw [←faith,←faith]
    exact congrArg (fun z => dec z p) h
  · intro i j h
    exact positive _ _ h

theorem atomCap (s : Bool) (E : Embedding s) (p : J) :
    weight (E.label (atom p)) ≤ 2 ∧ 4 ≤ weight (E.label (cap p)) := by
  classical
  have up : (above s (atom p)).card ≤ (high (E.label (atom p))).card := by
    apply Finset.card_le_card_of_injOn E.label
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,E.iso _ _ (mem_filter.mp hx).2⟩
    · exact E.injective.injOn
  have dn : (below s (cap p)).card ≤ (low (E.label (cap p))).card := by
    apply Finset.card_le_card_of_injOn E.label
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,E.iso _ _ (mem_filter.mp hx).2⟩
    · exact E.injective.injOn
  rw [(intervals s p).1] at up
  rw [(intervals s p).2] at dn
  exact ⟨(volumes _).1 up,(volumes _).2 dn⟩
end ShorePoset
namespace ShorePoset
open Finset
abbrev Q := Fin 21
def pairSite (u : Q) : S := ⟨8+u.val, by omega⟩
def fits (s : Bool) (E : Embedding s) (u : Q) (b : B) : Prop :=
  (∀ i : S, i.val < 8 ∨ 28 < i.val → b ≠ E.label i) ∧
  (∀ j : J, sub (site s (atom j)) (site s (pairSite u)) = true →
    sub (E.label (atom j)).val b.val = true) ∧
  (∀ j : J, sub (site s (pairSite u)) (site s (cap j)) = true →
    sub b.val (E.label (cap j)).val = true)
noncomputable def domain (s : Bool) (E : Embedding s) (u : Q) : Finset B := by
  classical
  exact univ.filter (fits s E u)

theorem hall (s : Bool) (E : Embedding s) (T : Finset Q) :
    T.card ≤ (T.biUnion (domain s E)).card := by
  classical
  let f (u : Q) := E.label (pairSite u)
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    apply Finset.mem_biUnion.mpr
    refine ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩⟩
    · intro i hi eq
      have id : pairSite u=i := E.injective eq
      have a := congrArg Fin.val id
      change 8+u.val=i.val at a
      have ub := u.isLt
      omega
    · intro j hj
      exact E.iso _ _ hj
    · intro j hj
      exact E.iso _ _ hj
  · intro u _ v _ eq
    have id : pairSite u=pairSite v := E.injective eq
    apply Fin.ext
    have h := congrArg Fin.val id
    change 8+u.val=8+v.val at h
    omega
end ShorePoset
