import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Amplify

def median (x y z : Nat) : Nat := max (min x y) (min (max x y) z)

theorem majority (l u x y z : Nat) (G : Nat → Prop)
    (hG : ∀ t, G t ↔ l ≤ t ∧ t ≤ u)
    (h : G x ∧ G y ∨ G x ∧ G z ∨ G y ∧ G z) : G (median x y z) := by
  simp only [hG] at h ⊢
  unfold median
  omega

def triple {A : Type} (f : A → Nat) (s : A × A × A) : Nat :=
  median (f s.1) (f s.2.1) (f s.2.2)

def rejects {A : Type} (f : A → Nat) (l u : Nat) :=
  Nat.card {s : A // ¬(l ≤ f s ∧ f s ≤ u)}

theorem triple_bound {A : Type} [Finite A] (f : A → Nat) (l u : Nat) :
    rejects (triple f) l u ≤ 3 * (rejects f l u)^2 * Nat.card A := by
  classical
  letI := Fintype.ofFinite A
  let V : Finset A := Finset.univ
  let B : Finset A := V.filter (fun t => ¬(l ≤ f t ∧ f t ≤ u))
  let D : Finset (A × A × A) := Finset.univ.filter (fun t => ¬(l ≤ triple f t ∧ triple f t ≤ u))
  have sub : D ⊆ ((B ×ˢ (B ×ˢ V)) ∪ (B ×ˢ (V ×ˢ B))) ∪ (V ×ˢ (B ×ˢ B)) := by
    rintro ⟨x,y,z⟩ h
    have H := (Finset.mem_filter.mp h).2
    have H' : ¬((l ≤ f x ∧ f x ≤ u) ∧ (l ≤ f y ∧ f y ≤ u) ∨
        (l ≤ f x ∧ f x ≤ u) ∧ (l ≤ f z ∧ f z ≤ u) ∨
        (l ≤ f y ∧ f y ≤ u) ∧ (l ≤ f z ∧ f z ≤ u)) :=
      fun h' => H (majority l u _ _ _ (fun t => l ≤ t ∧ t ≤ u) (fun _ => Iff.rfl) h')
    simp only [B,V,Finset.mem_union,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and,and_true]
    tauto
  have Bc : B.card = rejects f l u := by
    rw [rejects,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have Dc : D.card = rejects (triple f) l u := by
    rw [rejects,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Dc,← Bc,Nat.card_eq_fintype_card]
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ((B ×ˢ (B ×ˢ V)) ∪ (B ×ˢ (V ×ˢ B))).card + (V ×ˢ (B ×ˢ B)).card :=
      Finset.card_union_le _ _
    _ ≤ ((B ×ˢ (B ×ˢ V)).card + (B ×ˢ (V ×ˢ B)).card) + _ :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [Finset.card_product,V,Finset.card_univ]; ring

def Tapes (A : Type) : Nat → Type
  | 0 => A
  | k+1 => Tapes A k × Tapes A k × Tapes A k

instance finiteTapes (A : Type) [Finite A] : (k : Nat) → Finite (Tapes A k)
  | 0 => inferInstanceAs (Finite A)
  | k+1 => by
    letI := finiteTapes A k
    exact inferInstanceAs (Finite (Tapes A k × Tapes A k × Tapes A k))

def fold {A : Type} (f : A → Nat) : (k : Nat) → Tapes A k → Nat
  | 0 => f
  | k+1 => triple (fold f k)

theorem fold_const_zero {A : Type} (f : A → Nat) (h : ∀ x, f x = 0) :
    ∀ k (x : Tapes A k), fold f k x = 0 := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => rintro ⟨x,y,z⟩; simp [fold,triple,median,ih]

theorem tape_card_step (A : Type) [Finite A] (k : Nat) :
    Nat.card (Tapes A (k+1)) = (Nat.card (Tapes A k))^3 := by
  dsimp only [Tapes]
  rw [Nat.card_prod,Nat.card_prod]
  ring

end PEqualNP.Outside.L_meta_32577.Amplify
