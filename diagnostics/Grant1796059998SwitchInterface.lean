import PEqualNP.Defs

namespace CollisionBlock
/-- The number of flags in a threshold-two block, retaining the only name if unique. -/
inductive State (F : Type) where
  | empty
  | one (f : F)
  | many

def change {F : Type} [DecidableEq F] (u : F) : State F → Bool
  | .empty => false
  | .one v => decide (u ≠ v)
  | .many => true

theorem four {F J : Type} [DecidableEq F] (a b c d : F)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (state : J → State F) (outer : J → Bool → Bool) (target : F → J → Bool)
    (agree : ∀ u j, target u j = outer j (change u (state j)))
    (cross : ∃ j, target a j ≠ target b j ∧ target c j ≠ target d j) : False := by
  obtain ⟨j,hab,hcd⟩ := cross
  simp only [agree] at hab hcd
  cases h : state j with
  | empty => simp [h,change] at hab
  | many => simp [h,change] at hab
  | one z =>
    by_cases ha : a = z
    · subst z
      simp [h,change,Ne.symm ac,Ne.symm ad] at hcd
    · by_cases hb : b = z
      · subst z
        simp [h,change,Ne.symm bc,Ne.symm bd] at hcd
      · simp [h,change,ha,hb] at hab

/-- When two flags live in different blocks, no threshold-two output fires. -/
theorem different {B F : Type} [DecidableEq F] (block : F → B) (p q : F)
    (diff : block p ≠ block q) (i : B) :
    ¬ ∃ a ∈ ({p,q} : Finset F), ∃ b ∈ ({p,q} : Finset F),
      a ≠ b ∧ block a = i ∧ block b = i := by
  rintro ⟨a,ha,b,hb,ne,hai,hbi⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind
end CollisionBlock
namespace ThresholdInterface
open Finset CollisionBlock
def hit {F : Type} [DecidableEq F] (H X : Finset F) : Bool := decide (2 ≤ (X ∩ H).card)

/-- The complete column state inside one block. -/
noncomputable def stateOf {F : Type} [DecidableEq F] (T : Finset F) : State F :=
  if h : T.Nonempty then
    if T.card = 1 then .one (Classical.choose h) else .many
  else .empty

theorem inserted {F : Type} [DecidableEq F] (T : Finset F) (u : F) :
    decide (2 ≤ (insert u T).card) = change u (stateOf T) := by
  classical
  by_cases h : T.Nonempty
  · by_cases one : T.card = 1
    · obtain ⟨z,hz⟩ := card_eq_one.mp one
      have mem : Classical.choose h ∈ T := Classical.choose_spec h
      rw [hz,mem_singleton] at mem
      simp only [stateOf,dif_pos h,if_pos one,mem,change]
      rw [hz]
      by_cases eq : u=z
      · subst u; simp
      · simp [eq]
    · have positive := card_pos.mpr h
      have inc : T.card ≤ (insert u T).card := card_le_card (subset_insert _ _)
      have two : 2 ≤ (insert u T).card := by omega
      simp [two,stateOf,h,one,change]
  · have emp : T = ∅ := not_nonempty_iff_eq_empty.mp h
    subst T
    simp [stateOf,change]

theorem outerFactor {F B : Type} [DecidableEq F] [DecidableEq B]
    (H : B → Finset F) (defaultInput : Finset F) (u : F) (b : B)
    (privateFlag : ∀ t, u ∈ H t ↔ t=b) :
    (fun t => hit (H t) (insert u defaultInput)) =
    Function.update (fun t => hit (H t) defaultInput) b
      (change u (stateOf (defaultInput ∩ H b))) := by
  classical
  funext t
  by_cases e : t = b
  · subst t
    rw [Function.update_self]
    have mem : u ∈ H b := (privateFlag b).2 rfl
    have sets : insert u defaultInput ∩ H b = insert u (defaultInput ∩ H b) := by
      ext q; simp only [mem_inter,mem_insert]; grind
    simpa only [hit,sets] using inserted (defaultInput ∩ H b) u
  · rw [Function.update_of_ne e]
    have mem : u ∉ H t := fun h => e ((privateFlag t).1 h)
    have sets : insert u defaultInput ∩ H t = defaultInput ∩ H t := by
      ext q; simp only [mem_inter,mem_insert]; grind
    simp only [hit,sets]

/-- Different unique blocks receive at most one independent flag on a two-name input. -/
theorem emptyVector {F B : Type} [DecidableEq F] (H : B → Finset F)
    (u v : F) (b c : B) (diff : b ≠ c)
    (cu : ∀ t, u ∈ H t ↔ t=b) (cv : ∀ t, v ∈ H t ↔ t=c) :
    (fun t => hit (H t) {u,v}) = (fun _ => false) := by
  classical
  funext t
  have ne : ¬ (u ∈ H t ∧ v ∈ H t) :=
    fun h => diff (((cu t).1 h.1).symm.trans ((cv t).1 h.2))
  by_cases hu : u ∈ H t
  · have hv : v ∉ H t := fun hv => ne ⟨hu,hv⟩
    have sub : ({u,v} : Finset F) ∩ H t ⊆ {u} := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hx,h⟩
      simp only [mem_insert,mem_singleton] at hx ⊢
      rcases hx with eq|rfl
      · exact eq
      · exact (hv h).elim
    have card := card_le_card sub
    simp only [card_singleton] at card
    simp [hit,show ¬ 2 ≤ (({u,v} : Finset F) ∩ H t).card by omega]
  · have sub : ({u,v} : Finset F) ∩ H t ⊆ {v} := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hx,h⟩
      simp only [mem_insert,mem_singleton] at hx ⊢
      rcases hx with rfl|eq
      · exact (hu h).elim
      · exact eq
    have card := card_le_card sub
    simp only [card_singleton] at card
    simp [hit,show ¬ 2 ≤ (({u,v} : Finset F) ∩ H t).card by omega]
end ThresholdInterface
