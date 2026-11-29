import PEqualNP.Defs

namespace TwoPalette
variable {P J : Type} [DecidableEq P] [Fintype P]
variable (line : J → Finset P) (leak : J → Finset P)
def used (p : P) := ∃ j, p ∈ leak j
def forced (p : P) := used leak p ∧ ∃ j, (leak j).Nonempty ∧ p ∈ line j
def works (A : Bool → Finset P) := ∀ j p, p ∈ leak j → ∃ b, p ∈ A b ∧ Disjoint (A b) (line j)
def rules (c : P → Bool) := ∀ j, (leak j).Nonempty →
  (∀ x ∈ line j, forced line leak x → ∀ y ∈ line j, forced line leak y → c x = c y) ∧
  (∀ x ∈ line j, forced line leak x → ∀ y ∈ leak j, forced line leak y → c x ≠ c y)

theorem criterion : (∃ A, works line leak A) ↔ ∃ c, rules line leak c := by
  classical
  constructor
  · rintro ⟨A,h⟩
    have has (p : P) (hp : used leak p) : ∃ b, p ∈ A b := by
      obtain ⟨j,hp⟩ := hp
      obtain ⟨b,hp,-⟩ := h j p hp
      exact ⟨b,hp⟩
    have only (p : P) (hp : forced line leak p) : ¬ (p ∈ A false ∧ p ∈ A true) := by
      obtain ⟨_,j,⟨q,hq⟩,hj⟩ := hp
      obtain ⟨b,_,d⟩ := h j q hq
      intro both
      cases b with
      | false => exact Finset.disjoint_left.mp d both.1 hj
      | true => exact Finset.disjoint_left.mp d both.2 hj
    let c (p : P) : Bool := decide (p ∈ A true)
    have color (p : P) (hp : forced line leak p) (b : Bool) : p ∈ A b ↔ c p = b := by
      cases b with
      | true => simp [c]
      | false =>
        obtain ⟨u,hu⟩ := has p hp.1
        have hn := only p hp
        cases u <;> simp_all [c]
    refine ⟨c,?_⟩
    intro j hn
    obtain ⟨q,hq⟩ := hn
    obtain ⟨b,_,d⟩ := h j q hq
    have outside (x : P) (hx : x∈line j) (fx : forced line leak x) : c x ≠ b := by
      intro e
      exact Finset.disjoint_left.mp d ((color x fx b).mpr e) hx
    constructor
    · intro x hx fx y hy fy
      have ex := outside x hx fx
      have ey := outside y hy fy
      cases b <;> cases exx : c x <;> cases eyy : c y <;> simp_all
    · intro x hx fx y hy fy eq
      obtain ⟨u,hu,d'⟩ := h j y hy
      have ey := (color y fy u).mp hu
      exact Finset.disjoint_left.mp d' ((color x fx u).mpr (eq.trans ey)) hx
  · rintro ⟨c,h⟩
    let A (b : Bool) := Finset.univ.filter (fun p => used leak p ∧ (forced line leak p → c p = b))
    have mem (p : P) (b : Bool) : p ∈ A b ↔ used leak p ∧ (forced line leak p → c p = b) := by simp [A]
    refine ⟨A,?_⟩
    intro j p hp
    have hn : (leak j).Nonempty := ⟨p,hp⟩
    obtain ⟨same,diff⟩ := h j hn
    by_cases root : ∃ x∈line j, forced line leak x
    · obtain ⟨x,hx,fx⟩ := root
      refine ⟨!(c x),(mem _ _).mpr ⟨⟨j,hp⟩,?_⟩,?_⟩
      · intro fp
        have e := diff x hx fx p hp fp
        cases ex : c x <;> cases ep : c p <;> simp_all
      · apply Finset.disjoint_left.mpr
        intro y hy yl
        obtain ⟨yu,cy⟩ := (mem _ _).mp hy
        have fy : forced line leak y := ⟨yu,j,hn,yl⟩
        have ea := same x hx fx y yl fy
        have eb := cy fy
        cases ex : c x <;> simp_all
    · refine ⟨c p,(mem _ _).mpr ⟨⟨j,hp⟩,fun _ => rfl⟩,?_⟩
      apply Finset.disjoint_left.mpr
      intro y hy yl
      exact root ⟨y,yl,(mem _ _).mp hy |>.1,j,hn,yl⟩
end TwoPalette
