import PEqualNP.Defs
namespace TwoTriples
open Finset
abbrev Bits := Fin 3 → Bool
abbrev PairBits := Bool × Bool
def flip (v : Bits) : Bits := fun i => !(v i)
lemma flip_inj : Function.Injective flip := by
  intro a b e
  funext i
  have h := congrFun e i
  simpa [flip] using congrArg Bool.not h
def relative (a : Bits) (h : Bool) : Bits := fun i => xor (a i) h
def palette (q : Fin 3 → PairBits → Bool) (q₀ : PairBits → Bool) : Finset Bits :=
  insert (fun _=>false) (univ.image (fun t => fun i => xor (q i t) (q₀ t)))
lemma card_palette (q : Fin 3 → PairBits → Bool) (q₀ : PairBits → Bool) :
    (palette q q₀).card ≤ 5 := by
  have h := Finset.card_insert_le (fun _ : Fin 3 => false)
    (univ.image (fun t : PairBits => fun i : Fin 3 => xor (q i t) (q₀ t)))
  have u := Finset.card_image_le (f:=fun t : PairBits => fun i : Fin 3 => xor (q i t) (q₀ t)) (s:=univ)
  change _ ≤ 4 at u
  unfold palette
  omega
lemma relative_mem (U : Bool → Bool) (q : Fin 3 → PairBits → Bool)
    (q₀ : PairBits → Bool) (t : PairBits) :
    relative (fun i => U (q i t)) (U (q₀ t)) ∈ palette q q₀ := by
  by_cases e : U false = U true
  · apply mem_insert.mpr
    left
    funext i
    cases h : q i t <;> cases h₀ : q₀ t <;> simp [relative,h,h₀,e]
  · apply mem_insert.mpr
    right
    apply mem_image.mpr
    refine ⟨t,mem_univ _,?_⟩
    funext i
    cases hf : U false <;> cases ht : U true <;> cases h : q i t <;> cases h₀ : q₀ t <;>
      simp_all [relative]

theorem collision {J : Type*} [DecidableEq J] (x y : J → Bits) (H : J → Bool)
    (S T : Finset Bits) (hs : S.card ≤ 5) (ht : T.card ≤ 5)
    (P : Finset J) (surj : Function.Surjective (fun j => (x j,y j)))
    (leftChart : ∀ j∉P, relative (x j) (H j) ∈ S)
    (rightChart : ∀ j∉P, relative (y j) (H j) ∈ T) : 9 ≤ P.card := by
  classical
  let X := (univ : Finset Bits) \ S
  let Y := ((univ : Finset Bits) \ T).image flip
  have xc : 3 ≤ X.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change _ + _ = 8 at h
    dsimp [X]; omega
  have yc : 3 ≤ Y.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    change _ + _ = 8 at h
    dsimp [Y]
    rw [Finset.card_image_of_injective _ flip_inj]
    omega
  have sub : X ×ˢ Y ⊆ P.image (fun j => (x j,y j)) := by
    rintro ⟨a,v⟩ m
    obtain ⟨ma,mv⟩ := mem_product.mp m
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mv
    obtain ⟨j,jp⟩ := surj (a,flip b)
    have jx : x j = a := congrArg Prod.fst jp
    have jy : y j = flip b := congrArg Prod.snd jp
    refine mem_image.mpr ⟨j,?_,jp⟩
    by_contra off
    cases v : H j with
    | false =>
      have fail := leftChart j off
      have h : relative (x j) (H j) = a := by
        funext i
        simp [relative,v,jx]
      exact (mem_sdiff.mp ma).2 (h ▸ fail)
    | true =>
      have fail := rightChart j off
      have h : relative (y j) (H j) = b := by
        funext i
        simp [relative,v,jy,flip]
      exact (mem_sdiff.mp mb).2 (h ▸ fail)
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product] at bound
  exact le_trans (Nat.mul_le_mul xc yc) bound
end TwoTriples
