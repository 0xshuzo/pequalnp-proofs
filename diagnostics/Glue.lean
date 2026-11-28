import PEqualNP.Defs

namespace Glue10007
open Finset
open scoped BigOperators

abbrev Box (X Y : Type) := Finset X × Finset Y

theorem assemble {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] {k : Nat}
    (allowed : X → Y → Prop) (port : X → Finset (Box X Y))
    (owns : ∀ p B, B ∈ port p → p ∈ B.1)
    (reciprocal : ∀ p B, B ∈ port p → ∀ q ∈ B.1, B ∈ port q)
    (legal : ∀ p B, B ∈ port p → ∀ r ∈ B.1, ∀ c ∈ B.2, allowed r c)
    (covered : ∀ p c, allowed p c → ∃ B ∈ port p, c ∈ B.2)
    (budget : (∑ p, ∑ B ∈ port p, (1:ℝ) / B.1.card) ≤ k) :
    ∃ L : List (Box X Y), L.length ≤ k ∧
      (∀ B ∈ L, ∀ p ∈ B.1, ∀ c ∈ B.2, allowed p c) ∧
      ∀ p c, allowed p c → ∃ B ∈ L, p ∈ B.1 ∧ c ∈ B.2 := by
  classical
  let stock := univ.biUnion port
  have found {p B} (h : B ∈ port p) : B ∈ stock := mem_biUnion.mpr ⟨p,mem_univ _,h⟩
  have complete (p : X) : port p = stock.filter (fun B => p ∈ B.1) := by
    ext B
    constructor
    · intro h
      exact mem_filter.mpr ⟨found h,owns p B h⟩
    · intro h
      obtain ⟨hs,hp⟩ := mem_filter.mp h
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp hs
      exact reciprocal q B hq p hp
  have across (p : X) : (∑ B ∈ port p, (1:ℝ)/B.1.card) =
      ∑ B ∈ stock, if p ∈ B.1 then (1:ℝ)/B.1.card else 0 := by
    rw [complete p, sum_filter]
  have exactPrice : (∑ p, ∑ B ∈ port p, (1:ℝ)/B.1.card) = stock.card := by
    simp_rw [across]
    rw [sum_comm]
    calc
      _ = ∑ _B ∈ stock, (1:ℝ) := by
        apply sum_congr rfl
        intro B hb
        obtain ⟨p,_,hp⟩ := mem_biUnion.mp hb
        have hz : ((B.1.card : Nat) : ℝ) ≠ 0 := by
          exact_mod_cast (card_ne_zero.mpr ⟨p,owns p B hp⟩)
        rw [←sum_filter]
        have h : univ.filter (fun p => p ∈ B.1) = B.1 := by ext q; simp
        simp [h,nsmul_eq_mul,hz]
      _ = _ := by simp
  rw [exactPrice] at budget
  have sz : stock.card ≤ k := by exact_mod_cast budget
  refine ⟨stock.toList,by simpa using sz,?_,?_⟩
  · intro B hb
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp (show B ∈ stock by simpa using hb)
    exact legal p B hp
  · intro p c h
    obtain ⟨B,hb,hc⟩ := covered p c h
    exact ⟨B,by simpa using found hb,owns p B hb,hc⟩

end Glue10007
