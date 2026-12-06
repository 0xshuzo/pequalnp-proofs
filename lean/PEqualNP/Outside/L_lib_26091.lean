import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26091_aux

open Finset

def piece (s : ℕ) (u : ℤ) : ℤ := (if s%2=0 then 1 else -1)*u

theorem piece_zero (s : ℕ) (u : ℤ) : piece s u=0 ↔ u=0 := by
  unfold piece
  split <;> simp

theorem pick_sign (s : ℕ) (u : ℤ) (h : u≠0) :
    ((decide (0<u) != (s%2 == 1))=true ↔ 0 < piece s u) := by
  unfold piece
  by_cases e : s%2=0
  · simp [e]
  · have h₁ : s%2=1 := by omega
    rw [if_neg e]
    simp [h₁]
    omega

theorem both_signs (n : ℕ) (u : ℕ→ℤ) (w : ℕ→ℤ)
    (hw : ∀ i<n, 0 < w i) (h : (∑ i ∈ range n, w i*u i)=0)
    (hr : ∃ i<n, u i≠0) :
    (∃ i<n, 0 < u i) ∧ ∃ i<n, u i < 0 := by
  obtain ⟨r,hr,hn⟩ := hr
  have helper (v : ℕ→ℤ) (he : (∑ i ∈ range n, w i*v i)=0) (hvn : v r≠0) :
      ∃ i<n, 0 < v i := by
    by_contra! H
    have sub : (range n).erase r ⊆ range n := erase_subset _ _
    have neg : (∑ i ∈ (range n).erase r, w i*v i) ≤ 0 :=
      sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hw i (mem_range.mp (sub hi))))
        (H i (mem_range.mp (sub hi))))
    have vne : v r < 0 := lt_of_le_of_ne (H r hr) hvn
    have strict : w r*v r < 0 := mul_neg_of_pos_of_neg (hw r hr) vne
    have eq := sum_erase_add (range n) (fun i => w i*v i) (mem_range.mpr hr)
    omega
  refine ⟨helper u h hn,?_⟩
  have he : (∑ i ∈ range n, w i*(-u i))=0 := by simp [mul_neg,h]
  obtain ⟨i,hi,hp⟩ := helper (fun i => -u i) he (neg_ne_zero.mpr hn)
  exact ⟨i,hi,by omega⟩

end PEqualNP.Outside.L_lib_26091_aux

theorem PEqualNP.Outside.L_lib_26091 :
    ∀ (Cl : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let row : ℕ → ℤ := fun c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
  (∀ c : ℕ, c < m → row c = 0) →
  ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → y (lit c p / 2) = 0 := by
  intro Cl w y m len lit nae row no minimal hw he c hc p hp
  by_contra hn
  obtain ⟨A,hA⟩ := minimal c hc
  let B (v : ℕ) := if y v=0 then A v else decide (0 < y v)
  apply no
  refine ⟨B,?_⟩
  intro d hd
  by_cases S : ∃ q < len d, y (lit d q / 2)≠0
  · let val (q : ℕ) := PEqualNP.Outside.L_lib_26091_aux.piece (lit d q) (y (lit d q / 2))
    have H : (∑ q ∈ Finset.range (len d), w d q*val q)=0 := by
      unfold val PEqualNP.Outside.L_lib_26091_aux.piece
      simpa only [← mul_assoc] using he d hd
    have U : ∃ q < len d, val q≠0 := by
      obtain ⟨q,hq,h⟩ := S
      exact ⟨q,hq,fun eq => h ((PEqualNP.Outside.L_lib_26091_aux.piece_zero _ _).mp eq)⟩
    obtain ⟨⟨r,hr,hR⟩,⟨s,hs,hS⟩⟩ :=
      PEqualNP.Outside.L_lib_26091_aux.both_signs (len d) val (w d) (hw d hd) H U
    have sign (q : ℕ) (h : val q≠0) :
        ((B (lit d q / 2) != (lit d q % 2 == 1))=true ↔ 0 < val q) := by
      have se : y (lit d q / 2)≠0 :=
        fun eq => h ((PEqualNP.Outside.L_lib_26091_aux.piece_zero _ _).mpr eq)
      simp only [B,if_neg se]
      exact PEqualNP.Outside.L_lib_26091_aux.pick_sign _ _ se
    refine ⟨r,hr,s,hs,?_⟩
    intro E
    have hpos := (sign r (ne_of_gt hR)).2 hR
    have := (sign s (ne_of_lt hS)).1 (E.symm.trans hpos)
    omega
  · have ne : d≠c := by
      intro e
      subst d
      exact S ⟨p,hp,hn⟩
    obtain ⟨r,hr,s,hs,hsat⟩ := hA d hd ne
    have z (q : ℕ) (hq : q < len d) : y (lit d q / 2)=0 := by
      by_contra H
      exact S ⟨q,hq,H⟩
    exact ⟨r,hr,s,hs,by simpa [B,z r hr,z s hs] using hsat⟩
