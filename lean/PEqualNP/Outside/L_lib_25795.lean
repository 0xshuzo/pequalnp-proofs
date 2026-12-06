import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25795_aux

open Finset

def coeff (a b u v : ℕ) : ℤ := if a=u ∧ b=v then 1 else if a=v ∧ b=u then -1 else 0
def dir (a b : ℕ) : ℤ := if a<b then 1 else -1
def lin (y : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ := if a<b then y a b else -y b a
def oddEdge (y : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ := if a<b then 2*y a b+1 else -(2*y b a+1)

theorem oddEdge_eq (y : ℕ → ℕ → ℤ) (a b : ℕ) : oddEdge y a b = 2*lin y a b+dir a b := by
  simp only [oddEdge,lin,dir]
  split <;> ring

theorem sum_coeff (E : Finset (ℕ×ℕ)) (hE : ∀ e ∈ E, e.1<e.2)
    (y : ℕ → ℕ → ℤ) (a b : ℕ) (hne : a≠b) (ha : (min a b,max a b) ∈ E) :
    (∑ e ∈ E, coeff a b e.1 e.2 * y e.1 e.2)=lin y a b := by
  rw [sum_eq_single (min a b,max a b)]
  · rcases lt_or_gt_of_ne hne with h|h
    · simp [coeff,lin,h,hne,min_eq_left h.le,max_eq_right h.le]
    · simp [coeff,lin,not_lt_of_ge h.le,hne,min_eq_right h.le,max_eq_left h.le]
  · rintro ⟨u,v⟩ hmem hn
    have huv : u<v := hE (u,v) hmem
    have hd : ¬ (a=u ∧ b=v) := by
      rintro ⟨rfl,rfl⟩
      exact hn (by simp [min_eq_left huv.le, max_eq_right huv.le])
    have hr : ¬ (a=v ∧ b=u) := by
      rintro ⟨rfl,rfl⟩
      exact hn (by simp [min_eq_right huv.le, max_eq_left huv.le])
    simp [coeff,hd,hr]
  · exact fun h => (h ha).elim

theorem list_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.map_append,List.sum_append,sum_range_succ,ih]

theorem aggregate (n : ℕ) (E : Finset (ℕ×ℕ)) (M : ℤ) (W ρ : ℕ → ℤ)
    (σ : ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℤ)
    (hcy : ∀ c<n, 2*(∑ e ∈ E, σ c e.1 e.2 * y e.1 e.2)+ρ c=0)
    (hd : ∀ e ∈ E, M ∣ 2*(∑ c ∈ range n, W c*σ c e.1 e.2)) :
    M ∣ ∑ c ∈ range n, W c*ρ c := by
  have hEq : -(∑ c ∈ range n, W c*ρ c)=
      ∑ e ∈ E, (2*(∑ c ∈ range n, W c*σ c e.1 e.2))*y e.1 e.2 := by
    calc
      _ = ∑ c ∈ range n, W c*(2*(∑ e ∈ E, σ c e.1 e.2*y e.1 e.2)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro c hc
        have h := hcy c (mem_range.mp hc)
        rw [← mul_neg]
        congr 1
        omega
      _ = ∑ c ∈ range n, ∑ e ∈ E, (2*(W c*σ c e.1 e.2))*y e.1 e.2 := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro c hc
        apply sum_congr rfl
        intro e he
        ring
      _ = _ := by rw [sum_comm]; simp_rw [mul_sum,sum_mul]
  apply (dvd_neg).mp
  rw [hEq]
  exact dvd_sum fun e he => dvd_mul_of_dvd_left (hd e he) _

end PEqualNP.Outside.L_lib_25795_aux

open PEqualNP.Outside.L_lib_25795_aux Finset in
theorem PEqualNP.Outside.L_lib_25795 :
    ∀ (n : ℕ) (Nb : List (List ℕ)) (Z : List (List ℕ)) (Cy : List (List ℕ)) (Wt : List ℤ) (Dn : ℕ),
  let nb : ℕ → List ℕ := fun u => Nb.getD u []
  let z : ℕ → ℕ → ℕ := fun x y => (Z.getD (min x y) []).getD (max x y) 0
  let cy : ℕ → ℕ → ℕ := fun c p => (Cy.getD c []).getD (p % 4) 0
  let st : ℕ → ℕ → ℕ → ℕ → ℤ := fun c p u v => if cy c p = u ∧ cy c (p + 1) = v then 1 else if cy c p = v ∧ cy c (p + 1) = u then -1 else 0
  let sig : ℕ → ℕ → ℕ → ℤ := fun c u v => st c 0 u v + st c 1 u v + st c 2 u v + st c 3 u v
  let rho : ℕ → ℤ := fun c => (if cy c 0 < cy c 1 then 1 else -1) + (if cy c 1 < cy c 2 then 1 else -1) + (if cy c 2 < cy c 3 then 1 else -1) + (if cy c 3 < cy c 0 then 1 else -1)
  let g : ℕ → ℕ → Bool := fun x y => decide (y ∈ nb x)
  ((∀ u : ℕ, u < n → ∀ v ∈ nb u, v < n ∧ v ≠ u ∧ u ∈ nb v) ∧
  (∀ a : ℕ, a < n → ∀ b ∈ nb a, ∀ d ∈ nb a, ∀ c ∈ nb b, c ∈ nb d → c ≠ a → b ≠ d →
     (z a b + z b c + z c d + z d a + (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)) % 2 = 0) ∧
  (∀ c : ℕ, c < Cy.length → (∀ p : ℕ, p < 4 → cy c p < n ∧ cy c (p + 1) ∈ nb (cy c p)) ∧ cy c 0 ≠ cy c 2 ∧ cy c 1 ≠ cy c 3) ∧
  1 ≤ Dn ∧
  (∀ u : ℕ, u < n → ∀ v ∈ nb u, u < v → (2 * ((List.range Cy.length).map (fun c => Wt.getD c 0 * sig c u v)).sum) % (Dn : ℤ) = 0) ∧
  ((List.range Cy.length).map (fun c => Wt.getD c 0 * rho c)).sum % (Dn : ℤ) ≠ 0) →
  ((∃ zz : ℕ → ℕ → Bool, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
      g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
      ((if zz (min a b) (max a b) = true then 1 else 0) + (if zz (min b c) (max b c) = true then 1 else 0) +
       (if zz (min c d) (max c d) = true then 1 else 0) + (if zz (min d a) (max d a) = true then 1 else 0) +
       (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)) % 2 = 0) ∧
   ¬ (∃ y : ℕ → ℕ → ℤ, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
      g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
      (if a < b then 2 * y a b + 1 else -(2 * y b a + 1)) + (if b < c then 2 * y b c + 1 else -(2 * y c b + 1)) +
      (if c < d then 2 * y c d + 1 else -(2 * y d c + 1)) + (if d < a then 2 * y d a + 1 else -(2 * y a d + 1)) = 0)) := by
  intro n Nb Z Cy Wt Dn nb z cy st sig rho g
  rintro ⟨hn,hz,hc,_,hd,hbad⟩
  have reverse (a b : ℕ) (ha : a<n) (hab : b ∈ nb a) : a ∈ nb b := (hn a ha b hab).2.2
  have ordered (a b : ℕ) (ha : a<n) (hab : b ∈ nb a) : max a b ∈ nb (min a b) := by
    rcases le_total a b with h|h
    · simpa only [min_eq_left h,max_eq_right h] using hab
    · simpa only [min_eq_right h,max_eq_left h] using reverse a b ha hab
  have of_ordered (a b : ℕ) (ha : a<n) (hb : b<n) (h : g (min a b) (max a b)=true) :
      b ∈ nb a := by
    have h' : max a b ∈ nb (min a b) := of_decide_eq_true h
    rcases le_total a b with he|he
    · simpa only [min_eq_left he,max_eq_right he] using h'
    · rw [min_eq_right he,max_eq_left he] at h'
      exact reverse b a hb h'
  constructor
  · let zz (u v : ℕ) : Bool := decide (z u v % 2=1)
    have hbit (u v : ℕ) : (if zz (min u v) (max u v)=true then 1 else 0 : ℕ)=z u v%2 := by
      have he : z (min u v) (max u v)=z u v := by
        have h : min u v ≤ max u v := (min_le_left _ _).trans (le_max_left _ _)
        simp only [z,min_eq_left h,max_eq_right h]
      simp only [zz,he,decide_eq_true_eq]
      split <;> omega
    refine ⟨zz,?_⟩
    intro a b c d ha hb hc' hd' _ _ _ _ hac hbd hab hbc hcd hda
    have h := hz a ha b (of_ordered a b ha hb hab) d (of_ordered a d ha hd' (by
      simpa only [min_comm,max_comm] using hda)) c (of_ordered b c hb hc' hbc)
      (of_ordered d c hd' hc' (by simpa only [min_comm,max_comm] using hcd)) hac.symm hbd
    rw [hbit a b,hbit b c,hbit c d,hbit d a]
    omega
  · rintro ⟨y,hy⟩
    let E : Finset (ℕ×ℕ) := ((range n).product (range n)).filter (fun e => e.1<e.2 ∧ e.2 ∈ nb e.1)
    have hE (e) (he : e ∈ E) : e.1<n ∧ e.2<n ∧ e.1<e.2 ∧ e.2 ∈ nb e.1 := by
      simpa [E,mem_filter,mem_product,mem_range,and_assoc] using he
    have edge (a b : ℕ) (ha : a<n) (hb : b<n) (hab : b ∈ nb a) : (min a b,max a b) ∈ E := by
      have hl : min a b<n := (min_le_left _ _).trans_lt ha
      have hr : max a b<n := max_lt ha hb
      have hs := (hn a ha b hab).2.1
      have ht : min a b < max a b := by
        rcases lt_or_gt_of_ne hs.symm with h|h
        · simpa only [min_eq_left h.le,max_eq_right h.le] using h
        · simpa only [min_eq_right h.le,max_eq_left h.le] using h
      simpa [E,hl,hr,ht] using ordered a b ha hab
    have hstep (a b : ℕ) (ha : a<n) (hb' : b<n) (hab : b ∈ nb a) :
        (∑ e ∈ E, coeff a b e.1 e.2 * y e.1 e.2)=lin y a b :=
      sum_coeff E (fun e he => (hE e he).2.2.1) y a b (hn a ha b hab).2.1.symm (edge a b ha hb' hab)
    have hcy (k : ℕ) (hk : k<Cy.length) :
        2*(∑ e ∈ E, sig k e.1 e.2 * y e.1 e.2)+rho k=0 := by
      obtain ⟨hs,hac,hbd⟩ := hc k hk
      obtain ⟨ha,hab⟩ := hs 0 (by decide)
      obtain ⟨hb,hbc⟩ := hs 1 (by decide)
      obtain ⟨hc',hcd⟩ := hs 2 (by decide)
      obtain ⟨hd',hda0⟩ := hs 3 (by decide)
      have hda : cy k 0 ∈ nb (cy k 3) := hda0
      have h : oddEdge y (cy k 0) (cy k 1)+oddEdge y (cy k 1) (cy k 2)+
          oddEdge y (cy k 2) (cy k 3)+oddEdge y (cy k 3) (cy k 0)=0 := by
        exact hy _ _ _ _ ha hb hc' hd' (hn _ ha _ hab).2.1.symm (hn _ hb _ hbc).2.1.symm
          (hn _ hc' _ hcd).2.1.symm (hn _ hd' _ hda).2.1.symm hac hbd
          (by exact decide_eq_true (ordered _ _ ha hab)) (by exact decide_eq_true (ordered _ _ hb hbc))
          (by exact decide_eq_true (ordered _ _ hc' hcd)) (by exact decide_eq_true (ordered _ _ hd' hda))
      simp only [oddEdge_eq] at h
      change 2*(∑ e ∈ E, (coeff (cy k 0) (cy k 1) e.1 e.2 + coeff (cy k 1) (cy k 2) e.1 e.2 +
         coeff (cy k 2) (cy k 3) e.1 e.2 + coeff (cy k 3) (cy k 0) e.1 e.2)*y e.1 e.2)+
         (dir (cy k 0) (cy k 1)+dir (cy k 1) (cy k 2)+dir (cy k 2) (cy k 3)+dir (cy k 3) (cy k 0))=0
      simp only [add_mul,sum_add_distrib,hstep _ _ ha hb hab,hstep _ _ hb hc' hbc,
        hstep _ _ hc' hd' hcd,hstep _ _ hd' ha hda]
      omega
    apply hbad
    rw [list_sum, ← Int.dvd_iff_emod_eq_zero]
    apply aggregate Cy.length E (Dn : ℤ) (fun c => Wt.getD c 0) rho sig y hcy
    intro e he
    obtain ⟨ha,_,hord,hadj⟩ := hE e he
    rw [Int.dvd_iff_emod_eq_zero, ← list_sum]
    exact hd _ ha _ hadj hord
