import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25598_aux

def g (x y : ℕ) : Bool := decide (x < y ∧ (y < 3 ∨ (x < 3 ∧ 3 ≤ y ∧ y < 15 ∧ (y - 3) % 3 = x) ∨ (3 ≤ x ∧ y < 15 ∧ (y = x + 1 ∨ (x = 3 ∧ y = 14))) ∨ (3 ≤ x ∧ x < 15 ∧ y = x + 12) ∨ (15 ≤ x ∧ y < 27 ∧ (y = x + 1 ∨ (x = 15 ∧ y = 26))) ∨ (15 ≤ x ∧ x < 27 ∧ y = 27 ∧ (x - 15) % 2 = 0)))

def adj (x y : ℕ) : Bool := g x y || g y x

abbrev Q := ℕ × ℕ × ℕ × ℕ

def cyc (a b c d : ℕ) : Prop :=
  a < 28 ∧ b < 28 ∧ c < 28 ∧ d < 28 ∧ a ≠ c ∧ b ≠ d ∧ adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true

instance (a b c d : ℕ) : Decidable (cyc a b c d) := by unfold cyc; infer_instance

def z (a b : ℕ) : Bool :=
  ([(0,6),(0,9),(1,4),(1,7),(2,5),(3,4),(5,6),(7,8),(9,10),(11,12),
    (15,16),(17,18),(19,20),(21,22),(23,24)] : List (ℕ × ℕ)).contains (a,b)

def test (a b c d : ℕ) : ℕ :=
  (if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
  (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
  (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)

def ns (u : ℕ) : List ℕ := (List.range 28).filter (adj u)

def walks : List Q :=
  (List.range 28).flatMap (fun a => (ns a).flatMap (fun b => (ns b).flatMap
    (fun c => ((ns c).filter (fun d => decide (a≠c ∧ b≠d) && adj d a)).map (fun d => (a,b,c,d)))))

lemma included {a b c d : ℕ} (h : cyc a b c d) : (a,b,c,d) ∈ walks := by
  obtain ⟨ha,hb,hc,hd,hac,hbd,hab,hbc,hcd,hda⟩ := h
  unfold walks
  refine List.mem_flatMap.2 ⟨a,List.mem_range.2 ha,List.mem_flatMap.2 ⟨b,?_,List.mem_flatMap.2 ⟨c,?_,?_⟩⟩⟩
  · simp [ns,hb,hab]
  · simp [ns,hc,hbc]
  · apply List.mem_map.2
    exact ⟨d,by simp [ns,hd,hcd,hac,hbd,hda],rfl⟩

def checkQ (q : Q) : Bool := decide (test q.1 q.2.1 q.2.2.1 q.2.2.2 % 2=0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma all_walks : walks.all checkQ = true := by
  decide +kernel

lemma extract_all {α : Type} (L : List α) (f : α → Bool) (h : L.all f=true)
    (v : α) (hv : v∈L) : f v=true := List.all_eq_true.1 h v hv

lemma even_test {a b c d : ℕ} (h : cyc a b c d) : test a b c d % 2 = 0 := by
  have hm := included h
  have hh : checkQ (a,b,c,d)=true := extract_all walks checkQ all_walks (a,b,c,d) hm
  exact of_decide_eq_true hh

def wt (y : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ := if a < b then 2*y a b+1 else -(2*y b a+1)

set_option maxHeartbeats 800000 in
lemma impossible (y : ℕ → ℕ → ℤ)
    (h : ∀ a b c d, cyc a b c d → wt y a b+wt y b c+wt y c d+wt y d a=0) : False := by
  have h01 := h 0 1 4 3 (by decide)
  have h02 := h 0 1 7 6 (by decide)
  have h03 := h 0 1 10 9 (by decide)
  have h04 := h 0 1 13 12 (by decide)
  have h05 := h 0 2 14 3 (by decide)
  have h06 := h 0 2 5 6 (by decide)
  have h07 := h 0 2 8 9 (by decide)
  have h08 := h 0 2 11 12 (by decide)
  have h09 := h 1 2 5 4 (by decide)
  have h10 := h 1 2 8 7 (by decide)
  have h11 := h 1 2 11 10 (by decide)
  have h12 := h 1 2 14 13 (by decide)
  have h13 := h 3 4 16 15 (by decide)
  have h14 := h 3 14 26 15 (by decide)
  have h15 := h 4 5 17 16 (by decide)
  have h16 := h 5 6 18 17 (by decide)
  have h17 := h 6 7 19 18 (by decide)
  have h18 := h 7 8 20 19 (by decide)
  have h19 := h 8 9 21 20 (by decide)
  have h20 := h 9 10 22 21 (by decide)
  have h21 := h 10 11 23 22 (by decide)
  have h22 := h 11 12 24 23 (by decide)
  have h23 := h 12 13 25 24 (by decide)
  have h24 := h 13 14 26 25 (by decide)
  have h25 := h 15 16 17 27 (by decide)
  have h26 := h 15 26 25 27 (by decide)
  have h27 := h 17 18 19 27 (by decide)
  have h28 := h 19 20 21 27 (by decide)
  have h29 := h 21 22 23 27 (by decide)
  have h30 := h 23 24 25 27 (by decide)
  norm_num [wt] at h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
  have hT : 4*(2*y 0 1+2*y 1 2-2*y 0 2+1)=0 := by
    linear_combination h01+h02+h03+h04-h05-h06-h07-h08+h09+h10+h11+h12+
      h13-h14+h15+h16+h17+h18+h19+h20+h21+h22+h23+h24+h25-h26+h27+h28+h29+h30
  omega

end PEqualNP.Outside.L_lib_25598_aux

theorem PEqualNP.Outside.L_lib_25598 :
    let g : ℕ → ℕ → Bool := fun x y => decide (x < y ∧ (y < 3 ∨ (x < 3 ∧ 3 ≤ y ∧ y < 15 ∧ (y - 3) % 3 = x) ∨ (3 ≤ x ∧ y < 15 ∧ (y = x + 1 ∨ (x = 3 ∧ y = 14))) ∨ (3 ≤ x ∧ x < 15 ∧ y = x + 12) ∨ (15 ≤ x ∧ y < 27 ∧ (y = x + 1 ∨ (x = 15 ∧ y = 26))) ∨ (15 ≤ x ∧ x < 27 ∧ y = 27 ∧ (x - 15) % 2 = 0)))
  let adj : ℕ → ℕ → Bool := fun x y => g x y || g y x
  let cyc : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c d =>
  a < 28 ∧ b < 28 ∧ c < 28 ∧ d < 28 ∧ a ≠ c ∧ b ≠ d ∧ adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true
  (∃ z : ℕ → ℕ → Bool, ∀ a b c d : ℕ, cyc a b c d →
    ((if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
     (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
     (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)) % 2 = 0) ∧
¬ (∃ y : ℕ → ℕ → ℤ, ∀ a b c d : ℕ, cyc a b c d →
    (if a < b then 2 * y a b + 1 else -(2 * y b a + 1)) + (if b < c then 2 * y b c + 1 else -(2 * y c b + 1)) +
    (if c < d then 2 * y c d + 1 else -(2 * y d c + 1)) + (if d < a then 2 * y d a + 1 else -(2 * y a d + 1)) = 0) := by
  intro g adj cyc
  constructor
  · exact ⟨L_lib_25598_aux.z,fun _ _ _ _ h => L_lib_25598_aux.even_test h⟩
  · rintro ⟨y,h⟩
    exact L_lib_25598_aux.impossible y h
