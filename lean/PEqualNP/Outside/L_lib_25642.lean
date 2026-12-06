import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25642_aux

def g (x y : ℕ) : Bool := decide (x < y ∧
  (y < 3 ∨ (x < 3 ∧ 3 ≤ y ∧ y < 15 ∧ (y-3)%3=x) ∨
  (3 ≤ x ∧ y < 15 ∧ (y=x+1 ∨ (x=3 ∧ y=14))) ∨
  (3 ≤ x ∧ x < 15 ∧ y=15+(x-3)%4) ∨
  (15 ≤ x ∧ y < 19 ∧ (y=x+1 ∨ (x=15 ∧ y=18)))))

def adj (x y : ℕ) := g (min x y) (max x y)

def z (a b : ℕ) : Bool :=
  ([(0,9),(1,4),(1,7),(1,10),(2,5),(3,4),(6,7),(7,8),(10,11),(11,12),(15,16)] :
    List (ℕ × ℕ)).contains (a,b)

abbrev Q := ℕ × ℕ × ℕ × ℕ

def test (a b c d : ℕ) : ℕ :=
  (if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
  (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
  (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)

def ns (u : ℕ) : List ℕ := (List.range 19).filter (adj u)

def walks : List Q :=
  (List.range 19).flatMap (fun a => (ns a).flatMap (fun b => (ns b).flatMap
    (fun c => ((ns c).filter (fun d => decide (a≠c ∧ b≠d) && adj d a)).map (fun d => (a,b,c,d)))))

lemma included {a b c d : ℕ} (ha : a<19) (hb : b<19) (hc : c<19) (hd : d<19) (hac : a≠c) (hbd : b≠d)
    (hab : adj a b=true) (hbc : adj b c=true) (hcd : adj c d=true) (hda : adj d a=true) :
    (a,b,c,d) ∈ walks := by
  unfold walks
  refine List.mem_flatMap.2 ⟨a,List.mem_range.2 ha,List.mem_flatMap.2 ⟨b,?_,List.mem_flatMap.2 ⟨c,?_,?_⟩⟩⟩
  · simp [ns,hb,hab]
  · simp [ns,hc,hbc]
  · apply List.mem_map.2
    exact ⟨d,by simp [ns,hd,hcd,hac,hbd,hda],rfl⟩

def checkQ (q : Q) : Bool := decide (test q.1 q.2.1 q.2.2.1 q.2.2.2 % 2=0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma all_walks : walks.all checkQ = true := by decide +kernel

lemma extract_all {α : Type} (L : List α) (f : α → Bool) (h : L.all f=true)
    (v : α) (hv : v∈L) : f v=true := List.all_eq_true.1 h v hv

lemma even_test {a b c d : ℕ} (h : (a,b,c,d) ∈ walks) : test a b c d % 2=0 := by
  have hh : checkQ (a,b,c,d)=true := extract_all walks checkQ all_walks (a,b,c,d) h
  exact of_decide_eq_true hh

def wt (y : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ := if a < b then 2*y a b+1 else -(2*y b a+1)

set_option maxHeartbeats 800000 in
lemma impossible (y : ℕ → ℕ → ℤ)
    (h : ∀ a b c d : ℕ, a < 19 → b < 19 → c < 19 → d < 19 → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
      adj a b = true → adj b c = true → adj c d = true → adj d a = true →
      wt y a b+wt y b c+wt y c d+wt y d a=0) : False := by
  have key (a b c d : Nat) (hADJ : (a < 19 ∧ b < 19 ∧ c < 19 ∧ d < 19 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true)) :
      wt y a b+wt y b c+wt y c d+wt y d a=0 := by
    obtain ⟨ha,hb,hc,hd,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hADJ
    exact h a b c d ha hb hc hd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h01 := key 0 1 4 3 (by decide)
  have h02 := key 0 1 7 6 (by decide)
  have h03 := key 0 1 10 9 (by decide)
  have h04 := key 0 1 13 12 (by decide)
  have h05 := key 0 2 14 3 (by decide)
  have h06 := key 0 2 5 6 (by decide)
  have h07 := key 0 2 8 9 (by decide)
  have h08 := key 0 2 11 12 (by decide)
  have h09 := key 1 2 5 4 (by decide)
  have h10 := key 1 2 8 7 (by decide)
  have h11 := key 1 2 11 10 (by decide)
  have h12 := key 1 2 14 13 (by decide)
  have h13 := key 3 4 16 15 (by decide)
  have h14 := key 3 14 18 15 (by decide)
  have h15 := key 4 5 17 16 (by decide)
  have h16 := key 5 6 18 17 (by decide)
  have h17 := key 6 7 15 18 (by decide)
  have h18 := key 7 8 16 15 (by decide)
  have h19 := key 8 9 17 16 (by decide)
  have h20 := key 9 10 18 17 (by decide)
  have h21 := key 10 11 15 18 (by decide)
  have h22 := key 11 12 16 15 (by decide)
  have h23 := key 12 13 17 16 (by decide)
  have h24 := key 13 14 18 17 (by decide)
  have h25 := key 15 16 17 18 (by decide)
  norm_num [wt] at h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  have hT : 4*(2*y 0 1+2*y 1 2-2*y 0 2+1)=0 := by
    linear_combination h01+h02+h03+h04-h05-h06-h07-h08+h09+h10+h11+h12+h13-h14+h15+h16+h17+h18+h19+h20+h21+h22+h23+h24+3*h25
  omega

end PEqualNP.Outside.L_lib_25642_aux

theorem PEqualNP.Outside.L_lib_25642 :
    ∃ (n : ℕ) (g : ℕ → ℕ → Bool), n < 28 ∧
  (∃ z : ℕ → ℕ → Bool, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
    ((if z (min a b) (max a b) = true then 1 else 0) + (if z (min b c) (max b c) = true then 1 else 0) +
     (if z (min c d) (max c d) = true then 1 else 0) + (if z (min d a) (max d a) = true then 1 else 0) +
     (if a < b then 1 else 0) + (if b < c then 1 else 0) + (if c < d then 1 else 0) + (if d < a then 1 else 0)) % 2 = 0) ∧
  ¬ (∃ y : ℕ → ℕ → ℤ, ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    g (min a b) (max a b) = true → g (min b c) (max b c) = true → g (min c d) (max c d) = true → g (min d a) (max d a) = true →
    (if a < b then 2 * y a b + 1 else -(2 * y b a + 1)) + (if b < c then 2 * y b c + 1 else -(2 * y c b + 1)) +
    (if c < d then 2 * y c d + 1 else -(2 * y d c + 1)) + (if d < a then 2 * y d a + 1 else -(2 * y a d + 1)) = 0) := by
  refine ⟨19,L_lib_25642_aux.g,by decide,⟨L_lib_25642_aux.z,?_⟩,?_⟩
  · intro a b c d ha hb hc hd _ _ _ _ hac hbd hab hbc hcd hda
    exact L_lib_25642_aux.even_test (L_lib_25642_aux.included ha hb hc hd hac hbd hab hbc hcd hda)
  · rintro ⟨y,h⟩
    exact L_lib_25642_aux.impossible y h
