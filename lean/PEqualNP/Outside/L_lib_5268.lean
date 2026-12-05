import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_lib_5268

def codeOf (p : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0

def ofCode (n : Nat) : Fin 6 → Bool := fun k => Nat.testBit n k.val

def mkC (terms : List (Nat × ZMod 4)) (p : Fin 6 → Bool) : ZMod 4 :=
  (terms.filter (fun t => t.1 == codeOf p)).foldl (fun acc t => acc + t.2) 0

theorem codeOf_eq (p : Fin 6 → Bool) :
    codeOf p = (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
               (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) := by
  unfold codeOf; rw [Fin.sum_univ_six]; rfl

theorem codeOf_ofCode (n : Fin 64) : codeOf (ofCode n.val) = n.val := by
  rw [codeOf_eq]; revert n; decide

theorem testBit_sum6 (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6) :
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) k.val =
    match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 := by
  revert b0 b1 b2 b3 b4 b5 k; decide

theorem ofCode_codeOf (p : Fin 6 → Bool) : ofCode (codeOf p) = p := by
  funext k; unfold ofCode; rw [codeOf_eq, testBit_sum6]; fin_cases k <;> rfl

theorem sum_mkC_eq {S : Finset (Fin 6 → Bool)} (terms : List (Nat × ZMod 4))
    (f : (Fin 6 → Bool) → ZMod 4)
    (hnd : (terms.map Prod.fst).Nodup)
    (hmem : ∀ t ∈ terms, t.1 < 64 ∧ ofCode t.1 ∈ S) :
    (∑ p ∈ S, mkC terms p * f p) = (terms.map (fun t => t.2 * f (ofCode t.1))).sum := by
  induction terms with
  | nil => simp [mkC]
  | cons hd tl ih =>
    have hnd_tl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hhd := hmem hd (List.mem_cons_self ..)
    have htl : ∀ t ∈ tl, t.1 < 64 ∧ ofCode t.1 ∈ S := fun t ht => hmem t (List.mem_cons_of_mem _ ht)
    have hsplit : ∀ p : Fin 6 → Bool,
        mkC (hd :: tl) p = (if hd.1 = codeOf p then hd.2 else 0) + mkC tl p := by
      intro p; unfold mkC; simp only [List.filter_cons]
      have hfold : ∀ (l : List (Nat × ZMod 4)) (a : ZMod 4),
          l.foldl (fun acc t => acc + t.2) a = a + l.foldl (fun acc t => acc + t.2) 0 := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x xs ihx => intro a; simp only [List.foldl_cons, zero_add]; rw [ihx (a + x.2), ihx x.2, add_assoc]
      by_cases heq : hd.1 = codeOf p
      · simp only [heq, beq_self_eq_true, ↓reduceIte, List.foldl_cons, zero_add]; rw [hfold]
      · have hne : (hd.1 == codeOf p) = false := beq_false_of_ne heq
        simp [heq, hne]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, ih hnd_tl htl]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single (ofCode hd.1)]
    · have hc := codeOf_ofCode ⟨hd.1, hhd.1⟩; simp [hc]
    · intro p _ hne
      have hcn : hd.1 ≠ codeOf p := by
        intro hc; apply hne; rw [← ofCode_codeOf p, ← hc]
      simp [hcn]
    · intro hnot; exact absurd hhd.2 hnot

theorem sum_mkC_one {S : Finset (Fin 6 → Bool)} (terms : List (Nat × ZMod 4))
    (hnd : (terms.map Prod.fst).Nodup)
    (hmem : ∀ t ∈ terms, t.1 < 64 ∧ ofCode t.1 ∈ S) :
    (∑ p ∈ S, mkC terms p) = (terms.map Prod.snd).sum := by
  have h := sum_mkC_eq terms (fun _ => 1) hnd hmem
  simpa using h

end PEqualNP.Outside.L_lib_5268

theorem PEqualNP.Outside.L_lib_5268 :
    ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  rintro ⟨i, j, hij, h⟩
  have hf6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by intro ⟨v, hv⟩; omega
  rcases hf6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hf6 j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hij (by decide)
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 21)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(1, (1 : ZMod 4)), (2, (3 : ZMod 4)), (22, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 21) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨21, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(1, (1 : ZMod 4)), (2, (3 : ZMod 4)), (22, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(1, (1 : ZMod 4)), (2, (3 : ZMod 4)), (22, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 3)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(1, (1 : ZMod 4)), (4, (3 : ZMod 4)), (6, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 3) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨3, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(1, (1 : ZMod 4)), (4, (3 : ZMod 4)), (6, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(1, (1 : ZMod 4)), (4, (3 : ZMod 4)), (6, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 19)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 19) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨19, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 16)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (20, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 16) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨16, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (20, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (20, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 19)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 19) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨19, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(1, (1 : ZMod 4)), (5, (3 : ZMod 4)), (23, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 3)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(2, (1 : ZMod 4)), (4, (3 : ZMod 4)), (5, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 3) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨3, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(2, (1 : ZMod 4)), (4, (3 : ZMod 4)), (5, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(2, (1 : ZMod 4)), (4, (3 : ZMod 4)), (5, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 18)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 18) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨18, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 16)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (20, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 16) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨16, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (20, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (20, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 18)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 18) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨18, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(2, (1 : ZMod 4)), (6, (3 : ZMod 4)), (22, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 42)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 42) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨42, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 56)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (57, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 56) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨56, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (57, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (57, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 42)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 42) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨42, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(4, (1 : ZMod 4)), (5, (3 : ZMod 4)), (43, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 42)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (43, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 42) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨42, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (43, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (43, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 52)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (53, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 52) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨52, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (53, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(8, (1 : ZMod 4)), (9, (3 : ZMod 4)), (53, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · have hx := (h false (PEqualNP.Outside.L_lib_5268.ofCode 21)).2 ⟨PEqualNP.Outside.L_lib_5268.mkC [(20, (1 : ZMod 4)), (22, (3 : ZMod 4)), (23, (1 : ZMod 4))], ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode 21) ∈ _ ∧ _ at hx
      rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨21, by decide⟩] at hx
      exact absurd hx (by decide)
    · rw [PEqualNP.Outside.L_lib_5268.sum_mkC_one [(20, (1 : ZMod 4)), (22, (3 : ZMod 4)), (23, (1 : ZMod 4))] (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; decide
    · intro k; rw [PEqualNP.Outside.L_lib_5268.sum_mkC_eq [(20, (1 : ZMod 4)), (22, (3 : ZMod 4)), (23, (1 : ZMod 4))] _ (by decide) (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> refine ⟨by decide, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨?_, by decide⟩; change PEqualNP.Outside.L_lib_5268.codeOf (PEqualNP.Outside.L_lib_5268.ofCode _) ∈ _; rw [PEqualNP.Outside.L_lib_5268.codeOf_ofCode ⟨_, by decide⟩]; decide⟩)]; revert k; decide
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
