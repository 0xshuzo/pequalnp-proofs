import PEqualNP.Defs
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_26048

private def lit (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

private def good (A : ℕ → Bool) (C : List ℕ) :=
  ∃ l ∈ C, ∃ m ∈ C, lit A l ≠ lit A m

private def sat (F : List (List ℕ)) (A : ℕ → Bool) := ∀ C ∈ F, good A C

private def indexed (F : List (List ℕ)) (A : ℕ → Bool) :=
  ∀ c, c < F.length →
    ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
      lit A ((F.getD c []).getD p 0) ≠ lit A ((F.getD c []).getD q 0)

private theorem indexed_iff (F A) : indexed F A ↔ sat F A := by
  unfold indexed sat good
  simp only [List.forall_mem_iff_getElem, List.exists_mem_iff_getElem]
  constructor <;> intro h i hi <;> specialize h i hi <;>
    simp only [List.getD_eq_getElem _ _ hi] at * <;>
    obtain ⟨p, hp, q, hq, hn⟩ := h <;> refine ⟨p, hp, q, hq, ?_⟩ <;>
    simpa only [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] using hn

private theorem appended (F C A) : sat (F ++ [C]) A ↔ sat F A ∧ good A C := by
  simp [sat]
  grind

private theorem pair (A x y) : good A [x,y] ↔ lit A x ≠ lit A y := by
  simp [good]
  tauto

private theorem triple (A x y z) :
    good A [x,y,z] ↔ good A [x,y] ∨ good A [y,z] := by
  rw [pair, pair]
  simp [good]
  grind

private def sub (a b l : ℕ) := if l / 2 = b then 2 * a + l % 2 else l
private def pull (a b : ℕ) (A : ℕ → Bool) (v : ℕ) := if v = b then A a else A v

private theorem eval_sub (a b A l) : lit A (sub a b l) = lit (pull a b A) l := by
  unfold sub
  split <;> rename_i h
  · have hd : (2*a + l%2)/2 = a := by omega
    have hm : (2*a + l%2)%2 = l%2 := by omega
    simp [lit, hd, hm, pull, h]
  · simp [lit, pull, h]

private theorem mapped (F a b A) :
    sat (F.map (fun C => C.map (sub a b))) A ↔ sat F (pull a b A) := by
  simp [sat, good, eval_sub]

private theorem equalityClause (a b A) : good A [2*a,2*b+1] ↔ A a = A b := by
  rw [pair]
  have hd : (2*b+1)/2 = b := by omega
  have hm : (2*b+1)%2 = 1 := by omega
  simp [lit, hd, hm]

private def vars (F : List (List ℕ)) (X : Finset ℕ) :=
  X.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

private theorem card_bound (F : List (List ℕ)) (X : Finset ℕ) (a b : ℕ) :
    (vars F X).card ≤ (vars (F.map (fun C => C.map (sub a b))) X).card + 1 := by
  let M := F.map (fun C => C.map (sub a b))
  suffices h : vars F X ⊆ insert b (vars M X) from
    (Finset.card_le_card h).trans (Finset.card_insert_le ..)
  intro v hv
  by_cases hb : v = b
  · simp [hb]
  apply Finset.mem_insert_of_mem
  simp only [vars, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hv ⊢
  obtain ⟨c, hc, p, hp, rfl⟩ := hv
  have he : M.getD c [] = (F.getD c []).map (sub a b) :=
    List.getD_map F [] (fun C => C.map (sub a b))
  refine ⟨c, hc, p, by rwa [he, List.length_map], ?_⟩
  rw [he, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hp]
  simp only [sub, ite_eq_right hb]

end PEqualNP.Outside.L_lib_26048

open PEqualNP.Outside.L_lib_26048 in

theorem PEqualNP.Outside.L_lib_26048 : (∀ (Cl : List (List ℕ)) (a b k la lb ld : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let lev : List (List ℕ) → ℕ → Prop := fun F k =>
    ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (varsL F X).card + k
  let sb : ℕ → ℕ := fun l => if l / 2 = b then 2 * a + l % 2 else l
  (((bad (Cl ++ [[2 * a, 2 * b + 1]])) ↔ (bad (Cl.map (fun C => C.map sb)))) ∧
   (lev Cl k → lev (Cl.map (fun C => C.map sb)) (k + 1)) ∧
   ((bad (Cl ++ [[la, lb, ld]])) ↔ (bad (Cl ++ [[la, lb]]) ∧ bad (Cl ++ [[lb, ld]]))))) := by
  intro Cl a b k la lb ld
  dsimp only
  change ((¬ ∃ A, indexed (Cl ++ [[2*a,2*b+1]]) A) ↔
      (¬ ∃ A, indexed (Cl.map (fun C => C.map (sub a b))) A)) ∧
    ((∀ X ⊆ Finset.range Cl.length, X.card ≤ (vars Cl X).card + k) →
      ∀ X ⊆ Finset.range (Cl.map (fun C => C.map (sub a b))).length,
        X.card ≤ (vars (Cl.map (fun C => C.map (sub a b))) X).card + (k+1)) ∧
    ((¬ ∃ A, indexed (Cl ++ [[la,lb,ld]]) A) ↔
      (¬ ∃ A, indexed (Cl ++ [[la,lb]]) A) ∧ (¬ ∃ A, indexed (Cl ++ [[lb,ld]]) A))
  simp only [indexed_iff, appended, mapped, equalityClause, triple, List.length_map]
  refine ⟨not_congr ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨A, h, he⟩
      have eqA : pull a b A = A := by
        funext v
        by_cases hv : v = b <;> simp [pull, hv, he]
      exact ⟨A, by rwa [eqA]⟩
    · rintro ⟨A, h⟩
      exact ⟨pull a b A, h, by simp [pull]⟩
  · intro h X hX
    have := h X hX
    have := card_bound Cl X a b
    omega
  · grind
