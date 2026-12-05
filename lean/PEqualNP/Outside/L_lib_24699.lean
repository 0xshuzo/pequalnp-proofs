import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24699
open PEqualNP.UniformTemplate

theorem iter_succ' (n r m : ℕ) (T : List Rule) : ∀ (k : ℕ) (s : List ℕ),
    iter n r m T (k + 1) s = PEqualNP.UniformTemplate.round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    rw [iter, iter_succ' n r m T k, iter]

theorem fold_length (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length = cur.length + rules.length
  | [], cur => by simp
  | rl :: rest, cur => by
    rw [List.foldl_cons, fold_length n r m prv rest]; simp; ring

theorem fold_prefix (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    ∃ tail, rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ tail
  | [], cur => ⟨[], by simp⟩
  | rl :: rest, cur => by
    rw [List.foldl_cons]
    obtain ⟨tail, h⟩ := fold_prefix n r m prv rest (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: tail, by rw [h]; simp⟩

end PEqualNP.Outside.L_lib_24699

theorem PEqualNP.Outside.L_lib_24699 : (
  ∀ (n r m i : ℕ) (A B : List PEqualNP.UniformTemplate.Rule),
    let T : List PEqualNP.UniformTemplate.Rule := A ++ (PEqualNP.UniformTemplate.Rule.prev i :: B);
    (∀ prv : List ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m T prv) (A.length + 1) = PEqualNP.UniformTemplate.getRel prv i) ∧
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T 1 (T.map fun _ => 0)) (A.length + 1) = 0 ∧
    ∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T (k + 1) (T.map fun _ => 0)) (A.length + 1) =
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) i
  ) := by
  intro n r m i A B T
  have one : ∀ prv : List ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m T prv) (A.length + 1) =
      PEqualNP.UniformTemplate.getRel prv i := by
    intro prv
    set cur0 := A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] with hc0
    have hlen : cur0.length = A.length := by
      have := PEqualNP.Outside.L_lib_24699.fold_length n r m prv A []; simpa using this
    have hs : PEqualNP.UniformTemplate.round n r m T prv = B.foldl
        (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl])
        (cur0 ++ [PEqualNP.UniformTemplate.getRel prv i]) := by
      simp only [T, PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons]
      rfl
    obtain ⟨tail, ht⟩ := PEqualNP.Outside.L_lib_24699.fold_prefix n r m prv B
      (cur0 ++ [PEqualNP.UniformTemplate.getRel prv i])
    rw [hs, ht, List.append_assoc]
    simp [PEqualNP.UniformTemplate.getRel, hlen]
  have zeros : ∀ j, PEqualNP.UniformTemplate.getRel (T.map fun _ => 0) j = 0 := by
    intro j
    unfold PEqualNP.UniformTemplate.getRel
    rw [List.getD_eq_getElem?_getD]
    cases h : (T.map fun _ => (0 : ℕ))[j - 1]? with
    | none => rfl
    | some x =>
      simp only [Option.getD_some]
      have := List.mem_of_getElem? h
      simp at this
      exact this.2
  refine ⟨one, ?_, ?_⟩
  · rw [PEqualNP.Outside.L_lib_24699.iter_succ', one]; exact zeros i
  · intro k
    rw [PEqualNP.Outside.L_lib_24699.iter_succ', one]
