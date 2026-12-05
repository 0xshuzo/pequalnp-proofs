import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25279

private abbrev IsPath {n k : ℕ} (c : Fin (n + 1) → Fin k) : Prop :=
  ∀ i : Fin n, c i.castSucc ≠ c i.succ

private abbrev IsCycle {n k : ℕ} (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v

private def paths (n k : ℕ) : Finset (Fin (n + 1) → Fin k) :=
  Finset.univ.filter IsPath

private theorem mem_paths {n k : ℕ} {c : Fin (n + 1) → Fin k} :
    c ∈ paths n k ↔ IsPath c := by
  simp [paths]

private theorem cycle_iff {n k : ℕ} (c : Fin (n + 1) → Fin k) :
    IsCycle c ↔ IsPath c ∧ c (Fin.last n) ≠ c 0 := by
  constructor
  · intro h
    refine ⟨fun i => h i.castSucc i.succ ?_, h (Fin.last n) 0 ?_⟩
    · exact (Nat.mod_eq_of_lt i.succ.isLt).symm
    · simp
  · rintro ⟨hp, he⟩ u
    refine Fin.lastCases ?_ (fun i => ?_) u
    · intro v hv
      have h : v = 0 := Fin.ext (by simpa using hv)
      rw [h]
      exact he
    · intro v hv
      have h : v = i.succ := Fin.ext (hv.trans (Nat.mod_eq_of_lt i.succ.isLt))
      rw [h]
      exact hp i

private theorem path_tail {n k : ℕ} {c : Fin (n + 2) → Fin k} :
    IsPath c ↔ c 0 ≠ Fin.tail c 0 ∧ IsPath (Fin.tail c) := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨hx, ht⟩ i
    exact Fin.cases hx (fun j => ht j) i

private theorem path_cons {n k : ℕ} (x : Fin k) (c : Fin (n + 1) → Fin k) :
    IsPath (Fin.cons x c) ↔ x ≠ c 0 ∧ IsPath c := by
  simpa only [Fin.cons_zero, Fin.tail_cons] using (path_tail (c := Fin.cons x c))

private theorem path_count (n k : ℕ) : (paths n k).card = k * (k - 1) ^ n := by
  induction n with
  | zero =>
    simp [paths, IsPath]
  | succ n ih =>
    let choices : Finset (Σ _ : Fin (n + 1) → Fin k, Fin k) :=
      (paths n k).sigma fun c => Finset.univ.erase (c 0)
    have h : (paths (n + 1) k).card = choices.card := by
      refine Finset.card_bij' (fun c _ => ⟨Fin.tail c, c 0⟩)
        (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
      · intro c hc
        obtain ⟨hx, ht⟩ := path_tail.mp (mem_paths.mp hc)
        exact Finset.mem_sigma.mpr
          ⟨mem_paths.mpr ht, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
      · intro p hp
        obtain ⟨ht, hx⟩ := Finset.mem_sigma.mp hp
        exact mem_paths.mpr ((path_cons ..).mpr ⟨(Finset.mem_erase.mp hx).1, mem_paths.mp ht⟩)
      · intro c _
        exact Fin.cons_self_tail c
      · rintro ⟨c, x⟩ _
        simp
    rw [h]
    simp [choices, Finset.card_erase_of_mem, ih, pow_succ, Nat.mul_assoc]

private theorem equal_ends_count (n k : ℕ) :
    ((paths (n + 1) k).filter fun c => c (Fin.last (n + 1)) = c 0).card =
      (Finset.univ.filter fun c : Fin (n + 1) → Fin k => IsCycle c).card := by
  refine Finset.card_bij' (fun c _ => Fin.tail c)
    (fun c _ => Fin.cons (c (Fin.last n)) c) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hc
    obtain ⟨hx, ht⟩ := path_tail.mp (mem_paths.mp hp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycle_iff _).mpr ⟨ht, ?_⟩⟩
    change c (Fin.last (n + 1)) ≠ Fin.tail c 0
    rw [he]
    exact hx
  · intro c hc
    obtain ⟨ht, hx⟩ := (cycle_iff c).mp (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨mem_paths.mpr ((path_cons ..).mpr ⟨hx, ht⟩), by simp⟩
  · intro c hc
    change Fin.cons (c (Fin.last (n + 1))) (Fin.tail c) = c
    rw [(Finset.mem_filter.mp hc).2, Fin.cons_self_tail]
  · intro c _
    exact Fin.tail_cons ..

end PEqualNP.Outside.L_lib_25279

open PEqualNP.Outside.L_lib_25279

theorem PEqualNP.Outside.L_lib_25279 : (∀ n k : ℕ, 1 ≤ n →
  (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), v.val = (u.val + 1) % (n + 1) → c u ≠ c v).card +
  (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card = k * (k - 1) ^ n) := by
  intro n k hn
  cases n with
  | zero => omega
  | succ n =>
    have hd : (Finset.univ.filter fun c : Fin (n + 2) → Fin k => IsCycle c) =
        (paths (n + 1) k).filter fun c => c (Fin.last (n + 1)) ≠ c 0 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_paths, cycle_iff]
    change (Finset.univ.filter fun c : Fin (n + 2) → Fin k => IsCycle c).card +
      (Finset.univ.filter fun c : Fin (n + 1) → Fin k => IsCycle c).card = _
    rw [hd, ← equal_ends_count, Nat.add_comm, Finset.card_filter_add_card_filter_not]
    exact path_count (n + 1) k
