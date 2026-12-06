import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29263

def base : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [6, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7], [8, 9], [9, 10], [0, 1]]

def dom (v : ℕ) : List ℕ := if v = 11 then [1] else
  (List.range 19).filter fun w => w != v && !(base.getD v []).contains w

def Ready (f : ℕ → ℕ) : List (ℕ × List ℕ) → Prop
  | [] => True
  | (v,d) :: t => f v ∈ d ∧ Ready f t

theorem ready_mem {f : ℕ → ℕ} {ds : List (ℕ × List ℕ)} (h : Ready f ds)
    {r : ℕ × List ℕ} (hr : r ∈ ds) : f r.1 ∈ r.2 := by
  induction ds with
  | nil => contradiction
  | cons p t ih =>
    rcases List.mem_cons.mp hr with e | e
    · subst r; exact h.1
    · exact ih h.2 e

def same (a v w : ℕ) : Bool := a.testBit w == a.testBit v

def covers (a : ℕ) (ds : List (ℕ × List ℕ)) : Bool :=
  (a.testBit 4 != a.testBit 16) && (List.range 19).all fun v =>
    (base.getD v []).any (same a v) ||
    ds.any fun r => (r.1 == v) && r.2.all (same a v)

def Walks (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 16 ∧
  (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
  ∀ i j, p i ≠ q j

theorem walk_of_cover {M : List (List ℕ)} {f : ℕ → ℕ} {a : ℕ} {ds : List (ℕ × List ℕ)}
    (baseArc : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (bound : ∀ v < 19, ∀ w ∈ M.getD v [], w < 19)
    (extra : ∀ v < 19, f v ∈ M.getD v [])
    (hc : covers a ds = true) (hr : Ready f ds) : Walks M := by
  simp only [covers, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hc
  have step (v : Fin 19) : ∃ w : Fin 19, w.val ∈ M.getD v [] ∧ a.testBit w = a.testBit v := by
    have hv := hc.2 v.val (List.mem_range.mpr v.isLt)
    rcases Bool.or_eq_true_iff.mp hv with h | h
    · obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      have hm := baseArc v v.isLt w hw
      exact ⟨⟨w, bound v v.isLt w hm⟩, hm, beq_iff_eq.mp hs⟩
    · obtain ⟨⟨u,d⟩, hm, hs⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hs
      obtain ⟨eu, hgood⟩ := hs
      have eu' : u = v := beq_iff_eq.mp eu
      subst u
      have he := extra v v.isLt
      exact ⟨⟨f v, bound v v.isLt _ he⟩, he,
        beq_iff_eq.mp (List.all_eq_true.mp hgood _ (ready_mem hr hm))⟩
  choose g hg using step
  let path (s : Fin 19) : ℕ → Fin 19 := Nat.rec s fun _ v => g v
  have color (s : Fin 19) (i : ℕ) : a.testBit (path s i).val = a.testBit s.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hg (path s i)).2.trans ih
  refine ⟨fun i => (path 4 i).val, fun i => (path 16 i).val, rfl, rfl,
    fun i => ⟨(hg (path 4 i)).1, (hg (path 16 i)).1⟩, fun i j e => ?_⟩
  exact hc.1 ((color 4 i).symm.trans ((congrArg a.testBit e).trans (color 16 j)))

def Blocked (f : ℕ → ℕ) := ∀ a ds, covers a ds = true → Ready f ds → False

theorem trim {f : ℕ → ℕ} (hb : Blocked f) (v a : ℕ) (d rest good : List ℕ)
    (ds : List (ℕ × List ℕ)) (old : f v ∈ d)
    (split : d.all (fun w => rest.contains w || good.contains w) = true)
    (ok : covers a ((v,good)::ds) = true) (others : Ready f ds) : f v ∈ rest := by
  have h := List.all_eq_true.mp split _ old
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact List.contains_iff_mem.mp h
  · exact False.elim (hb _ _ ok ⟨List.contains_iff_mem.mp h, others⟩)

def Valid (M : List (List ℕ)) := ∀ v < 19,
  (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
  (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

theorem pick {M : List (List ℕ)} (h : Valid M) (v : ℕ) (hv : v < 19) :
    ∃ w ∈ M.getD v [], w ∈ dom v := by
  by_cases e : v = 11
  · subst v; exact ⟨1, (h 11 hv).1 1 (by decide), by decide⟩
  by_contra hn
  have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra he
    obtain ⟨hw', hne⟩ := (h v hv).2.1 w hw
    exact hn ⟨w, hw, by simpa [dom, e, hw', hne, List.getD] using he⟩
  have small : ∀ i : Fin 19, i.val ≠ 11 → (base.getD i.val []).toFinset.card ≤ 2 := by decide
  have : (base.getD v []).toFinset.card ≤ 2 := small ⟨v,hv⟩ e
  have := Finset.card_le_card sub
  have := (h v hv).2.2
  omega

set_option maxHeartbeats 8000000 in
theorem certificate (f : ℕ → ℕ) (hb : Blocked f) (hd : ∀ v < 19, f v ∈ dom v) : False := by
  have h0 := trim hb 16 19285 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18] [0, 2, 4, 6, 11, 14] [1, 3, 5, 7, 10, 12, 13, 15, 17, 18] [] (hd 16 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h1 := trim hb 9 150869 [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18] [2, 4, 6, 8, 11, 14, 17] [1, 3, 5, 7, 12, 13, 15, 16, 18] [] (hd 9 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h2 := trim hb 12 410966 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18] [4, 6, 8, 10, 14, 17, 18] [0, 3, 5, 7, 9, 11, 13, 15, 16] [] (hd 12 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h3 := trim hb 13 421202 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [0, 5, 7, 9, 12, 15, 16] [1, 4, 6, 8, 10, 11, 14, 17, 18] [] (hd 13 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h4 := trim hb 18 413020 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [5, 7, 9, 12, 13, 15, 16] [2, 3, 4, 6, 8, 10, 11, 14, 17] [(13, [0, 5, 7, 9, 12, 15, 16])] (hd 18 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h5 := trim hb 10 150876 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17] [1, 5, 7, 9, 12, 13, 15, 16] [2, 3, 4, 6, 8, 11, 14, 17] [(13, [0, 5, 7, 9, 12, 15, 16])] (hd 10 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h6 := trim hb 17 153941 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] [1, 3, 5, 7, 13, 15, 16, 18] [0, 2, 4, 6, 8, 11, 12, 14] [] (hd 17 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h7 := trim hb 6 24149 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 3, 5, 13, 15, 16, 17, 18] [0, 2, 4, 9, 10, 11, 12, 14] [(17, [1, 3, 5, 7, 13, 15, 16, 18])] (hd 6 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h6, trivial⟩
  have h8 := trim hb 1 413010 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18] [0, 3, 5, 7, 9, 12, 15, 16] [4, 6, 8, 10, 11, 14, 17, 18] [] (hd 1 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h9 := trim hb 2 419162 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [1, 6, 8, 10, 13, 14, 17, 18] [0, 5, 7, 9, 11, 12, 15, 16] [] (hd 2 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h10 := trim hb 8 22869 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 5, 7, 10, 13, 15, 16, 18] [0, 2, 4, 6, 11, 12, 14] [] (hd 8 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h11 := trim hb 14 24085 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 3, 7, 8, 13, 15, 16, 17, 18] [0, 2, 4, 9, 10, 11, 12] [(17, [1, 3, 5, 7, 13, 15, 16, 18])] (hd 14 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h6, trivial⟩
  have h12 := trim hb 0 417110 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18] [1, 2, 4, 6, 8, 10, 14, 17, 18] [3, 5, 7, 9, 13, 15, 16] [] (hd 0 (by decide)) (by decide +kernel) (by decide +kernel) trivial
  have h13 := trim hb 4 7701 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [1, 3, 6, 7, 8, 13, 15, 16, 17, 18] [0, 2, 9, 10, 11, 12] [(17, [1, 3, 5, 7, 13, 15, 16, 18])] (hd 4 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h6, trivial⟩
  have h14 := trim hb 7 32952 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18] [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 17, 18] [3, 4, 5, 15] [(2, [1, 6, 8, 10, 13, 14, 17, 18])] (hd 7 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h9, trivial⟩
  have h15 := trim hb 15 32824 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [3, 4, 5] [(2, [1, 6, 8, 10, 13, 14, 17, 18])] (hd 15 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h9, trivial⟩
  have h16 := trim hb 5 56 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [3, 4] [(2, [1, 6, 8, 10, 13, 14, 17, 18])] (hd 5 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h9, trivial⟩
  have h17 := trim hb 9 415057 [2, 4, 6, 8, 11, 14, 17] [4, 6, 8, 14, 17] [2, 11] [(12, [4, 6, 8, 10, 14, 17, 18])] (h1) (by decide +kernel) (by decide +kernel) ⟨h2, trivial⟩
  have h18 := trim hb 16 148304 [0, 2, 4, 6, 11, 14] [4, 6, 14] [0, 2, 11] [(9, [4, 6, 8, 14, 17])] (h0) (by decide +kernel) (by decide +kernel) ⟨h17, trivial⟩
  have h19 := trim hb 4 24 [1, 3, 6, 7, 8, 13, 15, 16, 17, 18] [1, 6, 7, 8, 13, 15, 16, 17, 18] [3] [(2, [1, 6, 8, 10, 13, 14, 17, 18])] (h13) (by decide +kernel) (by decide +kernel) ⟨h9, trivial⟩
  have h20 := trim hb 4 8212 [1, 6, 7, 8, 13, 15, 16, 17, 18] [1, 6, 7, 8, 15, 16, 17, 18] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h19) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h21 := trim hb 14 16412 [1, 3, 7, 8, 13, 15, 16, 17, 18] [1, 7, 8, 13, 15, 16, 17, 18] [3] [(13, [0, 5, 7, 9, 12, 15, 16])] (h11) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h22 := trim hb 6 16476 [1, 3, 5, 13, 15, 16, 17, 18] [1, 5, 13, 15, 16, 17, 18] [3] [(13, [0, 5, 7, 9, 12, 15, 16])] (h7) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h23 := trim hb 8 16732 [1, 3, 5, 7, 10, 13, 15, 16, 18] [1, 5, 7, 10, 13, 15, 16, 18] [3] [(13, [0, 5, 7, 9, 12, 15, 16])] (h10) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h24 := trim hb 14 24596 [1, 7, 8, 13, 15, 16, 17, 18] [1, 7, 8, 15, 16, 17, 18] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h21) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h25 := trim hb 6 24660 [1, 5, 13, 15, 16, 17, 18] [1, 5, 15, 16, 17, 18] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h22) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h26 := trim hb 8 24916 [1, 5, 7, 10, 13, 15, 16, 18] [1, 5, 7, 10, 15, 16, 18] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h23) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h27 := trim hb 4 133653 [1, 6, 7, 8, 15, 16, 17, 18] [1, 6, 7, 8, 15, 16, 18] [17] [(8, [1, 5, 7, 10, 15, 16, 18])] (h20) (by decide +kernel) (by decide +kernel) ⟨h26, trivial⟩
  have h28 := trim hb 17 147804 [1, 3, 5, 7, 13, 15, 16, 18] [1, 5, 7, 13, 15, 16, 18] [3] [(13, [0, 5, 7, 9, 12, 15, 16])] (h6) (by decide +kernel) (by decide +kernel) ⟨h3, trivial⟩
  have h29 := trim hb 14 150037 [1, 7, 8, 15, 16, 17, 18] [1, 7, 8, 15, 16, 18] [17] [(8, [1, 5, 7, 10, 15, 16, 18])] (h24) (by decide +kernel) (by decide +kernel) ⟨h26, trivial⟩
  have h30 := trim hb 6 150101 [1, 5, 15, 16, 17, 18] [1, 5, 15, 16, 18] [17] [(8, [1, 5, 7, 10, 15, 16, 18])] (h25) (by decide +kernel) (by decide +kernel) ⟨h26, trivial⟩
  have h31 := trim hb 10 152916 [1, 5, 7, 9, 12, 13, 15, 16] [1, 5, 7, 9, 13, 15, 16] [12] [] (h5) (by decide +kernel) (by decide +kernel) trivial
  have h32 := trim hb 17 155988 [1, 5, 7, 13, 15, 16, 18] [1, 5, 7, 15, 16, 18] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h28) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h33 := trim hb 10 157012 [1, 5, 7, 9, 13, 15, 16] [1, 5, 7, 9, 15, 16] [13] [(1, [0, 3, 5, 7, 9, 12, 15, 16])] (h31) (by decide +kernel) (by decide +kernel) ⟨h8, trivial⟩
  have h34 := trim hb 4 264213 [1, 6, 7, 8, 15, 16, 18] [1, 6, 7, 8, 15, 16] [18] [(10, [1, 5, 7, 9, 15, 16])] (h27) (by decide +kernel) (by decide +kernel) ⟨h33, trivial⟩
  have h35 := trim hb 14 280597 [1, 7, 8, 15, 16, 18] [1, 7, 8, 15, 16] [18] [(10, [1, 5, 7, 9, 15, 16])] (h29) (by decide +kernel) (by decide +kernel) ⟨h33, trivial⟩
  have h36 := trim hb 6 280661 [1, 5, 15, 16, 18] [1, 5, 15, 16] [18] [(10, [1, 5, 7, 9, 15, 16])] (h30) (by decide +kernel) (by decide +kernel) ⟨h33, trivial⟩
  have h37 := trim hb 8 280917 [1, 5, 7, 10, 15, 16, 18] [1, 5, 7, 10, 15, 16] [18] [(10, [1, 5, 7, 9, 15, 16])] (h26) (by decide +kernel) (by decide +kernel) ⟨h33, trivial⟩
  have h38 := trim hb 17 411989 [1, 5, 7, 15, 16, 18] [1, 5, 7, 15, 16] [18] [(10, [1, 5, 7, 9, 15, 16])] (h32) (by decide +kernel) (by decide +kernel) ⟨h33, trivial⟩
  have h39 := trim hb 18 415056 [5, 7, 9, 12, 13, 15, 16] [5, 7, 9, 13, 15, 16] [12] [(12, [4, 6, 8, 10, 14, 17, 18])] (h4) (by decide +kernel) (by decide +kernel) ⟨h2, trivial⟩
  have h40 := trim hb 4 6167 [1, 6, 7, 8, 15, 16] [6, 7, 8, 15, 16] [1] [(18, [5, 7, 9, 13, 15, 16])] (h34) (by decide +kernel) (by decide +kernel) ⟨h39, trivial⟩
  have h41 := trim hb 14 22551 [1, 7, 8, 15, 16] [7, 8, 15, 16] [1] [(18, [5, 7, 9, 13, 15, 16])] (h35) (by decide +kernel) (by decide +kernel) ⟨h39, trivial⟩
  have h42 := trim hb 6 22615 [1, 5, 15, 16] [5, 15, 16] [1] [(18, [5, 7, 9, 13, 15, 16])] (h36) (by decide +kernel) (by decide +kernel) ⟨h39, trivial⟩
  have h43 := trim hb 8 22871 [1, 5, 7, 10, 15, 16] [5, 7, 10, 15, 16] [1] [(18, [5, 7, 9, 13, 15, 16])] (h37) (by decide +kernel) (by decide +kernel) ⟨h39, trivial⟩
  have h44 := trim hb 17 153943 [1, 5, 7, 15, 16] [5, 7, 15, 16] [1] [(18, [5, 7, 9, 13, 15, 16])] (h38) (by decide +kernel) (by decide +kernel) ⟨h39, trivial⟩
  have h45 := trim hb 1 415058 [0, 3, 5, 7, 9, 12, 15, 16] [0, 3, 5, 7, 9, 15, 16] [12] [] (h8) (by decide +kernel) (by decide +kernel) trivial
  have h46 := trim hb 18 419156 [5, 7, 9, 13, 15, 16] [5, 7, 9, 15, 16] [13] [(1, [0, 3, 5, 7, 9, 15, 16])] (h39) (by decide +kernel) (by decide +kernel) ⟨h45, trivial⟩
  have h47 := trim hb 13 423250 [0, 5, 7, 9, 12, 15, 16] [0, 5, 7, 9, 15, 16] [12] [] (h3) (by decide +kernel) (by decide +kernel) trivial
  have h48 := trim hb 8 458495 [5, 7, 10, 15, 16] [5, 7, 10, 15] [16] [(7, [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 17, 18])] (h43) (by decide +kernel) (by decide +kernel) ⟨h14, trivial⟩
  have h49 := trim hb 2 321018 [1, 6, 8, 10, 13, 14, 17, 18] [1, 6, 8, 10, 13, 14, 18] [17] [(8, [5, 7, 10, 15])] (h9) (by decide +kernel) (by decide +kernel) ⟨h48, trivial⟩
  have h50 := trim hb 12 321022 [4, 6, 8, 10, 14, 17, 18] [4, 6, 8, 10, 14, 18] [17] [(8, [5, 7, 10, 15])] (h2) (by decide +kernel) (by decide +kernel) ⟨h48, trivial⟩
  have h51 := trim hb 0 327166 [1, 2, 4, 6, 8, 10, 14, 17, 18] [1, 2, 4, 6, 8, 10, 14, 18] [17] [(8, [5, 7, 10, 15])] (h12) (by decide +kernel) (by decide +kernel) ⟨h48, trivial⟩
  have h52 := trim hb 9 327167 [4, 6, 8, 14, 17] [4, 6, 8, 14] [17] [(8, [5, 7, 10, 15])] (h17) (by decide +kernel) (by decide +kernel) ⟨h48, trivial⟩
  have split53 : f 6 ∈ [5, 15, 16] := h42
  simp only [List.mem_cons, List.not_mem_nil, or_false] at split53
  rcases split53 with eqr | eqr | eqr
  · have br53 : f 6 ∈ [5] := by simp [eqr]
    have h54 := trim hb 3 112 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [6] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [(6, [5]), (14, [7, 8, 15, 16])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h55 := trim hb 2 120 [1, 6, 8, 10, 13, 14, 18] [6] [1, 8, 10, 13, 14, 18] [(6, [5]), (14, [7, 8, 15, 16])] (h49) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h56 := trim hb 5 421178 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 2, 7, 9, 12, 16] [1, 8, 10, 11, 13, 14, 17, 18] [(2, [6])] (h16) (by decide +kernel) (by decide +kernel) ⟨h55, trivial⟩
    have h57 := trim hb 15 453946 [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 2, 9, 12, 16] [1, 8, 10, 11, 13, 14, 17, 18] [(2, [6])] (h15) (by decide +kernel) (by decide +kernel) ⟨h55, trivial⟩
    have h58 := trim hb 7 453818 [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 17, 18] [0, 2, 6, 9, 12] [1, 10, 11, 13, 14, 17, 18] [(2, [6])] (h14) (by decide +kernel) (by decide +kernel) ⟨h55, trivial⟩
    have h59 := trim hb 13 124 [0, 5, 7, 9, 15, 16] [5] [0, 7, 9, 15, 16] [(6, [5]), (14, [7, 8, 15, 16])] (h47) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h60 := trim hb 1 8316 [0, 3, 5, 7, 9, 15, 16] [3, 5] [0, 7, 9, 15, 16] [(6, [5]), (14, [7, 8, 15, 16])] (h45) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h61 := trim hb 5 4661 [0, 2, 7, 9, 12, 16] [7, 16] [0, 2, 9, 12] [(3, [6])] (h56) (by decide +kernel) (by decide +kernel) ⟨h54, trivial⟩
    have h62 := trim hb 12 8318 [4, 6, 8, 10, 14, 18] [4, 6] [8, 10, 14, 18] [(6, [5]), (14, [7, 8, 15, 16])] (h50) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h63 := trim hb 0 14462 [1, 2, 4, 6, 8, 10, 14, 18] [1, 2, 4, 6] [8, 10, 14, 18] [(6, [5]), (14, [7, 8, 15, 16])] (h51) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h64 := trim hb 18 14463 [5, 7, 9, 15, 16] [5] [7, 9, 15, 16] [(6, [5]), (14, [7, 8, 15, 16])] (h46) (by decide +kernel) (by decide +kernel) ⟨br53, h41, trivial⟩
    have h65 := trim hb 15 37429 [0, 2, 9, 12, 16] [16] [0, 2, 9, 12] [(3, [6])] (h57) (by decide +kernel) (by decide +kernel) ⟨h54, trivial⟩
    exact hb 21205 [(7, [0, 2, 6, 9, 12]), (15, [16])] (by decide +kernel) ⟨h58, h65, trivial⟩
  · have br53 : f 6 ∈ [15] := by simp [eqr]
    have h67 := trim hb 5 49232 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [14] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [(6, [15])] (h16) (by decide +kernel) (by decide +kernel) ⟨br53, trivial⟩
    have h68 := trim hb 3 16432 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [14] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18] [(5, [14])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h69 := trim hb 2 16440 [1, 6, 8, 10, 13, 14, 18] [14] [1, 6, 8, 10, 13, 18] [(5, [14])] (h49) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h70 := trim hb 15 437562 [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 2, 9, 12, 14, 16] [1, 8, 10, 11, 13, 17, 18] [(2, [14])] (h15) (by decide +kernel) (by decide +kernel) ⟨h69, trivial⟩
    have h71 := trim hb 7 437434 [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 17, 18] [0, 2, 6, 9, 12, 14] [1, 10, 11, 13, 17, 18] [(2, [14])] (h14) (by decide +kernel) (by decide +kernel) ⟨h69, trivial⟩
    have h72 := trim hb 13 16444 [0, 5, 7, 9, 15, 16] [5] [0, 7, 9, 15, 16] [(5, [14])] (h47) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h73 := trim hb 1 24636 [0, 3, 5, 7, 9, 15, 16] [3, 5] [0, 7, 9, 15, 16] [(5, [14])] (h45) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h74 := trim hb 12 24638 [4, 6, 8, 10, 14, 18] [4, 14] [6, 8, 10, 18] [(5, [14])] (h50) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h75 := trim hb 0 30782 [1, 2, 4, 6, 8, 10, 14, 18] [1, 2, 4, 14] [6, 8, 10, 18] [(5, [14])] (h51) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h76 := trim hb 18 30783 [5, 7, 9, 15, 16] [5] [7, 9, 15, 16] [(5, [14])] (h46) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h77 := trim hb 15 37429 [0, 2, 9, 12, 14, 16] [14, 16] [0, 2, 9, 12] [(3, [14])] (h70) (by decide +kernel) (by decide +kernel) ⟨h68, trivial⟩
    have h78 := trim hb 7 37557 [0, 2, 6, 9, 12, 14] [6, 14] [0, 2, 9, 12] [(3, [14])] (h71) (by decide +kernel) (by decide +kernel) ⟨h68, trivial⟩
    have h79 := trim hb 10 292927 [1, 5, 7, 9, 15, 16] [1, 5] [7, 9, 15, 16] [(5, [14])] (h33) (by decide +kernel) (by decide +kernel) ⟨h67, trivial⟩
    have h80 := trim hb 4 435674 [6, 7, 8, 15, 16] [16] [6, 7, 8, 15] [(2, [14]), (5, [14])] (h40) (by decide +kernel) (by decide +kernel) ⟨h69, h67, trivial⟩
    have h81 := trim hb 14 32880 [7, 8, 15, 16] [15] [7, 8, 16] [(3, [14]), (6, [15])] (h41) (by decide +kernel) (by decide +kernel) ⟨h68, br53, trivial⟩
    exact hb 132474 [(1, [3, 5]), (2, [14]), (10, [1, 5]), (14, [15])] (by decide +kernel) ⟨h73, h69, h79, h81, trivial⟩
  · have br53 : f 6 ∈ [16] := by simp [eqr]
    have h83 := trim hb 2 304570 [1, 6, 8, 10, 13, 14, 18] [1, 8, 10, 13, 18] [6, 14] [(6, [16]), (8, [5, 7, 10, 15])] (h49) (by decide +kernel) (by decide +kernel) ⟨br53, h48, trivial⟩
    have h84 := trim hb 7 49400 [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 17, 18] [0, 1, 2, 9, 10, 11, 12, 13, 17, 18] [6, 14] [(2, [1, 8, 10, 13, 18])] (h14) (by decide +kernel) (by decide +kernel) ⟨h83, trivial⟩
    have h85 := trim hb 12 304574 [4, 6, 8, 10, 14, 18] [4, 8, 10, 18] [6, 14] [(6, [16]), (8, [5, 7, 10, 15])] (h50) (by decide +kernel) (by decide +kernel) ⟨br53, h48, trivial⟩
    have h86 := trim hb 0 310718 [1, 2, 4, 6, 8, 10, 14, 18] [1, 2, 4, 8, 10, 18] [6, 14] [(6, [16]), (8, [5, 7, 10, 15])] (h51) (by decide +kernel) (by decide +kernel) ⟨br53, h48, trivial⟩
    have h87 := trim hb 9 310719 [4, 6, 8, 14] [4, 8] [6, 14] [(6, [16]), (8, [5, 7, 10, 15])] (h52) (by decide +kernel) (by decide +kernel) ⟨br53, h48, trivial⟩
    have h88 := trim hb 16 442303 [4, 6, 14] [4] [6, 14] [(6, [16])] (h18) (by decide +kernel) (by decide +kernel) ⟨br53, trivial⟩
    have h89 := trim hb 5 16440 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [14] [(2, [1, 8, 10, 13, 18])] (h16) (by decide +kernel) (by decide +kernel) ⟨h83, trivial⟩
    have h90 := trim hb 15 49208 [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] [0, 1, 2, 8, 9, 10, 11, 12, 13, 16, 17, 18] [14] [(2, [1, 8, 10, 13, 18])] (h15) (by decide +kernel) (by decide +kernel) ⟨h83, trivial⟩
    have split91 : f 9 ∈ [4, 8] := h87
    simp only [List.mem_cons, List.not_mem_nil, or_false] at split91
    rcases split91 with eqr | eqr
    · have br91 : f 9 ∈ [4] := by simp [eqr]
      have h92 := trim hb 5 568 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 17, 18] [9] [(2, [1, 8, 10, 13, 18]), (9, [4])] (h89) (by decide +kernel) (by decide +kernel) ⟨h83, br91, trivial⟩
      have h93 := trim hb 15 33336 [0, 1, 2, 8, 9, 10, 11, 12, 13, 16, 17, 18] [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18] [9] [(2, [1, 8, 10, 13, 18]), (9, [4])] (h90) (by decide +kernel) (by decide +kernel) ⟨h83, br91, trivial⟩
      have h94 := trim hb 7 17104 [0, 1, 2, 9, 10, 11, 12, 13, 17, 18] [0, 1, 2, 10, 11, 12, 13, 17, 18] [9] [(9, [4]), (15, [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18])] (h84) (by decide +kernel) (by decide +kernel) ⟨br91, h93, trivial⟩
      have split95 : f 8 ∈ [5, 7, 10, 15] := h48
      simp only [List.mem_cons, List.not_mem_nil, or_false] at split95
      rcases split95 with eqr | eqr | eqr | eqr
      · have br95 : f 8 ∈ [5] := by simp [eqr]
        have h96 := trim hb 3 16752 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [6, 8, 14] [0, 1, 2, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18] [(8, [5])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨br95, trivial⟩
        have h97 := trim hb 13 16764 [0, 5, 7, 9, 15, 16] [5] [0, 7, 9, 15, 16] [(8, [5])] (h47) (by decide +kernel) (by decide +kernel) ⟨br95, trivial⟩
        have h98 := trim hb 5 404530 [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 17, 18] [0, 2, 7, 8, 12, 16] [1, 10, 11, 13, 17, 18] [(3, [6, 8, 14]), (13, [5])] (h92) (by decide +kernel) (by decide +kernel) ⟨h96, h97, trivial⟩
        have h99 := trim hb 15 437298 [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18] [0, 2, 8, 12, 16] [1, 10, 11, 13, 17, 18] [(3, [6, 8, 14]), (13, [5])] (h93) (by decide +kernel) (by decide +kernel) ⟨h96, h97, trivial⟩
        have h100 := trim hb 7 437426 [0, 1, 2, 10, 11, 12, 13, 17, 18] [0, 2, 12] [1, 10, 11, 13, 17, 18] [(3, [6, 8, 14]), (13, [5])] (h94) (by decide +kernel) (by decide +kernel) ⟨h96, h97, trivial⟩
        exact hb 37045 [(3, [6, 8, 14]), (7, [0, 2, 12])] (by decide +kernel) ⟨h96, h100, trivial⟩
      · have br95 : f 8 ∈ [7] := by simp [eqr]
        have h102 := trim hb 3 33200 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [7, 8, 15] [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18] [(6, [16]), (8, [7])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨br53, br95, trivial⟩
        have h103 := trim hb 15 16848 [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18] [8] [0, 1, 2, 10, 11, 12, 13, 16, 17, 18] [(8, [7])] (h93) (by decide +kernel) (by decide +kernel) ⟨br95, trivial⟩
        have h104 := trim hb 5 49616 [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 17, 18] [7, 8] [0, 1, 2, 10, 11, 12, 13, 16, 17, 18] [(8, [7])] (h92) (by decide +kernel) (by decide +kernel) ⟨br95, trivial⟩
        have h105 := trim hb 2 440 [1, 8, 10, 13, 18] [8] [1, 10, 13, 18] [(5, [7, 8]), (6, [16]), (8, [7])] (h83) (by decide +kernel) (by decide +kernel) ⟨h104, br53, br95, trivial⟩
        have h106 := trim hb 7 421082 [0, 1, 2, 10, 11, 12, 13, 17, 18] [0, 2, 12] [1, 10, 11, 13, 17, 18] [(2, [8]), (15, [8])] (h94) (by decide +kernel) (by decide +kernel) ⟨h105, h103, trivial⟩
        exact hb 20693 [(7, [0, 2, 12]), (15, [8])] (by decide +kernel) ⟨h106, h103, trivial⟩
      · have br95 : f 8 ∈ [10] := by simp [eqr]
        have h108 := trim hb 5 131640 [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 17, 18] [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 18] [17] [(2, [1, 8, 10, 13, 18]), (8, [10]), (9, [4])] (h92) (by decide +kernel) (by decide +kernel) ⟨h83, br95, br91, trivial⟩
        have h109 := trim hb 15 164408 [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18] [0, 1, 2, 8, 10, 11, 12, 13, 16, 18] [17] [(2, [1, 8, 10, 13, 18]), (8, [10]), (9, [4])] (h93) (by decide +kernel) (by decide +kernel) ⟨h83, br95, br91, trivial⟩
        have h110 := trim hb 7 148176 [0, 1, 2, 10, 11, 12, 13, 17, 18] [0, 1, 2, 10, 11, 12, 13, 18] [17] [(8, [10]), (9, [4]), (15, [0, 1, 2, 8, 10, 11, 12, 13, 16, 18])] (h94) (by decide +kernel) (by decide +kernel) ⟨br95, br91, h109, trivial⟩
        have h111 := trim hb 17 310975 [5, 7, 15, 16] [5, 7, 15] [16] [(7, [0, 1, 2, 10, 11, 12, 13, 18])] (h44) (by decide +kernel) (by decide +kernel) ⟨h110, trivial⟩
        have h112 := trim hb 3 164272 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [7, 8, 15, 17] [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 16, 18] [(6, [16]), (17, [5, 7, 15])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨br53, h111, trivial⟩
        have h113 := trim hb 5 6197 [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 18] [1, 7, 8, 10, 13, 16, 18] [0, 2, 11, 12] [(3, [7, 8, 15, 17])] (h108) (by decide +kernel) (by decide +kernel) ⟨h112, trivial⟩
        have h114 := trim hb 2 164280 [1, 8, 10, 13, 18] [8] [1, 10, 13, 18] [(6, [16]), (17, [5, 7, 15])] (h83) (by decide +kernel) (by decide +kernel) ⟨br53, h111, trivial⟩
        have h115 := trim hb 15 306234 [0, 1, 2, 8, 10, 11, 12, 13, 16, 18] [0, 2, 8, 12, 16] [1, 10, 11, 13, 18] [(2, [8])] (h109) (by decide +kernel) (by decide +kernel) ⟨h114, trivial⟩
        have h116 := trim hb 7 290010 [0, 1, 2, 10, 11, 12, 13, 18] [0, 2, 12] [1, 10, 11, 13, 18] [(2, [8]), (15, [0, 2, 8, 12, 16])] (h110) (by decide +kernel) (by decide +kernel) ⟨h114, h115, trivial⟩
        have h117 := trim hb 5 53461 [1, 7, 8, 10, 13, 16, 18] [7] [1, 8, 10, 13, 16, 18] [(7, [0, 2, 12])] (h113) (by decide +kernel) (by decide +kernel) ⟨h116, trivial⟩
        have h118 := trim hb 3 4277 [7, 8, 15, 17] [7] [8, 15, 17] [(5, [7]), (7, [0, 2, 12])] (h112) (by decide +kernel) (by decide +kernel) ⟨h117, h116, trivial⟩
        have h119 := trim hb 13 4285 [0, 5, 7, 9, 15, 16] [0, 5, 7] [9, 15, 16] [(5, [7]), (7, [0, 2, 12])] (h47) (by decide +kernel) (by decide +kernel) ⟨h117, h116, trivial⟩
        have h120 := trim hb 1 12477 [0, 3, 5, 7, 9, 15, 16] [0, 3, 5, 7] [9, 15, 16] [(5, [7]), (7, [0, 2, 12])] (h45) (by decide +kernel) (by decide +kernel) ⟨h117, h116, trivial⟩
        have h121 := trim hb 18 14527 [5, 7, 9, 15, 16] [5, 7] [9, 15, 16] [(5, [7]), (7, [0, 2, 12])] (h46) (by decide +kernel) (by decide +kernel) ⟨h117, h116, trivial⟩
        have h122 := trim hb 15 36917 [0, 2, 8, 12, 16] [8, 16] [0, 2, 12] [(3, [7])] (h115) (by decide +kernel) (by decide +kernel) ⟨h118, trivial⟩
        exact hb 20693 [(7, [0, 2, 12]), (15, [8, 16])] (by decide +kernel) ⟨h116, h122, trivial⟩
      · have br95 : f 8 ∈ [15] := by simp [eqr]
        have h124 := trim hb 3 33200 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [7, 8, 15] [0, 1, 2, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18] [(6, [16]), (8, [15])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨br53, br95, trivial⟩
        have h125 := trim hb 5 49488 [0, 1, 2, 7, 8, 10, 11, 12, 13, 16, 17, 18] [8] [0, 1, 2, 7, 10, 11, 12, 13, 16, 17, 18] [(8, [15])] (h92) (by decide +kernel) (by decide +kernel) ⟨br95, trivial⟩
        have h126 := trim hb 2 33208 [1, 8, 10, 13, 18] [8] [1, 10, 13, 18] [(6, [16]), (8, [15])] (h83) (by decide +kernel) (by decide +kernel) ⟨br53, br95, trivial⟩
        have h127 := trim hb 15 437306 [0, 1, 2, 8, 10, 11, 12, 13, 16, 17, 18] [0, 2, 8, 12, 16] [1, 10, 11, 13, 17, 18] [(2, [8])] (h93) (by decide +kernel) (by decide +kernel) ⟨h126, trivial⟩
        have h128 := trim hb 7 421082 [0, 1, 2, 10, 11, 12, 13, 17, 18] [0, 2, 12] [1, 10, 11, 13, 17, 18] [(2, [8]), (15, [0, 2, 8, 12, 16])] (h94) (by decide +kernel) (by decide +kernel) ⟨h126, h127, trivial⟩
        exact hb 53461 [(5, [8]), (7, [0, 2, 12])] (by decide +kernel) ⟨h125, h128, trivial⟩
    · have br91 : f 9 ∈ [8] := by simp [eqr]
      have h130 := trim hb 5 408639 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] [7, 8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 17, 18] [(9, [8])] (h89) (by decide +kernel) (by decide +kernel) ⟨br91, trivial⟩
      have h131 := trim hb 15 441407 [0, 1, 2, 8, 9, 10, 11, 12, 13, 16, 17, 18] [8, 9, 16] [0, 1, 2, 10, 11, 12, 13, 17, 18] [(9, [8])] (h90) (by decide +kernel) (by decide +kernel) ⟨br91, trivial⟩
      have h132 := trim hb 7 425175 [0, 1, 2, 9, 10, 11, 12, 13, 17, 18] [9] [0, 1, 2, 10, 11, 12, 13, 17, 18] [(9, [8]), (15, [8, 9, 16])] (h84) (by decide +kernel) (by decide +kernel) ⟨br91, h131, trivial⟩
      have h133 := trim hb 3 35509 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [0, 2, 7, 9, 11, 15] [1, 6, 8, 10, 12, 13, 14, 16, 17, 18] [(7, [9])] (hd 3 (by decide)) (by decide +kernel) (by decide +kernel) ⟨h132, trivial⟩
      have h134 := trim hb 15 19157 [8, 9, 16] [9] [8, 16] [(7, [9])] (h131) (by decide +kernel) (by decide +kernel) ⟨h132, trivial⟩
      have h135 := trim hb 13 35389 [0, 5, 7, 9, 15, 16] [0, 5, 9, 15] [7, 16] [(15, [9])] (h47) (by decide +kernel) (by decide +kernel) ⟨h134, trivial⟩
      have h136 := trim hb 4 35477 [6, 7, 8, 15, 16] [6, 8, 16] [7, 15] [(7, [9])] (h40) (by decide +kernel) (by decide +kernel) ⟨h132, trivial⟩
      have h137 := trim hb 3 37429 [0, 2, 7, 9, 11, 15] [0, 2, 9, 15] [7, 11] [(15, [9])] (h133) (by decide +kernel) (by decide +kernel) ⟨h134, trivial⟩
      have h138 := trim hb 8 16880 [5, 7, 10, 15] [10, 15] [5, 7] [(3, [0, 2, 9, 15]), (15, [9])] (h48) (by decide +kernel) (by decide +kernel) ⟨h137, h134, trivial⟩
      have h139 := trim hb 1 43581 [0, 3, 5, 7, 9, 15, 16] [0, 3, 5, 9, 15] [7, 16] [(15, [9])] (h45) (by decide +kernel) (by decide +kernel) ⟨h134, trivial⟩
      have h140 := trim hb 18 47679 [5, 7, 9, 15, 16] [5, 9, 15] [7, 16] [(15, [9])] (h46) (by decide +kernel) (by decide +kernel) ⟨h134, trivial⟩
      have h141 := trim hb 14 51861 [7, 8, 15, 16] [8, 16] [7, 15] [(7, [9])] (h41) (by decide +kernel) (by decide +kernel) ⟨h132, trivial⟩
      have h142 := trim hb 5 51925 [7, 8, 9, 16] [7, 9] [8, 16] [(7, [9])] (h130) (by decide +kernel) (by decide +kernel) ⟨h132, trivial⟩
      have h143 := trim hb 17 147952 [5, 7, 15, 16] [15, 16] [5, 7] [(3, [0, 2, 9, 15]), (15, [9])] (h44) (by decide +kernel) (by decide +kernel) ⟨h137, h134, trivial⟩
      exact hb 278207 [(5, [7, 9]), (7, [9]), (17, [15, 16])] (by decide +kernel) ⟨h142, h132, h143, trivial⟩

end PEqualNP.Outside.L_lib_29263

open PEqualNP.Outside.L_lib_29263

theorem PEqualNP.Outside.L_lib_29263 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [6, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7], [8, 9], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  change Valid M at h
  change Walks M
  classical
  let f (v : ℕ) := if hv : v < 19 then (pick h v hv).choose else 0
  have spec (v : ℕ) (hv : v < 19) : f v ∈ M.getD v [] ∧ f v ∈ dom v := by
    simpa only [f, dite_eq_left hv] using (pick h v hv).choose_spec
  by_contra hn
  have hb : Blocked f := fun _ _ hc hr => hn (walk_of_cover
    (fun v hv => (h v hv).1) (fun v hv w hw => ((h v hv).2.1 w hw).1)
    (fun v hv => (spec v hv).1) hc hr)
  exact certificate f hb (fun v hv => (spec v hv).2)
