import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28916

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (5 * u)) &&& 31

private def hasEdge (N : List (List ℕ)) (added : List (ℕ × ℕ)) (u y : ℕ) : Bool :=
  (N.getD u []).contains y || added.contains (u, y)

private def checkMask (N : List (List ℕ)) (n : ℕ) (added : List (ℕ × ℕ)) (mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && hasEdge N added u y
    else true

private def checkDAG (N : List (List ℕ)) (n s t : ℕ) (dag : CTree) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, added, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask N n added maskA packP &&
        checkMask N n added maskB packQ
    | Node.branch v children =>
        decide (v < n) && decide ((N.getD v []).length ≤ 2) &&
        (List.range n).all fun w =>
          if w == v || (N.getD v []).contains w then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG N n s t dag fuel ((v, w) :: added) cid

private lemma hasEdge_sound {N M : List (List ℕ)} {added : List (ℕ × ℕ)} {u y : ℕ}
    (hN : ∀ w ∈ N.getD u [], w ∈ M.getD u [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (h : hasEdge N added u y = true) : y ∈ M.getD u [] := by
  unfold hasEdge at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hN y (by simpa [List.contains_iff_mem] using h1)
  · exact hAdd (u, y) (by simpa [List.contains_iff_mem] using h2)

private lemma checkMask_step {N M : List (List ℕ)} {n : ℕ} {added : List (ℕ × ℕ)} {mask pack : ℕ}
    (hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkMask N n added mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hasEdge_sound (hNM u hu_lt) hAdd h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {n s t : ℕ} {dag : CTree}
    (hs : s < n) (ht : t < n)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (added : List (ℕ × ℕ)) (idx : ℕ)
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkDAG N n s t dag fuel added idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing added idx with
  | zero => exact Bool.noConfusion hchk
  | succ fuel ih =>
    unfold checkDAG at hchk
    cases hnd : dag.get idx with
    | win maskA maskB packP packQ =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hd, hsA⟩, htB⟩, hchkA⟩, hchkB⟩ := hchk
      let p : ℕ → ℕ := fun i => (nextOf packP)^[i] s
      let q : ℕ → ℕ := fun i => (nextOf packQ)^[i] t
      have hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hNM hAdd hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hNM hAdd hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hNM hAdd hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hNM hAdd hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hv_lt, hv_len⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hv_len
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || (N.getD v []).contains w) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : (N.getD v []).contains w with
        | false => rfl
        | true => exact False.elim (hwN (List.contains_iff_mem.mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdd' : ∀ p ∈ (v, w) :: added, p.2 ∈ M.getD p.1 [] := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwM
          · exact hAdd p hp'
        exact ih ((v, w) :: added) cid hAdd' hbranch

private def baseN : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 195 772 7516192961 80264348835840)) (CTree.leaf (Node.win 195 796 7516192961 115448723152896))) (CTree.node 1 (CTree.leaf (Node.win 195 788 7516192961 150633095110656)) (CTree.leaf (Node.win 195 804 7516192961 185817532211200)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3 836 1 221003984674816)) (CTree.leaf (Node.win 10 836 32864 221003984674816))) (CTree.node 1 (CTree.leaf (Node.win 50 836 38797440 221003984674816)) (CTree.leaf (Node.win 34 285 33554592 2228227))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 836 225 221003984674816)) (CTree.leaf (Node.win 194 285 41875931328 2228227))) (CTree.node 1 (CTree.leaf (Node.win 202 261 110595440832 2)) (CTree.leaf (Node.win 202 277 110595440832 2097156)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 289 110595440832 5)) (CTree.leaf (Node.win 6 313 1088 5373955))) (CTree.node 1 (CTree.leaf (Node.win 14 449 35904 7516192774)) (CTree.leaf (Node.win 22 449 2101312 7516192774)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 449 33559616 7516192774)) (CTree.leaf (Node.win 70 313 2147489856 5373955))) (CTree.node 1 (CTree.leaf (Node.win 134 313 68719483968 5373955)) (CTree.leaf (Node.win 518 313 35184372098112 5373955)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 13), (3, 14), (4, 15), (5, 16), (6, 17), (7, 18), (9, 19)])) (CTree.leaf (Node.win 14 385 35904 7))) (CTree.node 1 (CTree.leaf (Node.win 22 385 2101312 7)) (CTree.leaf (Node.win 38 385 33559616 7))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 13), (3, 21), (4, 22), (5, 23), (6, 17), (7, 18), (9, 19)])) (CTree.leaf (Node.win 202 257 110595440832 8))) (CTree.node 1 (CTree.leaf (Node.win 202 769 110595440832 9)) (CTree.leaf (Node.branch 0 [(2, 10), (4, 11), (5, 12), (6, 20), (7, 24), (8, 25), (9, 26)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 65 221112538628096)) (CTree.leaf (Node.win 7 1016 65 221112572182528))) (CTree.node 1 (CTree.leaf (Node.win 7 1016 65 221112639291392)) (CTree.leaf (Node.win 7 1016 65 221112672845824))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 65 221112706400256)) (CTree.leaf (Node.win 7 1016 65 221112739954688))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 27), (3, 28), (4, 29), (6, 30), (7, 31), (8, 32), (9, 33)])) (CTree.leaf (Node.win 6 281 1088 131075)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 242 261 144993943744 2)) (CTree.leaf (Node.win 14 273 35904 4))) (CTree.node 1 (CTree.leaf (Node.win 14 289 35904 5)) (CTree.leaf (Node.win 14 257 35904 8))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 769 35904 9)) (CTree.leaf (Node.branch 0 [(2, 36), (4, 37), (5, 38), (6, 14), (7, 21), (8, 39), (9, 40)]))) (CTree.node 1 (CTree.leaf (Node.win 22 265 2101312 3)) (CTree.leaf (Node.win 242 269 144993943744 65539)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22 297 2101312 163843)) (CTree.leaf (Node.win 22 457 2101312 7516389379))) (CTree.node 1 (CTree.leaf (Node.win 22 393 2101312 229379)) (CTree.leaf (Node.win 22 265 2101312 262147)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22 777 2101312 294915)) (CTree.leaf (Node.branch 3 [(0, 42), (2, 43), (5, 44), (6, 45), (7, 46), (8, 47), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.win 38 281 33559616 131075)) (CTree.leaf (Node.win 70 281 2147489856 131075)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 134 281 68719483968 131075)) (CTree.leaf (Node.win 518 281 35184372098112 131075))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 35), (3, 41), (4, 49), (5, 50), (6, 51), (7, 52), (9, 53)])) (CTree.leaf (Node.win 210 265 144956195008 3))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 210 269 144956195008 65539)) (CTree.leaf (Node.win 210 297 144956195008 163843))) (CTree.node 1 (CTree.leaf (Node.win 210 261 144956195008 2)) (CTree.leaf (Node.win 14 305 35904 5242884)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 58), (4, 59), (5, 38), (6, 14), (7, 21), (8, 39), (9, 40)])) (CTree.leaf (Node.win 22 457 1052736 7516389379))) (CTree.node 1 (CTree.leaf (Node.win 38 457 33559616 7516389379)) (CTree.leaf (Node.branch 2 [(1, 13), (3, 60), (4, 61), (5, 62), (6, 17), (7, 18), (9, 19)])))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22 393 1052736 229379)) (CTree.leaf (Node.win 38 393 33559616 229379))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 13), (3, 60), (4, 64), (5, 65), (6, 17), (7, 18), (9, 19)])) (CTree.leaf (Node.win 210 265 144956195008 262147)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 210 777 144956195008 294915)) (CTree.leaf (Node.branch 3 [(0, 55), (2, 56), (5, 57), (6, 63), (7, 66), (8, 67), (9, 68)]))) (CTree.node 1 (CTree.leaf (Node.win 7 984 65 221146795606016)) (CTree.leaf (Node.win 7 976 65 221146798620672))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 976 65 221146799669248)) (CTree.leaf (Node.win 7 976 65 221146800717824))) (CTree.node 1 (CTree.leaf (Node.win 7 976 65 221146801766400)) (CTree.leaf (Node.branch 4 [(0, 54), (1, 69), (3, 70), (6, 71), (7, 72), (8, 73), (9, 74)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 65 221146898366464)) (CTree.leaf (Node.win 7 1008 65 221146931789824))) (CTree.node 1 (CTree.leaf (Node.win 7 1008 65 221146998898688)) (CTree.leaf (Node.win 7 1008 65 221147032453120)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1008 65 221147066007552)) (CTree.leaf (Node.win 7 1008 65 221147099561984))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 75), (3, 76), (4, 77), (6, 78), (7, 79), (8, 80), (9, 81)])) (CTree.leaf (Node.win 226 285 179348439232 2228227)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 960 65 221215511805952)) (CTree.leaf (Node.win 7 960 65 221284231282688))) (CTree.node 1 (CTree.leaf (Node.win 7 960 65 221318591021056)) (CTree.leaf (Node.branch 7 [(1, 9), (3, 34), (4, 82), (5, 83), (6, 84), (8, 85), (9, 86)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 514 285 35184372089120 2228227)) (CTree.leaf (Node.branch 1 [(0, 4), (3, 5), (4, 6), (5, 7), (7, 8), (8, 87), (9, 88)]))) (CTree.node 1 (CTree.leaf (Node.win 67 900 193 256254928756736)) (CTree.leaf (Node.win 66 285 1073742016 2228227)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 74 900 3221258432 256254928756736)) (CTree.leaf (Node.win 114 900 4333764800 256254928756736))) (CTree.node 1 (CTree.leaf (Node.win 98 285 5402263744 2228227)) (CTree.leaf (Node.win 3 900 1 256254928756736))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 10 900 32864 256254928756736)) (CTree.leaf (Node.win 50 900 38797440 256254928756736))) (CTree.node 1 (CTree.leaf (Node.win 202 293 110595440832 67108869)) (CTree.leaf (Node.win 138 325 103079248096 2147483654)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6 385 1088 7)) (CTree.leaf (Node.win 70 385 2147489856 7))) (CTree.node 1 (CTree.leaf (Node.win 7 952 65 256289394524160)) (CTree.leaf (Node.win 7 952 65 256289428078592))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 65 256297011380224)) (CTree.leaf (Node.win 7 952 65 256289528741888))) (CTree.node 1 (CTree.leaf (Node.win 7 952 65 256289562296320)) (CTree.leaf (Node.win 7 952 65 256289595850752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 18), (3, 102), (4, 103), (6, 104), (7, 105), (8, 106), (9, 107)])) (CTree.leaf (Node.win 518 385 35184372098112 7))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 100), (3, 21), (4, 22), (5, 23), (6, 101), (7, 108), (9, 109)])) (CTree.leaf (Node.branch 0 [(2, 10), (4, 11), (5, 98), (6, 99), (7, 110), (8, 25), (9, 26)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 242 265 144993943744 3)) (CTree.leaf (Node.branch 2 [(1, 35), (3, 41), (4, 44), (5, 50), (6, 51), (7, 52), (9, 53)]))) (CTree.node 1 (CTree.leaf (Node.win 7 920 65 256323651502080)) (CTree.leaf (Node.win 7 976 65 256331170709504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 912 65 256323655565312)) (CTree.leaf (Node.win 7 912 65 256323656613888))) (CTree.node 1 (CTree.leaf (Node.win 7 912 65 256323657662464)) (CTree.leaf (Node.branch 4 [(0, 113), (1, 57), (3, 114), (6, 115), (7, 116), (8, 117), (9, 118)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 178 333 137477751008 2147680259)) (CTree.leaf (Node.branch 0 [(2, 36), (4, 59), (5, 38), (6, 14), (7, 21), (8, 39), (9, 40)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 13), (3, 121), (4, 46), (5, 65), (6, 17), (7, 18), (9, 19)])) (CTree.leaf (Node.win 242 265 144993943744 262147)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 242 777 144993943744 294915)) (CTree.leaf (Node.branch 3 [(0, 112), (2, 43), (5, 119), (6, 120), (7, 122), (8, 123), (9, 124)]))) (CTree.node 1 (CTree.leaf (Node.win 7 952 65 256323754262528)) (CTree.leaf (Node.win 7 944 65 256323787685888))))))))

private def dagChunk1 : CTree :=
  CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1008 65 256331370987520)) (CTree.leaf (Node.win 7 944 65 256323888349184))) (CTree.node 1 (CTree.leaf (Node.win 7 944 65 256323921903616)) (CTree.leaf (Node.win 7 944 65 256323955458048)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 125), (3, 126), (4, 127), (6, 128), (7, 129), (8, 130), (9, 131)])) (CTree.leaf (Node.win 7 960 65 256399883894784))) (CTree.node 1 (CTree.leaf (Node.win 7 896 65 256461087178752)) (CTree.node 1 (CTree.leaf (Node.win 7 896 65 256495446917120)) (CTree.leaf (Node.branch 7 [(1, 9), (3, 111), (4, 132), (5, 83), (6, 133), (8, 134), (9, 135)])))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 27), (3, 102), (4, 103), (6, 104), (7, 105), (8, 106), (9, 107)])) (CTree.leaf (Node.branch 4 [(0, 54), (1, 69), (3, 114), (6, 115), (7, 116), (8, 117), (9, 118)]))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 138), (3, 126), (4, 127), (6, 128), (7, 129), (8, 130), (9, 131)])) (CTree.leaf (Node.branch 7 [(1, 9), (3, 137), (4, 139), (5, 83), (6, 133), (8, 134), (9, 135)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 95), (3, 96), (4, 97), (5, 7), (7, 136), (8, 140), (9, 88)])) (CTree.leaf (Node.win 578 285 35194035765440 2228227))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 90), (1, 91), (3, 92), (4, 93), (5, 94), (8, 141), (9, 142)])) (CTree.node 1 (CTree.leaf (Node.win 7 768 65 291370581360640)) (CTree.leaf (Node.branch 9 [(2, 0), (3, 1), (4, 2), (5, 3), (6, 89), (7, 143), (8, 144)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 1 8 proofDAG 11 [] 145 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28916

theorem PEqualNP.Outside.L_lib_28916 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28916.checkDAG_sound (by omega) (by omega) hM 11 [] 145 (by simp) PEqualNP.Outside.L_lib_28916.proofDAG_ok
