import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29527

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

private def checkMask (n adjMask mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && adjMask.testBit (32 * u + y)
    else true

private def checkDAG (baseAdj branchMask n s t : ℕ) (dag : CTree) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, adjMask, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask n adjMask maskA packP &&
        checkMask n adjMask maskB packQ
    | Node.branch v children =>
        decide (v < n) && branchMask.testBit v &&
        (List.range n).all fun w =>
          if w == v || baseAdj.testBit (32 * v + w) then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG baseAdj branchMask n s t dag fuel (adjMask ||| (1 <<< (32 * v + w))) cid

private lemma checkMask_step {M : List (List ℕ)} {n adjMask mask pack : ℕ}
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkMask n adjMask mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hAdj u hu_lt (nextOf pack u) h1.1.1 h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {baseAdj branchMask n s t : ℕ} {dag : CTree}
    (hn32 : n ≤ 32) (hs : s < n) (ht : t < n)
    (hBase : ∀ u < n, ∀ y < n, baseAdj.testBit (32 * u + y) = true ↔ y ∈ N.getD u [])
    (hBr : ∀ v < n, branchMask.testBit v = true → (N.getD v []).length ≤ 2)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (adjMask : ℕ) (idx : ℕ)
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkDAG baseAdj branchMask n s t dag fuel adjMask idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing adjMask idx with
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
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hAdj hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hAdj hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hAdj hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hAdj hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hv_lt, hv_br⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hBr v hv_lt hv_br)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || baseAdj.testBit (32 * v + w)) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : baseAdj.testBit (32 * v + w) with
        | false => rfl
        | true => exact False.elim (hwN ((hBase v hv_lt w hw_lt).mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdj' : ∀ u < n, ∀ y < n, (adjMask ||| (1 <<< (32 * v + w))).testBit (32 * u + y) = true → y ∈ M.getD u [] := by
          intro u hu y hy hbit
          rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
          rcases hbit with h1 | h2
          · exact hAdj u hu y hy h1
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
            have hsub : 32 * u + y - (32 * v + w) = 0 := by
              have h22 := h2.2
              cases hd : (32 * u + y - (32 * v + w)) with
              | zero => rfl
              | succ k => rw [hd, Nat.testBit_succ] at h22; simp at h22
            have huv : u = v ∧ y = w := by omega
            rw [huv.1, huv.2]; exact hwM
        exact ih (adjMask ||| (1 <<< (32 * v + w))) cid hAdj' hbranch

private def baseN : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [8, 9]]
private def baseAdj : ℕ := 10297196490495602433311908520300970900708063716610684150335581667224560324486472688561209526665069612083050175918452618914266014421248641842460575490952402944
private def branchMask : ℕ := 120831

private def proofDAG : CTree :=
  CTree.node 62 (CTree.node 31 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 36181 90794 226673663246340730130443 10883984831893991426523552)) (CTree.node 1 (CTree.leaf (Node.win 1012 26635 80546949500928 3652491355391510184363)) (CTree.leaf (Node.win 44375 82600 226747414193838549373355 10883874151499917913391104)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1008 26639 150915693674496 2435006246526679780779)) (CTree.leaf (Node.win 1008 26639 186100065763328 2435006246526679780779))) (CTree.node 1 (CTree.leaf (Node.win 1008 26639 221284437852160 2435006246526679780779)) (CTree.leaf (Node.win 1008 26639 256468809940992 2435006246526679780779))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1008 26639 291653182029824 2435006246526679780779)) (CTree.leaf (Node.win 3060 28683 72454800336228352 3653608248099098067372))) (CTree.node 1 (CTree.leaf (Node.win 5108 26635 2306275399884083200 3652491355391510184363)) (CTree.leaf (Node.win 9204 18443 73787443869880684544 3541810890949252874699)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 44375 82600 226747414193838549373355 10883874151886946006368256)) (CTree.leaf (Node.win 33776 26639 188894659852729595199488 2435006246526679780779))) (CTree.node 1 (CTree.leaf (Node.win 66544 26639 9671406557490161556389888 2435006246526679780779)) (CTree.leaf (Node.branch 9 [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (11, 8), (12, 9), (13, 10), (14, 11), (15, 12), (16, 13)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3061 24586 72067772243251211 3652455326594491253152)) (CTree.leaf (Node.win 7153 16396 432355742432886795 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 42326 88745 226747379290941437252000 10883878042504442845233163)) (CTree.leaf (Node.win 7153 16396 5044041760860274699 2361183241434822675456)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7153 16396 6196963265467121675 2361183241434822675456)) (CTree.leaf (Node.win 7153 16396 7349884770073968651 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 7153 16396 8502806274680815627 2361183241434822675456)) (CTree.leaf (Node.win 7153 16396 9655727779287662603 2361183241434822675456))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7153 16396 10808649283894509579 2361183241434822675456)) (CTree.leaf (Node.win 8177 16396 11961570788501356555 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 7153 16396 13114492293108203531 2361183241434822675456)) (CTree.leaf (Node.win 3059 16396 36038975224283147 2361183241434822675456)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 34134 96937 226673592314646599045184 10884000252183931171012619)) (CTree.leaf (Node.win 2042 18437 1487921833181280 2361255299028860534795))) (CTree.node 1 (CTree.leaf (Node.win 15353 16390 126100799744579338251 2361183241434822608320)) (CTree.leaf (Node.win 36187 82596 226673627217543711293547 10882693559844016129840128))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 80569 17734 10880458477321778942312459 2361184378338435668416)) (CTree.node 1 (CTree.leaf (Node.win 3451 82564 36039800931876971 10882693559844015894961152)) (CTree.leaf (Node.win 80633 17670 10880458477321786424950795 2361184378329845735872)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3579 16900 36040074736042091 2361183311803566793728)) (CTree.leaf (Node.win 15353 17414 126100799744579338251 2361184367334729460160))) (CTree.node 1 (CTree.leaf (Node.win 5115 18436 1152931682812297324 2361255299028860546048)) (CTree.leaf (Node.win 3067 20484 36038975224414315 2363489084444036313088))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3067 24580 36038975224414315 2434970217729660826624)) (CTree.leaf (Node.win 3067 16388 36038975224414315 2361183241434822621184))) (CTree.node 1 (CTree.leaf (Node.win 80569 50502 10880458477321778942312459 229034775556081405935040)) (CTree.leaf (Node.win 3579 82436 36040074736042091 10882693559843466139156480)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 28), (1, 29), (5, 30), (6, 31), (7, 32), (8, 33), (9, 34), (10, 35), (11, 36), (12, 37), (13, 38), (14, 39), (15, 40), (16, 41)])) (CTree.leaf (Node.win 3059 16396 36038975224283275 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 3059 16396 36038975224283307 2361183241434822675456)) (CTree.leaf (Node.win 3059 16396 36038975224283339 2361183241434822675456)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3059 16396 36038975224283371 2361183241434822675456)) (CTree.leaf (Node.win 3059 16396 36038975224283403 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 3059 16396 36038975224283435 2361183241434822675456)) (CTree.leaf (Node.win 4083 16396 36038975224283467 2361183241434822675456)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3059 16396 36038975224283499 2361183241434822675456)) (CTree.leaf (Node.win 7155 16396 1188960479831130507 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 35827 16396 188894695353761032831467 2361183241434822675456)) (CTree.leaf (Node.win 68595 16396 9671406592956008621933067 2361183241434822675456))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 26), (2, 27), (3, 42), (4, 43), (5, 44), (6, 45), (7, 46), (8, 47), (9, 48), (10, 49), (11, 50), (12, 51), (15, 52), (16, 53)])) (CTree.leaf (Node.win 42326 88745 226747379290941437252000 10883890724640993520549899))) (CTree.node 1 (CTree.leaf (Node.win 39921 16396 188912385493097344139275 2361183241434822675456)) (CTree.leaf (Node.win 72689 16396 9671425436016849540087819 2361183241434822675456)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 12 [(0, 16), (3, 17), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (13, 54), (14, 55), (15, 56), (16, 57)])) (CTree.leaf (Node.win 1008 16396 150915693674496 2361183241434822675456))) (CTree.node 1 (CTree.leaf (Node.win 1008 16396 186100065763328 2361183241434822675456)) (CTree.leaf (Node.win 1008 16396 221284437852160 2361183241434822675456)))))))) (CTree.node 31 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1008 16396 256468809940992 2361183241434822675456)) (CTree.node 1 (CTree.leaf (Node.win 1008 16396 291653182029824 2361183241434822675456)) (CTree.leaf (Node.win 38229 92842 226675897031755905896460 10883984868274632166375840)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 36181 94890 226673663246340730130443 10883985985202524126347680)) (CTree.leaf (Node.win 36181 90792 226673663246340730130443 10883984832316203891589120))) (CTree.node 1 (CTree.leaf (Node.win 33776 16396 188894659852729595199488 2361183241434822675456)) (CTree.leaf (Node.win 66544 16396 9671406557490161556389888 2361183241434822675456))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 0), (2, 58), (3, 2), (4, 59), (5, 60), (6, 61), (7, 62), (8, 63), (11, 64), (12, 65), (13, 66), (14, 11), (15, 67), (16, 68)])) (CTree.leaf (Node.win 68277 25930 10880332448589806606225419 3652456463498104471968))) (CTree.node 1 (CTree.leaf (Node.win 2101 26506 72057594043174923 3652456814508601737632)) (CTree.leaf (Node.win 35797 24618 226673663245515022667787 3652455326594524938656)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 52 27531 72355840 3652491365561992970667)) (CTree.leaf (Node.win 43991 16424 226747414193012841910699 3541774862152334737408))) (CTree.node 1 (CTree.leaf (Node.win 48 27535 139460608 2435006256697162567083)) (CTree.leaf (Node.win 101077 25898 11107006039767556868280331 3652456463489782940064)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2613 25994 72057594345164811 3652456463764392477088)) (CTree.leaf (Node.win 35797 25642 226673663245515022667787 3652456452494733771168))) (CTree.node 1 (CTree.leaf (Node.win 2100 29579 72057594412273664 3653608258269580853676)) (CTree.leaf (Node.win 4148 27531 2305843009621594112 3652491365561992970667)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 8244 19339 73786976295279661056 3541810901119735661003)) (CTree.leaf (Node.win 43991 16424 226747414193012841910699 3541774862152703836160))) (CTree.node 1 (CTree.leaf (Node.win 32816 27535 188894659314786317107200 2435006256697162567083)) (CTree.leaf (Node.win 68149 25994 10880332448589257152401419 3652456463764392477088))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 71), (1, 72), (2, 73), (3, 74), (4, 75), (8, 76), (9, 77), (10, 78), (11, 79), (12, 80), (13, 81), (14, 82), (15, 83), (16, 84)])) (CTree.leaf (Node.win 68341 25866 10880332448589814088863755 3652456463489514602912))) (CTree.node 1 (CTree.leaf (Node.win 67829 26122 72058151516508171 3652456804338119246240)) (CTree.leaf (Node.win 35669 90282 226673663245241218502667 1212578274941773656785312)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 65780 27147 2417851639229815827992576 3652491355391510479275)) (CTree.leaf (Node.win 43863 82088 226747414192739037745579 3630319233706589748887552))) (CTree.node 1 (CTree.leaf (Node.win 65776 27151 4835703278459074177400832 2435006246526680075691)) (CTree.leaf (Node.win 65776 27151 6044629098073703352107008 2435006246526680075691))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 65776 27151 7253554917688332526813184 2435006246526680075691)) (CTree.node 1 (CTree.leaf (Node.win 65776 27151 8462480737302961701519360 2435006246526680075691)) (CTree.leaf (Node.win 35669 91306 226673663245241218502667 12092910652599336135983520)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 67828 29195 13298184087819072438276096 3653608248099098362284)) (CTree.leaf (Node.win 69876 27147 14507112141219116788748288 3652491355391510479275))) (CTree.node 1 (CTree.leaf (Node.win 73972 18955 15716109441967031587966976 3541810890949253169611)) (CTree.leaf (Node.win 43863 82088 226747414192739037745579 16928503249467510670655488))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 98544 27151 18322781953534780907716608 2435006246526680075691)) (CTree.leaf (Node.branch 16 [(0, 87), (1, 88), (2, 89), (3, 90), (4, 91), (5, 92), (6, 93), (7, 94), (10, 95), (11, 96), (12, 97), (13, 98), (14, 99), (15, 100)]))) (CTree.node 1 (CTree.leaf (Node.win 3061 25610 72067772243251211 3652456452494398390688)) (CTree.leaf (Node.win 5109 26634 2305853187419017228 3652491355391510544800)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3061 28682 72067772243251211 3653608248099098460576)) (CTree.leaf (Node.win 3061 24584 72067772243251211 3652455326594491645952))) (CTree.node 1 (CTree.leaf (Node.win 11255 16392 73823015270062494123 3541774862152234369024)) (CTree.leaf (Node.win 68277 58698 10880332448589806606225419 230326047641241075024288)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2293 91914 72057601760694283 9675059013731267121775008)) (CTree.leaf (Node.win 35669 24746 226673663245241218502667 3652455326629086003616))) (CTree.node 1 (CTree.leaf (Node.win 244 92939 76442243072 9675059048282320513008043)) (CTree.leaf (Node.win 43863 16552 226747414192739037745579 3541774862255548170240)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 240 92943 145161715712 9673841563173455682604459)) (CTree.leaf (Node.win 240 92943 179521454080 9673841563173455682604459))) (CTree.node 1 (CTree.leaf (Node.win 240 92943 213881192448 9673841563173455682604459)) (CTree.leaf (Node.win 2805 91402 72057910998339595 9675059013380522912514464))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35669 25770 226673663245241218502667 3652456452838230491552)) (CTree.leaf (Node.win 2292 94987 72057979717816320 9675060165175028100891052))) (CTree.node 1 (CTree.leaf (Node.win 4340 92939 2305843429253320704 9675059048282320513008043)) (CTree.leaf (Node.win 8436 84747 73786976749237571584 9674948367817878255698379)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 43863 16552 226747414192739037745579 3541774862633505292288)) (CTree.leaf (Node.win 33008 92943 188894659315308927385600 9673841563173455682604459))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 108), (1, 109), (2, 110), (3, 111), (4, 112), (5, 113), (6, 114), (9, 115), (10, 116), (11, 117), (12, 118), (13, 119), (14, 120), (15, 121)])) (CTree.leaf (Node.branch 3 [(0, 14), (1, 15), (2, 69), (6, 70), (7, 85), (8, 86), (9, 101), (10, 102), (11, 103), (12, 104), (13, 105), (14, 106), (15, 107), (16, 122)]))))))))

private lemma baseAdj_iff : ∀ u < 17, ∀ y < 17, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 17, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 17 4 14 proofDAG 7 baseAdj 123 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29527

theorem PEqualNP.Outside.L_lib_29527 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [8, 9]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29527.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_29527.baseAdj_iff PEqualNP.Outside.L_lib_29527.baseBr_ok hM 7 PEqualNP.Outside.L_lib_29527.baseAdj 123 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_29527.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_29527.proofDAG_ok
