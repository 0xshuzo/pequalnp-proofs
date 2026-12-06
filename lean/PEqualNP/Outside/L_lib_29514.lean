import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29514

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

private def baseN : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 5], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [5, 6], [7, 8, 16], [7, 8], [0, 8]]
private def baseAdj : ℕ := 14799626823677897271777169198020215932460129730972293562162210285276814613114463935232925341801622740160830199559628199560031465869153498644502246853366741654554281472
private def branchMask : ℕ := 224767

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54613 133802 309319618565796123389962 38685626335790293370175840)) (CTree.leaf (Node.win 3331 168700 1125899906842986 77635708437212450306273280))) (CTree.node 1 (CTree.leaf (Node.win 3331 168700 1125899906842986 116321334664880583896870912)) (CTree.leaf (Node.win 3331 168700 1125899906842986 155006960892548717487468544)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3331 168700 1125899906842986 193692587120216851078066176)) (CTree.leaf (Node.win 3331 168700 1125899906842986 232378213347884984668663808))) (CTree.node 1 (CTree.leaf (Node.win 3331 168700 1125899906842986 271063839575553118259261440)) (CTree.leaf (Node.win 3331 168700 1125899906842986 348435092030889385440456704))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 37372 515 264455981807704166510592 35184372088841)) (CTree.leaf (Node.win 33272 515 264452523044289857585152 35184372088841))) (CTree.node 1 (CTree.leaf (Node.win 33264 515 264452523045389369081856 35184372088841)) (CTree.leaf (Node.win 33248 515 264452523046488875466752 35184372088841)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33216 515 264452523047588185767936 35184372088841)) (CTree.leaf (Node.win 384 515 7971459301376 35184372088841))) (CTree.node 1 (CTree.leaf (Node.win 2474 119381 108087765681471840 611551071288022347558921)) (CTree.leaf (Node.win 259 169724 1 387120718260809318844739584)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 53589 134826 309319616313996309704706 386856262385929395592397152)) (CTree.leaf (Node.win 265 169718 3 387120719412569739172524096))) (CTree.node 1 (CTree.leaf (Node.win 49489 136878 309315004627977882304516 386856265736607518356058176)) (CTree.leaf (Node.win 417 119390 275112787973 1820475737945962543460416)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33089 136894 302231454903673399803910 386856265736607518361268288)) (CTree.leaf (Node.win 385 103038 274877906951 1813392188221658267529280))) (CTree.node 1 (CTree.leaf (Node.win 257 169726 8 387120718259648234565808192)) (CTree.leaf (Node.win 2305 169726 11 387120718259648234565808192))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4361 173814 3458764513820540940 387120862374836310421550144)) (CTree.leaf (Node.win 8457 169718 110680464442257309709 387120719412569739172524096))) (CTree.node 1 (CTree.leaf (Node.win 49473 136894 309315004627977867624462 386856265736607518361268288)) (CTree.leaf (Node.win 33153 70270 264452523040975009873935 1208929278414344753918016)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 65795 169724 1208925819614629174706192 387120718260809318844739584)) (CTree.leaf (Node.win 131329 103038 17 1813392188221658267529280))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 15), (2, 16), (3, 17), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (11, 23), (12, 24), (13, 25), (14, 26), (15, 27), (16, 28), (17, 29)])) (CTree.leaf (Node.win 1283 103036 1125899906842634 3022318007871471814324224))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1283 103036 1125899906842634 4231243827486100989030400)) (CTree.leaf (Node.win 1283 103036 1125899906842634 5440169647100730163736576))) (CTree.node 1 (CTree.leaf (Node.win 1283 103036 1125899906842634 6649095466715359338442752)) (CTree.leaf (Node.win 1283 103036 1125899906842634 7858021286329988513148928)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1283 103036 1125899906842634 11484798745173876037267456)) (CTree.leaf (Node.win 2474 120404 108087765681471840 12700809269686113908305920))) (CTree.node 1 (CTree.leaf (Node.win 1283 105084 1125899906842634 13902650456460728424607744)) (CTree.leaf (Node.win 1283 103036 1125899906842634 15111576204017763561385984))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1283 111228 1125899906842634 16320612704096834993401856)) (CTree.leaf (Node.win 1283 119420 1125899906842634 17535330801350608967315456))) (CTree.node 1 (CTree.leaf (Node.win 1283 103036 1125899906842634 18738353662861651085504512)) (CTree.leaf (Node.win 2474 250453 108087765681471840 21163290004736718317563913)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 16 [(0, 14), (1, 30), (2, 31), (3, 32), (4, 33), (5, 34), (6, 35), (9, 36), (10, 37), (11, 38), (12, 39), (13, 40), (14, 41), (15, 42), (17, 43)])) (CTree.leaf (Node.win 38396 515 264455984068300073218048 35184372088841))) (CTree.node 1 (CTree.leaf (Node.win 39420 515 264456053875193809088512 35184372088841)) (CTree.leaf (Node.win 37368 515 264455981818699282776064 35184372088841)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 41464 515 264563203519727231172608 35184372088841)) (CTree.leaf (Node.win 49632 515 270355481159971536633856 35184372088841))) (CTree.node 1 (CTree.leaf (Node.win 33152 515 264452523057467684290560 35184372088841)) (CTree.leaf (Node.win 65920 515 8462480737320271286894592 35184372088841)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131328 515 309485009821363760422453248 35184372088841)) (CTree.leaf (Node.branch 8 [(2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (9, 44), (10, 45), (11, 46), (12, 47), (13, 48), (14, 49), (15, 50), (16, 51), (17, 52)]))) (CTree.node 1 (CTree.leaf (Node.win 37372 2563 264455981807704166510592 35184372089193)) (CTree.leaf (Node.win 33272 2563 264452523044289857585152 35184372089193))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33264 4623 264452523045389369081856 3458799698192642121)) (CTree.leaf (Node.win 33248 4623 264452523046488875466752 3458799698192642121))) (CTree.node 1 (CTree.leaf (Node.win 33216 4623 264452523047588185767936 3458799698192642121)) (CTree.leaf (Node.win 384 4623 7971459301376 3458799698192642121)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 426 119381 1374624579680 611551071288022347558921)) (CTree.leaf (Node.win 267 169716 97 387120719413730823451455488))) (CTree.node 1 (CTree.leaf (Node.win 53589 132778 309319616313996309704706 386856262277843004535504992)) (CTree.leaf (Node.win 65803 169716 1208925819614629174706288 387120719413730823451455488)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 61), (2, 62), (3, 17), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (11, 23), (12, 24), (13, 25), (14, 26), (15, 27), (16, 63), (17, 29)])) (CTree.leaf (Node.win 1291 103028 1125899906842730 3022319160792976421040128))) (CTree.node 1 (CTree.leaf (Node.win 3331 103036 1125899906842986 4231243827486100989030400)) (CTree.leaf (Node.win 1291 103028 1125899906842730 5440170800022234770452480)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1291 103028 1125899906842730 6649096619636863945158656)) (CTree.leaf (Node.win 1291 103028 1125899906842730 7858022439251493119864832))) (CTree.node 1 (CTree.leaf (Node.win 1291 103028 1125899906842730 11484799898095380643983360)) (CTree.leaf (Node.win 426 120404 1374624579680 12700809269686113908305920))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1291 105076 1125899906842730 13902651609382233031323648)) (CTree.leaf (Node.win 1291 103028 1125899906842730 15111577356939268168101888))) (CTree.node 1 (CTree.leaf (Node.win 1291 111220 1125899906842730 16320650750506487019220992)) (CTree.leaf (Node.win 1291 119412 1125899906842730 17535331954272113574031360)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1291 103028 1125899906842730 18738354815783155692220416)) (CTree.leaf (Node.win 426 250453 1374624579680 21163290004736718317563913))) (CTree.node 1 (CTree.leaf (Node.branch 16 [(0, 60), (1, 64), (2, 65), (3, 66), (4, 67), (5, 68), (6, 69), (9, 70), (10, 71), (11, 72), (12, 73), (13, 74), (14, 75), (15, 76), (17, 77)])) (CTree.leaf (Node.win 38396 2563 264455984068300073218048 35184372089193)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39412 523 264457206796698415804416 35184372088937)) (CTree.leaf (Node.win 37368 2563 264455981818699282776064 35184372089193))) (CTree.node 1 (CTree.leaf (Node.win 41464 2563 264563203519727231172608 35184372089193)) (CTree.leaf (Node.win 49632 4623 270355481159971536633856 3458799698192642121)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33152 4623 264452523057467684290560 3458799698192642121)) (CTree.leaf (Node.win 65920 4623 8462480737320271286894592 3458799698192642121))) (CTree.node 1 (CTree.leaf (Node.win 131328 4623 309485009821363760422453248 3458799698192642121)) (CTree.leaf (Node.branch 8 [(2, 54), (3, 55), (4, 56), (5, 57), (6, 58), (7, 59), (9, 78), (10, 79), (11, 80), (12, 81), (13, 82), (14, 83), (15, 84), (16, 85), (17, 86)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33266 4621 264452523042090834198656 3458834882564730889)) (CTree.leaf (Node.win 33250 4621 264452523042090828955808 3458834882564730889))) (CTree.node 1 (CTree.leaf (Node.win 33218 4621 264452523042090627629248 3458834882564730889)) (CTree.leaf (Node.win 386 4621 1374389534944 3458834882564730889)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 258 4621 1099511628032 3458834882564730889)) (CTree.leaf (Node.win 5389 514 3461016313634238474 35184372089120))) (CTree.node 1 (CTree.leaf (Node.win 1282 4621 1126999418470720 3458834882564730889)) (CTree.leaf (Node.win 37362 8717 264457134728109261586816 110680534811001500681))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 41458 4621 264600096994680510611872 3458834882564730889)) (CTree.leaf (Node.win 49634 4621 270355481145677885473216 3458834882564730889))) (CTree.node 1 (CTree.leaf (Node.win 33154 4621 264452523042074521502176 3458834882564730889)) (CTree.leaf (Node.win 65922 4621 8462480737303778612478464 3458834882564730889)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131330 4621 309485009821346168236409376 3458834882564730889)) (CTree.leaf (Node.branch 1 [(0, 53), (3, 87), (4, 88), (5, 89), (6, 90), (7, 91), (8, 92), (9, 93), (10, 94), (12, 95), (13, 96), (14, 97), (15, 98), (16, 99), (17, 100)]))) (CTree.node 1 (CTree.leaf (Node.win 54613 133802 309319618565796123389962 425541888612471629276152160)) (CTree.leaf (Node.win 3331 168700 1125899906842986 464491970713893786212249600))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3331 176892 1125899906842986 503177707622026362060156928)) (CTree.leaf (Node.win 3331 185084 1125899906842986 541869126127333640449961984))) (CTree.node 1 (CTree.leaf (Node.win 3331 168700 1125899906842986 580548849396898186984042496)) (CTree.leaf (Node.win 3331 234236 1125899906842986 627696956361868724797583360)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 17 [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (9, 7), (10, 101), (11, 102), (12, 103), (13, 104), (14, 105), (15, 106), (16, 107)])) (CTree.leaf (Node.win 5389 2562 3461016313634238474 36063981391053152))) (CTree.node 1 (CTree.leaf (Node.win 35314 4621 264452667157278910054752 3458834882564730889)) (CTree.leaf (Node.win 35298 4621 264452703186075923775840 3458834882564730889)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35266 4621 264452739214872741413216 3458834882564730889)) (CTree.leaf (Node.win 2434 4621 252202953522282848 3458834882564730889))) (CTree.node 1 (CTree.leaf (Node.win 2306 4621 288231475663339872 3458834882564730889)) (CTree.leaf (Node.win 5389 2562 3461016313634238474 324294357542764896)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3330 4621 361414969608110432 3458834882564730889)) (CTree.leaf (Node.win 39410 8717 264457567073673489154400 110680534811001500681))) (CTree.node 1 (CTree.leaf (Node.win 43506 4621 264600565369041757143392 3458834882564730889)) (CTree.leaf (Node.win 51682 4621 270355985548836150968672 3458834882564730889))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35202 4621 264453063474029805961568 3458834882564730889)) (CTree.leaf (Node.win 67970 4621 8462481313764530915901792 3458834882564730889))) (CTree.node 1 (CTree.leaf (Node.win 133378 4621 309485010433835717558796640 3458834882564730889)) (CTree.leaf (Node.branch 11 [(0, 108), (1, 109), (4, 110), (5, 111), (6, 112), (7, 113), (8, 114), (9, 115), (10, 116), (12, 117), (13, 118), (14, 119), (15, 120), (16, 121), (17, 122)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38389 2570 264457136978809563656202 108121575429013856)) (CTree.leaf (Node.win 1281 4622 10 3458799698192707648))) (CTree.node 1 (CTree.leaf (Node.win 53590 132777 309319616315095821332544 3730127792013321)) (CTree.leaf (Node.win 34289 4622 264452527544590949941258 3458799698192707648))))))))

private def dagChunk1 : CTree :=
  CTree.node 28 (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 34273 4622 264452528670490851541002 3458799698192707648)) (CTree.node 1 (CTree.leaf (Node.win 34241 4622 264452529796390557057034 3458799698192707648)) (CTree.leaf (Node.win 1409 4622 7881574225805322 3458799698192707648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1281 4622 9007199254741002 3458799698192707648)) (CTree.leaf (Node.win 4366 1536 3458765613332246592 10484942882471936))) (CTree.node 1 (CTree.leaf (Node.win 53590 134825 309319616315095821332544 120823718103646217)) (CTree.leaf (Node.win 38385 8718 264457148237808632070154 110680499626629477440))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 42481 4622 264600111630279787937802 3458799698192707648)) (CTree.node 1 (CTree.leaf (Node.win 50657 4622 270355496907177069641738 3458799698192707648)) (CTree.leaf (Node.win 34177 4622 264452539929473612513290 3458799698192707648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 66945 4622 8462480755317077610332170 3458799698192707648)) (CTree.leaf (Node.win 132353 4622 19140298416324618 3458799698192707648))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 125), (3, 126), (4, 127), (5, 128), (6, 129), (7, 130), (8, 131), (9, 132), (11, 133), (12, 134), (13, 135), (14, 136), (15, 137), (16, 138), (17, 139)])) (CTree.leaf (Node.win 35146 135861 302231562991163968520544 4611756971527254025)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2442 4661 108087765446656352 4611756387176820745)) (CTree.node 1 (CTree.leaf (Node.win 54741 2602 271540686703113839587338 108121575462699360)) (CTree.leaf (Node.win 3467 4660 109212565841871210 4611756387243929600)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54741 2602 271540686703113839587338 108121575529808224)) (CTree.leaf (Node.win 3467 4660 109212565841871210 4611756387311038464))) (CTree.node 1 (CTree.leaf (Node.win 2346 185045 108087490837119328 271540684521992007725065)) (CTree.leaf (Node.win 3467 4660 109212565841871210 4611756387478810624))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 3370 185045 109213390811070816 271540684521992007725065)) (CTree.node 1 (CTree.leaf (Node.win 54741 2602 271540686703113839587338 108121575798243680)) (CTree.leaf (Node.win 3467 4660 109212565841871210 4611756387579473920)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3467 12852 109212565841871210 152185708977289441280)) (CTree.leaf (Node.win 3467 21044 109212565841871210 5907569859974703099904))) (CTree.node 1 (CTree.leaf (Node.win 35114 217813 302231562991148365676896 8469568898783697172443145)) (CTree.leaf (Node.win 67882 185045 9671406665004524503204192 271540684521992007725065))))))) (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2442 135733 108087765446656352 4611756387747246089)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 142), (1, 143), (2, 144), (3, 145), (4, 146), (8, 147), (9, 148), (10, 149), (11, 150), (12, 151), (13, 152), (14, 153), (15, 154), (16, 155), (17, 156)])) (CTree.leaf (Node.win 2314 168693 108087490568782176 264457134797687731793929)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38389 2570 264457136978809563656202 108121575429276000)) (CTree.leaf (Node.win 3338 168693 109213390475690336 264457134797687731793929))) (CTree.node 1 (CTree.leaf (Node.win 38389 2570 264457136978809563656202 108121575429341536)) (CTree.leaf (Node.win 42485 6666 264600099245380812682250 3566886089249915232))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 38389 10762 264457136978809563656202 110788586017686716768)) (CTree.node 1 (CTree.leaf (Node.win 51530 135861 309315112715468436603232 4611756971527254025)) (CTree.leaf (Node.win 35082 201461 302231562991147862688096 8462485349059392896512009)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 67850 168693 9671406665004523966693728 264457134797687731793929)) (CTree.leaf (Node.win 133386 37621 309485009929432559293858144 264457134797103616241673))) (CTree.node 1 (CTree.leaf (Node.win 54613 2730 309319618565796123389962 108121610023764320)) (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797172335718400)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 54613 2730 309319618565796123389962 108121678743241056)) (CTree.node 1 (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797241055195136)) (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797275414933504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797309774671872)) (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797412853886976))) (CTree.node 1 (CTree.leaf (Node.win 133386 38644 309485009929432559293858144 264457137049247027310592)) (CTree.leaf (Node.win 54613 2730 309319618565796123389962 108121953621148000))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797515933102080)) (CTree.node 1 (CTree.leaf (Node.win 134411 45812 109212290964291946 264604708750139969253376)) (CTree.leaf (Node.win 134411 54004 109212290964291946 270360092901171709095936)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 134411 37620 109212290964291946 264457134797619012317184)) (CTree.leaf (Node.win 134411 103156 109212290964291946 8726937872100057594998784))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 167), (1, 168), (2, 169), (3, 170), (4, 171), (5, 172), (6, 173), (9, 174), (10, 175), (11, 176), (12, 177), (13, 178), (14, 179), (15, 180), (16, 181)])) (CTree.leaf (Node.branch 3 [(0, 123), (1, 124), (2, 140), (6, 141), (7, 157), (8, 158), (9, 159), (10, 160), (11, 161), (12, 162), (13, 163), (14, 164), (15, 165), (16, 166), (17, 182)])))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

private lemma baseAdj_iff : ∀ u < 18, ∀ y < 18, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 18, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 18 8 9 proofDAG 9 baseAdj 183 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29514

theorem PEqualNP.Outside.L_lib_29514 :
    let N : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 5], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [5, 6], [7, 8, 16], [7, 8], [0, 8]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29514.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_29514.baseAdj_iff PEqualNP.Outside.L_lib_29514.baseBr_ok hM 9 PEqualNP.Outside.L_lib_29514.baseAdj 183 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_29514.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_29514.proofDAG_ok
