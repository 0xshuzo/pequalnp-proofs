import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29458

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

private def baseN : List (List ℕ) := [[10, 11], [0, 9], [5, 6], [12, 13], [2, 5], [14, 15], [7, 16], [8, 17], [1, 9], [0, 3], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [6, 7, 15], [6, 7], [7, 8], [1, 8]]
private def baseAdj : ℕ := 14857212920248049980290855399635886951258925513127493708794206375612720522983782388519811169478567634430323626605691128050872353296767319967401559586692330094076103680
private def branchMask : ℕ := 240639

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 152234 66901 38693896133726816205930784 9671406561420650206992394)) (CTree.leaf (Node.win 152763 65860 38693894984077458208587786 9671406556919249600780288))) (CTree.node 1 (CTree.leaf (Node.win 514 20988 35184372089120 7088161413904296449024)) (CTree.leaf (Node.win 152763 66372 38693894984077458208587786 9671406556997314926352384)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 152747 66388 38693896136998962810191882 9671406557067683672627200)) (CTree.leaf (Node.win 148130 69980 38693890369189661915480352 9671411168606367542286336))) (CTree.node 1 (CTree.leaf (Node.win 152763 66372 38693894984077458208587786 9671406557138052414707712)) (CTree.leaf (Node.win 131714 86396 38685626227915008310772000 9678494718330672479867904))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 152763 66372 38693894984077458208587786 9671406557208421158885376)) (CTree.leaf (Node.win 153771 67412 38693896241707654146555915 9671406561782389532530688))) (CTree.node 1 (CTree.leaf (Node.win 152747 68436 38693896136998962810191882 9671406701429162353104896)) (CTree.leaf (Node.win 156843 70484 38694074839832176871505930 9671411169035177076725760)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 152747 74580 38693896136998962810191882 9671554131336932697839616)) (CTree.leaf (Node.win 169147 82756 38950083365773136494985226 9678490107143831859238912))) (CTree.node 1 (CTree.leaf (Node.win 152763 99140 38693894984077458208587786 9898080148632454733764608)) (CTree.leaf (Node.win 152763 66372 38693894984077458208587786 9671406557489896135596032)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131586 20988 38685626228266267916108064 7088161413904296449024)) (CTree.leaf (Node.branch 9 [(1, 2), (2, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14), (16, 15), (17, 16)]))) (CTree.node 1 (CTree.leaf (Node.win 152747 65876 38693896136998962810191882 9671406556921448626132992)) (CTree.leaf (Node.win 13323 16868 14991357259609931786 7083549730084889826304)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13323 16868 51884845407029035018 7083549730084889826304)) (CTree.leaf (Node.win 148659 78668 38693890373517339687649290 9671495331988354026051584))) (CTree.node 1 (CTree.leaf (Node.win 13323 16868 125671821701867241482 7083549730084889826304)) (CTree.leaf (Node.win 148659 78668 38693890373517339687649290 9671642905940943702464512))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 144523 82276 38685899473443009249804298 9678490106646853073245184)) (CTree.leaf (Node.win 148659 78668 38693890373517339687649290 9671716692917238540670976))) (CTree.node 1 (CTree.leaf (Node.win 13835 16868 347032750586381860874 7083549730084889826304)) (CTree.leaf (Node.win 13323 16868 383926238733800964106 7083549730084889826304)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15371 16868 420927813272276959242 7083549730084889826304)) (CTree.leaf (Node.win 13323 16868 457713215028639170570 7083549730084889826304))) (CTree.node 1 (CTree.leaf (Node.win 160907 98660 38694421869205063062650890 9898080148100291609236480)) (CTree.leaf (Node.win 177291 82276 38950647144388888734597130 9678490106646853073245184))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 148659 78668 38693890373517339687649290 9672011840822417893496832)) (CTree.leaf (Node.win 144395 16868 38686268408323899325284362 7083549730084889826304))) (CTree.node 1 (CTree.leaf (Node.branch 13 [(0, 19), (1, 20), (2, 21), (3, 22), (6, 23), (7, 24), (8, 25), (9, 26), (10, 27), (11, 28), (12, 29), (14, 30), (15, 31), (16, 32), (17, 33)])) (CTree.leaf (Node.win 152763 65860 38693894984077458208587786 9671406556923647647291392)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13323 16868 14991357259609931786 7083549732283913081856)) (CTree.leaf (Node.win 13323 16868 51884845407029035018 7083549732283913081856))) (CTree.node 1 (CTree.leaf (Node.win 13323 16868 125671821701867241482 7083549732283913081856)) (CTree.leaf (Node.win 514 16868 35184372089120 7083549732283913081856))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 144523 82788 38685899473443009249804298 9678490106827172980200448)) (CTree.leaf (Node.win 54331 452 17713489374479792865290 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 54331 452 55492421237436954574858 7978975500288)) (CTree.leaf (Node.win 13707 49188 273245775665933189130 93266738036675962737664)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54331 452 131050284963351277993994 7978975500288)) (CTree.leaf (Node.win 54331 452 168829216826308439703562 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 54331 452 206608148689265601413130 7978975500288)) (CTree.leaf (Node.win 5147 16868 4615063718148309002 7083549732283913081856)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5147 16868 4615063718149357578 7083549732283913081856)) (CTree.leaf (Node.win 5147 16868 4615063718151454730 7083549732283913081856))) (CTree.node 1 (CTree.leaf (Node.win 132307 54060 38685626232172324856004618 319946093937390688539648)) (CTree.leaf (Node.win 132243 86892 38685626232172317340860426 9678495871364327270650880)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54058 132309 319946093928594595512608 4504191261218826)) (CTree.leaf (Node.win 54587 131268 319944944279236598169610 77371252455336858812946432))) (CTree.node 1 (CTree.leaf (Node.win 50483 143564 319940333719118077231114 116057151925401584226670592)) (CTree.leaf (Node.win 54571 131284 319946097200741199773706 154742504910673125996238848))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5403 147684 4615064817668325386 193435214688065564522320896)) (CTree.leaf (Node.win 54587 131268 319944944279236598169610 232113757366009393175336960))) (CTree.node 1 (CTree.leaf (Node.win 54587 131268 319944944279236598169610 270799383593677526765934592)) (CTree.leaf (Node.win 54587 131780 319944944279236598169610 348170636049260084551751680)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 55595 132308 319946201909432536137739 386856262281185527167195136)) (CTree.leaf (Node.win 54571 133332 319946097200741199773706 425541888648465249206278144))) (CTree.node 1 (CTree.leaf (Node.win 9499 151780 147577331388917383178 464234604046350022690739200)) (CTree.leaf (Node.win 54587 139460 319944944279236598169610 502913399214103360243243008)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38203 147652 302236069968475462172682 541605850737078766367938560)) (CTree.leaf (Node.win 5403 180452 4615064817668325386 580518150555924643398554624))) (CTree.node 1 (CTree.leaf (Node.win 54587 196804 319944944279236598169610 627432500379993133304256512)) (CTree.leaf (Node.branch 17 [(0, 52), (2, 53), (3, 54), (4, 55), (5, 56), (6, 57), (7, 58), (9, 59), (10, 60), (11, 61), (12, 62), (13, 63), (14, 64), (15, 65), (16, 66)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5659 16868 4615063718157746186 7083549732283913081856)) (CTree.leaf (Node.win 5147 16868 4615063718158794762 7083549732283913081856))) (CTree.node 1 (CTree.leaf (Node.win 7195 16868 4723150109216735242 7083549732283913081856)) (CTree.leaf (Node.win 5147 16868 4615063718160891914 7083549732283913081856))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13339 16868 152189016307838353418 7083549732283913081856)) (CTree.leaf (Node.win 148691 37676 38692709781896629332213770 302237219626629552542720))) (CTree.node 1 (CTree.leaf (Node.win 165011 86892 38950078755213017481216010 9678495871364327270650880)) (CTree.leaf (Node.win 197779 54060 47148106969474721573240842 319946093937390688539648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 136219 16868 38685630842731851756732426 7083549732283913081856)) (CTree.leaf (Node.branch 4 [(0, 47), (1, 48), (3, 49), (6, 50), (7, 51), (8, 67), (9, 68), (10, 69), (11, 70), (12, 71), (13, 72), (14, 73), (15, 74), (16, 75), (17, 76)]))) (CTree.node 1 (CTree.leaf (Node.win 54843 452 357723876141094248251402 7978975500288)) (CTree.leaf (Node.win 54331 452 395502808004051409960970 7978975500288)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 56379 452 433281847953399628562442 7978975500288)) (CTree.leaf (Node.win 54331 452 471060671729965733380106 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 62523 452 508987177545512571502602 7978975500288)) (CTree.leaf (Node.win 54331 452 546618535455880056799242 7978975500288)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119867 452 622176399181794380218378 7978975500288)) (CTree.leaf (Node.win 119867 452 1831102218796423554924554 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 21947 65604 8268756410114891972618 2417851639229275529287680)) (CTree.leaf (Node.win 119867 452 4248953858025681904336906 7978975500288))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119867 452 5457879677640311079043082 7978975500288)) (CTree.leaf (Node.win 119867 452 6666805497254940253749258 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 21947 65604 8268756410114891972618 7253554917687792228112384)) (CTree.leaf (Node.win 120379 452 11502508775713456952573962 7978975500288)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119867 452 12711434595328086127280138 7978975500288)) (CTree.leaf (Node.win 121915 452 13920360523029106358878218 7978975500288))) (CTree.node 1 (CTree.leaf (Node.win 119867 452 15129286234557344476692490 7978975500288)) (CTree.leaf (Node.win 128059 452 16338359628124563327811594 7978975500288))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119867 452 17547137873786602826104842 7978975500288)) (CTree.leaf (Node.win 21947 98372 8268756410114891972618 18360560885397197770725376))) (CTree.node 1 (CTree.leaf (Node.win 250939 452 59859541560298623940821002 7978975500288)) (CTree.leaf (Node.branch 16 [(0, 84), (1, 85), (2, 86), (3, 87), (4, 88), (5, 89), (6, 90), (9, 91), (10, 92), (11, 93), (12, 94), (13, 95), (14, 96), (15, 97), (17, 98)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 185403 452 39345581558712885132525578 7978975500288)) (CTree.leaf (Node.branch 15 [(0, 41), (1, 42), (2, 43), (3, 44), (4, 45), (5, 46), (8, 77), (9, 78), (10, 79), (11, 80), (12, 81), (13, 82), (14, 83), (16, 99), (17, 100)]))) (CTree.node 1 (CTree.leaf (Node.win 131586 16868 38685626228266267916108064 7083549732283913081856)) (CTree.leaf (Node.branch 9 [(1, 39), (2, 3), (4, 4), (5, 40), (6, 6), (7, 101), (8, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14), (16, 15), (17, 102)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13835 16868 347032750586381860874 7083549732283913081856)) (CTree.leaf (Node.win 13323 16868 383926238733800964106 7083549732283913081856))) (CTree.node 1 (CTree.leaf (Node.win 15371 16868 420927813272276959242 7083549732283913081856)) (CTree.leaf (Node.win 13323 16868 457713215028639170570 7083549732283913081856)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 165043 95052 38950078755213017974046730 9679021603570427523110912)) (CTree.leaf (Node.win 148659 111436 38693890373517339687649290 9898648538512013444651008))) (CTree.node 1 (CTree.leaf (Node.win 144395 16868 38686268408323899325284362 7083549732283913081856)) (CTree.leaf (Node.branch 13 [(0, 36), (1, 37), (2, 21), (3, 38), (6, 23), (7, 103), (8, 25), (9, 104), (10, 105), (11, 106), (12, 107), (14, 108), (15, 109), (16, 32), (17, 110)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 153771 66900 38693896241707654146555915 9671406561431645323270144)) (CTree.leaf (Node.win 152747 67924 38693896136998962810191882 9671406701044333283383296))) (CTree.node 1 (CTree.leaf (Node.win 156843 69972 38694074839832176871505930 9671411168616263146543104)) (CTree.leaf (Node.win 152747 74068 38693896136998962810191882 9671554130883933907195904)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 169147 82244 38950083365773136494985226 9678490106656748208134144)) (CTree.leaf (Node.win 152763 98628 38693894984077458208587786 9898080148111286222198784))) (CTree.node 1 (CTree.leaf (Node.win 152763 65860 38693894984077458208587786 9671406556934642763569152)) (CTree.leaf (Node.win 13323 147940 14991357259609931786 309492093371088347754140672))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13323 147940 51884845407029035018 309492093371088347754140672)) (CTree.leaf (Node.win 13323 147940 125671821701867241482 309492093371088347754140672))) (CTree.node 1 (CTree.leaf (Node.win 514 147940 35184372089120 309492093371088347754140672)) (CTree.leaf (Node.win 54331 964 17713489374479792865290 256468603377664)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54331 964 55492421237436954574858 256468603377664)) (CTree.leaf (Node.win 54331 964 131050284963351277993994 256468603377664))) (CTree.node 1 (CTree.leaf (Node.win 54331 964 168829216826308439703562 256468603377664)) (CTree.leaf (Node.win 54331 964 206608148689265601413130 256468603377664))))))))

private def dagChunk1 : CTree :=
  CTree.node 31 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 21691 196932 8268756408740502437898 319156416378280810999977984)) (CTree.node 1 (CTree.leaf (Node.win 21691 196932 8268756408774862176266 319156416378280810999977984)) (CTree.leaf (Node.win 54587 196 319944944279236598169610 76235675648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 21691 196932 8268756408843581653002 319156416378280810999977984)) (CTree.leaf (Node.win 21691 196932 8268756408877941391370 319156416378280810999977984))) (CTree.node 1 (CTree.leaf (Node.win 21691 196932 8268756408912301129738 319156416378280810999977984)) (CTree.leaf (Node.win 54587 196 319944944279236598169610 213674629120))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22203 196932 8268756409049740083210 319156416378280810999977984)) (CTree.leaf (Node.win 21691 196932 8268756409084099821578 319156416378280810999977984))) (CTree.node 1 (CTree.leaf (Node.win 23739 196932 8268864495509516451850 319156416378280810999977984)) (CTree.leaf (Node.win 21691 196932 8268756409152819298314 319156416378280810999977984)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 29883 196932 8416330361776855449610 319156416378280810999977984)) (CTree.leaf (Node.win 21691 196932 8268756409221538775050 319156416378280810999977984))) (CTree.node 1 (CTree.leaf (Node.win 54459 196932 272721279449956030480394 319156416378280810999977984)) (CTree.leaf (Node.win 54587 65732 319944944279236598169610 8462480737302961494956032)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 128), (1, 129), (2, 130), (3, 131), (4, 132), (5, 133), (6, 134), (9, 135), (10, 136), (11, 137), (12, 138), (13, 139), (14, 140), (15, 141), (16, 142)])) (CTree.leaf (Node.win 54843 131524 357723876141094248251402 309485009821364042816559104))) (CTree.node 1 (CTree.leaf (Node.win 54331 964 395502808004051409960970 256468603377664)) (CTree.leaf (Node.win 56379 964 433281847953399628562442 256468603377664)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 54331 964 471060671729965733380106 256468603377664)) (CTree.leaf (Node.win 62523 964 508987177545512571502602 256468603377664))) (CTree.node 1 (CTree.leaf (Node.win 54331 964 546618535455880056799242 256468603377664)) (CTree.leaf (Node.win 119867 964 622176399181794380218378 256468603377664))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119867 964 1831102218796423554924554 256468603377664)) (CTree.leaf (Node.win 119867 964 4248953858025681904336906 256468603377664))) (CTree.node 1 (CTree.leaf (Node.win 119867 964 5457879677640311079043082 256468603377664)) (CTree.leaf (Node.win 119867 964 6666805497254940253749258 256468603377664)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 120379 131524 11502508775713456952573962 309485009821364042816559104)) (CTree.leaf (Node.win 119867 964 12711434595328086127280138 256468603377664))) (CTree.node 1 (CTree.leaf (Node.win 121915 964 13920360523029106358878218 256468603377664)) (CTree.leaf (Node.win 119867 964 15129286234557344476692490 256468603377664))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 128059 964 16338359628124563327811594 256468603377664)) (CTree.leaf (Node.win 119867 964 17547137873786602826104842 256468603377664))) (CTree.node 1 (CTree.leaf (Node.win 250939 964 59859541560298623940821002 256468603377664)) (CTree.leaf (Node.branch 16 [(0, 150), (1, 151), (2, 86), (3, 152), (4, 153), (5, 154), (6, 90), (9, 155), (10, 156), (11, 157), (12, 158), (13, 159), (14, 160), (15, 97), (17, 161)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 185403 964 39345581558712885132525578 256468603377664)) (CTree.leaf (Node.branch 15 [(0, 123), (1, 124), (2, 43), (3, 125), (4, 126), (5, 127), (8, 143), (9, 144), (10, 145), (11, 146), (12, 147), (13, 148), (14, 149), (16, 162), (17, 163)]))) (CTree.node 1 (CTree.leaf (Node.win 21691 197444 8268756408740502437898 319156416378870149232465920)) (CTree.leaf (Node.win 21691 197444 8268756408774862176266 319156416378870149232465920))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131586 16612 38685626228266267916108064 7083549724381173257216)) (CTree.leaf (Node.win 21691 197444 8268756408843581653002 319156416378870149232465920))) (CTree.node 1 (CTree.leaf (Node.win 21691 197444 8268756408877941391370 319156416378870149232465920)) (CTree.leaf (Node.win 21691 197444 8268756408912301129738 319156416378870149232465920)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131586 16612 38685626228266267916108064 7083549724518612210688)) (CTree.leaf (Node.win 21691 197444 8268756409084099821578 319156416378870149232465920))) (CTree.node 1 (CTree.leaf (Node.win 23739 197444 8268864495509516451850 319156416378870149232465920)) (CTree.leaf (Node.win 21691 197444 8268756409152819298314 319156416378870149232465920)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 29883 197444 8416330361776855449610 319156416378870149232465920)) (CTree.leaf (Node.win 21691 197444 8268756409221538775050 319156416378870149232465920))) (CTree.node 1 (CTree.leaf (Node.win 54459 197444 272721279449956030480394 319156416378870149232465920)) (CTree.leaf (Node.win 131586 82148 38685626228266267916108064 8469564287027266432537600)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 165), (1, 166), (2, 167), (3, 168), (4, 169), (5, 170), (6, 171), (9, 135), (10, 172), (11, 173), (12, 174), (13, 175), (14, 176), (15, 177), (16, 178)])) (CTree.leaf (Node.branch 9 [(1, 122), (2, 3), (4, 4), (5, 40), (6, 6), (7, 164), (8, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14), (16, 15), (17, 179)]))) (CTree.node 1 (CTree.leaf (Node.win 13835 147940 347032750586381860874 309492093371088347754140672)) (CTree.leaf (Node.win 13323 147940 383926238733800964106 309492093371088347754140672))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15371 147940 420927813272276959242 309492093371088347754140672)) (CTree.leaf (Node.win 13323 147940 457713215028639170570 309492093371088347754140672))) (CTree.node 1 (CTree.leaf (Node.win 144395 16612 38686268408323899325284362 7083549724381173257216)) (CTree.leaf (Node.win 144395 16612 38686268408323899325284362 7083549724518612210688)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 144395 82148 38686268408323899325284362 8469564287027266432537600)) (CTree.leaf (Node.branch 7 [(0, 128), (1, 129), (2, 185), (3, 131), (4, 132), (5, 133), (6, 186), (9, 135), (10, 136), (11, 137), (12, 138), (13, 139), (14, 140), (15, 141), (16, 187)]))) (CTree.node 1 (CTree.leaf (Node.branch 13 [(0, 119), (1, 120), (2, 21), (3, 121), (6, 23), (7, 180), (8, 25), (9, 181), (10, 182), (11, 183), (12, 184), (14, 108), (15, 109), (16, 32), (17, 188)])) (CTree.leaf (Node.branch 8 [(0, 0), (2, 1), (3, 17), (4, 18), (5, 34), (6, 35), (7, 111), (10, 112), (11, 113), (12, 114), (13, 115), (14, 116), (15, 117), (16, 118), (17, 189)])))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

private lemma baseAdj_iff : ∀ u < 18, ∀ y < 18, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 18, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 18 1 2 proofDAG 8 baseAdj 190 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29458

theorem PEqualNP.Outside.L_lib_29458 :
    let N : List (List ℕ) := [[10, 11], [0, 9], [5, 6], [12, 13], [2, 5], [14, 15], [7, 16], [8, 17], [1, 9], [0, 3], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [6, 7, 15], [6, 7], [7, 8], [1, 8]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29458.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_29458.baseAdj_iff PEqualNP.Outside.L_lib_29458.baseBr_ok hM 8 PEqualNP.Outside.L_lib_29458.baseAdj 190 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_29458.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_29458.proofDAG_ok
