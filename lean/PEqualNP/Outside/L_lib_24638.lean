import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24638_aux

open PEqualNP.UniformTemplate

private lemma maskOf_aux_lt (p : ℕ → Bool) :
    ∀ N : ℕ, (List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0 < 2 ^ N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := maskOf_aux_lt p N
    have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 <<< N < 2 ^ (N + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

private lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

private lemma getRel_lt_of_forall {l : List ℕ} {B : ℕ} (hB : 0 < B) (hl : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => simpa using hB
  | some v => exact hl v (List.mem_of_getElem? h)

private lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hcur : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E _ _ => exact maskOf_lt (n ^ r) _
  | eq _ _ => exact maskOf_lt (n ^ r) _
  | lt _ _ => exact maskOf_lt (n ^ r) _
  | and _ k => exact Nat.and_lt_two_pow _ (getRel_lt_of_forall hpos hcur k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt_of_forall hpos hcur i) (getRel_lt_of_forall hpos hcur k)
  | not i => exact Nat.xor_lt_two_pow (by omega) (getRel_lt_of_forall hpos hcur i)
  | ex _ _ => exact maskOf_lt (n ^ r) _
  | prev i => exact getRel_lt_of_forall hpos hprv i

private lemma foldl_round_lt (n r m : ℕ) (prv : List ℕ) (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], cur, hcur => hcur
  | rl :: rs, cur, hcur => by
    simp only [List.foldl_cons]
    apply foldl_round_lt n r m prv hprv rs (cur ++ [evalRule n r m prv cur rl])
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcur x hx
    · exact evalRule_lt n r m prv cur rl hprv hcur

private lemma iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      (∀ x ∈ s, x < 2 ^ (n ^ r)) →
      ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, _, hs => hs
  | k + 1, s, hs => iter_lt n r m rules k _ (foldl_round_lt n r m s hs rules [] (by simp))

private lemma and_two_pow_sub_one_left {x N : ℕ} (hx : x < 2 ^ N) :
    (2 ^ N - 1) &&& x = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < N
  · simp [ht]
  · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
    simp [ht, hfalse]

private lemma foldl_step_append (n r m : ℕ) (prv : List ℕ) :
    ∀ (B : List Rule) (cur : List ℕ),
      ∃ tail : List ℕ,
        B.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ tail ∧
        tail.length = B.length
  | [], cur => ⟨[], by simp, rfl⟩
  | rl :: B, cur => by
    simp only [List.foldl_cons]
    obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv B (cur ++ [evalRule n r m prv cur rl])
    refine ⟨evalRule n r m prv cur rl :: tail, ?_, by simp [hlen]⟩
    simpa [List.append_assoc] using hfold

private lemma round_length (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (UniformTemplate.round n r m rules prv).length = rules.length := by
  unfold UniformTemplate.round
  obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv rules []
  rw [hfold]; simpa using hlen

private lemma iter_length (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), s.length = rules.length → (iter n r m rules k s).length = rules.length
  | 0, _, hs => hs
  | k + 1, s, _ => iter_length n r m rules k _ (round_length n r m rules s)

private lemma iter_succ_eq_round (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      iter n r m rules (k + 1) s = UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_succ_eq_round n r m rules k (UniformTemplate.round n r m rules s)

private lemma getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  have hlt : i - 1 < l1.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private lemma getRel_append_right_shift (l1 l2 : List ℕ) (p : ℕ) (hp : 1 ≤ p) :
    getRel (l1 ++ l2) (l1.length + p) = getRel l2 p := by
  unfold getRel
  have hge : l1.length ≤ l1.length + p - 1 := by omega
  have hsub : l1.length + p - 1 - l1.length = p - 1 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]

private lemma getRel_drop (l : List ℕ) (off p : ℕ) (hp : 1 ≤ p) :
    getRel (l.drop off) p = getRel l (off + p) := by
  unfold getRel
  have heq : off + (p - 1) = off + p - 1 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, heq]

private lemma getRel_take (l : List ℕ) (L i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ L) :
    getRel (l.take L) i = getRel l i := by
  unfold getRel
  have hlt : i - 1 < L := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]

private lemma wfAux_mono_d (r : ℕ) (o : Bool) {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    ∀ (j : ℕ) (rules : List Rule), wfAux r d1 o j rules = true → wfAux r d2 o j rules = true
  | _, [], _ => rfl
  | j, rl :: rs, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wfAux_mono_d r o hd (j + 1) rs h.2⟩
    cases rl with
    | prev i => simp only [decide_eq_true_eq] at h ⊢; omega
    | _ => exact h.1

private lemma wfAux_append (r d : ℕ) (o : Bool) :
    ∀ (A B : List Rule) (j : ℕ),
      wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B)
  | [], B, j => by simp [wfAux]
  | a :: As, B, j => by
    simp only [List.cons_append, wfAux, List.length_cons]
    rw [wfAux_append r d o As B (j + 1)]
    have heq : j + 1 + As.length = j + (As.length + 1) := by omega
    rw [heq, Bool.and_assoc]

private lemma wfAux_prev_bound (r d : ℕ) (o : Bool) :
    ∀ (j : ℕ) (rules : List Rule), wfAux r d o j rules = true →
      ∀ i : ℕ, Rule.prev i ∈ rules → 1 ≤ i ∧ i ≤ d
  | _, [], _, _, hmem => by cases hmem
  | j, rl :: rs, h, i, hmem => by
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [decide_eq_true_eq] at h; exact h.1
    · exact wfAux_prev_bound r d o (j + 1) rs h.2 i htail

private lemma foldl_round_eq_of_prev (n r m : ℕ) (prv prv' : List ℕ) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ i : ℕ, Rule.prev i ∈ rules → getRel prv i = getRel prv' i) →
      rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        rules.foldl (fun c rl => c ++ [evalRule n r m prv' c rl]) cur
  | [], cur, _ => rfl
  | rl :: rs, cur, h => by
    simp only [List.foldl_cons]
    have hev : evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
      cases rl with
      | prev i => exact h i (List.mem_cons_self ..)
      | _ => rfl
    rw [hev]
    exact foldl_round_eq_of_prev n r m prv prv' rs _ (fun i hi => h i (List.mem_cons_of_mem rl hi))

private def shiftRule (newBase memBase : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (newBase + i) (newBase + k)
  | .or i k => .or (newBase + i) (newBase + k)
  | .not i => .not (newBase + i)
  | .ex a i => .ex a (newBase + i)
  | .prev i => .prev (memBase + i)

private def blockPrev (memBase L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.prev (memBase + i + 1)

private def blockAnd (posA baseB L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.and posA (baseB + i + 1)

private def blockOr (baseA baseB L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.or (baseA + i + 1) (baseB + i + 1)

private lemma wfAux_shift (r dL dC newBase memBase : ℕ) (o : Bool)
    (hd : memBase + dL ≤ dC) :
    ∀ (rules : List Rule) (j : ℕ),
      wfAux r dL o j rules = true →
      wfAux r dC o (newBase + j) (rules.map (shiftRule newBase memBase)) = true
  | [], _, _ => rfl
  | rl :: rs, j, h => by
    simp only [List.map_cons, wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · cases rl with
      | lt a b =>
        simp only [shiftRule, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact h.1
      | _ =>
        simp only [shiftRule, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        omega
    · have ih := wfAux_shift r dL dC newBase memBase o hd rs (j + 1) h.2
      have heq : newBase + j + 1 = newBase + (j + 1) := by omega
      rwa [heq]

private lemma wfAux_blockPrev (r d memBase : ℕ) (o : Bool) :
    ∀ (L j : ℕ), memBase + L ≤ d → wfAux r d o j (blockPrev memBase L) = true
  | 0, _, _ => rfl
  | L + 1, j, h => by
    unfold blockPrev
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockPrev r d memBase o L j (by omega)
    unfold blockPrev at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, decide_eq_true_eq]
    omega

private lemma wfAux_blockAnd (r d posA baseB : ℕ) (o : Bool) :
    ∀ (L j : ℕ), 1 ≤ posA → posA ≤ j → baseB + L ≤ j → wfAux r d o j (blockAnd posA baseB L) = true
  | 0, _, _, _, _ => rfl
  | L + 1, j, h1, h2, h3 => by
    unfold blockAnd
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockAnd r d posA baseB o L j h1 h2 (by omega)
    unfold blockAnd at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_map, List.length_range]
    omega

private lemma wfAux_blockOr (r d baseA baseB : ℕ) (o : Bool) :
    ∀ (L j : ℕ), baseA + L ≤ j → baseB + L ≤ j → wfAux r d o j (blockOr baseA baseB L) = true
  | 0, _, _, _ => rfl
  | L + 1, j, h1, h2 => by
    unfold blockOr
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockOr r d baseA baseB o L j (by omega) (by omega)
    unfold blockOr at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_map, List.length_range]
    omega

private lemma evalRule_shift (n r m dL memBase : ℕ) (o : Bool)
    (prv pfx inner : List ℕ) (rl : Rule) (j : ℕ)
    (hwf : wfAux r dL o j [rl] = true) :
    evalRule n r m prv (pfx ++ inner) (shiftRule pfx.length memBase rl) =
      evalRule n r m (prv.drop memBase) inner rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1.1,
        getRel_append_right_shift pfx inner k hwf.2.1]
  | or i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1.1,
        getRel_append_right_shift pfx inner k hwf.2.1]
  | not i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1]
  | ex a i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.2.1]
  | prev i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_drop prv memBase i hwf.1]

private lemma foldl_shift (n r m dL memBase : ℕ) (o : Bool) (prv pfx : List ℕ) :
    ∀ (rules : List Rule) (inner : List ℕ) (j : ℕ),
      wfAux r dL o j rules = true →
      (rules.map (shiftRule pfx.length memBase)).foldl
        (fun c rl => c ++ [evalRule n r m prv c rl]) (pfx ++ inner) =
        pfx ++ rules.foldl (fun c rl => c ++ [evalRule n r m (prv.drop memBase) c rl]) inner
  | [], inner, _, _ => rfl
  | rl :: rs, inner, j, hwf => by
    simp only [List.map_cons, List.foldl_cons]
    simp only [wfAux, Bool.and_eq_true] at hwf
    have h1 : wfAux r dL o j [rl] = true := by simp only [wfAux, Bool.and_true]; exact hwf.1
    rw [evalRule_shift n r m dL memBase o prv pfx inner rl j h1, List.append_assoc]
    exact foldl_shift n r m dL memBase o prv pfx rs _ (j + 1) hwf.2

private lemma foldl_blockPrev (n r m memBase : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      (blockPrev memBase L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel prv (memBase + i + 1)
  | 0, cur => by simp [blockPrev]
  | L + 1, cur => by
    unfold blockPrev
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockPrev n r m memBase prv L cur
    unfold blockPrev at ih
    rw [ih, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private lemma foldl_blockAnd (n r m posA baseB : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      1 ≤ posA → posA ≤ cur.length → baseB + L ≤ cur.length →
      (blockAnd posA baseB L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel cur posA &&& getRel cur (baseB + i + 1)
  | 0, cur, _, _, _ => by simp [blockAnd]
  | L + 1, cur, h1, h2, h3 => by
    unfold blockAnd
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockAnd n r m posA baseB prv L cur h1 h2 (by omega)
    unfold blockAnd at ih
    rw [ih]
    simp only [evalRule]
    rw [getRel_append_left cur _ posA h1 h2,
        getRel_append_left cur _ (baseB + L + 1) (by omega) (by omega),
        List.map_append, List.map_singleton, List.append_assoc]

private lemma foldl_blockOr (n r m baseA baseB : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      baseA + L ≤ cur.length → baseB + L ≤ cur.length →
      (blockOr baseA baseB L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel cur (baseA + i + 1) ||| getRel cur (baseB + i + 1)
  | 0, cur, _, _ => by simp [blockOr]
  | L + 1, cur, h1, h2 => by
    unfold blockOr
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockOr n r m baseA baseB prv L cur (by omega) (by omega)
    unfold blockOr at ih
    rw [ih]
    simp only [evalRule]
    rw [getRel_append_left cur _ (baseA + L + 1) (by omega) (by omega),
        getRel_append_left cur _ (baseB + L + 1) (by omega) (by omega),
        List.map_append, List.map_singleton, List.append_assoc]

private lemma map_range_getRel_eq {l : List ℕ} {L : ℕ} (h : l.length = L) :
    (List.range L).map (fun i => getRel l (i + 1)) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, getRel, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private lemma getRel_map_range (f : ℕ → ℕ) (L i : ℕ) (hi : i < L) :
    getRel ((List.range L).map f) (i + 1) = f i := by
  unfold getRel
  have hlt : i < ((List.range L).map f).length := by simp [hi]
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range]

lemma main_proof :
∀ (r : ℕ) (o : Bool) (K T : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o K = true → PEqualNP.UniformTemplate.WellFormed r o T = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ K.length + 5 * T.length + 2 ∧
    ∀ n m s : ℕ, 1 ≤ n →
      (∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length = (if k ≤ s then 0 else 2 ^ (n ^ r) - 1)) →
      ∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m C k (C.map fun _ => 0)) C.length =
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T (min k s) (T.map fun _ => 0)) T.length := by
  intro r o K T hwfK hwfT
  have hwfK_p := hwfK
  have hwfT_p := hwfT
  simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hwfK_p hwfT_p
  have hLK : 1 ≤ K.length := by rcases hwfK_p.1 with ⟨x, hx⟩; exact List.length_pos_of_mem hx
  have hLT : 1 ≤ T.length := by rcases hwfT_p.1 with ⟨x, hx⟩; exact List.length_pos_of_mem hx
  have hprevK : ∀ i : ℕ, Rule.prev i ∈ K → 1 ≤ i ∧ i ≤ K.length :=
    wfAux_prev_bound r K.length o 0 K hwfK_p.2
  let newBase  := K.length + 1
  let prevBase := K.length + 1 + T.length
  let keepBase := K.length + 1 + 2 * T.length
  let updBase  := K.length + 1 + 3 * T.length
  let memBase  := K.length + 1 + 4 * T.length
  let C : List Rule :=
    K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
      blockPrev memBase T.length ++
      blockAnd K.length prevBase T.length ++
      blockAnd (K.length + 1) newBase T.length ++
      blockOr keepBase updBase T.length
  have hClen : C.length = K.length + 1 + 5 * T.length := by
    simp only [C, blockPrev, blockAnd, blockOr, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    omega
  refine ⟨C, ?_, by omega, ?_⟩
  · simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    refine ⟨?_, ?_⟩
    · rcases hwfK_p.1 with ⟨x, hx⟩
      exact ⟨x, by simp only [C, List.mem_append]; left; left; left; left; left; left; exact hx⟩
    · change wfAux r C.length o 0 (K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
        blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
        blockAnd (K.length + 1) newBase T.length ++ blockOr keepBase updBase T.length) = true
      rw [wfAux_append, wfAux_append, wfAux_append, wfAux_append, wfAux_append, wfAux_append]
      simp only [Bool.and_eq_true, Nat.zero_add, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range]
      have hK' : wfAux r C.length o 0 K = true := wfAux_mono_d r o (by omega) 0 K hwfK_p.2
      have hnotK : wfAux r C.length o K.length [Rule.not K.length] = true := by
        simp only [wfAux, Bool.and_true, decide_eq_true_eq]; omega
      have hT' : wfAux r C.length o (K.length + 1) (T.map (shiftRule newBase memBase)) = true := by
        simpa [newBase] using wfAux_shift r T.length C.length newBase memBase o (by omega) T 0 hwfT_p.2
      have hPrev' : wfAux r C.length o (K.length + 1 + T.length) (blockPrev memBase T.length) = true :=
        wfAux_blockPrev r C.length memBase o T.length _ (by omega)
      have hKeep' : wfAux r C.length o (K.length + 1 + T.length + T.length) (blockAnd K.length prevBase T.length) = true :=
        wfAux_blockAnd r C.length K.length prevBase o T.length _ hLK (by omega) (by omega)
      have hUpd' : wfAux r C.length o (K.length + 1 + T.length + T.length + T.length) (blockAnd (K.length + 1) newBase T.length) = true :=
        wfAux_blockAnd r C.length (K.length + 1) newBase o T.length _ (by omega) (by omega) (by omega)
      have hMem' : wfAux r C.length o (K.length + 1 + T.length + T.length + T.length + T.length) (blockOr keepBase updBase T.length) = true :=
        wfAux_blockOr r C.length keepBase updBase o T.length _ (by omega) (by omega)
      have hbp : (blockPrev memBase T.length).length = T.length := by simp [blockPrev]
      have hba1 : (blockAnd K.length prevBase T.length).length = T.length := by simp [blockAnd]
      have hba2 : (blockAnd (K.length + 1) newBase T.length).length = T.length := by simp [blockAnd]
      rw [hbp, hba1, hba2]
      exact ⟨⟨⟨⟨⟨⟨hK', hnotK⟩, hT'⟩, hPrev'⟩, hKeep'⟩, hUpd'⟩, hMem'⟩
  · intro n m s hn hKspec
    have hinv : ∀ k : ℕ,
        let st := iter n r m C k (C.map fun _ => 0)
        st.take K.length = iter n r m K k (K.map fun _ => 0) ∧
        st.drop memBase = iter n r m T (min k s) (T.map fun _ => 0) := by
      intro k
      induction k with
      | zero =>
        simp only [iter, Nat.zero_min]
        refine ⟨?_, ?_⟩
        · have hCpref : ∃ tail, C = K ++ tail := by
            refine ⟨[Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
              blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
              blockAnd (K.length + 1) newBase T.length ++ blockOr keepBase updBase T.length, ?_⟩
            simp [C, List.append_assoc]
          rcases hCpref with ⟨tail, hCeq⟩
          rw [hCeq, List.map_append, List.take_left' (by simp)]
        · have hCsuf : ∃ pfx, C = pfx ++ blockOr keepBase updBase T.length ∧ pfx.length = memBase := by
            refine ⟨K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
              blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
              blockAnd (K.length + 1) newBase T.length, rfl, ?_⟩
            simp only [blockPrev, blockAnd, List.length_append, List.length_cons,
              List.length_nil, List.length_map, List.length_range, memBase]
            omega
          rcases hCsuf with ⟨pfx, hCeq, hpfxlen⟩
          rw [hCeq, List.map_append, List.drop_left' (by simp [hpfxlen])]
          apply List.ext_getElem
          · simp [blockOr]
          · intro i hi1 hi2; simp [blockOr]
      | succ k ih =>
        obtain ⟨ihK, ihT⟩ := ih
        set prv := iter n r m C k (C.map fun _ => 0)
        have hprv_len : prv.length = C.length := iter_length n r m C k _ (by simp)
        have hst : iter n r m C (k + 1) (C.map fun _ => 0) = UniformTemplate.round n r m C prv :=
          iter_succ_eq_round n r m C k _
        rw [hst]
        -- Unfold round C prv block by block!
        have hroundK : UniformTemplate.round n r m K prv = iter n r m K (k + 1) (K.map fun _ => 0) := by
          rw [iter_succ_eq_round, ← ihK]
          exact foldl_round_eq_of_prev n r m prv (prv.take K.length) K [] (fun i hi =>
            (getRel_take prv K.length i (hprevK i hi).1 (hprevK i hi).2).symm)
        set bK := iter n r m K (k + 1) (K.map fun _ => 0)
        have hbK_len : bK.length = K.length := iter_length n r m K (k + 1) _ (by simp)
        set valK := getRel bK K.length
        have hvalK : valK = if k + 1 ≤ s then 0 else 2 ^ (n ^ r) - 1 := hKspec (k + 1)
        set notValK := (2 ^ (n ^ r) - 1) ^^^ valK
        set pfx1 := bK ++ [notValK]
        have hpfx1_len : pfx1.length = newBase := by simp [pfx1, hbK_len, newBase]
        set bNew := UniformTemplate.round n r m T (prv.drop memBase)
        have hbNew_eq : bNew = iter n r m T (min k s + 1) (T.map fun _ => 0) := by
          rw [iter_succ_eq_round, ← ihT]
        have hbNew_len : bNew.length = T.length := round_length n r m T (prv.drop memBase)
        set pfx2 := pfx1 ++ bNew
        have hpfx2_len : pfx2.length = prevBase := by simp [pfx2, hpfx1_len, hbNew_len, newBase, prevBase]
        set bPrev := (List.range T.length).map fun i => getRel prv (memBase + i + 1)
        have hbPrev_eq : bPrev = iter n r m T (min k s) (T.map fun _ => 0) := by
          have h1 : bPrev = (List.range T.length).map fun i => getRel (prv.drop memBase) (i + 1) := by
            apply List.map_congr_left
            intro i _
            rw [getRel_drop prv memBase (i + 1) (by omega), Nat.add_assoc]
          rw [h1, ihT]
          exact map_range_getRel_eq (iter_length n r m T (min k s) _ (by simp))
        have hbPrev_len : bPrev.length = T.length := by simp [bPrev]
        set pfx3 := pfx2 ++ bPrev
        have hpfx3_len : pfx3.length = keepBase := by simp [pfx3, hpfx2_len, hbPrev_len, prevBase, keepBase]; omega
        set bKeep := (List.range T.length).map fun i => getRel pfx3 K.length &&& getRel pfx3 (prevBase + i + 1)
        have hbKeep_len : bKeep.length = T.length := by simp [bKeep]
        set pfx4 := pfx3 ++ bKeep
        have hpfx4_len : pfx4.length = updBase := by simp [pfx4, hpfx3_len, hbKeep_len, keepBase, updBase]; omega
        set bUpd := (List.range T.length).map fun i => getRel pfx4 (K.length + 1) &&& getRel pfx4 (newBase + i + 1)
        have hbUpd_len : bUpd.length = T.length := by simp [bUpd]
        set pfx5 := pfx4 ++ bUpd
        have hpfx5_len : pfx5.length = memBase := by simp [pfx5, hpfx4_len, hbUpd_len, updBase, memBase]; omega
        set bMem := (List.range T.length).map fun i => getRel pfx5 (keepBase + i + 1) ||| getRel pfx5 (updBase + i + 1)
        have hroundC : UniformTemplate.round n r m C prv = pfx5 ++ bMem := by
          unfold UniformTemplate.round
          simp only [C]
          rw [List.foldl_append, List.foldl_append, List.foldl_append,
              List.foldl_append, List.foldl_append, List.foldl_append]
          have hs0 : K.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) [] = bK := hroundK
          rw [hs0]
          have hs1 : [Rule.not K.length].foldl (fun c rl => c ++ [evalRule n r m prv c rl]) bK = pfx1 := rfl
          rw [hs1]
          have hs2 : (T.map (shiftRule newBase memBase)).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx1 = pfx2 := by
            have h := foldl_shift n r m T.length memBase o prv pfx1 T [] 0 hwfT_p.2
            simpa [hpfx1_len, pfx2, bNew, UniformTemplate.round] using h
          rw [hs2]
          have hs3 : (blockPrev memBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx2 = pfx3 :=
            foldl_blockPrev n r m memBase prv T.length pfx2
          rw [hs3]
          have hs4 : (blockAnd K.length prevBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx3 = pfx4 :=
            foldl_blockAnd n r m K.length prevBase prv T.length pfx3 hLK (by omega) (by omega)
          rw [hs4]
          have hs5 : (blockAnd (K.length + 1) newBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx4 = pfx5 :=
            foldl_blockAnd n r m (K.length + 1) newBase prv T.length pfx4 (by omega) (by omega) (by omega)
          rw [hs5]
          exact foldl_blockOr n r m keepBase updBase prv T.length pfx5 (by omega) (by omega)
        rw [hroundC]
        refine ⟨?_, ?_⟩
        · have hp5 : ∃ t, pfx5 ++ bMem = bK ++ t := by
            refine ⟨[notValK] ++ bNew ++ bPrev ++ bKeep ++ bUpd ++ bMem, ?_⟩
            simp [pfx5, pfx4, pfx3, pfx2, pfx1, List.append_assoc]
          rcases hp5 with ⟨t, ht⟩
          rw [ht, List.take_left' hbK_len]
        · rw [List.drop_left' hpfx5_len]
          -- Show bMem = iter n r m T (min (k + 1) s) (T.map fun _ => 0)
          have hgetK : getRel pfx3 K.length = valK := by
            have : pfx3 = bK ++ ([notValK] ++ bNew ++ bPrev) := by simp [pfx3, pfx2, pfx1, List.append_assoc]
            rw [this, getRel_append_left bK _ K.length hLK (by omega)]
          have hgetNotK : getRel pfx4 (K.length + 1) = notValK := by
            have : pfx4 = pfx1 ++ (bNew ++ bPrev ++ bKeep) := by simp [pfx4, pfx3, pfx2, List.append_assoc]
            rw [this, getRel_append_left pfx1 _ (K.length + 1) (by omega) (by omega)]
            simp only [pfx1, ← hbK_len, getRel, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hgetPrev : ∀ i < T.length, getRel pfx3 (prevBase + i + 1) = getRel bPrev (i + 1) := by
            intro i _
            rw [← hpfx2_len, Nat.add_assoc]
            exact getRel_append_right_shift pfx2 bPrev (i + 1) (by omega)
          have hgetNew : ∀ i < T.length, getRel pfx4 (newBase + i + 1) = getRel bNew (i + 1) := by
            intro i hi
            have : pfx4 = pfx2 ++ (bPrev ++ bKeep) := by simp [pfx4, pfx3, List.append_assoc]
            rw [this, getRel_append_left pfx2 _ (newBase + i + 1) (by omega) (by omega),
                ← hpfx1_len, Nat.add_assoc]
            exact getRel_append_right_shift pfx1 bNew (i + 1) (by omega)
          have hgetKeep : ∀ i < T.length, getRel pfx5 (keepBase + i + 1) = valK &&& getRel bPrev (i + 1) := by
            intro i hi
            have : pfx5 = pfx4 ++ bUpd := rfl
            rw [this, getRel_append_left pfx4 _ (keepBase + i + 1) (by omega) (by omega),
                ← hpfx3_len, Nat.add_assoc, getRel_append_right_shift pfx3 bKeep (i + 1) (by omega)]
            rw [show bKeep = (List.range T.length).map (fun j => getRel pfx3 K.length &&& getRel pfx3 (prevBase + j + 1)) from rfl,
                getRel_map_range _ T.length i hi, hgetK, hgetPrev i hi]
          have hgetUpd : ∀ i < T.length, getRel pfx5 (updBase + i + 1) = notValK &&& getRel bNew (i + 1) := by
            intro i hi
            rw [← hpfx4_len, Nat.add_assoc, getRel_append_right_shift pfx4 bUpd (i + 1) (by omega)]
            rw [show bUpd = (List.range T.length).map (fun j => getRel pfx4 (K.length + 1) &&& getRel pfx4 (newBase + j + 1)) from rfl,
                getRel_map_range _ T.length i hi, hgetNotK, hgetNew i hi]
          have hinitT_lt : ∀ x ∈ (T.map fun _ => 0), x < 2 ^ (n ^ r) := by
            intro x hx; simp at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.two_pow_pos _
          by_cases hks : k + 1 ≤ s
          · have hmin : min (k + 1) s = min k s + 1 := by omega
            rw [hmin, ← hbNew_eq]
            have hbNew_lt : ∀ i < T.length, getRel bNew (i + 1) < 2 ^ (n ^ r) := by
              intro i _; rw [hbNew_eq]
              exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m T _ _ hinitT_lt) (i + 1)
            have hvk : valK = 0 := by rw [hvalK]; simp [hks]
            have hnvk : notValK = 2 ^ (n ^ r) - 1 := by simp [notValK, hvk]
            have hbm : bMem = (List.range T.length).map (fun i => getRel bNew (i + 1)) := by
              apply List.map_congr_left
              intro i hi
              simp only [List.mem_range] at hi
              rw [hgetKeep i hi, hgetUpd i hi, hvk, hnvk, Nat.zero_and, Nat.zero_or,
                  and_two_pow_sub_one_left (hbNew_lt i hi)]
            rw [hbm]
            exact map_range_getRel_eq hbNew_len
          · have hmin : min (k + 1) s = min k s := by omega
            rw [hmin, ← hbPrev_eq]
            have hbPrev_lt : ∀ i < T.length, getRel bPrev (i + 1) < 2 ^ (n ^ r) := by
              intro i _; rw [hbPrev_eq]
              exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m T _ _ hinitT_lt) (i + 1)
            have hvk : valK = 2 ^ (n ^ r) - 1 := by rw [hvalK]; simp [hks]
            have hnvk : notValK = 0 := by simp [notValK, hvk]
            have hbm : bMem = (List.range T.length).map (fun i => getRel bPrev (i + 1)) := by
              apply List.map_congr_left
              intro i hi
              simp only [List.mem_range] at hi
              rw [hgetKeep i hi, hgetUpd i hi, hvk, hnvk, Nat.zero_and, Nat.or_zero,
                  and_two_pow_sub_one_left (hbPrev_lt i hi)]
            rw [hbm]
            exact map_range_getRel_eq hbPrev_len
    intro k
    have hdrop := (hinv k).2
    have hclen2 : C.length = memBase + T.length := by omega
    rw [hclen2, ← getRel_drop _ memBase T.length hLT, hdrop]


end PEqualNP.Outside.L_lib_24638_aux

theorem PEqualNP.Outside.L_lib_24638 :
∀ (r : ℕ) (o : Bool) (K T : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o K = true → PEqualNP.UniformTemplate.WellFormed r o T = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ K.length + 5 * T.length + 2 ∧
    ∀ n m s : ℕ, 1 ≤ n →
      (∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length = (if k ≤ s then 0 else 2 ^ (n ^ r) - 1)) →
      ∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m C k (C.map fun _ => 0)) C.length =
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T (min k s) (T.map fun _ => 0)) T.length :=
  PEqualNP.Outside.L_lib_24638_aux.main_proof
