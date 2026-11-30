import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17675.Holes

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm
  PEqualNP.HeptadCover PEqualNP.GenericRejection

private def pgD : Finset (Fin 13) := {0, 1, 3, 9}

private def pgPairInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

private def pgQuadInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ q ∈ Q, q - x ∉ pgD)

private abbrev isQuad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, {q ∈ Q | q - l ∈ pgD}.card ≤ 2

private abbrev missesLine (Q : Finset (Fin 13)) (l : Fin 13) : Prop :=
  ∀ q ∈ Q, q - l ∉ pgD

private def shiftQuad (t : Fin 13) (Q : Finset (Fin 13)) : Finset (Fin 13) :=
  Q.image (· + t)

private def baseQuad : Fin 6 → Finset (Fin 13)
  | 0 => {0, 1, 4, 6}
  | 1 => {0, 1, 2, 5}
  | 2 => {0, 1, 2, 6}
  | 3 => {0, 1, 4, 8}
  | 4 => {0, 2, 3, 4}
  | 5 => {0, 3, 5, 6}

private lemma mem_singerLines3_iff : ∀ p l : Fin 13, p ∈ singerLines3 l ↔ p - l ∈ pgD := by
  decide

private lemma pg_edges_card :
    (Finset.univ.filter fun e : Fin 13 × Fin 13 => e.1 - e.2 ∈ pgD).card = 52 := by
  decide

private lemma pg_no_c4 :
    ∀ p1 p2 l1 l2 : Fin 13, p1 ≠ p2 → l1 ≠ l2 →
      ¬ (p1 - l1 ∈ pgD ∧ p1 - l2 ∈ pgD ∧ p2 - l1 ∈ pgD ∧ p2 - l2 ∈ pgD) := by
  decide

private lemma pg_zero_mem_D : (0 : Fin 13) ∈ pgD := by
  decide

private lemma pg_one_mem_D : (1 : Fin 13) ∈ pgD := by
  decide

private lemma baseQuad_isQuad : ∀ b : Fin 6, isQuad (baseQuad b) := by
  decide

private lemma baseQuad_mem_zero : ∀ b : Fin 6, (0 : Fin 13) ∈ baseQuad b := by
  decide

private lemma baseQuad_zero_misses_two : missesLine (baseQuad 0) 2 := by
  decide

private lemma baseQuad_pt_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ a ∈ baseQuad b, a + d ∈ baseQuad b := by
  decide

private lemma baseQuad_line_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃ b : Fin 6, ∃ l : Fin 13,
      missesLine (baseQuad b) l ∧ missesLine (baseQuad b) (l + d) := by
  decide

private lemma baseQuad_noninc :
    ∀ d : Fin 13, (0 - d) ∉ pgD → ∃ b : Fin 6, missesLine (baseQuad b) d := by
  decide

private lemma isQuad_to_IsQuadrangle {Q : Finset (Fin 13)} (hQ : isQuad Q) :
    IsQuadrangle singerLines3 Q := by
  refine ⟨hQ.1, fun l => ?_⟩
  have heq : Q ∩ singerLines3 l = {q ∈ Q | q - l ∈ pgD} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_filter, mem_singerLines3_iff]
  rw [heq]
  exact hQ.2 l

private lemma incidenceInput_pair_eq (p l : Fin 13) :
    incidenceInput ({p} : Finset (Fin 13)) ({l} : Finset (Fin 13)) = pgPairInput p l := by
  unfold incidenceInput pgPairInput
  apply congrArg₂ (· ++ ·)
  · exact congrArg List.ofFn (funext fun x => decide_eq_decide.mpr Finset.mem_singleton)
  · exact congrArg List.ofFn (funext fun x => decide_eq_decide.mpr Finset.mem_singleton)

private lemma incidenceInput_quad_eq (Q : Finset (Fin 13)) :
    incidenceInput Q (missLines singerLines3 Q) = pgQuadInput Q := by
  unfold incidenceInput pgQuadInput
  apply congrArg₂ (· ++ ·)
  · exact congrArg List.ofFn (funext fun x => decide_eq_decide.mpr Iff.rfl)
  · refine congrArg List.ofFn (funext fun x => decide_eq_decide.mpr ?_)
    simp only [missLines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_right]
    constructor
    · intro h q hq
      exact (mem_singerLines3_iff q x).not.mp (h hq)
    · intro h q hq
      exact (mem_singerLines3_iff q x).not.mpr (h q hq)

private lemma isQuad_shift (t : Fin 13) {Q : Finset (Fin 13)} (hQ : isQuad Q) :
    isQuad (shiftQuad t Q) := by
  refine ⟨?_, ?_⟩
  · unfold shiftQuad
    rw [Finset.card_image_of_injective Q (fun a b h => add_right_cancel h)]
    exact hQ.1
  · intro l
    have hbij : {q ∈ shiftQuad t Q | q - l ∈ pgD} =
        ({q ∈ Q | q - (l - t) ∈ pgD}).image (· + t) := by
      ext x
      simp only [shiftQuad, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hmem⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        have heq : a - (l - t) = a + t - l := by abel
        rwa [heq]
      · rintro ⟨a, ⟨ha, hmem⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        have heq : a + t - l = a - (l - t) := by abel
        rwa [heq]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
    exact hQ.2 (l - t)

private lemma missesLine_shift (t : Fin 13) {Q : Finset (Fin 13)} {l : Fin 13}
    (hm : missesLine Q l) : missesLine (shiftQuad t Q) (l + t) := by
  intro q hq
  simp only [shiftQuad, Finset.mem_image] at hq
  rcases hq with ⟨a, ha, rfl⟩
  have heq : a + t - (l + t) = a - l := by abel
  rw [heq]
  exact hm a ha

private lemma quad_has_pt (p : Fin 13) : ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q := by
  refine ⟨shiftQuad p (baseQuad 0), isQuad_shift p (baseQuad_isQuad 0), ?_⟩
  simp only [shiftQuad, Finset.mem_image]
  exact ⟨0, baseQuad_mem_zero 0, zero_add p⟩

private lemma quad_misses_line (l : Fin 13) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l := by
  refine ⟨shiftQuad (l - 2) (baseQuad 0), isQuad_shift (l - 2) (baseQuad_isQuad 0), ?_⟩
  have h := missesLine_shift (l - 2) baseQuad_zero_misses_two
  have heq : (2 : Fin 13) + (l - 2) = l := by abel
  rwa [heq] at h

private lemma quad_has_two_pts {p1 p2 : Fin 13} (hne : p1 ≠ p2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p1 ∈ Q ∧ p2 ∈ Q := by
  have hd : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_pt_diff (p2 - p1) hd with ⟨b, a, ha, had⟩
  refine ⟨shiftQuad (p1 - a) (baseQuad b), isQuad_shift (p1 - a) (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a, ha, by abel⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨a + (p2 - p1), had, by abel⟩

private lemma quad_misses_two_lines {l1 l2 : Fin 13} (hne : l1 ≠ l2) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ missesLine Q l1 ∧ missesLine Q l2 := by
  have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases baseQuad_line_diff (l2 - l1) hd with ⟨b, l, hm1, hm2⟩
  refine ⟨shiftQuad (l1 - l) (baseQuad b), isQuad_shift (l1 - l) (baseQuad_isQuad b), ?_, ?_⟩
  · have h := missesLine_shift (l1 - l) hm1
    have heq : l + (l1 - l) = l1 := by abel
    rwa [heq] at h
  · have h := missesLine_shift (l1 - l) hm2
    have heq : l + (l2 - l1) + (l1 - l) = l2 := by abel
    rwa [heq] at h

private lemma quad_noninc {p l : Fin 13} (hni : p - l ∉ pgD) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ p ∈ Q ∧ missesLine Q l := by
  have hni' : (0 : Fin 13) - (l - p) ∉ pgD := by
    have heq : (0 : Fin 13) - (l - p) = p - l := by abel
    rwa [heq]
  rcases baseQuad_noninc (l - p) hni' with ⟨b, hm⟩
  refine ⟨shiftQuad p (baseQuad b), isQuad_shift p (baseQuad_isQuad b), ?_, ?_⟩
  · simp only [shiftQuad, Finset.mem_image]
    exact ⟨0, baseQuad_mem_zero b, zero_add p⟩
  · have h := missesLine_shift p hm
    have heq : l - p + p = l := by abel
    rwa [heq] at h

private lemma pgPairInput_length (p l : Fin 13) : (pgPairInput p l).length = 26 := by
  unfold pgPairInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgQuadInput_length (Q : Finset (Fin 13)) : (pgQuadInput Q).length = 26 := by
  unfold pgQuadInput
  rw [List.length_append, List.length_ofFn, List.length_ofFn]

private lemma pgPairInput_getD_pt (p l x : Fin 13) :
    (pgPairInput p l).getD x.val false = Decidable.decide (x = p) := by
  unfold pgPairInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgPairInput_getD_ln (p l x : Fin 13) :
    (pgPairInput p l).getD (13 + x.val) false = Decidable.decide (x = l) := by
  unfold pgPairInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y = p)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y = l)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_pt (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD x.val false = Decidable.decide (x ∈ Q) := by
  unfold pgQuadInput
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
    Option.getD_some, List.getElem_ofFn]

private lemma pgQuadInput_getD_ln (Q : Finset (Fin 13)) (x : Fin 13) :
    (pgQuadInput Q).getD (13 + x.val) false = Decidable.decide (∀ q ∈ Q, q - x ∉ pgD) := by
  unfold pgQuadInput
  have h1 : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length = 13 :=
    List.length_ofFn
  have hge : (List.ofFn fun y : Fin 13 => Decidable.decide (y ∈ Q)).length ≤ 13 + x.val := by
    omega
  have hx : x.val < (List.ofFn fun y : Fin 13 => Decidable.decide (∀ q ∈ Q, q - y ∉ pgD)).length := by
    rw [List.length_ofFn]; exact x.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]

private lemma quad_on_bit (i : Fin 26) :
    ∃ Q : Finset (Fin 13), isQuad Q ∧ (pgQuadInput Q).getD i.val false = true := by
  by_cases hi : i.val < 13
  · rcases quad_has_pt ⟨i.val, hi⟩ with ⟨Q, hQ, hp⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_pt Q ⟨i.val, hi⟩
    simpa [hp] using hget
  · have hl : i.val - 13 < 13 := by omega
    rcases quad_misses_line ⟨i.val - 13, hl⟩ with ⟨Q, hQ, hm⟩
    refine ⟨Q, hQ, ?_⟩
    have hget := pgQuadInput_getD_ln Q ⟨i.val - 13, hl⟩
    have heq : 13 + (i.val - 13) = i.val := by omega
    rw [heq] at hget
    rw [hget]
    exact decide_eq_true hm

private def toPt (p : Fin 13) : Fin 26 := Fin.castAdd 13 p

private def toLn (l : Fin 13) : Fin 26 := Fin.natAdd 13 l

private def adj26 (u v : Fin 26) : Prop :=
  ∃ p l : Fin 13, p - l ∈ pgD ∧ ((u = toPt p ∧ v = toLn l) ∨ (u = toLn l ∧ v = toPt p))

private lemma toPt_val (p : Fin 13) : (toPt p).val = p.val := rfl

private lemma toLn_val (l : Fin 13) : (toLn l).val = 13 + l.val := by
  simp [toLn]
  omega

private lemma toPt_ne_toLn (p l : Fin 13) : toPt p ≠ toLn l := by
  intro h
  have hv := congrArg Fin.val h
  rw [toPt_val, toLn_val] at hv
  omega

private lemma toPt_inj {p1 p2 : Fin 13} (h : toPt p1 = toPt p2) : p1 = p2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [toPt_val] using hv

private lemma toLn_inj {l1 l2 : Fin 13} (h : toLn l1 = toLn l2) : l1 = l2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [toLn_val, toLn_val] at hv
  omega

private lemma adj26_no_c4 {c1 c2 u1 u2 : Fin 26} (hc : c1 ≠ c2) (hu : u1 ≠ u2)
    (h11 : adj26 c1 u1) (h12 : adj26 c1 u2) (h21 : adj26 c2 u1) (h22 : adj26 c2 u2) : False := by
  rcases h11 with ⟨p11, l11, hd11, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases h12 with ⟨p12, l12, hd12, ⟨hp1, rfl⟩ | ⟨hbad, _⟩⟩
    · have hp : p11 = p12 := toPt_inj hp1
      subst hp
      rcases h21 with ⟨p21, l21, hd21, ⟨rfl, hl1⟩ | ⟨_, hbad⟩⟩
      · have hl : l11 = l21 := toLn_inj hl1
        subst hl
        rcases h22 with ⟨p22, l22, hd22, ⟨hp2, hl2⟩ | ⟨hbad, _⟩⟩
        · have hp' : p21 = p22 := toPt_inj hp2
          have hl' : l12 = l22 := toLn_inj hl2
          subst hp'; subst hl'
          exact pg_no_c4 p11 p21 l11 l12 (fun h => hc (congrArg toPt h))
            (fun h => hu (congrArg toLn h)) ⟨hd11, hd12, hd21, hd22⟩
        · exact toPt_ne_toLn p21 l22 hbad
      · exact toPt_ne_toLn p21 l11 hbad.symm
    · exact toPt_ne_toLn p11 l12 hbad
  · rcases h12 with ⟨p12, l12, hd12, ⟨hbad, _⟩ | ⟨hl1, rfl⟩⟩
    · exact toPt_ne_toLn p12 l11 hbad.symm
    · have hl : l11 = l12 := toLn_inj hl1
      subst hl
      rcases h21 with ⟨p21, l21, hd21, ⟨_, hbad⟩ | ⟨rfl, hp1⟩⟩
      · exact toPt_ne_toLn p11 l21 hbad
      · have hp : p11 = p21 := toPt_inj hp1
        subst hp
        rcases h22 with ⟨p22, l22, hd22, ⟨hbad, _⟩ | ⟨hl2, hp2⟩⟩
        · exact toPt_ne_toLn p22 l21 hbad.symm
        · have hl' : l21 = l22 := toLn_inj hl2
          have hp' : p12 = p22 := toPt_inj hp2
          subst hl'; subst hp'
          exact pg_no_c4 p11 p12 l11 l21 (fun h => hu (congrArg toPt h))
            (fun h => hc (congrArg toLn h)) ⟨hd11, hd21, hd12, hd22⟩

private def mkEdge (c u : Fin 26) : Fin 13 × Fin 13 :=
  if h : c.val < 13 then
    (⟨c.val, h⟩, ⟨u.val % 13, Nat.mod_lt _ (by decide)⟩)
  else
    (⟨u.val % 13, Nat.mod_lt _ (by decide)⟩, ⟨c.val % 13, Nat.mod_lt _ (by decide)⟩)

private lemma mkEdge_pt_ln (p l : Fin 13) : mkEdge (toPt p) (toLn l) = (p, l) := by
  unfold mkEdge
  have hp : (toPt p).val < 13 := p.isLt
  simp only [hp, ↓reduceDIte]
  apply Prod.ext
  · exact Fin.ext rfl
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma mkEdge_ln_pt (l p : Fin 13) : mkEdge (toLn l) (toPt p) = (p, l) := by
  unfold mkEdge
  have hl : ¬ (toLn l).val < 13 := by rw [toLn_val]; omega
  simp only [hl, ↓reduceDIte]
  apply Prod.ext
  · apply Fin.ext
    change p.val % 13 = p.val
    exact Nat.mod_eq_of_lt p.isLt
  · apply Fin.ext
    change (13 + l.val) % 13 = l.val
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt l.isLt

private lemma foldl_append_length {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β) :
    (l.foldl (fun w g => w ++ [f w g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma foldl_append_getD_lt {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (k : ℕ) (hk : k < acc.length) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hk' : k < (acc ++ [f acc a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [ih (acc ++ [f acc a]) hk']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]

private lemma foldl_append_getD_gate {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
    (l.foldl (fun w g => w ++ [f w g]) acc).getD (acc.length + j) d =
      f ((l.take j).foldl (fun w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
  have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
    have h1 := (List.take_append_drop j l).symm
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]
    exact h1
  have hget : l.getD j defaultA = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set pre := (l.take j).foldl (fun w g => w ++ [f w g]) acc
  have hprelen : pre.length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
    rw [List.length_append, List.length_singleton, hprelen]
    omega
  rw [foldl_append_getD_lt f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
  rw [List.getD_eq_getElem?_getD, ← hprelen]
  simp

private lemma foldl_append_take_getD {α β : Type*} (f : List β → α → β) (l : List α) (acc : List β)
    (d : β) (j i : ℕ) (hj : j ≤ l.length) (hi : i < acc.length + j) :
    ((l.take j).foldl (fun w g => w ++ [f w g]) acc).getD i d =
      (l.foldl (fun w g => w ++ [f w g]) acc).getD i d := by
  have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  have hprelen : ((l.take j).foldl (fun w g => w ++ [f w g]) acc).length = acc.length + j := by
    rw [foldl_append_length, List.length_take, Nat.min_eq_left hj]
  rw [foldl_append_getD_lt f (l.drop j) _ d i (hprelen ▸ hi)]

private lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

private lemma lt_gates_of_and {C : Circuit} {j : ℕ} (hop : (gateAt C j).op = GateOp.and) :
    j < C.gates.length := by
  by_contra hge
  push Not at hge
  have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl
  rw [hdef] at hop
  cases hop

private lemma gateOp_and_or {C : Circuit} (hMono : Monotone2 C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
  have h := (hMono (gateAt C j) (gateAt_mem hj)).1
  simpa using h

private lemma gate_inputs_len_le {C : Circuit} (hMono : Monotone2 C) {j : ℕ}
    (hj : j < C.gates.length) :
    (gateAt C j).inputs.length ≤ 2 :=
  (hMono (gateAt C j) (gateAt_mem hj)).2

private lemma wires_length (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length := by
  unfold Circuit.wires
  exact foldl_append_length _ C.gates inp

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) {w : ℕ}
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [wires_length]; exact hw

private lemma wires_getD_input (C : Circuit) (inp : List Bool) {w : ℕ} (hw : w < inp.length) :
    (C.wires inp).getD w false = inp.getD w false := by
  unfold Circuit.wires
  exact foldl_append_getD_lt _ C.gates inp false w hw

private lemma wires_getD_gate {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {j : ℕ} (hj : j < C.gates.length) :
    (C.wires inp).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun w => (C.wires inp).getD w false) := by
  unfold Circuit.wires
  have hgate := foldl_append_getD_gate
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates inp false j hj ⟨GateOp.or, []⟩
  rw [hlen] at hgate
  rw [hgate]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          inp).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := by
    rw [hlen]
    exact hRB j hj i hi
  exact foldl_append_take_getD _ C.gates inp false j i (Nat.le_of_lt hj) hilt

private lemma orSets_length (n : ℕ) (C : Circuit) :
    (orSets n C).length = C.gates.length := by
  unfold orSets orStep
  rw [foldl_append_length]
  simp

private lemma orSets_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (orSets n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [orSets_length]; exact hj

private lemma orSets_getD_lt_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    (orSets n C).getD j [] =
      j :: ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (orSets n C).getD (w - n) []) := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = _
  rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
  congr 1
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma orSets_getD_lt_not_or (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op ≠ GateOp.or) :
    (orSets n C).getD j [] = [j] := by
  let _ : DecidableEq GateOp := gateOpDecEq
  unfold orSets orStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) => cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++ [cs.length :: (if g.op = GateOp.or then
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => cs.getD (w - n) [])
      else [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change pre.length :: (if (gateAt C j).op = GateOp.or then
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
        (fun w => pre.getD (w - n) [])
      else []) = [j]
  rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]

private lemma orReaches_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (w g : ℕ) :
    OrReaches n C w g ↔
      ∃ j < C.gates.length, w = n + j ∧
        (g = j ∨ ((gateAt C j).op = GateOp.or ∧ ∃ u ∈ (gateAt C j).inputs, OrReaches n C u g)) := by
  constructor
  · rintro ⟨hnw, hmem⟩
    have hlt : w - n < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [orSets_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨w - n, hlt, by omega, ?_⟩
    by_cases hop : (gateAt C (w - n)).op = GateOp.or
    · rw [orSets_getD_lt_or n C hlt hop, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨u, hu, hgu⟩
        rw [List.mem_filter, decide_eq_true_eq] at hu
        exact ⟨hop, u, hu.1, hu.2.1, hgu⟩
    · rw [orSets_getD_lt_not_or n C hlt hop, List.mem_singleton] at hmem
      exact Or.inl hmem
  · rintro ⟨j, hj, rfl, hcase⟩
    refine ⟨Nat.le_add_right n j, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hcase with rfl | ⟨hop, u, hu, hnu, hgu⟩
    · by_cases hop : (gateAt C g).op = GateOp.or
      · rw [orSets_getD_lt_or n C hj hop]; exact List.mem_cons_self
      · rw [orSets_getD_lt_not_or n C hj hop]; exact List.mem_singleton_self g
    · rw [orSets_getD_lt_or n C hj hop, List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨u, ?_, hgu⟩
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, hnu, hRB j hj u hu⟩

private lemma orReaches_self {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j : ℕ} (hj : j < C.gates.length) :
    OrReaches n C (n + j) j :=
  (orReaches_iff hRB (n + j) j).mpr ⟨j, hj, rfl, Or.inl rfl⟩

private lemma orReaches_le {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g → n + g ≤ w ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, u, hu, hug⟩⟩
    · exact ⟨le_rfl, hj⟩
    · have hlt : u < n + j := hRB j hj u hu
      have hrec := ih _ hlt g hug
      exact ⟨by omega, hrec.2⟩

private lemma orReaches_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g h : ℕ, OrReaches n C w g → OrReaches n C (n + g) h → OrReaches n C w h := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g h hwg hgh
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hgh
    · have hrec := ih _ (hRB j hj u hu) g h hug hgh
      exact (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hrec⟩⟩

private lemma orReaches_parent {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ w g : ℕ, OrReaches n C w g →
      w = n + g ∨
        ∃ h < C.gates.length, (gateAt C h).op = GateOp.or ∧ OrReaches n C w h ∧
          n + g ∈ (gateAt C h).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact Or.inl rfl
    · right
      rcases ih _ (hRB j hj u hu) g hug with rfl | ⟨h, hh, hhop, hreach, hmem⟩
      · exact ⟨j, hj, hop, orReaches_self hRB hj, hu⟩
      · exact ⟨h, hh, hhop,
          (orReaches_iff hRB (n + j) h).mpr ⟨j, hj, rfl, Or.inr ⟨hop, u, hu, hreach⟩⟩, hmem⟩

private lemma wires_true_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w g : ℕ, OrReaches n C w g →
      (C.wires inp).getD (n + g) false = true → (C.wires inp).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hwg hg
    rw [orReaches_iff hRB] at hwg
    rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
    · exact hg
    · have hut : (C.wires inp).getD u false = true := ih u (hRB j hj u hu) g hug hg
      rw [wires_getD_gate hRB inp hlen hj, hop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      exact ⟨u, hu, hut⟩

private lemma cones_length (n : ℕ) (C : Circuit) :
    (cones n C).length = C.gates.length := by
  unfold cones coneStep
  rw [foldl_append_length]
  simp

private lemma cones_getD_ge (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length ≤ j) :
    (cones n C).getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [cones_length]; exact hj

private lemma cones_getD_lt (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    (cones n C).getD j [] =
      ((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (w - n) :: (cones n C).getD (w - n) []) := by
  unfold cones coneStep
  have h := foldl_append_getD_gate
    (fun cs (g : Gate) =>
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []))
    C.gates [] [] j hj ⟨GateOp.or, []⟩
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  set pre := (C.gates.take j).foldl
    (fun cs (g : Gate) => cs ++
      [(g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) [])]) []
  have hprelen : pre.length = j := by
    rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj)]
  change (((gateAt C j).inputs.filter (fun w => decide (n ≤ w ∧ w < n + pre.length))).flatMap
      (fun w => (w - n) :: pre.getD (w - n) [])) = _
  rw [hprelen]
  apply List.flatMap_congr
  intro w hw
  rw [List.mem_filter, decide_eq_true_eq] at hw
  congr 1
  have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
  exact foldl_append_take_getD _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt

private lemma inCone_iff {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (i j : ℕ) :
    InCone n C i j ↔
      j < C.gates.length ∧
        ∃ w ∈ (gateAt C j).inputs, n ≤ w ∧ (i = w - n ∨ InCone n C i (w - n)) := by
  unfold InCone
  constructor
  · intro hmem
    have hj : j < C.gates.length := by
      by_contra hge
      push Not at hge
      rw [cones_getD_ge n C hge] at hmem
      simp at hmem
    refine ⟨hj, ?_⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap] at hmem
    rcases hmem with ⟨w, hw, hiw⟩
    rw [List.mem_filter, decide_eq_true_eq] at hw
    rw [List.mem_cons] at hiw
    exact ⟨w, hw.1, hw.2.1, hiw⟩
  · rintro ⟨hj, w, hw, hnw, hiw⟩
    rw [cones_getD_lt n C hj, List.mem_flatMap]
    refine ⟨w, ?_, ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hw, hnw, hRB j hj w hw⟩
    · rw [List.mem_cons]
      exact hiw

private lemma inCone_lt {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, InCone n C i j → i < j ∧ j < C.gates.length := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    rw [inCone_iff hRB] at hij
    rcases hij with ⟨hj, w, hw, hnw, rfl | hrec⟩
    · have hwlt := hRB j hj w hw
      exact ⟨by omega, hj⟩
    · have hwlt := hRB j hj w hw
      have hsub := ih (w - n) (by omega) i hrec
      exact ⟨by omega, hj⟩

private lemma inCone_trans {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ c a b : ℕ, InCone n C a b → InCone n C b c → InCone n C a c := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b hab hbc
    rw [inCone_iff hRB] at hbc
    rcases hbc with ⟨hc, w, hw, hnw, rfl | hrec⟩
    · exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hab⟩
    · have hwlt := hRB c hc w hw
      have hsub := ih (w - n) (by omega) a b hab hrec
      exact (inCone_iff hRB a c).mpr ⟨hc, w, hw, hnw, Or.inr hsub⟩

private lemma inCone_of_orReaches_ne {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
    ∀ j i : ℕ, OrReaches n C (n + j) i → i ≠ j → InCone n C i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hji hne
    rw [orReaches_iff hRB] at hji
    rcases hji with ⟨j', hj', heq, rfl | ⟨_, u, hu, hui⟩⟩
    · exact absurd (by omega) hne
    · rcases (by omega : j = j') with rfl
      have hnu : n ≤ u := hui.1
      have hult : u < n + j := hRB j hj' u hu
      by_cases hiu : i = u - n
      · exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inl hiu⟩
      · have hui' : OrReaches n C (n + (u - n)) i := by
          have : n + (u - n) = u := by omega
          rwa [this]
        have hsub := ih (u - n) (by omega) i hui' hiu
        exact (inCone_iff hRB i j).mpr ⟨hj', u, hu, hnu, Or.inr hsub⟩

private lemma inCone_of_input_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {j w i : ℕ} (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hwi : OrReaches n C w i) :
    InCone n C i j := by
  have hnw : n ≤ w := hwi.1
  by_cases hiw : i = w - n
  · exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inl hiw⟩
  · have hwi' : OrReaches n C (n + (w - n)) i := by
      have : n + (w - n) = w := by omega
      rwa [this]
    exact (inCone_iff hRB i j).mpr ⟨hj, w, hw, hnw, Or.inr (inCone_of_orReaches_ne hRB (w - n) i hwi' hiw)⟩

private lemma orIn_input {n : ℕ} {C : Circuit} (i : Fin n) :
    orIn n C i.val = {i} := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
    · exact Fin.ext hu
    · omega
  · rintro rfl
    exact Or.inl rfl

private lemma orIn_ge {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {w : ℕ}
    (hw : n + C.gates.length ≤ w) :
    orIn n C w = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hwk, _, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hwk
    rcases hwk with ⟨j, hj, rfl, _⟩
    omega

private lemma orIn_and {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  ext u
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro (hu | ⟨k, _, hjk, hkop, _⟩)
  · omega
  · rw [orReaches_iff hRB] at hjk
    rcases hjk with ⟨j', _, heq, hcase⟩
    have hjj' : j' = j := by omega
    subst hjj'
    rcases hcase with rfl | ⟨hor, _⟩
    · rw [hop] at hkop; cases hkop
    · rw [hop] at hor; cases hor

private lemma mem_orIn_or {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) (u : Fin n) :
    u ∈ orIn n C (n + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ orIn n C w := by
  unfold orIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
    · omega
    · rw [orReaches_iff hRB] at hjk
      rcases hjk with ⟨j', _, heq, hcase⟩
      have hjj' : j' = j := by omega
      subst hjj'
      rcases hcase with rfl | ⟨_, w, hw, hwk⟩
      · exact ⟨u.val, huk, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr ⟨k, hk, hwk, hkop, huk⟩⟩
  · rintro ⟨w, hw, hEq | ⟨k, hk, hwk, hkop, huk⟩⟩
    · right
      refine ⟨j, hj, orReaches_self hRB hj, hop, ?_⟩
      rwa [hEq]
    · right
      refine ⟨k, hk, ?_, hkop, huk⟩
      exact (orReaches_iff hRB (n + j) k).mpr ⟨j, hj, rfl, Or.inr ⟨hop, w, hw, hwk⟩⟩

private lemma orIn_subset_of_orReaches {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    {w g : ℕ} (hwg : OrReaches n C w g) :
    orIn n C (n + g) ⊆ orIn n C w := by
  intro u hu
  unfold orIn at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
  · omega
  · exact Or.inr ⟨k, hk, orReaches_trans hRB w g k hwg hgk, hkop, huk⟩

private lemma wires_true_of_mem_orIn {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) {w : ℕ} {i : Fin n}
    (hi : i ∈ orIn n C w) (hit : inp.getD i.val false = true) :
    (C.wires inp).getD w false = true := by
  unfold orIn at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with rfl | ⟨k, hk, hwk, hkop, hik⟩
  · rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit
  · apply wires_true_of_orReaches hRB inp hlen w k hwk
    rw [wires_getD_gate hRB inp hlen hk, hkop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    refine ⟨i.val, hik, ?_⟩
    rw [wires_getD_input C inp (hlen.symm ▸ i.isLt)]
    exact hit

private lemma wires_true_decomp {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (C.wires inp).getD w false = true →
      (∃ i ∈ orIn n C w, inp.getD i.val false = true) ∨
      (∃ g : ℕ, (gateAt C g).op = GateOp.and ∧ OrReaches n C w g ∧
        (C.wires inp).getD (n + g) false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwt
    by_cases hlt : w < n
    · left
      refine ⟨⟨w, hlt⟩, ?_, ?_⟩
      · rw [orIn_input ⟨w, hlt⟩]; exact Finset.mem_singleton_self _
      · rwa [wires_getD_input C inp (hlen.symm ▸ hlt)] at hwt
    · by_cases hge : n + C.gates.length ≤ w
      · exfalso
        have hf : (C.wires inp).getD w false = false :=
          wires_getD_ge C inp (by omega)
        rw [hf] at hwt
        cases hwt
      · set j := w - n
        have hwj : w = n + j := by omega
        have hj : j < C.gates.length := by omega
        rw [hwj] at hwt ⊢
        rcases gateOp_and_or hMono hj with hand | hor
        · exact Or.inr ⟨j, hand, orReaches_self hRB hj, hwt⟩
        · rw [wires_getD_gate hRB inp hlen hj, hor] at hwt
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hwt
          rcases hwt with ⟨u, hu, hut⟩
          have hult : u < w := by
            have := hRB j hj u hu
            omega
          rcases ih u hult hut with ⟨i, hi, hit⟩ | ⟨g, hgop, hug, hgt⟩
          · exact Or.inl ⟨i, (mem_orIn_or hRB hj hor i).mpr ⟨u, hu, hi⟩, hit⟩
          · exact Or.inr ⟨g, hgop, (orReaches_iff hRB (n + j) g).mpr
              ⟨j, hj, rfl, Or.inr ⟨hor, u, hu, hug⟩⟩, hgt⟩

private lemma wires_iff_orIn_inCone {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    ∀ w : ℕ, (w < n ∨ (n ≤ w ∧ InCone n C (w - n) g)) →
      ((C.wires inp).getD w false = true ↔ ∃ i ∈ orIn n C w, inp.getD i.val false = true) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    rcases hw with hlt | ⟨hnw, hcone⟩
    · rw [wires_getD_input C inp (hlen.symm ▸ hlt)]
      have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
      rw [heq]
      simp
    · set k := w - n
      have hwk : w = n + k := by omega
      have hkt := inCone_lt hRB g k hcone
      have hk : k < C.gates.length := by omega
      have hkop : (gateAt C k).op = GateOp.or := by
        rcases gateOp_and_or hMono hk with hand | hor
        · exfalso
          exact hNoAnd ⟨k, g, hand, hgop, hcone⟩
        · exact hor
      rw [hwk, wires_getD_gate hRB inp hlen hk, hkop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨u, hu, hut⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        rcases (ih u hult hucond).mp hut with ⟨i, hi, hit⟩
        exact ⟨i, (mem_orIn_or hRB hk hkop i).mpr ⟨u, hu, hi⟩, hit⟩
      · rintro ⟨i, hi, hit⟩
        rcases (mem_orIn_or hRB hk hkop i).mp hi with ⟨u, hu, hui⟩
        have hult : u < w := by
          have := hRB k hk u hu
          omega
        have hucond : u < n ∨ (n ≤ u ∧ InCone n C (u - n) g) := by
          by_cases h1 : u < n
          · exact Or.inl h1
          · right
            refine ⟨by omega, ?_⟩
            have hku : InCone n C (u - n) k :=
              (inCone_iff hRB (u - n) k).mpr ⟨hk, u, hu, by omega, Or.inl rfl⟩
            exact inCone_trans hRB g (u - n) k hku hcone
        exact ⟨u, hu, (ih u hult hucond).mpr ⟨i, hui, hit⟩⟩

private lemma and_gate_eval_iff {n : ℕ} {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack n C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone n C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (inp : List Bool) (hlen : inp.length = n) :
    (C.wires inp).getD (n + g) false = true ↔
      ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn n C w, inp.getD i.val false = true := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  rw [wires_getD_gate hRB inp hlen hg, hgop]
  simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mp (h w hw)
  · intro h w hw
    have hwcond : w < n ∨ (n ≤ w ∧ InCone n C (w - n) g) := by
      by_cases h1 : w < n
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, (inCone_iff hRB (w - n) g).mpr ⟨hg, w, hw, by omega, Or.inl rfl⟩⟩
    exact (wires_iff_orIn_inCone hMono hRB hNoAnd hgop inp hlen w hwcond).mpr (h w hw)

open Classical in
private noncomputable def bigOrReach (n : ℕ) (C : Circuit) (W : Finset ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun g =>
    (gateAt C g).op = GateOp.or ∧ 2 ≤ (orIn n C (n + g)).card ∧ ∃ w ∈ W, OrReaches n C w g

private lemma leaf_count_bound {n : ℕ} {C : Circuit} (hMono : Monotone2 C) (hRB : ReadsBack n C) :
    ∀ k : ℕ, ∀ W : Finset ℕ, (bigOrReach n C W).card = k →
      (W.biUnion (orIn n C)).card ≤ W.card + k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hk
    by_cases hne : (bigOrReach n C W).Nonempty
    · set M := bigOrReach n C W
      set m := M.max' hne
      have hmM : m ∈ M := Finset.max'_mem M hne
      have hm_props : m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
          2 ≤ (orIn n C (n + m)).card ∧ ∃ w ∈ W, OrReaches n C w m := by
        simpa [M, bigOrReach, Finset.mem_filter, Finset.mem_range] using hmM
      have hmax_unique : ∀ w ∈ W, OrReaches n C w m → w = n + m := by
        intro w hw hwm
        have hle := orReaches_le hRB w m hwm
        rw [orReaches_iff hRB] at hwm
        rcases hwm with ⟨j, hj, rfl, hcase⟩
        by_contra hne_w
        have hmj : m ≠ j := fun h => hne_w (by omega)
        rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
        · exact hmj hEq
        · have hjM : j ∈ M := by
            simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
            refine ⟨hj, hjop, ?_, n + j, hw, orReaches_self hRB hj⟩
            have hsub : orIn n C (n + m) ⊆ orIn n C (n + j) :=
              orIn_subset_of_orReaches hRB
                ((orReaches_iff hRB (n + j) m).mpr ⟨j, hj, rfl, Or.inr ⟨hjop, u, hu, hug⟩⟩)
            exact le_trans hm_props.2.2.1 (Finset.card_le_card hsub)
          have hjle : j ≤ m := Finset.le_max' M j hjM
          omega
      have hnmW : n + m ∈ W := by
        rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
        rwa [hmax_unique w hw hwm] at hw
      set W' : Finset ℕ := (gateAt C m).inputs.toFinset ∪ (W.erase (n + m))
      have hbi : W.biUnion (orIn n C) ⊆ W'.biUnion (orIn n C) := by
        intro u hu
        rw [Finset.mem_biUnion] at hu ⊢
        rcases hu with ⟨w, hw, huw⟩
        by_cases hwm : w = n + m
        · subst hwm
          rcases (mem_orIn_or hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
          exact ⟨v, Finset.mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
        · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwm, hw⟩), huw⟩
      have hW'card : W'.card ≤ W.card + 1 := by
        have h1 : W'.card ≤ (gateAt C m).inputs.toFinset.card + (W.erase (n + m)).card :=
          Finset.card_union_le _ _
        have h2 : (gateAt C m).inputs.toFinset.card ≤ (gateAt C m).inputs.length :=
          List.toFinset_card_le _
        have h3 : (gateAt C m).inputs.length ≤ 2 := gate_inputs_len_le hMono hm_props.1
        have h4 : (W.erase (n + m)).card + 1 = W.card := Finset.card_erase_add_one hnmW
        omega
      have hM'sub : bigOrReach n C W' ⊆ M.erase m := by
        intro g hg
        simp only [bigOrReach, Finset.mem_filter, Finset.mem_range] at hg
        rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
        rw [Finset.mem_erase]
        have hgM : g ∈ M := by
          simp only [M, bigOrReach, Finset.mem_filter, Finset.mem_range]
          refine ⟨hglt, hgop, hgcard, ?_⟩
          rw [Finset.mem_union] at hw'
          rcases hw' with hmem | herase
          · rw [List.mem_toFinset] at hmem
            exact ⟨n + m, hnmW,
              (orReaches_iff hRB (n + m) g).mpr ⟨m, hm_props.1, rfl, Or.inr ⟨hm_props.2.1, w', hmem, hw'g⟩⟩⟩
          · exact ⟨w', (Finset.mem_erase.mp herase).2, hw'g⟩
        refine ⟨?_, hgM⟩
        intro hgm
        subst hgm
        rw [Finset.mem_union] at hw'
        rcases hw' with hmem | herase
        · rw [List.mem_toFinset] at hmem
          have hle := (orReaches_le hRB _ _ hw'g).1
          have hlt := hRB m hm_props.1 w' hmem
          omega
        · rcases Finset.mem_erase.mp herase with ⟨hne', hw'W⟩
          exact hne' (hmax_unique w' hw'W hw'g)
      have hM'card_le : (bigOrReach n C W').card ≤ (M.erase m).card :=
        Finset.card_le_card hM'sub
      have hMerase : (M.erase m).card + 1 = k := by
        rw [Finset.card_erase_add_one hmM, hk]
      have hM'lt : (bigOrReach n C W').card < k := by omega
      have hrec := ih _ hM'lt W' rfl
      have hbi_card : (W.biUnion (orIn n C)).card ≤ (W'.biUnion (orIn n C)).card :=
        Finset.card_le_card hbi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle1 : ∀ w ∈ W, (orIn n C w).card ≤ 1 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ (orIn n C w).card := hgt
        by_cases hlt : w < n
        · have heq : orIn n C w = {⟨w, hlt⟩} := orIn_input ⟨w, hlt⟩
          rw [heq, Finset.card_singleton] at hge2
          omega
        · by_cases hge : n + C.gates.length ≤ w
          · rw [orIn_ge hRB hge, Finset.card_empty] at hge2
            omega
          · set j := w - n
            have hwEq : w = n + j := by omega
            have hj : j < C.gates.length := by omega
            rw [hwEq] at hge2 hw
            rcases gateOp_and_or hMono hj with hop | hop
            · rw [orIn_and hRB hj hop, Finset.card_empty] at hge2
              omega
            · have hjM : j ∈ bigOrReach n C W := by
                simp only [bigOrReach, Finset.mem_filter, Finset.mem_range]
                exact ⟨hj, hop, hge2, n + j, hw, orReaches_self hRB hj⟩
              rw [hne] at hjM
              simp at hjM
      have hbi : (W.biUnion (orIn n C)).card ≤ ∑ w ∈ W, (orIn n C w).card :=
        Finset.card_biUnion_le
      have hsum : ∑ w ∈ W, (orIn n C w).card ≤ ∑ _w ∈ W, 1 :=
        Finset.sum_le_sum hle1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      omega

private lemma clean_and_structure {C : Circuit}
    (hMono : Monotone2 C) (hRB : ReadsBack 26 C)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 26 C i j)
    {g : ℕ} (hgop : (gateAt C g).op = GateOp.and)
    (hquad : ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false)
    (hpos : ∃ p l : Fin 13, p - l ∈ pgD ∧ (C.wires (pgPairInput p l)).getD (26 + g) false = true) :
    ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (c = toPt p ∧ toLn l ∈ orIn 26 C w) ∨ (c = toLn l ∧ toPt p ∈ orIn 26 C w)) := by
  have hg : g < C.gates.length := lt_gates_of_and hgop
  have hlen : (gateAt C g).inputs.length ≤ 2 := gate_inputs_len_le hMono hg
  have eval_quad_false : ∀ Q : Finset (Fin 13), isQuad Q →
      ¬ ∀ w ∈ (gateAt C g).inputs, ∃ i ∈ orIn 26 C w, (pgQuadInput Q).getD i.val false = true := by
    intro Q hQ hall
    have ht := (and_gate_eval_iff hMono hRB hNoAnd hgop (pgQuadInput Q) (pgQuadInput_length Q)).mpr hall
    have hf := hquad Q hQ
    rw [ht] at hf
    cases hf
  rcases h : (gateAt C g).inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exfalso
    apply eval_quad_false (baseQuad 0) (baseQuad_isQuad 0)
    intro w hw
    rw [h] at hw
    cases hw
  · exfalso
    rcases hpos with ⟨p0, l0, _, hpt⟩
    have ha := (and_gate_eval_iff hMono hRB hNoAnd hgop (pgPairInput p0 l0) (pgPairInput_length p0 l0)).mp hpt
    rw [h] at ha
    rcases ha a (List.mem_singleton_self a) with ⟨i, hi, _⟩
    rcases quad_on_bit i with ⟨Q, hQ, hQi⟩
    apply eval_quad_false Q hQ
    intro w hw
    rw [h, List.mem_singleton] at hw
    subst hw
    exact ⟨i, hi, hQi⟩
  · have hpair_ab : ∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true ↔
        (∃ i ∈ orIn 26 C a, (pgPairInput p l).getD i.val false = true) ∧
        (∃ j ∈ orIn 26 C b, (pgPairInput p l).getD j.val false = true) := by
      intro p l
      rw [and_gate_eval_iff hMono hRB hNoAnd hgop (pgPairInput p l) (pgPairInput_length p l), h]
      simp
    have hquad_ab : ∀ Q : Finset (Fin 13), isQuad Q →
        ¬ ((∃ i ∈ orIn 26 C a, (pgQuadInput Q).getD i.val false = true) ∧
           (∃ j ∈ orIn 26 C b, (pgQuadInput Q).getD j.val false = true)) := by
      intro Q hQ ⟨hi, hj⟩
      apply eval_quad_false Q hQ
      intro w hw
      rw [h] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hi
      · exact hj
    have hne : (orIn 26 C a).Nonempty ∧ (orIn 26 C b).Nonempty := by
      rcases hpos with ⟨p0, l0, _, hpt⟩
      rcases (hpair_ab p0 l0).mp hpt with ⟨⟨i, hi, _⟩, ⟨j, hj, _⟩⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hno_two_pts : ∀ p1 p2 : Fin 13, toPt p1 ∈ orIn 26 C a → toPt p2 ∈ orIn 26 C b → False := by
      intro p1 p2 hp1 hp2
      by_cases heq : p1 = p2
      · subst heq
        rcases quad_has_pt p1 with ⟨Q, hQ, hmem⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
        exact ⟨⟨toPt p1, hp1, hv⟩, ⟨toPt p1, hp2, hv⟩⟩
      · rcases quad_has_two_pts heq with ⟨Q, hQ, hmem1, hmem2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toPt p1).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem1
        have hv2 : (pgQuadInput Q).getD (toPt p2).val false = true := by
          rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem2
        exact ⟨⟨toPt p1, hp1, hv1⟩, ⟨toPt p2, hp2, hv2⟩⟩
    have hno_two_lns : ∀ l1 l2 : Fin 13, toLn l1 ∈ orIn 26 C a → toLn l2 ∈ orIn 26 C b → False := by
      intro l1 l2 hl1 hl2
      by_cases heq : l1 = l2
      · subst heq
        rcases quad_misses_line l1 with ⟨Q, hQ, hm⟩
        apply hquad_ab Q hQ
        have hv : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
        exact ⟨⟨toLn l1, hl1, hv⟩, ⟨toLn l1, hl2, hv⟩⟩
      · rcases quad_misses_two_lines heq with ⟨Q, hQ, hm1, hm2⟩
        apply hquad_ab Q hQ
        have hv1 : (pgQuadInput Q).getD (toLn l1).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm1
        have hv2 : (pgQuadInput Q).getD (toLn l2).val false = true := by
          rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm2
        exact ⟨⟨toLn l1, hl1, hv1⟩, ⟨toLn l2, hl2, hv2⟩⟩
    have hcross_adj : ∀ i ∈ orIn 26 C a, ∀ j ∈ orIn 26 C b, adj26 i j := by
      intro i hi j hj
      by_cases h1 : i.val < 13
      · have hiEq : i = toPt ⟨i.val, h1⟩ := Fin.ext rfl
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj
          exact False.elim (hno_two_pts _ _ hi hj)
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj ⊢
          have hinc : ⟨i.val, h1⟩ - ⟨j.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toPt ⟨i.val, h1⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            have hv2 : (pgQuadInput Q).getD (toLn ⟨j.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            exact ⟨⟨toPt ⟨i.val, h1⟩, hi, hv1⟩, ⟨toLn ⟨j.val - 13, by omega⟩, hj, hv2⟩⟩
          exact ⟨⟨i.val, h1⟩, ⟨j.val - 13, by omega⟩, hinc, Or.inl ⟨rfl, rfl⟩⟩
      · have hiEq : i = toLn ⟨i.val - 13, by omega⟩ := by
          apply Fin.ext; rw [toLn_val]; dsimp; omega
        rw [hiEq] at hi ⊢
        by_cases h2 : j.val < 13
        · have hjEq : j = toPt ⟨j.val, h2⟩ := Fin.ext rfl
          rw [hjEq] at hj ⊢
          have hinc : ⟨j.val, h2⟩ - ⟨i.val - 13, by omega⟩ ∈ pgD := by
            by_contra hni
            rcases quad_noninc hni with ⟨Q, hQ, hmem, hm⟩
            apply hquad_ab Q hQ
            have hv1 : (pgQuadInput Q).getD (toLn ⟨i.val - 13, by omega⟩).val false = true := by
              rw [toLn_val, pgQuadInput_getD_ln]; exact decide_eq_true hm
            have hv2 : (pgQuadInput Q).getD (toPt ⟨j.val, h2⟩).val false = true := by
              rw [toPt_val, pgQuadInput_getD_pt]; exact decide_eq_true hmem
            exact ⟨⟨toLn ⟨i.val - 13, by omega⟩, hi, hv1⟩, ⟨toPt ⟨j.val, h2⟩, hj, hv2⟩⟩
          exact ⟨⟨j.val, h2⟩, ⟨i.val - 13, by omega⟩, hinc, Or.inr ⟨rfl, rfl⟩⟩
        · have hjEq : j = toLn ⟨j.val - 13, by omega⟩ := by
            apply Fin.ext; rw [toLn_val]; dsimp; omega
          rw [hjEq] at hj
          exact False.elim (hno_two_lns _ _ hi hj)
    have hcard_one : (orIn 26 C a).card = 1 ∨ (orIn 26 C b).card = 1 := by
      by_contra hboth
      push Not at hboth
      have h1a : 1 < (orIn 26 C a).card := by
        have hposa := Finset.card_pos.mpr hne.1
        omega
      have h1b : 1 < (orIn 26 C b).card := by
        have hposb := Finset.card_pos.mpr hne.2
        omega
      rcases Finset.one_lt_card.mp h1a with ⟨u1, hu1, u2, hu2, hune⟩
      rcases Finset.one_lt_card.mp h1b with ⟨v1, hv1, v2, hv2, hvne⟩
      exact adj26_no_c4 hune hvne (hcross_adj u1 hu1 v1 hv1) (hcross_adj u1 hu1 v2 hv2)
        (hcross_adj u2 hu2 v1 hv1) (hcross_adj u2 hu2 v2 hv2)
    have hpair_getD : ∀ (p l : Fin 13) (i : Fin 26),
        (pgPairInput p l).getD i.val false = true → i = toPt p ∨ i = toLn l := by
      intro p l i hi
      by_cases hlt : i.val < 13
      · left
        have hget := pgPairInput_getD_pt p l ⟨i.val, hlt⟩
        rw [hi] at hget
        have heq : (⟨i.val, hlt⟩ : Fin 13) = p := of_decide_eq_true hget.symm
        have hval : i.val = p.val := congrArg Fin.val heq
        exact Fin.ext hval
      · right
        have hget := pgPairInput_getD_ln p l ⟨i.val - 13, by omega⟩
        have heqv : 13 + (i.val - 13) = i.val := by omega
        rw [heqv, hi] at hget
        have heq : (⟨i.val - 13, by omega⟩ : Fin 13) = l := of_decide_eq_true hget.symm
        apply Fin.ext
        rw [toLn_val]
        have := congrArg Fin.val heq
        dsimp at this
        omega
    rcases hcard_one with ha1 | hb1
    · rcases Finset.card_eq_one.mp ha1 with ⟨c, hc⟩
      refine ⟨c, b, by simp, ?_, ?_⟩
      · intro u hu
        exact hcross_adj c (by rw [hc]; exact Finset.mem_singleton_self c) u hu
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hi
        rcases hi with rfl
        have hci : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        have hjj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        rcases hci with hpt | hln <;> rcases hjj with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p (by rw [hc]; exact Finset.mem_singleton_self _) hj
        · exact Or.inl ⟨hpt, hj⟩
        · exact Or.inr ⟨hln, hj⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l (by rw [hc]; exact Finset.mem_singleton_self _) hj
    · rcases Finset.card_eq_one.mp hb1 with ⟨c, hc⟩
      refine ⟨c, a, by simp, ?_, ?_⟩
      · intro u hu
        have hadj := hcross_adj u hu c (by rw [hc]; exact Finset.mem_singleton_self c)
        rcases hadj with ⟨p, l, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨p, l, hd, Or.inl ⟨rfl, rfl⟩⟩
      · intro p l hpl
        rcases (hpair_ab p l).mp hpl with ⟨⟨i, hi, hit⟩, ⟨j, hj, hjt⟩⟩
        rw [hc, Finset.mem_singleton] at hj
        rcases hj with rfl
        have hcj : j = toPt p ∨ j = toLn l := hpair_getD p l j hjt
        have hii : i = toPt p ∨ i = toLn l := hpair_getD p l i hit
        rcases hcj with hpt | hln <;> rcases hii with rfl | rfl
        · exfalso
          rw [hpt] at hc
          exact hno_two_pts p p hi (by rw [hc]; exact Finset.mem_singleton_self _)
        · exact Or.inl ⟨hpt, hi⟩
        · exact Or.inr ⟨hln, hi⟩
        · exfalso
          rw [hln] at hc
          exact hno_two_lns l l hi (by rw [hc]; exact Finset.mem_singleton_self _)
  · simp [h] at hlen

theorem matchingPrice (E : Finset (Fin 13 × Fin 13))
    (edges : ∀ e∈E, e.1-e.2∈pgD) (m : Fin 13 → Fin 13) (inj : Function.Injective m) (diag : ∀ i, (i,m i)∈E) (C : Circuit)
    (hMono : Monotone2 C) (hRB : ReadsBack 26 C)
    (hPos : ∀ p l : Fin 13, p ∈ singerLines3 l → (p,l)∈E →
      C.eval (incidenceInput {p} {l}) = true)
    (hQuad : ∀ Q : Finset (Fin 13), IsQuadrangle singerLines3 Q →
      C.eval (incidenceInput Q (missLines singerLines3 Q)) = false)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 26 C i j) :
    E.card+12 ≤ C.size := by
  classical
  have hQuad' : ∀ Q : Finset (Fin 13), isQuad Q → C.eval (pgQuadInput Q) = false := by
    intro Q hQ
    rw [← incidenceInput_quad_eq Q]
    exact hQuad Q (isQuad_to_IsQuadrangle hQ)
  have hNoOrIn : ∀ i : Fin 26, i ∉ orIn 26 C C.output := by
    intro i hi
    rcases quad_on_bit i with ⟨Q, hQ, hQi⟩
    have ht : C.eval (pgQuadInput Q) = true :=
      wires_true_of_mem_orIn hRB (pgQuadInput Q) (pgQuadInput_length Q) hi hQi
    have hf : C.eval (pgQuadInput Q) = false := hQuad' Q hQ
    rw [ht] at hf
    cases hf
  have hCov : ∀ p l : Fin 13, p - l ∈ pgD → ((p,l)∈E) → ∃ g : ℕ,
      ((gateAt C g).op = GateOp.and ∧
        OrReaches 26 C C.output g ∧
        ∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false) ∧
      (C.wires (pgPairInput p l)).getD (26 + g) false = true := by
    intro p l hinc hne
    have hpt : (C.wires (pgPairInput p l)).getD C.output false = true := by
      change C.eval (pgPairInput p l) = true
      rw [← incidenceInput_pair_eq p l]
      exact hPos p l ((mem_singerLines3_iff p l).mpr hinc) hne
    rcases wires_true_decomp hMono hRB (pgPairInput p l) (pgPairInput_length p l) C.output hpt with
      ⟨i, hi, _⟩ | ⟨g, hgop, hreach, hgt⟩
    · exact False.elim (hNoOrIn i hi)
    · refine ⟨g, ⟨hgop, hreach, fun Q hQ => ?_⟩, hgt⟩
      cases hval : (C.wires (pgQuadInput Q)).getD (26 + g) false
      · rfl
      · exfalso
        have ht : C.eval (pgQuadInput Q) = true :=
          wires_true_of_orReaches hRB (pgQuadInput Q) (pgQuadInput_length Q) C.output g hreach hval
        have hf : C.eval (pgQuadInput Q) = false := hQuad' Q hQ
        rw [ht] at hf
        cases hf
  let good : ℕ → Prop := fun g =>
    (gateAt C g).op = GateOp.and ∧
    OrReaches 26 C C.output g ∧
    (∀ Q : Finset (Fin 13), isQuad Q → (C.wires (pgQuadInput Q)).getD (26 + g) false = false) ∧
    (∃ p l : Fin 13, p - l ∈ pgD ∧ (C.wires (pgPairInput p l)).getD (26 + g) false = true)
  let A : Finset ℕ := (Finset.range C.gates.length).filter good
  let OrTop : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    OrReaches 26 C C.output h ∧
    ∃ g ∈ A, OrReaches 26 C (26 + h) g
  let OrBot : Finset ℕ := (Finset.range C.gates.length).filter fun h =>
    (gateAt C h).op = GateOp.or ∧
    ∃ g ∈ A, InCone 26 C h g
  have hA_prop : ∀ g ∈ A, g < C.gates.length ∧ good g := by
    intro g hg
    simpa [A, Finset.mem_filter, Finset.mem_range] using hg
  have hA_struct : ∀ g ∈ A, ∃ (c : Fin 26) (w : ℕ), w ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C w, adj26 c u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (c = toPt p ∧ toLn l ∈ orIn 26 C w) ∨ (c = toLn l ∧ toPt p ∈ orIn 26 C w)) := by
    intro g hg
    rcases hA_prop g hg with ⟨_, hgop, _, hquad, hpos⟩
    exact clean_and_structure hMono hRB hNoAnd hgop hquad hpos
  let ctr : ℕ → Fin 26 := fun g =>
    if h : g ∈ A then (hA_struct g h).choose else 0
  let leafOpnd : ℕ → ℕ := fun g =>
    if h : g ∈ A then (hA_struct g h).choose_spec.choose else 0
  have hspec : ∀ g (hg : g ∈ A),
      leafOpnd g ∈ (gateAt C g).inputs ∧
      (∀ u ∈ orIn 26 C (leafOpnd g), adj26 (ctr g) u) ∧
      (∀ p l : Fin 13, (C.wires (pgPairInput p l)).getD (26 + g) false = true →
        (ctr g = toPt p ∧ toLn l ∈ orIn 26 C (leafOpnd g)) ∨
        (ctr g = toLn l ∧ toPt p ∈ orIn 26 C (leafOpnd g))) := by
    intro g hg
    simpa [ctr, leafOpnd, hg] using (hA_struct g hg).choose_spec.choose_spec
  have hdisj_A_Top : Disjoint A OrTop := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_A_Bot : Disjoint A OrBot := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (hA_prop g hg1).2.1
    have h2 : (gateAt C g).op = GateOp.or := (Finset.mem_filter.mp hg2).2.1
    rw [h1] at h2
    cases h2
  have hdisj_Top_Bot : Disjoint OrTop OrBot := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have htop := (Finset.mem_filter.mp h1).2
    have hbot := (Finset.mem_filter.mp h2).2
    rcases htop.2.2 with ⟨g1, hg1, hreach⟩
    rcases hbot.2 with ⟨g2, hg2, hcone2⟩
    have hg1op := (hA_prop g1 hg1).2.1
    have hg2op := (hA_prop g2 hg2).2.1
    have hne : g1 ≠ h := by
      intro heq
      subst heq
      rw [hg1op] at htop
      cases htop.1
    have hcone1 : InCone 26 C g1 h := inCone_of_orReaches_ne hRB h g1 hreach hne
    exact hNoAnd ⟨g1, g2, hg1op, hg2op, inCone_trans hRB g2 g1 h hcone1 hcone2⟩
  have htotal : A.card + OrTop.card + OrBot.card ≤ C.gates.length := by
    have hdisj1 : Disjoint (A ∪ OrTop) OrBot :=
      Finset.disjoint_union_left.mpr ⟨hdisj_A_Bot, hdisj_Top_Bot⟩
    rw [← Finset.card_union_of_disjoint hdisj_A_Top, ← Finset.card_union_of_disjoint hdisj1]
    calc (A ∪ OrTop ∪ OrBot).card
        ≤ (Finset.range C.gates.length).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with (hx | hx) | hx
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
          · exact (Finset.mem_filter.mp hx).1
      _ = C.gates.length := Finset.card_range _
  have h13_le_A : 13 ≤ A.card := by
    let S : Finset (Fin 26) := A.image ctr
    have hcover : ∀ i : Fin 13, toPt i ∈ S ∨ toLn (m i) ∈ S := by
      intro i
      have hiD := edges (i,m i) (diag i)
      rcases hCov i (m i) hiD (diag i) with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨i, m i, hiD, hval⟩⟩
      rcases (hspec g hgA).2.2 i (m i) hval with ⟨hctr, _⟩ | ⟨hctr, _⟩
      · left; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
      · right; exact Finset.mem_image.mpr ⟨g, hgA, hctr⟩
    let f : Fin 13 → Fin 26 := fun i => if toPt i ∈ S then toPt i else toLn (m i)
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with h1 h2 h2
      · exact toPt_inj hij
      · exact False.elim (toPt_ne_toLn i (m j) hij)
      · exact False.elim (toPt_ne_toLn j (m i) hij.symm)
      · exact inj (toLn_inj hij)
    have hfmem : (Finset.univ : Finset (Fin 13)).image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      dsimp only [f]
      split_ifs with h1
      · exact h1
      · rcases hcover i with hpt | hln
        · exact absurd hpt h1
        · exact hln
    calc 13 = (Finset.univ : Finset (Fin 13)).card := by simp
      _ = ((Finset.univ : Finset (Fin 13)).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ S.card := Finset.card_le_card hfmem
      _ ≤ A.card := Finset.card_image_le
  have hA_le_Top : A.card ≤ OrTop.card + 1 := by
    let U : Finset ℕ := (A ∪ OrTop).image (fun j => 26 + j)
    let U' : Finset ℕ := U.erase C.output
    have hUcard : U.card = A.card + OrTop.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      exact Finset.card_union_of_disjoint hdisj_A_Top
    have hU'card : U.card ≤ U'.card + 1 := by
      by_cases hm : C.output ∈ U
      · rw [Finset.card_erase_add_one hm]
      · simp only [U', Finset.erase_eq_of_notMem hm]; omega
    have hU'sub : U' ⊆ OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset) := by
      intro u hu
      have huOut : u ≠ C.output := (Finset.mem_erase.mp hu).1
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      rcases Finset.mem_image.mp huU with ⟨j, hj, rfl⟩
      have hreach_top : OrReaches 26 C C.output j := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact (hA_prop j hjA).2.2.1
        · exact (Finset.mem_filter.mp hjT).2.2.1
      have hreach_A : ∃ g ∈ A, OrReaches 26 C (26 + j) g := by
        rw [Finset.mem_union] at hj
        rcases hj with hjA | hjT
        · exact ⟨j, hjA, orReaches_self hRB (hA_prop j hjA).1⟩
        · exact (Finset.mem_filter.mp hjT).2.2.2
      rcases hreach_A with ⟨g, hgA, hjg⟩
      rcases orReaches_parent hRB C.output j hreach_top with hEq | ⟨h, hh, hhop, hrh, hmem⟩
      · exact absurd hEq.symm huOut
      · rw [Finset.mem_biUnion]
        refine ⟨h, ?_, List.mem_toFinset.mpr hmem⟩
        simp only [OrTop, Finset.mem_filter, Finset.mem_range]
        exact ⟨hh, hhop, hrh, g, hgA,
          (orReaches_iff hRB (26 + h) g).mpr ⟨h, hh, rfl, Or.inr ⟨hhop, 26 + j, hmem, hjg⟩⟩⟩
    have hU'le : U'.card ≤ 2 * OrTop.card := by
      calc U'.card
          ≤ (OrTop.biUnion (fun h => (gateAt C h).inputs.toFinset)).card := Finset.card_le_card hU'sub
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ OrTop, (gateAt C h).inputs.length :=
            Finset.sum_le_sum fun h _ => List.toFinset_card_le _
        _ ≤ ∑ _h ∈ OrTop, 2 :=
            Finset.sum_le_sum fun h hh =>
              gate_inputs_len_le hMono (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
        _ = OrTop.card * 2 := by simp
        _ = 2 * OrTop.card := Nat.mul_comm _ _
    omega
  have h51_le_AB : E.card ≤ A.card + OrBot.card := by
    let Kc : Fin 26 → Finset ℕ := fun c => A.filter fun g => ctr g = c
    let Wc : Fin 26 → Finset ℕ := fun c => (Kc c).image leafOpnd
    let Lc : Fin 26 → Finset (Fin 26) := fun c => (Wc c).biUnion (orIn 26 C)
    let Mc : Fin 26 → Finset ℕ := fun c => bigOrReach 26 C (Wc c)
    let F : Finset (Fin 13 × Fin 13) :=
      (Finset.univ : Finset (Fin 26)).biUnion fun c => (Lc c).image (mkEdge c)
    have hEF : E ⊆ F := by
      intro e he
      rcases hCov e.1 e.2 (edges e he) he with ⟨g, ⟨hgop, hreach, hquad⟩, hval⟩
      have hgA : g ∈ A := by
        simp only [A, good, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_gates_of_and hgop, hgop, hreach, hquad, ⟨e.1, e.2, edges e he, hval⟩⟩
      have hgK : g ∈ Kc (ctr g) := Finset.mem_filter.mpr ⟨hgA, rfl⟩
      have hwW : leafOpnd g ∈ Wc (ctr g) := Finset.mem_image.mpr ⟨g, hgK, rfl⟩
      rcases (hspec g hgA).2.2 e.1 e.2 hval with ⟨hctr, hleaf⟩ | ⟨hctr, hleaf⟩
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toLn e.2, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_pt_ln]
      · rw [Finset.mem_biUnion]
        refine ⟨ctr g, Finset.mem_univ _, Finset.mem_image.mpr ⟨toPt e.1, ?_, ?_⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨leafOpnd g, hwW, hleaf⟩
        · rw [hctr, mkEdge_ln_pt]
    have h51_F : E.card ≤ F.card := Finset.card_le_card hEF
    have hF_le : F.card ≤ ∑ c : Fin 26, (Lc c).card := by
      calc F.card ≤ ∑ c : Fin 26, ((Lc c).image (mkEdge c)).card := Finset.card_biUnion_le
        _ ≤ ∑ c : Fin 26, (Lc c).card := Finset.sum_le_sum fun c _ => Finset.card_image_le
    have hLc_le : ∀ c : Fin 26, (Lc c).card ≤ (Kc c).card + (Mc c).card := by
      intro c
      have h1 := leaf_count_bound hMono hRB (Mc c).card (Wc c) rfl
      have h2 : (Wc c).card ≤ (Kc c).card := Finset.card_image_le
      exact le_trans h1 (Nat.add_le_add_right h2 _)
    have hsum_L : ∑ c : Fin 26, (Lc c).card ≤
        (∑ c : Fin 26, (Kc c).card) + ∑ c : Fin 26, (Mc c).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => hLc_le c
    have hK_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Kc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Kc c1) (Kc c2)
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have h1 := (Finset.mem_filter.mp hg1).2
      have h2 := (Finset.mem_filter.mp hg2).2
      exact hcne (h1.symm.trans h2)
    have hsum_K : ∑ c : Fin 26, (Kc c).card ≤ A.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hK_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨c, _, hgc⟩
      exact (Finset.mem_filter.mp hgc).1
    have hM_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 26)) Mc := by
      intro c1 _ c2 _ hcne
      change Disjoint (Mc c1) (Mc c2)
      rw [Finset.disjoint_left]
      intro h hh1 hh2
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hh1 hh2
      rcases hh1 with ⟨_, _, hhcard, w1, hw1, hw1h⟩
      rcases hh2 with ⟨_, _, _, w2, hw2, hw2h⟩
      rcases Finset.mem_image.mp hw1 with ⟨g1, hg1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨g2, hg2, rfl⟩
      rcases Finset.mem_filter.mp hg1 with ⟨hg1A, hctr1⟩
      rcases Finset.mem_filter.mp hg2 with ⟨hg2A, hctr2⟩
      have hlt : 1 < (orIn 26 C (26 + h)).card := by omega
      rcases Finset.one_lt_card.mp hlt with ⟨u1, hu1, u2, hu2, hune⟩
      have hsub1 : orIn 26 C (26 + h) ⊆ orIn 26 C (leafOpnd g1) :=
        orIn_subset_of_orReaches hRB hw1h
      have hsub2 : orIn 26 C (26 + h) ⊆ orIn 26 C (leafOpnd g2) :=
        orIn_subset_of_orReaches hRB hw2h
      have ha11 := (hspec g1 hg1A).2.1 u1 (hsub1 hu1)
      have ha12 := (hspec g1 hg1A).2.1 u2 (hsub1 hu2)
      have ha21 := (hspec g2 hg2A).2.1 u1 (hsub2 hu1)
      have ha22 := (hspec g2 hg2A).2.1 u2 (hsub2 hu2)
      rw [hctr1] at ha11 ha12
      rw [hctr2] at ha21 ha22
      exact adj26_no_c4 hcne hune ha11 ha12 ha21 ha22
    have hsum_M : ∑ c : Fin 26, (Mc c).card ≤ OrBot.card := by
      rw [← Finset.card_biUnion (by intro a _ b _ hab; exact hM_disj (by simp) (by simp) hab)]
      apply Finset.card_le_card
      intro h hh
      rcases Finset.mem_biUnion.mp hh with ⟨c, _, hhc⟩
      simp only [Mc, bigOrReach, Finset.mem_filter, Finset.mem_range] at hhc
      rcases hhc with ⟨hhlt, hhop, _, w, hw, hwh⟩
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      rcases Finset.mem_filter.mp hg with ⟨hgA, _⟩
      simp only [OrBot, Finset.mem_filter, Finset.mem_range]
      exact ⟨hhlt, hhop, g, hgA,
        inCone_of_input_orReaches hRB (hA_prop g hgA).1 (hspec g hgA).1 hwh⟩
    omega
  change E.card+12 ≤ C.gates.length
  omega


def holes (p x y z : Fin 13) : Finset (Fin 13 × Fin 13) :=
  {(p,p),(x,x-1),(y,y-3),(z,z-9)}

private def atlas : Fin 5 → Fin 13 → Fin 13 := ![
  ![1,0,0,0,0,0,0,0,0,9,0,0,3],
  ![3,1,0,0,0,0,0,0,0,0,9,0,0],
  ![9,0,0,3,1,0,0,0,0,0,0,0,0],
  ![1,0,0,3,0,0,0,0,0,0,0,0,9],
  ![3,0,0,0,0,0,0,0,0,9,1,0,0]]

private theorem atlasDir : ∀ k i, atlas k i ∈ pgD := by decide +kernel
private theorem atlasInj : ∀ k i j, i - atlas k i = j - atlas k j → i = j := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem atlasHit : ∀ x y z : Fin 13, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
    (x ≠ 1 ∨ y ≠ 3 ∨ z ≠ 9) → ∃ k : Fin 5,
    atlas k 0 ≠ 0 ∧ atlas k x ≠ 1 ∧ atlas k y ≠ 3 ∧ atlas k z ≠ 9 := by
  decide +kernel

theorem four (p x y z : Fin 13) (np : x-p ≠ 0 ∨ y-p ≠ 0 ∨ z-p ≠ 0)
    (nl : x-p ≠ 1 ∨ y-p ≠ 3 ∨ z-p ≠ 9) (C : Circuit)
    (hm : Monotone2 C) (rb : ReadsBack 26 C)
    (hPos : ∀ i l : Fin 13, i ∈ singerLines3 l → (i,l) ∉ holes p x y z →
      C.eval (incidenceInput {i} {l}) = true)
    (hQuad : ∀ Q : Finset (Fin 13), IsQuadrangle singerLines3 Q →
      C.eval (incidenceInput Q (missLines singerLines3 Q)) = false)
    (hNoAnd : ¬ ∃ i j : ℕ, (gateAt C i).op = GateOp.and ∧ (gateAt C j).op = GateOp.and ∧
      InCone 26 C i j) : 60 ≤ C.size := by
  classical
  obtain ⟨k,h0,h1,h3,h9⟩ := atlasHit (x-p) (y-p) (z-p) np nl
  let m (i : Fin 13) := i - atlas k (i-p)
  have inj : Function.Injective m := by
    intro a b h
    have eq : (a-p)-atlas k (a-p) = (b-p)-atlas k (b-p) := by
      change a-atlas k (a-p) = b-atlas k (b-p) at h
      calc (a-p)-atlas k (a-p) = (a-atlas k (a-p))-p := by abel
           _ = (b-atlas k (b-p))-p := congrArg (fun t => t-p) h
           _ = _ := by abel
    exact sub_left_inj.mp (atlasInj k _ _ eq)
  have diff (i : Fin 13) : i-m i=atlas k (i-p) := by dsimp [m]; abel
  let A : Finset (Fin 13 × Fin 13) := Finset.univ.filter fun e => e.1-e.2∈pgD
  let E := A \ holes p x y z
  have edges (e : Fin 13 × Fin 13) (he : e∈E) : e.1-e.2∈pgD :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have diag (i : Fin 13) : (i,m i) ∈ E := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,show i-m i∈pgD from (diff i).symm ▸ atlasDir k (i-p)⟩,?_⟩
    simp only [holes,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or]
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨hip,h⟩
      subst i
      have d := diff p
      simp only [h,sub_self] at d
      exact h0 d.symm
    · rintro ⟨hi,h⟩
      subst i
      exact h1 ((diff x).symm.trans (by rw [h];abel))
    · rintro ⟨hi,h⟩
      subst i
      exact h3 ((diff y).symm.trans (by rw [h];abel))
    · rintro ⟨hi,h⟩
      subst i
      exact h9 ((diff z).symm.trans (by rw [h];abel))
  have bound := matchingPrice E edges m inj diag C hm rb
    (fun i l hi he => hPos i l hi (Finset.mem_sdiff.mp he).2) hQuad hNoAnd
  have total := (Finset.card_le_card (show A ⊆ E ∪ holes p x y z by
    intro e he;by_cases h : e∈holes p x y z
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,h⟩))).trans (Finset.card_union_le _ _)
  have allSize : A.card=52 := pg_edges_card
  have few : (holes p x y z).card ≤ 4 := by
    unfold holes
    calc _ ≤ _ := Finset.card_insert_le _ _
         _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
         _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
         _ = _ := by simp
  omega
end PEqualNP.Outside.L_meta_17675.Holes

namespace PEqualNP.Outside.AuxSmall7971

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (gateAt ReadsBack)
open PEqualNP.EdgeOwnership (InCone cones coneStep)
open PEqualNP.GenericRejection (incidenceInput)

def appendStep {α : Type} (next : List α → Gate → α) (xs : List α) (g : Gate) :
    List α := xs ++ [next xs g]

lemma fold_length {α : Type} (next : List α → Gate → α) (gs : List Gate) (xs : List α) :
    (gs.foldl (appendStep next) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

lemma fold_getD_lt {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    (gs.foldl (appendStep next) xs).getD i d = xs.getD i d := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [appendStep]; omega)]
    exact List.getD_append _ _ _ _ hi

lemma fold_prefix {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j i : ℕ) (d : α)
    (hi : i < ((gs.take j).foldl (appendStep next) xs).length) :
    (gs.foldl (appendStep next) xs).getD i d =
      ((gs.take j).foldl (appendStep next) xs).getD i d := by
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD i d := by
      rw [List.take_append_drop]
    _ = _ := by rw [List.foldl_append, fold_getD_lt next _ _ i d hi]

lemma fold_at {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j : ℕ) (hj : j < gs.length) (d : α) :
    (gs.foldl (appendStep next) xs).getD (xs.length + j) d =
      next ((gs.take j).foldl (appendStep next) xs) gs[j] := by
  let pre := (gs.take j).foldl (appendStep next) xs
  have hlen : pre.length = xs.length + j := by
    simp [pre, fold_length, Nat.min_eq_left (Nat.le_of_lt hj)]
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD (xs.length + j) d := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [List.foldl_append, List.drop_eq_getElem_cons hj, List.foldl_cons]
      change ((gs.drop (j + 1)).foldl (appendStep next)
        (appendStep next pre gs[j])).getD (xs.length + j) d = _
      rw [← hlen, fold_getD_lt next _ _ _ _ (by simp [appendStep])]
      simp only [appendStep, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl pre.length),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rfl

def wireNext (xs : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => xs.getD i false)

def coneNext (cs : List (List ℕ)) (g : Gate) : List ℕ :=
  (g.inputs.filter (fun w => decide (26 ≤ w ∧ w < 26 + cs.length))).flatMap
    (fun w => (w - 26) :: cs.getD (w - 26) [])

def value (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) : Bool :=
  (C.wires (incidenceInput S.toLeft S.toRight)).getD w false

lemma gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma gate_spec (C : Circuit) (hm : Monotone2 C) (j : ℕ) (hj : j < C.gates.length) :
    ((gateAt C j).op = .and ∨ (gateAt C j).op = .or) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  rw [gateAt_eq C j hj]
  simpa using hm C.gates[j] (List.getElem_mem hj)

lemma input_length (S : Finset (Fin 13 ⊕ Fin 13)) :
    (incidenceInput S.toLeft S.toRight).length = 26 := by
  simp [incidenceInput]

def inputVertex (w : ℕ) (hw : w < 26) : Fin 13 ⊕ Fin 13 :=
  if hl : w < 13 then Sum.inl ⟨w, hl⟩ else Sum.inr ⟨w - 13, by omega⟩

lemma value_input (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) (hw : w < 26) :
    value C S w = true ↔ inputVertex w hw ∈ S := by
  let x := incidenceInput S.toLeft S.toRight
  change (C.gates.foldl (appendStep wireNext) x).getD w false = true ↔ _
  rw [fold_getD_lt wireNext _ x w false (by simpa [x, input_length] using hw)]
  simp only [x, incidenceInput, List.getD_eq_getElem?_getD]
  by_cases hl : w < 13
  · rw [List.getElem?_append_left (by simpa using hl)]
    simp only [List.getElem?_ofFn, hl, ↓reduceDIte, Option.getD_some,
      decide_eq_true_eq, inputVertex, Finset.mem_toLeft]
  · have hr : w - 13 < 13 := by omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl)]
    simp only [List.length_ofFn, List.getElem?_ofFn, hr, ↓reduceDIte, Option.getD_some,
      decide_eq_true_eq, inputVertex, hl, Finset.mem_toRight]

lemma value_oob (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ)
    (hw : 26 + C.gates.length ≤ w) : value C S w = false := by
  change (C.gates.foldl (appendStep wireNext) (incidenceInput S.toLeft S.toRight)).getD w false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · simpa only [fold_length, input_length] using hw

lemma value_gate (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) :
    value C S (26 + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (value C S)) := by
  let x := incidenceInput S.toLeft S.toRight
  have hx : x.length = 26 := input_length S
  change (C.gates.foldl (appendStep wireNext) x).getD (26 + j) false = _
  rw [← hx, fold_at wireNext _ x j hj false, gateAt_eq C j hj]
  unfold wireNext
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt := hb j hj i (by simpa only [gateAt_eq C j hj] using hi)
  exact (fold_prefix wireNext C.gates x j i false
    (by simpa [fold_length, hx, Nat.min_eq_left (Nat.le_of_lt hj)] using hlt)).symm

lemma cone_of_read (C : Circuit) (j w i : ℕ) (hj : j < C.gates.length)
    (hw : w ∈ (gateAt C j).inputs) (hn : 26 ≤ w) (hlt : w < 26 + j)
    (hi : i = w - 26 ∨ InCone 26 C i (w - 26)) : InCone 26 C i j := by
  change i ∈ (C.gates.foldl (appendStep coneNext) []).getD j []
  have h := fold_at coneNext C.gates [] j hj []
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  refine List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa only [gateAt_eq C j hj] using hw
  · simpa [fold_length, Nat.min_eq_left (Nat.le_of_lt hj)] using And.intro hn hlt
  · apply List.mem_cons.mpr
    rcases hi with rfl | hi
    · exact Or.inl rfl
    · right
      change i ∈ (C.gates.foldl (appendStep coneNext) []).getD (w - 26) [] at hi
      rw [fold_prefix coneNext C.gates [] j (w - 26) [] (by
        simp only [fold_length, List.length_nil, Nat.zero_add, List.length_take,
          Nat.min_eq_left (Nat.le_of_lt hj)]
        omega)] at hi
      exact hi

lemma and_value (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = .and) :
    value C S (26 + j) = true ↔ ∀ w ∈ (gateAt C j).inputs, value C S w = true := by
  rw [value_gate C hb S j hj, ho]
  simp [GateOp.eval, List.all_eq_true]

lemma or_value (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = .or) :
    value C S (26 + j) = true ↔ ∃ w ∈ (gateAt C j).inputs, value C S w = true := by
  rw [value_gate C hb S j hj, ho]
  simp [GateOp.eval, List.any_eq_true]

lemma value_mono (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    {S T : Finset (Fin 13 ⊕ Fin 13)} (hST : S ⊆ T) (w : ℕ) :
    value C S w = true → value C T w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hin : w < 26
    · rw [value_input C S w hin, value_input C T w hin]
      exact fun h => hST h
    by_cases hout : 26 + C.gates.length ≤ w
    · simp [value_oob C S w hout]
    let j := w - 26
    have hj : j < C.gates.length := by omega
    have hw : w = 26 + j := by omega
    rcases (gate_spec C hm j hj).1 with ha | ho
    · rw [hw, and_value C hb S j hj ha, and_value C hb T j hj ha]
      exact fun h i hi => ih i (by rw [hw]; exact hb j hj i hi) (h i hi)
    · rw [hw, or_value C hb S j hj ho, or_value C hb T j hj ho]
      rintro ⟨i, hi, ht⟩
      exact ⟨i, hi, ih i (by rw [hw]; exact hb j hj i hi) ht⟩

def AndFree (C : Circuit) (w : ℕ) : Prop :=
  26 ≤ w → (gateAt C (w - 26)).op ≠ .and ∧
    ∀ i, InCone 26 C i (w - 26) → (gateAt C i).op ≠ .and

lemma read_andFree (C : Circuit) (hb : ReadsBack 26 C) (j w : ℕ)
    (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hfree : ∀ i, InCone 26 C i j → (gateAt C i).op ≠ .and) : AndFree C w := by
  intro hn
  have hlt := hb j hj w hw
  exact ⟨hfree _ (cone_of_read C j w _ hj hw hn hlt (Or.inl rfl)),
    fun i hi => hfree i (cone_of_read C j w i hj hw hn hlt (Or.inr hi))⟩

lemma collect_witnesses (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (S : Finset (Fin 13 ⊕ Fin 13)) (ws : List ℕ)
    (h : ∀ w ∈ ws, ∃ T ⊆ S, T.card ≤ 1 ∧ value C T w = true) :
    ∃ T ⊆ S, T.card ≤ ws.length ∧ ∀ w ∈ ws, value C T w = true := by
  induction ws with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons w ws ih =>
    obtain ⟨U, hUS, hU, hu⟩ := h w (List.mem_cons_self ..)
    obtain ⟨V, hVS, hV, hv⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨U ∪ V, Finset.union_subset hUS hVS, ?_, ?_⟩
    · have hcard := Finset.card_union_le U V
      simp only [List.length_cons]
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact value_mono C hm hb Finset.subset_union_left _ hu
      · exact value_mono C hm hb Finset.subset_union_right _ (hv i hi)

lemma small_witness (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hnest : ¬ ∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 26 C i j)
    (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (k < 2 → AndFree C w) → value C S w = true →
      ∃ T ⊆ S, T.card ≤ k ∧ value C T w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k hk hfree htrue
    by_cases hin : w < 26
    · refine ⟨{inputVertex w hin}, Finset.singleton_subset_iff.mpr
        ((value_input C S w hin).mp htrue), by simpa using hk, ?_⟩
      exact (value_input C _ w hin).mpr (Finset.mem_singleton_self _)
    by_cases hout : 26 + C.gates.length ≤ w
    · simp [value_oob C S w hout] at htrue
    let j := w - 26
    have hj : j < C.gates.length := by omega
    have hw : w = 26 + j := by omega
    have hlt (i : ℕ) (hi : i ∈ (gateAt C j).inputs) : i < w := by
      rw [hw]
      exact hb j hj i hi
    rcases gate_spec C hm j hj with ⟨ha | ho, hlen⟩
    · have hk2 : 2 ≤ k := by
        by_contra! hk2
        exact ((hfree hk2) (by omega)).1 ha
      have hbelow (i : ℕ) (hi : InCone 26 C i j) : (gateAt C i).op ≠ .and :=
        fun hai => hnest ⟨i, j, hai, ha, hi⟩
      rw [hw, and_value C hb S j hj ha] at htrue
      obtain ⟨T, hTS, hT, ht⟩ := collect_witnesses C hm hb S (gateAt C j).inputs
        (fun i hi => ih i (hlt i hi) 1 (by decide)
          (fun _ => read_andFree C hb j i hj hi hbelow) (htrue i hi))
      exact ⟨T, hTS, hT.trans (hlen.trans hk2), by
        rw [hw, and_value C hb T j hj ha]
        exact ht⟩
    · rw [hw, or_value C hb S j hj ho] at htrue
      obtain ⟨i, hi, ht⟩ := htrue
      obtain ⟨T, hTS, hT, ht⟩ := ih i (hlt i hi) k hk
        (fun hk2 => read_andFree C hb j i hj hi ((hfree hk2) (by omega)).2) ht
      exact ⟨T, hTS, hT, by
        rw [hw, or_value C hb T j hj ho]
        exact ⟨i, hi, ht⟩⟩

end PEqualNP.Outside.AuxSmall7971

namespace PEqualNP.Outside.AuxReach7971

-- FRAGMENT fold    DEPENDS: (none)
-- Wire list as a fold over the gate list. C.wires x = W C.gates x (rfl), C.eval x = (W C.gates x).getD C.output false.
-- Exports:
--   def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
--   def W (gs : List Gate) (w : List Bool) := gs.foldl step w
--   wires_W C x : C.wires x = W C.gates x
--   eval_W C x : C.eval x = (W C.gates x).getD C.output false
--   circuitFun_W n C x : circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false
--   W_nil, W_cons : W (g :: gs) w = W gs (step w g), W_single : W [g] w = step w g
--   W_append : W (a ++ b) w = W b (W a w),  W_snoc : W (gs ++ [g]) w = step (W gs w) g
--   W_split j : W gs w = W (gs.drop j) (W (gs.take j) w)
--   step_len : (step w g).length = w.length + 1,  W_length : (W gs w).length = w.length + gs.length
--   getD_app_lt (i < l.length) : (l ++ l2).getD i false = l.getD i false
--   getD_app_len : (l ++ [v]).getD l.length false = v
--   getD_ge (l.length <= i) : l.getD i false = false
--   step_lt (i < w.length) : (step w g).getD i false = w.getD i false
--   step_last (k = w.length) : (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false)
--   W_prefix (i < w.length) : (W gs w).getD i false = w.getD i false
--   W_ge (w.length + gs.length <= i) : (W gs w).getD i false = false
--   W_snoc_getD : (W (gs ++ [g]) w).getD t false = if t = w.length + gs.length then (eval of g on W gs w) else (W gs w).getD t false
--   W_gate (j < gs.length) : (W gs w).getD (w.length + j) false
--        = gs[j].op.eval (gs[j].inputs.map fun i => if i < w.length + j then (W gs w).getD i false else false)
--   W_gate_pre (gs = pre ++ g :: post) : (W gs w).getD (w.length + pre.length) false = g.op.eval (g.inputs.map fun i => (W pre w).getD i false)
--   ofFn_getD (u < n) : (List.ofFn x).getD u false = x u
--   ofFn_getD_ge (n <= u) : (List.ofFn x).getD u false = false
--   split_gates (j < gs.length) : exists pre post, gs = pre ++ gs[j] :: post and pre.length = j
--   split2 (gs[j]? = some g) : exists pre post, pre.length = j, gs = pre ++ g :: post, and for all g2, gs.set j g2 = pre ++ g2 :: post
--   step_congr : same gate value on P gives same step
--   gateAt_eq (j < C.gates.length) : gateAt C j = C.gates[j],  gateAt_mem : gateAt C j in C.gates
--   gateAt_ge (C.gates.length <= j) : gateAt C j = (OR of nothing)
--   getElem?_gateAt : C.gates[j]? = some g -> gateAt C j = g and j < C.gates.length
--   eval_and_iff : GateOp.and.eval (l.map f) = true iff all i in l, f i = true
--   eval_or_iff : GateOp.or.eval (l.map f) = true iff exists i in l, f i = true
--   eval_and2 / eval_or2 : GateOp.and.eval [a, b] = (a and b) / GateOp.or.eval [a, b] = (a or b);  eval_or1 / eval_and1 : one operand copies it
-- Use: rewrite C.wires/eval/circuitFun into W, split the gate list at the changed gate with split2,
-- then compare W post (step P g1) with W post (step P g2) (W_prefix for wires below, W_gate for gate wires).

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl

-- FRAGMENT mono    DEPENDS: fold
-- Wire values val, gate-by-gate value equations, monotonicity of AND/OR circuits, Monotone2 / IsAO2 facts,
-- minimal true points.
-- Exports:
--   def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false     (val C x u = (W C.gates x).getD u false by rfl)
--   eval_eq_val : C.eval x = val C x C.output ;  circuitFun_val : circuitFun n C x = val C (List.ofFn x) C.output
--   val_input (hx : x.length = n) (hu : u < n) : val C x u = x.getD u false
--   val_ofFn (u : Fin n) : val C (List.ofFn x) u.val = x u ;  val_ofFn_lt (hu : u < n) : val C (List.ofFn x) u = x (u, hu)
--   val_ge (hx : x.length = n) (hu : n + C.gates.length <= u) : val C x u = false
--   val_gate (hx : x.length = n) (hj : j < C.gates.length) :
--       val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => if i < n + j then val C x i else false)
--   val_gate_rb : same, without the if, when every input i of gate j has i < n + j (ReadsBack)
--   val_or  (op = or)  : val C x (n + r) = true iff exists i in inputs, i < n + r and val C x i = true
--   val_and (op = and) : val C x (n + r) = true iff all i in inputs, i < n + r and val C x i = true
--   and_val (IsAO2, op = and) : val C x (n + j) = (val of input 0 && val of input 1)  (inputs.getD 0 0 / getD 1 0)
--   or_val  (IsAO2, op = or)  : val C x (n + j) = (val of input 0 || val of input 1)
--   def OpMono R : AND and OR are monotone for relation R on Bool ;  opMono_eq : OpMono Eq ;  opMono_imp : OpMono (a = true -> b = true)
--   andOrOnly_of_monotone2 : Monotone2 C -> AndOrOnly C ;  andOrOnly_of_isAO2 : IsAO2 n C -> AndOrOnly C
--   mono (AndOrOnly C) (x <= y pointwise) : for all w, val C (ofFn x) w = true -> val C (ofFn y) w = true
--   circuitFun_mono (AndOrOnly C) (x <= y) : circuitFun n C x = true -> circuitFun n C y = true
--   monotone2_len : Monotone2 C -> g in C.gates -> g.inputs.length <= 2 ;  isAO2_len : IsAO2 n C -> g in C.gates -> g.inputs.length = 2
--   isAO2_rb : IsAO2 n C -> j < C.gates.length -> i in (gateAt C j).inputs -> i < n + j
--   def tr y : Finset of true coordinates ;  tr_lt : z < y strictly -> (tr z).card < (tr y).card
--   exists_min F x (F x = true) : exists y <= x, F y = true and every z < y (z <= y, z ne y) has F z = false
-- Use: induction on the wire index w (Nat.strong_induction_on) with val_input / val_ge / val_gate to compare two runs.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

theorem opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

theorem opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

theorem val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

theorem val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

theorem andOrOnly_of_monotone2 {C : Circuit} (h : Monotone2 C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := by
  intro g hg
  have h1 := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact h1

theorem andOrOnly_of_isAO2 {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := h.1

theorem monotone2_len {C : Circuit} (h : Monotone2 C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length ≤ 2 := (h g hg).2

theorem isAO2_len {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length = 2 := h.2.2 g hg

theorem isAO2_rb {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) {i : ℕ} (hi : i ∈ (gateAt C j).inputs) : i < n + j :=
  h.2.1 j hj i hi

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

theorem circuitFun_mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (h : circuitFun n C x = true) : circuitFun n C y = true :=
  mono n C hAO x y hxy C.output h

theorem and_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) &&
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

theorem or_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) ||
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

def tr {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)

theorem tr_lt {n : ℕ} (z y : Fin n → Bool) (hzy : ∀ i, z i = true → y i = true) (hne : z ≠ y) :
    (tr z).card < (tr y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hzy i hi
  · intro heq
    apply hne
    funext i
    have h : i ∈ tr z ↔ i ∈ tr y := by rw [heq]
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem exists_min {n : ℕ} (F : (Fin n → Bool) → Bool) (x : Fin n → Bool) (hx : F x = true) :
    ∃ y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧ F y = true ∧
      ∀ z : Fin n → Bool, (∀ i, z i = true → y i = true) → z ≠ y → F z = false := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun y => F y = true ∧ ∀ i, y i = true → x i = true)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S (fun y => (tr y).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  refine ⟨y, hyS.2, hyS.1, ?_⟩
  intro z hzy hne
  cases hz : F z
  · rfl
  · exfalso
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, fun i hi => hyS.2 i (hzy i hi)⟩
    have h1 := hmin z hzS
    have h2 := tr_lt z y hzy hne
    omega

-- FRAGMENT orreach    DEPENDS: fold mono
-- OR closures (PEqualNP.CleanedNonEdge.orStep / orSets / OrReaches), PEqualNP.TopForm.orIn, and the
-- value facts: a true gate makes every wire OR-reaching it true.
-- Exports (CNE = PEqualNP.CleanedNonEdge, TF = PEqualNP.TopForm):
--   wireVal_eq_val : CNE.wireVal n C w x = val C (List.ofFn x) w   (rfl)
--   gateVal_eq_val : PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j)   (rfl)
--   readVal_eq : CNE.readVal n C a w x = if w < n + a then val C (List.ofFn x) w else false   (rfl)
--   orSets_len gs cs : (gs.foldl (CNE.orStep n) cs).length = cs.length + gs.length
--   orSets_length : (CNE.orSets n C).length = C.gates.length
--   orSets_char gs : i in (gs.foldl (orStep n) []).getD j [] iff j < gs.length and (i = j or
--       (gs.getD j (OR of nothing)).op = or and exists w in its inputs, n <= w, w < n + j, i in (fold).getD (w - n) [])
--   orSets_mem_iff (hk : k < C.gates.length) : x in (orSets n C).getD k [] iff x = k or
--       ((gateAt C k).op = or and exists w in (gateAt C k).inputs, n <= w and w < n + k and x in (orSets n C).getD (w - n) [])
--   orReaches_iff : CNE.OrReaches n C (n + k) g iff k < C.gates.length and (g = k or
--       ((gateAt C k).op = or and exists i in (gateAt C k).inputs, i < n + k and OrReaches n C i g))
--   orReaches_self (hj : j < C.gates.length) : OrReaches n C (n + j) j
--   orReaches_step (j an OR gate, i in its inputs, i < n + j, OrReaches n C i g) : OrReaches n C (n + j) g
--   orReaches_bound : OrReaches n C w g -> n + g <= w and w < n + C.gates.length
--   orReaches_trans : OrReaches n C w (k) -> OrReaches n C (n + k) g -> OrReaches n C w g
--   reach_up (hx : x.length = n) (val C x (n + j) = true) : for all b, OrReaches n C b j -> val C x b = true
--   reach_up_wire : CNE.wireVal n C (n + j) x = true -> OrReaches n C b j -> CNE.wireVal n C b x = true
--   orIn_mem_filter : membership in Finset.filter with an arbitrary decidability proof
--   mem_orIn : i in TF.orIn n C w iff (i = w or exists k < C.gates.length, OrReaches n C w k and
--       (gateAt C k).op = or and i in (gateAt C k).inputs)
--   orIn_self (i : Fin n) : i in TF.orIn n C i
--   orIn_up (j an OR gate, i in its inputs, i < n + j) : a in orIn n C i -> a in orIn n C (n + j)
--   orIn_reach : OrReaches n C b k -> a in orIn n C (n + k) -> a in orIn n C b
--   orIn_val (hx : x.length = n) : a in orIn n C b -> val C x a = true -> val C x b = true
-- Use: orReaches_iff to unfold one level, reach_up / orIn_val to push truth up OR chains.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem wireVal_eq_val (n : ℕ) (C : Circuit) (w : ℕ) (x : Fin n → Bool) :
    PEqualNP.CleanedNonEdge.wireVal n C w x = val C (List.ofFn x) w := rfl

theorem gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

theorem readVal_eq (n : ℕ) (C : Circuit) (a w : ℕ) (x : Fin n → Bool) :
    PEqualNP.CleanedNonEdge.readVal n C a w x =
      if w < n + a then val C (List.ofFn x) w else false := rfl

theorem orSets_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [PEqualNP.CleanedNonEdge.orStep]
    omega

theorem orSets_length (n : ℕ) (C : Circuit) :
    (PEqualNP.CleanedNonEdge.orSets n C).length = C.gates.length := by
  unfold PEqualNP.CleanedNonEdge.orSets
  rw [orSets_len]; simp

theorem orSets_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD j [] ↔
      j < gs.length ∧ (i = j ∨ ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
          i ∈ (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).length = gs.length := by
      rw [orSets_len]; simp
    have key : ∀ k, k < gs.length →
        (PEqualNP.CleanedNonEdge.orStep n (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD k [] =
          (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD k [] := by
      intro k hk
      simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, h3⟩
        refine ⟨by simp; omega, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · refine Or.inr ⟨hop, w, hw, h1, h2, ?_⟩
          rw [key (w - n) (by omega)]
          exact h3
      · rintro ⟨_, h3⟩
        refine ⟨h, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · rw [key (w - n) (by omega)] at h3
          exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      by_cases hop : g.op = GateOp.or
      · have e2 : (PEqualNP.CleanedNonEdge.orStep n
            (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD gs.length [] =
            gs.length :: (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
              (fun w => (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD (w - n) []) := by
          simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h3 | ⟨w, ⟨hw, h1, h2⟩, h3⟩)
          · exact ⟨by simp, Or.inl h3⟩
          · refine ⟨by simp, Or.inr ⟨hop, w, hw, h1, h2, ?_⟩⟩
            rw [key (w - n) (by omega)]
            exact h3
        · rintro ⟨_, h3 | ⟨_, w, hw, h1, h2, h3⟩⟩
          · exact Or.inl h3
          · rw [key (w - n) (by omega)] at h3
            exact Or.inr ⟨w, ⟨hw, h1, h2⟩, h3⟩
      · have e2 : (PEqualNP.CleanedNonEdge.orStep n
            (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD gs.length [] = [gs.length] := by
          simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_singleton]
        constructor
        · intro h3
          exact ⟨by simp, Or.inl h3⟩
        · rintro ⟨_, h3 | ⟨hop2, _⟩⟩
          · exact h3
          · exact (hop hop2).elim
    · have e0 : (PEqualNP.CleanedNonEdge.orStep n
          (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD j [] = [] := by
        simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

theorem orSets_mem_iff (n : ℕ) (C : Circuit) (k x : ℕ) (hk : k < C.gates.length) :
    x ∈ (PEqualNP.CleanedNonEdge.orSets n C).getD k [] ↔ x = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ w ∈ (gateAt C k).inputs, n ≤ w ∧ w < n + k ∧
        x ∈ (PEqualNP.CleanedNonEdge.orSets n C).getD (w - n) []) := by
  have h := orSets_char n C.gates x k
  unfold PEqualNP.CleanedNonEdge.orSets gateAt
  rw [h]
  constructor
  · rintro ⟨_, h3⟩; exact h3
  · intro h3; exact ⟨hk, h3⟩

theorem orReaches_iff (n : ℕ) (C : Circuit) (k g : ℕ) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + k) g ↔ k < C.gates.length ∧
      (g = k ∨ ((gateAt C k).op = GateOp.or ∧
        ∃ i ∈ (gateAt C k).inputs, i < n + k ∧ PEqualNP.CleanedNonEdge.OrReaches n C i g)) := by
  have h := orSets_char n C.gates g k
  unfold PEqualNP.CleanedNonEdge.OrReaches PEqualNP.CleanedNonEdge.orSets gateAt
  have e : n + k - n = k := by omega
  rw [e, h]
  constructor
  · rintro ⟨_, hk, h3⟩
    refine ⟨hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h2, h1, h3⟩
  · rintro ⟨hk, h3⟩
    refine ⟨by omega, hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h2, h1, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩

theorem orReaches_self (n : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + j) j :=
  (orReaches_iff n C j j).mpr ⟨hj, Or.inl rfl⟩

theorem orReaches_step (n : ℕ) (C : Circuit) (j i g : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) (hi : i ∈ (gateAt C j).inputs) (hlt : i < n + j)
    (h : PEqualNP.CleanedNonEdge.OrReaches n C i g) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + j) g :=
  (orReaches_iff n C j g).mpr ⟨hj, Or.inr ⟨hop, i, hi, hlt, h⟩⟩

theorem orReaches_bound (n : ℕ) (C : Circuit) (g : ℕ) :
    ∀ w : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C w g → n + g ≤ w ∧ w < n + C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hr
    have hnw : n ≤ w := hr.1
    obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k g).mp hr
    rcases h3 with h3 | ⟨_, i, _, hlt, hri⟩
    · omega
    · have := ih i hlt hri
      omega

theorem orReaches_trans (n : ℕ) (C : Circuit) (k g : ℕ) (hkg : PEqualNP.CleanedNonEdge.OrReaches n C (n + k) g) :
    ∀ w : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C w k → PEqualNP.CleanedNonEdge.OrReaches n C w g := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hr
    have hnw : n ≤ w := hr.1
    obtain ⟨m, rfl⟩ : ∃ m, w = n + m := ⟨w - n, by omega⟩
    obtain ⟨hm, h3⟩ := (orReaches_iff n C m k).mp hr
    rcases h3 with h3 | ⟨hop, i, hi, hlt, hri⟩
    · rw [← h3]; exact hkg
    · exact orReaches_step n C m i g hm hop hi hlt (ih i hlt hri)

theorem reach_up (n : ℕ) (C : Circuit) (x : List Bool) (hx : x.length = n) (j : ℕ)
    (hv : val C x (n + j) = true) :
    ∀ b : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C b j → val C x b = true := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hr
    have hnb : n ≤ b := hr.1
    obtain ⟨k, rfl⟩ : ∃ k, b = n + k := ⟨b - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k j).mp hr
    rcases h3 with h3 | ⟨hop, i, hi, hlt, hri⟩
    · rw [← h3]
      exact hv
    · exact (val_or hx hk hop).mpr ⟨i, hi, hlt, ih i hlt hri⟩


end PEqualNP.Outside.AuxReach7971

namespace Shared7971
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.HeptadCover PEqualNP.GenericRejection
open PEqualNP.Outside.AuxSmall7971
abbrev I := Fin 13
abbrev V := I ⊕ I
abbrev Board := incidences singerLines3
def generic (U : Finset V) : Prop :=
  IsFree Board U ∧ U.toRight.card ≤ 3 ∧
  (∀ l, (U.toLeft ∩ singerLines3 l).card ≤ 2) ∧
  ∀ p, (U.toRight.filter fun l => p ∈ singerLines3 l).card ≤ 2
def cross (C : Circuit) (a b : Nat) : Prop :=
  ∀ A B : Finset V, A.card ≤ 2 → B.card ≤ 2 → generic (A ∪ B) →
    (value C A a && value C B b) = false
def flat (C : Circuit) : Prop :=
  ¬ ∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ EdgeOwnership.InCone 26 C i j
def flag (e : I × I) : Finset V := {Sum.inl e.1, Sum.inr e.2}

theorem smallGeneric {T : Finset V} (hc : T.card ≤ 2) (hf : IsFree Board T) : generic T := by
  have hsum : T.toLeft.card + T.toRight.card = T.card := Finset.card_toLeft_add_card_toRight
  have hl : T.toLeft.card ≤ 2 := by omega
  have hr : T.toRight.card ≤ 2 := by omega
  exact ⟨hf, by omega, fun _ => (Finset.card_le_card Finset.inter_subset_left).trans hl,
    fun _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans hr⟩

theorem flag_card (e : I × I) : (flag e).card = 2 := by simp [flag]
theorem flag_sub (e : I × I) (U : Finset V) : flag e ⊆ U ↔ PairIn U e := by
  simp [flag, PairIn, Finset.insert_subset_iff]

theorem reachTrue {C : Circuit} {j w : Nat} (h : CleanedNonEdge.OrReaches 26 C w j)
    (S : Finset V) (hs : value C S (26+j) = true) : value C S w = true :=
  PEqualNP.Outside.AuxReach7971.reach_up 26 C _ (input_length S) j hs w h

theorem commonEdge {C : Circuit} {a b j : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hx : cross C a b)
    (ha : CleanedNonEdge.OrReaches 26 C a j) (hz : CleanedNonEdge.OrReaches 26 C b j)
    (S : Finset V) :
    value C S (26+j) = true ↔
    ∃ e ∈ Board, PairIn S e ∧ value C (flag e) (26+j) = true := by
  constructor
  · intro h
    obtain ⟨T, hTS, htwo, hT⟩ := small_witness C hm hb hn S (26+j) 2 (by decide)
      (fun h => (by omega : False).elim) h
    have hbad : ¬IsFree Board T := by
      intro hfree
      have hc := hx T T htwo htwo (by simpa using smallGeneric htwo hfree)
      rw [reachTrue ha T hT, reachTrue hz T hT] at hc
      contradiction
    unfold IsFree at hbad
    push_neg at hbad
    obtain ⟨e, he, hmem⟩ := hbad
    have hsub := (flag_sub e T).mpr hmem
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [flag_card]; exact htwo)
    exact ⟨e, he, (flag_sub _ _).mp (hsub.trans hTS), by simpa only [heq] using hT⟩
  · rintro ⟨e, _, he, hval⟩
    exact value_mono C hm hb ((flag_sub _ _).mpr he) _ hval
end Shared7971
namespace Shared7971
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.HeptadCover PEqualNP.GenericRejection
open PEqualNP.Outside.AuxSmall7971

theorem arm_union {C : Circuit} {j i : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hj : j < C.gates.length)
    (hand : (gateAt C j).op = .and) (hi : i ∈ (gateAt C j).inputs)
    (A B : Finset V) (ht : value C (A ∪ B) i = true) :
    value C A i = true ∨ value C B i = true := by
  have hfree := read_andFree C hb j i hj hi
    (fun k h hi => hn ⟨k,j,hi,hand,h⟩)
  obtain ⟨T, hsub, hc, hv⟩ := small_witness C hm hb hn (A ∪ B) i 1 (by decide)
    (fun _ => hfree) ht
  by_cases h : T ⊆ A
  · exact Or.inl (value_mono C hm hb h _ hv)
  · change ¬ (∀ ⦃t⦄, t ∈ T → t ∈ A) at h
    push_neg at h
    obtain ⟨t, htT, htA⟩ := h
    have htB := (Finset.mem_union.mp (hsub htT)).resolve_left htA
    have hTB : T ⊆ B := by
      intro u hu
      rw [Finset.card_le_one.mp hc u hu t htT]
      exact htB
    exact Or.inr (value_mono C hm hb hTB _ hv)

theorem triple {C : Circuit} {j : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hj : j < C.gates.length)
    (hand : (gateAt C j).op = .and) (A B D : Finset V)
    (hAB : value C (A ∪ B) (26+j) = true)
    (hBD : value C (B ∪ D) (26+j) = true)
    (hAD : value C (A ∪ D) (26+j) = true) :
    value C A (26+j) = true ∨ value C B (26+j) = true ∨ value C D (26+j) = true := by
  classical
  by_contra h
  simp only [not_or] at h
  have miss (U : Finset V) (hu : ¬value C U (26+j) = true) :
      ∃ w ∈ (gateAt C j).inputs, value C U w = false := by
    by_contra! allw
    exact hu ((and_value C hb U j hj hand).mpr (fun w hw => by simpa using allw w hw))
  obtain ⟨u,hu,hu0⟩ := miss A h.1
  obtain ⟨v,hv,hv0⟩ := miss B h.2.1
  obtain ⟨w,hw,hw0⟩ := miss D h.2.2
  have dif (X Y : Finset V) (s t : Nat) (hs : s ∈ (gateAt C j).inputs)
      (hxy : value C (X ∪ Y) (26+j) = true)
      (hx : value C X s = false) (hy : value C Y t = false) : s ≠ t := by
    rintro rfl
    have step := arm_union hm hb hn hj hand hs X Y ((and_value C hb _ j hj hand).mp hxy s hs)
    simp [hx,hy] at step
  have huv := dif _ _ _ _ hu hAB hu0 hv0
  have hvw := dif _ _ _ _ hv hBD hv0 hw0
  have huw := dif _ _ _ _ hu hAD hu0 hw0
  have sub : ({u,v,w} : Finset Nat) ⊆ (gateAt C j).inputs.toFinset := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have card := Finset.card_le_card sub
  have le2 := (List.toFinset_card_le (gateAt C j).inputs).trans (gate_spec C hm j hj).2
  simp [huv,hvw,huw] at card
  omega
end Shared7971

namespace PEqualNP.Outside.L_meta_17675.Panel
open PEqualNP.HeptadCover
abbrev I := Fin 13
abbrev V := I ⊕ I
abbrev E := I × I
def dyad (e : E) : Finset V := {Sum.inl e.1, Sum.inr e.2}
abbrev Clear (U : Finset V) := ∀ p ∈ U.toLeft, ∀ l ∈ U.toRight, p ∉ singerLines3 l
abbrev Good (U : Finset V) := Clear U ∧ U.toRight.card ≤ 3 ∧
  (∀ l : I, (U.toLeft ∩ singerLines3 l).card ≤ 2) ∧
   ∀ p : I, (U.toRight.filter (fun l => p ∈ singerLines3 l)).card ≤ 2
def overlaps (a b : E) : Prop := a.1 ∈ singerLines3 b.2 ∨ b.1 ∈ singerLines3 a.2
instance (a b : E) : Decidable (overlaps a b) := by unfold overlaps; infer_instance
def vs (x : V) : Fin 26 := x.elim (Fin.castAdd 13) (Fin.natAdd 13)
def panel : Fin 30 → E × E × E := ![((0,1), (1,2), (2,8)), ((0,3), (4,2), (10,4)), ((3,5), (9,7), (12,0)), ((4,10), (6,12), (11,6)), ((3,8), (8,1), (9,12)), ((5,3), (7,5), (10,4)), ((4,2), (7,1), (10,8)), ((0,6), (1,10), (10,12)), ((2,10), (6,4), (11,3)), ((0,5), (5,7), (8,3)), ((2,9), (5,10), (8,2)), ((0,1), (4,5), (11,4)), ((1,2), (2,11), (12,5)), ((0,3), (3,1), (7,0)), ((0,2), (5,8), (11,3)), ((0,3), (4,11), (6,8)), ((0,7), (3,8), (6,0)), ((1,2), (3,4), (8,0)), ((1,2), (6,1), (10,11)), ((1,7), (7,9), (12,0)), ((2,9), (10,2), (11,12)), ((0,1), (9,10), (11,12)), ((0,9), (9,11), (12,4)), ((3,4), (4,5), (5,11)), ((2,8), (8,1), (10,6)), ((4,5), (5,0), (8,2)), ((3,9), (7,3), (9,11)), ((5,6), (6,7), (8,4)), ((1,3), (4,7), (7,0)), ((0,3), (1,10), (2,0))]
def choose : Fin 26 → Fin 26 → Fin 30 := ![![0, 14, 15, 24, 12, 24, 0, 0, 18, 9, 12, 9, 6, 0, 9, 6, 0, 0, 6, 9, 0, 0, 0, 0, 9, 0], ![14, 1, 8, 3, 3, 7, 20, 10, 1, 8, 14, 27, 27, 0, 0, 1, 7, 8, 0, 1, 3, 7, 3, 10, 0, 3], ![15, 8, 2, 22, 2, 15, 16, 29, 8, 9, 5, 19, 2, 5, 0, 0, 5, 2, 2, 0, 8, 5, 8, 2, 9, 0], ![24, 3, 22, 3, 7, 4, 4, 21, 22, 23, 23, 11, 24, 0, 4, 0, 0, 4, 11, 7, 0, 7, 3, 4, 4, 3], ![12, 3, 2, 7, 2, 3, 20, 20, 10, 12, 25, 19, 25, 3, 0, 7, 0, 0, 2, 7, 3, 0, 3, 2, 10, 3], ![24, 7, 15, 4, 3, 3, 16, 4, 13, 21, 15, 28, 16, 3, 4, 0, 7, 0, 0, 7, 3, 7, 0, 4, 4, 3], ![0, 20, 16, 4, 20, 16, 0, 6, 22, 18, 17, 19, 0, 6, 4, 6, 0, 4, 0, 0, 0, 0, 0, 0, 4, 6], ![0, 10, 29, 21, 20, 4, 6, 0, 10, 21, 14, 13, 6, 6, 4, 6, 0, 0, 6, 0, 0, 0, 0, 4, 0, 6], ![18, 1, 8, 22, 10, 13, 22, 10, 1, 18, 1, 13, 17, 8, 13, 1, 10, 8, 0, 1, 0, 0, 8, 10, 1, 0], ![9, 8, 9, 23, 12, 21, 18, 21, 18, 1, 1, 5, 11, 0, 9, 1, 5, 8, 1, 0, 8, 0, 0, 12, 1, 5], ![12, 14, 5, 23, 25, 15, 17, 14, 1, 1, 1, 5, 17, 5, 0, 1, 5, 12, 1, 1, 0, 5, 0, 0, 1, 5], ![9, 27, 19, 11, 19, 28, 19, 13, 13, 5, 5, 2, 2, 5, 2, 0, 5, 2, 2, 9, 11, 0, 11, 0, 0, 5], ![6, 27, 2, 24, 25, 16, 0, 6, 17, 11, 17, 2, 0, 6, 2, 6, 0, 2, 2, 11, 0, 0, 0, 2, 0, 0], ![0, 0, 5, 0, 3, 3, 6, 6, 8, 0, 5, 5, 6, 3, 27, 6, 5, 24, 20, 25, 3, 5, 8, 10, 10, 6], ![9, 0, 0, 4, 0, 4, 4, 4, 13, 9, 0, 2, 2, 27, 2, 22, 9, 2, 21, 9, 14, 16, 13, 4, 4, 26], ![6, 1, 0, 0, 7, 0, 6, 6, 1, 1, 1, 0, 6, 6, 22, 1, 7, 18, 6, 1, 22, 19, 15, 19, 1, 28], ![0, 7, 5, 0, 0, 7, 0, 0, 10, 5, 5, 5, 0, 5, 9, 7, 0, 20, 20, 14, 21, 7, 0, 10, 9, 5], ![0, 8, 2, 4, 0, 0, 4, 0, 8, 8, 12, 2, 2, 24, 2, 18, 20, 2, 2, 17, 8, 12, 8, 12, 4, 18], ![6, 0, 2, 11, 2, 0, 0, 6, 0, 1, 1, 2, 2, 20, 21, 6, 20, 2, 1, 11, 11, 13, 13, 2, 1, 26], ![9, 1, 0, 7, 7, 7, 0, 0, 1, 0, 1, 9, 11, 25, 9, 1, 14, 17, 11, 1, 14, 7, 11, 17, 25, 23], ![0, 3, 8, 0, 3, 3, 0, 0, 0, 8, 0, 11, 0, 3, 14, 22, 21, 8, 11, 14, 0, 0, 15, 12, 15, 3], ![0, 7, 5, 7, 0, 7, 0, 0, 0, 0, 5, 0, 0, 5, 16, 19, 7, 12, 13, 7, 0, 0, 0, 19, 16, 18], ![0, 3, 8, 3, 3, 0, 0, 0, 8, 0, 0, 11, 0, 8, 13, 15, 0, 8, 13, 11, 15, 0, 0, 17, 16, 3], ![0, 10, 2, 4, 2, 4, 0, 4, 10, 12, 0, 0, 2, 10, 4, 19, 10, 12, 2, 17, 12, 19, 17, 2, 23, 26], ![9, 0, 9, 4, 10, 4, 4, 0, 1, 1, 1, 0, 0, 10, 4, 1, 9, 4, 1, 25, 15, 16, 16, 23, 1, 23], ![0, 3, 0, 3, 3, 3, 6, 6, 0, 5, 5, 5, 0, 6, 26, 28, 5, 18, 26, 23, 3, 18, 3, 26, 23, 3]]

abbrev Pass (u v : V) := let tr := panel (choose (vs u) (vs v))
  (Clear {u,v} → Good (dyad tr.1 ∪ {u,v}) ∧ Good (dyad tr.2.1 ∪ {u,v}) ∧ Good (dyad tr.2.2 ∪ {u,v}))
abbrev Linked (t : E × E × E) := overlaps t.1 t.2.1 ∧ overlaps t.2.1 t.2.2 ∧ overlaps t.1 t.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem linked : ∀ i, Linked (panel i) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inl : ∀ j : I, Pass (Sum.inl 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inr : ∀ j : I, Pass (Sum.inl 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inl : ∀ j : I, Pass (Sum.inl 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inr : ∀ j : I, Pass (Sum.inl 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inl : ∀ j : I, Pass (Sum.inl 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inr : ∀ j : I, Pass (Sum.inl 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inl : ∀ j : I, Pass (Sum.inl 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inr : ∀ j : I, Pass (Sum.inl 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inl : ∀ j : I, Pass (Sum.inl 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inr : ∀ j : I, Pass (Sum.inl 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inl : ∀ j : I, Pass (Sum.inl 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inr : ∀ j : I, Pass (Sum.inl 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inl : ∀ j : I, Pass (Sum.inl 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inr : ∀ j : I, Pass (Sum.inl 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inl : ∀ j : I, Pass (Sum.inl 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inr : ∀ j : I, Pass (Sum.inl 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inl : ∀ j : I, Pass (Sum.inl 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inr : ∀ j : I, Pass (Sum.inl 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inl : ∀ j : I, Pass (Sum.inl 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inr : ∀ j : I, Pass (Sum.inl 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inl : ∀ j : I, Pass (Sum.inl 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inr : ∀ j : I, Pass (Sum.inl 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inl : ∀ j : I, Pass (Sum.inl 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inr : ∀ j : I, Pass (Sum.inl 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inl : ∀ j : I, Pass (Sum.inl 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inr : ∀ j : I, Pass (Sum.inl 12) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inl : ∀ j : I, Pass (Sum.inr 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inr : ∀ j : I, Pass (Sum.inr 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inl : ∀ j : I, Pass (Sum.inr 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inr : ∀ j : I, Pass (Sum.inr 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inl : ∀ j : I, Pass (Sum.inr 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inr : ∀ j : I, Pass (Sum.inr 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inl : ∀ j : I, Pass (Sum.inr 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inr : ∀ j : I, Pass (Sum.inr 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inl : ∀ j : I, Pass (Sum.inr 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inr : ∀ j : I, Pass (Sum.inr 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inl : ∀ j : I, Pass (Sum.inr 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inr : ∀ j : I, Pass (Sum.inr 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inl : ∀ j : I, Pass (Sum.inr 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inr : ∀ j : I, Pass (Sum.inr 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inl : ∀ j : I, Pass (Sum.inr 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inr : ∀ j : I, Pass (Sum.inr 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inl : ∀ j : I, Pass (Sum.inr 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inr : ∀ j : I, Pass (Sum.inr 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inl : ∀ j : I, Pass (Sum.inr 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inr : ∀ j : I, Pass (Sum.inr 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inl : ∀ j : I, Pass (Sum.inr 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inr : ∀ j : I, Pass (Sum.inr 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inl : ∀ j : I, Pass (Sum.inr 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inr : ∀ j : I, Pass (Sum.inr 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inl : ∀ j : I, Pass (Sum.inr 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inr : ∀ j : I, Pass (Sum.inr 12) (Sum.inr j) := by decide +kernel
theorem all_inl_inl : ∀ i j : I, Pass (Sum.inl i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inl
  · exact row_inl_1_inl
  · exact row_inl_2_inl
  · exact row_inl_3_inl
  · exact row_inl_4_inl
  · exact row_inl_5_inl
  · exact row_inl_6_inl
  · exact row_inl_7_inl
  · exact row_inl_8_inl
  · exact row_inl_9_inl
  · exact row_inl_10_inl
  · exact row_inl_11_inl
  · exact row_inl_12_inl
theorem all_inl_inr : ∀ i j : I, Pass (Sum.inl i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inr
  · exact row_inl_1_inr
  · exact row_inl_2_inr
  · exact row_inl_3_inr
  · exact row_inl_4_inr
  · exact row_inl_5_inr
  · exact row_inl_6_inr
  · exact row_inl_7_inr
  · exact row_inl_8_inr
  · exact row_inl_9_inr
  · exact row_inl_10_inr
  · exact row_inl_11_inr
  · exact row_inl_12_inr
theorem all_inr_inl : ∀ i j : I, Pass (Sum.inr i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inl
  · exact row_inr_1_inl
  · exact row_inr_2_inl
  · exact row_inr_3_inl
  · exact row_inr_4_inl
  · exact row_inr_5_inl
  · exact row_inr_6_inl
  · exact row_inr_7_inl
  · exact row_inr_8_inl
  · exact row_inr_9_inl
  · exact row_inr_10_inl
  · exact row_inr_11_inl
  · exact row_inr_12_inl
theorem all_inr_inr : ∀ i j : I, Pass (Sum.inr i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inr
  · exact row_inr_1_inr
  · exact row_inr_2_inr
  · exact row_inr_3_inr
  · exact row_inr_4_inr
  · exact row_inr_5_inr
  · exact row_inr_6_inr
  · exact row_inr_7_inr
  · exact row_inr_8_inr
  · exact row_inr_9_inr
  · exact row_inr_10_inr
  · exact row_inr_11_inr
  · exact row_inr_12_inr

theorem allPass : ∀ u v : V, Pass u v := by
  rintro (u|u) (v|v)
  · exact all_inl_inl u v
  · exact all_inl_inr u v
  · exact all_inr_inl u v
  · exact all_inr_inr u v
end PEqualNP.Outside.L_meta_17675.Panel
namespace PEqualNP.Outside.L_meta_17675.Physical
open PEqualNP PEqualNP.HeptadCover PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Shared7971 PEqualNP.Outside.AuxSmall7971

theorem clear_iff (S : Finset V) : PEqualNP.Outside.L_meta_17675.Panel.Clear S ↔ IsFree Board S := by
  constructor
  · intro clear e he both
    exact clear e.1 (by simpa using both.1) e.2 (by simpa using both.2) (by simpa [Board,incidences] using he)
  · intro free p hp l hl inc
    apply free (p,l) (by simpa [Board,incidences] using inc)
    exact ⟨by simpa using hp,by simpa using hl⟩

theorem good_generic {S : Finset V} (h : PEqualNP.Outside.L_meta_17675.Panel.Good S) : generic S :=
  ⟨(clear_iff S).1 h.1,h.2⟩

def hits (C : Circuit) (w : Nat) := ∀ e ∈ Board, value C (flag e) w = true
theorem twoHit {C : Circuit} {w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hw : hits C w) {e f : PEqualNP.Outside.L_meta_17675.Panel.E} (h : PEqualNP.Outside.L_meta_17675.Panel.overlaps e f) :
    value C (PEqualNP.Outside.L_meta_17675.Panel.dyad e ∪ PEqualNP.Outside.L_meta_17675.Panel.dyad f) w = true := by
  have step (x y : PEqualNP.Outside.L_meta_17675.Panel.E) (hi : x.1 ∈ singerLines3 y.2) :
      value C (PEqualNP.Outside.L_meta_17675.Panel.dyad x ∪ PEqualNP.Outside.L_meta_17675.Panel.dyad y) w = true := by
    apply value_mono C hm hb (S := flag (x.1,y.2))
    · apply (flag_sub _ _).2
      constructor
      · exact Finset.mem_union_left _ (by simp [PEqualNP.Outside.L_meta_17675.Panel.dyad])
      · exact Finset.mem_union_right _ (by simp [PEqualNP.Outside.L_meta_17675.Panel.dyad])
    · exact hw _ (by simpa [Board,incidences] using hi)
  rcases h with h|h
  · exact step e f h
  · simpa only [Finset.union_comm] using step f e h

theorem pairPrivate {C : Circuit} {w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hp : ∃ T : Finset V, T.card ≤ 2 ∧ generic T ∧ value C T w = true) :
    ∃ u v : V, PEqualNP.Outside.L_meta_17675.Panel.Clear {u,v} ∧ value C {u,v} w = true := by
  obtain ⟨T,ht,hg,hv⟩ := hp
  by_cases h0 : T.card = 0
  · have eq := Finset.card_eq_zero.mp h0
    subst T
    refine ⟨Sum.inl 0,Sum.inl 0,?_,value_mono C hm hb (Finset.empty_subset _) w hv⟩
    simp [PEqualNP.Outside.L_meta_17675.Panel.Clear]
  by_cases h1 : T.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a,a,?_,?_⟩
    · simpa using (clear_iff _).2 hg.1
    · simpa using hv
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
  exact ⟨a,b,(clear_iff _).2 hg.1,hv⟩

theorem andTapImpossible {C : Circuit} {j w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hn : flat C) (hj : j < C.gates.length) (hand : (gateAt C j).op = .and)
    (pos : hits C (26+j)) (hx : cross C (26+j) w)
    (priv : ∃ T : Finset V, T.card ≤ 2 ∧ generic T ∧ value C T w = true) : False := by
  obtain ⟨u,v,hfree,htrue⟩ := pairPrivate hm hb priv
  let i := PEqualNP.Outside.L_meta_17675.Panel.choose (PEqualNP.Outside.L_meta_17675.Panel.vs u) (PEqualNP.Outside.L_meta_17675.Panel.vs v)
  let tr := PEqualNP.Outside.L_meta_17675.Panel.panel i
  have good := PEqualNP.Outside.L_meta_17675.Panel.allPass u v hfree
  have edges := PEqualNP.Outside.L_meta_17675.Panel.linked i
  have hab := twoHit hm hb pos edges.1
  have hbd := twoHit hm hb pos edges.2.1
  have had := twoHit hm hb pos edges.2.2
  have clash (e : PEqualNP.Outside.L_meta_17675.Panel.E) (ok : PEqualNP.Outside.L_meta_17675.Panel.Good (PEqualNP.Outside.L_meta_17675.Panel.dyad e ∪ {u,v}))
      (hit : value C (PEqualNP.Outside.L_meta_17675.Panel.dyad e) (26+j) = true) : False := by
    have h := hx (PEqualNP.Outside.L_meta_17675.Panel.dyad e) {u,v} (flag_card e).le Finset.card_le_two (good_generic ok)
    simp [hit,htrue] at h
  rcases triple hm hb hn hj hand _ _ _ hab hbd had with ha|hd|he
  · exact clash _ good.1 ha
  · exact clash _ good.2.1 hd
  · exact clash _ good.2.2 he

end PEqualNP.Outside.L_meta_17675.Physical

namespace PEqualNP.Outside.L_meta_17675.HoleBank
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.HeptadCover PEqualNP.GenericRejection PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge
open PEqualNP.Outside.AuxSmall7971 PEqualNP.Outside.AuxReach7971 Shared7971
theorem cleanSupport (Q : Finset (Fin 13)) : IsFree Board (supp singerLines3 Q) := by
  intro e ee inside
  have ep : e.1∈Q := by simpa [PairIn,supp] using inside.1
  have el : e.2∈missLines singerLines3 Q := by simpa [PairIn,supp] using inside.2
  have d := (Finset.mem_filter.mp el).2
  exact Finset.disjoint_left.mp d (by simpa [Board,incidences] using ee) ep
theorem commonOff {C : Circuit} {a b j : Nat} (hm : Monotone2 C) (rb : ReadsBack 26 C) (fl : flat C)
    (sep : cross C a b) (ra : OrReaches 26 C a j) (rb' : OrReaches 26 C b j)
    (T : Finset V) (free : IsFree Board T) : value C T (26+j)=false := by
  cases ht : value C T (26+j) with
  | false => rfl
  | true =>
    obtain ⟨e,he,inside,_⟩ := (commonEdge hm rb fl sep ra rb' T).mp ht
    exact (free e he inside).elim
theorem tailsFour {C : Circuit} {a b j : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C) (fl : flat C)
    (sep : cross C a b) (ra : OrReaches 26 C a j) (rb : OrReaches 26 C b j)
    (priv : ∀ w ∈ [a,b], ∃ S : Finset V, S.card≤2 ∧ generic S ∧ value C S w=true) :
    (pa : Physical.hits C a) (pb : Physical.hits C b)
    (lastAnd : (gateAt C (C.size-1)).op = .and) : j+4 ≤ C.size := by
  obtain ⟨A,ac,ag,ah⟩ := priv a (by simp)
  obtain ⟨B,bc,bg,bh⟩ := priv b (by simp)
  have aoff := commonOff hm hb fl sep ra rb A ag.1
  have boff := commonOff hm hb fl sep ra rb B bg.1
  have na : 26+j≠a := by intro eq; rw [eq,ah] at aoff;contradiction
  have nb : 26+j≠b := by intro eq; rw [eq,bh] at boff;contradiction
  have ab : a≠b := by
    rintro rfl
    have bad := sep A A ac ac (by simpa using ag)
    simp [ah] at bad
  obtain ⟨a1,a2⟩ := orReaches_bound 26 C j a ra
  obtain ⟨b1,b2⟩ := orReaches_bound 26 C j b rb
  have lt : C.size-1 < C.gates.length := by change C.gates.length-1 < C.gates.length;omega
  have aLast : a≠26+(C.size-1) := by
    rintro rfl
    exact Physical.andTapImpossible hm hb fl lt lastAnd pa sep ⟨B,bc,bg,bh⟩
  have bLast : b≠26+(C.size-1) := by
    rintro rfl
    have rev : cross C (26+(C.size-1)) a := by
      intro S T sc tc good
      simpa only [Bool.and_comm] using sep T S tc sc ((Finset.union_comm S T) ▸ good)
    exact Physical.andTapImpossible hm hb fl lt lastAnd pb rev ⟨A,ac,ag,ah⟩
  change j+4 ≤ C.gates.length
  change a≠26+(C.gates.length-1) at aLast
  change b≠26+(C.gates.length-1) at bLast
  omega
theorem jointFour {C : Circuit} {a b j : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C) (fl : flat C)
    (sep : cross C a b) (ra : OrReaches 26 C a j) (rb : OrReaches 26 C b j)
    (priv : ∀ w ∈ [a,b], ∃ S : Finset V, S.card≤2 ∧ generic S ∧ value C S w=true)
    (pa : Physical.hits C a) (pb : Physical.hits C b)
    (lastAnd : (gateAt C (C.size-1)).op = .and)
    (p x y z : Fin 13) (np : x-p ≠ 0 ∨ y-p ≠ 0 ∨ z-p ≠ 0)
    (nl : x-p ≠ 1 ∨ y-p ≠ 3 ∨ z-p ≠ 9)
    (cov : ∀ i l : Fin 13, i∈singerLines3 l → (i,l)∉Holes.holes p x y z → value C (flag (i,l)) (26+j)=true) :
    63 ≤ C.size := by
  let Vertex := Fin 13 ⊕ Fin 13
  let wire (C : Circuit) (w : ℕ) (T : Finset Vertex) :=
    (C.wires (incidenceInput T.toLeft T.toRight)).getD w false
  have gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.size) : gateAt C j = C.gates[j] := by
    exact List.getD_eq_getElem _ _ hj
  have stepKeep {A B : Type} (append : List A → B → List A)
      (step : ∀ l g, ∃ tail, append l g = l ++ tail) (gs : List B) (p : List A) :
      ∃ tail, gs.foldl append p = p ++ tail := by
    induction gs generalizing p with
    | nil => exact ⟨[],by simp⟩
    | cons g gs ih =>
      obtain ⟨a,ha⟩ := step p g
      obtain ⟨b,hb⟩ := ih (append p g)
      refine ⟨a++b,?_⟩
      rw [List.foldl_cons,hb,ha,List.append_assoc]
  let step (p : List Bool) (g : Gate) := p ++ [g.op.eval (g.inputs.map fun i => p.getD i false)]
  have wireFold (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl
  have foldLength (gs : List Gate) (p : List Bool) : (gs.foldl step p).length = p.length + gs.length := by
    induction gs generalizing p with
    | nil => simp
    | cons g gs ih =>
      simp only [List.foldl_cons,ih,step,List.length_append,List.length_cons,List.length_nil]
      omega
  have inputLength (T : Finset Vertex) : (incidenceInput T.toLeft T.toRight).length = 26 := by
    change ((List.ofFn fun p : Fin 13 => decide (p ∈ T.toLeft)) ++
      (List.ofFn fun l : Fin 13 => decide (l ∈ T.toRight))).length = 26
    rw [List.length_append,List.length_ofFn,List.length_ofFn]
  let takeCircuit (C : Circuit) (k : ℕ) : Circuit := ⟨C.gates.take k,26+j⟩
  have gate_prefix (C : Circuit) (k j : ℕ) (hj : j < (takeCircuit C k).size) :
      gateAt (takeCircuit C k) j = gateAt C j := by
    have original : j < C.gates.length := by
      have h := List.length_take_le (l := C.gates) (i := k)
      change j < (C.gates.take k).length at hj
      rw [List.length_take] at hj
      omega
    rw [gateAt_eq _ _ hj,gateAt_eq _ _ original]
    exact List.getElem_take
  have cone_length (C : Circuit) : (cones 26 C).length = C.size := by
    change (C.gates.foldl (coneStep 26) []).length = C.gates.length
    have inductionStep (gs : List Gate) (p : List (List ℕ)) :
        (gs.foldl (coneStep 26) p).length = p.length + gs.length := by
      induction gs generalizing p with
      | nil => simp
      | cons g gs ih =>
        rw [List.foldl_cons,ih]
        change (p ++ [_]).length + gs.length = p.length + (g::gs).length
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
    rw [inductionStep]
    simp
  have prefix_cone (C : Circuit) (k i j : ℕ) (hj : j < (takeCircuit C k).size) :
      InCone 26 (takeCircuit C k) i j ↔ InCone 26 C i j := by
    have factor : cones 26 C = (C.gates.drop k).foldl (coneStep 26) (cones 26 (takeCircuit C k)) := by
      unfold cones takeCircuit
      rw [← List.foldl_append,List.take_append_drop]
    obtain ⟨extra,he⟩ := stepKeep (coneStep 26) (fun p g => ⟨_,rfl⟩) (C.gates.drop k) (cones 26 (takeCircuit C k))
    unfold InCone
    rw [factor,he,List.getD_append _ _ _ _ (by simpa [cone_length] using hj)]
  have prefix_wire (C : Circuit) (k w : ℕ) (T : Finset Vertex) (hw : w < 26+k)
      (hk : k ≤ C.size) : wire (takeCircuit C k) w T = wire C w T := by
    let x := incidenceInput T.toLeft T.toRight
    change ((takeCircuit C k).wires x).getD w false = (C.wires x).getD w false
    rw [wireFold,wireFold]
    change ((C.gates.take k).foldl step x).getD w false = (C.gates.foldl step x).getD w false
    obtain ⟨extra,he⟩ := stepKeep step (fun p g => ⟨_,rfl⟩)
      (C.gates.drop k) ((C.gates.take k).foldl step x)
    have same : C.gates.foldl step x = ((C.gates.take k).foldl step x) ++ extra := by
      rw [← he,← List.foldl_append,List.take_append_drop]
    have hk' : k ≤ C.gates.length := hk
    rw [same,List.getD_append _ _ _ _ (by
      rw [foldLength,List.length_take,Nat.min_eq_left hk']
      change w < (incidenceInput T.toLeft T.toRight).length + k
      rw [inputLength]
      exact hw)]

  have budget := tailsFour hm hb fl sep ra rb priv pa pb lastAnd
  let D := takeCircuit C (j+1)
  have pref : j+1≤C.gates.length := by change j+4 ≤ C.gates.length at budget;omega
  have sizeD : D.size=j+1 := by change (C.gates.take (j+1)).length = j+1; rw [List.length_take,Nat.min_eq_left pref]
  have same (T : Finset V) : D.eval (incidenceInput T.toLeft T.toRight)=value C T (26+j) :=
    prefix_wire C (j+1) (26+j) T (by omega) pref
  have floor : 60 ≤ D.size := by
    apply Holes.four p x y z np nl D
    · exact fun g hg => hm g (List.mem_of_mem_take hg)
    · intro k hk w hw
      rw [gate_prefix C (j+1) k hk] at hw
      have kk : k<D.size := hk
      exact hb k (by omega) w hw
    · intro p l pl inc
      have eq : incidenceInput (flag (p,l)).toLeft (flag (p,l)).toRight = incidenceInput {p} {l} := by simp [flag,incidenceInput]
      rw [←eq,same];exact cov p l pl inc
    · intro Q _
      have eq : incidenceInput (supp singerLines3 Q).toLeft (supp singerLines3 Q).toRight =
        incidenceInput Q (missLines singerLines3 Q) := by simp [supp]
      rw [←eq,same];exact commonOff hm hb fl sep ra rb _ (cleanSupport Q)
    · rintro ⟨u,v,hu,hv,reach⟩
      have inside (t : ℕ) (hop : (gateAt D t).op = .and) : t < D.size := by
        by_contra! outside
        change (D.gates.getD t ⟨.or,[]⟩).op = .and at hop
        rw [List.getD_eq_default _ _ outside] at hop
        cases hop
      have hu' := inside u hu
      have hv' := inside v hv
      exact fl ⟨u,v,gate_prefix C (j+1) u hu' ▸ hu,gate_prefix C (j+1) v hv' ▸ hv,
        (prefix_cone C (j+1) u v hv').mp reach⟩
  omega
end PEqualNP.Outside.L_meta_17675.HoleBank
