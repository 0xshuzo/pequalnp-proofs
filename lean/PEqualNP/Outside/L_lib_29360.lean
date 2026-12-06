import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_29360_aux


lemma walk_of_color (M : List (List ℕ)) (col : ℕ → Bool)
    (ha : col 5 = true) (hb : col 9 = false)
    (hc : ∀ v : ℕ, v < 20 → ∃ w ∈ M.getD v [], w < 20 ∧ col w = col v) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have advance : ∀ u : Fin 20, ∃ v : Fin 20,
      v.val ∈ M.getD u.val [] ∧ col v.val = col u.val := by
    intro u
    obtain ⟨v,hv,lt,e⟩ := hc u.val u.isLt
    exact ⟨⟨v,lt⟩,hv,e⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice advance
  let route (u : Fin 20) (i : ℕ) : Fin 20 := Nat.rec u (fun _ v => s v) i
  have same (u : Fin 20) (i : ℕ) : col (route u i).val = col u.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (route u i)).2.trans ih
  refine ⟨fun i => (route 5 i).val, fun i => (route 9 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hs (route 5 i)).1, (hs (route 9 i)).1⟩
  · intro i j e
    have h : col 5 = col 9 := (same 5 i).symm.trans ((congrArg col e).trans (same 9 j))
    exact (by decide : true ≠ false) (ha.symm.trans (h.trans hb))


def Base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 8],
  [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7],
  [9, 10], [0, 10, 19], [0, 10]]

def Good (f : ℕ → ℕ) (p : ℕ) :=
  p.testBit 5 = true ∧ p.testBit 9 = false ∧
    ∀ v : Fin 20, (∃ u ∈ Base.getD v.val [], u < 20 ∧ p.testBit u = p.testBit v.val) ∨
      p.testBit (f v.val) = p.testBit v.val

lemma completed (M : List (List ℕ))
    (hm : ∀ v : ℕ, v < 20 → (∀ w ∈ Base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hsolve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 20 → f v < 20 ∧ f v ≠ v ∧
      ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have extra : ∀ v : ℕ, ∃ w : ℕ, v < 20 → w ∈ M.getD v [] ∧
      ((Base.getD v []).length < 3 → w ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → w = (Base.getD v []).getD 2 0) := by
    intro v
    by_cases hv : v < 20
    · by_cases short : (Base.getD v []).length < 3
      · have lt : (Base.getD v []).toFinset.card < (M.getD v []).toFinset.card :=
          lt_of_le_of_lt (List.toFinset_card_le _) (lt_of_lt_of_le short (hm v hv).2.2)
        obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
        exact ⟨w,fun _ => ⟨List.mem_toFinset.mp hw,fun _ e => hn (List.mem_toFinset.mpr e),
          fun h => (Nat.not_le_of_lt short h).elim⟩⟩
      · have third : 2 < (Base.getD v []).length := Nat.le_of_not_lt short
        refine ⟨(Base.getD v []).getD 2 0,fun _ => ⟨(hm v hv).1 _ ?_,
          fun h => (short h).elim,fun _ => rfl⟩⟩
        rw [List.getD_eq_getElem?_getD (l := Base.getD v []),List.getElem?_eq_getElem third]
        exact List.getElem_mem third
    · exact ⟨0,fun e => (hv e).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice extra
  have valid (v : ℕ) (hv : v < 20) : f v < 20 ∧ f v ≠ v ∧
      ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0) := by
    obtain ⟨lt,ne⟩ := (hm v hv).2.1 _ (hf v hv).1
    exact ⟨lt,ne,(hf v hv).2⟩
  obtain ⟨p,ha,hb,hp⟩ := hsolve f valid
  apply walk_of_color M p.testBit ha hb
  intro v hv
  rcases hp ⟨v,hv⟩ with ⟨u,hu,lt,e⟩ | e
  · exact ⟨u,(hm v hv).1 u hu,lt,e⟩
  · exact ⟨f v,(hf v hv).1,(valid v hv).1,e⟩


def Dom (f : ℕ → ℕ) (v d : ℕ) := f v < 20 ∧ d.testBit (f v) = true

def Same (f : ℕ → ℕ) (p : ℕ) (L : List ℕ) :=
  ∀ v ∈ L, p.testBit (f v) = p.testBit v

lemma nilS {f : ℕ → ℕ} {p : ℕ} : Same f p [] := by simp [Same]

lemma pushS {f : ℕ → ℕ} {p v d : ℕ} {L : List ℕ} (h : Dom f v d)
    (ok : ∀ z : Fin 20, d.testBit z.val = true → p.testBit z.val = p.testBit v)
    (t : Same f p L) : Same f p (v::L) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact ok ⟨_,h.1⟩ h.2
  · exact t _ he

lemma restrictD {f : ℕ → ℕ} (none : ¬ ∃ p, Good f p)
    (p : ℕ) {v d e : ℕ} {L : List ℕ} (h : Dom f v d) (t : Same f p L)
    (check : p.testBit 5 = true ∧ p.testBit 9 = false ∧ ∀ i : Fin 20,
      (∃ u ∈ Base.getD i.val [], u < 20 ∧ p.testBit u = p.testBit i.val) ∨ i.val = v ∨ i.val ∈ L)
    (cut : ∀ z : Fin 20, d.testBit z.val = true → p.testBit z.val ≠ p.testBit v → e.testBit z.val = true) :
    Dom f v e := by
  refine ⟨h.1,cut ⟨_,h.1⟩ h.2 ?_⟩
  intro eq
  apply none
  refine ⟨p,check.1,check.2.1,?_⟩
  intro i
  rcases check.2.2 i with u|r|r
  · exact Or.inl u
  · right; rw [r]; exact eq
  · exact Or.inr (t _ r)

lemma learnD {f : ℕ → ℕ} {v d e : ℕ} (c : ℕ) (h : Dom f v d)
    (spl : ∀ z : Fin 20, d.testBit z.val = true → c.testBit z.val = true ∨ e.testBit z.val = true)
    (bad : Dom f v c → False) : Dom f v e := by
  exact ⟨h.1,(spl ⟨_,h.1⟩ h.2).resolve_left (fun q => bad ⟨h.1,q⟩)⟩

lemma noneD {f : ℕ → ℕ} {v : ℕ} (h : Dom f v 0) : False := by
  simpa using h.2

lemma startD {f : ℕ → ℕ} (V : ∀ v : ℕ, v < 20 → f v < 20 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0))
    {v d : ℕ} (hv : v < 20)
    (h : ∀ z : Fin 20, z.val ≠ v → ((Base.getD v []).length < 3 → z.val ∉ Base.getD v []) → (3 ≤ (Base.getD v []).length → z.val = (Base.getD v []).getD 2 0) → d.testBit z.val = true) : Dom f v d :=
  ⟨(V v hv).1,h ⟨_,(V v hv).1⟩ (V v hv).2.1 (V v hv).2.2.1 (V v hv).2.2.2⟩

set_option maxHeartbeats 20000000 in
lemma solve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 20 → f v < 20 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p := by
  intro f V
  by_contra bad
  have h1 : Dom f 0 1042430 := startD V (by decide) (by decide +kernel)
  have h2 : Dom f 1 1040377 := startD V (by decide) (by decide +kernel)
  have h3 : Dom f 2 1032179 := startD V (by decide) (by decide +kernel)
  have h4 : Dom f 3 1015783 := startD V (by decide) (by decide +kernel)
  have h5 : Dom f 4 1048463 := startD V (by decide) (by decide +kernel)
  have h6 : Dom f 5 982943 := startD V (by decide) (by decide +kernel)
  have h7 : Dom f 6 1048127 := startD V (by decide) (by decide +kernel)
  have h8 : Dom f 7 1047679 := startD V (by decide) (by decide +kernel)
  have h9 : Dom f 8 916735 := startD V (by decide) (by decide +kernel)
  have h10 : Dom f 9 261631 := startD V (by decide) (by decide +kernel)
  have h11 : Dom f 10 1047548 := startD V (by decide) (by decide +kernel)
  have h12 : Dom f 11 4096 := startD V (by decide) (by decide +kernel)
  have h13 : Dom f 12 1044473 := startD V (by decide) (by decide +kernel)
  have h14 : Dom f 13 1040371 := startD V (by decide) (by decide +kernel)
  have h15 : Dom f 14 1032167 := startD V (by decide) (by decide +kernel)
  have h16 : Dom f 15 1015759 := startD V (by decide) (by decide +kernel)
  have h17 : Dom f 16 982847 := startD V (by decide) (by decide +kernel)
  have h18 : Dom f 17 915967 := startD V (by decide) (by decide +kernel)
  have h19 : Dom f 18 524288 := startD V (by decide) (by decide +kernel)
  have h20 : Dom f 19 523262 := startD V (by decide) (by decide +kernel)
  have h21 : Dom f 6 504874 := restrictD bad 505258 h7 nilS (by decide +kernel) (by decide +kernel)
  have h22 : Dom f 7 546901 := restrictD bad 500906 h8 nilS (by decide +kernel) (by decide +kernel)
  have h23 : Dom f 7 22613 := restrictD bad 631978 h22 nilS (by decide +kernel) (by decide +kernel)
  have h24 : Dom f 7 20565 := restrictD bad 109738 h23 nilS (by decide +kernel) (by decide +kernel)
  have h25 : Dom f 4 701706 := restrictD bad 701802 h5 nilS (by decide +kernel) (by decide +kernel)
  have h26 : Dom f 7 16469 := restrictD bad 110762 h24 nilS (by decide +kernel) (by decide +kernel)
  have h27 : Dom f 6 238634 := restrictD bad 241066 h21 nilS (by decide +kernel) (by decide +kernel)
  have h28 : Dom f 4 173066 := restrictD bad 502890 h25 (pushS h27 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h29 : Dom f 6 173066 := restrictD bad 65632 h27 (pushS h28 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h30 : Dom f 1 119033 := restrictD bad 127229 h2 (pushS h26 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h31 : Dom f 13 643313 := restrictD bad 643325 h14 (pushS h26 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h32 : Dom f 8 850975 := restrictD bad 66016 h9 (pushS h28 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h33 : Dom f 14 238690 := restrictD bad 238714 h15 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h34 : Dom f 13 114929 := restrictD bad 379133 h31 (pushS h26 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h35 : Dom f 15 348357 := restrictD bad 348405 h16 (pushS h26 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h36 : Dom f 1 114937 := restrictD bad 387325 h30 (pushS h26 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h37 : Dom f 7 16405 := restrictD bad 65760 h26 (pushS h28 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h38 : Dom f 10 653500 := restrictD bad 653503 h11 (pushS h37 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h39 : Dom f 10 129212 := restrictD bad 391423 h38 (pushS h37 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h40 : Dom f 15 82117 := restrictD bad 608501 h35 (pushS h37 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h41 : Dom f 15 82053 := restrictD bad 88245 h40 (pushS h37 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h42 : Dom f 13 114817 := restrictD bad 664946 h34 (pushS h41 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h43 : Dom f 3 346277 := restrictD bad 379061 h4 (pushS h37 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h44 : Dom f 14 140386 := restrictD bad 669050 h33 (pushS h41 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h45 : Dom f 13 82049 := by
    apply learnD 32768 h42 (by decide +kernel)
    intro h46
    have h47 : Dom f 3 65568 := restrictD bad 243058 h43 (pushS h46 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h48 : Dom f 4 173058 := restrictD bad 239074 h28 (pushS h46 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h49 : Dom f 4 140290 := restrictD bad 210410 h48 (pushS h47 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h50 : Dom f 7 16 := restrictD bad 612525 h37 (pushS h46 (by decide +kernel) (pushS h47 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h51 : Dom f 15 65664 := restrictD bad 65776 h41 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h52 : Dom f 1 114936 := restrictD bad 125180 h36 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h53 : Dom f 17 372874 := restrictD bad 674165 h18 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h54 : Dom f 1 98440 := restrictD bad 410994 h52 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h55 : Dom f 4 132098 := restrictD bad 234986 h49 (pushS h54 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h56 : Dom f 8 306186 := restrictD bad 545141 h32 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h57 : Dom f 10 108680 := restrictD bad 152948 h39 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h58 : Dom f 4 1026 := restrictD bad 372202 h55 (pushS h56 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h59 : Dom f 17 266242 := restrictD bad 238056 h53 (pushS h58 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h60 : Dom f 10 43016 := restrictD bad 457087 h57 (pushS h59 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h61 : Dom f 17 4098 := restrictD bad 412021 h59 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h62 : Dom f 1 32776 := restrictD bad 454012 h54 (pushS h60 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h63 : Dom f 10 40968 := restrictD bad 150900 h60 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h64 : Dom f 4 1024 := restrictD bad 763240 h58 (pushS h63 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h65 : Dom f 1 0 := restrictD bad 168298 h62 (pushS h61 (by decide +kernel) (pushS h64 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h65
  have h66 : Dom f 13 65665 := by
    apply learnD 16384 h45 (by decide +kernel)
    intro h67
    have h68 : Dom f 7 16400 := restrictD bad 366765 h37 (pushS h67 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h69 : Dom f 15 16384 := restrictD bad 157042 h41 (pushS h67 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h70 : Dom f 7 16384 := restrictD bad 65776 h68 (pushS h69 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h71 : Dom f 4 140290 := restrictD bad 750946 h28 (pushS h44 (by decide +kernel) (pushS h67 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h72 : Dom f 14 140290 := restrictD bad 641253 h44 (pushS h70 (by decide +kernel) (pushS h71 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h73 : Dom f 7 0 := restrictD bad 783522 h70 (pushS h72 (by decide +kernel) (pushS h67 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h73
  have h74 : Dom f 10 77952 := restrictD bad 445820 h39 (pushS h66 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h75 : Dom f 10 73856 := restrictD bad 447868 h74 (pushS h66 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h76 : Dom f 1 114936 := restrictD bad 783868 h36 (pushS h75 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h77 : Dom f 4 173064 := restrictD bad 501224 h28 (pushS h75 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h78 : Dom f 13 65664 := by
    apply learnD 1 h66 (by decide +kernel)
    intro h79
    have h80 : Dom f 10 8192 := restrictD bad 509436 h75 (pushS h79 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h81 : Dom f 7 1 := restrictD bad 114876 h37 (pushS h79 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h82 : Dom f 1 98472 := restrictD bad 110765 h76 (pushS h81 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h83 : Dom f 1 0 := restrictD bad 624811 h82 (pushS h80 (by decide +kernel) (pushS h81 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h83
  have h84 : Dom f 4 140288 := restrictD bad 734690 h77 (pushS h78 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h85 : Dom f 15 65664 := restrictD bad 470514 h41 (pushS h78 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h86 : Dom f 17 632970 := restrictD bad 414069 h18 (pushS h85 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h87 : Dom f 8 304138 := restrictD bad 547189 h32 (pushS h85 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h88 : Dom f 6 41994 := restrictD bad 374186 h29 (pushS h87 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h89 : Dom f 1 98440 := restrictD bad 150898 h76 (pushS h85 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h90 : Dom f 4 9216 := restrictD bad 372074 h84 (pushS h87 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h91 : Dom f 17 567306 := restrictD bad 197024 h86 (pushS h88 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h92 : Dom f 4 1024 := restrictD bad 495082 h90 (pushS h89 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h93 : Dom f 17 526336 := restrictD bad 242026 h91 (pushS h92 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h94 : Dom f 15 0 := restrictD bad 674165 h85 (pushS h93 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  exact noneD h94

end PEqualNP.Outside.L_lib_29360_aux

open PEqualNP.Outside.L_lib_29360_aux

theorem PEqualNP.Outside.L_lib_29360 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [9, 10], [0, 10, 19], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hm
  exact completed M hm solve
