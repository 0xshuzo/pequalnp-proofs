import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_29120_aux


lemma walk_of_color (M : List (List ℕ)) (col : ℕ → Bool)
    (ha : col 8 = true) (hb : col 14 = false)
    (hc : ∀ v : ℕ, v < 16 → ∃ w ∈ M.getD v [], w < 16 ∧ col w = col v) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have advance : ∀ u : Fin 16, ∃ v : Fin 16,
      v.val ∈ M.getD u.val [] ∧ col v.val = col u.val := by
    intro u
    obtain ⟨v,hv,lt,e⟩ := hc u.val u.isLt
    exact ⟨⟨v,lt⟩,hv,e⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice advance
  let route (u : Fin 16) (i : ℕ) : Fin 16 := Nat.rec u (fun _ v => s v) i
  have same (u : Fin 16) (i : ℕ) : col (route u i).val = col u.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (route u i)).2.trans ih
  refine ⟨fun i => (route 8 i).val, fun i => (route 14 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hs (route 8 i)).1, (hs (route 14 i)).1⟩
  · intro i j e
    have h : col 8 = col 14 := (same 8 i).symm.trans ((congrArg col e).trans (same 14 j))
    exact (by decide : true ≠ false) (ha.symm.trans (h.trans hb))


def Base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 1],
  [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [6, 14], [0, 15], [0, 6]]

def Good (f : ℕ → ℕ) (p : ℕ) :=
  p.testBit 8 = true ∧ p.testBit 14 = false ∧
    ∀ v : Fin 16, (∃ u ∈ Base.getD v.val [], u < 16 ∧ p.testBit u = p.testBit v.val) ∨
      p.testBit (f v.val) = p.testBit v.val

lemma completed (M : List (List ℕ))
    (hm : ∀ v : ℕ, v < 16 → (∀ w ∈ Base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hsolve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 16 → f v < 16 ∧ f v ≠ v ∧
      f v ∉ Base.getD v []) → ∃ p, Good f p) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have len : ∀ i : Fin 16, (Base.getD i.val []).length < 3 := by decide
  have extra : ∀ v : ℕ, ∃ w : ℕ, v < 16 → w ∈ M.getD v [] ∧ w ∉ Base.getD v [] := by
    intro v
    by_cases hv : v < 16
    · have lt : (Base.getD v []).toFinset.card < (M.getD v []).toFinset.card :=
        lt_of_le_of_lt (List.toFinset_card_le _) (lt_of_lt_of_le (len ⟨v,hv⟩) (hm v hv).2.2)
      obtain ⟨w,hw,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      exact ⟨w,fun _ => ⟨List.mem_toFinset.mp hw,fun e => hn (List.mem_toFinset.mpr e)⟩⟩
    · exact ⟨0,fun e => (hv e).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice extra
  have valid (v : ℕ) (hv : v < 16) : f v < 16 ∧ f v ≠ v ∧ f v ∉ Base.getD v [] := by
    obtain ⟨lt,ne⟩ := (hm v hv).2.1 _ (hf v hv).1
    exact ⟨lt,ne,(hf v hv).2⟩
  obtain ⟨p,ha,hb,hp⟩ := hsolve f valid
  apply walk_of_color M p.testBit ha hb
  intro v hv
  rcases hp ⟨v,hv⟩ with ⟨u,hu,lt,e⟩ | e
  · exact ⟨u,(hm v hv).1 u hu,lt,e⟩
  · exact ⟨f v,(hf v hv).1,(valid v hv).1,e⟩


def Dom (f : ℕ → ℕ) (v d : ℕ) := f v < 16 ∧ d.testBit (f v) = true

def Same (f : ℕ → ℕ) (p : ℕ) (L : List ℕ) :=
  ∀ v ∈ L, p.testBit (f v) = p.testBit v

lemma nilS {f : ℕ → ℕ} {p : ℕ} : Same f p [] := by simp [Same]

lemma pushS {f : ℕ → ℕ} {p v d : ℕ} {L : List ℕ} (h : Dom f v d)
    (ok : ∀ z : Fin 16, d.testBit z.val = true → p.testBit z.val = p.testBit v)
    (t : Same f p L) : Same f p (v::L) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact ok ⟨_,h.1⟩ h.2
  · exact t _ he

lemma restrictD {f : ℕ → ℕ} (none : ¬ ∃ p, Good f p)
    (p : ℕ) {v d e : ℕ} {L : List ℕ} (h : Dom f v d) (t : Same f p L)
    (check : p.testBit 8 = true ∧ p.testBit 14 = false ∧ ∀ i : Fin 16,
      (∃ u ∈ Base.getD i.val [], u < 16 ∧ p.testBit u = p.testBit i.val) ∨ i.val = v ∨ i.val ∈ L)
    (cut : ∀ z : Fin 16, d.testBit z.val = true → p.testBit z.val ≠ p.testBit v → e.testBit z.val = true) :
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
    (spl : ∀ z : Fin 16, d.testBit z.val = true → c.testBit z.val = true ∨ e.testBit z.val = true)
    (bad : Dom f v c → False) : Dom f v e := by
  exact ⟨h.1,(spl ⟨_,h.1⟩ h.2).resolve_left (fun q => bad ⟨h.1,q⟩)⟩

lemma noneD {f : ℕ → ℕ} {v : ℕ} (h : Dom f v 0) : False := by
  simpa using h.2

lemma startD {f : ℕ → ℕ} (V : ∀ v : ℕ, v < 16 → f v < 16 ∧ f v ≠ v ∧ f v ∉ Base.getD v [])
    {v d : ℕ} (hv : v < 16)
    (h : ∀ z : Fin 16, z.val ≠ v → z.val ∉ Base.getD v [] → d.testBit z.val = true) : Dom f v d :=
  ⟨(V v hv).1,h ⟨_,(V v hv).1⟩ (V v hv).2.1 (V v hv).2.2⟩

set_option maxHeartbeats 20000000 in
lemma solve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 16 → f v < 16 ∧ f v ≠ v ∧ f v ∉ Base.getD v []) → ∃ p, Good f p := by
  intro f V
  by_contra bad
  have h1 : Dom f 0 65404 := startD V (by decide) (by decide +kernel)
  have h2 : Dom f 1 64505 := startD V (by decide) (by decide +kernel)
  have h3 : Dom f 2 63475 := startD V (by decide) (by decide +kernel)
  have h4 : Dom f 3 61415 := startD V (by decide) (by decide +kernel)
  have h5 : Dom f 4 65423 := startD V (by decide) (by decide +kernel)
  have h6 : Dom f 5 57247 := startD V (by decide) (by decide +kernel)
  have h7 : Dom f 6 65468 := startD V (by decide) (by decide +kernel)
  have h8 : Dom f 7 65149 := startD V (by decide) (by decide +kernel)
  have h9 : Dom f 8 64763 := startD V (by decide) (by decide +kernel)
  have h10 : Dom f 9 65017 := startD V (by decide) (by decide +kernel)
  have h11 : Dom f 10 64499 := startD V (by decide) (by decide +kernel)
  have h12 : Dom f 11 63463 := startD V (by decide) (by decide +kernel)
  have h13 : Dom f 12 61391 := startD V (by decide) (by decide +kernel)
  have h14 : Dom f 13 40895 := startD V (by decide) (by decide +kernel)
  have h15 : Dom f 14 16382 := startD V (by decide) (by decide +kernel)
  have h16 : Dom f 15 32702 := startD V (by decide) (by decide +kernel)
  have h17 : Dom f 7 2644 := restrictD bad 2902 h8 nilS (by decide +kernel) (by decide +kernel)
  have h18 : Dom f 15 2452 := restrictD bad 2517 h16 nilS (by decide +kernel) (by decide +kernel)
  have h19 : Dom f 0 2900 := restrictD bad 3030 h1 nilS (by decide +kernel) (by decide +kernel)
  have h20 : Dom f 6 29736 := restrictD bad 35796 h7 nilS (by decide +kernel) (by decide +kernel)
  have h21 : Dom f 9 64632 := restrictD bad 897 h10 nilS (by decide +kernel) (by decide +kernel)
  have h22 : Dom f 1 63608 := restrictD bad 899 h2 (pushS h20 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h23 : Dom f 15 2324 := restrictD bad 2901 h18 (pushS h19 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h24 : Dom f 4 30219 := restrictD bad 35220 h5 (pushS h23 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h25 : Dom f 11 62560 := restrictD bad 2951 h12 (pushS h20 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h26 : Dom f 2 62576 := restrictD bad 903 h3 (pushS h20 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h27 : Dom f 2 61552 := restrictD bad 1284 h26 (pushS h22 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h28 : Dom f 6 21544 := by
    apply learnD 8192 h20 (by decide +kernel)
    intro h29
    have h30 : Dom f 5 49152 := restrictD bad 8127 h6 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h31 : Dom f 5 0 := restrictD bad 10580 h30 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h31
  have h32 : Dom f 3 60389 := by
    apply learnD 1026 h4 (by decide +kernel)
    intro h33
    have h34 : Dom f 7 512 := restrictD bad 1802 h17 (pushS h33 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h35 : Dom f 9 1032 := restrictD bad 1294 h21 (pushS h34 (by decide +kernel) (pushS h33 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h36 : Dom f 7 0 := restrictD bad 2390 h34 (pushS h35 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h36
  have h37 : Dom f 5 51861 := by
    apply learnD 5386 h6 (by decide +kernel)
    intro h38
    have h39 : Dom f 7 512 := restrictD bad 5930 h17 (pushS h38 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h40 : Dom f 9 2128 := restrictD bad 2390 h21 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h41 : Dom f 5 0 := restrictD bad 5422 h38 (pushS h40 (by decide +kernel) (pushS h39 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h41
  have h42 : Dom f 10 63731 := by
    apply learnD 768 h11 (by decide +kernel)
    intro h43
    have h44 : Dom f 6 1024 := restrictD bad 1923 h28 (pushS h43 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h45 : Dom f 7 512 := restrictD bad 1794 h17 (pushS h43 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h46 : Dom f 9 2128 := restrictD bad 2390 h21 (pushS h45 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h47 : Dom f 6 0 := restrictD bad 36688 h44 (pushS h43 (by decide +kernel) (pushS h46 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h47
  have h48 : Dom f 3 59617 := restrictD bad 780 h32 (pushS h42 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h49 : Dom f 12 60101 := by
    apply learnD 1290 h13 (by decide +kernel)
    intro h50
    have h51 : Dom f 7 512 := restrictD bad 5898 h17 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h52 : Dom f 9 2128 := restrictD bad 2390 h21 (pushS h51 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h53 : Dom f 7 0 := restrictD bad 5390 h51 (pushS h50 (by decide +kernel) (pushS h52 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h53
  have h54 : Dom f 13 35477 := by
    apply learnD 5418 h14 (by decide +kernel)
    intro h55
    have h56 : Dom f 7 512 := restrictD bad 14122 h17 (pushS h55 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h57 : Dom f 9 2128 := restrictD bad 2390 h21 (pushS h56 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h58 : Dom f 7 0 := restrictD bad 13614 h56 (pushS h55 (by decide +kernel) (pushS h57 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h58
  have h59 : Dom f 4 22027 := by
    apply learnD 8192 h24 (by decide +kernel)
    intro h60
    have h61 : Dom f 13 32768 := restrictD bad 11157 h54 (pushS h60 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h62 : Dom f 4 0 := restrictD bad 43924 h60 (pushS h23 (by decide +kernel) (pushS h61 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h62
  have h63 : Dom f 3 43169 := by
    apply learnD 16448 h48 (by decide +kernel)
    intro h64
    have h65 : Dom f 13 32768 := restrictD bad 15285 h54 (pushS h64 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h66 : Dom f 3 0 := restrictD bad 48052 h64 (pushS h23 (by decide +kernel) (pushS h65 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h66
  have h67 : Dom f 6 17448 := by
    apply learnD 4096 h28 (by decide +kernel)
    intro h68
    have h69 : Dom f 3 2048 := restrictD bad 6484 h63 (pushS h68 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h70 : Dom f 3 0 := restrictD bad 3983 h69 (pushS h68 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h70
  have h71 : Dom f 1 47160 := by
    apply learnD 16448 h22 (by decide +kernel)
    intro h72
    have h73 : Dom f 13 32768 := restrictD bad 16317 h54 (pushS h72 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h74 : Dom f 1 0 := restrictD bad 49084 h72 (pushS h23 (by decide +kernel) (pushS h73 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h74
  have h75 : Dom f 12 43653 := by
    apply learnD 16448 h49 (by decide +kernel)
    intro h76
    have h77 : Dom f 13 32768 := restrictD bad 11189 h54 (pushS h76 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h78 : Dom f 12 0 := restrictD bad 43956 h76 (pushS h23 (by decide +kernel) (pushS h77 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h78
  have h79 : Dom f 6 17416 := by
    apply learnD 32 h67 (by decide +kernel)
    intro h80
    have h81 : Dom f 12 2052 := restrictD bad 2420 h75 (pushS h80 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h82 : Dom f 6 0 := restrictD bad 8079 h80 (pushS h81 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h82
  have h83 : Dom f 12 43524 := by
    apply learnD 129 h75 (by decide +kernel)
    intro h84
    have h85 : Dom f 1 4104 := restrictD bad 5517 h71 (pushS h84 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h86 : Dom f 10 4225 := restrictD bad 4493 h42 (pushS h84 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h87 : Dom f 6 1032 := restrictD bad 6027 h79 (pushS h84 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h88 : Dom f 1 8 := restrictD bad 4995 h85 (pushS h84 (by decide +kernel) (pushS h87 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h89 : Dom f 6 1024 := restrictD bad 2396 h87 (pushS h86 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h90 : Dom f 1 0 := restrictD bad 3412 h88 (pushS h89 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h90
  have h91 : Dom f 7 2628 := by
    apply learnD 16 h17 (by decide +kernel)
    intro h92
    have h93 : Dom f 12 8192 := restrictD bad 40782 h83 (pushS h92 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h94 : Dom f 5 49297 := restrictD bad 7982 h37 (pushS h92 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h95 : Dom f 5 0 := restrictD bad 14154 h94 (pushS h93 (by decide +kernel) (pushS h92 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h95
  have h96 : Dom f 13 35348 := by
    apply learnD 129 h54 (by decide +kernel)
    intro h97
    have h98 : Dom f 1 12328 := restrictD bad 13741 h71 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h99 : Dom f 10 12449 := restrictD bad 12717 h42 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h100 : Dom f 1 8 := restrictD bad 13219 h98 (pushS h97 (by decide +kernel) (pushS h79 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h101 : Dom f 6 1032 := restrictD bad 14251 h79 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h102 : Dom f 6 1024 := restrictD bad 2396 h101 (pushS h99 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h103 : Dom f 1 0 := restrictD bad 3412 h100 (pushS h102 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h103
  have h104 : Dom f 7 2564 := restrictD bad 48958 h91 (pushS h23 (by decide +kernel) (pushS h96 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h105 : Dom f 10 47152 := restrictD bad 47932 h42 (pushS h23 (by decide +kernel) (pushS h96 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h106 : Dom f 9 2128 := by
    apply learnD 62504 h21 (by decide +kernel)
    intro h107
    have h108 : Dom f 7 2052 := restrictD bad 2390 h104 (pushS h107 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h109 : Dom f 11 1088 := restrictD bad 1882 h25 (pushS h108 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h110 : Dom f 12 10244 := restrictD bad 38730 h83 (pushS h108 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h111 : Dom f 10 14368 := restrictD bad 34642 h105 (pushS h108 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h112 : Dom f 10 10272 := restrictD bad 5970 h111 (pushS h108 (by decide +kernel) (pushS h63 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h113 : Dom f 4 5642 := restrictD bad 5994 h59 (pushS h108 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h114 : Dom f 5 51349 := restrictD bad 5930 h37 (pushS h108 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h115 : Dom f 4 1538 := restrictD bad 4380 h113 (pushS h109 (by decide +kernel) (pushS h112 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h116 : Dom f 11 1024 := restrictD bad 5914 h109 (pushS h108 (by decide +kernel) (pushS h115 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h117 : Dom f 12 10240 := restrictD bad 4364 h110 (pushS h112 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h118 : Dom f 10 10240 := restrictD bad 1906 h112 (pushS h117 (by decide +kernel) (pushS h108 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h119 : Dom f 10 2048 := restrictD bad 10050 h118 (pushS h108 (by decide +kernel) (pushS h114 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h120 : Dom f 7 2048 := restrictD bad 3922 h108 (pushS h119 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h121 : Dom f 7 0 := restrictD bad 862 h120 (pushS h116 (by decide +kernel) (pushS h119 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h121
  have h122 : Dom f 2 80 := by
    apply learnD 61472 h27 (by decide +kernel)
    intro h123
    have h124 : Dom f 6 16384 := restrictD bad 3928 h79 (pushS h106 (by decide +kernel) (pushS h123 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h125 : Dom f 7 2560 := restrictD bad 3930 h104 (pushS h123 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h126 : Dom f 13 32768 := restrictD bad 16319 h96 (pushS h124 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h127 : Dom f 4 16384 := restrictD bad 8095 h59 (pushS h124 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h128 : Dom f 15 256 := restrictD bad 6123 h23 (pushS h127 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h129 : Dom f 9 64 := restrictD bad 5486 h106 (pushS h125 (by decide +kernel) (pushS h127 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h130 : Dom f 7 512 := restrictD bad 5994 h125 (pushS h127 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h131 : Dom f 7 0 := restrictD bad 46382 h130 (pushS h128 (by decide +kernel) (pushS h126 (by decide +kernel) (pushS h129 (by decide +kernel) nilS))) (by decide +kernel) (by decide +kernel)
    exact noneD h131
  have h132 : Dom f 7 516 := restrictD bad 854 h104 (pushS h122 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h133 : Dom f 15 276 := restrictD bad 469 h23 (pushS h122 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h134 : Dom f 3 41121 := by
    apply learnD 2048 h63 (by decide +kernel)
    intro h135
    have h136 : Dom f 7 512 := restrictD bad 3850 h132 (pushS h135 (by decide +kernel) (pushS h122 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h137 : Dom f 9 80 := restrictD bad 2824 h106 (pushS h135 (by decide +kernel) (pushS h122 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h138 : Dom f 3 0 := restrictD bad 3342 h135 (pushS h137 (by decide +kernel) (pushS h136 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h138
  have h139 : Dom f 4 17931 := restrictD bad 6420 h59 (pushS h134 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h140 : Dom f 5 49793 := by
    apply learnD 2068 h37 (by decide +kernel)
    intro h141
    have h142 : Dom f 3 32 := restrictD bad 6452 h134 (pushS h141 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h143 : Dom f 12 2052 := restrictD bad 2356 h83 (pushS h141 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h144 : Dom f 6 1032 := restrictD bad 8127 h79 (pushS h141 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h145 : Dom f 10 6144 := restrictD bad 6412 h105 (pushS h143 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h146 : Dom f 1 6152 := restrictD bad 7436 h71 (pushS h143 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h147 : Dom f 11 58464 := restrictD bad 6404 h25 (pushS h143 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h148 : Dom f 6 8 := restrictD bad 1364 h144 (pushS h122 (by decide +kernel) (pushS h146 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h149 : Dom f 4 17923 := restrictD bad 284 h139 (pushS h147 (by decide +kernel) (pushS h145 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h150 : Dom f 3 0 := restrictD bad 364 h142 (pushS h145 (by decide +kernel) (pushS h148 (by decide +kernel) (pushS h149 (by decide +kernel) nilS))) (by decide +kernel) (by decide +kernel)
    exact noneD h150
  have h151 : Dom f 6 16392 := by
    apply learnD 1024 h79 (by decide +kernel)
    intro h152
    have h153 : Dom f 1 16 := restrictD bad 1364 h71 (pushS h152 (by decide +kernel) (pushS h122 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h154 : Dom f 12 8192 := restrictD bad 40780 h83 (pushS h152 (by decide +kernel) (pushS h153 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h155 : Dom f 1 0 := restrictD bad 15692 h153 (pushS h154 (by decide +kernel) (pushS h152 (by decide +kernel) (pushS h140 (by decide +kernel) nilS))) (by decide +kernel) (by decide +kernel)
    exact noneD h155
  have h156 : Dom f 4 16392 := restrictD bad 3991 h139 (pushS h151 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h157 : Dom f 11 61536 := restrictD bad 3975 h25 (pushS h151 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h158 : Dom f 7 512 := by
    apply learnD 4 h132 (by decide +kernel)
    intro h159
    have h160 : Dom f 10 2064 := restrictD bad 46946 h105 (pushS h159 (by decide +kernel) (pushS h156 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h161 : Dom f 7 0 := restrictD bad 36690 h159 (pushS h160 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h161
  have h162 : Dom f 9 80 := restrictD bad 342 h106 (pushS h158 (by decide +kernel) (pushS h122 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h163 : Dom f 4 16384 := by
    apply learnD 8 h156 (by decide +kernel)
    intro h164
    have h165 : Dom f 9 64 := restrictD bad 792 h162 (pushS h157 (by decide +kernel) (pushS h164 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h166 : Dom f 4 0 := restrictD bad 3358 h164 (pushS h165 (by decide +kernel) (pushS h158 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h166
  have h167 : Dom f 15 256 := restrictD bad 6123 h133 (pushS h163 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h168 : Dom f 9 64 := restrictD bad 5486 h162 (pushS h158 (by decide +kernel) (pushS h163 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h169 : Dom f 13 512 := restrictD bad 48446 h96 (pushS h167 (by decide +kernel) (pushS h168 (by decide +kernel) (pushS h158 (by decide +kernel) nilS))) (by decide +kernel) (by decide +kernel)
  have h170 : Dom f 6 16384 := restrictD bad 4968 h151 (pushS h168 (by decide +kernel) (pushS h163 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h171 : Dom f 6 0 := restrictD bad 14251 h170 (pushS h169 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  exact noneD h171

end PEqualNP.Outside.L_lib_29120_aux

open PEqualNP.Outside.L_lib_29120_aux

theorem PEqualNP.Outside.L_lib_29120 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [6, 14], [0, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hm
  exact completed M hm solve
