import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_29396_aux


lemma walk_of_color (M : List (List ℕ)) (col : ℕ → Bool)
    (ha : col 8 = true) (hb : col 10 = false)
    (hc : ∀ v : ℕ, v < 24 → ∃ w ∈ M.getD v [], w < 24 ∧ col w = col v) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have advance : ∀ u : Fin 24, ∃ v : Fin 24,
      v.val ∈ M.getD u.val [] ∧ col v.val = col u.val := by
    intro u
    obtain ⟨v,hv,lt,e⟩ := hc u.val u.isLt
    exact ⟨⟨v,lt⟩,hv,e⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice advance
  let route (u : Fin 24) (i : ℕ) : Fin 24 := Nat.rec u (fun _ v => s v) i
  have same (u : Fin 24) (i : ℕ) : col (route u i).val = col u.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (route u i)).2.trans ih
  refine ⟨fun i => (route 8 i).val, fun i => (route 10 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hs (route 8 i)).1, (hs (route 10 i)).1⟩
  · intro i j e
    have h : col 8 = col 10 := (same 8 i).symm.trans ((congrArg col e).trans (same 10 j))
    exact (by decide : true ≠ false) (ha.symm.trans (h.trans hb))


def Base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]

def Good (f : ℕ → ℕ) (p : ℕ) :=
  p.testBit 8 = true ∧ p.testBit 10 = false ∧
    ∀ v : Fin 24, (∃ u ∈ Base.getD v.val [], u < 24 ∧ p.testBit u = p.testBit v.val) ∨
      p.testBit (f v.val) = p.testBit v.val

lemma completed (M : List (List ℕ))
    (hm : ∀ v : ℕ, v < 24 → (∀ w ∈ Base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hsolve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 24 → f v < 24 ∧ f v ≠ v ∧
      ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have extra : ∀ v : ℕ, ∃ w : ℕ, v < 24 → w ∈ M.getD v [] ∧
      ((Base.getD v []).length < 3 → w ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → w = (Base.getD v []).getD 2 0) := by
    intro v
    by_cases hv : v < 24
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
  have valid (v : ℕ) (hv : v < 24) : f v < 24 ∧ f v ≠ v ∧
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


def Dom (f : ℕ → ℕ) (v d : ℕ) := f v < 24 ∧ d.testBit (f v) = true

def Same (f : ℕ → ℕ) (p : ℕ) (L : List ℕ) :=
  ∀ v ∈ L, p.testBit (f v) = p.testBit v

lemma nilS {f : ℕ → ℕ} {p : ℕ} : Same f p [] := by simp [Same]

lemma pushS {f : ℕ → ℕ} {p v d : ℕ} {L : List ℕ} (h : Dom f v d)
    (ok : ∀ z : Fin 24, d.testBit z.val = true → p.testBit z.val = p.testBit v)
    (t : Same f p L) : Same f p (v::L) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact ok ⟨_,h.1⟩ h.2
  · exact t _ he

lemma restrictD {f : ℕ → ℕ} (none : ¬ ∃ p, Good f p)
    (p : ℕ) {v d e : ℕ} {L : List ℕ} (h : Dom f v d) (t : Same f p L)
    (check : p.testBit 8 = true ∧ p.testBit 10 = false ∧ ∀ i : Fin 24,
      (∃ u ∈ Base.getD i.val [], u < 24 ∧ p.testBit u = p.testBit i.val) ∨ i.val = v ∨ i.val ∈ L)
    (cut : ∀ z : Fin 24, d.testBit z.val = true → p.testBit z.val ≠ p.testBit v → e.testBit z.val = true) :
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
    (spl : ∀ z : Fin 24, d.testBit z.val = true → c.testBit z.val = true ∨ e.testBit z.val = true)
    (bad : Dom f v c → False) : Dom f v e := by
  exact ⟨h.1,(spl ⟨_,h.1⟩ h.2).resolve_left (fun q => bad ⟨h.1,q⟩)⟩

lemma noneD {f : ℕ → ℕ} {v : ℕ} (h : Dom f v 0) : False := by
  simpa using h.2

lemma startD {f : ℕ → ℕ} (V : ∀ v : ℕ, v < 24 → f v < 24 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0))
    {v d : ℕ} (hv : v < 24)
    (h : ∀ z : Fin 24, z.val ≠ v → ((Base.getD v []).length < 3 → z.val ∉ Base.getD v []) → (3 ≤ (Base.getD v []).length → z.val = (Base.getD v []).getD 2 0) → d.testBit z.val = true) : Dom f v d :=
  ⟨(V v hv).1,h ⟨_,(V v hv).1⟩ (V v hv).2.1 (V v hv).2.2.1 (V v hv).2.2.2⟩

set_option maxHeartbeats 20000000 in
lemma solve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 24 → f v < 24 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p := by
  intro f V
  by_contra bad
  have h1 : Dom f 0 16771070 := startD V (by decide) (by decide +kernel)
  have h2 : Dom f 1 16752637 := startD V (by decide) (by decide +kernel)
  have h3 : Dom f 2 16744435 := startD V (by decide) (by decide +kernel)
  have h4 : Dom f 3 16580599 := startD V (by decide) (by decide +kernel)
  have h5 : Dom f 4 16777103 := startD V (by decide) (by decide +kernel)
  have h6 : Dom f 5 15990751 := startD V (by decide) (by decide +kernel)
  have h7 : Dom f 6 15728447 := startD V (by decide) (by decide +kernel)
  have h8 : Dom f 7 16776319 := startD V (by decide) (by decide +kernel)
  have h9 : Dom f 8 10485503 := startD V (by decide) (by decide +kernel)
  have h10 : Dom f 9 16775678 := startD V (by decide) (by decide +kernel)
  have h11 : Dom f 10 8387582 := startD V (by decide) (by decide +kernel)
  have h12 : Dom f 11 4096 := startD V (by decide) (by decide +kernel)
  have h13 : Dom f 12 16773113 := startD V (by decide) (by decide +kernel)
  have h14 : Dom f 13 16384 := startD V (by decide) (by decide +kernel)
  have h15 : Dom f 14 16760819 := startD V (by decide) (by decide +kernel)
  have h16 : Dom f 15 16744423 := startD V (by decide) (by decide +kernel)
  have h17 : Dom f 16 131072 := startD V (by decide) (by decide +kernel)
  have h18 : Dom f 17 16646095 := startD V (by decide) (by decide +kernel)
  have h19 : Dom f 18 524288 := startD V (by decide) (by decide +kernel)
  have h20 : Dom f 19 16252735 := startD V (by decide) (by decide +kernel)
  have h21 : Dom f 20 15728255 := startD V (by decide) (by decide +kernel)
  have h22 : Dom f 21 4194304 := startD V (by decide) (by decide +kernel)
  have h23 : Dom f 22 12581375 := startD V (by decide) (by decide +kernel)
  have h24 : Dom f 23 8388604 := startD V (by decide) (by decide +kernel)
  have h25 : Dom f 19 5364501 := restrictD bad 5364693 h20 nilS (by decide +kernel) (by decide +kernel)
  have h26 : Dom f 22 8726698 := restrictD bad 8048981 h23 nilS (by decide +kernel) (by decide +kernel)
  have h27 : Dom f 7 5812309 := restrictD bad 5813077 h8 nilS (by decide +kernel) (by decide +kernel)
  have h28 : Dom f 22 8399018 := restrictD bad 7721301 h26 nilS (by decide +kernel) (by decide +kernel)
  have h29 : Dom f 22 8388778 := restrictD bad 5679444 h28 nilS (by decide +kernel) (by decide +kernel)
  have h30 : Dom f 7 1613909 := restrictD bad 3713877 h27 nilS (by decide +kernel) (by decide +kernel)
  have h31 : Dom f 23 8387580 := restrictD bad 8387583 h24 nilS (by decide +kernel) (by decide +kernel)
  have h32 : Dom f 6 15151402 := restrictD bad 16200106 h7 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h33 : Dom f 6 15081770 := restrictD bad 16673194 h32 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h34 : Dom f 20 13266986 := restrictD bad 13267370 h21 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h35 : Dom f 6 12714282 := restrictD bad 14369194 h33 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h36 : Dom f 20 13254698 := restrictD bad 15614378 h34 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h37 : Dom f 4 14512522 := restrictD bad 14512618 h5 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h38 : Dom f 20 13107242 := restrictD bad 15540650 h36 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h39 : Dom f 20 12582954 := restrictD bad 12984746 h38 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h40 : Dom f 4 14438794 := restrictD bad 16667114 h37 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h41 : Dom f 4 13914122 := restrictD bad 2657173 h40 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h42 : Dom f 2 14111858 := restrictD bad 2632581 h3 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h43 : Dom f 4 13631498 := restrictD bad 2413461 h41 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h44 : Dom f 15 16728546 := restrictD bad 16728570 h16 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h45 : Dom f 2 14106738 := restrictD bad 14666234 h42 (pushS h29 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h46 : Dom f 12 14673016 := restrictD bad 2104193 h13 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h47 : Dom f 9 12581118 := restrictD bad 4195072 h10 (pushS h30 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h48 : Dom f 9 9959550 := restrictD bad 2622336 h47 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h49 : Dom f 22 170 := by
    apply learnD 8388608 h29 (by decide +kernel)
    intro h50
    have h51 : Dom f 15 16056642 := restrictD bad 16064858 h44 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h52 : Dom f 23 938664 := restrictD bad 15837524 h31 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h53 : Dom f 12 14008400 := restrictD bad 14008662 h46 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h54 : Dom f 19 104981 := restrictD bad 16662826 h25 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h55 : Dom f 2 13762642 := restrictD bad 15905114 h45 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h56 : Dom f 14 857761 := restrictD bad 15919442 h15 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h57 : Dom f 23 397992 := restrictD bad 16304468 h52 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h58 : Dom f 23 131752 := restrictD bad 16093524 h57 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h59 : Dom f 17 2406021 := restrictD bad 14371146 h18 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h60 : Dom f 14 267937 := restrictD bad 14278994 h56 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h61 : Dom f 17 2135685 := restrictD bad 14051658 h59 (pushS h50 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h62 : Dom f 14 5761 := restrictD bad 14444914 h60 (pushS h50 (by decide +kernel) (pushS h61 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h63 : Dom f 4 12582922 := restrictD bad 15090026 h43 (pushS h50 (by decide +kernel) (pushS h35 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h64 : Dom f 15 14680322 := restrictD bad 14819610 h51 (pushS h50 (by decide +kernel) (pushS h63 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h65 : Dom f 14 5633 := restrictD bad 16015810 h62 (pushS h50 (by decide +kernel) (pushS h54 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h66 : Dom f 12 13893712 := restrictD bad 14033238 h53 (pushS h50 (by decide +kernel) (pushS h55 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h67 : Dom f 12 12582912 := restrictD bad 14737670 h66 (pushS h50 (by decide +kernel) (pushS h64 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h68 : Dom f 23 512 := restrictD bad 14649852 h58 (pushS h50 (by decide +kernel) (pushS h65 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h69 : Dom f 9 1570942 := restrictD bad 14680832 h48 (pushS h68 (by decide +kernel) (pushS h30 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h70 : Dom f 9 4096 := restrictD bad 4189182 h69 (pushS h67 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h71 : Dom f 14 4608 := restrictD bad 8369148 h65 (pushS h70 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h72 : Dom f 7 0 := restrictD bad 4215554 h30 (pushS h71 (by decide +kernel) (pushS h70 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h72
  have h73 : Dom f 12 6283384 := restrictD bad 8380926 h46 (pushS h49 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h74 : Dom f 4 12582922 := by
    apply learnD 1048576 h43 (by decide +kernel)
    intro h75
    have h76 : Dom f 6 256 := restrictD bad 3726229 h35 (pushS h75 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h77 : Dom f 7 557141 := restrictD bad 4821845 h30 (pushS h76 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h78 : Dom f 7 32789 := restrictD bad 7392021 h77 (pushS h75 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h79 : Dom f 22 128 := restrictD bad 15090026 h49 (pushS h76 (by decide +kernel) (pushS h75 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    have h80 : Dom f 15 8323552 := restrictD bad 8331768 h44 (pushS h79 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h81 : Dom f 2 5701744 := restrictD bad 6267384 h45 (pushS h79 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h82 : Dom f 20 4194304 := restrictD bad 4718976 h39 (pushS h79 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h83 : Dom f 15 5832768 := restrictD bad 2544549 h80 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h84 : Dom f 12 5357648 := restrictD bad 3029929 h73 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h85 : Dom f 9 1226836 := restrictD bad 10830762 h48 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h86 : Dom f 9 1214548 := restrictD bad 2438058 h85 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h87 : Dom f 7 32788 := restrictD bad 3312468 h78 (pushS h86 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h88 : Dom f 2 5308496 := restrictD bad 2511781 h81 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h89 : Dom f 7 20 := restrictD bad 7678805 h87 (pushS h88 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h90 : Dom f 15 5242944 := restrictD bad 2732965 h83 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h91 : Dom f 7 4 := restrictD bad 5296965 h89 (pushS h90 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h92 : Dom f 12 5275728 := restrictD bad 2446249 h84 (pushS h82 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h93 : Dom f 7 0 := restrictD bad 7969617 h91 (pushS h92 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    exact noneD h93
  have h94 : Dom f 2 12664850 := restrictD bad 4070373 h45 (pushS h74 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h95 : Dom f 15 12664834 := restrictD bad 4101093 h44 (pushS h74 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h96 : Dom f 2 12582930 := restrictD bad 4021221 h94 (pushS h74 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h97 : Dom f 15 12582914 := restrictD bad 4051941 h95 (pushS h74 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h98 : Dom f 12 4235264 := restrictD bad 4150265 h73 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h99 : Dom f 2 4194320 := restrictD bad 6271993 h96 (pushS h98 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h100 : Dom f 17 6106053 := restrictD bad 6106101 h18 (pushS h99 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h101 : Dom f 9 8435718 := restrictD bad 4146168 h48 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h102 : Dom f 12 4227072 := restrictD bad 4142073 h98 (pushS h97 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h103 : Dom f 17 6032321 := restrictD bad 6069233 h100 (pushS h102 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h104 : Dom f 20 12582914 := by
    apply learnD 40 h39 (by decide +kernel)
    intro h105
    have h106 : Dom f 15 8388610 := restrictD bad 4238213 h97 (pushS h105 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h107 : Dom f 12 32768 := restrictD bad 6247417 h102 (pushS h106 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h108 : Dom f 22 2 := restrictD bad 8331768 h49 (pushS h106 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
    have h109 : Dom f 2 0 := restrictD bad 5906774 h99 (pushS h108 (by decide +kernel) (pushS h107 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
    exact noneD h109
  have h110 : Dom f 17 263041 := restrictD bad 2470837 h103 (pushS h104 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h111 : Dom f 12 4194304 := restrictD bad 2872233 h102 (pushS h104 (by decide +kernel) (pushS h99 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h112 : Dom f 20 4194304 := restrictD bad 4668297 h104 (pushS h110 (by decide +kernel) (pushS h111 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h113 : Dom f 9 6148 := restrictD bad 11527082 h101 (pushS h112 (by decide +kernel) (pushS h99 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h114 : Dom f 9 2052 := restrictD bad 2536362 h113 (pushS h112 (by decide +kernel) (pushS h99 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  have h115 : Dom f 9 0 := restrictD bad 3042222 h114 (pushS h112 (by decide +kernel) (pushS h111 (by decide +kernel) nilS)) (by decide +kernel) (by decide +kernel)
  exact noneD h115

end PEqualNP.Outside.L_lib_29396_aux

open PEqualNP.Outside.L_lib_29396_aux

theorem PEqualNP.Outside.L_lib_29396 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hm
  exact completed M hm solve
