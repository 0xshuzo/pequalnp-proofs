import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_29404_aux


lemma walk_of_color (M : List (List ℕ)) (col : ℕ → Bool)
    (ha : col 6 = true) (hb : col 22 = false)
    (hc : ∀ v : ℕ, v < 23 → ∃ w ∈ M.getD v [], w < 23 ∧ col w = col v) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 22 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have advance : ∀ u : Fin 23, ∃ v : Fin 23,
      v.val ∈ M.getD u.val [] ∧ col v.val = col u.val := by
    intro u
    obtain ⟨v,hv,lt,e⟩ := hc u.val u.isLt
    exact ⟨⟨v,lt⟩,hv,e⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice advance
  let route (u : Fin 23) (i : ℕ) : Fin 23 := Nat.rec u (fun _ v => s v) i
  have same (u : Fin 23) (i : ℕ) : col (route u i).val = col u.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (route u i)).2.trans ih
  refine ⟨fun i => (route 6 i).val, fun i => (route 22 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hs (route 6 i)).1, (hs (route 22 i)).1⟩
  · intro i j e
    have h : col 6 = col 22 := (same 6 i).symm.trans ((congrArg col e).trans (same 22 j))
    exact (by decide : true ≠ false) (ha.symm.trans (h.trans hb))


def Base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]

def Good (f : ℕ → ℕ) (p : ℕ) :=
  p.testBit 6 = true ∧ p.testBit 22 = false ∧
    ∀ v : Fin 23, (∃ u ∈ Base.getD v.val [], u < 23 ∧ p.testBit u = p.testBit v.val) ∨
      p.testBit (f v.val) = p.testBit v.val

lemma completed (M : List (List ℕ))
    (hm : ∀ v : ℕ, v < 23 → (∀ w ∈ Base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hsolve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 23 → f v < 23 ∧ f v ≠ v ∧
      ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 22 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have extra : ∀ v : ℕ, ∃ w : ℕ, v < 23 → w ∈ M.getD v [] ∧
      ((Base.getD v []).length < 3 → w ∉ Base.getD v []) ∧
      (3 ≤ (Base.getD v []).length → w = (Base.getD v []).getD 2 0) := by
    intro v
    by_cases hv : v < 23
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
  have valid (v : ℕ) (hv : v < 23) : f v < 23 ∧ f v ≠ v ∧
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


def Dom (f : ℕ → ℕ) (v d : ℕ) := f v < 23 ∧ d.testBit (f v) = true

def Same (f : ℕ → ℕ) (p : ℕ) (L : List ℕ) :=
  ∀ v ∈ L, p.testBit (f v) = p.testBit v

lemma nilS {f : ℕ → ℕ} {p : ℕ} : Same f p [] := by simp [Same]

lemma pushS {f : ℕ → ℕ} {p v d : ℕ} {L : List ℕ} (h : Dom f v d)
    (ok : ∀ z : Fin 23, d.testBit z.val = true → p.testBit z.val = p.testBit v)
    (t : Same f p L) : Same f p (v::L) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact ok ⟨_,h.1⟩ h.2
  · exact t _ he

lemma restrictD {f : ℕ → ℕ} (none : ¬ ∃ p, Good f p)
    (p : ℕ) {v d e : ℕ} {L : List ℕ} (h : Dom f v d) (t : Same f p L)
    (check : p.testBit 6 = true ∧ p.testBit 22 = false ∧ ∀ i : Fin 23,
      (∃ u ∈ Base.getD i.val [], u < 23 ∧ p.testBit u = p.testBit i.val) ∨ i.val = v ∨ i.val ∈ L)
    (cut : ∀ z : Fin 23, d.testBit z.val = true → p.testBit z.val ≠ p.testBit v → e.testBit z.val = true) :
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
    (spl : ∀ z : Fin 23, d.testBit z.val = true → c.testBit z.val = true ∨ e.testBit z.val = true)
    (bad : Dom f v c → False) : Dom f v e := by
  exact ⟨h.1,(spl ⟨_,h.1⟩ h.2).resolve_left (fun q => bad ⟨h.1,q⟩)⟩

lemma noneD {f : ℕ → ℕ} {v : ℕ} (h : Dom f v 0) : False := by
  simpa using h.2

lemma startD {f : ℕ → ℕ} (V : ∀ v : ℕ, v < 23 → f v < 23 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0))
    {v d : ℕ} (hv : v < 23)
    (h : ∀ z : Fin 23, z.val ≠ v → ((Base.getD v []).length < 3 → z.val ∉ Base.getD v []) → (3 ≤ (Base.getD v []).length → z.val = (Base.getD v []).getD 2 0) → d.testBit z.val = true) : Dom f v d :=
  ⟨(V v hv).1,h ⟨_,(V v hv).1⟩ (V v hv).2.1 (V v hv).2.2.1 (V v hv).2.2.2⟩

set_option maxHeartbeats 20000000 in
lemma solve : ∀ f : ℕ → ℕ, (∀ v : ℕ, v < 23 → f v < 23 ∧ f v ≠ v ∧ ((Base.getD v []).length < 3 → f v ∉ Base.getD v []) ∧ (3 ≤ (Base.getD v []).length → f v = (Base.getD v []).getD 2 0)) → ∃ p, Good f p := by
  intro f V
  by_contra bad
  have h1 : Dom f 0 8382462 := startD V (by decide) (by decide +kernel)
  have h2 : Dom f 1 8364029 := startD V (by decide) (by decide +kernel)
  have h3 : Dom f 2 8388579 := startD V (by decide) (by decide +kernel)
  have h4 : Dom f 3 8355815 := startD V (by decide) (by decide +kernel)
  have h5 : Dom f 4 8191983 := startD V (by decide) (by decide +kernel)
  have h6 : Dom f 5 8126367 := startD V (by decide) (by decide +kernel)
  have h7 : Dom f 6 6815679 := startD V (by decide) (by decide +kernel)
  have h8 : Dom f 7 8387711 := startD V (by decide) (by decide +kernel)
  have h9 : Dom f 8 8386815 := startD V (by decide) (by decide +kernel)
  have h10 : Dom f 9 2096639 := startD V (by decide) (by decide +kernel)
  have h11 : Dom f 10 8387580 := startD V (by decide) (by decide +kernel)
  have h12 : Dom f 11 4096 := startD V (by decide) (by decide +kernel)
  have h13 : Dom f 12 8384505 := startD V (by decide) (by decide +kernel)
  have h14 : Dom f 13 16384 := startD V (by decide) (by decide +kernel)
  have h15 : Dom f 14 8372211 := startD V (by decide) (by decide +kernel)
  have h16 : Dom f 15 8355791 := startD V (by decide) (by decide +kernel)
  have h17 : Dom f 16 131072 := startD V (by decide) (by decide +kernel)
  have h18 : Dom f 17 8257439 := startD V (by decide) (by decide +kernel)
  have h19 : Dom f 18 8126271 := startD V (by decide) (by decide +kernel)
  have h20 : Dom f 19 1048576 := startD V (by decide) (by decide +kernel)
  have h21 : Dom f 20 7339647 := startD V (by decide) (by decide +kernel)
  have h22 : Dom f 21 4194304 := startD V (by decide) (by decide +kernel)
  have h23 : Dom f 22 4193278 := startD V (by decide) (by decide +kernel)
  have h24 : Dom f 15 5655173 := restrictD bad 2733386 h16 nilS (by decide +kernel) (by decide +kernel)
  have h25 : Dom f 10 7778984 := restrictD bad 609620 h11 nilS (by decide +kernel) (by decide +kernel)
  have h26 : Dom f 5 3216021 := restrictD bad 3478229 h6 nilS (by decide +kernel) (by decide +kernel)
  have h27 : Dom f 3 7690917 := restrictD bad 664906 h4 nilS (by decide +kernel) (by decide +kernel)
  have h28 : Dom f 18 3281429 := restrictD bad 3281621 h19 nilS (by decide +kernel) (by decide +kernel)
  have h29 : Dom f 3 6621861 := restrictD bad 1602890 h27 nilS (by decide +kernel) (by decide +kernel)
  have h30 : Dom f 15 5636741 := restrictD bad 2682186 h24 nilS (by decide +kernel) (by decide +kernel)
  have h31 : Dom f 7 3364949 := restrictD bad 3365717 h8 nilS (by decide +kernel) (by decide +kernel)
  have h32 : Dom f 18 2101781 := restrictD bad 2710229 h28 nilS (by decide +kernel) (by decide +kernel)
  have h33 : Dom f 3 4457125 := restrictD bad 2706762 h29 nilS (by decide +kernel) (by decide +kernel)
  have h34 : Dom f 5 2101909 := restrictD bad 3027669 h26 nilS (by decide +kernel) (by decide +kernel)
  have h35 : Dom f 10 4629160 := restrictD bad 3216724 h25 nilS (by decide +kernel) (by decide +kernel)
  have h36 : Dom f 15 4194949 := restrictD bad 2008394 h30 (pushS h34 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h37 : Dom f 14 7148193 := restrictD bad 1240402 h15 (pushS h33 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h38 : Dom f 14 6296193 := restrictD bad 2057586 h37 (pushS h36 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h39 : Dom f 14 6296065 := restrictD bad 1732034 h38 (pushS h32 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h40 : Dom f 10 4194816 := restrictD bad 2076156 h35 (pushS h39 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  have h41 : Dom f 7 0 := restrictD bad 3668223 h31 (pushS h40 (by decide +kernel) nilS) (by decide +kernel) (by decide +kernel)
  exact noneD h41

end PEqualNP.Outside.L_lib_29404_aux

open PEqualNP.Outside.L_lib_29404_aux

theorem PEqualNP.Outside.L_lib_29404 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hm
  exact completed M hm solve
