import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2978

abbrev Edge (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}
abbrev ends {m} (p : Edge m) := ({p.val.1, p.val.2} : Finset (Fin m))
abbrev Fits {m} (b : Fin m → Fin 3) (p : Edge m) :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧ ∀ e : Edge m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

lemma disj {m} (p e : Edge m) :
    Disjoint (ends e) (ends p) ↔ e.val.1 ∉ ends p ∧ e.val.2 ∉ ends p := by
  simp [ends]
  grind

lemma third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧
    ∀ d, d ≠ a → d ≠ b → d = c := by decide

lemma background {m} {b : Fin m → Fin 3} {p : Edge m} (h : Fits b p) :
    ∃ c, (∀ x, b x = c → x ∈ ends p) ∧ (b p.val.1 = b p.val.2 → b p.val.1 = c) := by
  obtain ⟨col, avoid, rule⟩ := h
  have diff (a x : Fin m) (hne : a ≠ x) (ha : a ∈ ends p) : col a ≠ col x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact fun he => ((disj p _).mp ((rule ⟨(a,x),h⟩).mp he)).1 ha
    · exact fun he => ((disj p _).mp ((rule ⟨(x,a),h⟩).mp he.symm)).2 ha
  have ha : p.val.1 ∈ ends p := by simp [ends]
  have hb : p.val.2 ∈ ends p := by simp [ends]
  obtain ⟨c, _, _, uniq⟩ := third _ _ (diff _ _ p.property.ne ha)
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have he := uniq (col x) (Ne.symm (diff _ x (by grind) ha))
      (Ne.symm (diff _ x (by grind) hb))
    exact avoid x (he.trans hx.symm)
  · intro he
    exact uniq _ (Ne.symm (avoid _)) (he ▸ Ne.symm (avoid _))

lemma build {m} {b : Fin m → Fin 3} (p : Edge m) (c : Fin 3)
    (hd : b p.val.1 ≠ b p.val.2) (hc : ∀ x, b x = c → x ∈ ends p) : Fits b p := by
  have colors : ∀ a d c : Fin 3, a ≠ d → ∃ i j : Fin 3,
      i ≠ a ∧ j ≠ d ∧ i ≠ j ∧ i ≠ c ∧ j ≠ c := by decide
  obtain ⟨i,j,hi,hj,hij,hic,hjc⟩ := colors _ _ c hd
  refine ⟨fun x => if x = p.val.1 then i else if x = p.val.2 then j else c, ?_, ?_⟩
  · intro x
    specialize hc x
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hc
    grind
  · intro e
    rw [disj]
    have := e.property.ne
    simp only [ends, Finset.mem_insert, Finset.mem_singleton]
    grind

lemma balanced {m} (hm : 6 ≤ m) (b : Fin m → Fin 3)
    (small : ∀ c, ∃ p : Edge m, ∀ x, b x = c → x ∈ ends p) :
    ∃ bit : Fin m → Bool, ∀ p, Fits b p → bit p.val.1 ≠ bit p.val.2 := by
  choose q hq using small
  let bit (x : Fin m) := decide (x = (q (b x)).val.1)
  let code (x : Fin m) := (b x, bit x)
  have hi : Function.Injective code := by
    intro x y he
    obtain ⟨hc, ht⟩ := Prod.mk.inj he
    have hx := hq _ x rfl
    have hy := hq _ y rfl
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx hy
    change bit x = bit y at ht
    change b x = b y at hc
    simp [bit] at ht
    grind
  have hs := ((Fintype.bijective_iff_injective_and_card code).2
    ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) (by simpa using hm)⟩).2
  refine ⟨bit, fun p hp => ?_⟩
  obtain ⟨c, hc, _⟩ := background hp
  obtain ⟨x,hx⟩ := hs (c,true)
  obtain ⟨y,hy⟩ := hs (c,false)
  obtain ⟨bx, tx⟩ := Prod.mk.inj hx
  obtain ⟨by', ty⟩ := Prod.mk.inj hy
  have mx := hc x bx
  have my := hc y by'
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at mx my
  change bit x = true at tx
  change bit y = false at ty
  grind

lemma missing {m} (b : Fin m → Fin 3) (F : Finset (Edge m)) (a d : Fin 3)
    (pal : ∀ x, b x = a ∨ b x = d)
    (big : ¬ ∃ p : Edge m, ∀ x, b x = a → x ∈ ends p)
    (good : ∀ p ∈ F, Fits b p) :
    (∃ bit : Fin m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (ends p)) := by
  have mono (p) (hp : p ∈ F) (he : b p.val.1 = b p.val.2) :
      b p.val.1 = d ∧ ∀ x, b x = d → x ∈ ends p := by
    obtain ⟨c, hc, hm⟩ := background (good p hp)
    have hn : c ≠ a := fun eq => big ⟨p, eq ▸ hc⟩
    have := hm he
    rcases pal p.val.1 with h | h <;> grind
  by_cases h : ∃ p ∈ F, b p.val.1 = b p.val.2
  · obtain ⟨p,hp,he⟩ := h
    obtain ⟨_, hcov⟩ := mono p hp he
    refine Or.inr ⟨ends p, Finset.card_le_two, fun e he' hd => ?_⟩
    obtain ⟨hl,hr⟩ := (disj p e).mp hd.symm
    have hl' := pal e.val.1
    have hr' := pal e.val.2
    have eq : b e.val.1 = b e.val.2 := by grind
    exact hl (hcov _ (mono e he' eq).1)
  · refine Or.inl ⟨fun x => decide (b x = a), fun p hp => ?_⟩
    have := pal p.val.1
    have := pal p.val.2
    have hn : b p.val.1 ≠ b p.val.2 := fun he => h ⟨p,hp,he⟩
    grind

end PEqualNP.Outside.L_lib_2978

open PEqualNP.Outside.L_lib_2978

theorem PEqualNP.Outside.L_lib_2978 : (∀ m : ℕ, 6 ≤ m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ F : Finset K,
    (∃ ban : V → Fin 3, ∀ p ∈ F, fits ban p) ↔
    (∃ bit : V → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset V, D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (ends p))) := by
  classical
  intro m hm
  dsimp only
  intro F
  constructor
  · rintro ⟨b, good⟩
    by_cases small : ∀ c, ∃ p : Edge m, ∀ x, b x = c → x ∈ ends p
    · obtain ⟨bit,h⟩ := balanced hm b small
      exact Or.inl ⟨bit, fun p hp => h p (good p hp)⟩
    push Not at small
    obtain ⟨a,ha⟩ := small
    have big : ¬ ∃ p : Edge m, ∀ x, b x = a → x ∈ ends p := by
      push Not
      exact ha
    have palette : ∀ a : Fin 3, ∃ i j : Fin 3, ∀ c, c = a ∨ c = i ∨ c = j := by decide
    obtain ⟨i,j,hij⟩ := palette a
    by_cases hi : ∃ x, b x = i
    · by_cases hj : ∃ y, b y = j
      · obtain ⟨x,hx⟩ := hi
        obtain ⟨y,hy⟩ := hj
        refine Or.inr ⟨{x,y}, Finset.card_le_two, fun p hp hd => ?_⟩
        obtain ⟨c,hc,_⟩ := background (good p hp)
        rcases hij c with h | h | h
        · exact big ⟨p,h ▸ hc⟩
        · exact Finset.disjoint_left.mp hd (by simp : x ∈ ({x,y} : Finset _)) (hc x (hx.trans h.symm))
        · exact Finset.disjoint_left.mp hd (by simp : y ∈ ({x,y} : Finset _)) (hc y (hy.trans h.symm))
      · exact missing b F a i (fun x => by specialize hij (b x); grind) big good
    · exact missing b F a j (fun x => by specialize hij (b x); grind) big good
  · rintro (⟨bit, hb⟩ | ⟨D, hD, hits⟩)
    · let b (x : Fin m) : Fin 3 := if bit x then 0 else 1
      refine ⟨b, fun p hp => build p 2 ?_ ?_⟩
      · have := hb p hp
        simp only [b]
        grind
      · intro x
        simp only [b]
        grind
    · have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
      have pad : ∃ u v : Fin m, D ⊆ {u,v} := by
        by_cases h : D.card = 2
        · obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp h
          exact ⟨u,v,fun _ hx => hx⟩
        · obtain ⟨u,hu⟩ := Finset.card_le_one_iff_subset_singleton.mp (show D.card ≤ 1 by omega)
          exact ⟨u,u,by simpa using hu⟩
      obtain ⟨u,v,hsub⟩ := pad
      let b (x : Fin m) : Fin 3 := if x = u then 0 else if x = v then 1 else 2
      refine ⟨b, fun p hp => ?_⟩
      obtain ⟨x,hx,hp'⟩ := Finset.not_disjoint_iff.mp (hits p hp)
      have h := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h hp'
      have hn := p.property.ne
      have hd : b p.val.1 ≠ b p.val.2 := by dsimp [b]; grind
      apply build p (b x) hd
      intro y hy
      simp only [b] at hy
      simp only [ends, Finset.mem_insert, Finset.mem_singleton]
      grind
