import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27754

private def val (A : ℕ → Bool) (l : ℕ) : Bool := (A (l / 2) != (l % 2 == 1))

private def goodB (A : ℕ → Bool) (C : List ℕ) : Bool := C.any (fun l => val A l) && C.any (fun l => !val A l)

private def naeL' (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

private def bad' (F : List (List ℕ)) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL' F A c

private def minl' (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL' F A d

private def relab (ρ e : ℕ → ℕ) (l : ℕ) : ℕ := 2 * ρ (l / 2) + (e (l / 2) + l % 2) % 2

private def relabel (ρ e : ℕ → ℕ) (F : List (List ℕ)) : List (List ℕ) := F.map (List.map (relab ρ e))

private def colourClause (w w' : ℕ) (b : Bool) (C : List ℕ) : List ℕ :=
  C.map (fun l => if l / 2 = w ∧ b then 2 * w' + l % 2 else l)

private def wclauses (Cl : List (List ℕ)) (w : ℕ) : List ℕ :=
  (List.range Cl.length).filter (fun d => (Cl.getD d []).any (fun l => l / 2 = w))

private def bips (Cl : List (List ℕ)) (w : ℕ) : List (List ℕ) :=
  ((wclauses Cl w).sublists).filter (fun S => decide (2 ≤ S.length ∧ S.length + 2 ≤ (wclauses Cl w).length))

private theorem getD_map' {α β : Type} [Inhabited α] (g : α → β) (l : List α) (i : ℕ) (d : β)
    (h : i < l.length) : (l.map g).getD i d = g (l.getD i default) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, List.getElem_eq_getD]

private theorem getD_relabel (ρ e : ℕ → ℕ) (F : List (List ℕ)) (c : ℕ) :
    (relabel ρ e F).getD c [] = (F.getD c []).map (relab ρ e) := by
  by_cases h : c < F.length
  · have hle : c < (F.map (List.map (relab ρ e))).length := by rw [List.length_map]; exact h
    rw [relabel, List.getD_eq_getElem _ _ hle, List.getElem_map, List.getElem_eq_getD]
  · have hge : F.length ≤ c := Nat.not_lt.mp h
    have hge' : (F.map (List.map (relab ρ e))).length ≤ c := by rw [List.length_map]; exact hge
    rw [relabel, List.getD_eq_default _ _ hge', List.getD_eq_default _ _ hge, List.map_nil]

private theorem len_le_of_sub {l S : List ℕ} (hS : S.Nodup) (hsub : ∀ d ∈ S, d ∈ l) : S.length ≤ l.length := by
  induction l generalizing S with
  | nil =>
    cases S with
    | nil => simp
    | cons b S' => exact absurd (hsub _ List.mem_cons_self) (by simp)
  | cons a l ih =>
    by_cases haS : a ∈ S
    · have hSe : (S.erase a).Nodup := hS.erase a
      have := ih hSe (fun d hd => by
        obtain ⟨hda, hdS⟩ := hS.mem_erase_iff.mp hd
        exact (List.mem_cons.mp (hsub d hdS)).resolve_left hda)
      rw [List.length_erase_of_mem haS] at this
      simp only [List.length_cons] at this ⊢
      omega
    · have := ih hS (fun d hd => (List.mem_cons.mp (hsub d hd)).resolve_left (fun h => haS (h ▸ hd)))
      simp only [List.length_cons] at this ⊢
      omega

private theorem len_one_more {l S : List ℕ} (hS : S.Nodup) (hsub : ∀ d ∈ S, d ∈ l) {x : ℕ} (hx : x ∈ l)
    (hxS : x ∉ S) : S.length + 1 ≤ l.length := by
  induction l generalizing S x with
  | nil => simp at hx
  | cons a l ih =>
    by_cases haS : a ∈ S
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (fun h => hxS (by rw [h]; exact haS))
      have hSe : (S.erase a).Nodup := hS.erase a
      have := ih hSe (fun d hd => by
        obtain ⟨hda, hdS⟩ := hS.mem_erase_iff.mp hd
        exact (List.mem_cons.mp (hsub d hdS)).resolve_left hda) hx' (fun h => hxS (List.mem_of_mem_erase h))
      rw [List.length_erase_of_mem haS] at this
      simp only [List.length_cons] at this ⊢
      omega
    · by_cases hxa : x = a
      · have := len_le_of_sub hS (fun d hd => (List.mem_cons.mp (hsub d hd)).resolve_left (fun h => haS (h ▸ hd)))
        simp only [List.length_cons]
        omega
      · have := ih hS (fun d hd => (List.mem_cons.mp (hsub d hd)).resolve_left (fun h => haS (h ▸ hd)))
          ((List.mem_cons.mp hx).resolve_left hxa) hxS
        simp only [List.length_cons] at this ⊢
        omega

private theorem len_two_more {l S : List ℕ} (hS : S.Nodup) (hsub : ∀ d ∈ S, d ∈ l) {x y : ℕ} (hx : x ∈ l)
    (hy : y ∈ l) (hxy : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) : S.length + 2 ≤ l.length := by
  induction l generalizing S x y with
  | nil => simp at hx
  | cons a l ih =>
    by_cases haS : a ∈ S
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (fun h => hxS (by rw [h]; exact haS))
      have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left (fun h => hyS (by rw [h]; exact haS))
      have hSe : (S.erase a).Nodup := hS.erase a
      have := ih hSe (fun d hd => by
        obtain ⟨hda, hdS⟩ := hS.mem_erase_iff.mp hd
        exact (List.mem_cons.mp (hsub d hdS)).resolve_left hda) hx' hy' hxy
        (fun h => hxS (List.mem_of_mem_erase h)) (fun h => hyS (List.mem_of_mem_erase h))
      rw [List.length_erase_of_mem haS] at this
      simp only [List.length_cons] at this ⊢
      omega
    · have hsub' : ∀ d ∈ S, d ∈ l := fun d hd =>
        (List.mem_cons.mp (hsub d hd)).resolve_left (fun h => haS (h ▸ hd))
      by_cases hxa : x = a
      · have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left (fun h => hxy (hxa.trans h.symm))
        have := len_one_more hS hsub' hy' hyS
        simp only [List.length_cons]
        omega
      · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left hxa
        by_cases hya : y = a
        · have := len_one_more hS hsub' hx' hxS
          simp only [List.length_cons]
          omega
        · have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left hya
          have := ih hS hsub' hx' hy' hxy hxS hyS
          simp only [List.length_cons] at this ⊢
          omega

private theorem len_two_of_mem {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    2 ≤ l.length := by
  have hsub : ∀ d ∈ ([x] : List ℕ), d ∈ l := fun d hd => by
    have hd' : d = x := List.mem_singleton.mp hd
    rw [hd']
    exact hx
  have := len_one_more (List.nodup_singleton x) hsub hy (fun h => hxy (List.mem_singleton.mp h).symm)
  simpa using this

private theorem relab_var (ρ e : ℕ → ℕ) (l : ℕ) (_he : e (l / 2) < 2) : relab ρ e l / 2 = ρ (l / 2) := by
  rw [relab]
  omega

private theorem relab_sgn (ρ e : ℕ → ℕ) (l : ℕ) : relab ρ e l % 2 = (e (l / 2) + l % 2) % 2 := by
  rw [relab]
  omega

private theorem naeL'_of_goodB {A : ℕ → Bool} {C : List ℕ} (h : goodB A C = true) {F : List (List ℕ)}
    {c : ℕ} (hC : F.getD c [] = C) : naeL' F A c := by
  simp only [goodB, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨l1, hl1, hv1⟩, l2, hl2, hv2⟩ := h
  obtain ⟨p, hp, hpl⟩ := List.getElem_of_mem hl1
  obtain ⟨q, hq, hql⟩ := List.getElem_of_mem hl2
  have hp' : p < (F.getD c []).length := by rw [hC]; exact hp
  have hq' : q < (F.getD c []).length := by rw [hC]; exact hq
  have e1 : (F.getD c []).getD p 0 = l1 := by rw [hC, List.getD_eq_getElem _ _ hp]; exact hpl
  have e2 : (F.getD c []).getD q 0 = l2 := by rw [hC, List.getD_eq_getElem _ _ hq]; exact hql
  have hv1' : val A l1 = true := hv1
  have hv2' : val A l2 = false := by simpa using hv2
  refine ⟨p, hp', q, hq', ?_⟩
  rw [e1, e2, hv1', hv2']
  simp

private theorem naeL'_congr {A A' : ℕ → Bool} {F : List (List ℕ)} {c : ℕ}
    (h : naeL' F A c)
    (hagree : ∀ r : ℕ, r < (F.getD c []).length → A ((F.getD c []).getD r 0 / 2) = A' ((F.getD c []).getD r 0 / 2)) :
    naeL' F A' c := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  refine ⟨p, hp, q, hq, ?_⟩
  simp only [val]
  rw [← hagree p hp, ← hagree q hq]
  exact hne

private theorem val_relab {A : ℕ → Bool} {ρ e : ℕ → ℕ} {l : ℕ} (he : e (l / 2) < 2) :
    val A (relab ρ e l) = val (fun v => (A (ρ v) != (e v == 1))) l := by
  have h1 : relab ρ e l / 2 = ρ (l / 2) := relab_var ρ e l he
  have h2 : relab ρ e l % 2 = (e (l / 2) + l % 2) % 2 := relab_sgn ρ e l
  have he' : e (l / 2) = 0 ∨ e (l / 2) = 1 := by
    have := Nat.mod_two_eq_zero_or_one (e (l / 2))
    omega
  have hs := Nat.mod_two_eq_zero_or_one l
  simp only [val, h1, h2]
  rcases he' with h0 | h0 <;> rcases hs with h1' | h1' <;>
    simp only [h0, h1'] <;> cases A (ρ (l / 2)) <;> decide

private theorem bad_relabel {ρ e : ℕ → ℕ} (he : ∀ v, e v < 2) {F : List (List ℕ)} (h : bad' F) :
    bad' (relabel ρ e F) := by
  rintro ⟨A, hA⟩
  refine h ⟨fun v => (A (ρ v) != (e v == 1)), fun c hc => ?_⟩
  have hclen : (relabel ρ e F).length = F.length := by simp [relabel]
  obtain ⟨p, hp, q, hq, hne⟩ := hA c (by rw [hclen]; exact hc)
  rw [getD_relabel] at hp hq hne
  rw [List.length_map] at hp hq
  rw [getD_map' _ _ p 0 hp, getD_map' _ _ q 0 hq, val_relab (he _), val_relab (he _)] at hne
  exact ⟨p, hp, q, hq, hne⟩

private theorem two_occ {Cp : List (List ℕ)} {v c0 p0 : ℕ}
    (hb : bad' Cp) (hm : minl' Cp) (hc0 : c0 < Cp.length) (hp0 : p0 < (Cp.getD c0 []).length)
    (hv0 : (Cp.getD c0 []).getD p0 0 / 2 = v) (hlen2 : 2 ≤ (Cp.getD c0 []).length)
    (honce : ∀ c p, c < Cp.length → p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 = v →
      c = c0 ∧ p = p0) : False := by
  obtain ⟨A, hA⟩ := hm c0 hc0
  obtain ⟨p1, hp1, hp1ne⟩ : ∃ p1 : ℕ, p1 < (Cp.getD c0 []).length ∧ p1 ≠ p0 := by
    by_cases h : p0 = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  have hv1 : (Cp.getD c0 []).getD p1 0 / 2 ≠ v := fun h => hp1ne (honce c0 p1 hc0 hp1 h).2
  refine hb ⟨fun x => if x = v then (!(val A ((Cp.getD c0 []).getD p1 0)) != (((Cp.getD c0 []).getD p0 0) % 2 == 1)) else A x,
    fun c hc => ?_⟩
  by_cases hcc : c = c0
  · subst hcc
    refine ⟨p0, hp0, p1, hp1, ?_⟩
    have e0 : val (fun x => if x = v then (!(val A ((Cp.getD c []).getD p1 0)) != (((Cp.getD c []).getD p0 0) % 2 == 1)) else A x)
        ((Cp.getD c []).getD p0 0) = !(val A ((Cp.getD c []).getD p1 0)) := by
      simp only [val, hv0]
      cases hv : val A ((Cp.getD c []).getD p1 0) <;> cases hs : ((Cp.getD c []).getD p0 0) % 2 == 1 <;> simp
    have e1 : val (fun x => if x = v then (!(val A ((Cp.getD c []).getD p1 0)) != (((Cp.getD c []).getD p0 0) % 2 == 1)) else A x)
        ((Cp.getD c []).getD p1 0) = val A ((Cp.getD c []).getD p1 0) := by
      simp only [val]
      rw [ite_eq_right hv1]
    rw [e0, e1]
    cases val A ((Cp.getD c []).getD p1 0) <;> simp
  · refine naeL'_congr (hA c hc hcc) ?_
    intro r hr
    have hv : (Cp.getD c []).getD r 0 / 2 ≠ v := fun h => hcc (honce c r hc hr h).1
    exact (ite_eq_right hv).symm

private theorem image_clause_eq {ρ e σ : ℕ → ℕ} {Cp Cl : List (List ℕ)} {n0 w' w v₂ : ℕ}
    (he : ∀ v, e v < 2)
    (h3 : ∀ d < n0, (Cl.getD d []).length = 3 ∧
      ∀ p < 3, ∀ q < 3, (Cl.getD d []).getD p 0 / 2 = (Cl.getD d []).getD q 0 / 2 → p = q)
    (hσ1 : ∀ c < Cp.length, σ c < n0)
    (hσ2 : ∀ c < Cp.length, (Cp.getD c []).map (relab ρ e) = Cl.getD (σ c) [])
    (hρv : ρ v₂ = w)
    (S : List ℕ) (hS : ∀ c < Cp.length, decide (σ c ∈ S) = true ↔ (Cp.getD c []).any (fun l => l / 2 = v₂) = true)
    (c : ℕ) (hc : c < Cp.length) :
    (relabel (fun v => if v = v₂ then w' else ρ v) e Cp).getD c [] =
      colourClause w w' (decide (σ c ∈ S)) (Cl.getD (σ c) []) := by
  have hlen3 : (Cp.getD c []).length = 3 := by
    have h := congrArg List.length (hσ2 c hc)
    rw [List.length_map] at h
    rw [h]
    exact (h3 _ (hσ1 c hc)).1
  have hCi : ∀ i : ℕ, i < (Cp.getD c []).length →
      (Cl.getD (σ c) []).getD i 0 = relab ρ e ((Cp.getD c []).getD i 0) := by
    intro i hi
    rw [← hσ2 c hc]
    exact getD_map' _ _ _ 0 hi
  rw [getD_relabel, colourClause]
  have hlenEq : ((Cp.getD c []).map (relab (fun v => if v = v₂ then w' else ρ v) e)).length =
      ((Cl.getD (σ c) []).map (fun l => if l / 2 = w ∧ decide (σ c ∈ S) then 2 * w' + l % 2 else l)).length := by
    rw [List.length_map, List.length_map, ← List.length_map (relab ρ e), hσ2 c hc]
  rw [List.ext_getElem hlenEq]
  intro i hi hi'
  have hiL : i < (Cp.getD c []).length := by simpa using hi
  have hiC : i < (Cl.getD (σ c) []).length := by simpa using hi'
  have hmem : (Cp.getD c []).getD i 0 ∈ Cp.getD c [] := by
    rw [List.getD_eq_getElem _ _ hiL]
    exact List.mem_of_getElem rfl
  have hi3 : i < 3 := by rw [hlen3] at hiL; exact hiL
  have hlv : relab ρ e ((Cp.getD c []).getD i 0) / 2 = ρ ((Cp.getD c []).getD i 0 / 2) :=
    relab_var ρ e _ (he _)
  have hsgn : relab ρ e ((Cp.getD c []).getD i 0) % 2 =
      (e ((Cp.getD c []).getD i 0 / 2) + (Cp.getD c []).getD i 0 % 2) % 2 := relab_sgn ρ e _
  rw [List.getElem_map, List.getElem_map, List.getElem_eq_getD 0, List.getElem_eq_getD 0, hCi i hiL]
  rw [relab]
  simp only [hlv, hsgn]
  by_cases hlv2 : (Cp.getD c []).getD i 0 / 2 = v₂
  · have htrue : decide (σ c ∈ S) = true :=
      (hS c hc).mpr (List.any_eq_true.mpr ⟨_, hmem, decide_eq_true hlv2⟩)
    rw [ite_eq_left hlv2, hlv2, hρv, htrue]
    simp
  · rw [ite_eq_right hlv2]
    by_cases hrw : ρ ((Cp.getD c []).getD i 0 / 2) = w
    · have hfalse : decide (σ c ∈ S) = false := by
        by_contra hcon
        have hcon' : decide (σ c ∈ S) ≠ false := hcon
        have htrue : decide (σ c ∈ S) = true := by
          cases hd : decide (σ c ∈ S) with
          | true => rfl
          | false => exact absurd hd hcon'
        obtain ⟨l', hl'mem, hl'v⟩ := List.any_eq_true.mp ((hS c hc).mp htrue)
        obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hl'mem
        have hi'L : i' < (Cp.getD c []).length := hi'
        have hi'3 : i' < 3 := by omega
        have hvar' : (Cl.getD (σ c) []).getD i' 0 / 2 = w := by
          rw [hCi i' hi'L, List.getD_eq_getElem _ _ hi'L, hi'eq]
          rw [relab_var ρ e l' (he _), of_decide_eq_true hl'v, hρv]
        have hvari : (Cl.getD (σ c) []).getD i 0 / 2 = w := by
          rw [hCi i hiL, relab_var ρ e _ (he _), hrw]
        have hii : i = i' := (h3 _ (hσ1 c hc)).2 i hi3 i' hi'3 (by rw [hvari, hvar'])
        have hlleq : l' = (Cp.getD c []).getD i 0 := by
          have h1 : (Cp.getD c []).getD i' 0 = l' := by
            rw [List.getD_eq_getElem _ _ hi'L]
            exact hi'eq
          rw [← h1, ← hii]
        exact hlv2 (by rw [← hlleq]; exact of_decide_eq_true hl'v)
      rw [hfalse]
      simp [relab]
    · rw [ite_eq_right (fun h => hrw h.1)]
      rfl

private def hd : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

private theorem hd_mem : ∀ {l : List ℕ}, l ≠ [] → hd l ∈ l
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [hd]

private def pieceOf (Cl Cp : List (List ℕ)) (ρ σ : ℕ → ℕ) (v : ℕ) : List ℕ :=
  (wclauses Cl (ρ v)).filter (fun d => (List.range Cp.length).any (fun c =>
    ((Cp.getD c []).any fun l => decide (l / 2 = v)) = true ∧ σ c = d))

private theorem no_fold {n n0 : ℕ} (Cl : List (List ℕ)) (hn0 : Cl.length = n0)
    (hvar : ∀ d < n0, ∀ l ∈ Cl.getD d [], l / 2 < n)
    (h3 : ∀ d < n0, (Cl.getD d []).length = 3 ∧
      ∀ p < 3, ∀ q < 3, (Cl.getD d []).getD p 0 / 2 = (Cl.getD d []).getD q 0 / 2 → p = q)
    {delWit : ℕ → ℕ}
    (hdel : ((List.range n0).all fun d => decide (∀ d' < n0, d' ≠ d →
      goodB (fun v => (delWit d).testBit v) (Cl.getD d' []) = true)) = true)
    {T : ℕ → List (List ℕ × List ℕ)}
    (hT : ((List.range n).all fun w => (bips Cl w).all (fun S =>
      match (T w).lookup S with
      | some X => decide (∀ d < n0, goodB (fun v => (X.getD (v / 64) 0).testBit (v % 64))
          (colourClause w (w + n0) (decide (d ∈ S)) (Cl.getD d [])) = true)
      | none => true)) = true)
    (Ms : List ℕ)
    (hM : ∀ w < n, ((((bips Cl w).filter (fun S => (T w).lookup S = none)).map hd).toFinset).card = Ms.getD w 0)
    (hcount : ∑ w ∈ Finset.range n, max 1 (Ms.getD w 0) < n0)
    {Cp : List (List ℕ)} {ρ e : ℕ → ℕ} (he : ∀ v, e v < 2)
    (_hsq1 : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 < Cp.length)
    (hsq2 : ∀ v < Cp.length, ∃ c < Cp.length, ∃ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 = v)
    (hb : bad' Cp) (hm : minl' Cp)
    (honto : ∀ c < Cp.length, ∃ d < n0, (Cp.getD c []).map (relab ρ e) = Cl.getD d [])
    (hlen : Cp.length ≤ n0) : False := by
  classical

  have hex : ∀ c : ℕ, ∃ d : ℕ, d < n0 ∧ ((Cp.getD c []).map (relab ρ e) = Cl.getD d [] ∨ Cp.length ≤ c) := by
    intro c
    by_cases hc : c < Cp.length
    · obtain ⟨d, hd, hmap⟩ := honto c hc
      exact ⟨d, hd, Or.inl hmap⟩
    · exact ⟨0, by omega, Or.inr (by omega)⟩
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℕ → ℕ, (∀ c < Cp.length, σ c < n0) ∧
      (∀ c < Cp.length, (Cp.getD c []).map (relab ρ e) = Cl.getD (σ c) []) := by
    refine ⟨fun c => Classical.choose (hex c), fun c hc => (Classical.choose_spec (hex c)).1, fun c hc => ?_⟩
    exact (Classical.choose_spec (hex c)).2.resolve_right
      (fun h => absurd (Nat.lt_of_lt_of_le hc h) (Nat.lt_irrefl c))

  have hRb : bad' (relabel ρ e Cp) := bad_relabel he hb
  have hRlen : (relabel ρ e Cp).length = Cp.length := by simp [relabel]
  have hRget : ∀ c < Cp.length, (relabel ρ e Cp).getD c [] = Cl.getD (σ c) [] := by
    intro c hc
    rw [getD_relabel, hσ2 c hc]

  have hcover : ∀ d < n0, ∃ c < Cp.length, σ c = d := by
    intro d hd
    by_contra hcon
    have hcon' : ∀ c < Cp.length, σ c ≠ d := fun c hc h => hcon ⟨c, hc, h⟩
    refine hRb ⟨fun v => (delWit d).testBit v, fun c hc => ?_⟩
    have hcc : c < Cp.length := by rw [← hRlen]; exact hc
    have hgood : goodB (fun v => (delWit d).testBit v) (Cl.getD (σ c) []) = true :=
      of_decide_eq_true (List.all_eq_true.mp hdel d (List.mem_range.mpr hd)) (σ c) (hσ1 c hcc)
        (fun h => hcon' c hcc h)
    exact naeL'_of_goodB hgood (hRget c hcc)

  have hn0k : n0 ≤ Cp.length := by
    have h := Finset.card_le_card_of_surjOn σ (t := Finset.range n0) (fun d hd => by
      obtain ⟨c, hc, hsc⟩ := hcover d (Finset.mem_range.mp hd)
      exact ⟨c, Finset.mem_range.mpr hc, hsc⟩)
    simpa using h
  have hk : Cp.length = n0 := le_antisymm hlen hn0k
  have hinj : ∀ c₁ c₂, c₁ < Cp.length → c₂ < Cp.length → σ c₁ = σ c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 heq
    by_contra hne
    have h2' : c₂ ∈ Finset.range n0 := by
      rw [Finset.mem_range, ← hk]
      exact h2
    have hc : (Finset.range n0).card ≤ ((Finset.range n0).erase c₂).card :=
      Finset.card_le_card_of_surjOn σ (t := Finset.range n0) (fun y hy => by
        obtain ⟨c, hclt, hsc⟩ := hcover y (Finset.mem_range.mp hy)
        by_cases hc2 : c = c₂
        · refine ⟨c₁, Finset.mem_erase.mpr ⟨hne, by rw [Finset.mem_range, ← hk]; exact h1⟩, ?_⟩
          rw [hc2] at hsc
          exact heq.trans hsc
        · exact ⟨c, Finset.mem_erase.mpr ⟨hc2, by rw [Finset.mem_range, ← hk]; exact hclt⟩, hsc⟩)
    rw [Finset.card_erase_of_mem h2', Finset.card_range] at hc
    omega
  have hρlt : ∀ v < Cp.length, ρ v < n := by
    intro v hv
    obtain ⟨c, hc, p, hp, hvp⟩ := hsq2 v hv
    have hmem : relab ρ e ((Cp.getD c []).getD p 0) ∈ Cl.getD (σ c) [] := by
      rw [← hσ2 c hc]
      exact List.mem_map_of_mem (List.mem_of_getElem (List.getD_eq_getElem _ _ hp).symm)
    have hlt := hvar (σ c) (hσ1 c hc) _ hmem
    rwa [relab_var ρ e _ (he _), hvp] at hlt

  have hlen3 : ∀ c < Cp.length, (Cp.getD c []).length = 3 := by
    intro c hc
    have h := congrArg List.length (hσ2 c hc)
    rw [List.length_map] at h
    rw [h]
    exact (h3 _ (hσ1 c hc)).1
  have hCi : ∀ c < Cp.length, ∀ i : ℕ, i < (Cp.getD c []).length →
      (Cl.getD (σ c) []).getD i 0 = relab ρ e ((Cp.getD c []).getD i 0) := by
    intro c hc i hi
    rw [← hσ2 c hc]
    exact getD_map' _ _ _ 0 hi
  have hdistinct : ∀ c p q, c < Cp.length → p < (Cp.getD c []).length → q < (Cp.getD c []).length →
      (Cp.getD c []).getD p 0 / 2 = (Cp.getD c []).getD q 0 / 2 → p = q := by
    intro c p q hc hp hq heq
    have hp3 : p < 3 := by rw [hlen3 c hc] at hp; exact hp
    have hq3 : q < 3 := by rw [hlen3 c hc] at hq; exact hq
    refine (h3 _ (hσ1 c hc)).2 p hp3 q hq3 ?_
    rw [hCi c hc p hp, hCi c hc q hq, relab_var ρ e _ (he _), relab_var ρ e _ (he _), heq]

  have htwo : ∀ v < Cp.length, ∃ c₁ c₂, c₁ < Cp.length ∧ c₂ < Cp.length ∧ c₁ ≠ c₂ ∧
      ((Cp.getD c₁ []).any (fun l => l / 2 = v) = true) ∧ ((Cp.getD c₂ []).any (fun l => l / 2 = v) = true) := by
    intro v hv
    obtain ⟨c0, hc0, p0, hp0, hv0⟩ := hsq2 v hv
    have hany : ∀ c p, c < Cp.length → p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 = v →
        (Cp.getD c []).any (fun l => l / 2 = v) = true := by
      intro c p hc hp hvp
      exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem (List.getD_eq_getElem _ _ hp).symm, decide_eq_true hvp⟩
    by_contra hcon
    have hcon' : ∀ c₁ c₂, c₁ < Cp.length → c₂ < Cp.length → c₁ ≠ c₂ →
        (Cp.getD c₁ []).any (fun l => l / 2 = v) = true → (Cp.getD c₂ []).any (fun l => l / 2 = v) = true → False :=
      fun c₁ c₂ h1 h2 hne h1' h2' => hcon ⟨c₁, c₂, h1, h2, hne, h1', h2'⟩
    have honce : ∀ c p, c < Cp.length → p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 = v →
        c = c0 ∧ p = p0 := by
      intro c p hc hp hvp
      by_contra hne
      by_cases hcc : c = c0
      · rw [hcc] at hp hvp
        exact hne ⟨hcc, hdistinct c0 p p0 hc0 hp hp0 (hvp.trans hv0.symm)⟩
      · exact hcon' c c0 hc hc0 hcc (hany c p hc hp hvp) (hany c0 p0 hc0 hp0 hv0)
    exact two_occ hb hm hc0 hp0 hv0 (by rw [hlen3 c0 hc0]; omega) honce

  have hwcl : ∀ v < Cp.length, ∀ c < Cp.length, ((Cp.getD c []).any fun l => decide (l / 2 = v)) = true →
      σ c ∈ wclauses Cl (ρ v) := by
    intro v hv c hc hany
    rw [wclauses, List.mem_filter]
    refine ⟨List.mem_range.mpr (by rw [hn0]; exact hσ1 c hc), ?_⟩
    rw [← hσ2 c hc]
    obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨relab ρ e l, List.mem_map_of_mem hl, ?_⟩
    simp only [relab_var ρ e l (he _), of_decide_eq_true hlv]
    rfl
  have hPiff : ∀ v < Cp.length, ∀ c < Cp.length,
      (σ c ∈ pieceOf Cl Cp ρ σ v ↔ ((Cp.getD c []).any fun l => decide (l / 2 = v)) = true) := by
    intro v hv c hc
    rw [pieceOf, List.mem_filter]
    constructor
    · intro h
      obtain ⟨c', hc'mem, hc'both⟩ := List.any_eq_true.mp h.2
      obtain ⟨hc'any, hc'σ⟩ := of_decide_eq_true hc'both
      have hc'lt : c' < Cp.length := List.mem_range.mp hc'mem
      have hc'c : c' = c := hinj c' c hc'lt hc hc'σ
      subst hc'c
      exact hc'any
    · intro hany
      refine ⟨hwcl v hv c hc hany, ?_⟩
      exact List.any_eq_true.mpr ⟨c, List.mem_range.mpr hc, decide_eq_true ⟨hany, rfl⟩⟩
  have hPnd : ∀ v, (pieceOf Cl Cp ρ σ v).Nodup := by
    intro v
    rw [pieceOf, wclauses]
    exact List.Nodup.filter _ (List.Nodup.filter _ (l := List.range Cl.length) List.nodup_range)
  have hPin : ∀ v d, d ∈ pieceOf Cl Cp ρ σ v → d ∈ wclauses Cl (ρ v) := by
    intro v d hd
    rw [pieceOf, List.mem_filter] at hd
    exact hd.1
  have hPex : ∀ v d, d ∈ pieceOf Cl Cp ρ σ v → ∃ c < Cp.length,
      ((Cp.getD c []).any fun l => decide (l / 2 = v)) = true ∧ σ c = d := by
    intro v d hd
    rw [pieceOf, List.mem_filter] at hd
    obtain ⟨c', hc'mem, hc'both⟩ := List.any_eq_true.mp hd.2
    obtain ⟨hc'any, hc'σ⟩ := of_decide_eq_true hc'both
    exact ⟨c', List.mem_range.mp hc'mem, hc'any, hc'σ⟩
  have hP2 : ∀ v < Cp.length, 2 ≤ (pieceOf Cl Cp ρ σ v).length := by
    intro v hv
    obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂, hany₁, hany₂⟩ := htwo v hv
    exact len_two_of_mem ((hPiff v hv c₁ hc₁).mpr hany₁) ((hPiff v hv c₂ hc₂).mpr hany₂)
      (fun h => hc₁₂ (hinj c₁ c₂ hc₁ hc₂ h))
  have hPne : ∀ v < Cp.length, pieceOf Cl Cp ρ σ v ≠ [] := fun v hv =>
    List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two (hP2 v hv))

  have hPdisj : ∀ v v', v ≠ v' → v < Cp.length → v' < Cp.length → ρ v = ρ v' →
      ∀ d ∈ pieceOf Cl Cp ρ σ v, d ∉ pieceOf Cl Cp ρ σ v' := by
    intro v v' hvne hv hv' hρ d hd hd'
    obtain ⟨c, hc, hcv, hcd⟩ := hPex v d hd
    obtain ⟨c', hc', hc'v', hc'd⟩ := hPex v' d hd'
    have hcc : c = c' := hinj c c' hc hc' (hcd.trans hc'd.symm)
    subst hcc
    obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hcv
    obtain ⟨l', hl', hlv'⟩ := List.any_eq_true.mp hc'v'
    obtain ⟨p, hp, hpl⟩ := List.getElem_of_mem hl
    obtain ⟨q, hq, hql⟩ := List.getElem_of_mem hl'
    have hpval : (Cp.getD c []).getD p 0 = l := by rw [List.getD_eq_getElem _ _ hp]; exact hpl
    have hqval : (Cp.getD c []).getD q 0 = l' := by rw [List.getD_eq_getElem _ _ hq]; exact hql
    have hll : l ≠ l' := fun h => hvne (by rw [← of_decide_eq_true hlv, ← of_decide_eq_true hlv', h])
    have hpq : p ≠ q := by
      intro h
      rw [h] at hpval
      exact hll (hpval.symm.trans hqval)
    have hp3 : p < 3 := by rw [hlen3 c hc] at hp; exact hp
    have hq3 : q < 3 := by rw [hlen3 c hc] at hq; exact hq
    apply hpq
    refine (h3 _ (hσ1 c hc)).2 p hp3 q hq3 ?_
    rw [hCi c hc p hp, hCi c hc q hq, hpval, hqval, relab_var ρ e l (he _), relab_var ρ e l' (he _),
      of_decide_eq_true hlv, of_decide_eq_true hlv', hρ]

  have hPinb : ∀ v < Cp.length, (∃ v', v' < Cp.length ∧ v' ≠ v ∧ ρ v' = ρ v) →
      pieceOf Cl Cp ρ σ v ∈ bips Cl (ρ v) := by
    intro v hv ⟨v', hv', hne, hρ⟩
    obtain ⟨c₃, c₄, hc₃, hc₄, hc₃₄, hany₃, hany₄⟩ := htwo v' hv'
    have hmem3 : σ c₃ ∈ pieceOf Cl Cp ρ σ v' := (hPiff v' hv' c₃ hc₃).mpr hany₃
    have hmem4 : σ c₄ ∈ pieceOf Cl Cp ρ σ v' := (hPiff v' hv' c₄ hc₄).mpr hany₄
    have hn3 : σ c₃ ∉ pieceOf Cl Cp ρ σ v := fun h => hPdisj v' v hne hv' hv hρ _ hmem3 h
    have hn4 : σ c₄ ∉ pieceOf Cl Cp ρ σ v := fun h => hPdisj v' v hne hv' hv hρ _ hmem4 h
    have hw3 : σ c₃ ∈ wclauses Cl (ρ v) := by rw [← hρ]; exact hwcl v' hv' c₃ hc₃ hany₃
    have hw4 : σ c₄ ∈ wclauses Cl (ρ v) := by rw [← hρ]; exact hwcl v' hv' c₄ hc₄ hany₄
    have hcomp : (pieceOf Cl Cp ρ σ v).length + 2 ≤ (wclauses Cl (ρ v)).length :=
      len_two_more (hPnd v) (hPin v) hw3 hw4 (fun h => hc₃₄ (hinj c₃ c₄ hc₃ hc₄ h)) hn3 hn4
    rw [bips, List.mem_filter]
    refine ⟨?_, decide_eq_true ⟨hP2 v hv, hcomp⟩⟩
    rw [List.mem_sublists, pieceOf]
    exact List.filter_sublist

  have hPbad : ∀ v < Cp.length, ∀ A : ℕ → Bool, (∀ d < n0, goodB A
      (colourClause (ρ v) (ρ v + n0) (decide (d ∈ pieceOf Cl Cp ρ σ v)) (Cl.getD d [])) = true) → False := by
    intro v hv A hAgood
    have hGb : bad' (relabel (fun u => if u = v then ρ v + n0 else ρ u) e Cp) := bad_relabel he hb
    refine hGb ⟨A, fun c hc => ?_⟩
    have hclen : c < Cp.length := by
      have h1 : (relabel (fun u => if u = v then ρ v + n0 else ρ u) e Cp).length = Cp.length := by
        simp [relabel]
      rw [h1] at hc
      exact hc
    exact naeL'_of_goodB (hAgood (σ c) (hσ1 c hclen))
      (image_clause_eq he h3 hσ1 hσ2 rfl (pieceOf Cl Cp ρ σ v)
        (fun c hc => (decide_eq_true_iff).trans (hPiff v hv c hc)) c hclen)

  have hCpos : ∀ w < n, ((Finset.range Cp.length).filter (fun u => ρ u = w)).card ≤ max 1 (Ms.getD w 0) := by
    intro w hw
    by_cases hcard : 2 ≤ ((Finset.range Cp.length).filter (fun u => ρ u = w)).card
    · have hlt : 1 < ((Finset.range Cp.length).filter (fun u => ρ u = w)).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
      have hMw : ∀ v ∈ (Finset.range Cp.length).filter (fun u => ρ u = w), hd (pieceOf Cl Cp ρ σ v) ∈
          (((bips Cl w).filter (fun S => (T w).lookup S = none)).map hd).toFinset := by
        intro v hv
        have hvlt : v < Cp.length := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        have hvr : ρ v = w := (Finset.mem_filter.mp hv).2
        obtain ⟨v', hv', hne⟩ : ∃ v', v' ∈ (Finset.range Cp.length).filter (fun u => ρ u = w) ∧ v' ≠ v := by
          by_cases hav : a = v
          · exact ⟨b, hb, by rw [← hav]; exact hab.symm⟩
          · exact ⟨a, ha, hav⟩
        have hv'lt : v' < Cp.length := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
        have hvr'' : ρ v' = ρ v := by rw [hvr, (Finset.mem_filter.mp hv').2]
        have hin : pieceOf Cl Cp ρ σ v ∈ bips Cl (ρ v) := hPinb v hvlt ⟨v', hv'lt, hne, hvr''⟩
        have hnone : (T (ρ v)).lookup (pieceOf Cl Cp ρ σ v) = none := by
          cases hl : (T (ρ v)).lookup (pieceOf Cl Cp ρ σ v) with
          | none => rfl
          | some X =>
            have hall := List.all_eq_true.mp (List.all_eq_true.mp hT (ρ v) (List.mem_range.mpr (hρlt v hvlt)))
              _ hin
            rw [hl] at hall
            exact absurd (of_decide_eq_true hall) (hPbad v hvlt (fun v => (X.getD (v / 64) 0).testBit (v % 64)))
        rw [hvr] at hnone hin
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hin, decide_eq_true hnone⟩))
      have hinj : Set.InjOn (fun v => hd (pieceOf Cl Cp ρ σ v))
          ↑((Finset.range Cp.length).filter (fun u => ρ u = w)) := by
        intro x hx y hy hxy
        have hxlt : x < Cp.length := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        have hylt : y < Cp.length := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have hρxy : ρ x = ρ y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        by_contra hne
        have hmemx : hd (pieceOf Cl Cp ρ σ x) ∈ pieceOf Cl Cp ρ σ x := hd_mem (hPne x hxlt)
        have hxy' : hd (pieceOf Cl Cp ρ σ x) = hd (pieceOf Cl Cp ρ σ y) := hxy
        have hmemy : hd (pieceOf Cl Cp ρ σ x) ∈ pieceOf Cl Cp ρ σ y := by
          rw [hxy']
          exact hd_mem (hPne y hylt)
        exact hPdisj x y hne hxlt hylt hρxy _ hmemx hmemy
      have hcard' := Finset.card_le_card_of_injOn (fun v => hd (pieceOf Cl Cp ρ σ v))
        (s := (Finset.range Cp.length).filter (fun u => ρ u = w))
        (t := (((bips Cl w).filter (fun S => (T w).lookup S = none)).map hd).toFinset)
        (fun v hv => hMw v hv) hinj
      rw [hM w hw] at hcard'
      omega
    · have h1 : ((Finset.range Cp.length).filter (fun u => ρ u = w)).card ≤ 1 := by omega
      omega

  have hmaps : Set.MapsTo ρ ↑(Finset.range Cp.length) ↑(Finset.range n) := fun v hv =>
    Finset.mem_range.mpr (hρlt v (Finset.mem_range.mp hv))
  have hsum : (Finset.range Cp.length).card =
      ∑ w ∈ Finset.range n, ((Finset.range Cp.length).filter (fun u => ρ u = w)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∑ w ∈ Finset.range n, ((Finset.range Cp.length).filter (fun u => ρ u = w)).card ≤
      ∑ w ∈ Finset.range n, max 1 (Ms.getD w 0) := Finset.sum_le_sum (fun w hw => hCpos w (Finset.mem_range.mp hw))
  rw [Finset.card_range] at hsum
  have hsum' : n0 = ∑ w ∈ Finset.range n, ((Finset.range Cp.length).filter (fun u => ρ u = w)).card := by
    rw [← hk]
    exact hsum
  omega

private def delWit : ℕ → ℕ := fun d => [493693333, 529997643, 93077572, 529865579, 443791251, 534187927, 529799531, 455712539, 226238596, 225190020, 500635587, 456366019, 520998747, 535273241, 36233380, 438935339, 527247761, 443793299, 510898051, 523036819, 493691268, 529866603, 460560323, 327438457, 493693329, 529865067, 477046148, 319623529, 523086211, 534191899, 535678871, 533143321, 455974683, 583790, 485682839, 476915076, 520986395, 439598955, 511160195].getD d 0

private def T : ℕ → List (List ℕ × List ℕ) := fun w => [[], [([27, 31], [2199019527961]), ([13, 31], [2199021657881]), ([13, 27], [2199021657881]), ([13, 27, 31], [2199021657881]), ([8, 31], [2198710526084]), ([8, 27], [2198712623236]), ([8, 27, 31], [2198710526084]), ([8, 13], [2198930167712]), ([8, 13, 31], [2198930167712]), ([8, 13, 27], [2198930167713]), ([8, 13, 27, 31], [2198930167713]), ([4, 31], [2199019527961]), ([4, 27], [2198880929881]), ([4, 27, 31], [2199019527961]), ([4, 13], [2199021657881]), ([4, 13, 31], [2199021657881]), ([4, 13, 27], [2199021657881]), ([4, 13, 27, 31], [2199021657881]), ([4, 8], [2198847966556]), ([4, 8, 31], [2198982184284]), ([4, 8, 27], [2198913759721]), ([4, 8, 27, 31], [2198909563361]), ([4, 8, 13], [2198498502908]), ([4, 8, 13, 31], [2198529564264]), ([4, 8, 13, 27], [2198498502884]), ([0, 31], [2199019527961]), ([0, 27], [2198963300773]), ([0, 27, 31], [2199019527961]), ([0, 13], [2199021657881]), ([0, 13, 31], [2199021657881]), ([0, 13, 27], [2199021657881]), ([0, 13, 27, 31], [2199021657881]), ([0, 8], [2198981126549]), ([0, 8, 31], [2198986378525]), ([0, 8, 27], [2198976930245]), ([0, 8, 27, 31], [2198986378525]), ([0, 8, 13], [2198946944913]), ([0, 8, 13, 31], [2198946944913]), ([0, 8, 13, 27], [2198930167713]), ([0, 4], [2198980077973]), ([0, 4, 31], [2199019527961]), ([0, 4, 27], [2198963300773]), ([0, 4, 27, 31], [2199019527961]), ([0, 4, 13], [1099198898310]), ([0, 4, 13, 31], [1099200995462]), ([0, 4, 13, 27], [1099198898310]), ([0, 4, 8], [2198981126549]), ([0, 4, 8, 31], [2198982184285]), ([0, 4, 8, 27], [2198976932293]), ([0, 4, 8, 13], [2198498502909])], [], [], [], [([21, 32], [35184140214673]), ([7, 32], [35184291190528]), ([7, 21], [35184207257745]), ([1, 32], [35184365215563]), ([1, 21], [35183912181956]), ([1, 7], [35184365084491])], [([29, 37], [70368741498651]), ([22, 37], [70368526932281]), ([22, 29], [70368737304347]), ([22, 29, 37], [70368737304347]), ([14, 37], [70368596123793]), ([14, 29], [70368623796015]), ([14, 29, 37], [70368601849873]), ([14, 22], [70368275226660]), ([14, 22, 37], [70368300384260]), ([14, 22, 29], [70368275226660]), ([14, 22, 29, 37], [70368300384260]), ([4, 37], [70368667867011]), ([4, 29], [70368741498651]), ([4, 29, 37], [70368741498651]), ([4, 22], [70368378401443]), ([4, 22, 37], [70368526930233]), ([4, 22, 29], [70368737304347]), ([4, 22, 29, 37], [70368737304347]), ([4, 14], [70368243540132]), ([4, 14, 37], [70368667867011]), ([4, 14, 29], [70368741496579]), ([4, 14, 29, 37], [70368741496579]), ([4, 14, 22], [70368275226660]), ([4, 14, 22, 37], [70368300384260]), ([4, 14, 22, 29], [70368275226660]), ([2, 37], [35183903137892]), ([2, 29], [35183928295492]), ([2, 29, 37], [35183903137892]), ([2, 22], [70368579348665]), ([2, 22, 37], [70368528754873]), ([2, 22, 29], [70368737304347]), ([2, 22, 29, 37], [35183871451364]), ([2, 14], [70368651100075]), ([2, 14, 37], [70368533014969]), ([2, 14, 29], [70368623796015]), ([2, 14, 29, 37], [70368601851929]), ([2, 14, 22], [70368511977913]), ([2, 14, 22, 37], [70368568888604]), ([2, 14, 22, 29], [70368619601711]), ([2, 4], [35183928295492]), ([2, 4, 37], [35183903137892]), ([2, 4, 29], [35183928295492]), ([2, 4, 29, 37], [35183903137892]), ([2, 4, 22], [70368349632422]), ([2, 4, 22, 37], [70368526930233]), ([2, 4, 22, 29], [70368737304347]), ([2, 4, 14], [70368651097987]), ([2, 4, 14, 37], [70368676255619]), ([2, 4, 14, 29], [70368623793967]), ([2, 4, 14, 22], [70368283615396])], [([11, 29], [140737485676315]), ([10, 29], [140737395277595]), ([10, 11], [140737260415289]), ([2, 29], [140737481480003]), ([2, 11], [140737451988806]), ([2, 10], [140737407850307])], [([23, 34], [140737176740228]), ([9, 23], [281474767278201]), ([9, 23, 34], [281474969705067]), ([6, 34], [281474925588119]), ([6, 23], [281474491847275]), ([6, 23, 34], [140737176674692]), ([6, 9], [281474665095300]), ([6, 9, 34], [281474962926225]), ([6, 9, 23], [281474962926225]), ([3, 34], [281474973977751]), ([3, 23], [281474924702868]), ([3, 23, 34], [140737176740228]), ([3, 9], [281474665029764]), ([3, 9, 34], [281474924702868]), ([3, 9, 23], [281474924702868]), ([3, 6], [281474480465556]), ([3, 6, 34], [281474925522071]), ([3, 6, 9], [281474665095300])], [], [([21, 35], [562949893465508]), ([20, 35], [1125899689595240]), ([20, 21], [1125899710570916]), ([20, 21, 35], [1125899747870745]), ([19, 35], [562949757150468]), ([19, 21], [1125899893074323]), ([19, 21, 35], [562949757150500]), ([19, 20], [1125899863662980]), ([19, 20, 35], [1125899497259206]), ([19, 20, 21], [1125899846885796]), ([19, 20, 21, 35], [1125899854833812]), ([11, 35], [562949893465476]), ([11, 21], [1125899746271633]), ([11, 21, 35], [562949893465508]), ([11, 20], [1125899863662980]), ([11, 20, 35], [1125899689595240]), ([11, 20, 21], [1125899710570788]), ([11, 20, 21, 35], [1125899747870745]), ([11, 19], [1125899897202835]), ([11, 19, 35], [562949757150596]), ([11, 19, 21], [1125899897268627]), ([11, 19, 21, 35], [562949757150628]), ([11, 19, 20], [1125899863662980]), ([11, 19, 20, 35], [1125899467899078]), ([11, 19, 20, 21], [1125899846885796]), ([3, 35], [562949893465476]), ([3, 21], [1125899893058435]), ([3, 21, 35], [562949893465508]), ([3, 20], [1125899710570916]), ([3, 20, 35], [1125899899837291]), ([3, 20, 21], [1125899710570916]), ([3, 20, 21, 35], [1125899826271171]), ([3, 19], [1125899899837291]), ([3, 19, 35], [562949757150468]), ([3, 19, 21], [1125899893058435]), ([3, 19, 21, 35], [562949757150500]), ([3, 19, 20], [1125899899837291]), ([3, 19, 20, 35], [1125899899837291]), ([3, 19, 20, 21], [1125899846885796]), ([3, 11], [1125899899837291]), ([3, 11, 35], [562949893465476]), ([3, 11, 21], [1125899897252739]), ([3, 11, 21, 35], [562949893465508]), ([3, 11, 20], [1125899710570788]), ([3, 11, 20, 35], [1125899899837291]), ([3, 11, 20, 21], [1125899710570788]), ([3, 11, 19], [1125899899837291]), ([3, 11, 19, 35], [562949757150596]), ([3, 11, 19, 21], [1125899897252739]), ([3, 11, 19, 20], [1125899899837291])], [], [([24, 36], [4503599534223251]), ([23, 36], [4503599534288791]), ([23, 24], [4503599584192913]), ([23, 24, 36], [4503599534288787]), ([17, 36], [4503599417933945]), ([17, 24], [4503599584190865]), ([17, 24, 36], [4503599434719353]), ([17, 23], [4503599452079452]), ([17, 23, 36], [4503599133673070]), ([17, 23, 24], [4503599584190865]), ([17, 23, 24, 36], [4503599100092646]), ([10, 36], [4503599534223255]), ([10, 24], [4503599584192913]), ([10, 24, 36], [4503599534288803]), ([10, 23], [4503599395236153]), ([10, 23, 36], [4503599534288803]), ([10, 23, 24], [4503599584192913]), ([10, 23, 24, 36], [4503599534288803]), ([10, 17], [4503599485042777]), ([10, 17, 36], [4503599417933945]), ([10, 17, 24], [4503599584190865]), ([10, 17, 24, 36], [4503599412273529]), ([10, 17, 23], [4503599412011385]), ([10, 17, 23, 36], [4503599411945849]), ([10, 17, 23, 24], [4503599584190865]), ([5, 36], [4503599624687511]), ([5, 24], [4503599624687507]), ([5, 24, 36], [4503599624687507]), ([5, 23], [4503599624687511]), ([5, 23, 36], [4503599624687511]), ([5, 23, 24], [4503599624687507]), ([5, 23, 24, 36], [4503599624687507]), ([5, 17], [4503599611481887]), ([5, 17, 36], [4503599591131079]), ([5, 17, 24], [4503599611481883]), ([5, 17, 24, 36], [4503599591131075]), ([5, 17, 23], [4503599611481887]), ([5, 17, 23, 36], [4503599591131079]), ([5, 17, 23, 24], [4503599611481883]), ([5, 10], [4503599611481863]), ([5, 10, 36], [4503599559446407]), ([5, 10, 24], [4503599611481859]), ([5, 10, 24, 36], [4503599559446403]), ([5, 10, 23], [4503599611481863]), ([5, 10, 23, 36], [4503599534288807]), ([5, 10, 23, 24], [4503599611481859]), ([5, 10, 17], [4503599611481887]), ([5, 10, 17, 36], [4503599417933945]), ([5, 10, 17, 24], [4503599611481883]), ([5, 10, 17, 23], [4503599611481887])], [([33, 35], [583790]), ([16, 35], [9007199220373447]), ([16, 33], [9007199219994519]), ([16, 33, 35], [9007199219556121]), ([15, 35], [4503599584191876]), ([15, 33], [714862]), ([15, 33, 35], [9007199227944729]), ([15, 16], [4503599345705092]), ([15, 16, 35], [9007198997434745]), ([15, 16, 33], [9007199219994519]), ([15, 16, 33, 35], [9007199202778908]), ([12, 35], [9007199037510009]), ([12, 33], [9007199245127060]), ([12, 33, 35], [9007199244721945]), ([12, 16], [9007199245160340]), ([12, 16, 35], [9007199037212779]), ([12, 16, 33], [9007199245160340]), ([12, 16, 33, 35], [9007199039312249]), ([12, 15], [4503599324471428]), ([12, 15, 35], [9007199020718393]), ([12, 15, 33], [9007199245127060]), ([12, 15, 33, 35], [9007199227942801]), ([12, 15, 16], [4503599345705092]), ([12, 15, 16, 35], [9007199087872313]), ([12, 15, 16, 33], [9007199245160340]), ([5, 35], [9007199252058007]), ([5, 33], [583790]), ([5, 33, 35], [583790]), ([5, 16], [9007199245143956]), ([5, 16, 35], [9007199218503623]), ([5, 16, 33], [9007199245143956]), ([5, 16, 33, 35], [9007198951833732]), ([5, 15], [9007199251926935]), ([5, 15, 35], [9007199226892179]), ([5, 15, 33], [714862]), ([5, 15, 33, 35], [9007199245109649]), ([5, 15, 16], [9007199245143956]), ([5, 15, 16, 35], [9007199203594135]), ([5, 15, 16, 33], [9007199245143956]), ([5, 12], [9007199243062679]), ([5, 12, 35], [9007199243669399]), ([5, 12, 33], [9007199245127060]), ([5, 12, 33, 35], [9007198973067396]), ([5, 12, 16], [9007199245160340]), ([5, 12, 16, 35], [9007199037212779]), ([5, 12, 16, 33], [9007199211554180]), ([5, 12, 15], [9007199243538327]), ([5, 12, 15, 35], [9007199226892183]), ([5, 12, 15, 33], [9007199245127060]), ([5, 12, 15, 16], [9007199245160340])], [([19, 28], [18014398292990315]), ([14, 28], [18014398499826071]), ([14, 19], [9007198754103460]), ([14, 19, 28], [18014398428912987]), ([12, 28], [18014398499826087]), ([12, 19], [18014398456475527]), ([12, 19, 28], [18014398458277271]), ([12, 14], [18014398502608731]), ([12, 14, 28], [18014398499826071]), ([12, 14, 19], [18014398502608731]), ([12, 14, 19, 28], [18014398458277271]), ([9, 28], [18014398499891623]), ([9, 19], [18014398044709028]), ([9, 19, 28], [18014398008828068]), ([9, 14], [18014398292234617]), ([9, 14, 28], [18014398499891607]), ([9, 14, 19], [18014398358820697]), ([9, 14, 19, 28], [18014398294036857]), ([9, 12], [18014398197801092]), ([9, 12, 28], [18014398499891601]), ([9, 12, 19], [18014398044709028]), ([9, 12, 19, 28], [18014398008828068]), ([9, 12, 14], [18014398457528089]), ([9, 12, 14, 28], [18014398499891601]), ([9, 12, 14, 19], [18014398457524116]), ([5, 28], [18014398497720743]), ([5, 19], [18014398506798999]), ([5, 19, 28], [18014398497721751]), ([5, 14], [18014398506798999]), ([5, 14, 28], [18014398497720727]), ([5, 14, 19], [9007198754103460]), ([5, 14, 19, 28], [9007198789984420]), ([5, 12], [18014398506798999]), ([5, 12, 28], [18014398499826087]), ([5, 12, 19], [18014398506798999]), ([5, 12, 19, 28], [18014398458277271]), ([5, 12, 14], [18014398506798999]), ([5, 12, 14, 28], [18014398499826071]), ([5, 12, 14, 19], [9007198754103460]), ([5, 9], [18014398497787799]), ([5, 9, 28], [18014398497787287]), ([5, 9, 19], [18014398044709028]), ([5, 9, 19, 28], [18014398008828068]), ([5, 9, 14], [18014398197801108]), ([5, 9, 14, 28], [18014398227185812]), ([5, 9, 14, 19], [18014398497787799]), ([5, 9, 12], [18014398457523860]), ([5, 9, 12, 28], [18014398499891601]), ([5, 9, 12, 19], [18014398044709028]), ([5, 9, 12, 14], [18014398197801108])], [([33, 38], [1630438]), ([28, 38], [36028796966760340]), ([28, 33], [583790]), ([28, 33, 38], [1614054]), ([16, 38], [36028797009340817]), ([16, 33], [583790]), ([16, 33, 38], [1630438]), ([16, 28], [36028796991123331]), ([16, 28, 38], [36028797000576913]), ([16, 28, 33], [583790]), ([16, 28, 33, 38], [1614054]), ([13, 38], [36028796975786391]), ([13, 33], [36028796984694723]), ([13, 33, 38], [36028796975786391]), ([13, 28], [36028796496472831]), ([13, 28, 38], [36028796496472831]), ([13, 28, 33], [36028796580481791]), ([13, 28, 33, 38], [36028796513110783]), ([13, 16], [36028797008292227]), ([13, 16, 38], [36028797009340817]), ([13, 16, 33], [36028797006195179]), ([13, 16, 33, 38], [36028797009340817]), ([13, 16, 28], [36028796496472831]), ([13, 16, 28, 38], [36028796496472831]), ([13, 16, 28, 33], [36028796993220499]), ([6, 38], [36028796966694292]), ([6, 33], [18014397987023615]), ([6, 33, 38], [18014397987023615]), ([6, 28], [36028796967022484]), ([6, 28, 38], [36028796966956692]), ([6, 28, 33], [583790]), ([6, 28, 33, 38], [1614054]), ([6, 16], [18014398003661567]), ([6, 16, 38], [18014398071032575]), ([6, 16, 33], [18014397987023615]), ([6, 16, 33, 38], [18014397987023615]), ([6, 16, 28], [36028796991123331]), ([6, 16, 28, 38], [36028797000576913]), ([6, 16, 28, 33], [583790]), ([6, 13], [7071380]), ([6, 13, 38], [36028796975786391]), ([6, 13, 33], [36028797013989867]), ([6, 13, 33, 38], [36028796975786391]), ([6, 13, 28], [36028796982087519]), ([6, 13, 28, 38], [36028796982087575]), ([6, 13, 28, 33], [36028796984694723]), ([6, 13, 16], [7071380]), ([6, 13, 16, 38], [36028797009340817]), ([6, 13, 16, 33], [36028797013989867]), ([6, 13, 16, 28], [36028796993220483])], [], [([26, 35], [144115187632597103]), ([15, 35], [144115188015900036]), ([15, 26], [72057593978103172]), ([7, 35], [144115188015900036]), ([7, 26], [72057593978103172]), ([7, 15], [144115187992600347])], [([32, 38], [288230375909052793]), ([18, 32], [288230376125738883]), ([7, 38], [288230376074747675]), ([7, 18], [288230376125738883])], [([30, 36], [576460752243077012]), ([26, 36], [576460751826373375]), ([26, 30], [576460751792771176]), ([26, 30, 36], [576460751792787577]), ([25, 36], [576460752251481492]), ([25, 30], [288230375675185919]), ([25, 30, 36], [576460752243077012]), ([25, 26], [576460752296417643]), ([25, 26, 36], [576460752195492207]), ([25, 26, 30], [576460752288029035]), ([25, 26, 30, 36], [576460752260770215]), ([13, 36], [576460752301838228]), ([13, 30], [576460752293437209]), ([13, 30, 36], [576460752276664212]), ([13, 26], [288230376091886980]), ([13, 26, 36], [576460751826373375]), ([13, 26, 30], [576460752293306137]), ([13, 26, 30, 36], [576460751773905056]), ([13, 25], [576460752301825817]), ([13, 25, 36], [576460752301838228]), ([13, 25, 30], [288230375675185919]), ([13, 25, 30, 36], [576460752276664212]), ([13, 25, 26], [576460752301694745]), ([13, 25, 26, 36], [576460752301707156]), ([13, 25, 26, 30], [576460752293306137]), ([8, 36], [576460752301838231]), ([8, 30], [576460752293437211]), ([8, 30, 36], [576460752276664215]), ([8, 26], [288230375620747428]), ([8, 26, 36], [576460751826373375]), ([8, 26, 30], [576460752293306139]), ([8, 26, 30, 36], [576460752127543423]), ([8, 25], [288230375841079428]), ([8, 25, 36], [576460752301838231]), ([8, 25, 30], [288230375675185919]), ([8, 25, 30, 36], [576460752276664215]), ([8, 25, 26], [288230375620747428]), ([8, 25, 26, 36], [576460752301707159]), ([8, 25, 26, 30], [576460752293306139]), ([8, 13], [288230375841079428]), ([8, 13, 36], [576460752301838228]), ([8, 13, 30], [576460752293437209]), ([8, 13, 30, 36], [576460752276664212]), ([8, 13, 26], [288230375620747428]), ([8, 13, 26, 36], [576460751826373375]), ([8, 13, 26, 30], [576460752293306137]), ([8, 13, 25], [288230375841079428]), ([8, 13, 25, 36], [576460752301838228]), ([8, 13, 25, 30], [288230375675185919]), ([8, 13, 25, 26], [288230375620747428])], [([34, 38], [1152921504364188025]), ([29, 38], [1152921504464519377]), ([29, 34], [1152921504435750356]), ([29, 34, 38], [1152921504364188025]), ([9, 38], [1152921504074703012]), ([9, 34], [1152921504142074020]), ([9, 34, 38], [1152921504074768548]), ([9, 29], [1152921504295166084]), ([9, 29, 38], [1152921504074703012]), ([9, 29, 34], [1152921504142074020]), ([8, 38], [576460751992791172]), ([8, 34], [576460751992791172]), ([8, 34, 38], [3727588]), ([8, 29], [576460751992791172]), ([8, 29, 38], [576460751992791172]), ([8, 29, 34], [576460751992791172]), ([8, 9], [1152921504605249307]), ([8, 9, 38], [1152921504603119387]), ([8, 9, 34], [1597668]), ([8, 9, 29], [1152921504605195927])], [], [], [], [], [([24, 30], [18446744073650255744, 1]), ([22, 30], [18446744073650255744, 1]), ([22, 24], [18446744073662179729, 1]), ([22, 24, 30], [18446744073650255744, 1]), ([18, 30], [18446744073650255744, 1]), ([18, 24], [18446744073666374033, 1]), ([18, 24, 30], [18446744073650255744, 1]), ([18, 22], [18446744073578297657, 1]), ([18, 22, 30], [18446744073650255744, 1]), ([18, 22, 24], [18446744073662179729, 1]), ([16, 30], [18446744073666795459, 1]), ([16, 24], [18446744073675184067, 1]), ([16, 24, 30], [18446744073666795459, 1]), ([16, 22], [18446744073674805143, 1]), ([16, 22, 30], [18446744073650024327, 1]), ([16, 22, 24], [18446744073674805139, 1]), ([16, 18], [18446744073672707991, 1]), ([16, 18, 30], [18446744073599686595, 1]), ([16, 18, 24], [18446744073672707987, 1]), ([16, 18, 22], [18446744073672707991, 1])], [], [], [([26, 34], [18446744073265238108, 15]), ([23, 34], [18446744073397936516, 15]), ([23, 26], [18446744073255805156, 15]), ([20, 34], [18446744073364281216, 15]), ([20, 26], [18446744073666371972, 7]), ([20, 23], [18446744073382113159, 15])]].getD w []

private def Ms : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end PEqualNP.Outside.L_lib_27754

set_option maxHeartbeats 50000000 in
theorem PEqualNP.Outside.L_lib_27754 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39)
  ) := by
  intro h
  obtain ⟨Cp, f, hf, hlen⟩ := h ([[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] : List (List ℕ)) rfl
  exact PEqualNP.Outside.L_lib_27754.no_fold (Cl := ([[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] : List (List ℕ))) (n := 29) (n0 := 39) rfl (by decide) (by decide)
    (delWit := PEqualNP.Outside.L_lib_27754.delWit) (by decide) (T := PEqualNP.Outside.L_lib_27754.T) (by decide) PEqualNP.Outside.L_lib_27754.Ms (by decide) (by decide)
    (Cp := Cp) (ρ := fun v => f v / 2) (e := fun v => f v % 2) (fun v => Nat.mod_lt _ (by decide))
    hf.1.1 hf.1.2 hf.2.1 hf.2.2.1 hf.2.2.2 hlen
