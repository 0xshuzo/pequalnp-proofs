import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29047

theorem lift (N : List (List ℕ)) (x y s0 : ℕ) (c : ℕ → ℕ)
    (hxy : y ∈ N.getD x [])
    (h0 : c 0 = if s0 = x then y else s0)
    (hstep : ∀ i, c (i + 1) ∈ N.getD (c i) [] ∨ (c (i + 1) = y ∧ x ∈ N.getD (c i) [])) :
    ∃ C : ℕ → ℕ, C 0 = s0 ∧ (∀ m, C (m + 1) ∈ N.getD (C m) []) ∧
      ∀ m, (C m = x ∧ ∃ i, c i = y) ∨ ∃ i, C m = c i := by
  obtain ⟨d, hd0, hdS⟩ : ∃ d : ℕ → Bool, (d 0 = true ↔ s0 = x) ∧
      ∀ j, (d (j + 1) = true ↔ c (j + 1) ∉ N.getD (c j) []) :=
    ⟨fun i => decide ((i = 0 ∧ s0 = x) ∨ (i ≠ 0 ∧ c i ∉ N.getD (c (i - 1)) [])),
      by simp, fun j => by simp⟩
  have hdy : ∀ i, d i = true → c i = y := by
    intro i hi
    cases i with
    | zero =>
      have hs : s0 = x := hd0.mp hi
      rw [h0, ite_eq_left hs]
    | succ j =>
      have hn := (hdS j).mp hi
      rcases hstep j with h | h
      · exact absurd h hn
      · exact h.1
  obtain ⟨σ, hσ0, hσS⟩ : ∃ σ : ℕ → ℕ × Bool, σ 0 = (0, d 0) ∧
      ∀ m, σ (m + 1) = if (σ m).2 = true then ((σ m).1, false)
        else ((σ m).1 + 1, d ((σ m).1 + 1)) :=
    ⟨fun m => Nat.rec (motive := fun _ => ℕ × Bool) (0, d 0)
      (fun _ st => if st.2 = true then (st.1, false) else (st.1 + 1, d (st.1 + 1))) m,
      rfl, fun m => rfl⟩
  have inv : ∀ m, (σ m).2 = true → d (σ m).1 = true := by
    intro m
    induction m with
    | zero => rw [hσ0]; exact id
    | succ m ih =>
      rw [hσS m]
      by_cases hb : (σ m).2 = true
      · rw [ite_eq_left hb]; intro h; exact absurd h (by simp)
      · rw [ite_eq_right hb]; exact id
  refine ⟨fun m => if (σ m).2 = true then x else c (σ m).1, ?_, ?_, ?_⟩
  · show (if (σ 0).2 = true then x else c (σ 0).1) = s0
    rw [hσ0]
    by_cases hs : s0 = x
    · rw [ite_eq_left (hd0.mpr hs), hs]
    · have hd : ¬ d 0 = true := fun h => hs (hd0.mp h)
      rw [ite_eq_right hd]
      show c 0 = s0
      rw [h0, ite_eq_right hs]
  · intro m
    show (if (σ (m + 1)).2 = true then x else c (σ (m + 1)).1) ∈
      N.getD (if (σ m).2 = true then x else c (σ m).1) []
    by_cases hb : (σ m).2 = true
    · rw [hσS m, ite_eq_left hb, ite_eq_left hb]
      show c (σ m).1 ∈ N.getD x []
      rw [hdy _ (inv m hb)]
      exact hxy
    · rw [hσS m, ite_eq_right hb, ite_eq_right hb]
      show (if d ((σ m).1 + 1) = true then x else c ((σ m).1 + 1)) ∈ N.getD (c (σ m).1) []
      by_cases hd : d ((σ m).1 + 1) = true
      · rw [ite_eq_left hd]
        have hn := (hdS _).mp hd
        rcases hstep (σ m).1 with h | h
        · exact absurd h hn
        · exact h.2
      · rw [ite_eq_right hd]
        have hn := (not_congr (hdS _)).mp hd
        exact not_not.mp hn
  · intro m
    by_cases hb : (σ m).2 = true
    · left
      exact ⟨by simp only [hb, ite_true], (σ m).1, hdy _ (inv m hb)⟩
    · right
      exact ⟨(σ m).1, by simp only [hb, ite_false, Bool.false_eq_true]⟩

end PEqualNP.Outside.L_lib_29047

theorem PEqualNP.Outside.L_lib_29047 : (
  ∀ (N : List (List ℕ)) (x y s t : ℕ),
    let M : List (List ℕ) :=
      ((N.map (fun l => l.map (fun u => if u = x then y else u))).set y
        ((N.getD y []).filter (fun u => decide (u ≠ x)))).set x []
    let dn : ℕ → ℕ := fun u => if x < u then u - 1 else u
    let Q : List (List ℕ) := (M.eraseIdx x).map (fun l => l.map dn)
    let sQ : ℕ := dn (if s = x then y else s)
    let tQ : ℕ := dn (if t = x then y else t)
    (∀ w : ℕ, w < N.length → ∀ u : ℕ, u ∈ N.getD w [] → u < N.length) →
    x < N.length → y < N.length → s < N.length → t < N.length → s ≠ t →
    (∀ w : ℕ, w < N.length → ∃ a b c : ℕ, a ∈ N.getD w [] ∧ b ∈ N.getD w [] ∧ c ∈ N.getD w [] ∧
       a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ w ∧ b ≠ w ∧ c ≠ w) →
    x ≠ y → y ∈ N.getD x [] → ¬ (x = s ∧ y = t) → ¬ (x = t ∧ y = s) →
    x ∉ N.getD y [] →
    (∀ w : ℕ, w ≠ x → w ≠ y → ¬ (x ∈ N.getD w [] ∧ y ∈ N.getD w [])) →
    (Q.length + 1 = N.length ∧
     (∀ w : ℕ, w < Q.length → ∀ u : ℕ, u ∈ Q.getD w [] → u < Q.length) ∧
     (∀ w : ℕ, w < Q.length → ∃ a b c : ℕ, a ∈ Q.getD w [] ∧ b ∈ Q.getD w [] ∧ c ∈ Q.getD w [] ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ w ∧ b ≠ w ∧ c ≠ w) ∧
     sQ < Q.length ∧ tQ < Q.length ∧ sQ ≠ tQ ∧
     ((∃ p q : ℕ → ℕ, p 0 = sQ ∧ q 0 = tQ ∧
        (∀ i : ℕ, (p (i + 1) ∈ Q.getD (p i) [] ∧ q (i + 1) ∈ Q.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) →
      (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))))
  ) := by
  intro N x y s t M dn Q sQ tQ hr hx hy hs ht hst hdeg hxy hyx h1 h2 hnx hcom

  have hgl : ∀ (L : List (List ℕ)) (w u : ℕ), u ∈ L.getD w [] → w < L.length := by
    intro L w u h
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    simp at h
  have hmapD : ∀ (L : List (List ℕ)) (g : ℕ → ℕ) (w : ℕ),
      (L.map (fun l => l.map g)).getD w [] = (L.getD w []).map g := by
    intro L g w
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[w]? <;> rfl
  have hMlen : M.length = N.length := by simp [M]
  have hQlen : Q.length = N.length - 1 := by
    simp only [Q, List.length_map, List.length_eraseIdx, hMlen]
    simp [hx]
  have hMD : ∀ w, M.getD w [] = if w = x then [] else if w = y then
      (N.getD y []).filter (fun u => decide (u ≠ x))
      else (N.getD w []).map (fun u => if u = x then y else u) := by
    intro w
    simp only [M, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set,
      List.length_map, List.getElem?_map]
    by_cases hwx : w = x
    · subst hwx; simp [hx]
    · by_cases hwy : w = y
      · subst hwy; simp [hwx, hy, Ne.symm hwx]
      · simp [hwx, hwy, Ne.symm hwx, Ne.symm hwy]
        cases N[w]? <;> rfl

  obtain ⟨up, hup⟩ : ∃ up : ℕ → ℕ, ∀ w, up w = if w < x then w else w + 1 := ⟨_, fun w => rfl⟩
  have hdn : ∀ u, dn u = if x < u then u - 1 else u := fun u => rfl
  have hQD : ∀ w, Q.getD w [] = (M.getD (up w) []).map dn := by
    intro w
    show ((M.eraseIdx x).map (fun l => l.map dn)).getD w [] = _
    rw [hmapD]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, hup]
    split_ifs <;> rfl
  have hup_ne : ∀ w, up w ≠ x := by intro w; rw [hup]; split_ifs <;> omega
  have hdn_up : ∀ w, dn (up w) = w := by intro w; rw [hdn, hup]; split_ifs <;> omega
  have hup_dn : ∀ v, v ≠ x → up (dn v) = v := by
    intro v hv; rw [hup, hdn]; split_ifs <;> omega
  have hdn_lt : ∀ v, v < N.length → v ≠ x → dn v < Q.length := by
    intro v hv hvx; rw [hQlen, hdn]; split_ifs <;> omega
  have hup_lt : ∀ w, w < Q.length → up w < N.length := by
    intro w hw; rw [hQlen] at hw; rw [hup]; split_ifs <;> omega
  have hup_inj : ∀ a b, up a = up b → a = b := by
    intro a b h; have h' := congrArg dn h; rwa [hdn_up, hdn_up] at h'
  have hdn_inj : ∀ a b, a ≠ x → b ≠ x → dn a = dn b → a = b := by
    intro a b ha hb h; rw [← hup_dn a ha, ← hup_dn b hb, h]

  have hMx : ∀ w v, v ∈ M.getD w [] → v ≠ x := by
    intro w v hv
    rw [hMD] at hv
    split_ifs at hv with h1' h2'
    · simp at hv
    · simpa using (List.mem_filter.mp hv).2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      split_ifs with hux
      · exact Ne.symm hxy
      · exact hux
  have hMr : ∀ w v, v ∈ M.getD w [] → v < N.length := by
    intro w v hv
    rw [hMD] at hv
    split_ifs at hv with h1' h2'
    · simp at hv
    · exact hr y hy v (List.mem_filter.mp hv).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hw := hgl N w u hu
      split_ifs
      · exact hy
      · exact hr w hw u hu
  have hMstep : ∀ w v, w ≠ x → v ∈ M.getD w [] →
      v ∈ N.getD w [] ∨ (v = y ∧ x ∈ N.getD w []) := by
    intro w v hwx hv
    rw [hMD, ite_eq_right hwx] at hv
    split_ifs at hv with hwy
    · left; subst hwy; exact (List.mem_filter.mp hv).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      split_ifs with hux
      · right; exact ⟨rfl, hux ▸ hu⟩
      · left; exact hu
  have hQmem : ∀ w u, u ∈ Q.getD w [] → ∃ v, v ∈ M.getD (up w) [] ∧ dn v = u := by
    intro w u hu
    rw [hQD] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact ⟨v, hv, rfl⟩
  have hQmem' : ∀ w v, v ∈ M.getD (up w) [] → dn v ∈ Q.getD w [] := by
    intro w v hv
    rw [hQD]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  have hdegM : ∀ W, W < N.length → W ≠ x → ∃ a b c : ℕ, a ∈ M.getD W [] ∧ b ∈ M.getD W [] ∧
      c ∈ M.getD W [] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ W ∧ b ≠ W ∧ c ≠ W := by
    intro W hW hWx
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, haW, hbW, hcW⟩ := hdeg W hW
    rw [hMD, ite_eq_right hWx]
    by_cases hWy : W = y
    · rw [ite_eq_left hWy]
      subst hWy
      have hfil : ∀ u, u ∈ N.getD W [] → u ∈ (N.getD W []).filter (fun u => decide (u ≠ x)) := by
        intro u hu
        refine List.mem_filter.mpr ⟨hu, ?_⟩
        have hux : u ≠ x := fun h => hnx (h ▸ hu)
        simpa using hux
      exact ⟨a, b, c, hfil a ha, hfil b hb, hfil c hc, hab, hac, hbc, haW, hbW, hcW⟩
    · rw [ite_eq_right hWy]
      have hf : ∀ u v, u ∈ N.getD W [] → v ∈ N.getD W [] → u ≠ v →
          (if u = x then y else u) ≠ (if v = x then y else v) := by
        intro u v hu hv huv
        split_ifs with h1' h2' h2'
        · exact absurd (h1'.trans h2'.symm) huv
        · intro h; exact hcom W hWx hWy ⟨h1' ▸ hu, h ▸ hv⟩
        · intro h; exact hcom W hWx hWy ⟨h2' ▸ hv, h ▸ hu⟩
        · exact huv
      have hfW : ∀ u, u ≠ W → (if u = x then y else u) ≠ W := by
        intro u huW
        split_ifs
        · exact Ne.symm hWy
        · exact huW
      exact ⟨_, _, _, List.mem_map.mpr ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨b, hb, rfl⟩,
        List.mem_map.mpr ⟨c, hc, rfl⟩,
        hf a b ha hb hab, hf a c ha hc hac, hf b c hb hc hbc, hfW a haW, hfW b hbW, hfW c hcW⟩
  have hfx : ∀ u, (if u = x then y else u) ≠ x := by
    intro u
    split_ifs with h
    · exact Ne.symm hxy
    · exact h
  have hfr : ∀ u, u < N.length → (if u = x then y else u) < N.length := by
    intro u hu
    split_ifs
    · exact hy
    · exact hu
  refine ⟨by rw [hQlen]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _ u hu
    obtain ⟨v, hv, rfl⟩ := hQmem w u hu
    exact hdn_lt v (hMr _ v hv) (hMx _ v hv)
  · intro w hw
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, haW, hbW, hcW⟩ :=
      hdegM (up w) (hup_lt w hw) (hup_ne w)
    have hax := hMx _ a ha
    have hbx := hMx _ b hb
    have hcx := hMx _ c hc
    refine ⟨dn a, dn b, dn c, hQmem' w a ha, hQmem' w b hb, hQmem' w c hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hab (hdn_inj a b hax hbx h)
    · exact fun h => hac (hdn_inj a c hax hcx h)
    · exact fun h => hbc (hdn_inj b c hbx hcx h)
    · intro h; apply haW; rw [← hup_dn a hax, h]
    · intro h; apply hbW; rw [← hup_dn b hbx, h]
    · intro h; apply hcW; rw [← hup_dn c hcx, h]
  · exact hdn_lt _ (hfr s hs) (hfx s)
  · exact hdn_lt _ (hfr t ht) (hfx t)
  · intro h
    have h' := hdn_inj _ _ (hfx s) (hfx t) h
    split_ifs at h' with hsx htx htx
    · exact hst (hsx.trans htx.symm)
    · exact h1 ⟨hsx.symm, h'⟩
    · exact h2 ⟨htx.symm, h'.symm⟩
    · exact hst h'
  · rintro ⟨p, q, hp0, hq0, hpq, hdisj⟩
    have hlift : ∀ (r : ℕ → ℕ) (s0 : ℕ), r 0 = dn (if s0 = x then y else s0) →
        (∀ i, r (i + 1) ∈ Q.getD (r i) []) →
        ∃ C : ℕ → ℕ, C 0 = s0 ∧ (∀ m, C (m + 1) ∈ N.getD (C m) []) ∧
          ∀ m, (C m = x ∧ ∃ i, up (r i) = y) ∨ ∃ i, C m = up (r i) := by
      intro r s0 hr0 hrs
      refine PEqualNP.Outside.L_lib_29047.lift N x y s0 (fun i => up (r i)) hyx ?_ ?_
      · show up (r 0) = _
        rw [hr0, hup_dn _ (hfx s0)]
      · intro i
        obtain ⟨v, hv, hdv⟩ := hQmem _ _ (hrs i)
        have hvx := hMx _ v hv
        have hv' : up (r (i + 1)) = v := by rw [← hdv, hup_dn v hvx]
        show up (r (i + 1)) ∈ N.getD (up (r i)) [] ∨
          (up (r (i + 1)) = y ∧ x ∈ N.getD (up (r i)) [])
        rw [hv']
        exact hMstep _ v (hup_ne _) hv
    obtain ⟨A, hA0, hAs, hAc⟩ := hlift p s hp0 (fun i => (hpq i).1)
    obtain ⟨B, hB0, hBs, hBc⟩ := hlift q t hq0 (fun i => (hpq i).2)
    refine ⟨A, B, hA0, hB0, fun i => ⟨hAs i, hBs i⟩, ?_⟩
    intro i j hij
    rcases hAc i with ⟨hAx, k, hk⟩ | ⟨k, hk⟩ <;> rcases hBc j with ⟨hBx, l, hl⟩ | ⟨l, hl⟩
    · exact hdisj k l (hup_inj _ _ (hk.trans hl.symm))
    · exact hup_ne (q l) (hl.symm.trans (hij.symm.trans hAx))
    · exact hup_ne (p k) (hk.symm.trans (hij.trans hBx))
    · exact hdisj k l (hup_inj _ _ (hk.symm.trans (hij.trans hl)))
