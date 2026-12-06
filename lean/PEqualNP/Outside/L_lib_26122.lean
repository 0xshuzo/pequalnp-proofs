import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26122

def litR (k : ℕ) (v : List Bool) (l : ℕ) : Bool := v.getD (k - 1 - l / 2) false != (l % 2 == 1)

def dead (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) : Bool :=
  Cp.any fun cl => cl.all fun l => decide (l / 2 < k) && (litR k v l == litR k v (cl.headD 0))

def chk (Cp : List (List ℕ)) : ℕ → ℕ → List Bool → Bool
  | 0, k, v => dead Cp k v
  | f + 1, k, v => dead Cp k v || (chk Cp f (k + 1) (false :: v) && chk Cp f (k + 1) (true :: v))

theorem dead_sound (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) (hd : dead Cp k v = true)
    (A : ℕ → Bool) (hA : ∀ j, j < k → A j = v.getD (k - 1 - j) false) :
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro hgood
  simp only [dead, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨cl, hcl, hall⟩ := hd
  obtain ⟨c, hc, hcc⟩ := List.getElem_of_mem hcl
  have hgd : Cp.getD c [] = cl := by rw [List.getD_eq_getElem _ _ hc, hcc]
  obtain ⟨p, hp, q, hq, hne⟩ := hgood c hc
  rw [hgd] at hp hq hne
  have key : ∀ r, r < cl.length → (A (cl.getD r 0 / 2) != (cl.getD r 0 % 2 == 1)) = litR k v (cl.headD 0) := by
    intro r hr
    have hmem : cl.getD r 0 ∈ cl := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hlt, heq⟩ := hall _ hmem
    rw [← heq, litR, hA _ hlt]
  exact hne ((key p hp).trans (key q hq).symm)

theorem chk_sound (Cp : List (List ℕ)) : ∀ (f k : ℕ) (v : List Bool), chk Cp f k v = true →
    ∀ A : ℕ → Bool, (∀ j, j < k → A j = v.getD (k - 1 - j) false) →
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro f
  induction f with
  | zero =>
    intro k v h A hA
    exact dead_sound Cp k v h A hA
  | succ f ih =>
    intro k v h A hA
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h1⟩
    · exact dead_sound Cp k v h A hA
    · have hstep : chk Cp f (k + 1) (A k :: v) = true := by
        cases hk : A k
        · exact h0
        · exact h1
      refine ih (k + 1) (A k :: v) hstep A ?_
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have e : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [e, List.getD_cons_succ]
        exact hA j hlt
      · simp

def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBools k).flatMap fun t => [false :: t, true :: t]

theorem mem_allBools : ∀ s : List Bool, s ∈ allBools s.length := by
  intro s
  induction s with
  | nil => simp [allBools]
  | cons b t ih =>
    simp only [List.length_cons, allBools, List.mem_flatMap]
    exact ⟨t, ih, by cases b <;> simp⟩

def evS (x : ℕ) (inS : Bool) (w n l : ℕ) : Bool :=
  (bif (l / 2 == x) && !inS then w.testBit n else w.testBit (l / 2)) != (l % 2 == 1)

def goodS (F : List (List ℕ)) (n x : ℕ) (s : List Bool) (w : ℕ) : Bool :=
  (List.range F.length).all fun c =>
    (List.range (F.getD c []).length).any fun p => (List.range (F.getD c []).length).any fun q =>
      evS x (s.getD c true) w n ((F.getD c []).getD p 0) != evS x (s.getD c true) w n ((F.getD c []).getD q 0)

def hasV (F : List (List ℕ)) (c x : ℕ) : Bool :=
  (List.range (F.getD c []).length).any fun p => (F.getD c []).getD p 0 / 2 == x

def mixed (F : List (List ℕ)) (x : ℕ) (s : List Bool) : Bool :=
  ((List.range F.length).any fun c => hasV F c x && s.getD c true) &&
  ((List.range F.length).any fun c => hasV F c x && !(s.getD c true))

def chkPat (F : List (List ℕ)) (n : ℕ) (cands : List ℕ) : Bool :=
  (List.range n).all fun x => (allBools F.length).all fun s =>
    bif mixed F x s then cands.any (goodS F n x s) else true

theorem pos_fact (g : ℕ → ℕ) (L Fc : List ℕ) (h : L.map (fun l => 2 * g (l / 2) + l % 2) = Fc)
    (p : ℕ) (hp : p < Fc.length) :
    p < L.length ∧ g (L.getD p 0 / 2) = Fc.getD p 0 / 2 ∧ L.getD p 0 % 2 = Fc.getD p 0 % 2 := by
  subst h
  rw [List.length_map] at hp
  have hp2 : p < (L.map (fun l => 2 * g (l / 2) + l % 2)).length := by rw [List.length_map]; exact hp
  refine ⟨hp, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp2, List.getElem_map]
    omega
  · rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp2, List.getElem_map]
    omega

theorem no_cut (F : List (List ℕ)) (n : ℕ) (cands : List ℕ) (hn : n < F.length)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n)
    (hdist : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → ∀ q : ℕ, q < (F.getD c []).length →
      (F.getD c []).getD p 0 / 2 = (F.getD c []).getD q 0 / 2 → p = q)
    (hchk : chkPat F n cands = true) :
    ¬ ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ),
      (Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length →
        (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []) ∧
      ((∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
       (∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧
          (Cp.getD c []).getD p 0 / 2 = v)) ∧
      (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧
        ∃ q : ℕ, q < (Cp.getD c []).length ∧
        (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1))) := by
  rintro ⟨Cp, g, ⟨hlen, hmap⟩, ⟨_, hsq2⟩, hbad⟩
  rw [hlen] at hmap hsq2 hbad
  have hpos : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length →
      p < (Cp.getD c []).length ∧ g ((Cp.getD c []).getD p 0 / 2) = (F.getD c []).getD p 0 / 2 ∧
      (Cp.getD c []).getD p 0 % 2 = (F.getD c []).getD p 0 % 2 := by
    intro c hc p hp
    exact pos_fact g _ _ (hmap c hc) p hp
  have hlenc : ∀ c : ℕ, c < F.length → (Cp.getD c []).length = (F.getD c []).length := by
    intro c hc
    rw [← hmap c hc, List.length_map]
  have hg : ∀ v : ℕ, v < F.length → g v < n := by
    intro v hv
    obtain ⟨c, hc, p, hp, hpv⟩ := hsq2 v hv
    have hp' : p < (F.getD c []).length := by rw [← hlenc c hc]; exact hp
    have e := (hpos c hc p hp').2.1
    rw [hpv] at e
    rw [e]
    exact hvars c hc p hp'
  obtain ⟨u0, hu0, u1, hu1, hne, hgeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range F.length) (t := Finset.range n) (f := g)
      (by rw [Finset.card_range, Finset.card_range]; exact hn)
      (fun a ha => Finset.mem_range.mpr (hg a (Finset.mem_range.mp ha)))
  rw [Finset.mem_range] at hu0 hu1
  obtain ⟨c0, hc0, p0, hp0, hpv0⟩ := hsq2 u0 hu0
  obtain ⟨c1, hc1, p1, hp1, hpv1⟩ := hsq2 u1 hu1
  have hp0' : p0 < (F.getD c0 []).length := by rw [← hlenc c0 hc0]; exact hp0
  have hp1' : p1 < (F.getD c1 []).length := by rw [← hlenc c1 hc1]; exact hp1
  have hx0 : (F.getD c0 []).getD p0 0 / 2 = g u0 := by
    have e := (hpos c0 hc0 p0 hp0').2.1
    rw [hpv0] at e
    exact e.symm
  have hx1 : (F.getD c1 []).getD p1 0 / 2 = g u0 := by
    have e := (hpos c1 hc1 p1 hp1').2.1
    rw [hpv1] at e
    rw [hgeq]
    exact e.symm
  obtain ⟨s, hs⟩ : ∃ s : List Bool, s = (List.range F.length).map fun c =>
      (List.range (Cp.getD c []).length).any fun p => (Cp.getD c []).getD p 0 / 2 == u0 := ⟨_, rfl⟩
  have hslen : s.length = F.length := by rw [hs, List.length_map, List.length_range]
  have hsc : ∀ c : ℕ, c < F.length →
      (s.getD c true = true ↔ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = u0) := by
    intro c hc
    have hc2 : c < s.length := by rw [hslen]; exact hc
    rw [List.getD_eq_getElem _ _ hc2]
    subst hs
    rw [List.getElem_map, List.getElem_range]
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  have hsm : s ∈ allBools F.length := by
    have h := mem_allBools s
    rw [hslen] at h
    exact h
  have hfalse : ∀ c : ℕ, c < F.length → ∀ r : ℕ, r < (F.getD c []).length →
      (F.getD c []).getD r 0 / 2 = g u0 → ((Cp.getD c []).getD r 0 / 2 == u0) = s.getD c true := by
    intro c hc r hr h1
    obtain ⟨hrL, _, _⟩ := hpos c hc r hr
    cases hb : s.getD c true
    · rw [beq_eq_false_iff_ne]
      intro h3
      have ht : s.getD c true = true := (hsc c hc).mpr ⟨r, hrL, h3⟩
      rw [ht] at hb
      cases hb
    · rw [beq_iff_eq]
      obtain ⟨p', hp', hpv'⟩ := (hsc c hc).mp hb
      have hp'F : p' < (F.getD c []).length := by rw [← hlenc c hc]; exact hp'
      have e1 := (hpos c hc p' hp'F).2.1
      rw [hpv'] at e1
      have hpr : p' = r := hdist c hc p' hp'F r hr (by rw [← e1, h1])
      rw [← hpr]
      exact hpv'
  have hmixed : mixed F (g u0) s = true := by
    simp only [mixed, Bool.and_eq_true, List.any_eq_true, List.mem_range, hasV, beq_iff_eq,
      Bool.not_eq_true']
    refine ⟨⟨c0, hc0, ⟨p0, hp0', hx0⟩, ?_⟩, ⟨c1, hc1, ⟨p1, hp1', hx1⟩, ?_⟩⟩
    · exact (hsc c0 hc0).mpr ⟨p0, hp0, hpv0⟩
    · have e := hfalse c1 hc1 p1 hp1' hx1
      rw [← e, beq_eq_false_iff_ne, hpv1]
      exact fun h => hne h.symm
  have hx : g u0 < n := hg u0 hu0
  have hall := hchk
  simp only [chkPat, List.all_eq_true, List.mem_range] at hall
  have h1 := hall (g u0) hx s hsm
  rw [hmixed, Bool.cond_true] at h1
  obtain ⟨w, _, hwg⟩ := List.any_eq_true.mp h1
  simp only [goodS, List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne] at hwg
  apply hbad
  refine ⟨fun u => bif (g u == g u0) && !(u == u0) then w.testBit n else w.testBit (g u), ?_⟩
  intro c hc
  obtain ⟨p, hp, q, hq, hpq⟩ := hwg c hc
  have key : ∀ r : ℕ, r < (F.getD c []).length →
      ((bif (g ((Cp.getD c []).getD r 0 / 2) == g u0) && !((Cp.getD c []).getD r 0 / 2 == u0) then w.testBit n
        else w.testBit (g ((Cp.getD c []).getD r 0 / 2))) != ((Cp.getD c []).getD r 0 % 2 == 1)) =
      evS (g u0) (s.getD c true) w n ((F.getD c []).getD r 0) := by
    intro r hr
    obtain ⟨_, hgr, hsr⟩ := hpos c hc r hr
    rw [hgr, hsr]
    unfold evS
    by_cases h1 : (F.getD c []).getD r 0 / 2 = g u0
    · rw [hfalse c hc r hr h1]
    · have hb : ((F.getD c []).getD r 0 / 2 == g u0) = false := beq_eq_false_iff_ne.mpr h1
      rw [hb, Bool.false_and, Bool.false_and]
  refine ⟨p, by rw [hlenc c hc]; exact hp, q, by rw [hlenc c hc]; exact hq, ?_⟩
  beta_reduce
  rw [key p hp, key q hq]
  exact hpq

abbrev naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

abbrev varsL (F : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

abbrev z0 (F : List (List ℕ)) : Prop :=
  ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card

abbrev mg (u v s : ℕ) (F : List (List ℕ)) : List (List ℕ) :=
  F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))

theorem not_z0 (F : List (List ℕ))
    (hmin : ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d)
    (hcard : (varsL F (Finset.range F.length)).card < F.length) : ¬ z0 F := by
  rintro ⟨X, hX, hbad, hhall⟩
  by_cases hfull : X = Finset.range F.length
  · have h := hhall X (Finset.Subset.refl X)
    rw [hfull, Finset.card_range] at h
    omega
  · have hex : ∃ c, c ∈ Finset.range F.length ∧ c ∉ X := by
      by_contra hno
      apply hfull
      apply Finset.Subset.antisymm hX
      intro c hc
      by_contra hcX
      exact hno ⟨c, hc, hcX⟩
    obtain ⟨c, hc, hcX⟩ := hex
    rw [Finset.mem_range] at hc
    obtain ⟨A, hA⟩ := hmin c hc
    apply hbad
    refine ⟨A, fun d hd => hA d (Finset.mem_range.mp (hX hd)) ?_⟩
    intro hdc
    rw [hdc] at hd
    exact hcX hd

theorem vars_card (F : List (List ℕ)) (n : ℕ)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n) :
    (varsL F (Finset.range F.length)).card ≤ n := by
  have hsub : varsL F (Finset.range F.length) ⊆ Finset.range n := by
    intro x hx
    simp only [varsL, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
    obtain ⟨c, hc, p, hp, hxe⟩ := hx
    rw [← hxe]
    exact Finset.mem_range.mpr (hvars c hc p hp)
  calc (varsL F (Finset.range F.length)).card ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

theorem mgl_pos (u v s l : ℕ) (h : l / 2 = v) :
    (if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) = 2 * u + (l % 2 + s) % 2 := by
  simp [h]

theorem mgl_neg (u v s l : ℕ) (h : ¬ l / 2 = v) :
    (if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) = l := by
  simp [h]

theorem mg_length (u v s : ℕ) (F : List (List ℕ)) : (mg u v s F).length = F.length := by
  rw [List.length_map]

theorem mg_getD (u v s : ℕ) (F : List (List ℕ)) (c : ℕ) (hc : c < F.length) :
    (mg u v s F).getD c [] =
      (F.getD c []).map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) := by
  have hc2 : c < (mg u v s F).length := by rw [mg_length]; exact hc
  rw [List.getD_eq_getElem _ _ hc2, List.getD_eq_getElem _ _ hc]
  exact List.getElem_map _

theorem mg_lit (u v s : ℕ) (F : List (List ℕ)) (c : ℕ) (hc : c < F.length) (r : ℕ)
    (hr : r < (F.getD c []).length) :
    ((mg u v s F).getD c []).getD r 0 =
      (if (F.getD c []).getD r 0 / 2 = v then 2 * u + ((F.getD c []).getD r 0 % 2 + s) % 2
       else (F.getD c []).getD r 0) := by
  rw [mg_getD u v s F c hc]
  have hr2 : r < ((F.getD c []).map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l)).length := by
    rw [List.length_map]; exact hr
  rw [List.getD_eq_getElem _ _ hr2, List.getD_eq_getElem _ _ hr]
  exact List.getElem_map _

theorem mg_len (u v s : ℕ) (F : List (List ℕ)) (c : ℕ) (hc : c < F.length) :
    ((mg u v s F).getD c []).length = (F.getD c []).length := by
  rw [mg_getD u v s F c hc, List.length_map]

theorem mg_self (u v s : ℕ) (F : List (List ℕ)) (h : ∀ C ∈ F, ∀ l ∈ C, ¬ l / 2 = v) : mg u v s F = F := by
  have h1 : ∀ C ∈ F, (fun C : List ℕ => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l)) C = id C := by
    intro C hC
    have h2 : ∀ l ∈ C, (fun l : ℕ => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) l = id l := by
      intro l hl
      exact mgl_neg u v s l (h C hC l hl)
    show C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) = C
    rw [List.map_congr_left h2, List.map_id]
  show F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l)) = F
  rw [List.map_congr_left h1, List.map_id]

theorem ev_mg (A : ℕ → Bool) (u v s l : ℕ) (hs : s = 0 ∨ s = 1) (hlu : ¬ l / 2 = u) :
    ((if (if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) / 2 = u then (A v != (s == 1))
        else A ((if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) / 2)) !=
      ((if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l) % 2 == 1)) = (A (l / 2) != (l % 2 == 1)) := by
  by_cases h : l / 2 = v
  · rw [mgl_pos u v s l h]
    have e1 : (2 * u + (l % 2 + s) % 2) / 2 = u := by omega
    have e2 : (2 * u + (l % 2 + s) % 2) % 2 = (l % 2 + s) % 2 := by omega
    have e3 : (if u = u then (A v != (s == 1)) else A u) = (A v != (s == 1)) := by simp
    rw [e1, e2, e3, h]
    rcases hs with hs | hs
    · rw [hs]
      rcases Nat.mod_two_eq_zero_or_one l with h2 | h2
      · rw [h2]; cases A v <;> rfl
      · rw [h2]; cases A v <;> rfl
    · rw [hs]
      rcases Nat.mod_two_eq_zero_or_one l with h2 | h2
      · rw [h2]; cases A v <;> rfl
      · rw [h2]; cases A v <;> rfl
  · rw [mgl_neg u v s l h]
    have e3 : (if l / 2 = u then (A v != (s == 1)) else A (l / 2)) = A (l / 2) := by simp [hlu]
    rw [e3]

theorem nae_mg (F : List (List ℕ)) (n u v s : ℕ) (hs : s = 0 ∨ s = 1) (hu : n ≤ u)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n)
    (A : ℕ → Bool) (d : ℕ) (hd : d < F.length) (h : naeL F A d) :
    naeL (mg u v s F) (fun x => if x = u then (A v != (s == 1)) else A x) d := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  have hlen := mg_len u v s F d hd
  refine ⟨p, by rw [hlen]; exact hp, q, by rw [hlen]; exact hq, ?_⟩
  beta_reduce
  rw [mg_lit u v s F d hd p hp, mg_lit u v s F d hd q hq]
  have hpu : ¬ (F.getD d []).getD p 0 / 2 = u := by have := hvars d hd p hp; omega
  have hqu : ¬ (F.getD d []).getD q 0 / 2 = u := by have := hvars d hd q hq; omega
  rw [ev_mg A u v s _ hs hpu, ev_mg A u v s _ hs hqu]
  exact hne

theorem vars_mg_card (F : List (List ℕ)) (n u v s : ℕ) (hv : v < n)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n) :
    (varsL (mg u v s F) (Finset.range (mg u v s F).length)).card ≤ n := by
  have hsub : varsL (mg u v s F) (Finset.range (mg u v s F).length) ⊆ insert u ((Finset.range n).erase v) := by
    intro x hx
    simp only [varsL, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
    obtain ⟨c, hc, p, hp, hxe⟩ := hx
    rw [mg_length] at hc
    rw [mg_len u v s F c hc] at hp
    rw [mg_lit u v s F c hc p hp] at hxe
    have hb := hvars c hc p hp
    rw [← hxe, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
    by_cases h : (F.getD c []).getD p 0 / 2 = v
    · left
      rw [mgl_pos u v s _ h]
      omega
    · right
      rw [mgl_neg u v s _ h]
      exact ⟨h, hb⟩
  calc (varsL (mg u v s F) (Finset.range (mg u v s F).length)).card
      ≤ (insert u ((Finset.range n).erase v)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range n).erase v).card + 1 := Finset.card_insert_le _ _
    _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]; omega

theorem not_z0_fresh (F : List (List ℕ)) (n u v s : ℕ) (hs : s = 0 ∨ s = 1) (hu : n ≤ u) (hv : v < n)
    (hlen : n < F.length)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n)
    (hmin : ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d) :
    ¬ z0 (mg u v s F) := by
  have hL : (mg u v s F).length = F.length := mg_length u v s F
  apply not_z0
  · intro c hc
    rw [hL] at hc
    obtain ⟨A, hA⟩ := hmin c hc
    refine ⟨fun x => if x = u then (A v != (s == 1)) else A x, ?_⟩
    intro d hd hdc
    rw [hL] at hd
    exact nae_mg F n u v s hs hu hvars A d hd (hA d hd hdc)
  · have h := vars_mg_card F n u v s hv hvars
    rw [hL] at h ⊢
    omega

def litv (w l : ℕ) : Bool := w.testBit (l / 2) != (l % 2 == 1)

def goodOn (F : List (List ℕ)) (s : List Bool) (w : ℕ) : Bool :=
  (List.range F.length).all fun c => !(s.getD c false) ||
    ((F.getD c []).any fun l => litv w l != litv w ((F.getD c []).getD 0 0))

theorem goodOn_nae (F : List (List ℕ)) (s : List Bool) (w : ℕ) (h : goodOn F s w = true) (c : ℕ)
    (hc : c < F.length) (hs : s.getD c false = true) : naeL F (fun x => w.testBit x) c := by
  simp only [goodOn, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, bne_iff_ne] at h
  rcases h c hc with h1 | ⟨l, hl, hne⟩
  · rw [hs] at h1
    cases h1
  · obtain ⟨p, hp, hpl⟩ := List.getElem_of_mem hl
    have h0 : 0 < (F.getD c []).length := by omega
    refine ⟨p, hp, 0, h0, ?_⟩
    beta_reduce
    rw [List.getD_eq_getElem _ _ hp, hpl]
    exact hne

def hallBad (F : List (List ℕ)) (Y V : List ℕ) : Bool :=
  decide (V.length < Y.length) && decide (Y.Nodup) &&
  (Y.all fun c => decide (c < F.length) && (F.getD c []).all fun l => decide (l / 2 ∈ V))

theorem hall_sound (F : List (List ℕ)) (Y V : List ℕ) (h : hallBad F Y V = true) :
    (∀ c ∈ Y, c < F.length) ∧ (varsL F Y.toFinset).card < Y.toFinset.card := by
  simp only [hallBad, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hnd⟩, hall⟩ := h
  refine ⟨fun c hc => (hall c hc).1, ?_⟩
  have hsub : varsL F Y.toFinset ⊆ V.toFinset := by
    intro x hx
    simp only [varsL, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hcY, p, hp, hxe⟩ := hx
    have hmem : (F.getD c []).getD p 0 ∈ F.getD c [] := by
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    rw [List.mem_toFinset, ← hxe]
    exact (hall c hcY).2 _ hmem
  calc (varsL F Y.toFinset).card ≤ V.toFinset.card := Finset.card_le_card hsub
    _ ≤ V.length := List.toFinset_card_le V
    _ < Y.length := hlen
    _ = Y.toFinset.card := (List.toFinset_card_of_nodup hnd).symm

def nz (F : List (List ℕ)) (W : List ℕ) (Ys : List (List ℕ × List ℕ)) : Bool :=
  (Ys.all fun y => hallBad F y.1 y.2) &&
  (allBools F.length).all fun s =>
    (W.any fun w => goodOn F s w) || (Ys.any fun y => y.1.all fun c => s.getD c false)

theorem nz_sound (F : List (List ℕ)) (W : List ℕ) (Ys : List (List ℕ × List ℕ)) (h : nz F W Ys = true) :
    ¬ z0 F := by
  rintro ⟨X, hX, hbad, hhall⟩
  simp only [nz, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨hY, hS⟩ := h
  obtain ⟨s, hs⟩ : ∃ s : List Bool, s = (List.range F.length).map fun c => decide (c ∈ X) := ⟨_, rfl⟩
  have hslen : s.length = F.length := by rw [hs, List.length_map, List.length_range]
  have hsc : ∀ c : ℕ, c < F.length → s.getD c false = decide (c ∈ X) := by
    intro c hc
    have hc2 : c < s.length := by rw [hslen]; exact hc
    rw [List.getD_eq_getElem _ _ hc2]
    subst hs
    rw [List.getElem_map, List.getElem_range]
  have hsm : s ∈ allBools F.length := by
    have h := mem_allBools s
    rw [hslen] at h
    exact h
  rcases hS s hsm with ⟨w, _, hw⟩ | ⟨y, hy, hyall⟩
  · apply hbad
    refine ⟨fun x => w.testBit x, fun c hc => ?_⟩
    have hcl : c < F.length := Finset.mem_range.mp (hX hc)
    refine goodOn_nae F s w hw c hcl ?_
    rw [hsc c hcl]
    exact decide_eq_true hc
  · obtain ⟨hlt, hcard⟩ := hall_sound F y.1 y.2 (hY y hy)
    have hsubX : y.1.toFinset ⊆ X := by
      intro c hc
      rw [List.mem_toFinset] at hc
      have hcs := hyall c hc
      rw [hsc c (hlt c hc)] at hcs
      exact of_decide_eq_true hcs
    have hle := hhall _ hsubX
    omega

def pairOK (F : List (List ℕ)) (n : ℕ) (tbl : List (ℕ × List ℕ × List (List ℕ × List ℕ))) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v => (u == v) ||
    (decide ((tbl.getD (u * n + v) (0, [], [])).1 < 2) &&
     nz (mg u v (tbl.getD (u * n + v) (0, [], [])).1 F) (tbl.getD (u * n + v) (0, [], [])).2.1
       (tbl.getD (u * n + v) (0, [], [])).2.2)

theorem pair_sound (F : List (List ℕ)) (n : ℕ) (tbl : List (ℕ × List ℕ × List (List ℕ × List ℕ)))
    (h : pairOK F n tbl = true) (u v : ℕ) (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    ¬ (z0 (mg u v 0 F) ∧ z0 (mg u v 1 F)) := by
  simp only [pairOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h u hu v hv with h1 | ⟨hs, hnz⟩
  · exact absurd h1 huv
  · rintro ⟨h0, h1⟩
    have hz := nz_sound _ _ _ hnz
    have hs2 : (tbl.getD (u * n + v) (0, [], [])).1 = 0 ∨ (tbl.getD (u * n + v) (0, [], [])).1 = 1 := by omega
    rcases hs2 with e | e
    · rw [e] at hz
      exact hz h0
    · rw [e] at hz
      exact hz h1

theorem no_pair (F : List (List ℕ)) (n : ℕ) (tbl : List (ℕ × List ℕ × List (List ℕ × List ℕ)))
    (hlen : n < F.length)
    (hvars : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < n)
    (hmin : ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d)
    (hpair : pairOK F n tbl = true) :
    ¬ ∃ u v : ℕ, u ≠ v ∧ z0 (mg u v 0 F) ∧ z0 (mg u v 1 F) := by
  rintro ⟨u, v, huv, h0, h1⟩
  by_cases hv : v < n
  · by_cases hu : u < n
    · exact pair_sound F n tbl hpair u v hu hv huv ⟨h0, h1⟩
    · exact not_z0_fresh F n u v 0 (Or.inl rfl) (Nat.le_of_not_lt hu) hv hlen hvars hmin h0
  · have he : mg u v 0 F = F := by
      apply mg_self
      intro C hC l hl hlv
      obtain ⟨c, hc, hcC⟩ := List.getElem_of_mem hC
      obtain ⟨p, hp, hpl⟩ := List.getElem_of_mem hl
      have hp2 : p < (F.getD c []).length := by
        rw [List.getD_eq_getElem _ _ hc, hcC]
        exact hp
      have hb := hvars c hc p hp2
      have e1 : (F.getD c []).getD p 0 = l := by
        rw [List.getD_eq_getElem _ _ hp2]
        have e0 : F.getD c [] = C := by rw [List.getD_eq_getElem _ _ hc, hcC]
        simp only [e0]
        exact hpl
      rw [e1] at hb
      omega
    rw [he] at h0
    have hc := vars_card F n hvars
    exact not_z0 F hmin (by omega) h0

end PEqualNP.Outside.L_lib_26122

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_26122 : (
  ∃ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
      S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
    let z0 : List (List ℕ) → Prop := fun F =>
      ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
        ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
    let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
      F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
    let has : ℕ → ℕ → Prop := fun c v => ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v
    Cl.length = n + 1 ∧ bad Cl ∧ minl Cl ∧
    (∀ c : ℕ, c < Cl.length → (3 ≤ (Cl.getD c []).length ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
    (∀ v : ℕ, v < n → ∃ c1 c2 c3 : ℕ, c1 < c2 ∧ c2 < c3 ∧ c3 < Cl.length ∧ has c1 v ∧ has c2 v ∧ has c3 v) ∧
    (¬ ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) ∧
    (¬ (∃ u v : ℕ, u ≠ v ∧ z0 (mg u v 0 Cl) ∧ z0 (mg u v 1 Cl)))
  ) := by
  refine ⟨[[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]], 8, ?_⟩
  dsimp only
  have hmin : ∀ c : ℕ, c < ([[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]]).length → ∃ A : ℕ → Bool,
      ∀ d : ℕ, d < ([[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]]).length → d ≠ c → PEqualNP.Outside.L_lib_26122.naeL [[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]] A d := by
    intro c hc
    refine ⟨fun v => Nat.testBit ([102, 16, 147, 217, 199, 31, 195, 143, 145].getD c 0) v, ?_⟩
    revert c
    decide +kernel
  have hvars : ∀ c : ℕ, c < ([[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]]).length → ∀ p : ℕ, p < (([[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]]).getD c []).length →
      (([[0, 14, 8, 13, 6], [2, 4, 0, 10], [7, 8, 2], [7, 10, 13], [7, 4, 14], [10, 1, 14], [5, 9, 2], [13, 9, 11], [2, 6, 1]]).getD c []).getD p 0 / 2 < 8 := by
    decide +kernel
  refine ⟨by decide, ?_, hmin, ?_, ?_, ?_, ?_⟩
  · rintro ⟨A, hA⟩
    exact PEqualNP.Outside.L_lib_26122.chk_sound _ 8 0 [] (by decide +kernel) A (fun j hj => absurd hj (Nat.not_lt_zero j)) hA
  · decide +kernel
  · intro v hv
    refine ⟨[0, 1, 1, 0, 0, 1, 0, 0].getD v 0, [1, 2, 4, 2, 2, 3, 3, 4].getD v 0, [5, 6, 6, 3, 6, 5, 7, 5].getD v 0, ?_⟩
    revert v
    decide +kernel
  · exact PEqualNP.Outside.L_lib_26122.no_cut _ 8 [63, 185, 112, 154, 196, 217, 103, 20, 210, 68, 184, 44, 145, 159, 175, 31, 32, 76, 99, 239, 56, 204] (by decide) hvars (by decide +kernel) (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_26122.no_pair _ 8 [(0, [], []), (0, [20, 29, 56, 32, 44, 16, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7])]), (0, [112, 57, 27, 56, 32, 18, 16, 96, 97], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 3, 4, 5, 6, 7])]), (0, [20, 23, 49, 32, 18, 16, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 4, 5, 6, 7])]), (0, [47, 46, 45, 44, 15, 32, 41, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 5, 6, 7])]), (1, [80, 28, 31, 24, 0, 12, 64, 14], [([0, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (0, [30, 20, 7, 56, 32, 18, 16, 4], [([1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 7])]), (0, [4, 20, 56, 32, 18, 16, 25, 17], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [20, 30, 56, 32, 44, 16, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7])]), (0, [], []), (0, [2, 27, 32, 56, 18, 16, 66, 26], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 3, 4, 5, 6, 7])]), (0, [4, 20, 23, 51, 32, 16, 68, 22], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (0, [47, 4, 2, 15, 32, 43, 68, 14], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 5, 6, 7])]), (1, [6, 28, 31, 24, 0, 12, 64, 30], [([0, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (0, [46, 20, 7, 32, 56, 18, 16, 6, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 7])]), (0, [26, 20, 56, 32, 18, 16, 27, 4], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [112, 60, 30, 56, 32, 18, 16, 96, 100], [([0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7])]), (0, [4, 29, 32, 56, 20, 16, 68, 28], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 2, 3, 4, 5, 6, 7])]), (0, [], []), (0, [112, 20, 23, 32, 18, 16, 96, 22], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (1, [4, 2, 71, 32, 40, 0, 68, 46], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 5, 6, 7])]), (1, [30, 4, 20, 22, 31, 24, 0, 64], [([0, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (0, [20, 7, 32, 56, 18, 16, 4, 37], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 7])]), (0, [30, 28, 56, 32, 18, 16, 31, 15], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [20, 30, 56, 32, 18, 16, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7])]), (0, [4, 20, 29, 57, 32, 16, 68, 28], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 2, 3, 4, 5, 6, 7])]), (0, [112, 24, 27, 32, 18, 16, 96, 26], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 3, 4, 5, 6, 7])]), (0, [], []), (0, [4, 12, 15, 40, 32, 47, 68, 14], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7])]), (0, [4, 20, 71, 24, 12, 15, 68, 14], [([0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (1, [30, 48, 20, 7, 56, 18, 16, 4], [([0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 7])]), (0, [4, 20, 56, 32, 18, 16, 25, 26], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [62, 4, 60, 30, 56, 32, 44, 68, 46], [([0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7])]), (0, [61, 4, 29, 57, 32, 16, 68, 28], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 2, 3, 4, 5, 6, 7])]), (1, [0, 18, 67, 56, 32, 16, 64, 42], [([0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 3, 4, 5, 6, 7])]), (0, [4, 20, 23, 48, 32, 55, 68, 22], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (0, [], []), (0, [31, 30, 28, 71, 16, 24, 68, 4], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (1, [20, 7, 48, 56, 18, 16, 4, 30], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 7])]), (0, [4, 28, 56, 32, 18, 16, 25, 17], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (1, [112, 60, 30, 56, 32, 44, 96, 46], [([0, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7])]), (1, [4, 60, 29, 32, 56, 16, 68, 28], [([0, 2, 3, 4, 5, 6, 7, 8], [0, 2, 3, 4, 5, 6, 7])]), (1, [0, 16, 18, 27, 56, 32, 64, 26], [([0, 2, 3, 4, 5, 6, 7, 8], [0, 1, 3, 4, 5, 6, 7])]), (0, [4, 20, 71, 48, 18, 16, 68, 38], [([0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (0, [47, 46, 44, 71, 32, 40, 68, 4], [([0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7])]), (0, [], []), (1, [20, 7, 32, 56, 18, 16, 4, 46], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 7])]), (1, [15, 28, 56, 32, 18, 16, 25, 17], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [4, 20, 70, 56, 32, 18, 16, 30], [([1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7])]), (0, [108, 20, 69, 32, 56, 44, 16, 68, 4], [([0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7])]), (0, [80, 67, 32, 56, 18, 16, 64, 97], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 3, 4, 5, 6, 7])]), (1, [112, 20, 23, 48, 36, 39, 68, 22], [([0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (1, [4, 15, 32, 40, 2, 0, 68, 14], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 5, 6, 7])]), (1, [28, 71, 24, 0, 12, 15, 68, 14], [([0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 6, 7])]), (0, [], []), (0, [30, 20, 31, 56, 32, 18, 16, 4], [([1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6])]), (0, [4, 20, 56, 32, 18, 16, 68, 30], [([0, 1, 2, 3, 4, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7])]), (0, [97, 20, 32, 56, 44, 16, 68, 4], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 2, 3, 4, 5, 6, 7])]), (0, [112, 99, 32, 56, 18, 16, 96, 97], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 3, 4, 5, 6, 7])]), (0, [97, 20, 71, 32, 18, 16, 68, 4], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7])]), (0, [47, 46, 99, 44, 71, 32, 68, 4], [([0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7])]), (1, [14, 28, 24, 0, 12, 15, 64, 80], [([0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7])]), (0, [30, 20, 31, 56, 32, 18, 16, 4], [([1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 7])]), (0, [], [])] (by decide) hvars hmin (by decide +kernel)
