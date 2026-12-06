import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30861_aux

inductive Cert where
  | leaf (P Q : List ℕ) (i j : ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.pow 2 u)

def bit (T l : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div T (Nat.pow 2 l)) 2) 1

theorem bit_eq_testBit (T l : ℕ) : bit T l = T.testBit l := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| 2 ^ u).testBit l = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if Nat.beq x a then true else memNat x as

theorem memNat_true {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    unfold memNat at h
    cases hq : Nat.beq x a
    · rw [hq] at h; exact List.mem_cons_of_mem a (memNat_true h)
    · exact (Nat.eq_of_beq_eq_true hq) ▸ List.mem_cons_self

theorem sub_of_land {R G : ℕ} (h : Nat.beq (Nat.land R G) R = true) :
    ∀ l, R.testBit l = true → G.testBit l = true := by
  intro l hl
  have heq : Nat.land R G = R := Nat.eq_of_beq_eq_true h
  have htb : (R &&& G).testBit l = R.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

def chainCodes : List ℕ → List ℕ
  | x :: y :: r => (32 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (32 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 32 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (32 * v + w)) X && chk n N a b no G (setBit X (32 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (32 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (32 * z + y)) ∨ lastD P = z
  | [], _, z, hz => by cases hz
  | [x], _, z, hz => by
    right
    simp only [List.mem_singleton] at hz
    rw [hz]; rfl
  | x :: y :: r, h, z, hz => by
    simp only [chainCodes, List.mem_cons, forall_eq_or_imp] at h
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact Or.inl ⟨y, by simp, h.1⟩
    · rcases chain_closed C (y :: r) h.2 z hz2 with ⟨y2, hy2, ha⟩ | hl
      · exact Or.inl ⟨y2, List.mem_cons_of_mem _ hy2, ha⟩
      · right
        simpa only [lastD] using hl

theorem lasso_closed (n a : ℕ) (C : ℕ → Prop)
    (P : List ℕ) (i : ℕ) (h : lassoOK n a P i = true) (hC : ∀ c ∈ lassoCodes P i, C c) :
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (32 * z + y) := by
  simp only [lassoOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hh, hi⟩, hr⟩ := h
  have hi2 : i < P.length := Nat.le_of_ble_eq_true hi
  simp only [lassoCodes, List.mem_cons, forall_eq_or_imp] at hC
  refine ⟨?_, fun z hz => Nat.le_of_ble_eq_true (hr z hz), ?_⟩
  · cases P with
    | nil => exact Bool.noConfusion hh
    | cons x r =>
      have hx : x = a := Nat.eq_of_beq_eq_true hh
      rw [← hx]; exact List.mem_cons_self
  · intro z hz
    rcases chain_closed C P hC.2 z hz with h1 | h2
    · exact h1
    · refine ⟨P.getD i 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        exact List.getElem_mem hi2
      · rw [← h2]; exact hC.1

theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hcl : ∀ z ∈ S, ∃ y ∈ S, y ∈ M.getD z []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ t, p t ∈ S ∧ p (t + 1) ∈ M.getD (p t) [] := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ S then Classical.choose (hcl x h) else x
  have hf : ∀ x, x ∈ S → f x ∈ S ∧ f x ∈ M.getD x [] := by
    intro x hx
    have hs := Classical.choose_spec (hcl x hx)
    simp only [f]
    split
    · exact hs
    · next h2 => exact absurd hx h2
  have hin : ∀ t, f^[t] a ∈ S := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun t => f^[t] a, rfl, fun t => ⟨hin t, ?_⟩⟩
  show f^[t + 1] a ∈ M.getD (f^[t] a) []
  rw [Function.iterate_succ_apply']; exact (hf _ (hin t)).2

theorem mask_mem : ∀ (P : List ℕ) (acc x : ℕ),
    (acc.testBit x = true ∨ x ∈ P) → (P.foldl setBit acc).testBit x = true
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: r, acc, x, h => by
    rw [List.foldl_cons]
    apply mask_mem r
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · left; rw [setBit_testBit]; simp
      · right; exact h

theorem mask_disj (P Q : List ℕ) (h : Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0 = true) :
    ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := by
  intro x hx y hy he
  subst he
  have h0 : maskOf P &&& maskOf Q = 0 := Nat.eq_of_beq_eq_true h
  have hp : (maskOf P).testBit x = true := mask_mem P 0 x (Or.inr hx)
  have hq : (maskOf Q).testBit x = true := mask_mem Q 0 x (Or.inr hy)
  have h1 : (maskOf P &&& maskOf Q).testBit x = true := by
    rw [Nat.testBit_and, hp, hq]; rfl
  rw [h0] at h1
  simp at h1

theorem mask_bit (P : List ℕ) (x : ℕ) (hx : x ∈ P) : (maskOf P).testBit x = true :=
  mask_mem P 0 x (Or.inr hx)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 32)
    (h : chkTop n N a b L c = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let Goal := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  rw [chkTop, Bool.and_eq_true] at h
  obtain ⟨hadj, h⟩ := h
  suffices aux : ∀ (d : Cert) (G X : ℕ),
      (∀ u x, u < n → x < n → G.testBit (32 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (32 * u + x) = true → x ∉ M.getD u []) →
      chk n N a b d G X = true → Goal by
    refine aux c (maskOf L) 0 ?_ ?_ h
    · intro u x hu hx hb
      simp only [adjB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        bit_eq_testBit] at hadj
      rcases hadj u hu x hx with h1 | h1
      · rw [h1] at hb; exact Bool.noConfusion hb
      · exact (hM u hu).1 _ (memNat_true h1)
    · intro u x _ _ hb
      simp at hb
  intro d
  induction d with
  | leaf Pl Ql i j =>
    intro G X hG _ hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hp, hq⟩, hs⟩, hd⟩ := hc
    have hC : ∀ k ∈ lassoCodes Pl i ++ lassoCodes Ql j, G.testBit k = true :=
      fun k hk => sub_of_land hs k (mask_bit _ k hk)
    obtain ⟨haP, hrP, hclP⟩ := lasso_closed n a (fun k => G.testBit k = true) Pl i hp
      (fun k hk => hC k (List.mem_append_left _ hk))
    obtain ⟨hbQ, hrQ, hclQ⟩ := lasso_closed n b (fun k => G.testBit k = true) Ql j hq
      (fun k hk => hC k (List.mem_append_right _ hk))
    obtain ⟨p, hp0, hpw⟩ := walk_of_closed M Pl a haP
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclP z hz
        exact ⟨y, hy, hG z y (hrP z hz) (hrP y hy) hk⟩)
    obtain ⟨q, hq0, hqw⟩ := walk_of_closed M Ql b hbQ
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclQ z hz
        exact ⟨y, hy, hG z y (hrQ z hz) (hrQ y hy) hk⟩)
    exact ⟨p, q, hp0, hq0, fun t => ⟨(hpw t).2, (hqw t).2⟩,
      fun s t => mask_disj Pl Ql hd _ (hpw s).1 _ (hqw t).1⟩
  | dead v =>
    intro G X _ hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hv2, hlen2⟩, hs⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hlen : (N.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      by_contra hnot
      have hnm : memNat w (N.getD v []) = false := by
        cases hq : memNat w (N.getD v []) with
        | false => rfl
        | true => exact (hnot (List.mem_toFinset.mpr (memNat_true hq))).elim
      have hnv : Nat.beq w v = false := by
        cases hq : Nat.beq w v with
        | false => rfl
        | true => exact (hne (Nat.eq_of_beq_eq_true hq)).elim
      have hin : 32 * v + w ∈ deadCodes n N v := by
        unfold deadCodes
        refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [hnv, hnm]; rfl
      exact hX v w hv hlt (sub_of_land hs _ (mask_bit _ _ hin)) hm
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro G X hG hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv2, hw2⟩, hy⟩, hno⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hw : w < n := Nat.le_of_ble_eq_true hw2
    by_cases hm : w ∈ M.getD v []
    · apply iy (setBit G (32 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (32 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]

def arcs : List ℕ := [1,2,43,44,67,68,100,101,133,134,166,174,199,207,232,240,273,274,298,307,340,341,342,354,355,364,365,386,387,397,418,419,454,455,487,488,520,521,553,554,562,585,586,608,618,640,641,661,672,673,704,705,725]

noncomputable def l25 : Cert := (.leaf [2,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l26 : Cert := (.leaf [2,5,14,7,16,9,19,0] [22,1,11,3,4,6,15,8,17,10] 0 0)
noncomputable def l27 : Cert := (.leaf [2,7,16,9,19,0] [22,1,11,3,4,6,15,8,17,10] 0 0)
noncomputable def l28 : Cert := (.leaf [2,9,19,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l29 : Cert := (.leaf [2,11] [22,1,12,3,4,6,7,8,17,10] 0 0)
noncomputable def l30 : Cert := (.leaf [2,12] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l31 : Cert := (.leaf [2,13] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l32 : Cert := (.leaf [2,14,7,16,9,19,0] [22,1,11,3,4,6,15,8,17,10] 0 0)
noncomputable def l33 : Cert := (.leaf [2,16,9,19,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l34 : Cert := (.leaf [2,17,9,19,0] [22,1,11,3,4,6,7,8,18,10] 0 0)
noncomputable def l35 : Cert := (.leaf [2,18,9,19,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l36 : Cert := (.leaf [2,19,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l37 : Cert := (.leaf [2,20,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l38 : Cert := (.leaf [2,21,0] [22,1,11,3,4,6,7,8,17,10] 0 0)
noncomputable def l52 : Cert := (.leaf [2,4,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l53 : Cert := (.leaf [2,4] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l54 : Cert := (.leaf [2,4,7,16,9,19,0] [22,1,11,3,5,6,15,8,17,10] 0 0)
noncomputable def l55 : Cert := (.leaf [2,4,9,19,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l56 : Cert := (.leaf [2,4,11] [22,1,12,3,5,6,7,8,17,10] 0 0)
noncomputable def l57 : Cert := (.leaf [2,4,12] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l58 : Cert := (.leaf [2,4,13] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l59 : Cert := (.leaf [2,4,14,7,16,9,19,0] [22,1,11,3,5,6,15,8,17,10] 0 0)
noncomputable def l60 : Cert := (.leaf [2,4,16,9,19,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l61 : Cert := (.leaf [2,4,17,9,19,0] [22,1,11,3,5,6,7,8,18,10] 0 0)
noncomputable def l62 : Cert := (.leaf [2,4,18,9,19,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l63 : Cert := (.leaf [2,4,19,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l64 : Cert := (.leaf [2,4,20,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l65 : Cert := (.leaf [2,4,21,0] [22,1,11,3,5,6,7,8,17,10] 0 0)
noncomputable def l79 : Cert := (.leaf [2,4,6,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l80 : Cert := (.leaf [2,4,6] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l81 : Cert := (.leaf [2,4,6] [22,1,11,3,5,14,7,8,17,10] 1 0)
noncomputable def l82 : Cert := (.leaf [2,4,6,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l83 : Cert := (.leaf [2,4,6,11] [22,1,12,3,5,14,7,8,17,10] 0 0)
noncomputable def l84 : Cert := (.leaf [2,4,6,12] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l85 : Cert := (.leaf [2,4,6,13] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l86 : Cert := (.leaf [2,4,6,16,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l87 : Cert := (.leaf [2,4,6,17,9,19,0] [22,1,11,3,5,14,7,8,18,10] 0 0)
noncomputable def l88 : Cert := (.leaf [2,4,6,18,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l89 : Cert := (.leaf [2,4,6,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l90 : Cert := (.leaf [2,4,6,20,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l91 : Cert := (.leaf [2,4,6,21,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l92 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 1)
noncomputable def l93 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 3)
noncomputable def l94 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 4)
noncomputable def l95 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,10] 0 0)
noncomputable def l96 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 2)
noncomputable def l97 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,12,3,5,14,7] 0 2)
noncomputable def l98 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,13] 0 3)
noncomputable def l99 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 5)
noncomputable def l100 : Cert := (.leaf [2,4,6,15,8,18,9,19,0] [22,1,11,3,5,14,7,17,10] 0 0)
noncomputable def l101 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,18,10] 0 0)
noncomputable def l102 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,20] 0 1)
noncomputable def l103 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,21] 0 1)
noncomputable def l104 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7] 0 0)
noncomputable def l116 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 1)
noncomputable def l117 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 3)
noncomputable def l118 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 4)
noncomputable def l119 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 6)
noncomputable def l120 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 2)
noncomputable def l121 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,12,3,5,14,7,16,9] 0 2)
noncomputable def l122 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,13] 0 3)
noncomputable def l123 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 5)
noncomputable def l124 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 7)
noncomputable def l125 : Cert := (.leaf [2,4,6,15,8,18,10,20,0] [22,1,11,3,5,14,7,16,9,17] 0 8)
noncomputable def l126 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,18] 0 8)
noncomputable def l127 : Cert := (.leaf [2,4,6,15,8,17,10,21,0] [22,1,11,3,5,14,7,16,9,20] 0 1)
noncomputable def l128 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,21] 0 1)
noncomputable def l129 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9] 0 0)
noncomputable def l130 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13] 0 1)
noncomputable def l131 : Cert := (.leaf [2,3,5,14,7,16,9,19,0] [22,1,11,13,4,6,15,8,17,10] 0 0)
noncomputable def l132 : Cert := (.leaf [2,3,5,14,7,16,9,19,0] [22,1,11,13,6,15,8,17,10] 0 0)
noncomputable def l133 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,8,17,10] 0 0)
noncomputable def l134 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,10] 0 0)
noncomputable def l135 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13] 0 2)
noncomputable def l136 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,12,13] 0 2)
noncomputable def l137 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,15,8,17,10] 0 0)
noncomputable def l138 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,17,10] 0 0)
noncomputable def l139 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,18,10] 0 0)
noncomputable def l140 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,20] 0 1)
noncomputable def l141 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13,21] 0 1)
noncomputable def l142 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,13] 0 0)
noncomputable def l143 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14] 0 1)
noncomputable def l144 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14] 0 3)
noncomputable def l145 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14] 0 4)
noncomputable def l146 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,8,17,10] 0 0)
noncomputable def l147 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,10] 0 0)
noncomputable def l148 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14] 0 2)
noncomputable def l149 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,12,3,5,14] 0 2)
noncomputable def l150 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,13] 0 3)
noncomputable def l151 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,15,8,17,10] 0 0)
noncomputable def l152 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,17,10] 0 0)
noncomputable def l153 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,18,10] 0 0)
noncomputable def l154 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,20] 0 1)
noncomputable def l155 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14,21] 0 1)
noncomputable def l156 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,14] 0 0)
noncomputable def l157 : Cert := (.leaf [2,4,6,15,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l158 : Cert := (.leaf [2,4,6,15] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l159 : Cert := (.leaf [2,4,6,15] [22,1,11,3,5,14,7,8,17,10] 1 0)
noncomputable def l160 : Cert := (.leaf [2,4,6,15] [22,1,11,3,5,14,7,8,17,10] 2 0)
noncomputable def l161 : Cert := (.leaf [2,4,6,15,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l162 : Cert := (.leaf [2,4,6,15,11] [22,1,12,3,5,14,7,8,17,10] 0 0)
noncomputable def l163 : Cert := (.leaf [2,4,6,15,12] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l164 : Cert := (.leaf [2,4,6,15,13] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l165 : Cert := (.leaf [2,4,6,15,16,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l166 : Cert := (.leaf [2,4,6,15,17,9,19,0] [22,1,11,3,5,14,7,8,18,10] 0 0)
noncomputable def l167 : Cert := (.leaf [2,4,6,15,18,9,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l168 : Cert := (.leaf [2,4,6,15,19,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l169 : Cert := (.leaf [2,4,6,15,20,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l170 : Cert := (.leaf [2,4,6,15,21,0] [22,1,11,3,5,14,7,8,17,10] 0 0)
noncomputable def l171 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 1)
noncomputable def l172 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 3)
noncomputable def l173 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 4)
noncomputable def l174 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 6)
noncomputable def l175 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16,10] 0 0)
noncomputable def l176 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 2)
noncomputable def l177 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,12,3,5,14,7,16] 0 2)
noncomputable def l178 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16,13] 0 3)
noncomputable def l179 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 5)
noncomputable def l180 : Cert := (.leaf [2,4,6,15,8,18,9,19,0] [22,1,11,3,5,14,7,16,17,10] 0 0)
noncomputable def l181 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16,18,10] 0 0)
noncomputable def l182 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16,20] 0 1)
noncomputable def l183 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16,21] 0 1)
noncomputable def l184 : Cert := (.leaf [2,4,6,15,8,17,9,19,0] [22,1,11,3,5,14,7,16] 0 0)
noncomputable def l198 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 1)
noncomputable def l199 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 3)
noncomputable def l200 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 4)
noncomputable def l201 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 6)
noncomputable def l202 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 8)
noncomputable def l203 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 2)
noncomputable def l204 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,12,3,5,14,7,16,9,19] 0 2)
noncomputable def l205 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19,13] 0 3)
noncomputable def l206 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 5)
noncomputable def l207 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 7)
noncomputable def l208 : Cert := (.leaf [2,4,6,15,8,18,10,20,0] [22,1,11,3,5,14,7,16,9,19,17] 0 8)
noncomputable def l209 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19,18] 0 8)
noncomputable def l210 : Cert := (.leaf [2,4,6,15,8,17,10,21,0] [22,1,11,3,5,14,7,16,9,19,20] 0 1)
noncomputable def l211 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19,21] 0 1)
noncomputable def l212 : Cert := (.leaf [2,4,6,15,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19] 0 0)
noncomputable def l213 : Cert := (.leaf [2,4,6,15,8,17,10,21] [22,0,1,11,3,5,14,7,16,9,19] 0 1)
noncomputable def l214 : Cert := (.leaf [2,4,6,15,8,17,10,21] [22,0,1,11,3,5,14,7,16,9,19] 1 1)
noncomputable def l215 : Cert := (.leaf [2,4,6,15,8,17,10,21] [22,0,1,11,3,5,14,7,16,9,19] 2 1)
noncomputable def l216 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,8,17,10] 0 1)
noncomputable def l217 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,10] 0 1)
noncomputable def l218 : Cert := (.leaf [2,4,6,15,8,17,10,21,11] [22,0,1,12,3,5,14,7,16,9,19] 0 1)
noncomputable def l219 : Cert := (.leaf [2,4,6,15,8,17,10,21,12] [22,0,1,11,3,5,14,7,16,9,19] 0 1)
noncomputable def l220 : Cert := (.leaf [2,4,6,15,8,17,10,21,13] [22,0,1,11,3,5,14,7,16,9,19] 0 1)
noncomputable def l221 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,15,8,17,10] 0 1)
noncomputable def l222 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,17,10] 0 1)
noncomputable def l223 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,18,10] 0 1)
noncomputable def l224 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21,20] 0 1)
noncomputable def l225 : Cert := (.leaf [2,4,6,7,16,9,19,0] [22,21] 0 0)
noncomputable def l232 : Cert := (.leaf [2,3,5,6,7,8,17,10,20,1,11] [22,0,4] 0 0)
noncomputable def l234 : Cert := (.leaf [2,3,5,14,7,8,17,10,20,1,11] [22,0,4,6] 0 0)
noncomputable def l291 : Cert := (.leaf [2,4,6,7,16] [22,1,11,3,5,14,9,10] 2 0)
noncomputable def l292 : Cert := (.leaf [2,4,6,7,16,15] [22,1,11,3,5,14,9,10] 3 0)
noncomputable def l301 : Cert := (.leaf [2,4,6,7] [22,1,11,3,5,14,16,9,10] 2 0)
noncomputable def l303 : Cert := (.leaf [2,4,6,7,15] [22,1,11,3,5,14,16,9,10] 3 0)
noncomputable def l320 : Cert := (.leaf [2,4,6,7,16,9,0] [22,1,11,3,5,14,19,10] 0 0)
noncomputable def l322 : Cert := (.leaf [2,4,6,7,16,9] [22,0,1,11,3,5,14,19] 2 1)
noncomputable def l323 : Cert := (.leaf [2,4,6,7,8,17,9] [22,0,1,11,3,5,14,19] 4 1)
noncomputable def l324 : Cert := (.leaf [2,4,6,7,16,9,15] [22,0,1,11,3,5,14,19] 3 1)
noncomputable def l330 : Cert := (.leaf [2,4,6,7,16,15] [22,0,1,11,3,5,14,19] 3 1)
noncomputable def l346 : Cert := (.leaf [2,4,1,11] [22,21,3,5,6,7,8,17,10] 0 1)
noncomputable def l347 : Cert := (.leaf [2,4,1,11] [22,21,5,6,7,8,17,10] 0 1)
noncomputable def l348 : Cert := (.leaf [2,4,1,11] [22,21,7,8,17,10] 0 1)
noncomputable def l349 : Cert := (.leaf [2,4,1,11] [22,21,9,10] 0 1)
noncomputable def l350 : Cert := (.leaf [2,4,1,11] [22,21,14,7,8,17,10] 0 1)
noncomputable def l351 : Cert := (.leaf [2,4,1,11] [22,21,16,9,10] 0 1)
noncomputable def l352 : Cert := (.leaf [2,4,1,11] [22,21,19,10] 0 1)
noncomputable def l359 : Cert := (.leaf [2,3,4] [22,1,11,13,5,6,7,8,17,10] 1 0)
noncomputable def l360 : Cert := (.leaf [2,3,4] [22,1,11,13,7,8,17,10] 1 0)
noncomputable def l361 : Cert := (.leaf [2,3,4] [22,1,11,13,9,10] 1 0)
noncomputable def l362 : Cert := (.leaf [2,3,4] [22,1,11,13,14,7,8,17,10] 1 0)
noncomputable def l363 : Cert := (.leaf [2,3,4] [22,1,11,13,16,9,10] 1 0)
noncomputable def l364 : Cert := (.leaf [2,3,4] [22,0,1,11,13,19] 1 1)
noncomputable def l376 : Cert := (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7] 4 1)
noncomputable def l378 : Cert := (.leaf [2,4,6,7,8,17,9,19] [22,0,1,11,3,5,14] 4 1)
noncomputable def l380 : Cert := (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7,16] 4 1)
noncomputable def l395 : Cert := (.leaf [2,3,5,6,1,11] [22,0,4,15,8,17,10] 0 0)
noncomputable def l396 : Cert := (.leaf [2,3,5,6] [22,0,4,15,8,17,10] 1 0)
noncomputable def l397 : Cert := (.leaf [2,3,5,6] [22,0,4,15,8,17,10] 2 0)
noncomputable def l399 : Cert := (.leaf [2,3,5,6,14] [22,0,4,15,8,17,10] 3 0)
noncomputable def l410 : Cert := (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7] 3 1)
noncomputable def l412 : Cert := (.leaf [2,4,6,7,16,9,19,15] [22,0,1,11,3,5,14] 3 1)
noncomputable def l413 : Cert := (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7,16] 3 1)
noncomputable def l427 : Cert := (.leaf [2,3,5,14,7] [22,0,6,15,8,17,10] 0 0)
noncomputable def l428 : Cert := (.leaf [2,4,5,14,7] [22,0,6,15,8,17,10] 1 0)
noncomputable def l430 : Cert := (.leaf [2,3,5,14,7,16,9] [22,0,6,15,8,17,10] 0 0)
noncomputable def l431 : Cert := (.leaf [2,4,5,14,7,16,9] [22,0,6,15,8,17,10] 1 0)
noncomputable def l432 : Cert := (.leaf [2,3,5,14] [22,0,6,7,8,17,10] 0 0)
noncomputable def l433 : Cert := (.leaf [2,4,5,14] [22,0,6,7,8,17,10] 1 0)
noncomputable def l435 : Cert := (.leaf [2,3,5,14,7,16] [22,0,6,15,8,17,10] 0 0)
noncomputable def l436 : Cert := (.leaf [2,4,5,14,7,16] [22,0,6,15,8,17,10] 1 0)
noncomputable def l440 : Cert := (.leaf [2,6,7,16,9,19,0] [22,1,11,3,4] 0 0)
noncomputable def l470 : Cert := (.leaf [2,4,6,7,16,19,0] [22,1,11,3,5,14,9,10] 0 0)
noncomputable def l471 : Cert := (.leaf [2,4,6,7,9,19,0] [22,1,11,3,5,14,16,8,17,10] 0 0)
noncomputable def l472 : Cert := (.leaf [2,4,6,7,19,0] [22,1,11,3,5,14,16,9,10] 0 0)
noncomputable def l544 : Cert := (.leaf [2,4,6,15,8,17,9,0] [22,1,11,3,5,14,7,16,19,10] 0 0)
noncomputable def l545 : Cert := (.leaf [2,4,6,15,8,17,9] [22,0,1,11,3,5,14,7,16,19] 4 1)
noncomputable def l610 : Cert := (.leaf [2,4,6,7] [22,0,15,8,17,10] 0 0)
noncomputable def l611 : Cert := (.leaf [2,4,6,7] [22,0,15,8,17,10] 1 0)
noncomputable def l612 : Cert := (.leaf [2,4,6,7] [22,0,15,8,17,10] 2 0)
noncomputable def l614 : Cert := (.leaf [2,4,6,7,16,9] [22,0,15,8,17,10] 0 0)
noncomputable def l615 : Cert := (.leaf [2,4,6,7,16,9] [22,0,15,8,17,10] 1 0)
noncomputable def l616 : Cert := (.leaf [2,4,6,7,16,9] [22,0,15,8,17,10] 2 0)
noncomputable def l617 : Cert := (.leaf [2,3,5,14] [22,0,15,8,17,10] 0 0)
noncomputable def l618 : Cert := (.leaf [2,4,5,14] [22,0,15,8,17,10] 1 0)
noncomputable def l620 : Cert := (.leaf [2,4,6,7,16] [22,0,15,8,17,10] 0 0)
noncomputable def l621 : Cert := (.leaf [2,4,6,7,16] [22,0,15,8,17,10] 1 0)
noncomputable def l622 : Cert := (.leaf [2,4,6,7,16] [22,0,15,8,17,10] 2 0)
noncomputable def l643 : Cert := (.leaf [2,4,6,15,8,17,9] [22,0,1,11,3,5,14,7,16,19] 3 1)
noncomputable def d58 : Cert := (.split 5 0 (.leaf [2,4,6,7,16,9,19] [22,0,1,11,3,5] 1 1) (.split 5 1 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5] 0 1) (.split 5 2 (.leaf [2,3,5] [22,0,4,6,7,8,17,10] 0 0) (.split 5 3 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5] 0 3) (.split 5 4 (.leaf [2,4,5] [22,1,11,3,14,7,8,17,10] 1 0) (.split 5 7 (.leaf [2,4,5,7,16,9,19] [22,1,11,3,14,6,15,8,17,10] 1 0) (.split 5 8 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,8,17,10] 0 0) (.split 5 9 (.leaf [2,4,5,9,19] [22,1,11,3,14,7,8,17,10] 1 0) (.split 5 10 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,10] 0 0) (.split 5 11 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5] 0 2) (.split 5 12 (.leaf [2,4,6,7,16,9,19,0] [22,1,12,3,5] 0 2) (.split 5 13 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,13] 0 3) (.split 5 15 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,15,8,17,10] 0 0) (.split 5 16 (.leaf [2,4,5,16,9,19] [22,1,11,3,14,7,8,17,10] 1 0) (.split 5 17 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,17,10] 0 0) (.split 5 18 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,18,10] 0 0) (.split 5 19 (.leaf [2,4,5,19] [22,1,11,3,14,7,8,17,10] 1 0) (.split 5 20 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,20] 0 1) (.split 5 21 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5,21] 0 1) (.split 5 22 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,5] 0 0) (.dead 5)))))))))))))))))))))
noncomputable def d67 : Cert := (.split 3 0 (.leaf [2,4,6,7,16,9,19] [22,0,1,11,3] 1 1) (.split 3 1 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3] 0 1) (.split 3 2 (.leaf [2,3] [22,0,4,6,7,8,17,10] 0 0) (.split 3 6 (.leaf [2,4,5,14,7,16,9,19,0] [22,1,11,3,6,15,8,17,10] 0 0) (.split 3 7 (.leaf [2,4,5,14] [22,1,11,3,7,8,17,10] 1 0) (.split 3 8 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,8,17,10] 0 0) (.split 3 9 (.leaf [2,4,5,14] [22,1,11,3,9,10] 1 0) (.split 3 10 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,10] 0 0) (.split 3 11 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3] 0 2) (.split 3 12 (.leaf [2,4,6,7,16,9,19,0] [22,1,12,3] 0 2) (.split 3 13 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,13] 0 3) (.split 3 14 d58 (.split 3 15 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,15,8,17,10] 0 0) (.split 3 16 (.leaf [2,4,5,14] [22,1,11,3,16,9,10] 1 0) (.split 3 17 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,17,10] 0 0) (.split 3 18 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,18,10] 0 0) (.split 3 19 (.leaf [2,4,5,14] [22,0,1,11,3,19] 1 1) (.split 3 20 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,20] 0 1) (.split 3 21 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3,21] 0 1) (.split 3 22 (.leaf [2,4,6,7,16,9,19,0] [22,1,11,3] 0 0) (.dead 3)))))))))))))))))))))
noncomputable def d90 : Cert := (.split 16 0 (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7,16] 1 1) (.split 16 1 l171 (.split 16 2 (.leaf [2,3,5,14,7,16] [22,0,4,6,15,8,17,10] 0 0) (.split 16 3 l172 (.split 16 4 (.leaf [2,4,6,7,16] [22,1,11,3,5,14,9,10] 1 0) (.split 16 5 l173 (.split 16 6 l291 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 l292 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 (.leaf [2,4,6,7,16,19] [22,1,11,3,5,14,9,10] 1 0) (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d116 : Cert := (.split 7 0 (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7] 1 1) (.split 7 1 l92 (.split 7 2 (.leaf [2,3,5,14,7] [22,0,4,6,15,8,17,10] 0 0) (.split 7 3 l93 (.split 7 4 (.leaf [2,4,6,7] [22,1,11,3,5,14,16,9,10] 1 0) (.split 7 5 l94 (.split 7 6 l301 (.split 7 9 (.leaf [2,4,6,7,9,19] [22,1,11,3,5,14,16,8,17,10] 1 0) (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 (.leaf [2,4,6,7,19] [22,1,11,3,5,14,16,9,10] 1 0) (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d139 : Cert := (.split 9 0 l320 (.split 9 1 l116 (.split 9 2 (.leaf [2,3,5,14,7,16,9] [22,0,4,6,15,8,17,10] 0 0) (.split 9 3 l117 (.split 9 4 (.leaf [2,4,6,7,16,9] [22,0,1,11,3,5,14,19] 1 1) (.split 9 5 l118 (.split 9 6 l322 (.split 9 7 l119 (.split 9 8 l323 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l324 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d143 : Cert := (.split 14 0 (.leaf [2,4,6,7,16,9,19] [22,0,1,11,3,5,14] 1 1) (.split 14 1 l143 (.split 14 2 (.leaf [2,3,5,14] [22,0,4,6,7,8,17,10] 0 0) (.split 14 3 l144 (.split 14 4 d67 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 d90 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d116 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 d139 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d166 : Cert := (.split 21 2 l213 (.split 21 3 l346 (.split 21 4 l214 (.split 21 5 l347 (.split 21 6 l215 (.split 21 7 l348 (.split 21 8 l216 (.split 21 9 l349 (.split 21 10 l217 (.split 21 11 l218 (.split 21 12 l219 (.split 21 13 l220 (.split 21 14 l350 (.split 21 15 l221 (.split 21 16 l351 (.split 21 17 l222 (.split 21 18 l223 (.split 21 19 l352 (.split 21 20 l224 (.split 21 22 l225 (.dead 21)))))))))))))))))))))
noncomputable def d188 : Cert := (.split 13 0 (.leaf [2,4,6,7,16,9,19] [22,0,1,11,13] 2 1) (.split 13 1 l130 (.split 13 4 l131 (.split 13 5 l359 (.split 13 6 l132 (.split 13 7 l360 (.split 13 8 l133 (.split 13 9 l361 (.split 13 10 l134 (.split 13 11 l135 (.split 13 12 l136 (.split 13 14 l362 (.split 13 15 l137 (.split 13 16 l363 (.split 13 17 l138 (.split 13 18 l139 (.split 13 19 l364 (.split 13 20 l140 (.split 13 21 l141 (.split 13 22 l142 (.dead 13)))))))))))))))))))))
noncomputable def d205 : Cert := (.split 4 0 l52 (.split 4 1 d166 (.split 4 2 l53 (.split 4 3 d188 (.split 4 7 l54 (.split 4 8 (.leaf [2,4,8,17,10,20,0] [22,1,11,3,5,6,7,16,9,19] 0 5) (.split 4 9 l55 (.split 4 10 (.leaf [2,4,10,20,0] [22,1,11,3,5,6,7,16,9,19] 0 5) (.split 4 11 l56 (.split 4 12 l57 (.split 4 13 l58 (.split 4 14 l59 (.split 4 15 (.leaf [2,3,5,6,7,16,9,19] [22,0,4,15,8,17,10] 3 0) (.split 4 16 l60 (.split 4 17 l61 (.split 4 18 l62 (.split 4 19 l63 (.split 4 20 l64 (.split 4 21 l65 (.split 4 22 l232 (.dead 4)))))))))))))))))))))
noncomputable def d228 : Cert := (.split 21 2 l213 (.split 21 3 l346 (.split 21 4 l214 (.split 21 5 l347 (.split 21 6 l215 (.split 21 7 l348 (.split 21 8 l216 (.split 21 9 l349 (.split 21 10 l217 (.split 21 11 l218 (.split 21 12 l219 (.split 21 13 l220 (.split 21 14 l350 (.split 21 15 l221 (.split 21 16 l351 (.split 21 17 l222 (.split 21 18 l223 (.split 21 19 l352 (.split 21 20 l224 (.split 21 22 l225 (.dead 21)))))))))))))))))))))
noncomputable def d250 : Cert := (.split 13 0 (.leaf [2,4,6,7,8,17,9,19] [22,0,1,11,13] 4 1) (.split 13 1 l130 (.split 13 4 l131 (.split 13 5 l359 (.split 13 6 l132 (.split 13 7 l360 (.split 13 8 l133 (.split 13 9 l361 (.split 13 10 l134 (.split 13 11 l135 (.split 13 12 l136 (.split 13 14 l362 (.split 13 15 l137 (.split 13 16 l363 (.split 13 17 l138 (.split 13 18 l139 (.split 13 19 l364 (.split 13 20 l140 (.split 13 21 l141 (.split 13 22 l142 (.dead 13)))))))))))))))))))))
noncomputable def d272 : Cert := (.split 15 0 l157 (.split 15 1 (.leaf [2,4,8,17,9,19] [22,1,11,3,5,6,15] 2 1) (.split 15 2 l158 (.split 15 3 (.leaf [2,3,5,6,15] [22,0,4,8,17,10] 1 0) (.split 15 4 l159 (.split 15 5 (.leaf [2,3,5,6,15] [22,0,4,8,17,10] 2 0) (.split 15 6 l160 (.split 15 9 l161 (.split 15 10 (.leaf [2,4,6,15,10,20,0] [22,1,11,3,5,14,7,8,17,9,19] 0 7) (.split 15 11 l162 (.split 15 12 l163 (.split 15 13 l164 (.split 15 14 (.leaf [2,3,5,6,15,14] [22,0,4,8,17,10] 3 0) (.split 15 16 l165 (.split 15 17 l166 (.split 15 18 l167 (.split 15 19 l168 (.split 15 20 l169 (.split 15 21 l170 (.split 15 22 (.leaf [2,3,5,14,7,8,17,10,20,1,11] [22,0,4,6,15] 0 0) (.dead 15)))))))))))))))))))))
noncomputable def d299 : Cert := (.split 6 0 l79 (.split 6 1 l395 (.split 6 2 l80 (.split 6 3 l396 (.split 6 4 l81 (.split 6 5 l397 (.split 6 8 (.leaf [2,4,15,7,16,9,19,0] [22,1,11,3,5,6,8,17,10] 0 0) (.split 6 9 l82 (.split 6 10 (.leaf [2,4,6,10,20,0] [22,1,11,3,5,14,7,8,17,9,19] 0 7) (.split 6 11 l83 (.split 6 12 l84 (.split 6 13 l85 (.split 6 14 l399 (.split 6 16 l86 (.split 6 17 l87 (.split 6 18 l88 (.split 6 19 l89 (.split 6 20 l90 (.split 6 21 l91 (.split 6 22 l234 (.dead 6)))))))))))))))))))))
noncomputable def d307 : Cert := (.split 4 0 l52 (.split 4 1 d228 (.split 4 2 l53 (.split 4 3 d250 (.split 4 7 l54 (.split 4 8 d272 (.split 4 9 l55 (.split 4 10 (.leaf [2,4,10,20,0] [22,1,11,3,5,6,7,8,17,9,19] 0 7) (.split 4 11 l56 (.split 4 12 l57 (.split 4 13 l58 (.split 4 14 l59 (.split 4 15 d299 (.split 4 16 l60 (.split 4 17 l61 (.split 4 18 l62 (.split 4 19 l63 (.split 4 20 l64 (.split 4 21 l65 (.split 4 22 l232 (.dead 4)))))))))))))))))))))
noncomputable def d334 : Cert := (.split 21 2 l213 (.split 21 3 l346 (.split 21 4 l214 (.split 21 5 l347 (.split 21 6 l215 (.split 21 7 l348 (.split 21 8 l216 (.split 21 9 l349 (.split 21 10 l217 (.split 21 11 l218 (.split 21 12 l219 (.split 21 13 l220 (.split 21 14 l350 (.split 21 15 l221 (.split 21 16 l351 (.split 21 17 l222 (.split 21 18 l223 (.split 21 19 l352 (.split 21 20 l224 (.split 21 22 l225 (.dead 21)))))))))))))))))))))
noncomputable def d356 : Cert := (.split 13 0 (.leaf [2,4,6,7,16,9,19,15] [22,0,1,11,13] 3 1) (.split 13 1 l130 (.split 13 4 l131 (.split 13 5 l359 (.split 13 6 l132 (.split 13 7 l360 (.split 13 8 l133 (.split 13 9 l361 (.split 13 10 l134 (.split 13 11 l135 (.split 13 12 l136 (.split 13 14 l362 (.split 13 15 l137 (.split 13 16 l363 (.split 13 17 l138 (.split 13 18 l139 (.split 13 19 l364 (.split 13 20 l140 (.split 13 21 l141 (.split 13 22 l142 (.dead 13)))))))))))))))))))))
noncomputable def d385 : Cert := (.split 6 0 l79 (.split 6 1 l395 (.split 6 2 l80 (.split 6 3 l396 (.split 6 4 l81 (.split 6 5 l397 (.split 6 8 (.leaf [2,4,6,8,17,10,20,0] [22,1,11,3,5,14,7,16,9,19,15] 0 6) (.split 6 9 l82 (.split 6 10 (.leaf [2,4,6,10,20,0] [22,1,11,3,5,14,7,16,9,19,15] 0 6) (.split 6 11 l83 (.split 6 12 l84 (.split 6 13 l85 (.split 6 14 l399 (.split 6 16 l86 (.split 6 17 l87 (.split 6 18 l88 (.split 6 19 l89 (.split 6 20 l90 (.split 6 21 l91 (.split 6 22 l234 (.dead 6)))))))))))))))))))))
noncomputable def d393 : Cert := (.split 4 0 l52 (.split 4 1 d334 (.split 4 2 l53 (.split 4 3 d356 (.split 4 7 l54 (.split 4 8 (.leaf [2,4,8,17,10,20,0] [22,1,11,3,5,6,7,16,9,19,15] 0 6) (.split 4 9 l55 (.split 4 10 (.leaf [2,4,10,20,0] [22,1,11,3,5,6,7,16,9,19,15] 0 6) (.split 4 11 l56 (.split 4 12 l57 (.split 4 13 l58 (.split 4 14 l59 (.split 4 15 d385 (.split 4 16 l60 (.split 4 17 l61 (.split 4 18 l62 (.split 4 19 l63 (.split 4 20 l64 (.split 4 21 l65 (.split 4 22 l232 (.dead 4)))))))))))))))))))))
noncomputable def d400 : Cert := (.split 19 1 l198 (.split 19 2 (.leaf [2,3,5,14,7,16,9,19] [22,0,4,6,15,8,17,10] 0 0) (.split 19 3 l199 (.split 19 4 d143 (.split 19 5 l200 (.split 19 6 d205 (.split 19 7 l201 (.split 19 8 d307 (.split 19 9 l202 (.split 19 11 l203 (.split 19 12 l204 (.split 19 13 l205 (.split 19 14 l206 (.split 19 15 d393 (.split 19 16 l207 (.split 19 17 l208 (.split 19 18 l209 (.split 19 20 l210 (.split 19 21 l211 (.split 19 22 l212 (.dead 19)))))))))))))))))))))
noncomputable def d401 : Cert := (.split 2 0 l25 (.split 2 1 (.leaf [2,1,11] [22,0,4,6,7,8,17,10] 0 0) (.split 2 5 l26 (.split 2 6 (.leaf [2,6,15,8,17,10,20,1,11] [22,0,4,5,14,7,16,9,19] 0 1) (.split 2 7 l27 (.split 2 8 (.leaf [2,8,17,10,20,1,11] [22,0,4,6,7,16,9,19] 0 1) (.split 2 9 l28 (.split 2 10 (.leaf [2,10,20,1,11] [22,0,4,6,7,16,9,19] 0 1) (.split 2 11 l29 (.split 2 12 l30 (.split 2 13 l31 (.split 2 14 l32 (.split 2 15 (.leaf [2,15,8,17,10,20,1,11] [22,0,4,6,7,16,9,19] 0 1) (.split 2 16 l33 (.split 2 17 l34 (.split 2 18 l35 (.split 2 19 l36 (.split 2 20 l37 (.split 2 21 l38 (.split 2 22 d400 (.dead 2)))))))))))))))))))))
noncomputable def d473 : Cert := (.split 16 0 (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7,16] 2 1) (.split 16 1 l171 (.split 16 2 l435 (.split 16 3 l172 (.split 16 4 l436 (.split 16 5 l173 (.split 16 6 l291 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 l292 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 (.leaf [2,4,6,7,16,19] [22,1,11,3,5,14,9,10] 2 0) (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d499 : Cert := (.split 7 0 (.leaf [2,4,6,15,8,17,9,19] [22,0,1,11,3,5,14,7] 2 1) (.split 7 1 l92 (.split 7 2 l427 (.split 7 3 l93 (.split 7 4 l428 (.split 7 5 l94 (.split 7 6 l301 (.split 7 9 (.leaf [2,4,6,7,9,19] [22,1,11,3,5,14,16,8,17,10] 2 0) (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 (.leaf [2,4,6,7,19] [22,1,11,3,5,14,16,9,10] 2 0) (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d522 : Cert := (.split 9 0 l320 (.split 9 1 l116 (.split 9 2 l430 (.split 9 3 l117 (.split 9 4 l431 (.split 9 5 l118 (.split 9 6 l322 (.split 9 7 l119 (.split 9 8 l323 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l324 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d526 : Cert := (.split 14 0 (.leaf [2,4,6,7,16,9,19] [22,0,1,11,3,5,14] 2 1) (.split 14 1 l143 (.split 14 2 l432 (.split 14 3 l144 (.split 14 4 l433 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 d473 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d499 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 d522 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d555 : Cert := (.split 16 0 l380 (.split 16 1 l171 (.split 16 2 l435 (.split 16 3 l172 (.split 16 4 l436 (.split 16 5 l173 (.split 16 6 l291 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 l292 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 l470 (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d581 : Cert := (.split 7 0 l376 (.split 7 1 l92 (.split 7 2 l427 (.split 7 3 l93 (.split 7 4 l428 (.split 7 5 l94 (.split 7 6 l301 (.split 7 9 l471 (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 l472 (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d604 : Cert := (.split 9 0 l320 (.split 9 1 l116 (.split 9 2 l430 (.split 9 3 l117 (.split 9 4 l431 (.split 9 5 l118 (.split 9 6 l322 (.split 9 7 l119 (.split 9 8 l323 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l324 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d608 : Cert := (.split 14 0 l378 (.split 14 1 l143 (.split 14 2 l432 (.split 14 3 l144 (.split 14 4 l433 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 d555 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d581 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 d604 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d641 : Cert := (.split 16 0 l413 (.split 16 1 l171 (.split 16 2 l435 (.split 16 3 l172 (.split 16 4 l436 (.split 16 5 l173 (.split 16 6 l291 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 l292 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 l470 (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d667 : Cert := (.split 7 0 l410 (.split 7 1 l92 (.split 7 2 l427 (.split 7 3 l93 (.split 7 4 l428 (.split 7 5 l94 (.split 7 6 l301 (.split 7 9 l471 (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 l472 (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d690 : Cert := (.split 9 0 l320 (.split 9 1 l116 (.split 9 2 l430 (.split 9 3 l117 (.split 9 4 l431 (.split 9 5 l118 (.split 9 6 l322 (.split 9 7 l119 (.split 9 8 l323 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l324 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d694 : Cert := (.split 14 0 l412 (.split 14 1 l143 (.split 14 2 l432 (.split 14 3 l144 (.split 14 4 l433 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 d641 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d667 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 d690 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d701 : Cert := (.split 19 1 l198 (.split 19 2 (.leaf [2,3,5,14,7,16,9,19] [22,0,6,15,8,17,10] 0 0) (.split 19 3 l199 (.split 19 4 (.leaf [2,4,5,14,7,16,9,19] [22,0,6,15,8,17,10] 1 0) (.split 19 5 l200 (.split 19 6 d526 (.split 19 7 l201 (.split 19 8 d608 (.split 19 9 l202 (.split 19 11 l203 (.split 19 12 l204 (.split 19 13 l205 (.split 19 14 l206 (.split 19 15 d694 (.split 19 16 l207 (.split 19 17 l208 (.split 19 18 l209 (.split 19 20 l210 (.split 19 21 l211 (.split 19 22 l212 (.dead 19)))))))))))))))))))))
noncomputable def d702 : Cert := (.split 2 0 l25 (.split 2 1 (.leaf [2,1,11] [22,0,6,7,8,17,10] 0 0) (.split 2 5 l26 (.split 2 6 l440 (.split 2 7 l27 (.split 2 8 (.leaf [2,8,17,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 2 9 l28 (.split 2 10 (.leaf [2,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 2 11 l29 (.split 2 12 l30 (.split 2 13 l31 (.split 2 14 l32 (.split 2 15 (.leaf [2,15,8,17,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 2 16 l33 (.split 2 17 l34 (.split 2 18 l35 (.split 2 19 l36 (.split 2 20 l37 (.split 2 21 l38 (.split 2 22 d701 (.dead 2)))))))))))))))))))))
noncomputable def d703 : Cert := (.split 4 0 l52 (.split 4 1 (.leaf [2,4,1,11] [22,0,6,7,8,17,10] 0 0) (.split 4 2 l53 (.split 4 3 (.leaf [2,3,4] [22,0,6,7,8,17,10] 1 0) (.split 4 7 l54 (.split 4 8 (.leaf [2,4,8,17,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 4 9 l55 (.split 4 10 (.leaf [2,4,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 4 11 l56 (.split 4 12 l57 (.split 4 13 l58 (.split 4 14 l59 (.split 4 15 (.leaf [2,4,15,8,17,10,20,1,11] [22,0,6,7,16,9,19] 0 1) (.split 4 16 l60 (.split 4 17 l61 (.split 4 18 l62 (.split 4 19 l63 (.split 4 20 l64 (.split 4 21 l65 (.split 4 22 d702 (.dead 4)))))))))))))))))))))
noncomputable def d767 : Cert := (.split 9 0 l544 (.split 9 1 l116 (.split 9 2 (.leaf [2,4,6,7,16,9] [22,0,8,17,10] 0 0) (.split 9 3 l117 (.split 9 4 (.leaf [2,4,6,7,16,9] [22,0,8,17,10] 1 0) (.split 9 5 l118 (.split 9 6 (.leaf [2,4,6,7,16,9] [22,0,8,17,10] 2 0) (.split 9 7 l119 (.split 9 8 l545 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 (.leaf [2,4,6,7,16,9,15] [22,0,8,17,10] 3 0) (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d771 : Cert := (.split 16 0 l380 (.split 16 1 l171 (.split 16 2 (.leaf [2,4,6,7,16] [22,0,8,17,10] 0 0) (.split 16 3 l172 (.split 16 4 (.leaf [2,4,6,7,16] [22,0,8,17,10] 1 0) (.split 16 5 l173 (.split 16 6 (.leaf [2,4,6,7,16] [22,0,8,17,10] 2 0) (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 (.leaf [2,4,6,7,16,15] [22,0,8,17,10] 3 0) (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 d767 (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d784 : Cert := (.split 19 1 l198 (.split 19 2 (.leaf [2,4,6,7,16,9,19] [22,0,8,17,10] 0 0) (.split 19 3 l199 (.split 19 4 (.leaf [2,4,6,7,16,9,19] [22,0,8,17,10] 1 0) (.split 19 5 l200 (.split 19 6 (.leaf [2,4,6,7,16,9,19] [22,0,8,17,10] 2 0) (.split 19 7 l201 (.split 19 8 d771 (.split 19 9 l202 (.split 19 11 l203 (.split 19 12 l204 (.split 19 13 l205 (.split 19 14 l206 (.split 19 15 (.leaf [2,4,6,7,16,9,19,15] [22,0,8,17,10] 3 0) (.split 19 16 l207 (.split 19 17 l208 (.split 19 18 l209 (.split 19 20 l210 (.split 19 21 l211 (.split 19 22 l212 (.dead 19)))))))))))))))))))))
noncomputable def d785 : Cert := (.split 15 0 l157 (.split 15 1 (.leaf [2,4,6,15,1,11] [22,0,8,17,10] 0 0) (.split 15 2 l158 (.split 15 3 (.leaf [2,3,4,6,15] [22,0,8,17,10] 1 0) (.split 15 4 l159 (.split 15 5 (.leaf [2,3,5,6,15] [22,0,8,17,10] 2 0) (.split 15 6 l160 (.split 15 9 l161 (.split 15 10 (.leaf [2,4,6,15,10,20,1,11] [22,0,8,17,9,19] 0 1) (.split 15 11 l162 (.split 15 12 l163 (.split 15 13 l164 (.split 15 14 (.leaf [2,4,6,15,14] [22,0,8,17,10] 2 0) (.split 15 16 l165 (.split 15 17 l166 (.split 15 18 l167 (.split 15 19 l168 (.split 15 20 l169 (.split 15 21 l170 (.split 15 22 d784 (.dead 15)))))))))))))))))))))
noncomputable def d807 : Cert := (.split 19 1 l198 (.split 19 2 (.leaf [2,4,6,7,16,9,19] [22,0,10] 0 0) (.split 19 3 l199 (.split 19 4 (.leaf [2,4,6,7,16,9,19] [22,0,10] 1 0) (.split 19 5 l200 (.split 19 6 (.leaf [2,4,6,7,16,9,19] [22,0,10] 2 0) (.split 19 7 l201 (.split 19 8 (.leaf [2,4,6,7,8,17,9,19] [22,0,10] 4 0) (.split 19 9 l202 (.split 19 11 l203 (.split 19 12 l204 (.split 19 13 l205 (.split 19 14 l206 (.split 19 15 (.leaf [2,4,6,7,16,9,19,15] [22,0,10] 3 0) (.split 19 16 l207 (.split 19 17 l208 (.split 19 18 l209 (.split 19 20 l210 (.split 19 21 l211 (.split 19 22 l212 (.dead 19)))))))))))))))))))))
noncomputable def d922 : Cert := (.split 7 0 l376 (.split 7 1 l92 (.split 7 2 l610 (.split 7 3 l93 (.split 7 4 l611 (.split 7 5 l94 (.split 7 6 l612 (.split 7 9 l471 (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 l472 (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d929 : Cert := (.split 14 0 l378 (.split 14 1 l143 (.split 14 2 l617 (.split 14 3 l144 (.split 14 4 l618 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 l292 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d922 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 l330 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d952 : Cert := (.split 9 0 l544 (.split 9 1 l116 (.split 9 2 l614 (.split 9 3 l117 (.split 9 4 l615 (.split 9 5 l118 (.split 9 6 l616 (.split 9 7 l119 (.split 9 8 l545 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l643 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d956 : Cert := (.split 16 0 l380 (.split 16 1 l171 (.split 16 2 l620 (.split 16 3 l172 (.split 16 4 l621 (.split 16 5 l173 (.split 16 6 l622 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 d929 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 d952 (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d1008 : Cert := (.split 7 0 l410 (.split 7 1 l92 (.split 7 2 l610 (.split 7 3 l93 (.split 7 4 l611 (.split 7 5 l94 (.split 7 6 l612 (.split 7 9 l471 (.split 7 10 l95 (.split 7 11 l96 (.split 7 12 l97 (.split 7 13 l98 (.split 7 14 l99 (.split 7 15 l303 (.split 7 17 l100 (.split 7 18 l101 (.split 7 19 l472 (.split 7 20 l102 (.split 7 21 l103 (.split 7 22 l104 (.dead 7)))))))))))))))))))))
noncomputable def d1015 : Cert := (.split 14 0 l412 (.split 14 1 l143 (.split 14 2 l617 (.split 14 3 l144 (.split 14 4 l618 (.split 14 5 l145 (.split 14 8 l146 (.split 14 9 l292 (.split 14 10 l147 (.split 14 11 l148 (.split 14 12 l149 (.split 14 13 l150 (.split 14 15 l151 (.split 14 16 d1008 (.split 14 17 l152 (.split 14 18 l153 (.split 14 19 l330 (.split 14 20 l154 (.split 14 21 l155 (.split 14 22 l156 (.dead 14)))))))))))))))))))))
noncomputable def d1038 : Cert := (.split 9 0 l544 (.split 9 1 l116 (.split 9 2 l614 (.split 9 3 l117 (.split 9 4 l615 (.split 9 5 l118 (.split 9 6 l616 (.split 9 7 l119 (.split 9 8 l545 (.split 9 11 l120 (.split 9 12 l121 (.split 9 13 l122 (.split 9 14 l123 (.split 9 15 l643 (.split 9 16 l124 (.split 9 17 l125 (.split 9 18 l126 (.split 9 20 l127 (.split 9 21 l128 (.split 9 22 l129 (.dead 9)))))))))))))))))))))
noncomputable def d1042 : Cert := (.split 16 0 l413 (.split 16 1 l171 (.split 16 2 l620 (.split 16 3 l172 (.split 16 4 l621 (.split 16 5 l173 (.split 16 6 l622 (.split 16 7 l174 (.split 16 10 l175 (.split 16 11 l176 (.split 16 12 l177 (.split 16 13 l178 (.split 16 14 l179 (.split 16 15 d1015 (.split 16 17 l180 (.split 16 18 l181 (.split 16 19 d1038 (.split 16 20 l182 (.split 16 21 l183 (.split 16 22 l184 (.dead 16)))))))))))))))))))))
noncomputable def d1049 : Cert := (.split 19 1 l198 (.split 19 2 (.leaf [2,4,6,7,16,9,19] [22,0,15,8,17,10] 0 0) (.split 19 3 l199 (.split 19 4 (.leaf [2,4,6,7,16,9,19] [22,0,15,8,17,10] 1 0) (.split 19 5 l200 (.split 19 6 (.leaf [2,4,6,7,16,9,19] [22,0,15,8,17,10] 2 0) (.split 19 7 l201 (.split 19 8 d956 (.split 19 9 l202 (.split 19 11 l203 (.split 19 12 l204 (.split 19 13 l205 (.split 19 14 l206 (.split 19 15 d1042 (.split 19 16 l207 (.split 19 17 l208 (.split 19 18 l209 (.split 19 20 l210 (.split 19 21 l211 (.split 19 22 l212 (.dead 19)))))))))))))))))))))
noncomputable def d1050 : Cert := (.split 2 0 l25 (.split 2 1 (.leaf [2,1,11] [22,0,15,8,17,10] 0 0) (.split 2 5 l26 (.split 2 6 l440 (.split 2 7 l27 (.split 2 8 (.leaf [2,8,17,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 2 9 l28 (.split 2 10 (.leaf [2,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 2 11 l29 (.split 2 12 l30 (.split 2 13 l31 (.split 2 14 l32 (.split 2 15 (.leaf [2,15,7,16,9,19,0] [22,1,11,3,4,6] 0 0) (.split 2 16 l33 (.split 2 17 l34 (.split 2 18 l35 (.split 2 19 l36 (.split 2 20 l37 (.split 2 21 l38 (.split 2 22 d1049 (.dead 2)))))))))))))))))))))
noncomputable def d1051 : Cert := (.split 4 0 l52 (.split 4 1 (.leaf [2,4,1,11] [22,0,15,8,17,10] 0 0) (.split 4 2 l53 (.split 4 3 (.leaf [2,3,4] [22,0,15,8,17,10] 1 0) (.split 4 7 l54 (.split 4 8 (.leaf [2,4,8,17,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 4 9 l55 (.split 4 10 (.leaf [2,4,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 4 11 l56 (.split 4 12 l57 (.split 4 13 l58 (.split 4 14 l59 (.split 4 15 (.leaf [2,4,15,7,16,9,19,0] [22,1,11,3,5,6] 0 0) (.split 4 16 l60 (.split 4 17 l61 (.split 4 18 l62 (.split 4 19 l63 (.split 4 20 l64 (.split 4 21 l65 (.split 4 22 d1050 (.dead 4)))))))))))))))))))))
noncomputable def d1052 : Cert := (.split 6 0 l79 (.split 6 1 (.leaf [2,4,6,1,11] [22,0,15,8,17,10] 0 0) (.split 6 2 l80 (.split 6 3 (.leaf [2,3,4,6] [22,0,15,8,17,10] 1 0) (.split 6 4 l81 (.split 6 5 (.leaf [2,3,5,6] [22,0,15,8,17,10] 2 0) (.split 6 8 (.leaf [2,4,6,8,17,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 6 9 l82 (.split 6 10 (.leaf [2,4,6,10,20,1,11] [22,0,15,7,16,9,19] 0 1) (.split 6 11 l83 (.split 6 12 l84 (.split 6 13 l85 (.split 6 14 (.leaf [2,4,6,14] [22,0,15,8,17,10] 2 0) (.split 6 16 l86 (.split 6 17 l87 (.split 6 18 l88 (.split 6 19 l89 (.split 6 20 l90 (.split 6 21 l91 (.split 6 22 d1051 (.dead 6)))))))))))))))))))))
noncomputable def d1060 : Cert := (.split 0 3 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,3,5,14,7,16,9,19] 0 1) (.split 0 4 d401 (.split 0 5 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,5,14,7,16,9,19] 0 1) (.split 0 6 d703 (.split 0 7 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,7,16,9,19] 0 1) (.split 0 8 d785 (.split 0 9 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0,9,19] 0 1) (.split 0 10 d807 (.split 0 11 (.leaf [2,4,6,15,8,17,10,20,1,12] [22,0,11,3,5,14,7,16,9,19] 0 1) (.split 0 12 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,12,3,5,14,7,16,9,19] 0 1) (.split 0 13 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,13,3,5,14,7,16,9,19] 0 1) (.split 0 14 (.leaf [2,4,6,15,8,17,10,20,1,11] [22,0,14,7,16,9,19] 0 1) (.split 0 15 d1052 (.split 0 16 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0,16,9,19] 0 1) (.split 0 17 (.leaf [2,4,6,7,8,18,10,20,1,11] [22,0,17,9,19] 0 1) (.split 0 18 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0,18,9,19] 0 1) (.split 0 19 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0,19] 0 1) (.split 0 20 (.leaf [2,4,6,7,8,17,10,21,1,11] [22,0,20] 0 1) (.split 0 21 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0,21] 0 1) (.split 0 22 (.leaf [2,4,6,7,8,17,10,20,1,11] [22,0] 0 0) (.dead 0)))))))))))))))))))))
noncomputable def cert : Cert := d1060

set_option maxRecDepth 100000 in
theorem ok : chkTop 23 NN 2 22 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30861_aux

theorem PEqualNP.Outside.L_lib_30861 : let N : List (List ℕ) := [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30861_aux.sound 23 PEqualNP.Outside.L_lib_30861_aux.NN 2 22 PEqualNP.Outside.L_lib_30861_aux.arcs PEqualNP.Outside.L_lib_30861_aux.cert (by decide) PEqualNP.Outside.L_lib_30861_aux.ok
