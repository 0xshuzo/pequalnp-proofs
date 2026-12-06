import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30100_aux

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

def NN : List (List ℕ) := [[1, 6], [11, 13], [3, 8], [4, 9], [5, 10], [0, 12], [1, 7], [1, 11], [3, 4], [4, 5], [0, 5], [2, 3], [0, 1], [2, 11]]

def arcs : List ℕ := [1,6,43,45,67,72,100,105,133,138,160,172,193,199,225,235,259,260,292,293,320,325,354,355,384,385,418,427]

noncomputable def l0 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0] 0 1)
noncomputable def l1 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0] 0 3)
noncomputable def l2 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0] 0 2)
noncomputable def l3 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0] 0 4)
noncomputable def l4 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0] 0 0)
noncomputable def l5 : Cert := (.leaf [11,3,4,5,0,6,7] [13,2,1] 0 0)
noncomputable def l6 : Cert := (.leaf [11,3,4,10,0,6,7] [13,2,5,12,1] 0 0)
noncomputable def l7 : Cert := (.leaf [11,3,4,10,0,6,7] [13,2,9,5,12,1] 0 0)
noncomputable def l8 : Cert := (.leaf [11,3,4,5,0,6,7] [13,2,12,1] 0 0)
noncomputable def l9 : Cert := (.leaf [11,3,4,5,0,1] [13,2] 0 0)
noncomputable def l10 : Cert := (.leaf [11,3,0,6,7] [13,2,8,4,5,12,1] 0 0)
noncomputable def l11 : Cert := (.leaf [11,3,6,7] [13,2,8,4,5,0,1] 0 0)
noncomputable def l12 : Cert := (.leaf [11,3,7] [13,2,8,4,5,0,1] 0 0)
noncomputable def l13 : Cert := (.leaf [11,3,10,0,6,7] [13,2,8,4,5,12,1] 0 0)
noncomputable def l14 : Cert := (.leaf [11,3] [13,2,8,4,5,0,1] 0 0)
noncomputable def l15 : Cert := (.leaf [11,3,9,5,0,6,7] [13,2,8,4,1] 0 0)
noncomputable def l16 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4] 0 1)
noncomputable def l17 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4] 0 2)
noncomputable def l18 : Cert := (.leaf [11,3,9,5,0,6,7] [13,2,8,4,12,1] 0 0)
noncomputable def l19 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4] 0 0)
noncomputable def l20 : Cert := (.leaf [11,3,9,5] [13,2,8,4,10,0,1] 1 0)
noncomputable def l21 : Cert := (.leaf [11,3,9,5,6,7] [13,2,8,4,10,0,1] 0 0)
noncomputable def l22 : Cert := (.leaf [11,3,9,5,7] [13,2,8,4,10,0,1] 0 0)
noncomputable def l23 : Cert := (.leaf [11,3,9,5] [13,2,8,4,10,0,1] 2 0)
noncomputable def l24 : Cert := (.leaf [11,3,9,5] [13,2,8,4,10,0,1] 0 0)
noncomputable def l25 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 5)
noncomputable def l26 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 1)
noncomputable def l27 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 3)
noncomputable def l28 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 2)
noncomputable def l29 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 4)
noncomputable def l30 : Cert := (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6] 0 0)
noncomputable def l38 : Cert := (.leaf [11,3,4,5,0,6,7] [13,2,8,1] 0 0)
noncomputable def l39 : Cert := (.leaf [11,3,4,5,0,1] [13,2,8] 0 1)
noncomputable def l40 : Cert := (.leaf [11,3,4,10,0,6,7] [13,2,8,5,12,1] 0 0)
noncomputable def l41 : Cert := (.leaf [11,3,4,10,0,6,7] [13,2,8,9,5,12,1] 0 0)
noncomputable def l42 : Cert := (.leaf [11,3,4,5,0,6,7] [13,2,8,12,1] 0 0)
noncomputable def l43 : Cert := (.leaf [11,3,4,5,0,1] [13,2,8] 0 0)
noncomputable def l44 : Cert := (.leaf [11,3,9,0,6,7] [13,2,8,4,5,12,1] 0 0)
noncomputable def l45 : Cert := (.leaf [11,3,9] [13,2,8,4,5,0,1] 1 0)
noncomputable def l46 : Cert := (.leaf [11,3,9,6,7] [13,2,8,4,5,0,1] 0 0)
noncomputable def l47 : Cert := (.leaf [11,3,9,7] [13,2,8,4,5,0,1] 0 0)
noncomputable def l48 : Cert := (.leaf [11,3,9,10,0,6,7] [13,2,8,4,5,12,1] 0 0)
noncomputable def l49 : Cert := (.leaf [11,3,9] [13,2,8,4,5,0,1] 0 0)
noncomputable def l50 : Cert := (.leaf [11,3,9,5,0,6,7] [13,2,8,4,10,1] 0 0)
noncomputable def l51 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4,10] 0 1)
noncomputable def l52 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4,10] 0 3)
noncomputable def l53 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4,10] 0 2)
noncomputable def l54 : Cert := (.leaf [11,3,9,5,0,6,7] [13,2,8,4,10,12,1] 0 0)
noncomputable def l55 : Cert := (.leaf [11,3,9,5,0,1] [13,2,8,4,10] 0 0)
noncomputable def l56 : Cert := (.leaf [11,0,6,7] [13,2,3,4,5,12,1] 0 0)
noncomputable def l57 : Cert := (.leaf [11,4,10,0,6,7] [13,2,3,9,5,12,1] 0 0)
noncomputable def l58 : Cert := (.leaf [11,6,7] [13,2,3,4,5,0,1] 0 0)
noncomputable def l59 : Cert := (.leaf [11,7] [13,2,3,4,5,0,1] 0 0)
noncomputable def l60 : Cert := (.leaf [11,8,4,10,0,6,7] [13,2,3,9,5,12,1] 0 0)
noncomputable def l61 : Cert := (.leaf [11,10,0,6,7] [13,2,3,4,5,12,1] 0 0)
noncomputable def l68 : Cert := (.leaf [11,3,4,5,0,6,7] [13,1] 0 0)
noncomputable def l69 : Cert := (.leaf [11,2,8,4,10,0,6,7] [13,3,9,5,12,1] 0 0)
noncomputable def l70 : Cert := (.leaf [11,3,4,10,0,6,7] [13,5,12,1] 0 0)
noncomputable def l71 : Cert := (.leaf [11,3,4,10,0,6,7] [13,9,5,12,1] 0 0)
noncomputable def l72 : Cert := (.leaf [11,3,4,5,0,6,7] [13,12,1] 0 0)
noncomputable def l77 : Cert := (.leaf [11,3,4,5,0,6] [13,2,7,1] 1 0)
noncomputable def l79 : Cert := (.leaf [11,3,4,5,0,6] [13,2,8,7,1] 1 0)
noncomputable def l81 : Cert := (.leaf [11,3,4,5,0,6] [13,7,1] 1 0)
noncomputable def l88 : Cert := (.leaf [11,3,4,10] [13,2,8,0,1] 1 0)
noncomputable def l90 : Cert := (.leaf [11,3,4,10,9] [13,2,8,0,1] 2 0)
noncomputable def l91 : Cert := (.leaf [11,3,4,10] [13,2,8,0,1] 0 0)
noncomputable def l94 : Cert := (.leaf [11,2,8,0,6,7] [13,4,5,12,1] 0 0)
noncomputable def l96 : Cert := (.leaf [11,3,4,5,0] [13,2,8,6,1] 1 0)
noncomputable def l97 : Cert := (.leaf [11,3,4,5,0] [13,2,8,6,1] 3 0)
noncomputable def l98 : Cert := (.leaf [11,3,4,5,0,7] [13,2,8,6,1] 1 0)
noncomputable def l99 : Cert := (.leaf [11,3,9,5,0] [13,2,8,6,1] 2 0)
noncomputable def l100 : Cert := (.leaf [11,3,4,5,0] [13,2,8,6,1] 0 0)
noncomputable def l101 : Cert := (.leaf [11,3,4,5,0,12] [13,2,8,6,1] 4 0)
noncomputable def l107 : Cert := (.leaf [11,3,4,10] [13,2,8,6,1] 1 0)
noncomputable def l109 : Cert := (.leaf [11,3,4,10] [13,2,8,6,1] 0 0)
noncomputable def l113 : Cert := (.leaf [11,2,8,6,7] [13,4,5,0,1] 0 0)
noncomputable def l116 : Cert := (.leaf [11,3,4] [13,2,8,10,0,1] 1 0)
noncomputable def l118 : Cert := (.leaf [11,3,4,9] [13,2,8,10,0,1] 2 0)
noncomputable def l119 : Cert := (.leaf [11,3,4] [13,2,8,10,0,1] 0 0)
noncomputable def l122 : Cert := (.leaf [11,2,8,10,0,6,7] [13,4,5,12,1] 0 0)
noncomputable def l123 : Cert := (.leaf [11,2,8] [13,0,1] 0 0)
noncomputable def l124 : Cert := (.leaf [11,2,8] [13,4,5,0,1] 0 0)
noncomputable def l125 : Cert := (.leaf [11,2,8] [13,6,1] 0 0)
noncomputable def l126 : Cert := (.leaf [11,2,8] [13,10,0,1] 0 0)
noncomputable def l127 : Cert := (.leaf [11,2,0,6,7] [13,8,4,5,12,1] 0 0)
noncomputable def l128 : Cert := (.leaf [11,2,4,10,0,6,7] [13,8,3,9,5,12,1] 0 0)
noncomputable def l129 : Cert := (.leaf [11,2,6,7] [13,8,4,5,0,1] 0 0)
noncomputable def l130 : Cert := (.leaf [11,2,10,0,6,7] [13,8,4,5,12,1] 0 0)
noncomputable def l131 : Cert := (.leaf [11,2] [13,8,4,5,0,1] 0 0)
noncomputable def l132 : Cert := (.leaf [11,2,3] [13,8,4,5,0,1] 1 0)
noncomputable def l134 : Cert := (.leaf [11,2,3,9] [13,8,4,5,0,1] 1 0)
noncomputable def l136 : Cert := (.leaf [11,3,4,5,0,6] [13,2,7,1] 3 0)
noncomputable def l139 : Cert := (.leaf [11,3,9,5,0,6] [13,2,8,4,7,1] 3 0)
noncomputable def l140 : Cert := (.leaf [11,3,4,5,0,6] [13,2,8,7,1] 3 0)
noncomputable def l141 : Cert := (.leaf [11,3,9,1] [13,2,8,4,5,0,6] 0 4)
noncomputable def l142 : Cert := (.leaf [11,3,9,12,1] [13,2,8,4,5,0,6] 0 4)
noncomputable def l143 : Cert := (.leaf [11,3,9,5,0,6] [13,2,8,4,10,7,1] 3 0)
noncomputable def l144 : Cert := (.leaf [11,3,4,5,0,6] [13,7,1] 3 0)
noncomputable def l145 : Cert := (.leaf [11,2,3,9] [13,0,1] 1 0)
noncomputable def l146 : Cert := (.leaf [11,2,3,9] [13,4,5,0,1] 1 0)
noncomputable def l147 : Cert := (.leaf [11,2,3,9] [13,6,1] 1 0)
noncomputable def l148 : Cert := (.leaf [11,2,3,9] [13,10,0,1] 1 0)
noncomputable def l149 : Cert := (.leaf [11,3,9,8] [13,2,0,1] 1 0)
noncomputable def l150 : Cert := (.leaf [11,3,9,8] [13,2,4,5,0,1] 1 0)
noncomputable def l151 : Cert := (.leaf [11,3,9,8] [13,2,6,1] 1 0)
noncomputable def l152 : Cert := (.leaf [11,3,9,8] [13,2,10,0,1] 1 0)
noncomputable def l153 : Cert := (.leaf [11,3,9,8] [13,0,1] 1 0)
noncomputable def l155 : Cert := (.leaf [11,3,9,8] [13,6,1] 1 0)
noncomputable def l156 : Cert := (.leaf [11,3,9,8] [13,10,0,1] 1 0)
noncomputable def l163 : Cert := (.leaf [11,2] [13,4,5,0,1] 0 0)
noncomputable def l164 : Cert := (.leaf [11,2,3] [13,4,5,0,1] 1 0)
noncomputable def l165 : Cert := (.leaf [11,3,8] [13,4,5,0,1] 1 0)
noncomputable def l170 : Cert := (.leaf [11,3,9,5,0,6] [13,2,7,1] 2 0)
noncomputable def l172 : Cert := (.leaf [11,3,5,12,1] [13,2,8,4,10,0,6,9] 0 3)
noncomputable def l175 : Cert := (.leaf [11,3,9,5,0,6] [13,2,8,7,1] 2 0)
noncomputable def l177 : Cert := (.leaf [11,3,9,5,0,6] [13,7,1] 2 0)
noncomputable def l178 : Cert := (.leaf [11,2,3] [13,0,1] 1 0)
noncomputable def l179 : Cert := (.leaf [11,2,3] [13,6,1] 1 0)
noncomputable def l180 : Cert := (.leaf [11,2,3] [13,10,0,1] 1 0)
noncomputable def l181 : Cert := (.leaf [11,3,8] [13,2,0,1] 1 0)
noncomputable def l182 : Cert := (.leaf [11,3,8] [13,2,4,5,0,1] 1 0)
noncomputable def l183 : Cert := (.leaf [11,3,8] [13,2,6,1] 1 0)
noncomputable def l184 : Cert := (.leaf [11,3,8] [13,2,10,0,1] 1 0)
noncomputable def l185 : Cert := (.leaf [11,3,8] [13,0,1] 1 0)
noncomputable def l186 : Cert := (.leaf [11,3,8] [13,6,1] 1 0)
noncomputable def l187 : Cert := (.leaf [11,3,8] [13,10,0,1] 1 0)
noncomputable def l191 : Cert := (.leaf [11,3,4,5,0,6] [13,2,7,1] 0 0)
noncomputable def l192 : Cert := (.leaf [11,3,9,5,0,6] [13,2,8,4,7,1] 0 0)
noncomputable def l193 : Cert := (.leaf [11,3,4,5,0,6] [13,2,8,7,1] 0 0)
noncomputable def l194 : Cert := (.leaf [11,3,9,5,0,6] [13,2,8,4,10,7,1] 0 0)
noncomputable def l195 : Cert := (.leaf [11,3,4,5,0,6] [13,7,1] 0 0)
noncomputable def l200 : Cert := (.leaf [11,3,4,5,0,6,12] [13,2,7,1] 4 0)
noncomputable def l202 : Cert := (.leaf [11,3,9,5,0,6,12] [13,2,8,4,7,1] 4 0)
noncomputable def l204 : Cert := (.leaf [11,3,4,5,0,6,12] [13,2,8,7,1] 4 0)
noncomputable def l206 : Cert := (.leaf [11,3,9,5,0,6,12] [13,2,8,4,10,7,1] 4 0)
noncomputable def l207 : Cert := (.leaf [11,3,4,5,0,6,12] [13,7,1] 4 0)
noncomputable def l215 : Cert := (.leaf [11,3,1] [13,2,8,4,5,0,6,7] 0 4)
noncomputable def l216 : Cert := (.leaf [11,3,12,1] [13,2,8,4,5,0,6,7] 0 4)
noncomputable def l222 : Cert := (.leaf [11,2,3,9] [13,7,1] 1 0)
noncomputable def l223 : Cert := (.leaf [11,3,9,8] [13,2,7,1] 1 0)
noncomputable def l225 : Cert := (.leaf [11,3,9,8] [13,7,1] 1 0)
noncomputable def l226 : Cert := (.leaf [11,5,0,1] [13,2,3,9] 0 0)
noncomputable def l228 : Cert := (.leaf [11,9,5,0,1] [13,2,3] 0 1)
noncomputable def l229 : Cert := (.leaf [11,9,4,10,0,6,7] [13,2,3,5,12,1] 0 0)
noncomputable def l230 : Cert := (.leaf [11,9,5,0,1] [13,2,3,8] 0 2)
noncomputable def l231 : Cert := (.leaf [11,9,5,0,1] [13,2,3] 0 0)
noncomputable def l235 : Cert := (.leaf [11,2,3] [13,7,1] 1 0)
noncomputable def l236 : Cert := (.leaf [11,3,5,12,1] [13,2,8,4,10,0,9] 0 3)
noncomputable def l237 : Cert := (.leaf [11,3,5,0,1] [13,2,8,4,9] 0 3)
noncomputable def l238 : Cert := (.leaf [11,3,5,0,1] [13,2,8,4,10,9] 0 3)
noncomputable def l239 : Cert := (.leaf [11,2,8,4,5,12,1] [13,0,6,3,9] 0 0)
noncomputable def l240 : Cert := (.leaf [11,2,8,4,5,0,1] [13,6,3,9] 0 0)
noncomputable def l241 : Cert := (.leaf [11,2,8,4,5,12,1] [13,10,0,6,3,9] 0 0)
noncomputable def l242 : Cert := (.leaf [11,3,4,10] [13,2,0,1] 1 0)
noncomputable def l243 : Cert := (.leaf [11,3,4,10] [13,2,6,1] 1 0)
noncomputable def l244 : Cert := (.leaf [11,3,4,10] [13,0,1] 1 0)
noncomputable def l245 : Cert := (.leaf [11,3,4,10] [13,6,1] 1 0)
noncomputable def l246 : Cert := (.leaf [11,2,8,4,5,0,1] [13,10,3,9] 0 0)
noncomputable def l247 : Cert := (.leaf [11,3,4,0,6,7] [13,2,8,10,5,12,1] 0 0)
noncomputable def l248 : Cert := (.leaf [11,3,4,6,7] [13,2,8,10,0,1] 0 0)
noncomputable def l249 : Cert := (.leaf [11,3,5,0] [13,2,8,4,10,6,1] 1 0)
noncomputable def l250 : Cert := (.leaf [11,3,5,0] [13,2,8,4,10,6,1] 2 0)
noncomputable def l251 : Cert := (.leaf [11,3,5,0,7] [13,2,8,4,10,6,1] 2 0)
noncomputable def l252 : Cert := (.leaf [11,3,5,0] [13,2,8,4,10,6,1] 0 0)
noncomputable def l253 : Cert := (.leaf [11,3,5,0,12] [13,2,8,4,10,6,1] 3 0)
noncomputable def l255 : Cert := (.leaf [11,3,4,10,6,7] [13,2,8,0,1] 0 0)
noncomputable def l257 : Cert := (.leaf [11,3,4,10] [13,2,0,1] 0 0)
noncomputable def l258 : Cert := (.leaf [11,3,4,10] [13,2,6,1] 0 0)
noncomputable def l259 : Cert := (.leaf [11,3,4,10] [13,0,1] 0 0)
noncomputable def l260 : Cert := (.leaf [11,3,4,10] [13,6,1] 0 0)
noncomputable def l266 : Cert := (.leaf [11,3,8] [13,2,7,1] 1 0)
noncomputable def l267 : Cert := (.leaf [11,3,8] [13,7,1] 1 0)
noncomputable def l270 : Cert := (.leaf [11,3,4,5,0,7] [13,2,8,6,1] 3 0)
noncomputable def l279 : Cert := (.leaf [11,3,4,5,12,1] [13,2,0,6,9] 0 0)
noncomputable def l280 : Cert := (.leaf [11,3,4,5,0,1] [13,2,6,9] 0 0)
noncomputable def l281 : Cert := (.leaf [11,3,4,5,12,1] [13,2,10,0,6,9] 0 0)
noncomputable def l282 : Cert := (.leaf [11,3,4,5,12,1] [13,2,8,0,6,9] 0 0)
noncomputable def l284 : Cert := (.leaf [11,3,4,5,12,1] [13,2,8,10,0,6,9] 0 0)
noncomputable def l285 : Cert := (.leaf [11,3,4,5,12,1] [13,0,6,9] 0 0)
noncomputable def l286 : Cert := (.leaf [11,3,4,5,0,1] [13,6,9] 0 0)
noncomputable def l287 : Cert := (.leaf [11,3,4,5,12,1] [13,10,0,6,9] 0 0)
noncomputable def l294 : Cert := (.leaf [11,3,1] [13,2,8,4,5,0,6,7,9] 0 3)
noncomputable def l295 : Cert := (.leaf [11,3,5,12,1] [13,2,8,4,10,0,6,7,9] 0 3)
noncomputable def l296 : Cert := (.leaf [11,3,12,1] [13,2,8,4,5,0,6,7,9] 0 3)
noncomputable def l300 : Cert := (.leaf [11,2,8,4,5,12,1] [13,0,6,3] 0 0)
noncomputable def l301 : Cert := (.leaf [11,2,8,4,5,0,1] [13,6,3] 0 0)
noncomputable def l302 : Cert := (.leaf [11,2,8,4,5,12,1] [13,10,0,6,3] 0 0)
noncomputable def l321 : Cert := (.leaf [11,3,4,5,0,7] [13,2,8,6,1] 0 0)
noncomputable def l334 : Cert := (.leaf [11,3,1] [13,2,8,4,5,0,6,7,12] 0 5)
noncomputable def l335 : Cert := (.leaf [11,3,9,5,1] [13,2,8,4,10,0,6,7,12] 0 5)
noncomputable def l349 : Cert := (.leaf [11,3,5,0,7] [13,2,8,4,10,6,1] 0 0)
noncomputable def d25 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 (.leaf [11,3,4,10,6] [13,2,8,0,1] 1 0) (.split 10 7 (.leaf [11,3,9,5,0,6] [13,2,8,4,10,7,1] 1 0) (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d40 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l98 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d54 : Cert := (.split 4 0 (.leaf [11,3,4,0,6] [13,2,8,10,5,12,1] 1 0) (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 (.leaf [11,3,4,6] [13,2,8,10,0,1] 1 0) (.split 4 7 (.leaf [11,3,9,5,0,6] [13,2,8,4,7,1] 1 0) (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d73 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d77 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l81 (.split 13 8 d73 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d80 : Cert := (.split 8 0 d25 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d40 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 d54 (.split 8 11 d77 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d95 : Cert := (.split 13 0 l145 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l146 (.split 13 5 l70 (.split 13 6 l147 (.split 13 7 l144 (.split 13 8 l134 (.split 13 9 l71 (.split 13 10 l148 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d118 : Cert := (.split 13 0 l153 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 (.leaf [11,3,9,8] [13,4,5,0,1] 1 0) (.split 13 5 l70 (.split 13 6 l155 (.split 13 7 l144 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l156 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d121 : Cert := (.split 2 0 l149 (.split 2 1 l5 (.split 2 4 l150 (.split 2 5 l6 (.split 2 6 l151 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l152 (.split 2 11 d118 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d139 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d154 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d158 : Cert := (.split 13 0 (.leaf [11,2,8,4,5,12,1] [13,0,6,7,3,9] 0 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d139 (.split 13 5 l70 (.split 13 6 (.leaf [11,2,8,4,5,0,1] [13,6,7,3,9] 0 0) (.split 13 7 l144 (.split 13 8 d154 (.split 13 9 l71 (.split 13 10 (.leaf [11,2,8,4,5,12,1] [13,10,0,6,7,3,9] 0 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d159 : Cert := (.split 9 0 l44 (.split 9 1 l141 (.split 9 2 d95 (.split 9 3 l45 (.split 9 6 l46 (.split 9 7 l47 (.split 9 8 d121 (.split 9 10 l48 (.split 9 11 l49 (.split 9 12 l142 (.split 9 13 d158 (.dead 9))))))))))))
noncomputable def d174 : Cert := (.split 13 0 l178 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l164 (.split 13 5 l70 (.split 13 6 l179 (.split 13 7 l177 (.split 13 8 l132 (.split 13 9 l71 (.split 13 10 l180 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d197 : Cert := (.split 13 0 l185 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l165 (.split 13 5 l70 (.split 13 6 l186 (.split 13 7 l177 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l187 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d200 : Cert := (.split 2 0 l181 (.split 2 1 l5 (.split 2 4 l182 (.split 2 5 l6 (.split 2 6 l183 (.split 2 7 l170 (.split 2 9 l7 (.split 2 10 l184 (.split 2 11 d197 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d218 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l175 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d233 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l170 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d237 : Cert := (.split 13 0 (.leaf [11,2,8,4,5,12,1] [13,0,6,7,3] 0 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d218 (.split 13 5 l70 (.split 13 6 (.leaf [11,2,8,4,5,0,1] [13,6,7,3] 0 0) (.split 13 7 l177 (.split 13 8 d233 (.split 13 9 l71 (.split 13 10 (.leaf [11,2,8,4,5,12,1] [13,10,0,6,7,3] 0 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d238 : Cert := (.split 3 0 l10 (.split 3 1 (.leaf [11,3,1] [13,2,8,4,5,0,6,9] 0 3) (.split 3 2 d174 (.split 3 5 l172 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 d200 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 (.leaf [11,3,12,1] [13,2,8,4,5,0,6,9] 0 3) (.split 3 13 d237 (.dead 3))))))))))))
noncomputable def d251 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 (.leaf [11,3,4,10,6] [13,2,8,0,1] 0 0) (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d266 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l98 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d280 : Cert := (.split 4 0 (.leaf [11,3,4,0,6] [13,2,8,10,5,12,1] 0 0) (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 (.leaf [11,3,4,6] [13,2,8,10,0,1] 0 0) (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d299 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d303 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l195 (.split 13 8 d299 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d306 : Cert := (.split 8 0 d251 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d266 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d280 (.split 8 11 d303 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d318 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 (.leaf [11,3,4,10,6,7] [13,2,8,0,1] 1 0) (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d333 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l98 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d347 : Cert := (.split 4 0 (.leaf [11,3,4,0,6,7] [13,2,8,10,5,12,1] 1 0) (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 (.leaf [11,3,4,6,7] [13,2,8,10,0,1] 1 0) (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d366 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d370 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l207 (.split 13 8 d366 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d373 : Cert := (.split 8 0 d318 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d333 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d347 (.split 8 11 d370 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d375 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d80 (.split 6 4 l27 (.split 6 5 d159 (.split 6 8 l28 (.split 6 9 d238 (.split 6 10 l29 (.split 6 11 d306 (.split 6 12 d373 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d376 : Cert := (.split 11 0 l56 (.split 11 1 (.leaf [11,1] [13,2,3,4,5,0,6,7] 0 2) (.split 11 4 l57 (.split 11 5 (.leaf [11,5,12,1] [13,2,3,4,10,0,6,7] 0 2) (.split 11 6 l58 (.split 11 7 l59 (.split 11 8 l60 (.split 11 9 (.leaf [11,9,5,12,1] [13,2,3,4,10,0,6,7] 0 2) (.split 11 10 l61 (.split 11 12 (.leaf [11,12,1] [13,2,3,4,5,0,6,7] 0 2) (.split 11 13 d375 (.dead 11))))))))))))
noncomputable def d391 : Cert := (.split 13 0 l145 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l146 (.split 13 5 l70 (.split 13 6 l147 (.split 13 7 l222 (.split 13 8 l134 (.split 13 9 l71 (.split 13 10 l148 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d414 : Cert := (.split 13 0 l153 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l163 (.split 13 5 l70 (.split 13 6 l155 (.split 13 7 l225 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l156 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d417 : Cert := (.split 2 0 l149 (.split 2 1 l5 (.split 2 4 l150 (.split 2 5 l6 (.split 2 6 l151 (.split 2 7 l223 (.split 2 9 l7 (.split 2 10 l152 (.split 2 11 d414 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d439 : Cert := (.split 3 0 l10 (.split 3 1 l215 (.split 3 2 l228 (.split 3 5 l229 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 l230 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 l216 (.split 3 13 l231 (.dead 3))))))))))))
noncomputable def d455 : Cert := (.split 13 0 l178 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l164 (.split 13 5 l70 (.split 13 6 l179 (.split 13 7 l235 (.split 13 8 l132 (.split 13 9 l71 (.split 13 10 l180 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d472 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d487 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d491 : Cert := (.split 13 0 l239 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d472 (.split 13 5 l70 (.split 13 6 l240 (.split 13 7 l81 (.split 13 8 d487 (.split 13 9 l71 (.split 13 10 l241 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d513 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d532 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d536 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l144 (.split 13 8 d532 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d539 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d513 (.split 8 11 d536 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d552 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l251 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d574 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d593 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d597 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l144 (.split 13 8 d593 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d600 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d574 (.split 8 11 d597 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d603 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d539 (.split 10 4 l52 (.split 10 6 d552 (.split 10 7 l143 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d600 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d627 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d646 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d650 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l195 (.split 13 8 d646 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d653 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d627 (.split 8 11 d650 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d666 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l251 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d688 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d707 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d711 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l195 (.split 13 8 d707 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d714 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d688 (.split 8 11 d711 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d717 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d653 (.split 10 4 l52 (.split 10 6 d666 (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d714 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d738 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d757 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d761 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l207 (.split 13 8 d757 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d764 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d738 (.split 8 11 d761 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d777 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l251 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d799 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d818 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d822 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l207 (.split 13 8 d818 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d825 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d799 (.split 8 11 d822 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d828 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d764 (.split 10 4 l52 (.split 10 6 d777 (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d825 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d830 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d491 (.split 6 4 l27 (.split 6 5 d603 (.split 6 8 l28 (.split 6 9 l172 (.split 6 10 l29 (.split 6 11 d717 (.split 6 12 d828 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d852 : Cert := (.split 13 0 l185 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l165 (.split 13 5 l70 (.split 13 6 l186 (.split 13 7 l267 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l187 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d855 : Cert := (.split 2 0 l181 (.split 2 1 l5 (.split 2 4 l182 (.split 2 5 l6 (.split 2 6 l183 (.split 2 7 l266 (.split 2 9 l7 (.split 2 10 l184 (.split 2 11 d852 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d875 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d890 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d894 : Cert := (.split 13 0 l239 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d875 (.split 13 5 l70 (.split 13 6 l240 (.split 13 7 l81 (.split 13 8 d890 (.split 13 9 l71 (.split 13 10 l241 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d907 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l143 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d922 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l270 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d936 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d955 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d959 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l144 (.split 13 8 d955 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d962 : Cert := (.split 8 0 d907 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d922 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d936 (.split 8 11 d959 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d990 : Cert := (.split 2 0 l279 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l280 (.split 2 7 l170 (.split 2 9 l7 (.split 2 10 l281 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d994 : Cert := (.split 13 0 l285 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l286 (.split 13 7 l177 (.split 13 8 d990 (.split 13 9 l71 (.split 13 10 l287 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d997 : Cert := (.split 8 0 l282 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,5,0,1] [13,2,8,6,9] 0 0) (.split 8 7 l175 (.split 8 9 l41 (.split 8 10 l284 (.split 8 11 d994 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1010 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1025 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l270 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1039 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1058 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1062 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l195 (.split 13 8 d1058 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1065 : Cert := (.split 8 0 d1010 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d1025 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d1039 (.split 8 11 d1062 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1077 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1092 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l270 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1106 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1125 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1129 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l207 (.split 13 8 d1125 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1132 : Cert := (.split 8 0 d1077 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d1092 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d1106 (.split 8 11 d1129 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1134 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d894 (.split 6 4 l27 (.split 6 5 d962 (.split 6 8 l28 (.split 6 9 d997 (.split 6 10 l29 (.split 6 11 d1065 (.split 6 12 d1132 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d1135 : Cert := (.split 3 0 l10 (.split 3 1 l215 (.split 3 2 d455 (.split 3 5 d830 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 d855 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 l216 (.split 3 13 d1134 (.dead 3))))))))))))
noncomputable def d1136 : Cert := (.split 11 0 l56 (.split 11 1 (.leaf [11,1] [13,2,3,4,5,0,6,7] 0 4) (.split 11 4 l57 (.split 11 5 l226 (.split 11 6 l58 (.split 11 7 l59 (.split 11 8 l60 (.split 11 9 d439 (.split 11 10 l61 (.split 11 12 (.leaf [11,12,1] [13,2,3,4,5,0,6,7] 0 4) (.split 11 13 d1135 (.dead 11))))))))))))
noncomputable def d1137 : Cert := (.split 9 0 l44 (.split 9 1 (.leaf [11,3,9,1] [13,2,8,4,5,0,6,7] 0 4) (.split 9 2 d391 (.split 9 3 l45 (.split 9 6 l46 (.split 9 7 l47 (.split 9 8 d417 (.split 9 10 l48 (.split 9 11 l49 (.split 9 12 (.leaf [11,3,9,12,1] [13,2,8,4,5,0,6,7] 0 4) (.split 9 13 d1136 (.dead 9))))))))))))
noncomputable def d1158 : Cert := (.split 3 0 l10 (.split 3 1 l294 (.split 3 2 l228 (.split 3 5 l295 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 l230 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 l296 (.split 3 13 l231 (.dead 3))))))))))))
noncomputable def d1174 : Cert := (.split 13 0 l178 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l164 (.split 13 5 l70 (.split 13 6 l179 (.split 13 7 l235 (.split 13 8 l132 (.split 13 9 l71 (.split 13 10 l180 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1197 : Cert := (.split 13 0 l185 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l165 (.split 13 5 l70 (.split 13 6 l186 (.split 13 7 l267 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l187 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1200 : Cert := (.split 2 0 l181 (.split 2 1 l5 (.split 2 4 l182 (.split 2 5 l6 (.split 2 6 l183 (.split 2 7 l266 (.split 2 9 l7 (.split 2 10 l184 (.split 2 11 d1197 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1220 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1235 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1239 : Cert := (.split 13 0 l300 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d1220 (.split 13 5 l70 (.split 13 6 l301 (.split 13 7 l81 (.split 13 8 d1235 (.split 13 9 l71 (.split 13 10 l302 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1254 : Cert := (.split 13 0 l145 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l146 (.split 13 5 l70 (.split 13 6 l147 (.split 13 7 l222 (.split 13 8 l134 (.split 13 9 l71 (.split 13 10 l148 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1277 : Cert := (.split 13 0 l153 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l163 (.split 13 5 l70 (.split 13 6 l155 (.split 13 7 l225 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l156 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1280 : Cert := (.split 2 0 l149 (.split 2 1 l5 (.split 2 4 l150 (.split 2 5 l6 (.split 2 6 l151 (.split 2 7 l223 (.split 2 9 l7 (.split 2 10 l152 (.split 2 11 d1277 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1310 : Cert := (.split 2 0 (.leaf [11,3,4,5,12,1] [13,2,0,6,7,9] 0 0) (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 (.leaf [11,3,4,5,0,1] [13,2,6,7,9] 0 0) (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 (.leaf [11,3,4,5,12,1] [13,2,10,0,6,7,9] 0 0) (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1314 : Cert := (.split 13 0 (.leaf [11,3,4,5,12,1] [13,0,6,7,9] 0 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 (.leaf [11,3,4,5,0,1] [13,6,7,9] 0 0) (.split 13 7 l144 (.split 13 8 d1310 (.split 13 9 l71 (.split 13 10 (.leaf [11,3,4,5,12,1] [13,10,0,6,7,9] 0 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1317 : Cert := (.split 8 0 (.leaf [11,3,4,5,12,1] [13,2,8,0,6,7,9] 0 0) (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,5,0,1] [13,2,8,6,7,9] 0 0) (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 (.leaf [11,3,4,5,12,1] [13,2,8,10,0,6,7,9] 0 0) (.split 8 11 d1314 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1318 : Cert := (.split 9 0 l44 (.split 9 1 l141 (.split 9 2 d1254 (.split 9 3 l45 (.split 9 6 l46 (.split 9 7 l47 (.split 9 8 d1280 (.split 9 10 l48 (.split 9 11 l49 (.split 9 12 l142 (.split 9 13 d1317 (.dead 9))))))))))))
noncomputable def d1331 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 (.leaf [11,3,9,5,0,6] [13,2,8,4,10,7,1] 2 0) (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1346 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l321 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1360 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 (.leaf [11,3,9,5,0,6] [13,2,8,4,7,1] 2 0) (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1379 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l170 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1383 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l177 (.split 13 8 d1379 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1386 : Cert := (.split 8 0 d1331 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d1346 (.split 8 7 l175 (.split 8 9 l41 (.split 8 10 d1360 (.split 8 11 d1383 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1399 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1414 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l321 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1428 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1447 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1451 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l195 (.split 13 8 d1447 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1454 : Cert := (.split 8 0 d1399 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d1414 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d1428 (.split 8 11 d1451 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1466 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1481 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l321 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1495 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1514 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1518 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l207 (.split 13 8 d1514 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1521 : Cert := (.split 8 0 d1466 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d1481 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d1495 (.split 8 11 d1518 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1523 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d1239 (.split 6 4 l27 (.split 6 5 d1318 (.split 6 8 l28 (.split 6 9 d1386 (.split 6 10 l29 (.split 6 11 d1454 (.split 6 12 d1521 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d1524 : Cert := (.split 3 0 l10 (.split 3 1 l294 (.split 3 2 d1174 (.split 3 5 l295 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 d1200 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 l296 (.split 3 13 d1523 (.dead 3))))))))))))
noncomputable def d1525 : Cert := (.split 11 0 l56 (.split 11 1 (.leaf [11,1] [13,2,3,9,5,0,6,7] 0 3) (.split 11 4 l57 (.split 11 5 (.leaf [11,5,12,1] [13,2,3,4,10,0,6,7,9] 0 3) (.split 11 6 l58 (.split 11 7 l59 (.split 11 8 l60 (.split 11 9 d1158 (.split 11 10 l61 (.split 11 12 (.leaf [11,12,1] [13,2,3,9,5,0,6,7] 0 3) (.split 11 13 d1524 (.dead 11))))))))))))
noncomputable def d1540 : Cert := (.split 13 0 l145 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l146 (.split 13 5 l70 (.split 13 6 l147 (.split 13 7 l222 (.split 13 8 l134 (.split 13 9 l71 (.split 13 10 l148 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1563 : Cert := (.split 13 0 l153 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l163 (.split 13 5 l70 (.split 13 6 l155 (.split 13 7 l225 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l156 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1566 : Cert := (.split 2 0 l149 (.split 2 1 l5 (.split 2 4 l150 (.split 2 5 l6 (.split 2 6 l151 (.split 2 7 l223 (.split 2 9 l7 (.split 2 10 l152 (.split 2 11 d1563 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1580 : Cert := (.split 5 1 l335 (.split 5 2 (.leaf [11,3,9,12,1] [13,2,8,4,5] 0 1) (.split 5 3 l20 (.split 5 4 (.leaf [11,3,9,12,1] [13,2,8,4,5] 0 3) (.split 5 6 l21 (.split 5 7 l22 (.split 5 8 (.leaf [11,3,9,12,1] [13,2,8,4,5] 0 2) (.split 5 9 l23 (.split 5 10 (.leaf [11,3,9,12,1] [13,2,8,4,5,10] 0 4) (.split 5 11 l24 (.split 5 13 (.leaf [11,3,9,12,1] [13,2,8,4,5] 0 0) (.dead 5))))))))))))
noncomputable def d1599 : Cert := (.split 3 0 l10 (.split 3 1 l334 (.split 3 2 l228 (.split 3 5 l229 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 l230 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 (.leaf [11,9,5,0,6,7] [13,2,3,12,1] 0 0) (.split 3 13 l231 (.dead 3))))))))))))
noncomputable def d1615 : Cert := (.split 13 0 l178 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l164 (.split 13 5 l70 (.split 13 6 l179 (.split 13 7 l235 (.split 13 8 l132 (.split 13 9 l71 (.split 13 10 l180 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1632 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1647 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1651 : Cert := (.split 13 0 l239 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d1632 (.split 13 5 l70 (.split 13 6 l240 (.split 13 7 l81 (.split 13 8 d1647 (.split 13 9 l71 (.split 13 10 l241 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1673 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1692 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1696 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l144 (.split 13 8 d1692 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1699 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d1673 (.split 8 11 d1696 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1712 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l349 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1734 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1753 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1757 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l144 (.split 13 8 d1753 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1760 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d1734 (.split 8 11 d1757 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1763 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d1699 (.split 10 4 l52 (.split 10 6 d1712 (.split 10 7 l143 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d1760 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1787 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1806 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1810 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l195 (.split 13 8 d1806 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1813 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d1787 (.split 8 11 d1810 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1826 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l349 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1848 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1867 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1871 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l195 (.split 13 8 d1867 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1874 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d1848 (.split 8 11 d1871 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1877 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d1813 (.split 10 4 l52 (.split 10 6 d1826 (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d1874 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1898 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1917 : Cert := (.split 2 0 l242 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l243 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1921 : Cert := (.split 13 0 l244 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l245 (.split 13 7 l207 (.split 13 8 d1917 (.split 13 9 l71 (.split 13 10 l246 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1924 : Cert := (.split 8 0 l88 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l107 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d1898 (.split 8 11 d1921 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1937 : Cert := (.split 0 2 l0 (.split 0 3 l249 (.split 0 4 l1 (.split 0 5 l250 (.split 0 7 l349 (.split 0 8 l2 (.split 0 9 l236 (.split 0 10 l3 (.split 0 11 l252 (.split 0 12 l253 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d1959 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l237 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d1978 : Cert := (.split 2 0 l257 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l258 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d1982 : Cert := (.split 13 0 l259 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l260 (.split 13 7 l207 (.split 13 8 d1978 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d1985 : Cert := (.split 8 0 l91 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l109 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d1959 (.split 8 11 d1982 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d1988 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 d1924 (.split 10 4 l52 (.split 10 6 d1937 (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l238 (.split 10 11 d1985 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d1990 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d1651 (.split 6 4 l27 (.split 6 5 d1763 (.split 6 8 l28 (.split 6 9 l172 (.split 6 10 l29 (.split 6 11 d1877 (.split 6 12 d1988 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d2012 : Cert := (.split 13 0 l185 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l165 (.split 13 5 l70 (.split 13 6 l186 (.split 13 7 l267 (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 l187 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2015 : Cert := (.split 2 0 l181 (.split 2 1 l5 (.split 2 4 l182 (.split 2 5 l6 (.split 2 6 l183 (.split 2 7 l266 (.split 2 9 l7 (.split 2 10 l184 (.split 2 11 d2012 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2029 : Cert := (.split 5 1 l335 (.split 5 2 (.leaf [11,3,12,1] [13,2,8,4,5] 0 1) (.split 5 3 l20 (.split 5 4 (.leaf [11,3,12,1] [13,2,8,4,5] 0 3) (.split 5 6 l21 (.split 5 7 l22 (.split 5 8 (.leaf [11,3,12,1] [13,2,8,4,5] 0 2) (.split 5 9 l23 (.split 5 10 (.leaf [11,3,12,1] [13,2,8,4,5,10] 0 4) (.split 5 11 l24 (.split 5 13 (.leaf [11,3,12,1] [13,2,8,4,5] 0 0) (.dead 5))))))))))))
noncomputable def d2042 : Cert := (.split 13 0 (.leaf [11,2,3,4,5] [13,0,1] 1 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 (.leaf [11,2,3,9,5] [13,4,10,0,1] 1 0) (.split 13 5 l70 (.split 13 6 (.leaf [11,2,3,4,5] [13,6,1] 1 0) (.split 13 7 (.leaf [11,2,3,4,5] [13,7,1] 1 0) (.split 13 8 (.leaf [11,2,3,9,5] [13,8,4,10,0,1] 1 0) (.split 13 9 l71 (.split 13 10 (.leaf [11,2,3,4,5] [13,10,0,1] 1 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2070 : Cert := (.split 2 0 (.leaf [11,3,4,5] [13,2,0,1] 2 0) (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 (.leaf [11,3,4,5] [13,2,6,1] 2 0) (.split 2 7 (.leaf [11,3,4,5] [13,2,7,1] 2 0) (.split 2 9 l7 (.split 2 10 (.leaf [11,3,4,5] [13,2,10,0,1] 2 0) (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2074 : Cert := (.split 13 0 (.leaf [11,3,4,5] [13,0,1] 2 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 (.leaf [11,3,4,5] [13,6,1] 2 0) (.split 13 7 (.leaf [11,3,4,5] [13,7,1] 2 0) (.split 13 8 d2070 (.split 13 9 l71 (.split 13 10 (.leaf [11,3,4,5] [13,10,0,1] 2 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2077 : Cert := (.split 8 0 (.leaf [11,3,4,5] [13,2,8,0,1] 2 0) (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,5] [13,2,8,6,1] 2 0) (.split 8 7 (.leaf [11,3,4,5] [13,2,8,7,1] 2 0) (.split 8 9 l41 (.split 8 10 (.leaf [11,3,4,5] [13,2,8,10,0,1] 2 0) (.split 8 11 d2074 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2099 : Cert := (.split 13 0 (.leaf [11,2,8,4,5] [13,0,1] 2 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 (.leaf [11,3,9,5,8] [13,4,10,0,1] 1 0) (.split 13 5 l70 (.split 13 6 (.leaf [11,2,8,4,5] [13,6,1] 2 0) (.split 13 7 (.leaf [11,2,8,4,5] [13,7,1] 2 0) (.split 13 8 l131 (.split 13 9 l71 (.split 13 10 (.leaf [11,2,8,4,5] [13,10,0,1] 2 0) (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2102 : Cert := (.split 2 0 (.leaf [11,3,4,5,8] [13,2,0,1] 1 0) (.split 2 1 l5 (.split 2 4 (.leaf [11,3,9,5,8] [13,2,4,10,0,1] 1 0) (.split 2 5 l6 (.split 2 6 (.leaf [11,3,4,5,8] [13,2,6,1] 1 0) (.split 2 7 (.leaf [11,3,4,5,8] [13,2,7,1] 1 0) (.split 2 9 l7 (.split 2 10 (.leaf [11,3,4,5,8] [13,2,10,0,1] 1 0) (.split 2 11 d2099 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2122 : Cert := (.split 4 0 (.leaf [11,3,9,5,10] [13,2,8,4,0,1] 3 0) (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 (.leaf [11,3,9,5,10] [13,2,8,4,6,1] 3 0) (.split 4 7 (.leaf [11,3,9,5,10] [13,2,8,4,7,1] 3 0) (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d2141 : Cert := (.split 2 0 (.leaf [11,3,4,5,10] [13,2,0,1] 3 0) (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 (.leaf [11,3,4,5,10] [13,2,6,1] 3 0) (.split 2 7 (.leaf [11,3,4,5,10] [13,2,7,1] 3 0) (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2145 : Cert := (.split 13 0 (.leaf [11,3,4,5,10] [13,0,1] 3 0) (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 (.leaf [11,3,4,5,10] [13,6,1] 3 0) (.split 13 7 (.leaf [11,3,4,5,10] [13,7,1] 3 0) (.split 13 8 d2141 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2148 : Cert := (.split 8 0 (.leaf [11,3,4,5,10] [13,2,8,0,1] 3 0) (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,5,10] [13,2,8,6,1] 3 0) (.split 8 7 (.leaf [11,3,4,5,10] [13,2,8,7,1] 3 0) (.split 8 9 l41 (.split 8 10 d2122 (.split 8 11 d2145 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2166 : Cert := (.split 8 0 l94 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 l113 (.split 8 7 l79 (.split 8 9 l41 (.split 8 10 l122 (.split 8 11 l124 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2181 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l77 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2185 : Cert := (.split 13 0 l300 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 d2166 (.split 13 5 l70 (.split 13 6 l301 (.split 13 7 l81 (.split 13 8 d2181 (.split 13 9 l71 (.split 13 10 l302 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2198 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l143 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d2216 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l139 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d2235 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 (.leaf [11,3,4,10,0,1] [13,2,6,5] 0 0) (.split 2 7 l136 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2239 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 (.leaf [11,3,4,10,0,1] [13,6,5] 0 0) (.split 13 7 l144 (.split 13 8 d2235 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2242 : Cert := (.split 8 0 d2198 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,10,0,1] [13,2,8,6,5] 0 0) (.split 8 7 l140 (.split 8 9 l41 (.split 8 10 d2216 (.split 8 11 d2239 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2270 : Cert := (.split 2 0 l279 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l280 (.split 2 7 l170 (.split 2 9 l7 (.split 2 10 l281 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2274 : Cert := (.split 13 0 l285 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l286 (.split 13 7 l177 (.split 13 8 d2270 (.split 13 9 l71 (.split 13 10 l287 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2277 : Cert := (.split 8 0 l282 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 (.leaf [11,3,4,10,0,1] [13,2,8,6,9,5] 0 0) (.split 8 7 l175 (.split 8 9 l41 (.split 8 10 l284 (.split 8 11 d2274 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2290 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l194 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d2305 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l321 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d2319 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l192 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d2338 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l191 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2342 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l195 (.split 13 8 d2338 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2345 : Cert := (.split 8 0 d2290 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d2305 (.split 8 7 l193 (.split 8 9 l41 (.split 8 10 d2319 (.split 8 11 d2342 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2357 : Cert := (.split 10 1 l50 (.split 10 2 l51 (.split 10 3 l88 (.split 10 4 l52 (.split 10 6 l255 (.split 10 7 l206 (.split 10 8 l53 (.split 10 9 l90 (.split 10 11 l91 (.split 10 12 l54 (.split 10 13 l55 (.dead 10))))))))))))
noncomputable def d2372 : Cert := (.split 0 2 l0 (.split 0 3 l96 (.split 0 4 l1 (.split 0 5 l97 (.split 0 7 l321 (.split 0 8 l2 (.split 0 9 l99 (.split 0 10 l3 (.split 0 11 l100 (.split 0 12 l101 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d2386 : Cert := (.split 4 0 l247 (.split 4 1 l15 (.split 4 2 l16 (.split 4 3 l116 (.split 4 6 l248 (.split 4 7 l202 (.split 4 8 l17 (.split 4 9 l118 (.split 4 11 l119 (.split 4 12 l18 (.split 4 13 l19 (.dead 4))))))))))))
noncomputable def d2405 : Cert := (.split 2 0 l127 (.split 2 1 l5 (.split 2 4 l128 (.split 2 5 l6 (.split 2 6 l129 (.split 2 7 l200 (.split 2 9 l7 (.split 2 10 l130 (.split 2 11 l131 (.split 2 12 l8 (.split 2 13 l9 (.dead 2))))))))))))
noncomputable def d2409 : Cert := (.split 13 0 l123 (.split 13 1 l68 (.split 13 3 l69 (.split 13 4 l124 (.split 13 5 l70 (.split 13 6 l125 (.split 13 7 l207 (.split 13 8 d2405 (.split 13 9 l71 (.split 13 10 l126 (.split 13 12 l72 (.dead 13))))))))))))
noncomputable def d2412 : Cert := (.split 8 0 d2357 (.split 8 1 l38 (.split 8 2 l39 (.split 8 5 l40 (.split 8 6 d2372 (.split 8 7 l204 (.split 8 9 l41 (.split 8 10 d2386 (.split 8 11 d2409 (.split 8 12 l42 (.split 8 13 l43 (.dead 8))))))))))))
noncomputable def d2414 : Cert := (.split 6 0 l25 (.split 6 2 l26 (.split 6 3 d2185 (.split 6 4 l27 (.split 6 5 d2242 (.split 6 8 l28 (.split 6 9 d2277 (.split 6 10 l29 (.split 6 11 d2345 (.split 6 12 d2412 (.split 6 13 l30 (.dead 6))))))))))))
noncomputable def d2415 : Cert := (.split 5 1 l335 (.split 5 2 d2042 (.split 5 3 l20 (.split 5 4 d2077 (.split 5 6 l21 (.split 5 7 l22 (.split 5 8 d2102 (.split 5 9 l23 (.split 5 10 d2148 (.split 5 11 l24 (.split 5 13 d2414 (.dead 5))))))))))))
noncomputable def d2416 : Cert := (.split 3 0 l10 (.split 3 1 l334 (.split 3 2 d1615 (.split 3 5 d1990 (.split 3 6 l11 (.split 3 7 l12 (.split 3 8 d2015 (.split 3 10 l13 (.split 3 11 l14 (.split 3 12 d2029 (.split 3 13 d2415 (.dead 3))))))))))))
noncomputable def d2417 : Cert := (.split 11 0 l56 (.split 11 1 (.leaf [11,1] [13,2,3,4,5,0,6,7,12] 0 5) (.split 11 4 l57 (.split 11 5 l226 (.split 11 6 l58 (.split 11 7 l59 (.split 11 8 l60 (.split 11 9 d1599 (.split 11 10 l61 (.split 11 12 (.leaf [11,12,1] [13,2,3,9] 0 0) (.split 11 13 d2416 (.dead 11))))))))))))
noncomputable def d2418 : Cert := (.split 9 0 l44 (.split 9 1 (.leaf [11,3,9,1] [13,2,8,4,5,0,6,7,12] 0 5) (.split 9 2 d1540 (.split 9 3 l45 (.split 9 6 l46 (.split 9 7 l47 (.split 9 8 d1566 (.split 9 10 l48 (.split 9 11 l49 (.split 9 12 d1580 (.split 9 13 d2417 (.dead 9))))))))))))
noncomputable def d2420 : Cert := (.split 7 0 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 5) (.split 7 2 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 1) (.split 7 3 d376 (.split 7 4 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 3) (.split 7 5 d1137 (.split 7 6 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 6) (.split 7 8 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 2) (.split 7 9 d1525 (.split 7 10 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 4) (.split 7 12 d2418 (.split 7 13 (.leaf [11,3,9,5,12,1] [13,2,8,4,10,0,6,7] 0 0) (.dead 7))))))))))))
noncomputable def cert : Cert := d2420

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 11 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30100_aux

theorem PEqualNP.Outside.L_lib_30100 : let N : List (List ℕ) := [[1, 6], [11, 13], [3, 8], [4, 9], [5, 10], [0, 12], [1, 7], [1, 11], [3, 4], [4, 5], [0, 5], [2, 3], [0, 1], [2, 11]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30100_aux.sound 14 PEqualNP.Outside.L_lib_30100_aux.NN 11 13 PEqualNP.Outside.L_lib_30100_aux.arcs PEqualNP.Outside.L_lib_30100_aux.cert (by decide) PEqualNP.Outside.L_lib_30100_aux.ok
