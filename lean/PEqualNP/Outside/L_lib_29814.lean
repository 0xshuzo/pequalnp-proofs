import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29814_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1, 13], [0, 1]]

def arcs : List ℕ := [7,8,34,35,67,74,100,107,133,134,160,166,204,205,225,226,232,233,257,258,265,289,290,323,324,356,357,384,385,397,416,417]

noncomputable def l5 : Cert := (.leaf [1,3] [6,12,0,7,2,10,4] 0 0)
noncomputable def l6 : Cert := (.leaf [1,3,7] [6,12,0,8,2,10,4] 0 0)
noncomputable def l7 : Cert := (.leaf [1,3,8] [6,12,0,7,2,10,4] 0 0)
noncomputable def l8 : Cert := (.leaf [1,3,9] [6,12,0,7,2,10,4] 0 0)
noncomputable def l9 : Cert := (.leaf [1,3,12] [6,13,0,7,2,10,4] 0 0)
noncomputable def l10 : Cert := (.leaf [1,3,13] [6,12,0,7,2,10,4] 0 0)
noncomputable def l25 : Cert := (.leaf [1,3,11] [6,12,0,7,2,10,4] 0 0)
noncomputable def l26 : Cert := (.leaf [1,3,11] [6,12,0,7,2,10,4] 1 0)
noncomputable def l27 : Cert := (.leaf [1,3,11,7] [6,12,0,8,2,10,4] 0 0)
noncomputable def l28 : Cert := (.leaf [1,3,11,8] [6,12,0,7,2,10,4] 0 0)
noncomputable def l29 : Cert := (.leaf [1,3,11,9] [6,12,0,7,2,10,4] 0 0)
noncomputable def l30 : Cert := (.leaf [1,3,11,12] [6,13,0,7,2,10,4] 0 0)
noncomputable def l31 : Cert := (.leaf [1,3,11,13] [6,12,0,7,2,10,4] 0 0)
noncomputable def l32 : Cert := (.leaf [1,3,11,5,0,7] [6,13,2,10,4] 0 0)
noncomputable def l33 : Cert := (.leaf [1,3,11,5,0,7] [6,13,4] 0 0)
noncomputable def l34 : Cert := (.leaf [1,3,4,5,0,7] [6,13] 0 0)
noncomputable def l35 : Cert := (.leaf [1,3,11,5,0,8] [6,13,7,2,10,4] 0 0)
noncomputable def l36 : Cert := (.leaf [1,3,11,5,0,7] [6,13,8,2,10,4] 0 0)
noncomputable def l37 : Cert := (.leaf [1,3,11,5,0,7] [6,13,9,2,10,4] 0 0)
noncomputable def l38 : Cert := (.leaf [1,3,11,5,0,7] [6,13,10,4] 0 0)
noncomputable def l39 : Cert := (.leaf [1,3,4,5,0,7] [6,12,13] 0 1)
noncomputable def l53 : Cert := (.leaf [1,2] [6,12,0,7,9,3,4] 0 0)
noncomputable def l81 : Cert := (.leaf [1,2,3,11] [6,13,5] 1 0)
noncomputable def l89 : Cert := (.leaf [1,2,10,4,0,7] [6,13,3,11,5] 0 0)
noncomputable def l90 : Cert := (.leaf [1,2,10,4,9] [6,13,3,11,5] 0 0)
noncomputable def l91 : Cert := (.leaf [1,2,10,0,7] [6,13,3,4] 0 0)
noncomputable def l92 : Cert := (.leaf [1,2,10,9] [6,13,3,4] 0 0)
noncomputable def l94 : Cert := (.leaf [1,3,4,11] [6,12,0,7,2,10] 2 0)
noncomputable def l109 : Cert := (.leaf [1,2,10,0,7] [6,13,11,4] 0 0)
noncomputable def l111 : Cert := (.leaf [1,2,10,9] [6,13,11,4] 0 0)
noncomputable def l146 : Cert := (.leaf [1,3,4,0,7] [6,13,5] 0 0)
noncomputable def l163 : Cert := (.leaf [1,3,4,9] [6,13,5] 0 0)
noncomputable def l181 : Cert := (.leaf [1,2,10] [6,12,0,7,9,11,4] 0 0)
noncomputable def l182 : Cert := (.leaf [1,2,10] [6,12,0,7,9,11,4] 1 0)
noncomputable def l183 : Cert := (.leaf [1,2,10,5] [6,12,0,7,9,11,4] 1 0)
noncomputable def l184 : Cert := (.leaf [1,2,10,7] [6,12,0,8,9,11,4] 0 0)
noncomputable def l185 : Cert := (.leaf [1,2,10,8] [6,12,0,7,9,11,4] 0 0)
noncomputable def l186 : Cert := (.leaf [1,2,10,12] [6,13,0,7,9,11,4] 0 0)
noncomputable def l187 : Cert := (.leaf [1,2,10,13] [6,12,0,7,9,11,4] 0 0)
noncomputable def l246 : Cert := (.leaf [1,2,10] [6,13,11,4] 0 0)
noncomputable def l257 : Cert := (.leaf [1,2,10,5,0,7] [6,13,11,4] 0 0)
noncomputable def l262 : Cert := (.leaf [1,2,3,4] [6,13,5] 1 0)
noncomputable def d23 : Cert := (.split 4 0 l89 (.split 4 1 (.leaf [1,2,10,4] [6,12,0,7,9,3,11,5] 0 2) (.split 4 2 (.leaf [1,2,10,4] [6,12,0,7,9,3,11,5] 1 2) (.split 4 3 (.leaf [1,3,4] [6,12,0,7,2,10] 1 0) (.split 4 7 (.leaf [1,2,10,4,7] [6,12,0,8,9,3,11,5] 0 2) (.split 4 8 (.leaf [1,2,10,4,8] [6,12,0,7,9,3,11,5] 0 2) (.split 4 9 l90 (.split 4 10 (.leaf [1,2,10,4] [6,12,0,7,9,3,11,5] 2 2) (.split 4 11 l94 (.split 4 12 (.leaf [1,2,10,4,12] [6,13,0,7,9,3,11,5] 0 2) (.split 4 13 (.leaf [1,2,10,4,13] [6,12,0,7,9,3,11,5] 0 2) (.dead 4))))))))))))
noncomputable def d30 : Cert := (.split 10 0 l91 (.split 10 1 (.leaf [1,2,10] [6,12,0,7,9,3,4] 0 0) (.split 10 2 (.leaf [1,2,10] [6,12,0,7,9,3,4] 1 0) (.split 10 5 (.leaf [1,2,10,5] [6,12,0,7,9,3,4] 1 0) (.split 10 6 d23 (.split 10 7 (.leaf [1,2,10,7] [6,12,0,8,9,3,4] 0 0) (.split 10 8 (.leaf [1,2,10,8] [6,12,0,7,9,3,4] 0 0) (.split 10 9 l92 (.split 10 11 (.leaf [1,2,10,11,5] [6,12,0,7,9,3,4] 1 0) (.split 10 12 (.leaf [1,2,10,12] [6,13,0,7,9,3,4] 0 0) (.split 10 13 (.leaf [1,2,10,13] [6,12,0,7,9,3,4] 0 0) (.dead 10))))))))))))
noncomputable def d38 : Cert := (.split 1 0 (.leaf [1,0,7] [6,13,3,4] 0 0) (.split 1 4 (.leaf [1,4,5,0,7] [6,13,3,11,2] 0 2) (.split 1 5 (.leaf [1,5,0,7] [6,13,3,4] 0 0) (.split 1 6 d30 (.split 1 7 (.leaf [1,7] [6,12,0,8,2,3,4] 0 0) (.split 1 8 (.leaf [1,8] [6,12,0,7,2,3,4] 0 0) (.split 1 9 (.leaf [1,9] [6,12,0,7,2,3,4] 0 0) (.split 1 10 (.leaf [1,10,4,5,0,7] [6,13,3,11,2] 0 2) (.split 1 11 (.leaf [1,11,5,0,7] [6,13,3,4] 0 0) (.split 1 12 (.leaf [1,12] [6,13,0,7,2,3,4] 0 0) (.split 1 13 (.leaf [1,13] [6,12,0,7,2,3,4] 0 0) (.dead 1))))))))))))
noncomputable def d57 : Cert := (.split 3 0 (.leaf [1,2,10,4,5] [6,12,0,7,9,3] 1 2) (.split 3 1 l5 (.split 3 2 (.leaf [1,2,3] [6,13,11,4] 1 0) (.split 3 5 (.leaf [1,2,3,5] [6,13,11,4] 1 0) (.split 3 6 (.leaf [1,2,10,4,5] [6,12,0,7,9,3] 1 0) (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 (.leaf [1,3,10] [6,13,11,4] 1 0) (.split 3 12 l9 (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d59 : Cert := (.split 13 2 l32 (.split 13 3 d38 (.split 13 4 l33 (.split 13 5 l81 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 d57 (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d76 : Cert := (.split 2 0 (.leaf [1,3,11,10] [6,12,0,7,2] 1 2) (.split 2 1 l53 (.split 2 4 (.leaf [1,2,4,5] [6,12,0,7,9,3,11,10] 1 5) (.split 2 5 (.leaf [1,2,5] [6,12,0,7,9,3,4] 1 0) (.split 2 6 (.leaf [1,3,11,10] [6,12,0,7,2] 1 0) (.split 2 7 (.leaf [1,2,7] [6,12,0,8,9,3,4] 0 0) (.split 2 8 (.leaf [1,2,8] [6,12,0,7,9,3,4] 0 0) (.split 2 9 (.leaf [1,3,11,10] [6,12,0,7,2,9] 1 4) (.split 2 11 (.leaf [1,2,11,5] [6,12,0,7,9,3,4] 1 0) (.split 2 12 (.leaf [1,2,12] [6,13,0,7,9,3,4] 0 0) (.split 2 13 (.leaf [1,2,13] [6,12,0,7,9,3,4] 0 0) (.dead 2))))))))))))
noncomputable def d79 : Cert := (.split 11 0 (.leaf [1,2,10,4,5] [6,12,0,7,9,3,11] 1 2) (.split 11 1 l25 (.split 11 2 d59 (.split 11 3 l26 (.split 11 6 (.leaf [1,2,10,4,5] [6,12,0,7,9,3,11] 1 0) (.split 11 7 l27 (.split 11 8 l28 (.split 11 9 l29 (.split 11 10 d76 (.split 11 12 l30 (.split 11 13 l31 (.dead 11))))))))))))
noncomputable def d92 : Cert := (.split 13 2 l32 (.split 13 3 l89 (.split 13 4 l33 (.split 13 5 l146 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 (.leaf [1,3,4,0,7] [6,13,11,5] 0 0) (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d109 : Cert := (.split 13 2 l32 (.split 13 3 l90 (.split 13 4 l33 (.split 13 5 l163 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 (.leaf [1,3,4,9] [6,13,11,5] 0 0) (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d114 : Cert := (.split 4 0 d92 (.split 4 1 (.leaf [1,3,4] [6,12,0,7,9,5] 0 2) (.split 4 2 (.leaf [1,2,3,4] [6,12,0,7,9,5] 1 2) (.split 4 3 (.leaf [1,3,4] [6,12,0,7,9,5] 1 2) (.split 4 7 (.leaf [1,3,4,7] [6,12,0,8,9,5] 0 2) (.split 4 8 (.leaf [1,3,4,8] [6,12,0,7,9,5] 0 2) (.split 4 9 d109 (.split 4 10 (.leaf [1,2,10,4] [6,12,0,7,9,5] 2 2) (.split 4 11 (.leaf [1,3,4,11] [6,12,0,7,9,5] 2 2) (.split 4 12 (.leaf [1,3,4,12] [6,13,0,7,9,5] 0 2) (.split 4 13 (.leaf [1,3,4,13] [6,12,0,7,9,5] 0 2) (.dead 4))))))))))))
noncomputable def d139 : Cert := (.split 10 0 l91 (.split 10 1 l181 (.split 10 2 l182 (.split 10 5 l183 (.split 10 6 l94 (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 l92 (.split 10 11 (.leaf [1,2,10,11,5] [6,13,3,4] 1 0) (.split 10 12 l186 (.split 10 13 l187 (.dead 10))))))))))))
noncomputable def d142 : Cert := (.split 4 0 l89 (.split 4 1 (.leaf [1,3,4] [6,12,0,7,9,11,5] 0 2) (.split 4 2 (.leaf [1,2,3,4] [6,12,0,7,9,11,5] 1 2) (.split 4 3 (.leaf [1,3,4] [6,12,0,7,9,11,5] 1 2) (.split 4 7 (.leaf [1,3,4,7] [6,12,0,8,9,11,5] 0 2) (.split 4 8 (.leaf [1,3,4,8] [6,12,0,7,9,11,5] 0 2) (.split 4 9 l90 (.split 4 10 (.leaf [1,2,10,4] [6,12,0,7,9,11,5] 2 2) (.split 4 11 d139 (.split 4 12 (.leaf [1,3,4,12] [6,13,0,7,9,11,5] 0 2) (.split 4 13 (.leaf [1,3,4,13] [6,12,0,7,9,11,5] 0 2) (.dead 4))))))))))))
noncomputable def d152 : Cert := (.split 13 2 l32 (.split 13 3 d142 (.split 13 4 l33 (.split 13 5 (.leaf [1,3,0,7] [6,13,5] 0 0) (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 (.leaf [1,3,0,7] [6,13,11,4] 0 0) (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d178 : Cert := (.split 10 0 l109 (.split 10 1 l181 (.split 10 2 l182 (.split 10 5 l183 (.split 10 6 (.leaf [1,3,4,5,0,7] [6,13,11,2,10] 0 0) (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 l111 (.split 10 11 (.leaf [1,3,4,5,0,7] [6,13,11,2,10] 0 2) (.split 10 12 l186 (.split 10 13 l187 (.dead 10))))))))))))
noncomputable def d180 : Cert := (.split 13 2 l32 (.split 13 3 (.leaf [1,2,10,4,5] [6,13,3] 1 0) (.split 13 4 l33 (.split 13 5 l81 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 d178 (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d197 : Cert := (.split 10 0 (.leaf [1,2,3,4,5] [6,12,0,7,9,11,10] 1 2) (.split 10 1 l181 (.split 10 2 l182 (.split 10 5 l183 (.split 10 6 (.leaf [1,2,3,4,5] [6,12,0,7,9,11,10] 1 0) (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 (.leaf [1,2,3,4,5] [6,12,0,7,9,11,10] 1 4) (.split 10 11 (.leaf [1,2,3,4,5] [6,12,0,7,9,11,10] 1 5) (.split 10 12 l186 (.split 10 13 l187 (.dead 10))))))))))))
noncomputable def d200 : Cert := (.split 11 0 (.leaf [1,2,3,4,5] [6,12,0,7,9,11] 1 2) (.split 11 1 l25 (.split 11 2 d180 (.split 11 3 l26 (.split 11 6 (.leaf [1,2,3,4,5] [6,12,0,7,9,11] 1 0) (.split 11 7 l27 (.split 11 8 l28 (.split 11 9 l29 (.split 11 10 d197 (.split 11 12 l30 (.split 11 13 l31 (.dead 11))))))))))))
noncomputable def d207 : Cert := (.split 3 0 d152 (.split 3 1 l5 (.split 3 2 (.leaf [1,2,3] [6,12,0,7,9,11,4] 1 0) (.split 3 5 (.leaf [1,2,3,5] [6,12,0,7,9,11,4] 1 0) (.split 3 6 d200 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 (.leaf [1,3,10] [6,12,0,7,9,11,4] 1 0) (.split 3 12 l9 (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d210 : Cert := (.split 9 0 (.leaf [1,2,3,4,5] [6,12,0,7,9] 1 2) (.split 9 3 d79 (.split 9 4 (.leaf [1,2,3,11,5] [6,12,0,7,9,4] 1 0) (.split 9 5 d114 (.split 9 6 (.leaf [1,2,3,4,5] [6,12,0,7,9] 1 0) (.split 9 7 (.leaf [1,2,3,4,5] [6,12,0,7,9] 1 3) (.split 9 8 (.leaf [1,2,3,4,5] [6,12,0,8,9] 1 3) (.split 9 10 (.leaf [1,2,3,11,5] [6,12,0,7,9,10,4] 1 0) (.split 9 11 d207 (.split 9 12 (.leaf [1,2,3,4,5] [6,12,0,7,9] 1 1) (.split 9 13 (.leaf [1,2,3,4,5] [6,13,0,7,9] 1 1) (.dead 9))))))))))))
noncomputable def d224 : Cert := (.split 13 2 l32 (.split 13 3 (.leaf [1,2,10] [6,13,3,4] 0 0) (.split 13 4 l33 (.split 13 5 (.leaf [1,2,10] [6,13,5] 0 0) (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 l246 (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d240 : Cert := (.split 4 0 l146 (.split 4 1 (.leaf [1,3,4] [6,12,0,7,2,10,5] 0 2) (.split 4 2 l262 (.split 4 3 (.leaf [1,3,4] [6,12,0,7,2,10,5] 1 2) (.split 4 7 (.leaf [1,3,4,7] [6,12,0,8,2,10,5] 0 2) (.split 4 8 (.leaf [1,3,4,8] [6,12,0,7,2,10,5] 0 2) (.split 4 9 l163 (.split 4 10 (.leaf [1,2,10,4] [6,13,5] 2 0) (.split 4 11 (.leaf [1,3,4,11] [6,12,0,7,2,10,5] 2 2) (.split 4 12 (.leaf [1,3,4,12] [6,13,0,7,2,10,5] 0 2) (.split 4 13 (.leaf [1,3,4,13] [6,12,0,7,2,10,5] 0 2) (.dead 4))))))))))))
noncomputable def d248 : Cert := (.split 13 2 l32 (.split 13 3 (.leaf [1,2,10,5,0,7] [6,13,3,4] 0 0) (.split 13 4 l33 (.split 13 5 d240 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 l257 (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d264 : Cert := (.split 11 0 (.leaf [1,3,4,5] [6,12,0,7,2,10,11] 2 2) (.split 11 1 l25 (.split 11 2 (.leaf [1,3,4,5] [6,12,0,7,2,10,11] 2 4) (.split 11 3 l26 (.split 11 6 (.leaf [1,3,4,5] [6,12,0,7,2,10,11] 2 0) (.split 11 7 l27 (.split 11 8 l28 (.split 11 9 l29 (.split 11 10 (.leaf [1,3,4,5] [6,12,0,7,2,10,11] 2 5) (.split 11 12 l30 (.split 11 13 l31 (.dead 11))))))))))))
noncomputable def d267 : Cert := (.split 10 0 (.leaf [1,3,4,5] [6,12,0,7,2,10] 2 2) (.split 10 1 d224 (.split 10 2 (.leaf [1,3,4,5] [6,12,0,7,2,10] 2 4) (.split 10 5 d248 (.split 10 6 (.leaf [1,3,4,5] [6,12,0,7,2,10] 2 0) (.split 10 7 (.leaf [1,3,4,5] [6,12,0,7,2,10] 2 3) (.split 10 8 (.leaf [1,3,4,5] [6,12,0,8,2,10] 2 3) (.split 10 9 (.leaf [1,3,4,5] [6,12,0,7,2,10,9] 2 4) (.split 10 11 d264 (.split 10 12 (.leaf [1,3,4,5] [6,12,0,7,2,10] 2 1) (.split 10 13 (.leaf [1,3,4,5] [6,13,0,7,2,10] 2 1) (.dead 10))))))))))))
noncomputable def d283 : Cert := (.split 9 0 (.leaf [1,2,10,4,5] [6,12,0,7,9] 2 2) (.split 9 3 l53 (.split 9 4 (.leaf [1,3,11,5,10] [6,12,0,7,9,4] 1 0) (.split 9 5 (.leaf [1,2] [6,12,0,7,9,5] 0 2) (.split 9 6 (.leaf [1,2,10,4,5] [6,12,0,7,9] 2 0) (.split 9 7 (.leaf [1,2,10,4,5] [6,12,0,7,9] 2 3) (.split 9 8 (.leaf [1,2,10,4,5] [6,12,0,8,9] 2 3) (.split 9 10 (.leaf [1,2] [6,12,0,7,9,10,4] 0 0) (.split 9 11 (.leaf [1,2] [6,12,0,7,9,11,4] 0 0) (.split 9 12 (.leaf [1,2,10,4,5] [6,12,0,7,9] 2 1) (.split 9 13 (.leaf [1,2,10,4,5] [6,13,0,7,9] 2 1) (.dead 9))))))))))))
noncomputable def d299 : Cert := (.split 4 0 l146 (.split 4 1 (.leaf [1,3,4] [6,12,0,7,2,5] 0 2) (.split 4 2 l262 (.split 4 3 (.leaf [1,3,4] [6,12,0,7,2,5] 1 2) (.split 4 7 (.leaf [1,3,4,7] [6,12,0,8,2,5] 0 2) (.split 4 8 (.leaf [1,3,4,8] [6,12,0,7,2,5] 0 2) (.split 4 9 l163 (.split 4 10 (.leaf [1,3,4,10] [6,12,0,7,2,5] 1 2) (.split 4 11 (.leaf [1,3,4,11] [6,12,0,7,2,5] 2 2) (.split 4 12 (.leaf [1,3,4,12] [6,13,0,7,2,5] 0 2) (.split 4 13 (.leaf [1,3,4,13] [6,12,0,7,2,5] 0 2) (.dead 4))))))))))))
noncomputable def d307 : Cert := (.split 13 2 l32 (.split 13 3 (.leaf [1,2,5,0,7] [6,13,3,4] 0 0) (.split 13 4 l33 (.split 13 5 d299 (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 (.leaf [1,2,5,0,7] [6,13,11,4] 0 0) (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d340 : Cert := (.split 10 0 l109 (.split 10 1 l246 (.split 10 2 (.leaf [1,2,10] [6,13,11,4] 1 0) (.split 10 5 l257 (.split 10 6 (.leaf [1,3,4,5,0,7] [6,13,11,10] 0 0) (.split 10 7 (.leaf [1,2,10,7] [6,13,11,4] 0 0) (.split 10 8 (.leaf [1,2,10,8] [6,13,11,4] 0 0) (.split 10 9 l111 (.split 10 11 (.leaf [1,3,4,5,0,7] [6,13,11,10] 0 2) (.split 10 12 (.leaf [1,2,10,12] [6,13,11,4] 0 0) (.split 10 13 (.leaf [1,3,4,5,0,7] [6,13,11,10] 0 1) (.dead 10))))))))))))
noncomputable def d342 : Cert := (.split 13 2 l32 (.split 13 3 (.leaf [1,2,11,5,0,7] [6,13,3,4] 0 0) (.split 13 4 l33 (.split 13 5 (.leaf [1,3,11,10] [6,13,5] 1 0) (.split 13 6 l34 (.split 13 7 l35 (.split 13 8 l36 (.split 13 9 l37 (.split 13 10 l38 (.split 13 11 d340 (.split 13 12 l39 (.dead 13))))))))))))
noncomputable def d345 : Cert := (.split 11 0 (.leaf [1,3,4,5,10] [6,12,0,7,2,11] 1 2) (.split 11 1 l25 (.split 11 2 (.leaf [1,3,4,5,10] [6,12,0,7,2,11] 1 4) (.split 11 3 l26 (.split 11 6 (.leaf [1,3,4,5,10] [6,12,0,7,2,11] 1 0) (.split 11 7 l27 (.split 11 8 l28 (.split 11 9 l29 (.split 11 10 d342 (.split 11 12 l30 (.split 11 13 l31 (.dead 11))))))))))))
noncomputable def d348 : Cert := (.split 2 0 (.leaf [1,3,4,5,10] [6,12,0,7,2] 1 2) (.split 2 1 d283 (.split 2 4 (.leaf [1,3,11,5,10] [6,12,0,7,2,4] 1 0) (.split 2 5 d307 (.split 2 6 (.leaf [1,3,4,5,10] [6,12,0,7,2] 1 0) (.split 2 7 (.leaf [1,3,4,5,10] [6,12,0,7,2] 1 3) (.split 2 8 (.leaf [1,3,4,5,10] [6,12,0,8,2] 1 3) (.split 2 9 (.leaf [1,3,4,5,10] [6,12,0,7,2,9] 1 4) (.split 2 11 d345 (.split 2 12 (.leaf [1,3,4,5,10] [6,12,0,7,2] 1 1) (.split 2 13 (.leaf [1,3,4,5,10] [6,13,0,7,2] 1 1) (.dead 2))))))))))))
noncomputable def d352 : Cert := (.split 5 1 (.leaf [1,3,11,5] [6,12,0,7,2,10,4] 0 0) (.split 5 2 d210 (.split 5 3 (.leaf [1,3,11,5] [6,12,0,7,2,10,4] 1 0) (.split 5 4 d267 (.split 5 7 (.leaf [1,3,11,5,7] [6,12,0,8,2,10,4] 0 0) (.split 5 8 (.leaf [1,3,11,5,8] [6,12,0,7,2,10,4] 0 0) (.split 5 9 (.leaf [1,3,11,5,9] [6,12,0,7,2,10,4] 0 0) (.split 5 10 d348 (.split 5 11 (.leaf [1,3,11,5] [6,12,0,7,2,10,4] 2 0) (.split 5 12 (.leaf [1,3,11,5,12] [6,13,0,7,2,10,4] 0 0) (.split 5 13 (.leaf [1,3,11,5,13] [6,12,0,7,2,10,4] 0 0) (.dead 5))))))))))))
noncomputable def cert : Cert := d352

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 1 6 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29814_aux

theorem PEqualNP.Outside.L_lib_29814 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29814_aux.sound 14 PEqualNP.Outside.L_lib_29814_aux.NN 1 6 PEqualNP.Outside.L_lib_29814_aux.arcs PEqualNP.Outside.L_lib_29814_aux.cert (by decide) PEqualNP.Outside.L_lib_29814_aux.ok
