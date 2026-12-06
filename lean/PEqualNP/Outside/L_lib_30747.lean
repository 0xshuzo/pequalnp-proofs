import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30747_aux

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

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [0, 16], [0, 1]]

def arcs : List ℕ := [1,2,34,35,67,68,100,101,133,134,166,167,199,200,232,233,265,266,298,299,331,332,364,365,397,398,430,431,463,464,480,496,512,513]

noncomputable def l0 : Cert := (.leaf [0,9,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l1 : Cert := (.leaf [0,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l2 : Cert := (.leaf [0,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l3 : Cert := (.leaf [0,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l4 : Cert := (.leaf [0,2] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l5 : Cert := (.leaf [0,2,9,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l6 : Cert := (.leaf [0,2,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l7 : Cert := (.leaf [0,2,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l8 : Cert := (.leaf [0,2,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l9 : Cert := (.leaf [0,2,4] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l10 : Cert := (.leaf [0,2,4] [7,8,10,12,14,16,1,3,5] 1 0)
noncomputable def l11 : Cert := (.leaf [0,2,4,9,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l12 : Cert := (.leaf [0,2,4,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l13 : Cert := (.leaf [0,2,4,13,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l14 : Cert := (.leaf [0,2,4,15] [7,8,10,12,14,16,1,3,5] 0 0)
noncomputable def l29 : Cert := (.leaf [0,2,4,6,8] [7,9,10,12,14,16,1,3,5] 0 0)
noncomputable def l30 : Cert := (.leaf [0,2,4,6,8] [7,9,10,12,14,16,1,3,5] 1 0)
noncomputable def l31 : Cert := (.leaf [0,2,4,6,8] [7,9,10,12,14,16,1,3,5] 2 0)
noncomputable def l32 : Cert := (.leaf [0,2,4,6,8] [7,9,10,12,14,16,1,3,5] 3 0)
noncomputable def l33 : Cert := (.leaf [0,2,4,6,8,11,13,15] [7,9,10,12,14,16,1,3,5] 0 0)
noncomputable def l34 : Cert := (.leaf [0,2,4,6,8,13,15] [7,9,10,12,14,16,1,3,5] 0 0)
noncomputable def l35 : Cert := (.leaf [0,2,4,6,8,15] [7,9,10,12,14,16,1,3,5] 0 0)
noncomputable def l43 : Cert := (.leaf [0,2,4,6,8,10] [7,9,11,12,14,16,1,3,5] 0 0)
noncomputable def l44 : Cert := (.leaf [0,2,4,6,8,10] [7,9,11,12,14,16,1,3,5] 1 0)
noncomputable def l45 : Cert := (.leaf [0,2,4,6,8,10] [7,9,11,12,14,16,1,3,5] 2 0)
noncomputable def l46 : Cert := (.leaf [0,2,4,6,8,10] [7,9,11,12,14,16,1,3,5] 3 0)
noncomputable def l47 : Cert := (.leaf [0,2,4,6,8,10] [7,9,11,12,14,16,1,3,5] 4 0)
noncomputable def l48 : Cert := (.leaf [0,2,4,6,8,10,13,15] [7,9,11,12,14,16,1,3,5] 0 0)
noncomputable def l49 : Cert := (.leaf [0,2,4,6,8,10,15] [7,9,11,12,14,16,1,3,5] 0 0)
noncomputable def l57 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 0 0)
noncomputable def l58 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 1 0)
noncomputable def l59 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 2 0)
noncomputable def l60 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 3 0)
noncomputable def l61 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 4 0)
noncomputable def l62 : Cert := (.leaf [0,2,4,6,8,10,12] [7,9,11,13,14,16,1,3,5] 5 0)
noncomputable def l63 : Cert := (.leaf [0,2,4,6,8,10,12,15] [7,9,11,13,14,16,1,3,5] 0 0)
noncomputable def l71 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 0 0)
noncomputable def l72 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 1 0)
noncomputable def l73 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 2 0)
noncomputable def l74 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 3 0)
noncomputable def l75 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 4 0)
noncomputable def l76 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 5 0)
noncomputable def l77 : Cert := (.leaf [0,2,4,6,8,10,12,14] [7,9,11,13,15,16,1,3,5] 6 0)
noncomputable def l78 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15,1,3,5] 0 0)
noncomputable def l79 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15,3,5] 0 0)
noncomputable def l80 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15,5] 0 0)
noncomputable def l81 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15] 0 0)
noncomputable def l82 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15] 0 1)
noncomputable def l83 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15] 0 2)
noncomputable def l84 : Cert := (.leaf [0,2,4,6,8,10,12,14,16] [7,9,11,13,15] 0 3)
noncomputable def l113 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16,3,5] 1 0)
noncomputable def l114 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16,5] 1 0)
noncomputable def l115 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16] 1 0)
noncomputable def l116 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16] 1 1)
noncomputable def l117 : Cert := (.leaf [0,1,2,4,6] [7,9,10,12,14,16] 1 1)
noncomputable def l118 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16] 1 2)
noncomputable def l119 : Cert := (.leaf [0,1,2,4,6] [7,9,11,12,14,16] 1 2)
noncomputable def l120 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16] 1 3)
noncomputable def l121 : Cert := (.leaf [0,1,2,4,6] [7,9,11,13,14,16] 1 3)
noncomputable def l122 : Cert := (.leaf [0,1,2,4,6] [7,8,10,12,14,16] 1 4)
noncomputable def l123 : Cert := (.leaf [0,1,2,4,6] [7,9,11,13,15,16] 1 4)
noncomputable def l124 : Cert := (.leaf [0,16] [7,8,10,12,14,1,3,5] 0 0)
noncomputable def l125 : Cert := (.leaf [0,2,16] [7,8,10,12,14,1,3,5] 0 0)
noncomputable def l126 : Cert := (.leaf [0,2,4,16] [7,8,10,12,14,1,3,5] 0 0)
noncomputable def l127 : Cert := (.leaf [0,2,4,6,8,16] [7,9,10,12,14,1,3,5] 0 0)
noncomputable def l128 : Cert := (.leaf [0,2,4,6,8,10,16] [7,9,11,12,14,1,3,5] 0 0)
noncomputable def l129 : Cert := (.leaf [0,2,4,6,8,10,12,16] [7,9,11,13,14,1,3,5] 0 0)
noncomputable def l130 : Cert := (.leaf [0,14,15] [7,8,10,12,1,3,5] 0 0)
noncomputable def l131 : Cert := (.leaf [0,2,14,15] [7,8,10,12,1,3,5] 0 0)
noncomputable def l132 : Cert := (.leaf [0,2,4,14,15] [7,8,10,12,1,3,5] 0 0)
noncomputable def l133 : Cert := (.leaf [0,2,4,6,8,14,15] [7,9,10,12,1,3,5] 0 0)
noncomputable def l134 : Cert := (.leaf [0,2,4,6,8,10,14,15] [7,9,11,12,1,3,5] 0 0)
noncomputable def l135 : Cert := (.leaf [0,12,13,15] [7,8,10,1,3,5] 0 0)
noncomputable def l136 : Cert := (.leaf [0,2,12,13,15] [7,8,10,1,3,5] 0 0)
noncomputable def l137 : Cert := (.leaf [0,2,4,12,13,15] [7,8,10,1,3,5] 0 0)
noncomputable def l138 : Cert := (.leaf [0,2,4,6,8,12,13,15] [7,9,10,1,3,5] 0 0)
noncomputable def l139 : Cert := (.leaf [0,10,11,13,15] [7,8,1,3,5] 0 0)
noncomputable def l140 : Cert := (.leaf [0,2,10,11,13,15] [7,8,1,3,5] 0 0)
noncomputable def l141 : Cert := (.leaf [0,2,4,10,11,13,15] [7,8,1,3,5] 0 0)
noncomputable def l145 : Cert := (.leaf [0,1] [7,9,11,13,15,2,3,5] 0 0)
noncomputable def l156 : Cert := (.leaf [0,1,3] [7,9,11,13,15,2,4,5] 0 0)
noncomputable def l213 : Cert := (.leaf [0,6,8,10,12,14,16] [7,9,11,13,15,4,5] 0 0)
noncomputable def l214 : Cert := (.leaf [0,8,10,12,14,16] [7,9,11,13,15,4,5] 0 0)
noncomputable def l215 : Cert := (.leaf [0,1] [7,9,11,13,15,4,5] 0 0)
noncomputable def l216 : Cert := (.leaf [0,1,6] [7,9,11,13,15,4,5] 1 0)
noncomputable def l217 : Cert := (.leaf [0,1,8] [7,9,11,13,15,4,5] 1 0)
noncomputable def l218 : Cert := (.leaf [0,1,10] [7,9,11,13,15,4,5] 1 0)
noncomputable def l219 : Cert := (.leaf [0,1,12] [7,9,11,13,15,4,5] 1 0)
noncomputable def l220 : Cert := (.leaf [0,1,14] [7,9,11,13,15,4,5] 1 0)
noncomputable def l221 : Cert := (.leaf [0,1,16] [7,9,11,13,15,4,5] 0 0)
noncomputable def l222 : Cert := (.leaf [0,1,2] [7,9,11,13,15,4,5] 1 0)
noncomputable def l224 : Cert := (.leaf [0,1,2,8] [7,9,11,13,15,4,5] 1 0)
noncomputable def l225 : Cert := (.leaf [0,1,3] [7,9,11,13,15,4,5] 0 0)
noncomputable def l226 : Cert := (.leaf [0,1,3] [7,9,11,13,15,4,5] 1 0)
noncomputable def l227 : Cert := (.leaf [0,2,3] [7,9,11,13,15,4,5] 1 0)
noncomputable def l228 : Cert := (.leaf [0,1,3,6] [7,9,11,13,15,4,5] 1 0)
noncomputable def l229 : Cert := (.leaf [0,1,3,8] [7,9,11,13,15,4,5] 1 0)
noncomputable def l230 : Cert := (.leaf [0,1,3,10] [7,9,11,13,15,4,5] 1 0)
noncomputable def l231 : Cert := (.leaf [0,1,3,12] [7,9,11,13,15,4,5] 1 0)
noncomputable def l232 : Cert := (.leaf [0,1,3,14] [7,9,11,13,15,4,5] 1 0)
noncomputable def l233 : Cert := (.leaf [0,1,3,16] [7,9,11,13,15,4,5] 0 0)
noncomputable def l234 : Cert := (.leaf [0,1,3,5,6] [7,9,11,13,15,4] 1 0)
noncomputable def l235 : Cert := (.leaf [0,1,3,5,6] [7,8,9,11,13,15,4] 1 1)
noncomputable def l236 : Cert := (.leaf [0,1,3,5] [7,9,11,13,15,4,6] 0 0)
noncomputable def l237 : Cert := (.leaf [0,1,3,5] [7,9,11,13,15,4,6] 1 0)
noncomputable def l238 : Cert := (.leaf [0,2,3,5] [7,9,11,13,15,4,6] 1 0)
noncomputable def l239 : Cert := (.leaf [0,1,3,5] [7,9,11,13,15,4,6] 2 0)
noncomputable def l240 : Cert := (.leaf [0,1,3,5,8] [7,9,11,13,15,4,6] 1 0)
noncomputable def l241 : Cert := (.leaf [0,1,3,5,10] [7,9,11,13,15,4,6] 1 0)
noncomputable def l242 : Cert := (.leaf [0,1,3,5,12] [7,9,11,13,15,4,6] 1 0)
noncomputable def l243 : Cert := (.leaf [0,1,3,5,14] [7,9,11,13,15,4,6] 1 0)
noncomputable def l244 : Cert := (.leaf [0,1,3,5,16] [7,9,11,13,15,4,6] 0 0)
noncomputable def l278 : Cert := (.leaf [0,2,4,5] [7,8,1,3] 2 0)
noncomputable def l283 : Cert := (.leaf [0,3,4] [7,8,1,2] 1 0)
noncomputable def l284 : Cert := (.leaf [0,4,3] [7,8,1,2] 1 0)
noncomputable def l285 : Cert := (.leaf [0,5,6,8,10,12,14,16] [7,9,11,13,15,4,3] 0 5)
noncomputable def l296 : Cert := (.leaf [0,2,3,9,11,13,15] [7,8,1,4,5] 0 0)
noncomputable def l297 : Cert := (.leaf [0,2,3,11,13,15] [7,8,1,4,5] 0 0)
noncomputable def l298 : Cert := (.leaf [0,2,3,13,15] [7,8,1,4,5] 0 0)
noncomputable def l299 : Cert := (.leaf [0,2,3,15] [7,8,1,4,5] 0 0)
noncomputable def l322 : Cert := (.leaf [0,1,3,4] [7,9,11,13,15,6] 2 0)
noncomputable def l325 : Cert := (.leaf [0,1,3,5] [7,9,11,13,15,6] 1 0)
noncomputable def l327 : Cert := (.leaf [0,1,3,5] [7,9,11,13,15,6] 2 0)
noncomputable def l329 : Cert := (.leaf [0,1,3,5,8] [7,9,11,13,15,6] 1 0)
noncomputable def l330 : Cert := (.leaf [0,1,3,5,10] [7,9,11,13,15,6] 1 0)
noncomputable def l331 : Cert := (.leaf [0,1,3,5,12] [7,9,11,13,15,6] 1 0)
noncomputable def l332 : Cert := (.leaf [0,1,3,5,14] [7,9,11,13,15,6] 1 0)
noncomputable def l333 : Cert := (.leaf [0,1,3,5,16] [7,9,11,13,15,6] 0 0)
noncomputable def l356 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1,5] 2 0)
noncomputable def l357 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 0)
noncomputable def l358 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 1)
noncomputable def l359 : Cert := (.leaf [0,2,3,4,6] [7,9,10,12,14,16,1] 2 1)
noncomputable def l360 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 2)
noncomputable def l361 : Cert := (.leaf [0,2,3,4,6] [7,9,11,12,14,16,1] 2 2)
noncomputable def l362 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 3)
noncomputable def l363 : Cert := (.leaf [0,2,3,4,6] [7,9,11,13,14,16,1] 2 3)
noncomputable def l364 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 4)
noncomputable def l365 : Cert := (.leaf [0,2,3,4,6] [7,9,11,13,15,16,1] 2 4)
noncomputable def l366 : Cert := (.leaf [0,2,3,4,6] [7,8,10,12,14,16,1] 2 5)
noncomputable def l367 : Cert := (.leaf [0,1,3,4,6] [7,8,5] 2 0)
noncomputable def l368 : Cert := (.leaf [0,1,3,4,6] [7,8] 2 0)
noncomputable def l370 : Cert := (.leaf [0,1,3,4,6] [7,8,10,5] 2 0)
noncomputable def l371 : Cert := (.leaf [0,1,3,4,6] [7,8,10] 2 0)
noncomputable def l372 : Cert := (.leaf [0,1,3,4,6] [7,9,10] 2 1)
noncomputable def l375 : Cert := (.leaf [0,1,3,4,6] [7,8,10,12,5] 2 0)
noncomputable def l376 : Cert := (.leaf [0,1,3,4,6] [7,8,10,12] 2 0)
noncomputable def l377 : Cert := (.leaf [0,1,3,4,6] [7,9,10,12] 2 1)
noncomputable def l378 : Cert := (.leaf [0,1,3,4,6] [7,9,11,12] 2 2)
noncomputable def l387 : Cert := (.leaf [0,1,3,4,6] [7,8,9,11,13,15] 2 1)
noncomputable def l388 : Cert := (.leaf [0,1,3,4,6] [7,8,10,11,13,15] 2 2)
noncomputable def l389 : Cert := (.leaf [0,1,3,4,6] [7,8,10,12,13,15] 2 3)
noncomputable def l390 : Cert := (.leaf [0,1,3,4,6] [7,8,10,12,14,15] 2 4)
noncomputable def l481 : Cert := (.leaf [0,10,11,13,15] [7,8,3,5] 0 0)
noncomputable def l485 : Cert := (.leaf [0,1,2,4] [7,8,3,5] 1 0)
noncomputable def l486 : Cert := (.leaf [0,1,2,4,10] [7,8,3,5] 1 0)
noncomputable def l522 : Cert := (.leaf [0,1,4,5] [7,8,3] 2 0)
noncomputable def l564 : Cert := (.leaf [0,12,13,15] [7,8,10,3,5] 0 0)
noncomputable def l568 : Cert := (.leaf [0,1,2,4] [7,8,10,3,5] 1 0)
noncomputable def l569 : Cert := (.leaf [0,1,2,4,12] [7,8,10,3,5] 1 0)
noncomputable def l573 : Cert := (.leaf [0,1,2,4,10,12] [7,8,3,5] 1 0)
noncomputable def l650 : Cert := (.leaf [0,14,15] [7,8,10,12,3,5] 0 0)
noncomputable def l654 : Cert := (.leaf [0,1,2,4] [7,8,10,12,3,5] 1 0)
noncomputable def l655 : Cert := (.leaf [0,1,2,4,14] [7,8,10,12,3,5] 1 0)
noncomputable def l661 : Cert := (.leaf [0,1,2,4,12,14] [7,8,10,3,5] 1 0)
noncomputable def l664 : Cert := (.leaf [0,1,2,4,10,12,14] [7,8,3,5] 1 0)
noncomputable def l745 : Cert := (.leaf [0,1,2,4] [7,8,10,12,14,3,5] 1 0)
noncomputable def l746 : Cert := (.leaf [0,2,4,16] [7,8,10,12,14,3,5] 0 0)
noncomputable def l754 : Cert := (.leaf [0,2,4,14,15] [7,8,10,12,3,5] 0 0)
noncomputable def l758 : Cert := (.leaf [0,2,4,12,13,15] [7,8,10,3,5] 0 0)
noncomputable def l761 : Cert := (.leaf [0,2,4,10,11,13,15] [7,8,3,5] 0 0)
noncomputable def l763 : Cert := (.leaf [0,2,3] [7,8,10,12,14,16,1,4,5] 1 0)
noncomputable def l875 : Cert := (.leaf [0,1,3,5,6] [7,8,9,11,13,15] 3 1)
noncomputable def l876 : Cert := (.leaf [0,1,3,5,6] [7,8,10,11,13,15] 3 2)
noncomputable def l877 : Cert := (.leaf [0,1,3,5,6] [7,8,10,12,13,15] 3 3)
noncomputable def l878 : Cert := (.leaf [0,1,3,5,6] [7,8,10,12,14,15] 3 4)
noncomputable def d27 : Cert := (.split 3 0 l156 (.split 3 1 (.leaf [0,1,3] [7,9,11,13,15,2,4,5] 1 0) (.split 3 2 (.leaf [0,2,3] [7,8,1,5] 1 0) (.split 3 6 (.leaf [0,1,3,6] [7,9,11,13,15,2,4,5] 1 0) (.split 3 7 (.leaf [0,1,5,6] [7,9,11,13,15,2,3] 1 0) (.split 3 8 (.leaf [0,1,3,8] [7,9,11,13,15,2,4,5] 1 0) (.split 3 9 (.leaf [0,1,3,9,11,13,15] [7,8,10,12,14,16,2,4,5] 0 0) (.split 3 10 (.leaf [0,1,3,10] [7,9,11,13,15,2,4,5] 1 0) (.split 3 11 (.leaf [0,1,3,11,13,15] [7,8,10,12,14,16,2,4,5] 0 0) (.split 3 12 (.leaf [0,1,3,12] [7,9,11,13,15,2,4,5] 1 0) (.split 3 13 (.leaf [0,1,3,13,15] [7,8,10,12,14,16,2,4,5] 0 0) (.split 3 14 (.leaf [0,1,3,14] [7,9,11,13,15,2,4,5] 1 0) (.split 3 15 (.leaf [0,1,3,15] [7,8,10,12,14,16,2,4,5] 0 0) (.split 3 16 (.leaf [0,1,3,16] [7,9,11,13,15,2,4,5] 0 0) (.dead 3)))))))))))))))
noncomputable def d43 : Cert := (.split 5 0 (.leaf [0,1,3,5] [7,9,11,13,15,2,4,6] 0 0) (.split 5 1 (.leaf [0,1,3,5] [7,9,11,13,15,2,4,6] 1 0) (.split 5 2 (.leaf [0,2,3,5] [7,8,1] 1 0) (.split 5 3 (.leaf [0,1,3,5] [7,9,11,13,15,2,4,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,1] 2 0) (.split 5 8 (.leaf [0,1,3,5,8] [7,9,11,13,15,2,4,6] 1 0) (.split 5 9 (.leaf [0,1,3,5,9,11,13,15] [7,8,10,12,14,16,2,4,6] 0 0) (.split 5 10 (.leaf [0,1,3,5,10] [7,9,11,13,15,2,4,6] 1 0) (.split 5 11 (.leaf [0,1,3,5,11,13,15] [7,8,10,12,14,16,2,4,6] 0 0) (.split 5 12 (.leaf [0,1,3,5,12] [7,9,11,13,15,2,4,6] 1 0) (.split 5 13 (.leaf [0,1,3,5,13,15] [7,8,10,12,14,16,2,4,6] 0 0) (.split 5 14 (.leaf [0,1,3,5,14] [7,9,11,13,15,2,4,6] 1 0) (.split 5 15 (.leaf [0,1,3,5,15] [7,8,10,12,14,16,2,4,6] 0 0) (.split 5 16 (.leaf [0,1,3,5,16] [7,9,11,13,15,2,4,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d53 : Cert := (.split 1 0 l145 (.split 1 4 (.leaf [0,1,4,6] [7,9,11,13,15,2,3,5] 1 0) (.split 1 5 d27 (.split 1 6 (.leaf [0,1,6] [7,9,11,13,15,2,3,5] 1 0) (.split 1 7 d43 (.split 1 8 (.leaf [0,1,8] [7,9,11,13,15,2,3,5] 1 0) (.split 1 9 (.leaf [0,1,9,11,13,15] [7,8,10,12,14,16,2,3,5] 0 0) (.split 1 10 (.leaf [0,1,10] [7,9,11,13,15,2,3,5] 1 0) (.split 1 11 (.leaf [0,1,11,13,15] [7,8,10,12,14,16,2,3,5] 0 0) (.split 1 12 (.leaf [0,1,12] [7,9,11,13,15,2,3,5] 1 0) (.split 1 13 (.leaf [0,1,13,15] [7,8,10,12,14,16,2,3,5] 0 0) (.split 1 14 (.leaf [0,1,14] [7,9,11,13,15,2,3,5] 1 0) (.split 1 15 (.leaf [0,1,15] [7,8,10,12,14,16,2,3,5] 0 0) (.split 1 16 (.leaf [0,1,16] [7,9,11,13,15,2,3,5] 0 0) (.dead 1)))))))))))))))
noncomputable def d67 : Cert := (.split 16 2 d53 (.split 16 3 l113 (.split 16 4 (.leaf [0,1,2] [7,8,10,12,14,16,4,5] 1 0) (.split 16 5 l114 (.split 16 6 (.leaf [0,1,2] [7,8,10,12,14,16,6] 1 0) (.split 16 7 l115 (.split 16 8 l116 (.split 16 9 l117 (.split 16 10 l118 (.split 16 11 l119 (.split 16 12 l120 (.split 16 13 l121 (.split 16 14 l122 (.split 16 15 l123 (.dead 16)))))))))))))))
noncomputable def d77 : Cert := (.split 0 3 (.leaf [0,3,4,6,8,10,12,14,16] [7,9,11,13,15,2,1] 0 5) (.split 0 4 (.leaf [0,4,6,8,10,12,14,16] [7,9,11,13,15,2,3,5] 0 0) (.split 0 5 (.leaf [0,5,6,8,10,12,14,16] [7,9,11,13,15,2,1] 0 5) (.split 0 6 (.leaf [0,6,8,10,12,14,16] [7,9,11,13,15,2,3,5] 0 0) (.split 0 7 d67 (.split 0 8 (.leaf [0,8,10,12,14,16] [7,9,11,13,15,2,3,5] 0 0) (.split 0 9 l0 (.split 0 10 l139 (.split 0 11 l1 (.split 0 12 l135 (.split 0 13 l2 (.split 0 14 l130 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d93 : Cert := (.split 4 0 l9 (.split 4 1 (.leaf [0,1,3,4] [7,9,11,13,15,2,6] 1 0) (.split 4 2 l10 (.split 4 3 (.leaf [0,1,3,4] [7,9,11,13,15,2,6] 2 0) (.split 4 7 (.leaf [0,1,3,5,6] [7,9,11,13,15,2,4] 1 0) (.split 4 8 (.leaf [0,1,3,5,6] [7,8,9,11,13,15,2,4] 1 1) (.split 4 9 l11 (.split 4 10 l141 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d104 : Cert := (.split 2 0 l4 (.split 2 1 d77 (.split 2 5 (.leaf [0,1,3,4,6] [7,9,11,13,15,2,5] 1 0) (.split 2 6 d93 (.split 2 7 (.leaf [0,1,3,4,6] [7,9,11,13,15,2] 1 0) (.split 2 8 (.leaf [0,1,3,4,6] [7,8,9,11,13,15,2] 1 1) (.split 2 9 l5 (.split 2 10 l140 (.split 2 11 l6 (.split 2 12 l136 (.split 2 13 l7 (.split 2 14 l131 (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d122 : Cert := (.split 4 0 l9 (.split 4 1 (.leaf [0,2,5,6,8,10,12,14,16] [7,9,11,13,15,4,1,3] 0 5) (.split 4 2 l10 (.split 4 3 (.leaf [0,1,2,5,6] [7,9,11,13,15,4,3] 1 5) (.split 4 7 l234 (.split 4 8 l235 (.split 4 9 l11 (.split 4 10 l141 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d145 : Cert := (.split 5 0 l236 (.split 5 1 l237 (.split 5 2 l238 (.split 5 3 l239 (.split 5 4 l278 (.split 5 8 l240 (.split 5 9 (.leaf [0,2,4,5,9,11,13,15] [7,8,1,3] 0 0) (.split 5 10 l241 (.split 5 11 (.leaf [0,2,4,5,11,13,15] [7,8,1,3] 0 0) (.split 5 12 l242 (.split 5 13 (.leaf [0,2,4,5,13,15] [7,8,1,3] 0 0) (.split 5 14 l243 (.split 5 15 (.leaf [0,2,4,5,15] [7,8,1,3] 0 0) (.split 5 16 l244 (.dead 5)))))))))))))))
noncomputable def d155 : Cert := (.split 3 0 l225 (.split 3 1 l226 (.split 3 2 l227 (.split 3 6 l228 (.split 3 7 d145 (.split 3 8 l229 (.split 3 9 (.leaf [0,2,3,9,11,13,15] [7,8,1,5] 0 0) (.split 3 10 l230 (.split 3 11 (.leaf [0,2,3,11,13,15] [7,8,1,5] 0 0) (.split 3 12 l231 (.split 3 13 (.leaf [0,2,3,13,15] [7,8,1,5] 0 0) (.split 3 14 l232 (.split 3 15 (.leaf [0,2,3,15] [7,8,1,5] 0 0) (.split 3 16 l233 (.dead 3)))))))))))))))
noncomputable def d167 : Cert := (.split 1 0 l215 (.split 1 4 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 5) (.split 1 5 d155 (.split 1 6 l216 (.split 1 7 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 0) (.split 1 8 l217 (.split 1 9 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 1) (.split 1 10 l218 (.split 1 11 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 2) (.split 1 12 l219 (.split 1 13 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 3) (.split 1 14 l220 (.split 1 15 (.leaf [0,2,3,5,6,8,10,12,14,16] [7,9,11,13,15,4,1] 0 4) (.split 1 16 l221 (.dead 1)))))))))))))))
noncomputable def d192 : Cert := (.split 5 0 l236 (.split 5 1 l237 (.split 5 2 l238 (.split 5 3 l239 (.split 5 4 l278 (.split 5 8 l240 (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,1,4,6] 0 2) (.split 5 10 l241 (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,1,4,6] 0 2) (.split 5 12 l242 (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,1,4,6] 0 2) (.split 5 14 l243 (.split 5 15 (.leaf [0,2,3,5,15] [7,8,1,4,6] 0 2) (.split 5 16 l244 (.dead 5)))))))))))))))
noncomputable def d202 : Cert := (.split 3 0 l225 (.split 3 1 l226 (.split 3 2 l227 (.split 3 6 l228 (.split 3 7 d192 (.split 3 8 l229 (.split 3 9 l296 (.split 3 10 l230 (.split 3 11 l297 (.split 3 12 l231 (.split 3 13 l298 (.split 3 14 l232 (.split 3 15 l299 (.split 3 16 l233 (.dead 3)))))))))))))))
noncomputable def d215 : Cert := (.split 1 0 l215 (.split 1 4 d202 (.split 1 5 (.leaf [0,1,5,6] [7,9,11,13,15,4,3] 1 5) (.split 1 6 l216 (.split 1 7 (.leaf [0,2,3,4] [7,8,1] 2 0) (.split 1 8 l217 (.split 1 9 (.leaf [0,2,3,4] [7,9,10,1] 2 1) (.split 1 10 l218 (.split 1 11 (.leaf [0,2,3,4] [7,8,1,11,12] 2 2) (.split 1 12 l219 (.split 1 13 (.leaf [0,2,3,4] [7,8,1,13,14] 2 2) (.split 1 14 l220 (.split 1 15 (.leaf [0,2,3,4] [7,8,1,15,16] 2 2) (.split 1 16 l221 (.dead 1)))))))))))))))
noncomputable def d225 : Cert := (.split 0 3 l283 (.split 0 4 l284 (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d215 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l139 (.split 0 11 l1 (.split 0 12 l135 (.split 0 13 l2 (.split 0 14 l130 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d236 : Cert := (.split 4 0 l9 (.split 4 1 d167 (.split 4 2 l10 (.split 4 3 d225 (.split 4 7 l234 (.split 4 8 l235 (.split 4 9 l11 (.split 4 10 l141 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d246 : Cert := (.split 2 0 l4 (.split 2 1 l222 (.split 2 5 d122 (.split 2 6 (.leaf [0,1,2,6] [7,9,11,13,15,4,5] 1 0) (.split 2 7 d236 (.split 2 8 l224 (.split 2 9 l5 (.split 2 10 l140 (.split 2 11 l6 (.split 2 12 l136 (.split 2 13 l7 (.split 2 14 l131 (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d270 : Cert := (.split 5 0 (.leaf [0,1,3,5] [7,9,11,13,15,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,9,11,13,15,6] 1 0) (.split 5 3 l327 (.split 5 4 (.leaf [0,2,4,5] [7,9,11,13,15,6] 2 0) (.split 5 8 l329 (.split 5 9 (.leaf [0,1,3,5,9,11,13,15] [7,8,10,12,14,16,6] 0 0) (.split 5 10 l330 (.split 5 11 (.leaf [0,1,3,5,11,13,15] [7,8,10,12,14,16,6] 0 0) (.split 5 12 l331 (.split 5 13 (.leaf [0,1,3,5,13,15] [7,8,10,12,14,16,6] 0 0) (.split 5 14 l332 (.split 5 15 (.leaf [0,1,3,5,15] [7,8,10,12,14,16,6] 0 0) (.split 5 16 l333 (.dead 5)))))))))))))))
noncomputable def d280 : Cert := (.split 16 2 (.leaf [0,1,3,5,6] [7,8,10,12,14,16,2,4] 1 0) (.split 16 3 l113 (.split 16 4 (.leaf [0,1,3,5,6] [7,8,10,12,14,16,4] 1 0) (.split 16 5 l114 (.split 16 6 d270 (.split 16 7 l115 (.split 16 8 l116 (.split 16 9 l117 (.split 16 10 l118 (.split 16 11 l119 (.split 16 12 l120 (.split 16 13 l121 (.split 16 14 l122 (.split 16 15 l123 (.dead 16)))))))))))))))
noncomputable def d290 : Cert := (.split 4 0 l9 (.split 4 1 (.leaf [0,1,2,4] [7,9,11,13,15,6] 1 0) (.split 4 2 l10 (.split 4 3 l322 (.split 4 7 d280 (.split 4 8 (.leaf [0,1,2,4,8] [7,9,11,13,15,6] 1 0) (.split 4 9 l11 (.split 4 10 l141 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d299 : Cert := (.split 15 1 l78 (.split 15 2 d104 (.split 15 3 l79 (.split 15 4 d246 (.split 15 5 l80 (.split 15 6 d290 (.split 15 7 l81 (.split 15 8 (.leaf [0,1,2,4,6] [7,8,9,11,13,15] 1 1) (.split 15 9 l82 (.split 15 10 (.leaf [0,1,2,4,6] [7,8,10,11,13,15] 1 2) (.split 15 11 l83 (.split 15 12 (.leaf [0,1,2,4,6] [7,8,10,12,13,15] 1 3) (.split 15 13 l84 (.split 15 14 (.leaf [0,1,2,4,6] [7,8,10,12,14,15] 1 4) (.dead 15)))))))))))))))
noncomputable def d312 : Cert := (.split 8 0 l29 (.split 8 1 d299 (.split 8 2 l30 (.split 8 3 (.leaf [0,1,2,4,6] [7,8,3,5] 1 0) (.split 8 4 l31 (.split 8 5 (.leaf [0,1,2,4,6] [7,8,5] 1 0) (.split 8 6 l32 (.split 8 7 (.leaf [0,1,2,4,6] [7,8] 1 0) (.split 8 11 l33 (.split 8 12 l138 (.split 8 13 l34 (.split 8 14 l133 (.split 8 15 l35 (.split 8 16 l127 (.dead 8)))))))))))))))
noncomputable def d325 : Cert := (.split 10 0 l43 (.split 10 1 d312 (.split 10 2 l44 (.split 10 3 (.leaf [0,1,2,4,6] [7,8,10,3,5] 1 0) (.split 10 4 l45 (.split 10 5 (.leaf [0,1,2,4,6] [7,8,10,5] 1 0) (.split 10 6 l46 (.split 10 7 (.leaf [0,1,2,4,6] [7,8,10] 1 0) (.split 10 8 l47 (.split 10 9 (.leaf [0,1,2,4,6] [7,9,10] 1 1) (.split 10 13 l48 (.split 10 14 l134 (.split 10 15 l49 (.split 10 16 l128 (.dead 10)))))))))))))))
noncomputable def d338 : Cert := (.split 12 0 l57 (.split 12 1 d325 (.split 12 2 l58 (.split 12 3 (.leaf [0,1,2,4,6] [7,8,10,12,3,5] 1 0) (.split 12 4 l59 (.split 12 5 (.leaf [0,1,2,4,6] [7,8,10,12,5] 1 0) (.split 12 6 l60 (.split 12 7 (.leaf [0,1,2,4,6] [7,8,10,12] 1 0) (.split 12 8 l61 (.split 12 9 (.leaf [0,1,2,4,6] [7,9,10,12] 1 1) (.split 12 10 l62 (.split 12 11 (.leaf [0,1,2,4,6] [7,9,11,12] 1 2) (.split 12 15 l63 (.split 12 16 l129 (.dead 12)))))))))))))))
noncomputable def d351 : Cert := (.split 14 0 l71 (.split 14 1 d338 (.split 14 2 l72 (.split 14 3 (.leaf [0,1,2,4,6] [7,8,10,12,14,3,5] 1 0) (.split 14 4 l73 (.split 14 5 (.leaf [0,1,2,4,6] [7,8,10,12,14,5] 1 0) (.split 14 6 l74 (.split 14 7 (.leaf [0,1,2,4,6] [7,8,10,12,14] 1 0) (.split 14 8 l75 (.split 14 9 (.leaf [0,1,2,4,6] [7,9,10,12,14] 1 1) (.split 14 10 l76 (.split 14 11 (.leaf [0,1,2,4,6] [7,9,11,12,14] 1 2) (.split 14 12 l77 (.split 14 13 (.leaf [0,1,2,4,6] [7,9,11,13,14] 1 3) (.dead 14)))))))))))))))
noncomputable def d371 : Cert := (.split 15 1 l78 (.split 15 2 l145 (.split 15 3 l79 (.split 15 4 l215 (.split 15 5 l80 (.split 15 6 (.leaf [0,1] [7,9,11,13,15,6] 0 0) (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d404 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,1,4,6] 0 0) (.split 5 1 l237 (.split 5 2 (.leaf [0,2,3,5] [7,8,1,4,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,1,4,6] 2 0) (.split 5 4 l278 (.split 5 8 l240 (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,1,4,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10,11,13,15] [7,8,1,4,6] 0 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,1,4,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12,13,15] [7,8,1,4,6] 0 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,1,4,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,1,4,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,1,4,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,1,4,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d414 : Cert := (.split 3 0 (.leaf [0,2,3] [7,8,1,4,5] 0 0) (.split 3 1 l226 (.split 3 2 (.leaf [0,2,3] [7,8,1,4,5] 1 0) (.split 3 6 (.leaf [0,2,3,6] [7,8,1,4,5] 2 0) (.split 3 7 d404 (.split 3 8 l229 (.split 3 9 l296 (.split 3 10 (.leaf [0,2,3,10,11,13,15] [7,8,1,4,5] 0 0) (.split 3 11 l297 (.split 3 12 (.leaf [0,2,3,12,13,15] [7,8,1,4,5] 0 0) (.split 3 13 l298 (.split 3 14 (.leaf [0,2,3,14,15] [7,8,1,4,5] 0 0) (.split 3 15 l299 (.split 3 16 (.leaf [0,2,3,16] [7,8,1,4,5] 0 0) (.dead 3)))))))))))))))
noncomputable def d424 : Cert := (.split 0 3 l283 (.split 0 4 l284 (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d414 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l139 (.split 0 11 l1 (.split 0 12 l135 (.split 0 13 l2 (.split 0 14 l130 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d434 : Cert := (.split 2 0 l4 (.split 2 1 l222 (.split 2 5 (.leaf [0,1,2,5,6,8] [7,9,11,13,15,4,3] 1 5) (.split 2 6 (.leaf [0,1,2,6,8] [7,9,11,13,15,4,3] 1 5) (.split 2 7 d424 (.split 2 8 l224 (.split 2 9 l5 (.split 2 10 l140 (.split 2 11 l6 (.split 2 12 l136 (.split 2 13 l7 (.split 2 14 l131 (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d445 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,4,6,8] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 d434 (.split 15 5 l80 (.split 15 6 l322 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d456 : Cert := (.split 4 0 l9 (.split 4 1 (.leaf [0,2,3,5,6] [7,8,1,4] 2 2) (.split 4 2 l10 (.split 4 3 d445 (.split 4 7 (.leaf [0,2,3,5,6] [7,8,1,4] 2 0) (.split 4 8 (.leaf [0,2,3,5,6] [7,8,1,4] 2 1) (.split 4 9 l11 (.split 4 10 l141 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d477 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,1,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,8,1,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,1,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,1,6] 2 0) (.split 5 8 l329 (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,1,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10,11,13,15] [7,8,1,6] 0 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,1,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12,13,15] [7,8,1,6] 0 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,1,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,1,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,1,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,1,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d486 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,6,8] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,6,8] [7,9,11,13,15,4,5] 1 0) (.split 15 5 l80 (.split 15 6 d477 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d497 : Cert := (.split 1 0 d371 (.split 1 4 d456 (.split 1 5 l356 (.split 1 6 d486 (.split 1 7 l357 (.split 1 8 l358 (.split 1 9 l359 (.split 1 10 l360 (.split 1 11 l361 (.split 1 12 l362 (.split 1 13 l363 (.split 1 14 l364 (.split 1 15 l365 (.split 1 16 l366 (.dead 1)))))))))))))))
noncomputable def d532 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,1,4,6] 0 0) (.split 5 1 l237 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,1,4,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,1,4,6] 2 0) (.split 5 4 l522 (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,1,4,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,1,4,6] 0 0) (.split 5 10 l241 (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,1,4,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12,13,15] [7,8,10,1,4,6] 0 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,1,4,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,10,1,4,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,1,4,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,1,4,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d542 : Cert := (.split 3 0 (.leaf [0,2,3] [7,8,10,1,4,5] 0 0) (.split 3 1 l226 (.split 3 2 (.leaf [0,2,3] [7,8,10,1,4,5] 1 0) (.split 3 6 (.leaf [0,2,3,6] [7,8,10,1,4,5] 2 0) (.split 3 7 d532 (.split 3 8 (.leaf [0,2,3,8] [7,9,10,1,4,5] 2 0) (.split 3 9 (.leaf [0,2,3,9,11,13,15] [7,8,10,1,4,5] 0 0) (.split 3 10 l230 (.split 3 11 (.leaf [0,2,3,11,13,15] [7,8,10,1,4,5] 0 0) (.split 3 12 (.leaf [0,2,3,12,13,15] [7,8,10,1,4,5] 0 0) (.split 3 13 (.leaf [0,2,3,13,15] [7,8,10,1,4,5] 0 0) (.split 3 14 (.leaf [0,2,3,14,15] [7,8,10,1,4,5] 0 0) (.split 3 15 (.leaf [0,2,3,15] [7,8,10,1,4,5] 0 0) (.split 3 16 (.leaf [0,2,3,16] [7,8,10,1,4,5] 0 0) (.dead 3)))))))))))))))
noncomputable def d552 : Cert := (.split 0 3 (.leaf [0,3,4] [7,8,10,1,2] 1 0) (.split 0 4 (.leaf [0,4,3] [7,8,10,1,2] 1 0) (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d542 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l481 (.split 0 11 l1 (.split 0 12 l135 (.split 0 13 l2 (.split 0 14 l130 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d562 : Cert := (.split 2 0 l4 (.split 2 1 (.leaf [0,1,2] [7,8,3,5] 1 0) (.split 2 5 (.leaf [0,1,2,5,6,8,10] [7,9,11,13,15,4,3] 1 5) (.split 2 6 (.leaf [0,1,2,6,8,10] [7,9,11,13,15,4,3] 1 5) (.split 2 7 d552 (.split 2 8 (.leaf [0,1,2,8,10] [7,9,11,13,15,4,3] 1 5) (.split 2 9 l5 (.split 2 10 (.leaf [0,1,2,10] [7,8,3,5] 1 0) (.split 2 11 l6 (.split 2 12 l136 (.split 2 13 l7 (.split 2 14 l131 (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d573 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,4,6,8,10] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 d562 (.split 15 5 l80 (.split 15 6 l322 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d584 : Cert := (.split 4 0 l9 (.split 4 1 l485 (.split 4 2 l10 (.split 4 3 d573 (.split 4 7 (.leaf [0,2,3,5,6] [7,8,10,1,4] 2 0) (.split 4 8 (.leaf [0,2,3,5,6] [7,8,10,1,4] 2 1) (.split 4 9 l11 (.split 4 10 l486 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d609 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,1,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,1,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,1,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,10,1,6] 2 0) (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,1,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,1,6] 0 0) (.split 5 10 l330 (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,1,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12,13,15] [7,8,10,1,6] 0 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,1,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,10,1,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,1,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,1,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d618 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,6,8,10] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,6,8,10] [7,9,11,13,15,4,5] 1 0) (.split 15 5 l80 (.split 15 6 d609 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d628 : Cert := (.split 4 0 l9 (.split 4 1 l485 (.split 4 2 l10 (.split 4 3 (.leaf [0,2,3,4] [7,8,10,1,6] 2 0) (.split 4 7 d618 (.split 4 8 (.leaf [0,2,3,4,8] [7,9,10,1,6] 2 0) (.split 4 9 l11 (.split 4 10 l486 (.split 4 11 l12 (.split 4 12 l137 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d639 : Cert := (.split 1 0 (.leaf [0,1] [7,8,3,5] 0 0) (.split 1 4 d584 (.split 1 5 l356 (.split 1 6 d628 (.split 1 7 l357 (.split 1 8 l358 (.split 1 9 l359 (.split 1 10 l360 (.split 1 11 l361 (.split 1 12 l362 (.split 1 13 l363 (.split 1 14 l364 (.split 1 15 l365 (.split 1 16 l366 (.dead 1)))))))))))))))
noncomputable def d650 : Cert := (.split 8 0 l29 (.split 8 1 d497 (.split 8 2 l30 (.split 8 3 d639 (.split 8 4 l31 (.split 8 5 l367 (.split 8 6 l32 (.split 8 7 l368 (.split 8 11 l33 (.split 8 12 l138 (.split 8 13 l34 (.split 8 14 l133 (.split 8 15 l35 (.split 8 16 l127 (.dead 8)))))))))))))))
noncomputable def d688 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,1,4,6] 0 0) (.split 5 1 l237 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,1,4,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,1,4,6] 2 0) (.split 5 4 l522 (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,1,4,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,1,4,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,1,4,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,1,4,6] 0 0) (.split 5 12 l242 (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,1,4,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,10,12,1,4,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,1,4,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,12,1,4,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d698 : Cert := (.split 3 0 (.leaf [0,2,3] [7,8,10,12,1,4,5] 0 0) (.split 3 1 l226 (.split 3 2 (.leaf [0,2,3] [7,8,10,12,1,4,5] 1 0) (.split 3 6 (.leaf [0,2,3,6] [7,8,10,12,1,4,5] 2 0) (.split 3 7 d688 (.split 3 8 (.leaf [0,2,3,8] [7,9,10,12,1,4,5] 2 0) (.split 3 9 (.leaf [0,2,3,9,11,13,15] [7,8,10,12,1,4,5] 0 0) (.split 3 10 (.leaf [0,2,3,10] [7,9,11,12,1,4,5] 2 0) (.split 3 11 (.leaf [0,2,3,11,13,15] [7,8,10,12,1,4,5] 0 0) (.split 3 12 l231 (.split 3 13 (.leaf [0,2,3,13,15] [7,8,10,12,1,4,5] 0 0) (.split 3 14 (.leaf [0,2,3,14,15] [7,8,10,12,1,4,5] 0 0) (.split 3 15 (.leaf [0,2,3,15] [7,8,10,12,1,4,5] 0 0) (.split 3 16 (.leaf [0,2,3,16] [7,8,10,12,1,4,5] 0 0) (.dead 3)))))))))))))))
noncomputable def d708 : Cert := (.split 0 3 (.leaf [0,3,4] [7,8,10,12,1,2] 1 0) (.split 0 4 (.leaf [0,4,3] [7,8,10,12,1,2] 1 0) (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d698 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l481 (.split 0 11 l1 (.split 0 12 l564 (.split 0 13 l2 (.split 0 14 l130 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d718 : Cert := (.split 2 0 l4 (.split 2 1 (.leaf [0,1,2] [7,8,10,3,5] 1 0) (.split 2 5 (.leaf [0,1,2,5,6,8,10,12] [7,9,11,13,15,4,3] 1 5) (.split 2 6 (.leaf [0,1,2,6,8,10,12] [7,9,11,13,15,4,3] 1 5) (.split 2 7 d708 (.split 2 8 (.leaf [0,1,2,8,10,12] [7,9,11,13,15,4,3] 1 5) (.split 2 9 l5 (.split 2 10 (.leaf [0,1,2,10,12] [7,8,3,5] 1 0) (.split 2 11 l6 (.split 2 12 (.leaf [0,1,2,12] [7,8,10,3,5] 1 0) (.split 2 13 l7 (.split 2 14 l131 (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d729 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,4,6,8,10,12] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 d718 (.split 15 5 l80 (.split 15 6 l322 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d740 : Cert := (.split 4 0 l9 (.split 4 1 l568 (.split 4 2 l10 (.split 4 3 d729 (.split 4 7 (.leaf [0,2,3,5,6] [7,8,10,12,1,4] 2 0) (.split 4 8 (.leaf [0,2,3,5,6] [7,8,10,12,1,4] 2 1) (.split 4 9 l11 (.split 4 10 l573 (.split 4 11 l12 (.split 4 12 l569 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d765 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,1,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,1,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,1,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,10,12,1,6] 2 0) (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,1,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,1,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,1,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,1,6] 0 0) (.split 5 12 l331 (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,1,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14,15] [7,8,10,12,1,6] 0 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,1,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,12,1,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d774 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,6,8,10,12] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,6,8,10,12] [7,9,11,13,15,4,5] 1 0) (.split 15 5 l80 (.split 15 6 d765 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d784 : Cert := (.split 4 0 l9 (.split 4 1 l568 (.split 4 2 l10 (.split 4 3 (.leaf [0,2,3,4] [7,8,10,12,1,6] 2 0) (.split 4 7 d774 (.split 4 8 (.leaf [0,2,3,4,8] [7,9,10,12,1,6] 2 0) (.split 4 9 l11 (.split 4 10 l573 (.split 4 11 l12 (.split 4 12 l569 (.split 4 13 l13 (.split 4 14 l132 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d795 : Cert := (.split 1 0 (.leaf [0,1] [7,8,10,3,5] 0 0) (.split 1 4 d740 (.split 1 5 l356 (.split 1 6 d784 (.split 1 7 l357 (.split 1 8 l358 (.split 1 9 l359 (.split 1 10 l360 (.split 1 11 l361 (.split 1 12 l362 (.split 1 13 l363 (.split 1 14 l364 (.split 1 15 l365 (.split 1 16 l366 (.dead 1)))))))))))))))
noncomputable def d806 : Cert := (.split 8 0 l29 (.split 8 1 (.leaf [0,1,2,4,6,8] [7,9,10,3,5] 1 0) (.split 8 2 l30 (.split 8 3 d795 (.split 8 4 l31 (.split 8 5 l367 (.split 8 6 l32 (.split 8 7 l368 (.split 8 11 l33 (.split 8 12 (.leaf [0,1,2,4,6,8,12] [7,9,10,3,5] 1 0) (.split 8 13 l34 (.split 8 14 l133 (.split 8 15 l35 (.split 8 16 l127 (.dead 8)))))))))))))))
noncomputable def d817 : Cert := (.split 10 0 l43 (.split 10 1 d650 (.split 10 2 l44 (.split 10 3 d806 (.split 10 4 l45 (.split 10 5 l370 (.split 10 6 l46 (.split 10 7 l371 (.split 10 8 l47 (.split 10 9 l372 (.split 10 13 l48 (.split 10 14 l134 (.split 10 15 l49 (.split 10 16 l128 (.dead 10)))))))))))))))
noncomputable def d858 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,14,1,4,6] 0 0) (.split 5 1 l237 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,14,1,4,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,14,1,4,6] 2 0) (.split 5 4 l522 (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,14,1,4,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,14,1,4,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,14,1,4,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,14,1,4,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12] [7,9,11,13,14,1,4,6] 2 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,14,1,4,6] 0 0) (.split 5 14 l243 (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,14,1,4,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,12,14,1,4,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d868 : Cert := (.split 3 0 (.leaf [0,2,3] [7,8,10,12,14,1,4,5] 0 0) (.split 3 1 l226 (.split 3 2 (.leaf [0,2,3] [7,8,10,12,14,1,4,5] 1 0) (.split 3 6 (.leaf [0,2,3,6] [7,8,10,12,14,1,4,5] 2 0) (.split 3 7 d858 (.split 3 8 (.leaf [0,2,3,8] [7,9,10,12,14,1,4,5] 2 0) (.split 3 9 (.leaf [0,2,3,9,11,13,15] [7,8,10,12,14,1,4,5] 0 0) (.split 3 10 (.leaf [0,2,3,10] [7,9,11,12,14,1,4,5] 2 0) (.split 3 11 (.leaf [0,2,3,11,13,15] [7,8,10,12,14,1,4,5] 0 0) (.split 3 12 (.leaf [0,2,3,12] [7,9,11,13,14,1,4,5] 2 0) (.split 3 13 (.leaf [0,2,3,13,15] [7,8,10,12,14,1,4,5] 0 0) (.split 3 14 l232 (.split 3 15 (.leaf [0,2,3,15] [7,8,10,12,14,1,4,5] 0 0) (.split 3 16 (.leaf [0,2,3,16] [7,8,10,12,14,1,4,5] 0 0) (.dead 3)))))))))))))))
noncomputable def d878 : Cert := (.split 0 3 (.leaf [0,3,4] [7,8,10,12,14,1,2] 1 0) (.split 0 4 (.leaf [0,4,3] [7,8,10,12,14,1,2] 1 0) (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d868 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l481 (.split 0 11 l1 (.split 0 12 l564 (.split 0 13 l2 (.split 0 14 l650 (.split 0 15 l3 (.split 0 16 l124 (.dead 0)))))))))))))))
noncomputable def d888 : Cert := (.split 2 0 l4 (.split 2 1 (.leaf [0,1,2] [7,8,10,12,3,5] 1 0) (.split 2 5 (.leaf [0,1,2,5,6,8,10,12,14] [7,9,11,13,15,4,3] 1 5) (.split 2 6 (.leaf [0,1,2,6,8,10,12,14] [7,9,11,13,15,4,3] 1 5) (.split 2 7 d878 (.split 2 8 (.leaf [0,1,2,8,10,12,14] [7,9,11,13,15,4,3] 1 5) (.split 2 9 l5 (.split 2 10 (.leaf [0,1,2,10,12,14] [7,8,3,5] 1 0) (.split 2 11 l6 (.split 2 12 (.leaf [0,1,2,12,14] [7,8,10,3,5] 1 0) (.split 2 13 l7 (.split 2 14 (.leaf [0,1,2,14] [7,8,10,12,3,5] 1 0) (.split 2 15 l8 (.split 2 16 l125 (.dead 2)))))))))))))))
noncomputable def d899 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,4,6,8,10,12,14] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 d888 (.split 15 5 l80 (.split 15 6 l322 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d910 : Cert := (.split 4 0 l9 (.split 4 1 l654 (.split 4 2 l10 (.split 4 3 d899 (.split 4 7 (.leaf [0,2,3,5,6] [7,8,10,12,14,1,4] 2 0) (.split 4 8 (.leaf [0,2,3,5,6] [7,8,10,12,14,1,4] 2 1) (.split 4 9 l11 (.split 4 10 l664 (.split 4 11 l12 (.split 4 12 l661 (.split 4 13 l13 (.split 4 14 l655 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d935 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,14,1,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,14,1,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,14,1,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,10,12,14,1,6] 2 0) (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,14,1,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,14,1,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,14,1,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,14,1,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12] [7,9,11,13,14,1,6] 2 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,14,1,6] 0 0) (.split 5 14 l332 (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,14,1,6] 0 0) (.split 5 16 (.leaf [0,2,3,5,16] [7,8,10,12,14,1,6] 0 0) (.dead 5)))))))))))))))
noncomputable def d944 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,6,8,10,12,14] [7,9,11,13,15,2,3,5] 1 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,6,8,10,12,14] [7,9,11,13,15,4,5] 1 0) (.split 15 5 l80 (.split 15 6 d935 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d954 : Cert := (.split 4 0 l9 (.split 4 1 l654 (.split 4 2 l10 (.split 4 3 (.leaf [0,2,3,4] [7,8,10,12,14,1,6] 2 0) (.split 4 7 d944 (.split 4 8 (.leaf [0,2,3,4,8] [7,9,10,12,14,1,6] 2 0) (.split 4 9 l11 (.split 4 10 l664 (.split 4 11 l12 (.split 4 12 l661 (.split 4 13 l13 (.split 4 14 l655 (.split 4 15 l14 (.split 4 16 l126 (.dead 4)))))))))))))))
noncomputable def d965 : Cert := (.split 1 0 (.leaf [0,1] [7,8,10,12,3,5] 0 0) (.split 1 4 d910 (.split 1 5 l356 (.split 1 6 d954 (.split 1 7 l357 (.split 1 8 l358 (.split 1 9 l359 (.split 1 10 l360 (.split 1 11 l361 (.split 1 12 l362 (.split 1 13 l363 (.split 1 14 l364 (.split 1 15 l365 (.split 1 16 l366 (.dead 1)))))))))))))))
noncomputable def d976 : Cert := (.split 8 0 l29 (.split 8 1 (.leaf [0,1,2,4,6,8] [7,9,10,12,3,5] 1 0) (.split 8 2 l30 (.split 8 3 d965 (.split 8 4 l31 (.split 8 5 l367 (.split 8 6 l32 (.split 8 7 l368 (.split 8 11 l33 (.split 8 12 (.leaf [0,1,2,4,6,8,12,14] [7,9,10,3,5] 1 0) (.split 8 13 l34 (.split 8 14 (.leaf [0,1,2,4,6,8,14] [7,9,10,12,3,5] 1 0) (.split 8 15 l35 (.split 8 16 l127 (.dead 8)))))))))))))))
noncomputable def d987 : Cert := (.split 10 0 l43 (.split 10 1 (.leaf [0,1,2,4,6,8,10] [7,9,11,12,3,5] 1 0) (.split 10 2 l44 (.split 10 3 d976 (.split 10 4 l45 (.split 10 5 l370 (.split 10 6 l46 (.split 10 7 l371 (.split 10 8 l47 (.split 10 9 l372 (.split 10 13 l48 (.split 10 14 (.leaf [0,1,2,4,6,8,10,14] [7,9,11,12,3,5] 1 0) (.split 10 15 l49 (.split 10 16 l128 (.dead 10)))))))))))))))
noncomputable def d998 : Cert := (.split 12 0 l57 (.split 12 1 d817 (.split 12 2 l58 (.split 12 3 d987 (.split 12 4 l59 (.split 12 5 l375 (.split 12 6 l60 (.split 12 7 l376 (.split 12 8 l61 (.split 12 9 l377 (.split 12 10 l62 (.split 12 11 l378 (.split 12 15 l63 (.split 12 16 l129 (.dead 12)))))))))))))))
noncomputable def d1042 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,4,6] 0 0) (.split 5 1 l237 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,4,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,4,6] 2 0) (.split 5 4 l522 (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,14,16,1,4,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,14,16,1,4,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,14,16,1,4,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,14,16,1,4,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12] [7,9,11,13,14,16,1,4,6] 2 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,14,16,1,4,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14] [7,9,11,13,15,16,1,4,6] 2 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,14,16,1,4,6] 0 0) (.split 5 16 l244 (.dead 5)))))))))))))))
noncomputable def d1052 : Cert := (.split 3 0 (.leaf [0,2,3] [7,8,10,12,14,16,1,4,5] 0 0) (.split 3 1 l226 (.split 3 2 l763 (.split 3 6 (.leaf [0,2,3,6] [7,8,10,12,14,16,1,4,5] 2 0) (.split 3 7 d1042 (.split 3 8 (.leaf [0,2,3,8] [7,9,10,12,14,16,1,4,5] 2 0) (.split 3 9 (.leaf [0,2,3,9,11,13,15] [7,8,10,12,14,16,1,4,5] 0 0) (.split 3 10 (.leaf [0,2,3,10] [7,9,11,12,14,16,1,4,5] 2 0) (.split 3 11 (.leaf [0,2,3,11,13,15] [7,8,10,12,14,16,1,4,5] 0 0) (.split 3 12 (.leaf [0,2,3,12] [7,9,11,13,14,16,1,4,5] 2 0) (.split 3 13 (.leaf [0,2,3,13,15] [7,8,10,12,14,16,1,4,5] 0 0) (.split 3 14 (.leaf [0,2,3,14] [7,9,11,13,15,16,1,4,5] 2 0) (.split 3 15 (.leaf [0,2,3,15] [7,8,10,12,14,16,1,4,5] 0 0) (.split 3 16 l233 (.dead 3)))))))))))))))
noncomputable def d1062 : Cert := (.split 0 3 (.leaf [0,3,4] [7,8,10,12,14,16,1,2] 1 0) (.split 0 4 (.leaf [0,4,3] [7,8,10,12,14,16,1,2] 1 0) (.split 0 5 l285 (.split 0 6 l213 (.split 0 7 d1052 (.split 0 8 l214 (.split 0 9 l0 (.split 0 10 l481 (.split 0 11 l1 (.split 0 12 l564 (.split 0 13 l2 (.split 0 14 l650 (.split 0 15 l3 (.split 0 16 (.leaf [0,16] [7,8,10,12,14,3,5] 0 0) (.dead 0)))))))))))))))
noncomputable def d1072 : Cert := (.split 2 0 l4 (.split 2 1 (.leaf [0,1,2] [7,8,10,12,14,3,5] 1 0) (.split 2 5 (.leaf [0,2,5,6,8,10,12,14,16] [7,9,11,13,15,4,3] 0 5) (.split 2 6 (.leaf [0,2,6,8,10,12,14,16] [7,9,11,13,15,4,3] 0 5) (.split 2 7 d1062 (.split 2 8 (.leaf [0,2,8,10,12,14,16] [7,9,11,13,15,4,3] 0 5) (.split 2 9 l5 (.split 2 10 (.leaf [0,2,10,11,13,15] [7,8,3,5] 0 0) (.split 2 11 l6 (.split 2 12 (.leaf [0,2,12,13,15] [7,8,10,3,5] 0 0) (.split 2 13 l7 (.split 2 14 (.leaf [0,2,14,15] [7,8,10,12,3,5] 0 0) (.split 2 15 l8 (.split 2 16 (.leaf [0,2,16] [7,8,10,12,14,3,5] 0 0) (.dead 2)))))))))))))))
noncomputable def d1083 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,4,6,8,10,12,14,16] [7,9,11,13,15,2,3,5] 0 0) (.split 15 3 l79 (.split 15 4 d1072 (.split 15 5 l80 (.split 15 6 l322 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d1094 : Cert := (.split 4 0 l9 (.split 4 1 l745 (.split 4 2 l10 (.split 4 3 d1083 (.split 4 7 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1,4] 2 0) (.split 4 8 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1,4] 2 1) (.split 4 9 l11 (.split 4 10 l761 (.split 4 11 l12 (.split 4 12 l758 (.split 4 13 l13 (.split 4 14 l754 (.split 4 15 l14 (.split 4 16 l746 (.dead 4)))))))))))))))
noncomputable def d1119 : Cert := (.split 5 0 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,6] 1 0) (.split 5 3 (.leaf [0,2,3,5] [7,8,10,12,14,16,1,6] 2 0) (.split 5 4 (.leaf [0,2,4,5] [7,8,10,12,14,16,1,6] 2 0) (.split 5 8 (.leaf [0,2,3,5,8] [7,9,10,12,14,16,1,6] 2 0) (.split 5 9 (.leaf [0,2,3,5,9,11,13,15] [7,8,10,12,14,16,1,6] 0 0) (.split 5 10 (.leaf [0,2,3,5,10] [7,9,11,12,14,16,1,6] 2 0) (.split 5 11 (.leaf [0,2,3,5,11,13,15] [7,8,10,12,14,16,1,6] 0 0) (.split 5 12 (.leaf [0,2,3,5,12] [7,9,11,13,14,16,1,6] 2 0) (.split 5 13 (.leaf [0,2,3,5,13,15] [7,8,10,12,14,16,1,6] 0 0) (.split 5 14 (.leaf [0,2,3,5,14] [7,9,11,13,15,16,1,6] 2 0) (.split 5 15 (.leaf [0,2,3,5,15] [7,8,10,12,14,16,1,6] 0 0) (.split 5 16 l333 (.dead 5)))))))))))))))
noncomputable def d1128 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,6,8,10,12,14,16] [7,9,11,13,15,2,3,5] 0 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,6,8,10,12,14,16] [7,9,11,13,15,4,5] 0 0) (.split 15 5 l80 (.split 15 6 d1119 (.split 15 7 l81 (.split 15 8 l387 (.split 15 9 l82 (.split 15 10 l388 (.split 15 11 l83 (.split 15 12 l389 (.split 15 13 l84 (.split 15 14 l390 (.dead 15)))))))))))))))
noncomputable def d1138 : Cert := (.split 4 0 l9 (.split 4 1 l745 (.split 4 2 l10 (.split 4 3 (.leaf [0,2,3,4] [7,8,10,12,14,16,1,6] 2 0) (.split 4 7 d1128 (.split 4 8 (.leaf [0,2,3,4,8] [7,9,10,12,14,16,1,6] 2 0) (.split 4 9 l11 (.split 4 10 l761 (.split 4 11 l12 (.split 4 12 l758 (.split 4 13 l13 (.split 4 14 l754 (.split 4 15 l14 (.split 4 16 l746 (.dead 4)))))))))))))))
noncomputable def d1149 : Cert := (.split 1 0 (.leaf [0,1] [7,8,10,12,14,3,5] 0 0) (.split 1 4 d1094 (.split 1 5 l356 (.split 1 6 d1138 (.split 1 7 l357 (.split 1 8 l358 (.split 1 9 l359 (.split 1 10 l360 (.split 1 11 l361 (.split 1 12 l362 (.split 1 13 l363 (.split 1 14 l364 (.split 1 15 l365 (.split 1 16 l366 (.dead 1)))))))))))))))
noncomputable def d1160 : Cert := (.split 8 0 l29 (.split 8 1 (.leaf [0,1,2,4,6,8] [7,9,10,12,14,3,5] 1 0) (.split 8 2 l30 (.split 8 3 d1149 (.split 8 4 l31 (.split 8 5 l367 (.split 8 6 l32 (.split 8 7 l368 (.split 8 11 l33 (.split 8 12 (.leaf [0,2,4,6,8,12,13,15] [7,9,10,3,5] 0 0) (.split 8 13 l34 (.split 8 14 (.leaf [0,2,4,6,8,14,15] [7,9,10,12,3,5] 0 0) (.split 8 15 l35 (.split 8 16 (.leaf [0,2,4,6,8,16] [7,9,10,12,14,3,5] 0 0) (.dead 8)))))))))))))))
noncomputable def d1171 : Cert := (.split 10 0 l43 (.split 10 1 (.leaf [0,1,2,4,6,8,10] [7,9,11,12,14,3,5] 1 0) (.split 10 2 l44 (.split 10 3 d1160 (.split 10 4 l45 (.split 10 5 l370 (.split 10 6 l46 (.split 10 7 l371 (.split 10 8 l47 (.split 10 9 l372 (.split 10 13 l48 (.split 10 14 (.leaf [0,2,4,6,8,10,14,15] [7,9,11,12,3,5] 0 0) (.split 10 15 l49 (.split 10 16 (.leaf [0,2,4,6,8,10,16] [7,9,11,12,14,3,5] 0 0) (.dead 10)))))))))))))))
noncomputable def d1182 : Cert := (.split 12 0 l57 (.split 12 1 (.leaf [0,1,2,4,6,8,10,12] [7,9,11,13,14,3,5] 1 0) (.split 12 2 l58 (.split 12 3 d1171 (.split 12 4 l59 (.split 12 5 l375 (.split 12 6 l60 (.split 12 7 l376 (.split 12 8 l61 (.split 12 9 l377 (.split 12 10 l62 (.split 12 11 l378 (.split 12 15 l63 (.split 12 16 (.leaf [0,2,4,6,8,10,12,16] [7,9,11,13,14,3,5] 0 0) (.dead 12)))))))))))))))
noncomputable def d1193 : Cert := (.split 14 0 l71 (.split 14 1 d998 (.split 14 2 l72 (.split 14 3 d1182 (.split 14 4 l73 (.split 14 5 (.leaf [0,1,3,4,6] [7,8,10,12,14,5] 2 0) (.split 14 6 l74 (.split 14 7 (.leaf [0,1,3,4,6] [7,8,10,12,14] 2 0) (.split 14 8 l75 (.split 14 9 (.leaf [0,1,3,4,6] [7,9,10,12,14] 2 1) (.split 14 10 l76 (.split 14 11 (.leaf [0,1,3,4,6] [7,9,11,12,14] 2 2) (.split 14 12 l77 (.split 14 13 (.leaf [0,1,3,4,6] [7,9,11,13,14] 2 3) (.dead 14)))))))))))))))
noncomputable def d1209 : Cert := (.split 15 1 l78 (.split 15 2 l156 (.split 15 3 l79 (.split 15 4 l225 (.split 15 5 l80 (.split 15 6 (.leaf [0,1,3] [7,9,11,13,15,6] 0 0) (.split 15 7 l81 (.split 15 8 l875 (.split 15 9 l82 (.split 15 10 l876 (.split 15 11 l83 (.split 15 12 l877 (.split 15 13 l84 (.split 15 14 l878 (.dead 15)))))))))))))))
noncomputable def d1225 : Cert := (.split 15 1 l78 (.split 15 2 l145 (.split 15 3 l79 (.split 15 4 l227 (.split 15 5 l80 (.split 15 6 (.leaf [0,2,3] [7,9,11,13,15,6] 1 0) (.split 15 7 l81 (.split 15 8 l875 (.split 15 9 l82 (.split 15 10 l876 (.split 15 11 l83 (.split 15 12 l877 (.split 15 13 l84 (.split 15 14 l878 (.dead 15)))))))))))))))
noncomputable def d1239 : Cert := (.split 1 0 d1225 (.split 1 4 l763 (.split 1 5 (.leaf [0,2,3] [7,8,10,12,14,16,1,5] 1 0) (.split 1 6 (.leaf [0,2,3] [7,8,10,12,14,16,1,6] 1 0) (.split 1 7 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 0) (.split 1 8 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 1) (.split 1 9 (.leaf [0,2,3,5,6] [7,9,10,12,14,16,1] 3 1) (.split 1 10 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 2) (.split 1 11 (.leaf [0,2,3,5,6] [7,9,11,12,14,16,1] 3 2) (.split 1 12 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 3) (.split 1 13 (.leaf [0,2,3,5,6] [7,9,11,13,14,16,1] 3 3) (.split 1 14 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 4) (.split 1 15 (.leaf [0,2,3,5,6] [7,9,11,13,15,16,1] 3 4) (.split 1 16 (.leaf [0,2,3,5,6] [7,8,10,12,14,16,1] 3 5) (.dead 1)))))))))))))))
noncomputable def d1259 : Cert := (.split 5 0 (.leaf [0,2,4,5] [7,8,10,12,14,16,1,3,6] 0 0) (.split 5 1 l325 (.split 5 2 (.leaf [0,2,4,5] [7,8,10,12,14,16,1,3,6] 1 0) (.split 5 3 l327 (.split 5 4 (.leaf [0,2,4,5] [7,8,10,12,14,16,1,3,6] 2 0) (.split 5 8 (.leaf [0,1,3,5,8,10,12,14,16] [7,9,11,13,15,6] 0 0) (.split 5 9 (.leaf [0,2,4,5,9,11,13,15] [7,8,10,12,14,16,1,3,6] 0 0) (.split 5 10 (.leaf [0,1,3,5,10,12,14,16] [7,9,11,13,15,6] 0 0) (.split 5 11 (.leaf [0,2,4,5,11,13,15] [7,8,10,12,14,16,1,3,6] 0 0) (.split 5 12 (.leaf [0,1,3,5,12,14,16] [7,9,11,13,15,6] 0 0) (.split 5 13 (.leaf [0,2,4,5,13,15] [7,8,10,12,14,16,1,3,6] 0 0) (.split 5 14 (.leaf [0,1,3,5,14,16] [7,9,11,13,15,6] 0 0) (.split 5 15 (.leaf [0,2,4,5,15] [7,8,10,12,14,16,1,3,6] 0 0) (.split 5 16 l333 (.dead 5)))))))))))))))
noncomputable def d1268 : Cert := (.split 15 1 l78 (.split 15 2 (.leaf [0,1,3,6,8,10,12,14,16] [7,9,11,13,15,2,4,5] 0 0) (.split 15 3 l79 (.split 15 4 (.leaf [0,1,3,6,8,10,12,14,16] [7,9,11,13,15,4,5] 0 0) (.split 15 5 l80 (.split 15 6 d1259 (.split 15 7 l81 (.split 15 8 l875 (.split 15 9 l82 (.split 15 10 l876 (.split 15 11 l83 (.split 15 12 l877 (.split 15 13 l84 (.split 15 14 l878 (.dead 15)))))))))))))))
noncomputable def d1279 : Cert := (.split 3 0 d1209 (.split 3 1 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 6) (.split 3 2 d1239 (.split 3 6 d1268 (.split 3 7 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 0) (.split 3 8 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 1) (.split 3 9 (.leaf [0,2,4,5,6] [7,9,10,12,14,16,1,3] 3 1) (.split 3 10 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 2) (.split 3 11 (.leaf [0,2,4,5,6] [7,9,11,12,14,16,1,3] 3 2) (.split 3 12 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 3) (.split 3 13 (.leaf [0,2,4,5,6] [7,9,11,13,14,16,1,3] 3 3) (.split 3 14 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 4) (.split 3 15 (.leaf [0,2,4,5,6] [7,9,11,13,15,16,1,3] 3 4) (.split 3 16 (.leaf [0,2,4,5,6] [7,8,10,12,14,16,1,3] 3 5) (.dead 3)))))))))))))))
noncomputable def d1295 : Cert := (.split 8 0 l29 (.split 8 1 (.leaf [0,2,4,6,10,11,13,15] [7,8,1,3,5] 0 0) (.split 8 2 l30 (.split 8 3 (.leaf [0,2,4,6,10,11,13,15] [7,8,3,5] 0 0) (.split 8 4 l31 (.split 8 5 (.leaf [0,2,4,6,10,11,13,15] [7,8,5] 0 0) (.split 8 6 l32 (.split 8 7 (.leaf [0,2,4,6,10,11,13,15] [7,8] 0 0) (.split 8 11 l33 (.split 8 12 (.leaf [0,2,4,6,10,11,13,15] [7,8,12,14,16,1,3,5] 0 0) (.split 8 13 l34 (.split 8 14 (.leaf [0,2,4,6,10,11,13,15] [7,8,14,16,1,3,5] 0 0) (.split 8 15 l35 (.split 8 16 (.leaf [0,2,4,6,10,11,13,15] [7,8,16,1,3,5] 0 0) (.dead 8)))))))))))))))
noncomputable def d1311 : Cert := (.split 10 0 l43 (.split 10 1 (.leaf [0,2,4,6,12,13,15] [7,8,10,1,3,5] 0 0) (.split 10 2 l44 (.split 10 3 (.leaf [0,2,4,6,12,13,15] [7,8,10,3,5] 0 0) (.split 10 4 l45 (.split 10 5 (.leaf [0,2,4,6,12,13,15] [7,8,10,5] 0 0) (.split 10 6 l46 (.split 10 7 (.leaf [0,2,4,6,12,13,15] [7,8,10] 0 0) (.split 10 8 l47 (.split 10 9 (.leaf [0,2,4,6,12,13,15] [7,9,10] 0 1) (.split 10 13 l48 (.split 10 14 (.leaf [0,2,4,6,12,13,15] [7,8,10,14,16,1,3,5] 0 0) (.split 10 15 l49 (.split 10 16 (.leaf [0,2,4,6,12,13,15] [7,8,10,16,1,3,5] 0 0) (.dead 10)))))))))))))))
noncomputable def d1327 : Cert := (.split 12 0 l57 (.split 12 1 (.leaf [0,2,4,6,14,15] [7,8,10,12,1,3,5] 0 0) (.split 12 2 l58 (.split 12 3 (.leaf [0,2,4,6,14,15] [7,8,10,12,3,5] 0 0) (.split 12 4 l59 (.split 12 5 (.leaf [0,2,4,6,14,15] [7,8,10,12,5] 0 0) (.split 12 6 l60 (.split 12 7 (.leaf [0,2,4,6,14,15] [7,8,10,12] 0 0) (.split 12 8 l61 (.split 12 9 (.leaf [0,2,4,6,14,15] [7,9,10,12] 0 1) (.split 12 10 l62 (.split 12 11 (.leaf [0,2,4,6,14,15] [7,9,11,12] 0 2) (.split 12 15 l63 (.split 12 16 (.leaf [0,2,4,6,14,15] [7,8,10,12,16,1,3,5] 0 0) (.dead 12)))))))))))))))
noncomputable def d1343 : Cert := (.split 14 0 l71 (.split 14 1 (.leaf [0,2,4,6,16] [7,8,10,12,14,1,3,5] 0 0) (.split 14 2 l72 (.split 14 3 (.leaf [0,2,4,6,16] [7,8,10,12,14,3,5] 0 0) (.split 14 4 l73 (.split 14 5 (.leaf [0,2,4,6,16] [7,8,10,12,14,5] 0 0) (.split 14 6 l74 (.split 14 7 (.leaf [0,2,4,6,16] [7,8,10,12,14] 0 0) (.split 14 8 l75 (.split 14 9 (.leaf [0,2,4,6,16] [7,9,10,12,14] 0 1) (.split 14 10 l76 (.split 14 11 (.leaf [0,2,4,6,16] [7,9,11,12,14] 0 2) (.split 14 12 l77 (.split 14 13 (.leaf [0,2,4,6,16] [7,9,11,13,14] 0 3) (.dead 14)))))))))))))))
noncomputable def d1344 : Cert := (.split 6 0 (.leaf [0,2,4,6] [7,8,10,12,14,16,1,3,5] 0 0) (.split 6 1 d351 (.split 6 2 (.leaf [0,2,4,6] [7,8,10,12,14,16,1,3,5] 1 0) (.split 6 3 d1193 (.split 6 4 (.leaf [0,2,4,6] [7,8,10,12,14,16,1,3,5] 2 0) (.split 6 5 d1279 (.split 6 9 (.leaf [0,2,4,6,9,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0) (.split 6 10 d1295 (.split 6 11 (.leaf [0,2,4,6,11,13,15] [7,8,10,12,14,16,1,3,5] 0 0) (.split 6 12 d1311 (.split 6 13 (.leaf [0,2,4,6,13,15] [7,8,10,12,14,16,1,3,5] 0 0) (.split 6 14 d1327 (.split 6 15 (.leaf [0,2,4,6,15] [7,8,10,12,14,16,1,3,5] 0 0) (.split 6 16 d1343 (.dead 6)))))))))))))))
noncomputable def cert : Cert := d1344

set_option maxRecDepth 100000 in
theorem ok : chkTop 17 NN 0 7 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30747_aux

theorem PEqualNP.Outside.L_lib_30747 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [0, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30747_aux.sound 17 PEqualNP.Outside.L_lib_30747_aux.NN 0 7 PEqualNP.Outside.L_lib_30747_aux.arcs PEqualNP.Outside.L_lib_30747_aux.cert (by decide) PEqualNP.Outside.L_lib_30747_aux.ok
