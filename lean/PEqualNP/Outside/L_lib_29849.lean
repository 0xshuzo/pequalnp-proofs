import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29849_aux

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

def NN : List (List ℕ) := [[1, 4], [2, 3], [3, 10], [6, 7], [1, 9], [1, 2], [7, 8], [8, 12], [0, 1], [2, 5], [3, 11], [3, 6], [0, 8]]

def arcs : List ℕ := [1,4,34,35,67,74,102,103,129,137,161,162,199,200,232,236,256,257,290,293,323,331,355,358,384,392]

noncomputable def l0 : Cert := (.leaf [4,9,2,3,6,8,0] [5,1] 0 0)
noncomputable def l1 : Cert := (.leaf [4,9,2,3,7,12,0] [5,1,6,8] 0 1)
noncomputable def l2 : Cert := (.leaf [4,9,2,3,7,12,0] [5,1,8] 0 1)
noncomputable def l3 : Cert := (.leaf [4,9,2,3,7,12,0] [5,1,10,11,6,8] 0 1)
noncomputable def l4 : Cert := (.leaf [4,9,2,3,7,12,0] [5,1,11,6,8] 0 1)
noncomputable def l5 : Cert := (.leaf [4,9,2,0] [5,1,3,6,8] 0 1)
noncomputable def l6 : Cert := (.leaf [4,9,2] [5,1,3,6,8] 0 1)
noncomputable def l7 : Cert := (.leaf [4,1,3,6,8] [5,2] 1 0)
noncomputable def l8 : Cert := (.leaf [4,9,2,7,12,0] [5,1,3,6,8] 0 1)
noncomputable def l9 : Cert := (.leaf [4,9,2] [5,1,3,6,8] 1 1)
noncomputable def l10 : Cert := (.leaf [4,9,2,12,0] [5,1,3,6,8] 0 1)
noncomputable def l11 : Cert := (.leaf [4,9,2,10,11,6,8,0] [5,1,3] 0 1)
noncomputable def l12 : Cert := (.leaf [4,9,2,10,11,6,8,0] [5,1,3] 0 0)
noncomputable def l13 : Cert := (.leaf [4,9,2,10,11,6,7,12,0] [5,1,3,8] 0 1)
noncomputable def l14 : Cert := (.leaf [4,0] [5,1,3,6,8] 0 1)
noncomputable def l15 : Cert := (.leaf [4,3,7,12,0] [5,1,2,10,11,6,8] 0 1)
noncomputable def l16 : Cert := (.leaf [4,7,12,0] [5,1,3,6,8] 0 1)
noncomputable def l17 : Cert := (.leaf [4,12,0] [5,1,3,6,8] 0 1)
noncomputable def l27 : Cert := (.leaf [4,9,2,10,11,6,8,0] [5,1,3,7] 0 1)
noncomputable def l28 : Cert := (.leaf [4,9,2,10,11,6,8,0] [5,1,3,7] 0 2)
noncomputable def l29 : Cert := (.leaf [4,9,2,10,11,6,8,0] [5,1,3,7] 0 0)
noncomputable def l30 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8] 1 1)
noncomputable def l31 : Cert := (.leaf [4,9,2,10,11,6,8] [5,1,3,7,12,0] 0 1)
noncomputable def l32 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8] 1 0)
noncomputable def l33 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8] 1 4)
noncomputable def l34 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8,9] 1 1)
noncomputable def l35 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8] 1 2)
noncomputable def l36 : Cert := (.leaf [4,1,3,7,12,0] [5,2,10,11,6,8] 1 3)
noncomputable def l37 : Cert := (.leaf [4,9,0] [5,1,3,6,8] 0 1)
noncomputable def l38 : Cert := (.leaf [4,9,3,7,12,0] [5,1,2,10,11,6,8] 0 1)
noncomputable def l39 : Cert := (.leaf [4,9] [5,1,3,6,8] 0 1)
noncomputable def l40 : Cert := (.leaf [4,9,7,12,0] [5,1,3,6,8] 0 1)
noncomputable def l41 : Cert := (.leaf [4,9,12,0] [5,1,3,6,8] 0 1)
noncomputable def l49 : Cert := (.leaf [4,9,2,10,11,0] [5,1,3,6,8] 0 1)
noncomputable def l50 : Cert := (.leaf [4,1,3,6,8] [5,2,10,11] 1 1)
noncomputable def l51 : Cert := (.leaf [4,9,2,10,11] [5,1,3,6,8] 0 1)
noncomputable def l52 : Cert := (.leaf [4,1,3,6,8] [5,2,10,11] 1 0)
noncomputable def l53 : Cert := (.leaf [4,9,2,10,11,7,12,0] [5,1,3,6,8] 0 1)
noncomputable def l54 : Cert := (.leaf [4,1,3,6,8] [5,2,10,11,9] 1 1)
noncomputable def l55 : Cert := (.leaf [4,1,3,6,8] [5,2,10,11] 1 2)
noncomputable def l56 : Cert := (.leaf [4,9,2,10,11,12,0] [5,1,3,6,8] 0 1)
noncomputable def l61 : Cert := (.leaf [4,9,2,8,0] [5,1,3,6] 0 1)
noncomputable def l62 : Cert := (.leaf [4,8,0] [5,1,3,6] 0 1)
noncomputable def l63 : Cert := (.leaf [4,9,8,0] [5,1,3,6] 0 1)
noncomputable def l66 : Cert := (.leaf [4,6,8,0] [5,1,2,10,11] 0 1)
noncomputable def l67 : Cert := (.leaf [4,9,6,8,0] [5,1,2,10,11] 0 1)
noncomputable def l68 : Cert := (.leaf [4,11,6,8,0] [5,1,2,10] 0 1)
noncomputable def l70 : Cert := (.leaf [4,10,3,6,8,0] [5,1,2] 0 1)
noncomputable def l71 : Cert := (.leaf [4,2,3,6,8,0] [5,1,9] 0 1)
noncomputable def l72 : Cert := (.leaf [4,2,10,11,6,8,0] [5,1,3,9] 0 1)
noncomputable def l75 : Cert := (.leaf [4,1,0] [5,2,3,6,8] 1 2)
noncomputable def l76 : Cert := (.leaf [4,1] [5,2,3,6,8] 0 2)
noncomputable def l77 : Cert := (.leaf [4,1,7,12,0] [5,2,3,6,8] 1 2)
noncomputable def l78 : Cert := (.leaf [4,1,12,0] [5,2,3,6,8] 1 2)
noncomputable def l86 : Cert := (.leaf [4,1,0] [5,2,3,7,8] 1 3)
noncomputable def l87 : Cert := (.leaf [4,1] [5,2,3,7,8] 0 3)
noncomputable def l88 : Cert := (.leaf [4,1,12,0] [5,2,3,7,8] 1 3)
noncomputable def l89 : Cert := (.leaf [4,1,3,0] [5,2,10,11,6,7,8] 1 5)
noncomputable def l90 : Cert := (.leaf [4,1,3] [5,2,10,11,6,7,8] 0 5)
noncomputable def l91 : Cert := (.leaf [4,1,3,12,0] [5,2,10,11,6,7,8] 1 5)
noncomputable def l99 : Cert := (.leaf [4,2,3] [5,1,7,8] 1 1)
noncomputable def l100 : Cert := (.leaf [4,1,7,8] [5,2,3,10] 1 2)
noncomputable def l101 : Cert := (.leaf [4,1,7,8] [5,2,3,11] 1 2)
noncomputable def l106 : Cert := (.leaf [4,1,0] [5,2,3,6,8,12] 1 4)
noncomputable def l107 : Cert := (.leaf [4,1] [5,2,3,6,8,12] 0 4)
noncomputable def l108 : Cert := (.leaf [4,1,3,0] [5,2,10,11,6,8,12] 1 5)
noncomputable def l109 : Cert := (.leaf [4,1,3] [5,2,10,11,6,8,12] 0 5)
noncomputable def l117 : Cert := (.leaf [4,1,3,7,0] [5,2,10,11,6,8,12] 1 5)
noncomputable def l118 : Cert := (.leaf [4,1,3,7] [5,2,10,11,6,8,12] 0 5)
noncomputable def l123 : Cert := (.leaf [4,1,12,0] [5,2,3,7] 1 1)
noncomputable def l124 : Cert := (.leaf [4,1,12,0] [5,2,3,6,7] 1 3)
noncomputable def l125 : Cert := (.leaf [4,1,12,0] [5,2,3,7,10] 1 2)
noncomputable def l126 : Cert := (.leaf [4,1,12,0] [5,2,3,7,11] 1 2)
noncomputable def l130 : Cert := (.leaf [4,1,9] [5,2,3,6,8] 1 2)
noncomputable def l131 : Cert := (.leaf [4,1,9] [5,2,3,7,8] 1 3)
noncomputable def l132 : Cert := (.leaf [4,1,3,9] [5,2,10,11,6,7,8] 1 5)
noncomputable def l133 : Cert := (.leaf [4,1,7,8] [5,2,3] 1 1)
noncomputable def l138 : Cert := (.leaf [4,1,9] [5,2,3,6,8,12] 1 4)
noncomputable def l139 : Cert := (.leaf [4,1,3,9] [5,2,10,11,6,8,12] 1 5)
noncomputable def l140 : Cert := (.leaf [4,1,3,7,9] [5,2,10,11,6,8,12] 1 5)
noncomputable def l141 : Cert := (.leaf [4,9,2,3,12,0] [5,1,7,8] 0 1)
noncomputable def l146 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,10] 0 1)
noncomputable def l147 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,11] 0 1)
noncomputable def l148 : Cert := (.leaf [4,10,3,7,8,0] [5,1,2,6] 0 1)
noncomputable def l149 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,7,10] 0 1)
noncomputable def l150 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,7,11] 0 1)
noncomputable def l174 : Cert := (.leaf [4,9,2,11,6,8,0] [5,1,3,10] 0 1)
noncomputable def l175 : Cert := (.leaf [4,10,3,6,8,0] [5,1,2,11] 0 1)
noncomputable def l176 : Cert := (.leaf [4,9,2,11,6,8,0] [5,1,3,7,10] 0 1)
noncomputable def l196 : Cert := (.leaf [4,9,10,3,6,8,0] [5,1,2] 0 1)
noncomputable def l197 : Cert := (.leaf [4,9,10,3,7,8,0] [5,1,2,6] 0 1)
noncomputable def l198 : Cert := (.leaf [4,9,10,3,6,8,0] [5,1,2,11] 0 1)
noncomputable def l202 : Cert := (.leaf [4,9,2,10,6,8,0] [5,1,3,11] 0 1)
noncomputable def l203 : Cert := (.leaf [4,11,3,7,8,0] [5,1,2,10,6] 0 1)
noncomputable def l204 : Cert := (.leaf [4,9,2,10,6,8,0] [5,1,3,7,11] 0 1)
noncomputable def l213 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,10] 0 2)
noncomputable def l214 : Cert := (.leaf [4,9,2,6,8,0] [5,1,3,7,10] 0 2)
noncomputable def l219 : Cert := (.leaf [4,9,2,11,6,8,0] [5,1,3,10] 0 2)
noncomputable def l220 : Cert := (.leaf [4,9,2,11,6,8,0] [5,1,3,7,10] 0 2)
noncomputable def d17 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l71 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d35 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l99 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l72 (.split 3 10 l100 (.split 3 11 l101 (.split 3 12 l91 (.dead 3)))))))))))
noncomputable def d41 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d35 (.split 1 8 l2 (.split 1 9 l71 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d59 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l99 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l72 (.split 3 10 l100 (.split 3 11 l101 (.split 3 12 (.leaf [4,2,3,12,0] [5,1,7,8] 0 1) (.dead 3)))))))))))
noncomputable def d74 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 (.leaf [4,2,10,11,6,8,0] [5,1,3,7,9] 0 1) (.split 7 10 l125 (.split 7 11 l126 (.dead 7)))))))))))
noncomputable def d75 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d59 (.split 1 8 l2 (.split 1 9 l71 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d74 (.dead 1)))))))))))
noncomputable def d76 : Cert := (.split 8 2 l30 (.split 8 3 d17 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d41 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d75 (.dead 8)))))))))))
noncomputable def d89 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d107 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l100 (.split 3 11 l101 (.split 3 12 l91 (.dead 3)))))))))))
noncomputable def d113 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d107 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d131 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l100 (.split 3 11 l101 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d146 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l125 (.split 7 11 l126 (.dead 7)))))))))))
noncomputable def d147 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d131 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d146 (.dead 1)))))))))))
noncomputable def d148 : Cert := (.split 8 2 l30 (.split 8 3 d89 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d113 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d147 (.dead 8)))))))))))
noncomputable def d155 : Cert := (.split 4 0 l14 (.split 4 2 d76 (.split 4 3 l15 (.split 4 5 d148 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l70 (.split 4 11 l68 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d170 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d188 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l146 (.split 3 11 l147 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d194 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d188 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d212 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l146 (.split 3 11 l147 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d227 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l149 (.split 7 11 l150 (.dead 7)))))))))))
noncomputable def d228 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d212 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d227 (.dead 1)))))))))))
noncomputable def d229 : Cert := (.split 8 2 l30 (.split 8 3 d170 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d194 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d228 (.dead 8)))))))))))
noncomputable def d242 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d260 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l146 (.split 3 11 l147 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d266 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d260 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d284 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l146 (.split 3 11 l147 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d299 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l149 (.split 7 11 l150 (.dead 7)))))))))))
noncomputable def d300 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d284 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d299 (.dead 1)))))))))))
noncomputable def d301 : Cert := (.split 8 2 l30 (.split 8 3 d242 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d266 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d300 (.dead 8)))))))))))
noncomputable def d308 : Cert := (.split 4 0 l14 (.split 4 2 d229 (.split 4 3 l15 (.split 4 5 d301 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l148 (.split 4 11 l68 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d324 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d342 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l174 (.split 3 11 l101 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d348 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d342 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d366 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l174 (.split 3 11 l101 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d381 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l176 (.split 7 11 l126 (.dead 7)))))))))))
noncomputable def d382 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d366 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d381 (.dead 1)))))))))))
noncomputable def d383 : Cert := (.split 8 2 l30 (.split 8 3 d324 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d348 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d382 (.dead 8)))))))))))
noncomputable def d396 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d414 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l174 (.split 3 11 l101 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d420 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d414 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d438 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l174 (.split 3 11 l101 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d453 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l176 (.split 7 11 l126 (.dead 7)))))))))))
noncomputable def d454 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d438 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d453 (.dead 1)))))))))))
noncomputable def d455 : Cert := (.split 8 2 l30 (.split 8 3 d396 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d420 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d454 (.dead 8)))))))))))
noncomputable def d462 : Cert := (.split 4 0 l14 (.split 4 2 d383 (.split 4 3 l15 (.split 4 5 d455 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l175 (.split 4 11 l68 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d464 : Cert := (.split 2 0 l5 (.split 2 1 d155 (.split 2 4 l6 (.split 2 5 l7 (.split 2 6 d308 (.split 2 7 l8 (.split 2 8 l61 (.split 2 9 l9 (.split 2 11 d462 (.split 2 12 l10 (.dead 2)))))))))))
noncomputable def d480 : Cert := (.split 2 0 l5 (.split 2 1 l196 (.split 2 4 l6 (.split 2 5 l7 (.split 2 6 l197 (.split 2 7 l8 (.split 2 8 l61 (.split 2 9 l9 (.split 2 11 l198 (.split 2 12 l10 (.dead 2)))))))))))
noncomputable def d483 : Cert := (.split 9 0 l37 (.split 9 1 d464 (.split 9 3 l38 (.split 9 4 l39 (.split 9 6 l67 (.split 9 7 l40 (.split 9 8 l63 (.split 9 10 d480 (.split 9 11 (.leaf [4,9,11,6,8,0] [5,1,2,10] 0 1) (.split 9 12 l41 (.dead 9)))))))))))
noncomputable def d501 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d519 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l100 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d525 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d519 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d543 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l100 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d558 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l125 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d559 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d543 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d558 (.dead 1)))))))))))
noncomputable def d560 : Cert := (.split 8 2 l30 (.split 8 3 d501 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d525 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d559 (.dead 8)))))))))))
noncomputable def d573 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d591 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l100 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d597 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d591 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d615 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l100 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d630 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l125 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d631 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d615 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d630 (.dead 1)))))))))))
noncomputable def d632 : Cert := (.split 8 2 l30 (.split 8 3 d573 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d597 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d631 (.dead 8)))))))))))
noncomputable def d639 : Cert := (.split 4 0 l14 (.split 4 2 d560 (.split 4 3 l15 (.split 4 5 d632 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l70 (.split 4 11 l203 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d654 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d672 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l213 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d678 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d672 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d696 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l213 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d711 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l214 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d712 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d696 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d711 (.dead 1)))))))))))
noncomputable def d713 : Cert := (.split 8 2 l30 (.split 8 3 d654 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d678 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d712 (.dead 8)))))))))))
noncomputable def d726 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d744 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l213 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d750 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d744 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d768 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l213 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d783 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l214 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d784 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d768 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d783 (.dead 1)))))))))))
noncomputable def d785 : Cert := (.split 8 2 l30 (.split 8 3 d726 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d750 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d784 (.dead 8)))))))))))
noncomputable def d792 : Cert := (.split 4 0 l14 (.split 4 2 d713 (.split 4 3 l15 (.split 4 5 d785 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l148 (.split 4 11 l203 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d808 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d826 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l219 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d832 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d826 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d850 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l219 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d865 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l220 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d866 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d850 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d865 (.dead 1)))))))))))
noncomputable def d867 : Cert := (.split 8 2 l30 (.split 8 3 d808 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d832 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d866 (.dead 8)))))))))))
noncomputable def d880 : Cert := (.split 1 0 l75 (.split 1 4 l76 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 l77 (.split 1 8 l2 (.split 1 9 l130 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l78 (.dead 1)))))))))))
noncomputable def d898 : Cert := (.split 3 0 l89 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l90 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l132 (.split 3 10 l219 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d904 : Cert := (.split 1 0 l86 (.split 1 4 l87 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d898 (.split 1 8 l2 (.split 1 9 l131 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l88 (.dead 1)))))))))))
noncomputable def d922 : Cert := (.split 3 0 l108 (.split 3 1 l11 (.split 3 2 l133 (.split 3 4 l109 (.split 3 5 l12 (.split 3 8 l13 (.split 3 9 l139 (.split 3 10 l219 (.split 3 11 l202 (.split 3 12 l141 (.dead 3)))))))))))
noncomputable def d937 : Cert := (.split 7 0 l117 (.split 7 1 l27 (.split 7 2 l123 (.split 7 3 l28 (.split 7 4 l118 (.split 7 5 l29 (.split 7 6 l124 (.split 7 9 l140 (.split 7 10 l220 (.split 7 11 l204 (.dead 7)))))))))))
noncomputable def d938 : Cert := (.split 1 0 l106 (.split 1 4 l107 (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 d922 (.split 1 8 l2 (.split 1 9 l138 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 d937 (.dead 1)))))))))))
noncomputable def d939 : Cert := (.split 8 2 l30 (.split 8 3 d880 (.split 8 4 l31 (.split 8 5 l32 (.split 8 6 l33 (.split 8 7 d904 (.split 8 9 l34 (.split 8 10 l35 (.split 8 11 l36 (.split 8 12 d938 (.dead 8)))))))))))
noncomputable def d946 : Cert := (.split 4 0 l14 (.split 4 2 d867 (.split 4 3 l15 (.split 4 5 d939 (.split 4 6 l66 (.split 4 7 l16 (.split 4 8 l62 (.split 4 10 l175 (.split 4 11 l203 (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d948 : Cert := (.split 2 0 l5 (.split 2 1 d639 (.split 2 4 l6 (.split 2 5 l7 (.split 2 6 d792 (.split 2 7 l8 (.split 2 8 l61 (.split 2 9 l9 (.split 2 11 d946 (.split 2 12 l10 (.dead 2)))))))))))
noncomputable def d964 : Cert := (.split 2 0 l5 (.split 2 1 l196 (.split 2 4 l6 (.split 2 5 l7 (.split 2 6 l197 (.split 2 7 l8 (.split 2 8 l61 (.split 2 9 l9 (.split 2 11 l198 (.split 2 12 l10 (.dead 2)))))))))))
noncomputable def d967 : Cert := (.split 9 0 l37 (.split 9 1 d948 (.split 9 3 l38 (.split 9 4 l39 (.split 9 6 l67 (.split 9 7 l40 (.split 9 8 l63 (.split 9 10 d964 (.split 9 11 (.leaf [4,9,11,3,7,8,0] [5,1,2,10,6] 0 1) (.split 9 12 l41 (.dead 9)))))))))))
noncomputable def d972 : Cert := (.split 10 0 (.leaf [4,9,2,10,0] [5,1,3,6,8] 0 1) (.split 10 1 d483 (.split 10 2 (.leaf [4,9,2,10] [5,1,3,6,8] 2 1) (.split 10 4 (.leaf [4,9,2,10] [5,1,3,6,8] 0 1) (.split 10 5 (.leaf [4,1,3,6,8] [5,2,10] 1 0) (.split 10 6 d967 (.split 10 7 (.leaf [4,9,2,10,7,12,0] [5,1,3,6,8] 0 1) (.split 10 8 (.leaf [4,9,2,10,8,0] [5,1,3,6] 0 1) (.split 10 9 (.leaf [4,9,2,10] [5,1,3,6,8] 1 1) (.split 10 12 (.leaf [4,9,2,10,12,0] [5,1,3,6,8] 0 1) (.dead 10)))))))))))
noncomputable def d981 : Cert := (.split 11 0 l49 (.split 11 1 d972 (.split 11 2 l50 (.split 11 4 l51 (.split 11 5 l52 (.split 11 7 l53 (.split 11 8 (.leaf [4,9,2,10,11,8,0] [5,1,3,6] 0 1) (.split 11 9 l54 (.split 11 10 l55 (.split 11 12 l56 (.dead 11)))))))))))
noncomputable def d1003 : Cert := (.split 9 0 l37 (.split 9 1 (.leaf [4,1,9] [5,2,3,6] 1 2) (.split 9 3 l38 (.split 9 4 l39 (.split 9 6 l67 (.split 9 7 l40 (.split 9 8 (.leaf [4,9,8,0] [5,1,3,6] 0 2) (.split 9 10 (.leaf [4,1,9,10,11] [5,2,3,6] 1 2) (.split 9 11 (.leaf [4,1,9,11] [5,2,3,6] 1 2) (.split 9 12 l41 (.dead 9)))))))))))
noncomputable def d1012 : Cert := (.split 11 0 l49 (.split 11 1 d1003 (.split 11 2 l50 (.split 11 4 l51 (.split 11 5 l52 (.split 11 7 l53 (.split 11 8 (.leaf [4,9,2,10,11,8,0] [5,1,3,6] 0 2) (.split 11 9 l54 (.split 11 10 l55 (.split 11 12 l56 (.dead 11)))))))))))
noncomputable def d1019 : Cert := (.split 4 0 l14 (.split 4 2 (.leaf [4,2,3,6] [5,1,9] 2 0) (.split 4 3 l15 (.split 4 5 d1012 (.split 4 6 (.leaf [4,6,3] [5,1,9] 1 0) (.split 4 7 l16 (.split 4 8 (.leaf [4,8,0] [5,1,3,6] 0 2) (.split 4 10 (.leaf [4,10,3,6] [5,1,9] 2 0) (.split 4 11 (.leaf [4,11,3,6] [5,1,9] 2 0) (.split 4 12 l17 (.dead 4)))))))))))
noncomputable def d1023 : Cert := (.split 1 0 (.leaf [4,1,0] [5,2,3,6] 1 2) (.split 1 4 (.leaf [4,1] [5,2,3,6] 0 2) (.split 1 5 l0 (.split 1 6 l1 (.split 1 7 (.leaf [4,1,7,8] [5,2,3,6] 1 2) (.split 1 8 l2 (.split 1 9 d1019 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 (.leaf [4,1,12,0] [5,2,3,6] 1 2) (.dead 1)))))))))))
noncomputable def d1030 : Cert := (.split 6 0 (.leaf [4,9,2,10,11,6,0] [5,1,3,7,8] 0 1) (.split 6 1 d981 (.split 6 2 (.leaf [4,1,3,7,8] [5,2,10,11,6] 1 1) (.split 6 3 d1023 (.split 6 4 (.leaf [4,9,2,10,11,6] [5,1,3,7,8] 0 1) (.split 6 5 (.leaf [4,1,3,7,8] [5,2,10,11,6] 1 0) (.split 6 9 (.leaf [4,1,3,7,8] [5,2,10,11,6,9] 1 1) (.split 6 10 (.leaf [4,1,3,7,8] [5,2,10,11,6] 1 2) (.split 6 11 (.leaf [4,1,3,7,8] [5,2,10,11,6] 1 3) (.split 6 12 (.leaf [4,9,2,10,11,6,12,0] [5,1,3,7,8] 0 1) (.dead 6)))))))))))
noncomputable def cert : Cert := d1030

set_option maxRecDepth 100000 in
theorem ok : chkTop 13 NN 4 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29849_aux

theorem PEqualNP.Outside.L_lib_29849 : let N : List (List ℕ) := [[1, 4], [2, 3], [3, 10], [6, 7], [1, 9], [1, 2], [7, 8], [8, 12], [0, 1], [2, 5], [3, 11], [3, 6], [0, 8]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29849_aux.sound 13 PEqualNP.Outside.L_lib_29849_aux.NN 4 5 PEqualNP.Outside.L_lib_29849_aux.arcs PEqualNP.Outside.L_lib_29849_aux.cert (by decide) PEqualNP.Outside.L_lib_29849_aux.ok
