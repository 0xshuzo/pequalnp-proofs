import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29853_aux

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

def NN : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [1, 9], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]

def arcs : List ℕ := [1,8,34,35,67,74,100,101,133,140,166,167,199,206,224,233,257,265,289,298,331,332,355,364,397,398,421,430,448,463,487,488]

noncomputable def l28 : Cert := (.leaf [0,1,3] [5,7,9,10,12,13] 0 0)
noncomputable def l29 : Cert := (.leaf [0,1,3] [5,7,9,10,12,13] 1 0)
noncomputable def l30 : Cert := (.leaf [0,1,2,3] [5,7,9,10,12,13] 2 0)
noncomputable def l31 : Cert := (.leaf [0,1,3,6,14] [5,7,9,10,12,13] 0 0)
noncomputable def l32 : Cert := (.leaf [0,1,3,7] [5,6,14,15,8,9,10,12] 0 2)
noncomputable def l33 : Cert := (.leaf [0,1,3,8] [5,7,9,10,12,13] 1 0)
noncomputable def l34 : Cert := (.leaf [0,1,3,11] [5,7,9,10,12,13] 2 0)
noncomputable def l35 : Cert := (.leaf [0,1,3,14] [5,7,9,10,12,13] 0 0)
noncomputable def l36 : Cert := (.leaf [0,1,3,15,8] [5,7,9,10,12,13] 1 0)
noncomputable def l37 : Cert := (.leaf [0,1,3,4] [5,7,9,10,12,13] 0 0)
noncomputable def l38 : Cert := (.leaf [0,1,3,4] [5,7,9,10,12,13] 1 0)
noncomputable def l39 : Cert := (.leaf [0,1,2,3,4] [5,7,9,10,12,13] 2 0)
noncomputable def l40 : Cert := (.leaf [0,1,3,4] [5,7,9,10,12,13] 2 0)
noncomputable def l41 : Cert := (.leaf [0,1,3,4,6,14] [5,7,9,10,12,13] 0 0)
noncomputable def l42 : Cert := (.leaf [0,1,3,4,7] [5,6,14,15,8,9,10,12] 0 2)
noncomputable def l43 : Cert := (.leaf [0,1,3,4,8] [5,7,9,10,12,13] 1 0)
noncomputable def l44 : Cert := (.leaf [0,1,3,4,11] [5,7,9,10,12,13] 2 0)
noncomputable def l45 : Cert := (.leaf [0,1,3,4,14] [5,7,9,10,12,13] 0 0)
noncomputable def l46 : Cert := (.leaf [0,1,3,4,15,8] [5,7,9,10,12,13] 1 0)
noncomputable def l53 : Cert := (.leaf [0,8,9,10,12,14] [5,6,1,3] 0 0)
noncomputable def l54 : Cert := (.leaf [0,8,9,10,12,14] [5,6,2,3] 0 0)
noncomputable def l55 : Cert := (.leaf [0,1,2,10,12,14] [5,6,3] 0 0)
noncomputable def l56 : Cert := (.leaf [0,1,2,10,12,14] [5,6,4] 0 0)
noncomputable def l57 : Cert := (.leaf [0,1,2,10,12,14] [5,6] 0 0)
noncomputable def l58 : Cert := (.leaf [0,1,2,10,12,14] [5,6,11,3] 0 0)
noncomputable def l59 : Cert := (.leaf [0,1,2,10,12,14] [5,6,13] 0 0)
noncomputable def l60 : Cert := (.leaf [0,8,9,10,12,14] [5,7,1,3] 0 0)
noncomputable def l61 : Cert := (.leaf [0,8,9,10,12,14] [5,7,2,3] 0 0)
noncomputable def l62 : Cert := (.leaf [0,1,2,10,12,14] [5,7,3] 0 0)
noncomputable def l63 : Cert := (.leaf [0,1,2,10,12,14] [5,7,4] 0 0)
noncomputable def l64 : Cert := (.leaf [0,1,2,10,12,14] [5,7] 0 0)
noncomputable def l65 : Cert := (.leaf [0,1,2,10,12,14] [5,6,7] 0 1)
noncomputable def l66 : Cert := (.leaf [0,1,2,10,12,14] [5,7,11,3] 0 0)
noncomputable def l67 : Cert := (.leaf [0,1,2,10,12,14] [5,7,13] 0 0)
noncomputable def l68 : Cert := (.leaf [0,1,2,10,12,14] [5,7,15] 0 1)
noncomputable def l69 : Cert := (.leaf [0,8] [5,7,9,1,3] 0 0)
noncomputable def l70 : Cert := (.leaf [0,8,2,10,12,14] [5,7,9,1,3] 0 0)
noncomputable def l71 : Cert := (.leaf [0,8,4,12,14] [5,7,9,1,3] 0 0)
noncomputable def l72 : Cert := (.leaf [0,8,6,14] [5,7,9,1,3] 0 0)
noncomputable def l73 : Cert := (.leaf [0,8,10,12,14] [5,7,9,1,3] 0 0)
noncomputable def l74 : Cert := (.leaf [0,8,11,12,14] [5,7,9,1,3] 0 0)
noncomputable def l75 : Cert := (.leaf [0,8,12,14] [5,7,9,1,3] 0 0)
noncomputable def l76 : Cert := (.leaf [0,8,13,14] [5,7,9,1,3] 0 0)
noncomputable def l77 : Cert := (.leaf [0,8,14] [5,7,9,1,3] 0 0)
noncomputable def l78 : Cert := (.leaf [0,8,15] [5,7,9,1,3] 1 0)
noncomputable def l79 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,3] 0 0)
noncomputable def l80 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,4] 0 0)
noncomputable def l81 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9] 0 0)
noncomputable def l82 : Cert := (.leaf [0,1,2,10,12,14] [5,6,7,9] 0 1)
noncomputable def l83 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9] 0 1)
noncomputable def l84 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,8] 0 2)
noncomputable def l85 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,11,3] 0 0)
noncomputable def l86 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,13] 0 0)
noncomputable def l87 : Cert := (.leaf [0,1,2,10,12,14] [5,7,9,15] 0 1)
noncomputable def l96 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11,2] 0 3)
noncomputable def l97 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11] 0 0)
noncomputable def l98 : Cert := (.leaf [0,1,3,4,12,14] [5,6,7,9,10,11] 0 1)
noncomputable def l99 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11] 0 1)
noncomputable def l100 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11,8] 0 2)
noncomputable def l101 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11] 0 2)
noncomputable def l102 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11] 0 3)
noncomputable def l103 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11,13] 0 0)
noncomputable def l104 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,10,11,15] 0 1)
noncomputable def l107 : Cert := (.leaf [0,1,3,4,12,14] [5,7,9,2] 0 0)
noncomputable def l141 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12] 0 0)
noncomputable def l142 : Cert := (.leaf [0,1,3,4,13,14] [5,6,7,9,10,12] 0 1)
noncomputable def l144 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12,15] 0 1)
noncomputable def l149 : Cert := (.leaf [0,8,7] [5,6,9,1,2] 0 0)
noncomputable def l150 : Cert := (.leaf [0,8,7] [5,6,10,11,3] 0 0)
noncomputable def l151 : Cert := (.leaf [0,8,7] [5,6,12,13] 0 0)
noncomputable def l152 : Cert := (.leaf [0,1,2,10,12,14] [5,7,8] 0 1)
noncomputable def l177 : Cert := (.leaf [0,1,3,4,9] [5,7,10,12,13] 1 0)
noncomputable def l178 : Cert := (.leaf [0,1,3,4,9] [5,7,12,13] 1 0)
noncomputable def l180 : Cert := (.leaf [0,1,3,4,10,11] [5,7,12,13] 2 0)
noncomputable def l186 : Cert := (.leaf [0,8,9] [5,7,10,11,3] 0 0)
noncomputable def l187 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12,2] 0 0)
noncomputable def l188 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12] 0 1)
noncomputable def l189 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12,8] 0 1)
noncomputable def l190 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12] 0 2)
noncomputable def l191 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,12] 0 3)
noncomputable def l192 : Cert := (.leaf [0,1,3,4,13,14] [5,7,9,10,11,12] 0 4)
noncomputable def l202 : Cert := (.leaf [0,8,9,12,14] [5,7,10,11,3] 0 0)
noncomputable def l203 : Cert := (.leaf [0,8,9,14] [5,7,10,11,3] 0 0)
noncomputable def l206 : Cert := (.leaf [0,1,3,9] [5,7,12,13] 1 0)
noncomputable def l207 : Cert := (.leaf [0,1,3,10,11] [5,7,12,13] 2 0)
noncomputable def l208 : Cert := (.leaf [0,8,9] [5,7,12,13] 0 0)
noncomputable def l209 : Cert := (.leaf [0,8,9,14] [5,7,12,13] 0 0)
noncomputable def l213 : Cert := (.leaf [0,1,2,10,11] [5,7,12,13] 0 0)
noncomputable def l214 : Cert := (.leaf [0,1,2,10,11] [5,7,12,13] 1 0)
noncomputable def l215 : Cert := (.leaf [0,1,2,10,11,14] [5,7,12,13] 0 0)
noncomputable def l219 : Cert := (.leaf [0,1,3,12,14] [5,7,9,10,11,4] 0 0)
noncomputable def l220 : Cert := (.leaf [0,1,3,13,14] [5,7,9,10,11,4] 0 0)
noncomputable def l230 : Cert := (.leaf [0,1,2,10,12] [5,7,14] 0 1)
noncomputable def l231 : Cert := (.leaf [0,1,2,10,12] [5,7,14] 1 1)
noncomputable def l232 : Cert := (.leaf [0,1,3,4,12] [5,7,14] 2 1)
noncomputable def l233 : Cert := (.leaf [0,1,3,4,12] [5,7,14] 3 1)
noncomputable def l261 : Cert := (.leaf [0,1,2,10,12] [5,7,14,8] 0 1)
noncomputable def l262 : Cert := (.leaf [0,1,2,10,12] [5,7,14,8] 1 1)
noncomputable def l263 : Cert := (.leaf [0,1,3,4,12] [5,7,14,8] 2 1)
noncomputable def l264 : Cert := (.leaf [0,1,3,4,12] [5,7,14,8] 3 1)
noncomputable def d30 : Cert := (.split 12 0 (.leaf [0,1,2,10,12] [5,6,14,15,8] 0 0) (.split 12 1 (.leaf [0,1,2,10,12] [5,6,14,15,8] 1 0) (.split 12 2 (.leaf [0,1,2,10,12] [5,6,14,15,8] 2 0) (.split 12 3 (.leaf [0,1,3,4,12] [5,6,14,15,8] 2 0) (.split 12 4 (.leaf [0,1,3,4,12] [5,6,14,15,8] 3 0) (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 (.leaf [0,1,2,10,12,7] [5,6,14,15,8] 0 0) (.split 12 8 (.leaf [0,1,3,4,13,14] [5,7,9,10,12,8] 0 0) (.split 12 9 (.leaf [0,1,2,10,12,9] [5,6,14,15,8] 1 0) (.split 12 10 (.leaf [0,1,2,10,12] [5,6,14,15,8] 3 0) (.split 12 11 (.leaf [0,1,2,10,11,12] [5,6,14,15,8] 4 0) (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d33 : Cert := (.split 4 0 l37 (.split 4 1 l38 (.split 4 2 l39 (.split 4 3 l40 (.split 4 6 l41 (.split 4 7 l42 (.split 4 8 l43 (.split 4 9 (.leaf [0,1,3,4,9] [5,6,14,15,8] 1 0) (.split 4 10 (.leaf [0,1,3,4,10,11] [5,6,14,15,8] 2 0) (.split 4 11 l44 (.split 4 13 d30 (.split 4 14 l45 (.split 4 15 l46 (.dead 4))))))))))))))
noncomputable def d64 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 l177 (.split 7 11 l66 (.split 7 12 l178 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,4,9] [5,7,14] 1 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d85 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 (.leaf [0,1,3,4,10,11] [5,7,9,12,13] 2 0) (.split 9 13 l86 (.split 9 14 (.leaf [0,1,3,4,10,11] [5,7,9,14] 2 1) (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d91 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d85 (.split 7 11 l66 (.split 7 12 l180 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,4,10,11] [5,7,14] 2 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d113 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d140 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d150 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d140 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d154 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d150 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d169 : Cert := (.split 12 0 l230 (.split 12 1 l231 (.split 12 2 l187 (.split 12 3 l232 (.split 12 4 l233 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d171 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d113 (.split 7 11 l66 (.split 7 12 d154 (.split 7 13 l67 (.split 7 14 d169 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d197 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d224 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d234 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d224 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d238 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d234 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d253 : Cert := (.split 12 0 l230 (.split 12 1 l231 (.split 12 2 l187 (.split 12 3 l232 (.split 12 4 l233 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d255 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d197 (.split 7 11 l66 (.split 7 12 d238 (.split 7 13 l67 (.split 7 14 d253 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d281 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d308 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d318 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d308 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d322 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d318 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d337 : Cert := (.split 12 0 l230 (.split 12 1 l231 (.split 12 2 l187 (.split 12 3 l232 (.split 12 4 l233 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d339 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d281 (.split 7 11 l66 (.split 7 12 d322 (.split 7 13 l67 (.split 7 14 d337 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d340 : Cert := (.split 6 0 d171 (.split 6 1 l53 (.split 6 2 l54 (.split 6 3 l55 (.split 6 4 l56 (.split 6 5 l57 (.split 6 8 d255 (.split 6 9 l149 (.split 6 10 l150 (.split 6 11 l58 (.split 6 12 l151 (.split 6 13 l59 (.split 6 15 d339 (.dead 6))))))))))))))
noncomputable def d343 : Cert := (.split 4 0 l37 (.split 4 1 l38 (.split 4 2 l39 (.split 4 3 l40 (.split 4 6 l41 (.split 4 7 l42 (.split 4 8 l43 (.split 4 9 d64 (.split 4 10 d91 (.split 4 11 l44 (.split 4 13 d340 (.split 4 14 l45 (.split 4 15 l46 (.dead 4))))))))))))))
noncomputable def d364 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 l177 (.split 7 11 l66 (.split 7 12 l178 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,4,9] [5,7,14,8] 1 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d385 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 (.leaf [0,1,3,4,10,11] [5,6,14,8,9] 2 2) (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d391 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d385 (.split 7 11 l66 (.split 7 12 l180 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,4,10,11] [5,7,14,8] 2 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d413 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d440 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d450 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d440 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d454 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d450 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d469 : Cert := (.split 12 0 l261 (.split 12 1 l262 (.split 12 2 l187 (.split 12 3 l263 (.split 12 4 l264 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d471 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d413 (.split 7 11 l66 (.split 7 12 d454 (.split 7 13 l67 (.split 7 14 d469 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d497 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d524 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d534 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d524 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d538 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d534 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d553 : Cert := (.split 12 0 l261 (.split 12 1 l262 (.split 12 2 l187 (.split 12 3 l263 (.split 12 4 l264 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d555 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d497 (.split 7 11 l66 (.split 7 12 d538 (.split 7 13 l67 (.split 7 14 d553 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d581 : Cert := (.split 9 0 l186 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 l203 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d608 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 l206 (.split 3 10 l207 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d618 : Cert := (.split 11 0 l213 (.split 11 1 l214 (.split 11 2 l96 (.split 11 4 d608 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 l215 (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d622 : Cert := (.split 9 0 l208 (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 d618 (.split 9 13 l86 (.split 9 14 l209 (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d637 : Cert := (.split 12 0 l261 (.split 12 1 l262 (.split 12 2 l187 (.split 12 3 l263 (.split 12 4 l264 (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 l188 (.split 12 8 l189 (.split 12 9 l190 (.split 12 10 l191 (.split 12 11 l192 (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d639 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d581 (.split 7 11 l66 (.split 7 12 d622 (.split 7 13 l67 (.split 7 14 d637 (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d640 : Cert := (.split 6 0 d471 (.split 6 1 l53 (.split 6 2 l54 (.split 6 3 l55 (.split 6 4 l56 (.split 6 5 l57 (.split 6 8 d555 (.split 6 9 l149 (.split 6 10 l150 (.split 6 11 l58 (.split 6 12 l151 (.split 6 13 l59 (.split 6 15 d639 (.dead 6))))))))))))))
noncomputable def d643 : Cert := (.split 4 0 l37 (.split 4 1 l38 (.split 4 2 l39 (.split 4 3 l40 (.split 4 6 l41 (.split 4 7 l42 (.split 4 8 l43 (.split 4 9 d364 (.split 4 10 d391 (.split 4 11 l44 (.split 4 13 d640 (.split 4 14 l45 (.split 4 15 l46 (.dead 4))))))))))))))
noncomputable def d649 : Cert := (.split 14 1 (.leaf [0,8,7] [5,6,14,1,2] 0 0) (.split 14 2 (.leaf [0,8,7] [5,6,14,2] 0 0) (.split 14 3 (.leaf [0,8,7] [5,6,14,3] 0 0) (.split 14 4 (.leaf [0,8,7] [5,6,14,4] 0 0) (.split 14 5 (.leaf [0,8,7] [5,6,14] 0 0) (.split 14 6 (.leaf [0,8,7] [5,6,14] 0 1) (.split 14 7 d343 (.split 14 8 d643 (.split 14 9 (.leaf [0,8,7] [5,6,14,9,1,2] 0 0) (.split 14 10 (.leaf [0,8,7] [5,6,14,10,12] 0 2) (.split 14 11 (.leaf [0,8,7] [5,6,14,11,3] 0 0) (.split 14 12 (.leaf [0,8,7] [5,6,14,12] 0 2) (.split 14 13 (.leaf [0,8,7] [5,6,14,13] 0 0) (.dead 14))))))))))))))
noncomputable def d683 : Cert := (.split 9 0 (.leaf [0,9] [5,6,14,15,8,1,2] 0 0) (.split 9 2 l107 (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 l202 (.split 9 13 l86 (.split 9 14 (.leaf [0,1,2,10,12] [5,7,9,14,15] 1 1) (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d689 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d683 (.split 7 11 l66 (.split 7 12 (.leaf [0,8,9,10,11,3,4,13,14] [5,7,12,1,2] 0 0) (.split 7 13 l67 (.split 7 14 (.leaf [0,1,2,10,12] [5,7,14,15] 1 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d701 : Cert := (.split 12 0 (.leaf [0,9,10,12] [5,6,14,15,8,1,2] 0 0) (.split 12 1 d689 (.split 12 2 (.leaf [0,9,10,12,2] [5,6,14,15,8,1,3] 2 0) (.split 12 3 (.leaf [0,9,10,12,3,4] [5,6,14,15,8,1,2] 3 0) (.split 12 4 (.leaf [0,9,10,12,4] [5,6,14,15,8,1,2] 3 0) (.split 12 5 l141 (.split 12 6 l142 (.split 12 7 (.leaf [0,9,10,12,7] [5,6,14,15,8,1,2] 0 0) (.split 12 8 l189 (.split 12 9 (.leaf [0,9,10,12] [5,6,14,15,8,1,2] 1 0) (.split 12 10 (.leaf [0,9,10,12] [5,6,14,15,8,1,2] 2 0) (.split 12 11 (.leaf [0,9,10,11,12] [5,6,14,15,8,1,2] 3 0) (.split 12 15 l144 (.dead 12))))))))))))))
noncomputable def d714 : Cert := (.split 6 0 d701 (.split 6 1 l53 (.split 6 2 l54 (.split 6 3 l55 (.split 6 4 l56 (.split 6 5 l57 (.split 6 8 (.leaf [0,9,10,12,14] [5,6,8,1,2] 0 0) (.split 6 9 l149 (.split 6 10 l150 (.split 6 11 l58 (.split 6 12 l151 (.split 6 13 l59 (.split 6 15 (.leaf [0,9,10,12,14] [5,6,15,8,1,2] 0 0) (.dead 6))))))))))))))
noncomputable def d717 : Cert := (.split 4 0 l37 (.split 4 1 l38 (.split 4 2 l39 (.split 4 3 l40 (.split 4 6 l41 (.split 4 7 l42 (.split 4 8 l43 (.split 4 9 (.leaf [0,9,10,11,3,4] [5,6,14,15,8,1,2] 1 0) (.split 4 10 (.leaf [0,9,10,11,3,4] [5,6,14,15,8,1,2] 2 0) (.split 4 11 l44 (.split 4 13 d714 (.split 4 14 l45 (.split 4 15 l46 (.dead 4))))))))))))))
noncomputable def d724 : Cert := (.split 0 2 (.leaf [0,2,10,12,14] [5,7,9,1,3] 0 0) (.split 0 3 (.leaf [0,3,4,12,14] [5,7,9,1,2] 0 0) (.split 0 4 (.leaf [0,4,12,14] [5,7,9,1,3] 0 0) (.split 0 5 d649 (.split 0 6 (.leaf [0,6,14] [5,7,9,1,3] 0 0) (.split 0 7 (.leaf [0,7] [5,6,14,15,8,1,3] 0 0) (.split 0 9 d717 (.split 0 10 (.leaf [0,10,12,14] [5,7,9,1,3] 0 0) (.split 0 11 (.leaf [0,11,12,14] [5,7,9,1,3] 0 0) (.split 0 12 (.leaf [0,12,14] [5,7,9,1,3] 0 0) (.split 0 13 (.leaf [0,13,14] [5,7,9,1,3] 0 0) (.split 0 14 (.leaf [0,14] [5,7,9,1,3] 0 0) (.split 0 15 (.leaf [0,15] [5,7,9,1,2] 0 0) (.dead 0))))))))))))))
noncomputable def d737 : Cert := (.split 15 0 d724 (.split 15 1 (.leaf [0,8,7] [5,6,14,15,1,2] 0 0) (.split 15 2 (.leaf [0,8,7] [5,6,14,15,2] 0 0) (.split 15 3 (.leaf [0,8,7] [5,6,14,15,3] 0 0) (.split 15 4 (.leaf [0,8,7] [5,6,14,15,4] 0 0) (.split 15 5 (.leaf [0,8,7] [5,6,14,15] 0 0) (.split 15 6 (.leaf [0,8,7] [5,6,14,15] 0 1) (.split 15 9 (.leaf [0,8,7] [5,6,14,15,9,1,2] 0 0) (.split 15 10 (.leaf [0,8,7] [5,6,14,15,10,12] 0 2) (.split 15 11 (.leaf [0,8,7] [5,6,14,15,11,3] 0 0) (.split 15 12 (.leaf [0,8,7] [5,6,14,15,12] 0 2) (.split 15 13 (.leaf [0,8,7] [5,6,14,15,13] 0 0) (.split 15 14 (.leaf [0,8,7] [5,6,14,15] 0 2) (.dead 15))))))))))))))
noncomputable def d744 : Cert := (.split 8 0 l69 (.split 8 2 l70 (.split 8 3 (.leaf [0,8,3,4,12,14] [5,7,9,1,2] 0 0) (.split 8 4 l71 (.split 8 5 d33 (.split 8 6 l72 (.split 8 7 d737 (.split 8 10 l73 (.split 8 11 l74 (.split 8 12 l75 (.split 8 13 l76 (.split 8 14 l77 (.split 8 15 l78 (.dead 8))))))))))))))
noncomputable def d767 : Cert := (.split 8 0 l69 (.split 8 2 l70 (.split 8 3 (.leaf [0,1,2,9] [5,6,14,15,8,3] 1 0) (.split 8 4 l71 (.split 8 5 (.leaf [0,1,2,9] [5,6,14,15,8] 1 0) (.split 8 6 l72 (.split 8 7 l152 (.split 8 10 l73 (.split 8 11 l74 (.split 8 12 l75 (.split 8 13 l76 (.split 8 14 l77 (.split 8 15 l78 (.dead 8))))))))))))))
noncomputable def d774 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 d767 (.split 7 10 (.leaf [0,1,2,9] [5,7,10,11,3] 1 0) (.split 7 11 l66 (.split 7 12 (.leaf [0,1,2,9] [5,7,12,13] 1 0) (.split 7 13 l67 (.split 7 14 (.leaf [0,1,2,9] [5,7,14,15] 1 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d803 : Cert := (.split 8 0 l69 (.split 8 2 l70 (.split 8 3 (.leaf [0,1,2,10,12,14] [5,7,8,3] 0 0) (.split 8 4 l71 (.split 8 5 (.leaf [0,1,2,10,12,14] [5,7,8] 0 0) (.split 8 6 l72 (.split 8 7 l152 (.split 8 10 l73 (.split 8 11 l74 (.split 8 12 l75 (.split 8 13 l76 (.split 8 14 l77 (.split 8 15 l78 (.dead 8))))))))))))))
noncomputable def d810 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 d803 (.split 7 10 (.leaf [0,1,3,9] [5,7,10,12,13] 1 0) (.split 7 11 l66 (.split 7 12 l206 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,9] [5,7,14,15] 1 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d837 : Cert := (.split 9 0 l186 (.split 9 2 (.leaf [0,1,3,10,12,14] [5,7,9,2,11,4] 0 0) (.split 9 3 l79 (.split 9 4 l80 (.split 9 5 l81 (.split 9 6 l82 (.split 9 7 l83 (.split 9 8 l84 (.split 9 11 l85 (.split 9 12 (.leaf [0,1,3,10,11] [5,7,9,12,13] 2 0) (.split 9 13 l86 (.split 9 14 (.leaf [0,1,3,10,11] [5,7,9,14,15] 2 1) (.split 9 15 l87 (.dead 9))))))))))))))
noncomputable def d843 : Cert := (.split 7 1 l60 (.split 7 2 l61 (.split 7 3 l62 (.split 7 4 l63 (.split 7 5 l64 (.split 7 6 l65 (.split 7 8 l152 (.split 7 10 d837 (.split 7 11 l66 (.split 7 12 l207 (.split 7 13 l67 (.split 7 14 (.leaf [0,1,3,10,11] [5,7,14,15] 2 1) (.split 7 15 l68 (.dead 7))))))))))))))
noncomputable def d850 : Cert := (.split 8 0 l69 (.split 8 2 l70 (.split 8 3 (.leaf [0,8,3,10,12,14] [5,7,9,1,2,11,4] 0 0) (.split 8 4 l71 (.split 8 5 (.leaf [0,1,3,10,11] [5,6,14,15,8] 2 0) (.split 8 6 l72 (.split 8 7 d843 (.split 8 10 l73 (.split 8 11 l74 (.split 8 12 l75 (.split 8 13 l76 (.split 8 14 l77 (.split 8 15 l78 (.dead 8))))))))))))))
noncomputable def d856 : Cert := (.split 3 0 l28 (.split 3 1 l29 (.split 3 2 l30 (.split 3 6 l31 (.split 3 7 l32 (.split 3 8 l33 (.split 3 9 d810 (.split 3 10 d850 (.split 3 11 l34 (.split 3 12 l219 (.split 3 13 l220 (.split 3 14 l35 (.split 3 15 l36 (.dead 3))))))))))))))
noncomputable def d866 : Cert := (.split 11 0 (.leaf [0,1,2,11] [5,7,9,10,12,13] 0 0) (.split 11 1 (.leaf [0,1,2,11] [5,7,9,10,12,13] 1 0) (.split 11 2 l96 (.split 11 4 d856 (.split 11 5 l97 (.split 11 6 l98 (.split 11 7 l99 (.split 11 8 l100 (.split 11 9 l101 (.split 11 10 l102 (.split 11 13 l103 (.split 11 14 (.leaf [0,1,2,11,14] [5,7,9,10,12,13] 0 0) (.split 11 15 l104 (.dead 11))))))))))))))
noncomputable def d871 : Cert := (.split 2 0 (.leaf [0,1,2] [5,7,9,10,11,3] 0 0) (.split 2 1 (.leaf [0,1,2] [5,7,9,10,11,3] 1 0) (.split 2 4 (.leaf [0,1,2,4,12,14] [5,7,9,10,11,3] 0 0) (.split 2 5 d744 (.split 2 6 (.leaf [0,1,2,6,14] [5,7,9,10,11,3] 0 0) (.split 2 7 (.leaf [0,1,2,7] [5,6,14,15,8,9,10,12] 0 2) (.split 2 8 (.leaf [0,1,2,8] [5,7,9,10,11,3] 1 0) (.split 2 9 d774 (.split 2 11 d866 (.split 2 12 (.leaf [0,1,2,12,14] [5,7,9,10,11,3] 0 0) (.split 2 13 (.leaf [0,1,2,13,14] [5,7,9,10,11,3] 0 0) (.split 2 14 (.leaf [0,1,2,14] [5,7,9,10,11,3] 0 0) (.split 2 15 (.leaf [0,1,2,15,8] [5,7,9,10,11,3] 1 0) (.dead 2))))))))))))))
noncomputable def cert : Cert := d871

set_option maxRecDepth 100000 in
theorem ok : chkTop 16 NN 0 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29853_aux

theorem PEqualNP.Outside.L_lib_29853 : let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [1, 9], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29853_aux.sound 16 PEqualNP.Outside.L_lib_29853_aux.NN 0 5 PEqualNP.Outside.L_lib_29853_aux.arcs PEqualNP.Outside.L_lib_29853_aux.cert (by decide) PEqualNP.Outside.L_lib_29853_aux.ok
