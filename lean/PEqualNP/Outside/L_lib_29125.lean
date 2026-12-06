import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29125_aux

inductive Cert where
  | leaf (A B nxt : List ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def hasArc (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  decide (u < n) && ((N.getD u []).any (fun x => x == w) || K.any (fun e => e.1 == u && e.2 == w))

def closedOK (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (nxt A : List ℕ) : Bool :=
  A.all (fun v => A.any (fun x => x == nxt.getD v 0) && hasArc n N K v (nxt.getD v 0))

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf A B nxt, K, _ =>
      A.any (fun x => x == a) && B.any (fun x => x == b) && closedOK n N K nxt A && closedOK n N K nxt B
        && A.all (fun v => B.all (fun x => !(x == v)))
  | .dead v, _, X =>
      decide (v < n) && decide ((N.getD v []).length ≤ 2)
        && (List.range n).all (fun w => w == v || (N.getD v []).any (fun x => x == w) || X.any (fun e => e.1 == v && e.2 == w))
  | .split v w y no, K, X => chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (c : Cert) (h : chk n N a b c [] [] = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let P := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  suffices aux : ∀ (d : Cert) (K X : List (ℕ × ℕ)),
      (∀ e ∈ K, e.2 ∈ M.getD e.1 []) →
      (∀ e ∈ X, e.2 ∉ M.getD e.1 []) →
      chk n N a b d K X = true → P by
    exact aux c [] [] (by simp) (by simp) h
  intro d
  induction d with
  | leaf A B nxt =>
    intro K X hK _ hc
    simp only [chk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    obtain ⟨⟨⟨⟨ha, hb⟩, hA⟩, hB⟩, hd⟩ := hc
    let f := fun v : ℕ => nxt.getD v 0
    have step (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (u : ℕ) (hu : u ∈ S) : f u ∈ S ∧ f u ∈ M.getD u [] := by
      simp only [closedOK, List.all_eq_true, Bool.and_eq_true, hasArc,
        decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨_, hx, rfl⟩, hlt, harc⟩ := hs u hu
      refine ⟨hx, ?_⟩
      rcases harc with ⟨_, hm, rfl⟩ | ⟨⟨v, w⟩, he, hv, hw⟩
      · exact (hM u hlt).1 _ hm
      · change v = u at hv
        change w = f u at hw
        subst v
        subst w
        exact hK _ he
    have stays (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (z : ℕ) (hz : z ∈ S) (i : ℕ) : f^[i] z ∈ S := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (step S hs _ ih).1
    have pa := stays A hA a (by simpa using ha)
    have qb := stays B hB b (by simpa using hb)
    refine ⟨fun i => f^[i] a, fun i => f^[i] b, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨(step A hA _ (pa i)).2, (step B hB _ (qb i)).2⟩
    · intro i j he
      exact hd _ (pa i) _ (qb j) he.symm
  | dead v =>
    intro K X _ hX hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hv, hlen⟩, cover⟩ := hc
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      rcases cover w hlt with (he | ⟨_, hn, rfl⟩) | ⟨⟨x, y⟩, hx, hxv, hyw⟩
      · exact (hne he).elim
      · exact List.mem_toFinset.mpr hn
      · change x = v at hxv
        change y = w at hyw
        subst x
        subst y
        exact (hX _ hx hm).elim
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro K X hK hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨hy, hn⟩ := hc
    by_cases hm : w ∈ M.getD v []
    · apply iy ((v, w) :: K) X _ hX hy
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hK e he
    · apply ino K ((v, w) :: X) hK _ hn
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hX e he

def hasArcF (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  Nat.blt u n && ((N.getD u []).any (fun x => Nat.beq x w) || K.any (fun e => Nat.beq e.1 u && Nat.beq e.2 w))

def withNat (y : ℕ) (k : ℕ → Bool) : Bool :=
  match y with
  | 0 => k 0
  | y + 1 => k (y + 1)

theorem withNat_eq (y : ℕ) (k : ℕ → Bool) : withNat y k = k y := by
  cases y <;> rfl

def closedOKF (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (nxt A : List ℕ) : Bool :=
  A.all (fun v => withNat (nxt.getD v 0) (fun y => A.any (fun x => Nat.beq x y) && hasArcF n N K v y))

def chkF (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf A B nxt, K, _ =>
      A.any (fun x => Nat.beq x a) && B.any (fun x => Nat.beq x b) && closedOKF n N K nxt A && closedOKF n N K nxt B
        && A.all (fun v => B.all (fun x => !(Nat.beq x v)))
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2
        && (List.range n).all (fun w => Nat.beq w v || (N.getD v []).any (fun x => Nat.beq x w) || X.any (fun e => Nat.beq e.1 v && Nat.beq e.2 w))
  | .split v w y no, K, X => chkF n N a b y ((v, w) :: K) X && chkF n N a b no K ((v, w) :: X)

theorem nbeq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; simp

theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem chkF_eq (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (c : Cert) :
    ∀ K X, chkF n N a b c K X = chk n N a b c K X := by
  induction c with
  | leaf A B nxt => intro K X; simp only [chkF, chk, closedOKF, closedOK, hasArcF, hasArc, nbeq, nblt, withNat_eq]
  | dead v => intro K X; simp only [chkF, chk, nbeq, nblt, nble]
  | split v w y no iy ino => intro K X; simp only [chkF, chk, iy, ino]

def NN : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1]]

noncomputable def l4 : Cert := (.leaf [1,3,9] [0,2,4,5,7,11,13] [7,9,11,1,5,0,0,2,0,3,0,4,0,5])
noncomputable def l5 : Cert := (.leaf [1,3,6,9,14] [0,2,4,5,7,11,13] [7,9,11,6,5,0,14,2,0,3,0,4,0,5,1])
noncomputable def l6 : Cert := (.leaf [1,3,7,9] [0,2,4,5,8,11,13] [8,9,11,7,5,0,0,1,2,3,0,4,0,5])
noncomputable def l7 : Cert := (.leaf [1,3,8,9] [0,2,4,5,7,11,13] [7,9,11,8,5,0,0,2,1,3,0,4,0,5])
noncomputable def l8 : Cert := (.leaf [1,3,9] [0,2,4,5,7,11,13] [7,9,11,9,5,0,0,2,0,3,0,4,0,5])
noncomputable def l9 : Cert := (.leaf [1,3,10] [0,2,4,5,7,11,13] [7,10,11,10,5,0,0,2,0,0,3,4,0,5])
noncomputable def l10 : Cert := (.leaf [1,3,9,14] [0,2,4,5,7,11,13] [7,9,11,14,5,0,0,2,0,3,0,4,0,5,1])
noncomputable def l11 : Cert := (.leaf [1,3,5,9,12] [0,2,4,6,7,11,13] [7,9,11,12,13,1,0,2,0,3,0,4,5,6])
noncomputable def l12 : Cert := (.leaf [1,3,5,9,12] [0,2,4,6,7,11,13] [7,9,11,12,13,3,0,2,0,3,0,4,5,6])
noncomputable def l13 : Cert := (.leaf [1,3,5,7,9,12] [0,2,4,6,8,11,13] [8,9,11,12,13,7,0,1,2,3,0,4,5,6])
noncomputable def l14 : Cert := (.leaf [1,3,5,8,9,12] [0,2,4,6,7,11,13] [7,9,11,12,13,8,0,2,1,3,0,4,5,6])
noncomputable def l15 : Cert := (.leaf [1,3,5,9,12] [0,2,4,6,7,11,13] [7,9,11,12,13,9,0,2,0,3,0,4,5,6])
noncomputable def l16 : Cert := (.leaf [1,3,5,10,12] [0,2,4,6,7,11,13] [7,10,11,12,13,10,0,2,0,0,3,4,5,6])
noncomputable def l17 : Cert := (.leaf [1,3,5,9,12] [0,2,4,6,7,11,13] [7,9,11,12,13,12,0,2,0,3,0,4,5,6])
noncomputable def l18 : Cert := (.leaf [1,3,5,9,12,14] [0,2,4,6,7,11,13] [7,9,11,12,13,14,0,2,0,3,0,4,5,6,1])
noncomputable def l19 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,6,11,13] [7,9,11,12,13,0,2,1,0,3,0,4,5,6])
noncomputable def l20 : Cert := (.leaf [0,1,3,5,7,9,12] [4,6,13] [7,9,0,12,13,0,4,1,0,3,0,0,5,6])
noncomputable def l21 : Cert := (.leaf [0,1,3,5,8,9,12] [2,4,6,7,11,13] [8,9,11,12,13,0,7,2,1,3,0,4,5,6])
noncomputable def l22 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,6,8,11,13] [7,9,11,12,13,0,8,1,2,3,0,4,5,6])
noncomputable def l23 : Cert := (.leaf [0,1,3,5,7,10,12] [2,4,6,9,11,13] [7,10,11,12,13,0,9,1,0,2,3,4,5,6])
noncomputable def l24 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,6,10,11,13] [7,9,11,12,13,0,10,1,0,3,2,4,5,6])
noncomputable def l25 : Cert := (.leaf [0,1,3,5,7,9,12] [4,6,11,13] [7,9,0,12,13,0,11,1,0,3,0,4,5,6])
noncomputable def l26 : Cert := (.leaf [0,1,3,4,5,7,9] [6,13] [7,9,0,4,5,0,13,1,0,3,0,0,0,6])
noncomputable def l27 : Cert := (.leaf [1,10] [0,2,3,4,5,7,13] [7,10,3,4,5,0,0,2,0,0,1,0,0,5])
noncomputable def l28 : Cert := (.leaf [1,6,10,14] [0,2,3,4,5,7,13] [7,10,3,4,5,0,14,2,0,0,6,0,0,5,1])
noncomputable def l29 : Cert := (.leaf [1,7,10] [0,2,3,4,5,8,13] [8,10,3,4,5,0,0,1,2,0,7,0,0,5])
noncomputable def l30 : Cert := (.leaf [1,8,10] [0,2,3,4,5,7,13] [7,10,3,4,5,0,0,2,1,0,8,0,0,5])
noncomputable def l31 : Cert := (.leaf [1,9,10] [0,2,3,4,5,7,13] [7,9,3,4,5,0,0,2,0,10,9,0,0,5])
noncomputable def l32 : Cert := (.leaf [1,10,14] [0,2,3,4,5,7,13] [7,10,3,4,5,0,0,2,0,0,14,0,0,5,1])
noncomputable def l33 : Cert := (.leaf [1,3,9,12] [0,2,4,5,7,11,13] [7,9,11,12,5,0,0,2,0,3,0,4,1,5])
noncomputable def l34 : Cert := (.leaf [1,3,9,12] [0,2,4,5,7,11,13] [7,9,11,12,5,0,0,2,0,3,0,4,3,5])
noncomputable def l35 : Cert := (.leaf [1,3,6,9,12,14] [0,2,4,5,7,11,13] [7,9,11,12,5,0,14,2,0,3,0,4,6,5,1])
noncomputable def l36 : Cert := (.leaf [1,3,7,9,12] [0,2,4,5,8,11,13] [8,9,11,12,5,0,0,1,2,3,0,4,7,5])
noncomputable def l37 : Cert := (.leaf [1,3,8,9,12] [0,2,4,5,7,11,13] [7,9,11,12,5,0,0,2,1,3,0,4,8,5])
noncomputable def l38 : Cert := (.leaf [1,3,9,12] [0,2,4,5,7,11,13] [7,9,11,12,5,0,0,2,0,3,0,4,9,5])
noncomputable def l39 : Cert := (.leaf [1,3,10,12] [0,2,4,5,7,11,13] [7,10,11,12,5,0,0,2,0,0,3,4,10,5])
noncomputable def l40 : Cert := (.leaf [1,3,9,12,14] [0,2,4,5,7,11,13] [7,9,11,12,5,0,0,2,0,3,0,4,14,5,1])
noncomputable def l41 : Cert := (.leaf [1,3,5,6,9,12,14] [0,2,4,7,11,13] [7,9,11,12,13,6,14,2,0,3,0,4,5,0,1])
noncomputable def l42 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,11,13] [7,9,11,12,13,0,0,1,0,3,0,4,5,2])
noncomputable def l43 : Cert := (.leaf [0,1,3,5,7,9,12] [4,13] [7,9,0,12,13,0,0,1,0,3,0,0,5,4])
noncomputable def l44 : Cert := (.leaf [0,1,3,5,8,9,12] [2,4,7,11,13] [8,9,11,12,13,0,0,2,1,3,0,4,5,7])
noncomputable def l45 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,8,11,13] [7,9,11,12,13,0,0,1,2,3,0,4,5,8])
noncomputable def l46 : Cert := (.leaf [0,1,3,5,7,10,12] [2,4,9,11,13] [7,10,11,12,13,0,0,1,0,2,3,4,5,9])
noncomputable def l47 : Cert := (.leaf [0,1,3,5,7,9,12] [2,4,10,11,13] [7,9,11,12,13,0,0,1,0,3,2,4,5,10])
noncomputable def l48 : Cert := (.leaf [0,1,3,5,7,9,12] [4,11,13] [7,9,0,12,13,0,0,1,0,3,0,4,5,11])
noncomputable def l61 : Cert := (.leaf [0,1,2,7,9] [3,4,6,13,14] [7,9,0,4,13,0,14,1,0,2,0,0,0,6,3])
noncomputable def l62 : Cert := (.leaf [1,2,9] [3,4,6,13,14] [0,9,1,4,13,0,14,0,0,2,0,0,0,6,3])
noncomputable def l63 : Cert := (.leaf [0,1,2,5,7,9] [3,4,6,13,14] [7,9,5,4,13,0,14,1,0,2,0,0,0,6,3])
noncomputable def l64 : Cert := (.leaf [1,2,7,9] [3,4,6,13,14] [0,9,7,4,13,0,14,1,0,2,0,0,0,6,3])
noncomputable def l65 : Cert := (.leaf [1,2,8,9] [3,4,6,13,14] [0,9,8,4,13,0,14,0,1,2,0,0,0,6,3])
noncomputable def l66 : Cert := (.leaf [1,2,9] [3,4,6,13,14] [0,9,9,4,13,0,14,0,0,2,0,0,0,6,3])
noncomputable def l67 : Cert := (.leaf [1,2,10] [3,4,6,13,14] [0,10,10,4,13,0,14,0,0,0,2,0,0,6,3])
noncomputable def l68 : Cert := (.leaf [0,1,2,5,7,9,12] [3,4,6,13,14] [7,9,12,4,13,0,14,1,0,2,0,0,5,6,3])
noncomputable def l70 : Cert := (.leaf [0,1,2,4,7,9,11] [3,5,6,12,13,14] [7,9,11,12,0,6,14,1,0,2,0,4,5,5,3])
noncomputable def l71 : Cert := (.leaf [1,2,4,9,11] [3,5,6,12,13,14] [0,9,11,12,1,6,14,0,0,2,0,4,5,5,3])
noncomputable def l72 : Cert := (.leaf [1,2,4,9,11] [3,5,6,12,13,14] [0,9,11,12,2,6,14,0,0,2,0,4,5,5,3])
noncomputable def l73 : Cert := (.leaf [1,2,4,7,9,11] [3,5,6,12,13,14] [0,9,11,12,7,6,14,1,0,2,0,4,5,5,3])
noncomputable def l74 : Cert := (.leaf [1,2,4,8,9,11] [3,5,6,12,13,14] [0,9,11,12,8,6,14,0,1,2,0,4,5,5,3])
noncomputable def l75 : Cert := (.leaf [1,2,4,9,11] [3,5,6,12,13,14] [0,9,11,12,9,6,14,0,0,2,0,4,5,5,3])
noncomputable def l76 : Cert := (.leaf [1,2,4,10,11] [3,5,6,12,13,14] [0,10,11,12,10,6,14,0,0,0,2,4,5,5,3])
noncomputable def l77 : Cert := (.leaf [1,2,4,9,11] [3,5,6,12,13,14] [0,9,11,12,11,6,14,0,0,2,0,4,5,5,3])
noncomputable def l81 : Cert := (.leaf [0,1,2,7,9,11] [3,4,6,13,14] [7,9,11,4,13,0,14,1,0,2,0,0,0,6,3])
noncomputable def l82 : Cert := (.leaf [1,2,9,11] [3,4,6,13,14] [0,9,11,4,13,0,14,0,0,2,0,1,0,6,3])
noncomputable def l83 : Cert := (.leaf [1,2,9,11] [3,4,6,13,14] [0,9,11,4,13,0,14,0,0,2,0,2,0,6,3])
noncomputable def l84 : Cert := (.leaf [0,1,2,5,7,9,11] [3,4,6,13,14] [7,9,11,4,13,0,14,1,0,2,0,5,0,6,3])
noncomputable def l85 : Cert := (.leaf [1,2,7,9,11] [3,4,6,13,14] [0,9,11,4,13,0,14,1,0,2,0,7,0,6,3])
noncomputable def l86 : Cert := (.leaf [1,2,8,9,11] [3,4,6,13,14] [0,9,11,4,13,0,14,0,1,2,0,8,0,6,3])
noncomputable def l87 : Cert := (.leaf [1,2,9,11] [3,4,6,13,14] [0,9,11,4,13,0,14,0,0,2,0,9,0,6,3])
noncomputable def l88 : Cert := (.leaf [1,2,10,11] [3,4,6,13,14] [0,10,11,4,13,0,14,0,0,0,2,10,0,6,3])
noncomputable def l89 : Cert := (.leaf [0,1,2,5,7,9,11,12] [3,4,6,13,14] [7,9,11,4,13,0,14,1,0,2,0,12,5,6,3])
noncomputable def l97 : Cert := (.leaf [0,1,3,7,9,12] [2,4,5,11,13] [7,9,11,12,5,2,0,1,0,3,0,4,0,5])
noncomputable def l105 : Cert := (.leaf [1,4,6,10,11,14] [0,2,3,5,7,12,13] [7,10,3,12,6,0,14,2,0,0,11,4,5,5,1])
noncomputable def l106 : Cert := (.leaf [1,4,10,11,14] [0,2,3,5,7,12,13] [7,10,3,12,14,0,0,2,0,0,11,4,5,5,1])
noncomputable def l110 : Cert := (.leaf [1,3,4,9] [0,2,5,7,11,13] [7,9,11,4,3,0,0,2,0,3,0,13,0,5])
noncomputable def l111 : Cert := (.leaf [1,3,4,9,12] [0,2,5,7,11,13] [7,9,11,4,12,0,0,2,0,3,0,13,4,5])
noncomputable def l122 : Cert := (.leaf [1,3,4,9,12] [0,2,6,7,11,13] [7,9,11,4,12,0,0,2,0,3,0,6,4,6])
noncomputable def l123 : Cert := (.leaf [1,3,4,9,14] [0,2,6,7,11,13] [7,9,11,4,14,0,0,2,0,3,0,6,0,6,1])
noncomputable def l124 : Cert := (.leaf [1,3,4,5,9] [0,2,6,7,11,13] [7,9,11,4,5,4,0,2,0,3,0,6,0,6])
noncomputable def l128 : Cert := (.leaf [1,2,6,9,11,14] [0,4,5,8,13] [8,9,11,0,5,0,14,0,4,2,0,6,0,5,1])
noncomputable def l139 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,13] [7,9,13,4,6,0,14,2,0,3,0,0,0,5,1])
noncomputable def l144 : Cert := (.leaf [1,2,3,4,5,9] [0,6,8,13] [8,9,3,4,5,2,0,0,6,2,0,0,0,6])
noncomputable def l146 : Cert := (.leaf [1,2,3,4,5,9] [0,6,8,13,14] [8,9,3,4,5,2,0,0,14,2,0,0,0,6,0])
noncomputable def l149 : Cert := (.leaf [1,2,4,6,9,14] [3,5,11,12,13] [0,9,4,12,6,11,14,0,0,2,0,3,5,5,1])
noncomputable def l150 : Cert := (.leaf [1,2,6,9,14] [4,5,11,13] [0,9,6,0,5,11,14,0,0,2,0,4,0,5,1])
noncomputable def l151 : Cert := (.leaf [1,2,9,14] [4,5,11,13] [0,9,14,0,5,11,0,0,0,2,0,4,0,5,1])
noncomputable def l156 : Cert := (.leaf [0,1,3,7,9,12] [4,5,11,13] [7,9,0,12,5,11,0,1,0,3,0,4,0,5])
noncomputable def l158 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,11,13] [7,9,11,4,6,0,14,2,0,3,0,13,0,5,1])
noncomputable def l159 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,11,13] [7,9,11,4,14,0,0,2,0,3,0,13,0,5,1])
noncomputable def l170 : Cert := (.leaf [1,3,4,9,12] [0,2,5,7,11,13,14] [7,9,11,4,12,0,0,2,0,3,0,14,4,5,0])
noncomputable def l171 : Cert := (.leaf [1,2,9,11,14] [4,5,13] [0,9,11,0,5,4,0,0,0,2,0,14,0,5,1])
noncomputable def l172 : Cert := (.leaf [1,2,9,11,14] [5,13] [0,9,11,0,0,13,0,0,0,2,0,14,0,5,1])
noncomputable def l174 : Cert := (.leaf [1,2,9,11,14] [5,6,13] [0,9,11,0,0,6,5,0,0,2,0,14,0,5,1])
noncomputable def l176 : Cert := (.leaf [1,2,9,11,14] [0,5,8,13] [8,9,11,0,0,0,0,0,0,2,0,14,0,5,1])
noncomputable def l177 : Cert := (.leaf [1,2,9,11,14] [0,3,4,5,8,13] [8,9,11,4,5,0,0,0,3,2,0,14,0,5,1])
noncomputable def l178 : Cert := (.leaf [1,2,9,11,14] [0,4,5,8,13] [8,9,11,0,5,0,0,0,4,2,0,14,0,5,1])
noncomputable def l179 : Cert := (.leaf [1,2,9,11,14] [0,5,8,13] [8,9,11,0,0,0,0,0,5,2,0,14,0,5,1])
noncomputable def l180 : Cert := (.leaf [1,2,9,11,14] [0,6,8,13] [8,9,11,0,0,0,0,0,6,2,0,14,0,6,1])
noncomputable def l181 : Cert := (.leaf [1,2,9,11,14] [0,5,7,8,13] [7,9,11,0,0,0,0,8,7,2,0,14,0,5,1])
noncomputable def l182 : Cert := (.leaf [1,2,10,11,14] [0,3,4,5,8,9,13] [8,10,11,4,5,0,0,0,9,3,2,14,0,5,1])
noncomputable def l183 : Cert := (.leaf [1,2,9,11,14] [0,5,8,10,13] [8,9,11,0,0,0,0,0,10,2,13,14,0,5,1])
noncomputable def l184 : Cert := (.leaf [1,2,9,11,14] [0,5,8,12,13] [8,9,11,0,0,0,0,0,12,2,0,14,5,5,1])
noncomputable def l185 : Cert := (.leaf [1,2,9,11,14] [0,5,8,13] [8,9,11,0,0,0,0,0,13,2,0,14,0,5,1])
noncomputable def l188 : Cert := (.leaf [1,3,4,6,9] [0,2,5,7,11,13,14] [7,9,11,4,6,0,1,2,0,3,0,14,0,5,0])
noncomputable def l191 : Cert := (.leaf [1,3,4,9,14] [0,2,6,7,13] [7,9,6,4,14,0,0,2,0,3,0,0,0,6,1])
noncomputable def l192 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,13] [7,9,13,4,14,0,0,2,0,3,0,0,0,5,1])
noncomputable def l195 : Cert := (.leaf [1,2,4,9,14] [3,5,11,12,13] [0,9,4,12,14,11,0,0,0,2,0,3,5,5,1])
noncomputable def l196 : Cert := (.leaf [1,2,4,9,14] [0,3,5,8,11,12,13] [8,9,4,12,14,0,0,0,11,2,0,3,5,5,1])
noncomputable def l200 : Cert := (.leaf [1,2,9,14] [0,4,5,8,11,13] [8,9,14,0,5,0,0,0,11,2,0,4,0,5,1])
noncomputable def l203 : Cert := (.leaf [0,1,2,7,9] [5,6,13,14] [7,9,0,0,0,6,14,1,0,2,0,0,0,5,5])
noncomputable def l204 : Cert := (.leaf [1,2,9] [5,6,13,14] [0,9,1,0,0,6,14,0,0,2,0,0,0,5,5])
noncomputable def l205 : Cert := (.leaf [1,2,7,9] [5,6,13,14] [0,9,7,0,0,6,14,1,0,2,0,0,0,5,5])
noncomputable def l206 : Cert := (.leaf [1,2,8,9] [5,6,13,14] [0,9,8,0,0,6,14,0,1,2,0,0,0,5,5])
noncomputable def l207 : Cert := (.leaf [1,2,9] [5,6,13,14] [0,9,9,0,0,6,14,0,0,2,0,0,0,5,5])
noncomputable def l208 : Cert := (.leaf [1,2,10] [5,6,13,14] [0,10,10,0,0,6,14,0,0,0,2,0,0,5,5])
noncomputable def l212 : Cert := (.leaf [0,1,3,4,7,9] [5,6,13,14] [7,9,0,4,0,6,14,1,0,3,0,0,0,5,5])
noncomputable def l213 : Cert := (.leaf [1,3,4,9] [5,6,13,14] [0,9,0,4,1,6,14,0,0,3,0,0,0,5,5])
noncomputable def l214 : Cert := (.leaf [1,2,3,4,9] [5,6,13,14] [0,9,3,4,2,6,14,0,0,2,0,0,0,5,5])
noncomputable def l215 : Cert := (.leaf [1,3,4,9] [5,6,13,14] [0,9,0,4,3,6,14,0,0,3,0,0,0,5,5])
noncomputable def l216 : Cert := (.leaf [1,3,4,7,9] [5,6,13,14] [0,9,0,4,7,6,14,1,0,3,0,0,0,5,5])
noncomputable def l217 : Cert := (.leaf [1,3,4,8,9] [5,6,13,14] [0,9,0,4,8,6,14,0,1,3,0,0,0,5,5])
noncomputable def l218 : Cert := (.leaf [1,3,4,9] [5,6,13,14] [0,9,0,4,9,6,14,0,0,3,0,0,0,5,5])
noncomputable def l219 : Cert := (.leaf [1,3,4,10] [5,6,13,14] [0,10,0,4,10,6,14,0,0,0,3,0,0,5,5])
noncomputable def l220 : Cert := (.leaf [1,2,4,9,11] [5,6,13,14] [0,9,11,0,11,6,14,0,0,2,0,4,0,5,5])
noncomputable def l221 : Cert := (.leaf [1,3,4,9,12] [5,6,13,14] [0,9,0,4,12,6,14,0,0,3,0,0,4,5,5])
noncomputable def l223 : Cert := (.leaf [0,1,2,7,9,11] [5,6,13,14] [7,9,11,0,0,6,14,1,0,2,0,0,0,5,5])
noncomputable def l224 : Cert := (.leaf [1,2,9,11] [5,6,13,14] [0,9,11,0,0,6,14,0,0,2,0,1,0,5,5])
noncomputable def l225 : Cert := (.leaf [1,2,9,11] [5,6,13,14] [0,9,11,0,0,6,14,0,0,2,0,2,0,5,5])
noncomputable def l226 : Cert := (.leaf [1,2,7,9,11] [5,6,13,14] [0,9,11,0,0,6,14,1,0,2,0,7,0,5,5])
noncomputable def l227 : Cert := (.leaf [1,2,8,9,11] [5,6,13,14] [0,9,11,0,0,6,14,0,1,2,0,8,0,5,5])
noncomputable def l228 : Cert := (.leaf [1,2,9,11] [5,6,13,14] [0,9,11,0,0,6,14,0,0,2,0,9,0,5,5])
noncomputable def l229 : Cert := (.leaf [1,2,10,11] [5,6,13,14] [0,10,11,0,0,6,14,0,0,0,2,10,0,5,5])
noncomputable def l233 : Cert := (.leaf [0,1,2,4,5,7,9,11] [3,6,12,13] [7,9,11,12,5,0,3,1,0,2,0,4,13,6])
noncomputable def l234 : Cert := (.leaf [0,1,3,4,5,7,9] [6,12,13] [7,9,0,4,5,0,12,1,0,3,0,0,13,6])
noncomputable def l235 : Cert := (.leaf [0,1,2,4,5,7,9,11] [3,12,13] [7,9,11,12,5,0,0,1,0,2,0,4,13,3])
noncomputable def l236 : Cert := (.leaf [0,1,3,4,5,7,9] [12,13] [7,9,0,4,5,0,0,1,0,3,0,0,13,12])
noncomputable def l245 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,13] [7,9,5,4,6,0,14,2,0,3,0,0,0,5,1])
noncomputable def l246 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,12,13] [7,9,12,4,6,0,14,2,0,3,0,0,5,5,1])
noncomputable def l247 : Cert := (.leaf [1,3,4,6,9,14] [5,13] [0,9,0,4,6,13,14,0,0,3,0,0,0,5,1])
noncomputable def l248 : Cert := (.leaf [1,3,4,6,9,14] [0,5,8,13] [8,9,0,4,6,0,14,0,0,3,0,0,0,5,1])
noncomputable def l249 : Cert := (.leaf [1,2,4,6,9,11,14] [0,3,5,8,13] [8,9,11,5,6,0,14,0,3,2,0,4,0,5,1])
noncomputable def l250 : Cert := (.leaf [1,3,4,6,9,14] [0,5,8,13] [8,9,0,4,6,0,14,0,5,3,0,0,0,5,1])
noncomputable def l251 : Cert := (.leaf [1,3,4,6,9,14] [0,5,7,8,13] [7,9,0,4,6,0,14,8,7,3,0,0,0,5,1])
noncomputable def l252 : Cert := (.leaf [1,2,4,6,10,11,14] [0,3,5,8,9,13] [8,10,11,5,6,0,14,0,9,3,2,4,0,5,1])
noncomputable def l253 : Cert := (.leaf [1,2,4,6,9,11,14] [0,3,5,8,10,13] [8,9,11,5,6,0,14,0,10,2,3,4,0,5,1])
noncomputable def l254 : Cert := (.leaf [1,3,4,6,9,14] [0,5,8,12,13] [8,9,0,4,6,0,14,0,12,3,0,0,5,5,1])
noncomputable def l255 : Cert := (.leaf [1,3,4,6,9,14] [0,5,8,13] [8,9,0,4,6,0,14,0,13,3,0,0,0,5,1])
noncomputable def l257 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,11,13] [7,9,11,4,6,0,14,2,0,3,0,5,0,5,1])
noncomputable def l258 : Cert := (.leaf [1,3,4,6,9,14] [0,2,5,7,11,12,13] [7,9,11,4,6,0,14,2,0,3,0,12,5,5,1])
noncomputable def l260 : Cert := (.leaf [1,3,4,6,9] [0,2,5,7,13,14] [7,9,14,4,6,0,1,2,0,3,0,0,0,5,0])
noncomputable def l261 : Cert := (.leaf [1,3,4,6,9] [0,5,8,13,14] [8,9,0,4,6,0,1,0,14,3,0,0,0,5,0])
noncomputable def l262 : Cert := (.leaf [1,3,5,6,9] [0,2,4,7,11,13,14] [7,9,11,5,13,6,1,2,0,3,0,4,0,14,0])
noncomputable def l267 : Cert := (.leaf [1,2,9,14] [5,6,13] [0,9,14,0,0,6,5,0,0,2,0,0,0,5,1])
noncomputable def l282 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,13] [7,9,5,4,14,0,0,2,0,3,0,0,0,5,1])
noncomputable def l283 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,12,13] [7,9,12,4,14,0,0,2,0,3,0,0,5,5,1])
noncomputable def l284 : Cert := (.leaf [1,3,4,9,14] [5,13] [0,9,0,4,14,13,0,0,0,3,0,0,0,5,1])
noncomputable def l285 : Cert := (.leaf [1,3,4,9,14] [5,6,13] [0,9,0,4,14,6,5,0,0,3,0,0,0,5,1])
noncomputable def l286 : Cert := (.leaf [1,3,4,9,14] [0,5,8,13] [8,9,0,4,14,0,0,0,0,3,0,0,0,5,1])
noncomputable def l287 : Cert := (.leaf [1,2,4,9,11,14] [0,3,5,8,13] [8,9,11,5,14,0,0,0,3,2,0,4,0,5,1])
noncomputable def l288 : Cert := (.leaf [1,3,4,9,14] [0,5,8,13] [8,9,0,4,14,0,0,0,5,3,0,0,0,5,1])
noncomputable def l289 : Cert := (.leaf [1,3,4,9,14] [0,6,8,13] [8,9,0,4,14,0,0,0,6,3,0,0,0,6,1])
noncomputable def l290 : Cert := (.leaf [1,3,4,9,14] [0,5,7,8,13] [7,9,0,4,14,0,0,8,7,3,0,0,0,5,1])
noncomputable def l291 : Cert := (.leaf [1,2,4,10,11,14] [0,3,5,8,9,13] [8,10,11,5,14,0,0,0,9,3,2,4,0,5,1])
noncomputable def l292 : Cert := (.leaf [1,2,4,9,11,14] [0,3,5,8,10,13] [8,9,11,5,14,0,0,0,10,2,3,4,0,5,1])
noncomputable def l293 : Cert := (.leaf [1,3,4,9,14] [0,5,8,12,13] [8,9,0,4,14,0,0,0,12,3,0,0,5,5,1])
noncomputable def l294 : Cert := (.leaf [1,3,4,9,14] [0,5,8,13] [8,9,0,4,14,0,0,0,13,3,0,0,0,5,1])
noncomputable def l296 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,11,13] [7,9,11,4,14,0,0,2,0,3,0,5,0,5,1])
noncomputable def l297 : Cert := (.leaf [1,3,4,9,14] [0,2,5,7,11,12,13] [7,9,11,4,14,0,0,2,0,3,0,12,5,5,1])
noncomputable def l303 : Cert := (.leaf [1,2,4,6,9,11,14] [0,3,5,8,13] [8,9,11,13,6,0,14,0,3,2,0,4,0,5,1])
noncomputable def l304 : Cert := (.leaf [1,2,4,6,10,11,14] [0,3,5,8,9,13] [8,10,11,13,6,0,14,0,9,3,2,4,0,5,1])
noncomputable def l305 : Cert := (.leaf [1,2,4,6,9,11,14] [0,3,5,8,10,13] [8,9,11,13,6,0,14,0,10,2,3,4,0,5,1])
noncomputable def l307 : Cert := (.leaf [1,3,5,6,9,12] [0,2,4,7,11,13,14] [7,9,11,12,13,6,1,2,0,3,0,4,5,14,0])
noncomputable def l322 : Cert := (.leaf [1,2,4,9,11,14] [0,3,5,8,13] [8,9,11,13,14,0,0,0,3,2,0,4,0,5,1])
noncomputable def l323 : Cert := (.leaf [1,2,4,10,11,14] [0,3,5,8,9,13] [8,10,11,13,14,0,0,0,9,3,2,4,0,5,1])
noncomputable def l324 : Cert := (.leaf [1,2,4,9,11,14] [0,3,5,8,10,13] [8,9,11,13,14,0,0,0,10,2,3,4,0,5,1])
noncomputable def l348 : Cert := (.leaf [0,1,7,10] [5,6,12,13,14] [7,10,0,0,0,6,14,1,0,0,0,0,5,5,12])
noncomputable def l349 : Cert := (.leaf [0,1,5,7,10] [4,6,12,13,14] [7,10,0,0,13,0,14,1,0,0,5,0,4,6,12])
noncomputable def l350 : Cert := (.leaf [0,1,2,7,9,11] [5,6,12,13,14] [7,9,11,0,0,6,14,1,0,2,0,0,5,5,12])
noncomputable def l351 : Cert := (.leaf [1,2,9,11] [5,6,12,13,14] [0,9,11,0,0,6,14,0,0,2,0,1,5,5,12])
noncomputable def l352 : Cert := (.leaf [1,2,9,11] [5,6,12,13,14] [0,9,11,0,0,6,14,0,0,2,0,2,5,5,12])
noncomputable def l353 : Cert := (.leaf [0,1,2,5,7,9,11] [4,6,12,13,14] [7,9,11,0,13,0,14,1,0,2,0,5,4,6,12])
noncomputable def l354 : Cert := (.leaf [1,2,7,9,11] [5,6,12,13,14] [0,9,11,0,0,6,14,1,0,2,0,7,5,5,12])
noncomputable def l355 : Cert := (.leaf [1,2,8,9,11] [5,6,12,13,14] [0,9,11,0,0,6,14,0,1,2,0,8,5,5,12])
noncomputable def l356 : Cert := (.leaf [1,2,9,11] [5,6,12,13,14] [0,9,11,0,0,6,14,0,0,2,0,9,5,5,12])
noncomputable def l357 : Cert := (.leaf [1,2,10,11] [5,6,12,13,14] [0,10,11,0,0,6,14,0,0,0,2,10,5,5,12])
noncomputable def l358 : Cert := (.leaf [0,1,3,4,5,7,9] [6,12,13,14] [7,9,0,4,5,0,14,1,0,3,0,0,13,6,12])
noncomputable def d15 : Cert := (.split 5 1 l11 (.split 5 2 l97 (.split 5 3 l12 (.split 5 4 (.leaf [1,4,5,10] [0,2,3,6,7,12,13] [7,10,3,12,5,4,0,2,0,0,4,0,0,6]) (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [1,4,5,10,11] [0,2,3,6,7,12,13] [7,10,3,12,5,11,0,2,0,0,4,4,0,6]) (.split 5 12 l17 (.split 5 13 (.leaf [0,1,3,7,9,12] [5,13] [7,9,0,12,0,13,0,1,0,3,0,0,0,5]) (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d27 : Cert := (.split 12 0 d15 (.split 12 1 l33 (.split 12 2 (.leaf [0,1,4,5,7,10] [2,3,6,12,13,14] [7,10,3,12,5,0,14,1,0,0,4,0,2,6,3]) (.split 12 3 l34 (.split 12 6 l35 (.split 12 7 l36 (.split 12 8 l37 (.split 12 9 l38 (.split 12 10 l39 (.split 12 11 (.leaf [0,1,4,5,7,10] [3,6,11,12,13,14] [7,10,0,12,5,0,14,1,0,0,4,3,11,6,3]) (.split 12 13 (.leaf [0,1,2,4,5,7,9,11] [3,6,12,13,14] [7,9,11,12,5,0,14,1,0,2,0,4,13,6,3]) (.split 12 14 l40 (.dead 12)))))))))))))
noncomputable def d55 : Cert := (.split 4 0 l70 (.split 4 1 l71 (.split 4 2 l72 (.split 4 3 l110 (.split 4 6 l105 (.split 4 7 l73 (.split 4 8 l74 (.split 4 9 l75 (.split 4 10 l76 (.split 4 11 l77 (.split 4 12 l111 (.split 4 14 l106 (.dead 4)))))))))))))
noncomputable def d57 : Cert := (.split 11 0 l81 (.split 11 1 l82 (.split 11 2 l83 (.split 11 5 l84 (.split 11 6 (.leaf [1,6,10,11,14] [0,2,3,4,5,7,13] [7,10,3,4,5,0,14,2,0,0,11,6,0,5,1]) (.split 11 7 l85 (.split 11 8 l86 (.split 11 9 l87 (.split 11 10 l88 (.split 11 12 l89 (.split 11 13 d55 (.split 11 14 (.leaf [1,10,11,14] [0,2,3,4,5,7,13] [7,10,3,4,5,0,0,2,0,0,11,14,0,5,1]) (.dead 11)))))))))))))
noncomputable def d81 : Cert := (.split 8 0 (.leaf [1,2,6,9,11,14] [0,5,8,13] [8,9,11,0,0,0,14,0,0,2,0,6,0,5,1]) (.split 8 3 (.leaf [1,2,6,9,11,14] [0,3,4,5,8,13] [8,9,11,4,5,0,14,0,3,2,0,6,0,5,1]) (.split 8 4 l128 (.split 8 5 (.leaf [1,2,6,9,11,14] [0,5,8,13] [8,9,11,0,0,0,14,0,5,2,0,6,0,5,1]) (.split 8 6 l144 (.split 8 7 (.leaf [1,2,6,9,11,14] [0,5,7,8,13] [7,9,11,0,0,0,14,8,7,2,0,6,0,5,1]) (.split 8 9 (.leaf [1,2,6,10,11,14] [0,3,4,5,8,9,13] [8,10,11,4,5,0,14,0,9,3,2,6,0,5,1]) (.split 8 10 (.leaf [1,2,6,9,11,14] [0,5,8,10,13] [8,9,11,0,0,0,14,0,10,2,13,6,0,5,1]) (.split 8 11 (.leaf [1,2,3,4,5,9] [0,6,8,11,13] [8,9,3,4,5,2,0,0,11,2,0,6,0,6]) (.split 8 12 (.leaf [1,2,6,9,11,14] [0,5,8,12,13] [8,9,11,0,0,0,14,0,12,2,0,6,5,5,1]) (.split 8 13 (.leaf [1,2,6,9,11,14] [0,5,8,13] [8,9,11,0,0,0,14,0,13,2,0,6,0,5,1]) (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d100 : Cert := (.split 2 0 l61 (.split 2 1 l62 (.split 2 4 l149 (.split 2 5 l63 (.split 2 6 l150 (.split 2 7 l64 (.split 2 8 l65 (.split 2 9 l66 (.split 2 10 l67 (.split 2 12 l68 (.split 2 13 l139 (.split 2 14 l151 (.dead 2)))))))))))))
noncomputable def d104 : Cert := (.split 5 1 l11 (.split 5 2 d81 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 d100 (.split 5 12 l17 (.split 5 13 (.leaf [1,2,6,9,11,14] [5,13] [0,9,11,0,0,13,14,0,0,2,0,6,0,5,1]) (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d115 : Cert := (.split 13 0 l41 (.split 13 1 d104 (.split 13 2 l42 (.split 13 3 (.leaf [1,2,6,9,11,14] [3,4,13] [0,9,11,4,13,0,14,0,0,2,0,6,0,3,1]) (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 (.leaf [1,2,6,9,11,14] [4,12,13] [0,9,11,0,13,0,14,0,0,2,0,6,4,12,1]) (.split 13 14 (.leaf [0,1,2,6,7,9,11] [3,4,13,14] [7,9,11,4,13,0,0,1,0,2,0,6,0,14,3]) (.dead 13)))))))))))))
noncomputable def d123 : Cert := (.split 4 0 l70 (.split 4 1 l71 (.split 4 2 l72 (.split 4 3 (.leaf [1,3,4,9] [0,2,6,7,11,13] [7,9,11,4,3,0,0,2,0,3,0,6,0,6]) (.split 4 6 d115 (.split 4 7 l73 (.split 4 8 l74 (.split 4 9 l75 (.split 4 10 l76 (.split 4 11 l77 (.split 4 12 l122 (.split 4 14 l123 (.dead 4)))))))))))))
noncomputable def d141 : Cert := (.split 4 0 l70 (.split 4 1 l71 (.split 4 2 l72 (.split 4 3 l110 (.split 4 6 l158 (.split 4 7 l73 (.split 4 8 l74 (.split 4 9 l75 (.split 4 10 l76 (.split 4 11 l77 (.split 4 12 l111 (.split 4 14 l159 (.dead 4)))))))))))))
noncomputable def d169 : Cert := (.split 8 0 l176 (.split 8 3 l177 (.split 8 4 l178 (.split 8 5 l179 (.split 8 6 l180 (.split 8 7 l181 (.split 8 9 l182 (.split 8 10 l183 (.split 8 11 l196 (.split 8 12 l184 (.split 8 13 l185 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d180 : Cert := (.split 5 1 l11 (.split 5 2 d169 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l195 (.split 5 12 l17 (.split 5 13 l172 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d202 : Cert := (.split 8 0 l176 (.split 8 3 l177 (.split 8 4 l178 (.split 8 5 l179 (.split 8 6 l180 (.split 8 7 l181 (.split 8 9 l182 (.split 8 10 l183 (.split 8 11 l200 (.split 8 12 l184 (.split 8 13 l185 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d213 : Cert := (.split 5 1 l11 (.split 5 2 d202 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l151 (.split 5 12 l17 (.split 5 13 l172 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d214 : Cert := (.split 2 0 l61 (.split 2 1 l62 (.split 2 4 d180 (.split 2 5 l63 (.split 2 6 l191 (.split 2 7 l64 (.split 2 8 l65 (.split 2 9 l66 (.split 2 10 l67 (.split 2 12 l68 (.split 2 13 l192 (.split 2 14 d213 (.dead 2)))))))))))))
noncomputable def d225 : Cert := (.split 13 0 l41 (.split 13 1 d214 (.split 13 2 l42 (.split 13 3 (.leaf [1,2,9,11,14] [3,4,13] [0,9,11,4,13,0,0,0,0,2,0,14,0,3,1]) (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 (.leaf [1,2,9,11,14] [4,12,13] [0,9,11,0,13,0,0,0,0,2,0,14,4,12,1]) (.split 13 14 (.leaf [1,3,4,5,6,9] [0,2,7,11,13,14] [7,9,11,4,5,6,1,2,0,3,0,14,0,14,0]) (.dead 13)))))))))))))
noncomputable def d226 : Cert := (.split 4 0 l70 (.split 4 1 l71 (.split 4 2 l72 (.split 4 3 (.leaf [1,3,4,9] [0,2,5,7,11,13,14] [7,9,11,4,3,0,0,2,0,3,0,14,0,5,0]) (.split 4 6 l188 (.split 4 7 l73 (.split 4 8 l74 (.split 4 9 l75 (.split 4 10 l76 (.split 4 11 l77 (.split 4 12 l170 (.split 4 14 d225 (.dead 4)))))))))))))
noncomputable def d238 : Cert := (.split 6 1 d226 (.split 6 2 l19 (.split 6 3 (.leaf [1,2,9,11,14] [3,4,6,13] [0,9,11,4,13,0,3,0,0,2,0,14,0,6,1]) (.split 6 4 l20 (.split 6 5 l174 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 (.leaf [1,2,9,11,14] [5,6,12,13] [0,9,11,0,0,6,12,0,0,2,0,14,5,5,1]) (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d239 : Cert := (.split 11 0 l81 (.split 11 1 l82 (.split 11 2 l83 (.split 11 5 l84 (.split 11 6 d123 (.split 11 7 l85 (.split 11 8 l86 (.split 11 9 l87 (.split 11 10 l88 (.split 11 12 l89 (.split 11 13 d141 (.split 11 14 d238 (.dead 11)))))))))))))
noncomputable def d241 : Cert := (.split 10 0 (.leaf [0,1,7,10] [3,4,6,13,14] [7,10,0,4,13,0,14,1,0,0,0,0,0,6,3]) (.split 10 1 l27 (.split 10 4 d27 (.split 10 5 (.leaf [0,1,5,7,10] [3,4,6,13,14] [7,10,0,4,13,0,14,1,0,0,5,0,0,6,3]) (.split 10 6 l28 (.split 10 7 l29 (.split 10 8 l30 (.split 10 9 l31 (.split 10 11 d57 (.split 10 12 (.leaf [0,1,5,7,10,12] [3,4,6,13,14] [7,10,0,4,13,0,14,1,0,0,12,0,5,6,3]) (.split 10 13 d239 (.split 10 14 l32 (.dead 10)))))))))))))
noncomputable def d280 : Cert := (.split 8 0 l248 (.split 8 3 l249 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l252 (.split 8 10 l253 (.split 8 11 (.leaf [1,2,4,6,9] [0,3,5,8,11,13] [8,9,4,5,6,0,1,0,11,2,0,3,0,5]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l261 (.dead 8)))))))))))))
noncomputable def d291 : Cert := (.split 5 1 l11 (.split 5 2 d280 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l149 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d306 : Cert := (.split 8 0 l248 (.split 8 3 l249 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l252 (.split 8 10 l253 (.split 8 11 (.leaf [1,2,6,9] [0,3,5,8,11,13] [8,9,6,5,0,0,1,0,11,2,0,3,0,5]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l261 (.dead 8)))))))))))))
noncomputable def d317 : Cert := (.split 5 1 l11 (.split 5 2 d306 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l150 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d325 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d291 (.split 2 5 l245 (.split 2 6 d317 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l246 (.split 2 13 l139 (.split 2 14 l260 (.dead 2)))))))))))))
noncomputable def d336 : Cert := (.split 13 0 l41 (.split 13 1 d325 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 l262 (.dead 13)))))))))))))
noncomputable def d344 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l257 (.split 11 6 d336 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l258 (.split 11 13 l158 (.split 11 14 l188 (.dead 11)))))))))))))
noncomputable def d368 : Cert := (.split 8 0 l248 (.split 8 3 l249 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l252 (.split 8 10 l253 (.split 8 11 (.leaf [1,2,4,6,9,14] [0,3,5,8,11,13] [8,9,4,5,6,0,14,0,11,2,0,3,0,5,1]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d379 : Cert := (.split 5 1 l11 (.split 5 2 d368 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l149 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d394 : Cert := (.split 8 0 l248 (.split 8 3 l249 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l252 (.split 8 10 l253 (.split 8 11 (.leaf [1,2,6,9,14] [0,3,5,8,11,13] [8,9,6,5,0,0,14,0,11,2,0,3,0,5,1]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d405 : Cert := (.split 5 1 l11 (.split 5 2 d394 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l150 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d413 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d379 (.split 2 5 l245 (.split 2 6 d405 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l246 (.split 2 13 l139 (.split 2 14 l267 (.dead 2)))))))))))))
noncomputable def d424 : Cert := (.split 13 0 l41 (.split 13 1 d413 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 (.leaf [1,3,5,6,9] [0,2,4,7,11,13,14] [7,9,11,5,13,6,5,2,0,3,0,4,0,14,0]) (.dead 13)))))))))))))
noncomputable def d432 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l257 (.split 11 6 d424 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l258 (.split 11 13 l158 (.split 11 14 l174 (.dead 11)))))))))))))
noncomputable def d440 : Cert := (.split 6 1 d344 (.split 6 2 l19 (.split 6 3 l233 (.split 6 4 l20 (.split 6 5 d432 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 l234 (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d474 : Cert := (.split 8 0 l286 (.split 8 3 l287 (.split 8 4 l178 (.split 8 5 l288 (.split 8 6 l289 (.split 8 7 l290 (.split 8 9 l291 (.split 8 10 l292 (.split 8 11 l196 (.split 8 12 l293 (.split 8 13 l294 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d485 : Cert := (.split 5 1 l11 (.split 5 2 d474 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l195 (.split 5 12 l17 (.split 5 13 l284 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d507 : Cert := (.split 8 0 l286 (.split 8 3 l287 (.split 8 4 l178 (.split 8 5 l288 (.split 8 6 l289 (.split 8 7 l290 (.split 8 9 l291 (.split 8 10 l292 (.split 8 11 l200 (.split 8 12 l293 (.split 8 13 l294 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d518 : Cert := (.split 5 1 l11 (.split 5 2 d507 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l151 (.split 5 12 l17 (.split 5 13 l284 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d519 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d485 (.split 2 5 l282 (.split 2 6 l191 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l283 (.split 2 13 l192 (.split 2 14 d518 (.dead 2)))))))))))))
noncomputable def d530 : Cert := (.split 13 0 l41 (.split 13 1 d519 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 l262 (.dead 13)))))))))))))
noncomputable def d531 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l296 (.split 11 6 l123 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l297 (.split 11 13 l159 (.split 11 14 d530 (.dead 11)))))))))))))
noncomputable def d543 : Cert := (.split 6 1 d531 (.split 6 2 l19 (.split 6 3 l233 (.split 6 4 l20 (.split 6 5 l285 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 l234 (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d544 : Cert := (.split 4 0 l212 (.split 4 1 l213 (.split 4 2 l214 (.split 4 3 l215 (.split 4 6 d440 (.split 4 7 l216 (.split 4 8 l217 (.split 4 9 l218 (.split 4 10 l219 (.split 4 11 l220 (.split 4 12 l221 (.split 4 14 d543 (.dead 4)))))))))))))
noncomputable def d575 : Cert := (.split 8 0 l248 (.split 8 3 l303 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l304 (.split 8 10 l305 (.split 8 11 (.leaf [1,2,4,6,9] [0,3,5,8,11,13] [8,9,4,13,6,0,1,0,11,2,0,3,0,5]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l261 (.dead 8)))))))))))))
noncomputable def d586 : Cert := (.split 5 1 l11 (.split 5 2 d575 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l149 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d601 : Cert := (.split 8 0 l248 (.split 8 3 l303 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l304 (.split 8 10 l305 (.split 8 11 (.leaf [1,2,6,9] [0,3,5,8,11,13] [8,9,6,13,0,0,1,0,11,2,0,3,0,5]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l261 (.dead 8)))))))))))))
noncomputable def d612 : Cert := (.split 5 1 l11 (.split 5 2 d601 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l150 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d620 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d586 (.split 2 5 l245 (.split 2 6 d612 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l246 (.split 2 13 l139 (.split 2 14 l260 (.dead 2)))))))))))))
noncomputable def d631 : Cert := (.split 13 0 l41 (.split 13 1 d620 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 l307 (.dead 13)))))))))))))
noncomputable def d639 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l257 (.split 11 6 d631 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l258 (.split 11 13 l158 (.split 11 14 l188 (.dead 11)))))))))))))
noncomputable def d663 : Cert := (.split 8 0 l248 (.split 8 3 l303 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l304 (.split 8 10 l305 (.split 8 11 (.leaf [1,2,4,6,9,14] [0,3,5,8,11,13] [8,9,4,13,6,0,14,0,11,2,0,3,0,5,1]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d674 : Cert := (.split 5 1 l11 (.split 5 2 d663 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l149 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d689 : Cert := (.split 8 0 l248 (.split 8 3 l303 (.split 8 4 l128 (.split 8 5 l250 (.split 8 6 l144 (.split 8 7 l251 (.split 8 9 l304 (.split 8 10 l305 (.split 8 11 (.leaf [1,2,6,9,14] [0,3,5,8,11,13] [8,9,6,13,0,0,14,0,11,2,0,3,0,5,1]) (.split 8 12 l254 (.split 8 13 l255 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d700 : Cert := (.split 5 1 l11 (.split 5 2 d689 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l150 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d708 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d674 (.split 2 5 l245 (.split 2 6 d700 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l246 (.split 2 13 l139 (.split 2 14 l267 (.dead 2)))))))))))))
noncomputable def d719 : Cert := (.split 13 0 l41 (.split 13 1 d708 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 (.leaf [1,3,5,6,9,12] [0,2,4,7,11,13,14] [7,9,11,12,13,6,5,2,0,3,0,4,5,14,0]) (.dead 13)))))))))))))
noncomputable def d727 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l257 (.split 11 6 d719 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l258 (.split 11 13 l158 (.split 11 14 l174 (.dead 11)))))))))))))
noncomputable def d735 : Cert := (.split 6 1 d639 (.split 6 2 l19 (.split 6 3 l233 (.split 6 4 l20 (.split 6 5 d727 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 l234 (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d769 : Cert := (.split 8 0 l286 (.split 8 3 l322 (.split 8 4 l178 (.split 8 5 l288 (.split 8 6 l289 (.split 8 7 l290 (.split 8 9 l323 (.split 8 10 l324 (.split 8 11 l196 (.split 8 12 l293 (.split 8 13 l294 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d780 : Cert := (.split 5 1 l11 (.split 5 2 d769 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l195 (.split 5 12 l17 (.split 5 13 l284 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d802 : Cert := (.split 8 0 l286 (.split 8 3 l322 (.split 8 4 l178 (.split 8 5 l288 (.split 8 6 l289 (.split 8 7 l290 (.split 8 9 l323 (.split 8 10 l324 (.split 8 11 l200 (.split 8 12 l293 (.split 8 13 l294 (.split 8 14 l146 (.dead 8)))))))))))))
noncomputable def d813 : Cert := (.split 5 1 l11 (.split 5 2 d802 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l151 (.split 5 12 l17 (.split 5 13 l284 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d814 : Cert := (.split 2 0 l203 (.split 2 1 l204 (.split 2 4 d780 (.split 2 5 l282 (.split 2 6 l191 (.split 2 7 l205 (.split 2 8 l206 (.split 2 9 l207 (.split 2 10 l208 (.split 2 12 l283 (.split 2 13 l192 (.split 2 14 d813 (.dead 2)))))))))))))
noncomputable def d825 : Cert := (.split 13 0 l41 (.split 13 1 d814 (.split 13 2 l42 (.split 13 3 l235 (.split 13 4 l43 (.split 13 7 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l236 (.split 13 14 l307 (.dead 13)))))))))))))
noncomputable def d826 : Cert := (.split 11 0 l223 (.split 11 1 l224 (.split 11 2 l225 (.split 11 5 l296 (.split 11 6 l123 (.split 11 7 l226 (.split 11 8 l227 (.split 11 9 l228 (.split 11 10 l229 (.split 11 12 l297 (.split 11 13 l159 (.split 11 14 d825 (.dead 11)))))))))))))
noncomputable def d838 : Cert := (.split 6 1 d826 (.split 6 2 l19 (.split 6 3 l233 (.split 6 4 l20 (.split 6 5 l285 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 l234 (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d839 : Cert := (.split 4 0 l212 (.split 4 1 l213 (.split 4 2 l214 (.split 4 3 l215 (.split 4 6 d735 (.split 4 7 l216 (.split 4 8 l217 (.split 4 9 l218 (.split 4 10 l219 (.split 4 11 l220 (.split 4 12 l221 (.split 4 14 d838 (.dead 4)))))))))))))
noncomputable def d841 : Cert := (.split 3 0 (.leaf [0,1,3,7,9] [5,6,13,14] [7,9,0,0,0,6,14,1,0,3,0,0,0,5,5]) (.split 3 1 l4 (.split 3 2 (.leaf [1,2,3,9] [5,6,13,14] [0,9,3,2,0,6,14,0,0,2,0,0,0,5,5]) (.split 3 5 d544 (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 (.leaf [1,3,9,11] [5,6,13,14] [0,9,0,11,0,6,14,0,0,3,0,3,0,5,5]) (.split 3 13 d839 (.split 3 14 l10 (.dead 3)))))))))))))
noncomputable def d843 : Cert := (.split 12 0 (.leaf [0,1,3,7,9,12] [5,6,13,14] [7,9,0,12,0,6,14,1,0,3,0,0,0,5,5]) (.split 12 1 l33 (.split 12 2 (.leaf [1,2,3,9,12] [5,6,13,14] [0,9,3,12,0,6,14,0,0,2,0,0,2,5,5]) (.split 12 3 l34 (.split 12 6 l35 (.split 12 7 l36 (.split 12 8 l37 (.split 12 9 l38 (.split 12 10 l39 (.split 12 11 (.leaf [1,3,9,11,12] [5,6,13,14] [0,9,0,12,0,6,14,0,0,3,0,3,11,5,5]) (.split 12 13 d841 (.split 12 14 l40 (.dead 12)))))))))))))
noncomputable def d890 : Cert := (.split 5 1 l11 (.split 5 2 l97 (.split 5 3 l12 (.split 5 4 l124 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l156 (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d902 : Cert := (.split 12 0 d890 (.split 12 1 l33 (.split 12 2 (.leaf [0,1,3,4,5,7,9] [2,6,11,12,13,14] [7,9,11,4,5,0,14,1,0,3,0,6,2,6,12]) (.split 12 3 l34 (.split 12 6 l35 (.split 12 7 l36 (.split 12 8 l37 (.split 12 9 l38 (.split 12 10 l39 (.split 12 11 (.leaf [0,1,3,4,5,7,9] [6,11,12,13,14] [7,9,0,4,5,0,14,1,0,3,0,6,11,6,12]) (.split 12 13 l358 (.split 12 14 l40 (.dead 12)))))))))))))
noncomputable def d921 : Cert := (.split 5 1 l11 (.split 5 2 (.leaf [0,1,3,4,6,7,9] [2,5,11,12,13,14] [7,9,11,4,6,2,0,1,0,3,0,14,5,5,12]) (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [0,1,3,4,6,7,9] [5,11,12,13,14] [7,9,0,4,6,11,0,1,0,3,0,14,5,5,12]) (.split 5 12 l17 (.split 5 13 l247 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d922 : Cert := (.split 11 0 l350 (.split 11 1 l351 (.split 11 2 l352 (.split 11 5 l353 (.split 11 6 d902 (.split 11 7 l354 (.split 11 8 l355 (.split 11 9 l356 (.split 11 10 l357 (.split 11 12 l258 (.split 11 13 l158 (.split 11 14 d921 (.dead 11)))))))))))))
noncomputable def d924 : Cert := (.split 10 0 l348 (.split 10 1 l27 (.split 10 4 (.leaf [1,4,6,10,14] [0,2,3,5,7,12,13] [7,10,3,12,6,0,14,2,0,0,4,0,5,5,1]) (.split 10 5 l349 (.split 10 6 l28 (.split 10 7 l29 (.split 10 8 l30 (.split 10 9 l31 (.split 10 11 l105 (.split 10 12 (.leaf [1,4,6,10,12,14] [0,2,3,5,7,13] [7,10,3,13,6,0,14,2,0,0,12,0,4,5,1]) (.split 10 13 d922 (.split 10 14 l32 (.dead 10)))))))))))))
noncomputable def d961 : Cert := (.split 5 1 l11 (.split 5 2 l97 (.split 5 3 l12 (.split 5 4 (.leaf [1,3,4,5,9] [0,2,6,7,11,12,13] [7,9,11,4,5,4,0,2,0,3,0,12,0,6]) (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l156 (.split 5 12 l17 (.split 5 13 (.leaf [1,3,4,9,12] [5,13] [0,9,0,4,12,13,0,0,0,3,0,0,4,5]) (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d973 : Cert := (.split 12 0 d961 (.split 12 1 l33 (.split 12 2 (.leaf [0,1,3,4,5,7,9] [2,6,11,12,13,14] [7,9,11,4,5,0,14,1,0,3,0,12,2,6,12]) (.split 12 3 l34 (.split 12 6 l35 (.split 12 7 l36 (.split 12 8 l37 (.split 12 9 l38 (.split 12 10 l39 (.split 12 11 (.leaf [0,1,3,4,5,7,9] [6,11,12,13,14] [7,9,0,4,5,0,14,1,0,3,0,12,11,6,12]) (.split 12 13 l358 (.split 12 14 l40 (.dead 12)))))))))))))
noncomputable def d976 : Cert := (.split 11 0 l350 (.split 11 1 l351 (.split 11 2 l352 (.split 11 5 l353 (.split 11 6 l122 (.split 11 7 l354 (.split 11 8 l355 (.split 11 9 l356 (.split 11 10 l357 (.split 11 12 d973 (.split 11 13 l111 (.split 11 14 l170 (.dead 11)))))))))))))
noncomputable def d978 : Cert := (.split 10 0 l348 (.split 10 1 l27 (.split 10 4 (.leaf [1,4,10,12] [0,2,3,5,7,13] [7,10,3,13,12,0,0,2,0,0,4,0,4,5]) (.split 10 5 l349 (.split 10 6 l28 (.split 10 7 l29 (.split 10 8 l30 (.split 10 9 l31 (.split 10 11 (.leaf [1,4,10,11,12] [0,2,3,5,7,13] [7,10,3,13,12,0,0,2,0,0,11,4,4,5]) (.split 10 12 (.leaf [1,4,10,12] [0,2,3,5,7,13] [7,10,3,13,12,0,0,2,0,0,12,0,4,5]) (.split 10 13 d976 (.split 10 14 l32 (.dead 10)))))))))))))
noncomputable def d1012 : Cert := (.split 5 1 l11 (.split 5 2 l97 (.split 5 3 l12 (.split 5 4 l171 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l156 (.split 5 12 l17 (.split 5 13 l284 (.split 5 14 l18 (.dead 5)))))))))))))
noncomputable def d1024 : Cert := (.split 12 0 d1012 (.split 12 1 l33 (.split 12 2 (.leaf [0,1,3,4,5,7,9] [2,6,11,12,13,14] [7,9,11,4,5,0,14,1,0,3,0,14,2,6,12]) (.split 12 3 l34 (.split 12 6 l35 (.split 12 7 l36 (.split 12 8 l37 (.split 12 9 l38 (.split 12 10 l39 (.split 12 11 (.leaf [0,1,3,4,5,7,9] [6,11,12,13,14] [7,9,0,4,5,0,14,1,0,3,0,14,11,6,12]) (.split 12 13 l358 (.split 12 14 l40 (.dead 12)))))))))))))
noncomputable def d1025 : Cert := (.split 11 0 l350 (.split 11 1 l351 (.split 11 2 l352 (.split 11 5 l353 (.split 11 6 l123 (.split 11 7 l354 (.split 11 8 l355 (.split 11 9 l356 (.split 11 10 l357 (.split 11 12 l297 (.split 11 13 l159 (.split 11 14 d1024 (.dead 11)))))))))))))
noncomputable def d1027 : Cert := (.split 10 0 l348 (.split 10 1 l27 (.split 10 4 (.leaf [1,4,10,14] [0,2,3,5,7,12,13] [7,10,3,12,14,0,0,2,0,0,4,0,5,5,1]) (.split 10 5 l349 (.split 10 6 l28 (.split 10 7 l29 (.split 10 8 l30 (.split 10 9 l31 (.split 10 11 l106 (.split 10 12 (.leaf [1,4,10,12,14] [0,2,3,5,7,13] [7,10,3,13,14,0,0,2,0,0,12,0,4,5,1]) (.split 10 13 d1025 (.split 10 14 l32 (.dead 10)))))))))))))
noncomputable def d1039 : Cert := (.split 6 1 d1027 (.split 6 2 l19 (.split 6 3 (.leaf [0,1,2,4,5,7,9,11] [3,6,13] [7,9,11,13,5,0,3,1,0,2,0,4,0,6]) (.split 6 4 l20 (.split 6 5 l285 (.split 6 7 l21 (.split 6 8 l22 (.split 6 9 l23 (.split 6 10 l24 (.split 6 11 l25 (.split 6 12 (.leaf [1,3,4,9,14] [5,6,12,13] [0,9,0,4,14,6,12,0,0,3,0,0,5,5,1]) (.split 6 13 l26 (.dead 6)))))))))))))
noncomputable def d1040 : Cert := (.split 4 0 (.leaf [0,1,3,4,7,9] [5,6,12,13,14] [7,9,0,4,0,6,14,1,0,3,0,0,5,5,12]) (.split 4 1 (.leaf [1,3,4,9] [5,6,12,13,14] [0,9,0,4,1,6,14,0,0,3,0,0,5,5,12]) (.split 4 2 (.leaf [1,2,3,4,9] [5,6,12,13,14] [0,9,3,4,2,6,14,0,0,2,0,0,5,5,12]) (.split 4 3 (.leaf [1,3,4,9] [5,6,12,13,14] [0,9,0,4,3,6,14,0,0,3,0,0,5,5,12]) (.split 4 6 d924 (.split 4 7 (.leaf [1,3,4,7,9] [5,6,12,13,14] [0,9,0,4,7,6,14,1,0,3,0,0,5,5,12]) (.split 4 8 (.leaf [1,3,4,8,9] [5,6,12,13,14] [0,9,0,4,8,6,14,0,1,3,0,0,5,5,12]) (.split 4 9 (.leaf [1,3,4,9] [5,6,12,13,14] [0,9,0,4,9,6,14,0,0,3,0,0,5,5,12]) (.split 4 10 (.leaf [1,3,4,10] [5,6,12,13,14] [0,10,0,4,10,6,14,0,0,0,3,0,5,5,12]) (.split 4 11 (.leaf [1,2,4,9,11] [5,6,12,13,14] [0,9,11,0,11,6,14,0,0,2,0,4,5,5,12]) (.split 4 12 d978 (.split 4 14 d1039 (.dead 4)))))))))))))
noncomputable def d1042 : Cert := (.split 3 0 (.leaf [0,1,3,7,9] [5,6,12,13,14] [7,9,0,0,0,6,14,1,0,3,0,0,5,5,12]) (.split 3 1 l4 (.split 3 2 (.leaf [1,2,3,9] [5,6,12,13,14] [0,9,3,2,0,6,14,0,0,2,0,0,5,5,12]) (.split 3 5 (.leaf [0,1,3,5,7,9] [4,6,12,13,14] [7,9,0,5,13,0,14,1,0,3,0,0,4,6,12]) (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 (.leaf [1,3,9,11] [5,6,12,13,14] [0,9,0,11,0,6,14,0,0,3,0,3,5,5,12]) (.split 3 13 d1040 (.split 3 14 l10 (.dead 3)))))))))))))
noncomputable def d1044 : Cert := (.split 14 2 (.leaf [0,1,3,5,7,9,12] [2,4,6,11,13,14] [7,9,11,12,13,0,14,1,0,3,0,4,5,6,2]) (.split 14 3 d241 (.split 14 4 (.leaf [0,1,3,5,7,9,12] [4,6,13,14] [7,9,0,12,13,0,14,1,0,3,0,0,5,6,4]) (.split 14 5 d843 (.split 14 6 (.leaf [0,1,3,4,5,7,9] [6,13,14] [7,9,0,4,5,0,14,1,0,3,0,0,0,6,6]) (.split 14 7 (.leaf [0,1,3,5,8,9,12] [2,4,6,7,11,13,14] [8,9,11,12,13,0,14,2,1,3,0,4,5,6,7]) (.split 14 8 (.leaf [0,1,3,5,7,9,12] [2,4,6,8,11,13,14] [7,9,11,12,13,0,14,1,2,3,0,4,5,6,8]) (.split 14 9 (.leaf [0,1,3,5,7,10,12] [2,4,6,9,11,13,14] [7,10,11,12,13,0,14,1,0,2,3,4,5,6,9]) (.split 14 10 (.leaf [0,1,3,5,7,9,12] [2,4,6,10,11,13,14] [7,9,11,12,13,0,14,1,0,3,2,4,5,6,10]) (.split 14 11 (.leaf [0,1,3,5,7,9,12] [4,6,11,13,14] [7,9,0,12,13,0,14,1,0,3,0,4,5,6,11]) (.split 14 12 d1042 (.split 14 13 (.leaf [0,1,3,4,5,7,9] [6,13,14] [7,9,0,4,5,0,14,1,0,3,0,0,0,6,13]) (.dead 14)))))))))))))
noncomputable def cert : Cert := d1044

set_option maxRecDepth 100000 in
theorem okF : chkF 15 NN 1 13 cert [] [] = true := by decide +kernel

theorem ok : chk 15 NN 1 13 cert [] [] = true := (chkF_eq _ _ _ _ _ _ _).symm.trans okF

end PEqualNP.Outside.L_lib_29125_aux

theorem PEqualNP.Outside.L_lib_29125 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29125_aux.sound 15 PEqualNP.Outside.L_lib_29125_aux.NN 1 13 PEqualNP.Outside.L_lib_29125_aux.cert PEqualNP.Outside.L_lib_29125_aux.ok
