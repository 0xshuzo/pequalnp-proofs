import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29455_aux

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

def NN : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 5], [5, 14], [6, 15], [7, 8], [16, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [5, 6], [6, 7], [0, 8, 17], [0, 8]]

noncomputable def l55 : Cert := (.leaf [0,1,3,5,7,9,11,15,16] [2,4,6,8,13,14] [9,11,13,5,14,15,8,16,2,1,0,3,0,4,6,7,0])
noncomputable def l56 : Cert := (.leaf [0,2,3,5,7,9,15,16] [4,6,8,13,14] [9,0,3,5,14,15,8,16,4,2,0,0,0,4,6,7,0])
noncomputable def l57 : Cert := (.leaf [0,2,3,5,7,9,15,16] [4,6,8,13,14] [9,0,3,5,14,15,8,16,6,2,0,0,0,4,6,7,0])
noncomputable def l58 : Cert := (.leaf [0,1,3,5,7,10,11,15,16] [2,4,6,8,9,13,14] [10,11,13,5,14,15,8,16,9,2,1,3,0,4,6,7,0])
noncomputable def l59 : Cert := (.leaf [0,1,3,5,7,9,11,15,16] [2,4,6,8,10,13,14] [9,11,13,5,14,15,8,16,10,1,2,3,0,4,6,7,0])
noncomputable def l60 : Cert := (.leaf [0,1,3,5,7,9,12,15,16] [2,4,6,8,11,13,14] [9,12,13,5,14,15,8,16,11,1,0,2,3,4,6,7,0])
noncomputable def l61 : Cert := (.leaf [0,1,3,5,7,9,11,15,16] [2,4,6,8,12,13,14] [9,11,13,5,14,15,8,16,12,1,0,3,2,4,6,7,0])
noncomputable def l62 : Cert := (.leaf [0,2,3,5,7,9,15,16] [4,6,8,13,14] [9,0,3,5,14,15,8,16,13,2,0,0,0,4,6,7,0])
noncomputable def l63 : Cert := (.leaf [0,2,3,5,7,9,15,16] [4,6,8,13,14] [9,0,3,5,14,15,8,16,14,2,0,0,0,4,6,7,0])
noncomputable def l64 : Cert := (.leaf [0,2,3,5,7,9,15,17] [4,6,8,13,14,16] [9,0,3,5,14,15,8,17,16,2,0,0,0,4,6,7,8,0])
noncomputable def l65 : Cert := (.leaf [0,2,3,5,7,9,15,16] [4,6,8,13,14,17] [9,0,3,5,14,15,8,16,17,2,0,0,0,4,6,7,0,8])
noncomputable def l76 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,1,4,6,7,0])
noncomputable def l77 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,4,4,6,7,0])
noncomputable def l78 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,6,4,6,7,0])
noncomputable def l79 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,8,4,6,7,0])
noncomputable def l80 : Cert := (.leaf [0,2,3,5,7,10,15,16] [1,4,6,8,9,12,13,14] [10,12,3,5,14,15,8,16,1,1,2,0,9,4,6,7,0])
noncomputable def l81 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,10,12,13,14] [9,12,3,5,14,15,8,16,1,2,1,0,10,4,6,7,0])
noncomputable def l82 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,11,12,13,14] [9,11,3,5,14,15,8,16,1,2,0,12,11,4,6,7,0])
noncomputable def l83 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,13,4,6,7,0])
noncomputable def l84 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14] [9,12,3,5,14,15,8,16,1,2,0,0,14,4,6,7,0])
noncomputable def l85 : Cert := (.leaf [0,2,3,5,7,9,15,17] [1,4,6,8,12,13,14,16] [9,12,3,5,14,15,8,17,1,2,0,0,16,4,6,7,8,0])
noncomputable def l86 : Cert := (.leaf [0,2,3,5,7,9,15,16] [1,4,6,8,12,13,14,17] [9,12,3,5,14,15,8,16,1,2,0,0,17,4,6,7,0,8])
noncomputable def l95 : Cert := (.leaf [1,3,5,6,7,8,11,16] [0,2,4,9,13,14] [9,11,13,5,14,6,7,16,1,2,0,3,0,4,0,0,8])
noncomputable def l96 : Cert := (.leaf [1,3,5,6,7,8,11,16] [2,4,13,14] [0,11,13,5,14,6,7,16,1,0,0,3,0,4,2,0,8])
noncomputable def l97 : Cert := (.leaf [0,2,3,5,6,7,9,16] [4,13,14] [9,0,3,5,14,6,7,16,0,2,0,0,0,4,4,0,0])
noncomputable def l98 : Cert := (.leaf [1,3,5,6,7,8,11,16] [2,4,9,13,14] [0,11,13,5,14,6,7,16,1,2,0,3,0,4,9,0,8])
noncomputable def l99 : Cert := (.leaf [1,3,5,6,7,8,11,16] [2,4,10,13,14] [0,11,13,5,14,6,7,16,1,0,2,3,0,4,10,0,8])
noncomputable def l100 : Cert := (.leaf [1,3,5,6,7,8,12,16] [2,4,11,13,14] [0,12,13,5,14,6,7,16,1,0,0,2,3,4,11,0,8])
noncomputable def l101 : Cert := (.leaf [1,3,5,6,7,8,11,16] [2,4,12,13,14] [0,11,13,5,14,6,7,16,1,0,0,3,2,4,12,0,8])
noncomputable def l102 : Cert := (.leaf [0,2,3,5,6,7,9,16] [4,13,14] [9,0,3,5,14,6,7,16,0,2,0,0,0,4,13,0,0])
noncomputable def l103 : Cert := (.leaf [1,3,5,6,7,8,11,17] [0,2,4,9,13,14,16] [9,11,13,5,14,6,7,17,1,2,0,3,0,4,16,0,0,8])
noncomputable def l104 : Cert := (.leaf [1,3,5,6,7,8,11,16] [0,2,4,9,13,14,17] [9,11,13,5,14,6,7,16,1,2,0,3,0,4,17,0,8,0])
noncomputable def l258 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,0,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l259 : Cert := (.leaf [1,3,5,7,8,11,16] [4,6,13,14,15] [0,11,0,5,14,1,15,16,1,0,0,3,0,4,6,6,8])
noncomputable def l260 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,2,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l261 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,3,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l262 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,7,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l263 : Cert := (.leaf [1,3,5,7,8,11,16] [4,6,13,14,15] [0,11,0,5,14,8,15,16,1,0,0,3,0,4,6,6,8])
noncomputable def l264 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,9,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l265 : Cert := (.leaf [0,2,3,5,7,10,16] [4,6,13,14,15] [10,0,3,5,14,10,15,16,0,0,2,0,0,4,6,6,0])
noncomputable def l266 : Cert := (.leaf [1,3,5,7,8,11,16] [4,6,13,14,15] [0,11,0,5,14,11,15,16,1,0,0,3,0,4,6,6,8])
noncomputable def l267 : Cert := (.leaf [1,3,5,7,8,12,16] [4,6,13,14,15] [0,12,0,5,14,12,15,16,1,0,0,0,3,4,6,6,8])
noncomputable def l268 : Cert := (.leaf [0,2,3,5,7,9,16] [4,6,13,14,15] [9,0,3,5,14,16,15,16,0,2,0,0,0,4,6,6,0])
noncomputable def l269 : Cert := (.leaf [0,2,3,5,7,9,17] [4,6,13,14,15] [9,0,3,5,14,17,15,17,0,2,0,0,0,4,6,6,0,0])
noncomputable def d16 : Cert := (.split 8 2 l55 (.split 8 3 (.leaf [3,5,7,8,15,16] [1,2,4,6,11,13,14] [0,11,13,5,14,15,1,16,3,0,0,2,0,4,6,7,8]) (.split 8 4 l56 (.split 8 5 (.leaf [5,7,8,15,16] [1,3,4,6,11,13,14] [0,11,0,4,14,15,1,16,5,0,0,3,0,3,6,7,8]) (.split 8 6 l57 (.split 8 7 (.leaf [7,8,16] [1,3,5,6,11,13] [0,11,0,5,0,6,1,16,7,0,0,3,0,3,0,0,8]) (.split 8 9 l58 (.split 8 10 l59 (.split 8 11 l60 (.split 8 12 l61 (.split 8 13 l62 (.split 8 14 l63 (.split 8 15 (.leaf [7,8,15,16] [1,3,5,6,11,13] [0,11,0,5,0,6,1,16,15,0,0,3,0,3,0,7,8]) (.split 8 16 l64 (.split 8 17 l65 (.dead 8))))))))))))))))
noncomputable def d33 : Cert := (.split 12 0 (.leaf [0,1,7,9,12,16] [3,5,6,13] [9,12,0,5,0,6,3,16,0,1,0,0,0,3,0,0,0]) (.split 12 1 l76 (.split 12 4 l77 (.split 12 5 (.leaf [1,5,7,8,12,15,16] [3,4,6,13,14] [0,12,0,4,14,15,3,16,1,0,0,0,5,3,6,7,8]) (.split 12 6 l78 (.split 12 7 (.leaf [1,7,8,12,16] [3,5,6,13] [0,12,0,5,0,6,3,16,1,0,0,0,7,3,0,0,8]) (.split 12 8 l79 (.split 12 9 l80 (.split 12 10 l81 (.split 12 11 l82 (.split 12 13 l83 (.split 12 14 l84 (.split 12 15 (.leaf [1,7,8,12,15,16] [3,5,6,13] [0,12,0,5,0,6,3,16,1,0,0,0,15,3,0,7,8]) (.split 12 16 l85 (.split 12 17 l86 (.dead 12))))))))))))))))
noncomputable def d63 : Cert := (.split 15 0 (.leaf [1,3,6,7,8,11,16] [0,2,4,5,9,13,15] [9,11,13,6,5,15,7,16,1,2,0,3,0,4,0,0,8]) (.split 15 1 (.leaf [0,2,3,6,7,9,16] [1,4,5,12,13,15] [9,12,3,6,5,15,7,16,0,2,0,0,5,4,0,1,0]) (.split 15 2 (.leaf [1,3,6,7,8,11,16] [2,4,5,13,15] [0,11,13,6,5,15,7,16,1,0,0,3,0,4,0,2,8]) (.split 15 3 (.leaf [0,2,6,7,9,16] [3,5,13,15] [9,0,6,5,0,15,7,16,0,2,0,0,0,3,0,3,0]) (.split 15 4 (.leaf [0,2,3,6,7,9,16] [4,5,13,15] [9,0,3,6,5,15,7,16,0,2,0,0,0,4,0,4,0]) (.split 15 5 (.leaf [0,2,3,6,7,9,16] [4,5,13,15] [9,0,3,6,5,15,7,16,0,2,0,0,0,4,0,5,0]) (.split 15 8 (.leaf [0,2,3,6,7,9,16] [4,5,8,13,15] [9,0,3,6,5,15,7,16,5,2,0,0,0,4,0,8,0]) (.split 15 9 (.leaf [0,2,3,6,7,10,16] [1,4,5,9,12,13,15] [10,12,3,6,5,15,7,16,0,1,2,0,5,4,0,9,0]) (.split 15 10 (.leaf [0,2,3,6,7,9,16] [1,4,5,10,12,13,15] [9,12,3,6,5,15,7,16,0,2,1,0,5,4,0,10,0]) (.split 15 11 (.leaf [0,2,3,6,7,9,16] [4,5,11,12,13,15] [9,0,3,6,5,15,7,16,0,2,0,12,5,4,0,11,0]) (.split 15 12 (.leaf [0,2,3,6,7,9,16] [4,5,12,13,15] [9,0,3,6,5,15,7,16,0,2,0,0,5,4,0,12,0]) (.split 15 13 (.leaf [0,2,3,6,7,9,16] [4,5,13,15] [9,0,3,6,5,15,7,16,0,2,0,0,0,4,0,13,0]) (.split 15 14 (.leaf [0,2,3,6,7,9,16] [4,5,13,14,15] [9,0,3,6,5,15,7,16,0,2,0,0,0,4,5,14,0]) (.split 15 16 (.leaf [0,2,3,6,7,9,17] [4,5,8,13,15,16] [9,0,3,6,5,15,7,17,5,2,0,0,0,4,0,16,8,0]) (.split 15 17 (.leaf [0,2,3,6,7,9,16] [4,5,8,13,15,17] [9,0,3,6,5,15,7,16,5,2,0,0,0,4,0,17,0,8]) (.dead 15))))))))))))))))
noncomputable def d74 : Cert := (.split 2 0 (.leaf [0,2,7,9,16] [1,3,5,6,8,11,13] [9,11,0,5,0,6,8,16,1,2,0,3,0,3,0,0,0]) (.split 2 1 (.leaf [1,2,7,8,11,16] [3,5,6,13] [0,11,1,5,0,6,5,16,1,0,0,2,0,3,0,0,8]) (.split 2 4 (.leaf [0,2,4,5,7,9,15,16] [1,3,6,8,11,13] [9,11,4,6,5,15,8,16,1,2,0,3,0,3,0,7,0]) (.split 2 5 (.leaf [0,2,5,7,9,15,16] [1,3,4,6,8,11,13,14] [9,11,5,4,14,15,8,16,1,2,0,3,0,3,6,7,0]) (.split 2 6 d63 (.split 2 7 (.leaf [0,2,7,9,16] [1,3,5,6,8,11,13] [9,11,7,5,0,6,8,16,1,2,0,3,0,3,0,0,0]) (.split 2 8 (.leaf [0,2,7,8,9,16] [3,5,6,13] [9,0,8,5,0,6,5,16,0,2,0,0,0,3,0,0,0]) (.split 2 9 (.leaf [0,2,7,9,16] [1,3,5,6,8,11,13] [9,11,9,5,0,6,8,16,1,2,0,3,0,3,0,0,0]) (.split 2 10 (.leaf [0,2,7,10,16] [1,3,5,6,8,11,13] [10,11,10,5,0,6,8,16,1,0,2,3,0,3,0,0,0]) (.split 2 11 (.leaf [0,2,7,9,11,16] [1,3,5,6,8,12,13] [9,12,11,5,0,6,8,16,1,2,0,2,3,3,0,0,0]) (.split 2 12 (.leaf [0,2,7,9,12,16] [1,3,5,6,8,11,13] [9,11,12,5,0,6,8,16,1,2,0,3,2,3,0,0,0]) (.split 2 14 (.leaf [0,2,5,7,9,14,15,16] [1,3,6,8,11,13] [9,11,14,6,0,15,8,16,1,2,0,3,0,3,5,7,0]) (.split 2 15 (.leaf [0,2,7,9,15,16] [1,3,5,6,8,11,13] [9,11,15,5,0,6,8,16,1,2,0,3,0,3,0,7,0]) (.split 2 16 (.leaf [0,2,7,9,16] [1,3,5,6,8,11,13] [9,11,16,5,0,6,8,16,1,2,0,3,0,3,0,0,0]) (.split 2 17 (.leaf [0,2,7,9,17] [1,3,5,6,8,11,13] [9,11,17,5,0,6,8,17,1,2,0,3,0,3,0,0,0,0]) (.dead 2))))))))))))))))
noncomputable def d97 : Cert := (.split 14 0 l95 (.split 14 1 (.leaf [5,6,7,8,16] [1,3,4,11,13,14] [0,11,0,4,14,6,5,16,5,0,0,3,0,3,1,0,8]) (.split 14 2 l96 (.split 14 3 (.leaf [1,5,6,7,8,12,16] [3,4,13,14] [0,12,0,4,14,6,5,16,1,0,0,0,5,3,3,0,8]) (.split 14 4 l97 (.split 14 7 (.leaf [0,2,3,7,9,14,16] [4,5,6,13] [9,0,3,14,5,6,5,16,0,2,0,0,0,4,7,0,0]) (.split 14 8 (.leaf [1,3,7,8,11,14,16] [4,5,6,13] [0,11,0,14,5,6,5,16,1,0,0,3,0,4,8,0,8]) (.split 14 9 l98 (.split 14 10 l99 (.split 14 11 l100 (.split 14 12 l101 (.split 14 13 l102 (.split 14 15 (.leaf [0,2,3,7,9,14,15,16] [4,5,6,13] [9,0,3,14,5,6,5,16,0,2,0,0,0,4,15,7,0]) (.split 14 16 l103 (.split 14 17 l104 (.dead 14))))))))))))))))
noncomputable def d101 : Cert := (.split 3 0 (.leaf [0,2,3,7,9,16] [4,5,6,13] [9,0,3,0,5,6,5,16,0,2,0,0,0,4,0,0,0]) (.split 3 1 (.leaf [1,3,7,8,11,16] [4,5,6,13] [0,11,0,1,5,6,5,16,1,0,0,3,0,4,0,0,8]) (.split 3 2 (.leaf [0,2,3,7,9,16] [4,5,6,13] [9,0,3,2,5,6,5,16,0,2,0,0,0,4,0,0,0]) (.split 3 6 d74 (.split 3 7 (.leaf [0,2,3,7,9,16] [4,5,6,13] [9,0,3,7,5,6,5,16,0,2,0,0,0,4,0,0,0]) (.split 3 8 (.leaf [1,3,7,8,11,16] [4,5,6,13] [0,11,0,8,5,6,5,16,1,0,0,3,0,4,0,0,8]) (.split 3 9 (.leaf [0,2,3,7,9,16] [4,5,6,13] [9,0,3,9,5,6,5,16,0,2,0,0,0,4,0,0,0]) (.split 3 10 (.leaf [0,2,3,7,10,16] [4,5,6,13] [10,0,3,10,5,6,5,16,0,0,2,0,0,4,0,0,0]) (.split 3 11 (.leaf [1,3,7,8,11,16] [4,5,6,13] [0,11,0,11,5,6,5,16,1,0,0,3,0,4,0,0,8]) (.split 3 12 (.leaf [1,3,7,8,12,16] [4,5,6,13] [0,12,0,12,5,6,5,16,1,0,0,0,3,4,0,0,8]) (.split 3 13 (.leaf [1,5,6,7,8,12,16] [3,13] [0,12,0,13,0,6,5,16,1,0,0,0,5,3,0,0,8]) (.split 3 14 d97 (.split 3 15 (.leaf [0,2,3,7,9,15,16] [4,5,6,13] [9,0,3,15,5,6,5,16,0,2,0,0,0,4,0,7,0]) (.split 3 16 (.leaf [0,2,3,7,9,16] [4,5,6,13] [9,0,3,16,5,6,5,16,0,2,0,0,0,4,0,0,0]) (.split 3 17 (.leaf [0,2,3,7,9,17] [4,5,6,13] [9,0,3,17,5,6,5,17,0,2,0,0,0,4,0,0,0,0]) (.dead 3))))))))))))))))
noncomputable def d113 : Cert := (.split 8 2 l55 (.split 8 3 (.leaf [0,1,5,7,9,12,15,16] [3,4,6,8,13,14] [9,12,0,4,14,15,8,16,3,1,0,0,5,3,6,7,0]) (.split 8 4 l56 (.split 8 5 d101 (.split 8 6 l57 (.split 8 7 (.leaf [7,8,16] [3,5,6,13] [0,0,0,5,0,6,5,16,7,0,0,0,0,3,0,0,8]) (.split 8 9 l58 (.split 8 10 l59 (.split 8 11 l60 (.split 8 12 l61 (.split 8 13 l62 (.split 8 14 l63 (.split 8 15 (.leaf [7,8,15,16] [3,5,6,13] [0,0,0,5,0,6,5,16,15,0,0,0,0,3,0,7,8]) (.split 8 16 l64 (.split 8 17 l65 (.dead 8))))))))))))))))
noncomputable def d125 : Cert := (.split 12 0 (.leaf [0,1,7,9,12,16] [3,5,6,13] [9,12,0,5,0,6,5,16,0,1,0,0,0,3,0,0,0]) (.split 12 1 l76 (.split 12 4 l77 (.split 12 5 d113 (.split 12 6 l78 (.split 12 7 (.leaf [1,7,8,12,16] [3,5,6,13] [0,12,0,5,0,6,5,16,1,0,0,0,7,3,0,0,8]) (.split 12 8 l79 (.split 12 9 l80 (.split 12 10 l81 (.split 12 11 l82 (.split 12 13 l83 (.split 12 14 l84 (.split 12 15 (.leaf [1,7,8,12,15,16] [3,5,6,13] [0,12,0,5,0,6,5,16,1,0,0,0,15,3,0,7,8]) (.split 12 16 l85 (.split 12 17 l86 (.dead 12))))))))))))))))
noncomputable def d153 : Cert := (.split 5 0 l258 (.split 5 1 l259 (.split 5 2 l260 (.split 5 3 l261 (.split 5 4 (.leaf [0,2,3,6,7,9,16] [4,5,13] [9,0,3,6,5,4,7,16,0,2,0,0,0,4,0,0,0]) (.split 5 7 l262 (.split 5 8 l263 (.split 5 9 l264 (.split 5 10 l265 (.split 5 11 l266 (.split 5 12 l267 (.split 5 13 (.leaf [0,2,3,6,7,9,16] [4,5,13] [9,0,3,6,5,13,7,16,0,2,0,0,0,4,0,0,0]) (.split 5 14 (.leaf [0,2,3,6,7,9,16] [4,5,13,14] [9,0,3,6,5,14,7,16,0,2,0,0,0,4,5,0,0]) (.split 5 16 l268 (.split 5 17 l269 (.dead 5))))))))))))))))
noncomputable def d176 : Cert := (.split 14 0 l95 (.split 14 1 (.leaf [1,3,7,8,11,14,16] [4,5,6,13,15] [0,11,0,14,5,6,15,16,1,0,0,3,0,4,1,6,8]) (.split 14 2 l96 (.split 14 3 (.leaf [1,5,6,7,8,12,16] [3,4,13,14] [0,12,0,4,14,6,7,16,1,0,0,0,5,3,3,0,8]) (.split 14 4 l97 (.split 14 7 (.leaf [0,2,3,7,9,14,16] [4,5,6,13,15] [9,0,3,14,5,6,15,16,0,2,0,0,0,4,7,6,0]) (.split 14 8 (.leaf [1,3,7,8,11,14,16] [4,5,6,13,15] [0,11,0,14,5,6,15,16,1,0,0,3,0,4,8,6,8]) (.split 14 9 l98 (.split 14 10 l99 (.split 14 11 l100 (.split 14 12 l101 (.split 14 13 l102 (.split 14 15 (.leaf [0,2,3,7,9,14,15,16] [1,4,5,6,8,12,13] [9,12,3,14,5,6,8,16,1,2,0,0,5,4,15,7,0]) (.split 14 16 l103 (.split 14 17 l104 (.dead 14))))))))))))))))
noncomputable def d180 : Cert := (.split 3 0 (.leaf [0,2,3,7,9,16] [4,5,6,13,15] [9,0,3,0,5,6,15,16,0,2,0,0,0,4,0,6,0]) (.split 3 1 (.leaf [1,3,7,8,11,16] [4,5,6,13,15] [0,11,0,1,5,6,15,16,1,0,0,3,0,4,0,6,8]) (.split 3 2 (.leaf [0,2,3,7,9,16] [4,5,6,13,15] [9,0,3,2,5,6,15,16,0,2,0,0,0,4,0,6,0]) (.split 3 6 d153 (.split 3 7 (.leaf [0,2,3,7,9,16] [4,5,6,13,15] [9,0,3,7,5,6,15,16,0,2,0,0,0,4,0,6,0]) (.split 3 8 (.leaf [1,3,7,8,11,16] [4,5,6,13,15] [0,11,0,8,5,6,15,16,1,0,0,3,0,4,0,6,8]) (.split 3 9 (.leaf [0,2,3,7,9,16] [4,5,6,13,15] [9,0,3,9,5,6,15,16,0,2,0,0,0,4,0,6,0]) (.split 3 10 (.leaf [0,2,3,7,10,16] [4,5,6,13,15] [10,0,3,10,5,6,15,16,0,0,2,0,0,4,0,6,0]) (.split 3 11 (.leaf [1,3,7,8,11,16] [4,5,6,13,15] [0,11,0,11,5,6,15,16,1,0,0,3,0,4,0,6,8]) (.split 3 12 (.leaf [1,3,7,8,12,16] [4,5,6,13,15] [0,12,0,12,5,6,15,16,1,0,0,0,3,4,0,6,8]) (.split 3 13 (.leaf [1,5,6,7,8,12,16] [3,13] [0,12,0,13,0,6,7,16,1,0,0,0,5,3,0,0,8]) (.split 3 14 d176 (.split 3 15 (.leaf [0,2,3,7,9,15,16] [1,4,5,6,8,12,13] [9,12,3,15,5,6,8,16,1,2,0,0,5,4,0,7,0]) (.split 3 16 (.leaf [0,2,3,7,9,16] [4,5,6,13,15] [9,0,3,16,5,6,15,16,0,2,0,0,0,4,0,6,0]) (.split 3 17 (.leaf [0,2,3,7,9,17] [4,5,6,13,15] [9,0,3,17,5,6,15,17,0,2,0,0,0,4,0,6,0,0]) (.dead 3))))))))))))))))
noncomputable def d204 : Cert := (.split 5 0 l258 (.split 5 1 l259 (.split 5 2 l260 (.split 5 3 l261 (.split 5 4 (.leaf [1,7,8,12,15,16] [4,5,13] [0,12,0,0,5,4,0,16,1,0,0,0,15,4,0,7,8]) (.split 5 7 l262 (.split 5 8 l263 (.split 5 9 l264 (.split 5 10 l265 (.split 5 11 l266 (.split 5 12 l267 (.split 5 13 (.leaf [1,7,8,12,15,16] [3,5,13] [0,12,0,5,0,13,0,16,1,0,0,0,15,3,0,7,8]) (.split 5 14 (.leaf [1,7,8,12,15,16] [3,5,13,14] [0,12,0,5,0,14,0,16,1,0,0,0,15,3,5,7,8]) (.split 5 16 l268 (.split 5 17 l269 (.dead 5))))))))))))))))
noncomputable def d207 : Cert := (.split 12 0 (.leaf [0,1,7,9,12,16] [3,5,6,13,15] [9,12,0,5,0,6,15,16,0,1,0,0,0,3,0,6,0]) (.split 12 1 l76 (.split 12 4 l77 (.split 12 5 d180 (.split 12 6 l78 (.split 12 7 (.leaf [1,7,8,12,16] [3,5,6,13,15] [0,12,0,5,0,6,15,16,1,0,0,0,7,3,0,6,8]) (.split 12 8 l79 (.split 12 9 l80 (.split 12 10 l81 (.split 12 11 l82 (.split 12 13 l83 (.split 12 14 l84 (.split 12 15 d204 (.split 12 16 l85 (.split 12 17 l86 (.dead 12))))))))))))))))
noncomputable def d210 : Cert := (.split 6 0 (.leaf [1,3,5,7,8,11,15,16] [0,2,4,6,9,13,14] [9,11,13,5,14,15,0,16,1,2,0,3,0,4,6,7,8]) (.split 6 1 d16 (.split 6 2 (.leaf [1,3,5,7,8,11,15,16] [2,4,6,13,14] [0,11,13,5,14,15,2,16,1,0,0,3,0,4,6,7,8]) (.split 6 3 d33 (.split 6 4 (.leaf [0,2,3,5,7,9,15,16] [4,6,13,14] [9,0,3,5,14,15,4,16,0,2,0,0,0,4,6,7,0]) (.split 6 5 d125 (.split 6 9 (.leaf [1,3,5,7,8,11,15,16] [2,4,6,9,13,14] [0,11,13,5,14,15,9,16,1,2,0,3,0,4,6,7,8]) (.split 6 10 (.leaf [1,3,5,7,8,11,15,16] [2,4,6,10,13,14] [0,11,13,5,14,15,10,16,1,0,2,3,0,4,6,7,8]) (.split 6 11 (.leaf [1,3,5,7,8,12,15,16] [2,4,6,11,13,14] [0,12,13,5,14,15,11,16,1,0,0,2,3,4,6,7,8]) (.split 6 12 (.leaf [1,3,5,7,8,11,15,16] [2,4,6,12,13,14] [0,11,13,5,14,15,12,16,1,0,0,3,2,4,6,7,8]) (.split 6 13 (.leaf [0,2,3,5,7,9,15,16] [4,6,13,14] [9,0,3,5,14,15,13,16,0,2,0,0,0,4,6,7,0]) (.split 6 14 (.leaf [0,2,3,5,7,9,15,16] [4,6,13,14] [9,0,3,5,14,15,14,16,0,2,0,0,0,4,6,7,0]) (.split 6 15 d207 (.split 6 16 (.leaf [1,3,5,7,8,11,15,17] [0,2,4,6,9,13,14,16] [9,11,13,5,14,15,16,17,1,2,0,3,0,4,6,7,0,8]) (.split 6 17 (.leaf [1,3,5,7,8,11,15,16] [0,2,4,6,9,13,14,17] [9,11,13,5,14,15,17,16,1,2,0,3,0,4,6,7,8,0]) (.dead 6))))))))))))))))
noncomputable def cert : Cert := d210

set_option maxRecDepth 100000 in
theorem okF : chkF 18 NN 7 13 cert [] [] = true := by decide +kernel

theorem ok : chk 18 NN 7 13 cert [] [] = true := (chkF_eq _ _ _ _ _ _ _).symm.trans okF

end PEqualNP.Outside.L_lib_29455_aux

theorem PEqualNP.Outside.L_lib_29455 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 5], [5, 14], [6, 15], [7, 8], [16, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [5, 6], [6, 7], [0, 8, 17], [0, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29455_aux.sound 18 PEqualNP.Outside.L_lib_29455_aux.NN 7 13 PEqualNP.Outside.L_lib_29455_aux.cert PEqualNP.Outside.L_lib_29455_aux.ok
