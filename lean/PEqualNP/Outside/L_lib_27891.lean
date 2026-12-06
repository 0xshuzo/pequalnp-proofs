import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27891



noncomputable def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

noncomputable def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

noncomputable def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

noncomputable def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

noncomputable def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

noncomputable def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie


noncomputable def Trie.get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

noncomputable def Trie.root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
noncomputable def Trie.left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
noncomputable def Trie.right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

noncomputable def Trie.set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

noncomputable def Trie.All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem Trie.All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem Trie.All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem Trie.All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem Trie.All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem Trie.All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩


theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

noncomputable def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

noncomputable def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

noncomputable def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

noncomputable def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

noncomputable def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

noncomputable def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

noncomputable def stop : Cont := fun _ _ _ _ _ _ => false

noncomputable def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

noncomputable def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

noncomputable def fuelW : Nat := 1024

noncomputable def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

noncomputable def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

noncomputable def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

noncomputable def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

noncomputable def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

noncomputable def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

noncomputable def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

noncomputable def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

end PEqualNP.Outside.L_lib_27891

namespace PEqualNP.Outside.L_lib_27891

variable (a : Nat → Bool)

noncomputable def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

noncomputable def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

noncomputable def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

noncomputable def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

noncomputable def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end PEqualNP.Outside.L_lib_27891

namespace PEqualNP.Outside.L_lib_27891

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h


theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def cnf (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : List (List ℕ) :=
  [2 * (3 * a + 1)] :: [2 * (3 * b + 2)] ::
    (V.map (fun v => [2 * (3 * v + 1), 2 * (3 * v + 2), 2 * (3 * v + 3)]) ++
     E.flatMap (fun e => [[2 * (3 * e.1 + 1) + 1, 2 * (3 * e.2 + 1) + 1],
       [2 * (3 * e.1 + 2) + 1, 2 * (3 * e.2 + 2) + 1], [2 * (3 * e.1 + 3) + 1, 2 * (3 * e.2 + 3) + 1]]))

def asg (g : ℕ → Fin 3) (x : ℕ) : Bool := (g ((x - 1) / 3)).val == (x - 1) % 3

theorem lpos (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1)) :
    litVal (asg g) l = ((g v).val == k) := by
  subst hl
  have h1 : 2 * (3 * v + k + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : 2 * (3 * v + k + 1) % 2 = 0 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem lneg (g : ℕ → Fin 3) (v k l : ℕ) (hk : k < 3) (hl : l = 2 * (3 * v + k + 1) + 1) :
    litVal (asg g) l = !((g v).val == k) := by
  subst hl
  have h1 : (2 * (3 * v + k + 1) + 1) / 2 - 1 = 3 * v + k := by omega
  have h2 : (3 * v + k) / 3 = v := by omega
  have h3 : (3 * v + k) % 3 = k := by omega
  have h4 : (2 * (3 * v + k + 1) + 1) % 2 = 1 := by omega
  simp only [litVal, asg, h1, h2, h3, h4]
  cases ((g v).val == k) <;> rfl

theorem edge_sat (g : ℕ → Fin 3) (x y k : ℕ) (hk : k < 3) (hne : (g x).val ≠ (g y).val) :
    ClauseSat (asg g) [2 * (3 * x + (k + 1)) + 1, 2 * (3 * y + (k + 1)) + 1] := by
  by_cases h : (g x).val = k
  · refine ⟨2 * (3 * y + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g y k _ hk (by omega)]
    have : (g y).val ≠ k := by omega
    simpa using this
  · refine ⟨2 * (3 * x + (k + 1)) + 1, by simp, ?_⟩
    rw [lneg g x k _ hk (by omega)]
    simpa using h

theorem cnf_sat (V : List ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (g : ℕ → Fin 3)
    (hE : ∀ e ∈ E, g e.1 ≠ g e.2) (ha : (g a).val = 0) (hb : (g b).val = 1) :
    ∀ c ∈ cnf V E a b, ClauseSat (asg g) c := by
  intro c hc
  simp only [cnf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with rfl | rfl | ⟨v, -, rfl⟩ | ⟨e, he, hc⟩
  · refine ⟨2 * (3 * a + 1), by simp, ?_⟩
    rw [lpos g a 0 _ (by omega) (by omega)]
    simp [ha]
  · refine ⟨2 * (3 * b + 2), by simp, ?_⟩
    rw [lpos g b 1 _ (by omega) (by omega)]
    simp [hb]
  · have hv := (g v).isLt
    rcases (show (g v).val = 0 ∨ (g v).val = 1 ∨ (g v).val = 2 by omega) with h | h | h
    · refine ⟨2 * (3 * v + 1), by simp, ?_⟩
      rw [lpos g v 0 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 2), by simp, ?_⟩
      rw [lpos g v 1 _ (by omega) (by omega)]
      simp [h]
    · refine ⟨2 * (3 * v + 3), by simp, ?_⟩
      rw [lpos g v 2 _ (by omega) (by omega)]
      simp [h]
  · have hne : (g e.1).val ≠ (g e.2).val := fun h => hE e he (Fin.ext h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact edge_sat g e.1 e.2 0 (by omega) hne
    · exact edge_sat g e.1 e.2 1 (by omega) hne
    · exact edge_sat g e.1 e.2 2 (by omega) hne

theorem main (E : List (ℕ × ℕ)) (V : List ℕ) (a b : ℕ) (hab : (a, b) ∈ E ∨ (b, a) ∈ E)
    (fk : List ℕ) (W : ℕ) (words : List ℕ) (h : checkW (cnf V E a b) fk W words = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : col a ≠ col b := by
    rcases hab with hab | hab
    · exact hc _ hab
    · exact (hc _ hab).symm
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col a) (col b) hne
  apply checkW_sound _ fk W words h
  refine ⟨asg (σ ∘ col), cnf_sat V E a b (σ ∘ col) (fun e he hq => hc e he (hσ hq)) ?_ ?_⟩
  · show (σ (col a)).val = 0
    rw [h0]; rfl
  · show (σ (col b)).val = 1
    rw [h1]; rfl

def E0 : List (ℕ × ℕ) :=
  [(0, 44), (0, 48), (0, 61), (0, 64), (1, 20), (1, 22), (1, 49), (1, 62), (2, 11), (2, 47),
   (2, 68), (3, 8), (3, 20), (3, 22), (4, 20), (4, 65), (4, 68), (5, 13), (5, 28), (5, 42),
   (5, 45), (6, 37), (6, 65), (6, 68), (7, 8), (7, 10), (7, 38), (7, 50), (8, 16), (8, 67),
   (9, 22), (9, 33), (9, 68), (10, 21), (10, 61), (10, 68), (11, 40), (11, 49), (11, 62), (12, 18),
   (12, 31), (12, 47), (12, 56), (13, 16), (13, 35), (13, 67), (14, 24), (14, 30), (14, 51), (14, 52),
   (15, 42), (15, 44), (15, 45), (15, 48), (16, 28), (16, 60), (17, 18), (17, 33), (17, 56), (17, 69),
   (18, 39), (18, 66), (19, 26), (19, 40), (19, 62), (19, 69), (20, 31), (21, 32), (21, 59), (21, 71),
   (22, 46), (23, 27), (23, 59), (23, 71), (24, 29), (24, 35), (24, 57), (25, 27), (25, 41), (25, 43),
   (26, 37), (26, 68), (27, 30), (27, 34), (27, 52), (27, 53), (27, 54), (27, 55), (27, 58), (27, 63),
   (27, 70), (28, 58), (28, 63), (29, 36), (29, 42), (29, 44), (30, 57), (31, 49), (31, 65), (32, 36),
   (32, 44), (32, 61), (33, 39), (33, 46), (34, 43), (34, 64), (35, 42), (35, 51), (36, 57), (36, 59),
   (37, 56), (37, 69), (38, 43), (38, 61), (38, 64), (39, 68), (40, 68), (41, 50), (41, 51), (41, 52),
   (43, 50), (45, 58), (45, 70), (46, 62), (46, 69), (47, 49), (47, 66), (48, 54), (48, 70), (50, 67),
   (51, 67), (53, 57), (53, 59), (54, 64), (55, 60), (55, 71), (56, 65), (60, 63), (60, 68), (66, 68),
   (68, 71)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]

def cert : List ℕ := [
  0x112cc85e8405483a5e50b554f91d8151a8131d50d1a4fb21c595dc5f1b60868e0200009380785584c459a18240b0e4a70f4a6320232281832d802251d4603046dbd5e8405e50b1d81545dbe1d50d68047694fd334f721c595dc5f0edf5000091e1a21b60811da16f9a3809160c0e165119601520e8ca08da53f5573e8cd3dc6c04c693c86e0506b8007340d921118f7111c0c5553251f318713004c818c929d891dc3802c1a018794312170d1b4783d298c14481f1d97a1012c0cc8a0607e059791812b174891687d15c7b15887165291717717d917f83b7d41d7c8000240b81c0e13cca12cc25583a2f021555e32fd71628436348e0a80854d9409c89382050a5f3000c01e08b6204c8182332d80334f7460301b01345dbe1a4fb68047696031acf95503a55de46304362d712f82154cc82f4c21280e13e0468e0246d1e324a70e00b0f4a60edf50008b300786204c3820508ccb600cd3dd180c06c04d176f8693eda011da580c6b80157328733051b478c929c3802c3d2983b7d40022ce06884f8103a5559554cf8388271a013395991b4fd000e05586a69603070a34f09f410e409c74054e366077438a17e8001e0e068e020c1176f919601a011cca08da53f4cd3dc6c04c6b800693e1520e957328733044e0384b308bc084bf5c5a3661556558a10ce209d8d238e522c003011a620c8130e00ae010a4f15f8ed3f8cc08c6e050cb3d8713ccef7ec00320721ae007bd9c004006bdff7b19c00400645fe7a59c004005b5fd69d9c004003d5fc6919c004003bdfb4f99c00400285fa2d19c00400105f92cc3e0000066df82c03e000005c5f72b43e00000205f62ad9c004000edf52543e000000b5f42419c004000a5f31ed9c00400075f21a59c00400045f1,
  0x10a5f30000913e183f1a211c6a04da1850693e06d3d1520e87205155324713004c0384b859578546f4058e111937184f31d200c51f708bf5b91d1952a0cc0e0112d2ec1319048035196f0472f4452d978100f20a9a543d7b430f742478849291717717d917f8117c4f57f000024e085e13635725503a3002154cc82f4c2000e02f95612e1611da3661a1850e209ce56586d3e800381a44606e55e150a4ed5f0f1400c808c72050cb3d8713cc6a04ccd6051a0c1176f8693ecef7ec004606e1b1a18500809c8c0ac8b620433902762de338d950a5f3000e06315584cf21a0131b8141ae001cd036484463dc44703147cc61c4c0132113257f458304661046e0e4860d1260c1b60868e024a45c5dc5f645fe00009380788480606c7707c76620431f81662d711f5112f8213056f4b0334adc247831474c52f4c21280e635e413cca55a0b1ec564860d1260c5dc5f4a45c075f20000938078132110507340c71301921104c0398f7104b3151c0c51f83c6f3f8ec0a4f15f8cc08cc929c3802c4f8103d2988a060cb6008947487165a380921834498317717d29171917f8ef7ec3b7d400024e01e119840761f816078061f51106c772f821622063056f2f4c24b0331280e4adc2134c61ec564a45c075f2000091e08b1391f83c151d50d1dd0b680475e040695c05edbd001761e1a246e0e034472e8451892a0cc0e0112d70c1319c117c4004a0484860d0547742c7541d78100f20a97b2f8f72e0f57f0005d8781260c0384b3204f305520e872801553e46a80da411da16f8c95fd16829a380800024e01e1561320b0384f8104b3208a061520e889475553e5180c06a80d1b701a411da182487165a380800024e01e15613116828182251d22e04460301380e46dbd,
  0x107d5b63cb3588002d094560dd89db03e82b4f0363e6244fd48275332a01d2961f3f62529e234ecdd4d4da2dcd7000c63499860130410578984565dd1655cd4d8354b8344e5ae4cdab001984c1343f6250b5096d1074e1320d09a06d2f6a4994d0004c104270f989039535df545de6b0495b83e6c6215ade55756c5f0412e8205fd5653d5050d4a2e54123d206bdff5b5fd000c6600b629e230e5517794d77d6e0f9ac1256b795b18857c1057f5594f541435288f480a6074a587cfd6b8a95095d4c1380d4ba080960693736cb93609535493350b735d353696d7f5af7fc00318d260130410571662205c83881654888c0649149c8546c817d8003195c239426c6210ed5974d5b63d400dcdc09945760df64d680f4db5ccc20896745cc5450003195c5096420e200acf96a4fb4d52e0d09a06d336d09d4e5080b50760cd0090cf50c994c40034930410fc2961f80da411c6b801a16f8c95fc73305573280013da238117878f51a0133221a1acfc1b4fa68a1c5583a554c91300e12e1b13e184860d1260c1e5062881c54d9427d3a382175dc5f4a45c285fa00009874182251d22ca6460300f00b45d7f0e4a73221a46e0e1b60821c594860d1260c1e5062881c27d3a382175dc5f4a45c1300e12e1b13e180edf5285fa0000968a1c0cd2b7092d5bd1e0c4c00851d314bd309218344983079418a20709f4e8e085d7717d29170bf864a17e8000244b86cf21a0131b8141ae001cd036484463dc44703147cc61c4c0645fe001201b0c81361a0181b1dc1f1d98810c7e0598b5c47d4447b1598d2382a02027224e085c1d7c8297cc00024bf864161f5111fc762f821078062f57006c776204362de35503a55cca304c41ec5654d946348e0a80809c8938217075f2,
  0x12519411430025977382f2702d7d0000d1984c63104865330632785203c320285534c3728c000d050199998c0415f5e55fd5f5a83e2b01e5bcf12bcee5b5fd000aa600678bc354d58b4e4dc350251681035d2c164d52522a515d525d3057221245276c0496b5df53039545de5b83e5ade55f0415fd5653d5050d4a23d202981d2962c2a62b15e26415b24b8344ddd14c5ce65845654a10c80a4cc9d0dc940c0090be2d60560664d3364d02b81e1500f2b48114c7e31d781447d2ac806bdff5b5fd0b5f40010f3a8d20d02108e2e6b4fa0acf96bd360d4fd8953a0d93562d3f37d39370d40945a040d74b059354948a945754974c15c8849149db0125ad77d4c0e5517796e0f96b7957c1057f5594f541435293d51c8f480a6074a58b0a98ac5789905668e60a131270e9264c75e0d93419934daf7fd6d7f40043cea348556002f8b43d5a52459dd7595912422a5083736826515d537d905703b3762756d6b5652e2e0202481a2ecd925cd62552c1681035825164de3558b4f0364d2254fdb13f21f505494ed462dd402d569364d0664d30010f348554c104158a58b1ad3e82b4d8353f6254d58b3502535d2c2522a4e4dc25cd616810166293e6245154b2753324521364d0664d30010f15530410562a62b125ad495b18848c0648f48d660f565759400dd437515a0ed6964d5d640de098dd89d594b892068b55a4db8a0c75e1af7fc0043c90510962522a125ad495b18848c0648f48d660f565759400dd437515a0ed6964d5d640de098dd89d595a8b6080b936095354b55a4bb5094552cdb8a091484c75e1af7fc0043ca9166290648d4948f48dac125660f5b146d694608405c83450c408965644c35cdaf7fc817d8003189036e28068974c0934a15c0ecb0,
  0x1141998f631666304c23719e2f6063b15e3541582338245fd5653d5050d4a4f547345442e54123d202981d296342a6333fc832ac801447d2d56931d780010f6a8ea348340863c0d53562d3736cd409458040d94b45b35896068958e8938e5694913974890065981148d49597348d733d95285ac1245203c32029b17845533437281500e4660494d770633bc653b56a0f8ac0796f79caf581af7fd6d7f4002d034140aa3f88e2e142538566063b080bb364b75a85a041588e059354002d0b8508565a0958e82c40d8a40565360252c81f3552b2c528000b43f8d624e390f56575967649400dcdc09945754df640db5855c0ecb007d5b4bcb34a4002d1425a1582563803c533485534196114d809595740d562d348d8f96bd3a0d93f37d393705a040d74b059354948a945754974c15c8849149db0125ad77d4c0e5517796e0f96b795998c17c104678bcc75e1af7fd6d7f40043c34140aa2393c5094e5f8564c1808ddad3e82b4d8353f62500130661383e1348d82d41db3425394c0342701b4bda9265343e02b3edad4d8354e5d24cdcf6604565cd2654a11480f0c80a154cd0dca01981218cef194ed5a83e2b01e3f5b15bde72bd604f836602234ecdd4d4da2dcd726d324f5475b5fd000c60d0502a8a7410578d44565cd2655d01480f4d2251562c3f21f15e26416324c631666306056019cee2b81e2b55c5803c58db74502f44db96a04869d5857d5231d781447d2ac80444860010f6a8ea34834084a58d1ad3e82b4d8353f6254d5d06504565cd24e4dc1480f168101562b15e263e624416324c6316663019e2f16629605572753331d781447d2ac800010f3a8d20d0212a633024312742f265320d0e80a12f6c8e76682d7d0003a930416320283328437,
  0x14c8a6074a5561a6121a96e5120bd113985c0445f385000b0ff91115221032142401cfb6b4d733c231f9360d45203d397493373c5534d9890c633bd6a0f96f79d8090893351353693b3756d7f400180b4319aa3a8d20d0202a05714245068974b4954a4d8094b207cd5620b1590002d092358ff9100a0cca10dca0650451981265cd2194cc1480f1547f0900708c874482f455b75883c445b857d5b698482aa356a559585532981d2961f416323f6254c6314d4da000c66a8ea34834080a815c501899890c1a25d2d25529360252c81f355882c5643f82c404e117811174e64402f4548840c8544db9090076a04835ccf08c7e69d581480f2901d154d329e236623e24cd42dcd7000602d0c66a8ea34834080a815c50602423b464048ac078678bcab56d5e0f1616d9120bd1139915220af2085c0442401c5f38423211000b103628d8094d53386332c50900ff590b007cd74b0b34a4948a8973585a040578fc598a58155d635514552c9148461394b55a40043cea34834080a99044565cd2655d01480f4d2361562b3e624416324c6316663d275334e4dc24d282c01f2cd292522a25cd616810166295154b245212d5690010f3a834080a915850900ed190122b01e19e2f2ad5b5783c585b64482f444e6454882bc82170110900717ce108c844002c3fd642c01f2cd292501a40d8a25d2d3602535d8c354ce18ccb4d8351423d4e5d26623e4d4da24cd4184e52d56931d7858d54605570010f3a8d20d0202a4578fe32412264c631000c63a8d20d18015d988f81a25d2d25529360252c81f355882c5643f82c404e117811174e64402f44db64548840c855803c0900757d5b35ccf08c7e2aa2f1480f19a30154d3184e52d56958d54605570010f0d0202a492,
  0x16c5e169848540396a55953d5050d4a2e54123d202981d2964d4548840c85535dc090075a83e35ccf08c7e5bcf11480f19a304e5d2154d36624b15e482a6410863c31d782d569184e56bdff5b5fd0010f6a8ea348341424e87d058c9316a8fa0acfd6c4f96b13e0d9340d53d3793736c580405b364ba080b95ad5a0ed5d930974b4dd588954a5594b8d8094b207c92910d5620b1590fe0b1013845e0445d399100bd136e5a8121a7561415253b518b750061394b55a40043daa3a8d21593835902450a59343d5a52459dd7595912422a5083736826515d537d900010f50094370965764c0283328437281941146604997348653305203c551fc633bc2401d6a0f8239196f79caf581116e180929a6121a95657f5596154d4f541435293d51c8f480a6074a5925058c9318c457920a9904218f0c75e0b55a4613956d7f40043daa3a8d20d0506624b578aa8dd7c1040043c34158504c08e4f1425397e6024a1159574197349348945203cfc87c558b00043cd21585066130410a59242d41db3425394c0342701b4bda9265343e02b3f5b1415824f836338244f5473454426d322981d29558698486a5b94482f444e645488170110900717ce108c844002c40d8a360253fe443edad35d8c4d8354e5d24cdcf66247654d1354ce142454ecdd4d4da24cd4000602d0c66a8ea34834080a815e480445f39c5d381120bcfe0b115221032142401c2391901625116e0d6095a6120d9635a95656154d380d4a607537744a587caf581058c996114fd895808f9318c53536800180c66a8ea34834080a815cd46519891c3c58db757d5b4502f2a81e44c872b481000ae5811008e46609040b5076cd094e5300d09c06d2f6a4994d0f80acfd6c53e0d8ce0913d51cd15109b,
  0x14a8bd9600403c6504c64470311200d47dc211cba045f1001201112b95e4c5703b376275652e2481a2552c35a4f56d6b2e0202ecd925cd616810166554e5d2662313edaa4c250505494ed462dd402901d29e54354ce18ccb1424e15e482a6410863c184e52d56931d780010f6a8ea348349582b3f5b13e5ac4f8364d0354f4de4dcdb0013a3e938166550445f39c5d381120bcfe0b115221032142401c23918af5818094d01624954b0d6949116e1a6121a95656154c613940043daa08056188d429e54098df640db8a15c8849149db0125ad77d4c0e551778dd89d6e0f9595a96b794b688d7c104b55a4c75e08f481435294f5417f559af7fd6d7f40043ca72518094dd55122a57221245276c0496b5df53039545de5b83e5ade55f041605602ba4608807094884502f44ce717811174e03fa392481a2565140d8a25d2d36025184e52d56931d7823d2050d4a53d50585535fd566bdff5b5fd0010f08056188d429d1035a52078ab578ad3b57c104640498179c673c56e0f96b7714c0e4af209517842401db012423211ad495000b08c064ff59091490b007d688e8b34a48f480b9505435294f5417f5596d7f5af7fc002d0201586229d02256519315c0ecdd89d594b892068954b0d693d5b5acb8080bb364973585a040593793c0d93f6c5396b8fc87d415253b518b750057920a9904218f0c75e0b55a461395058c80043daa3a8d20d130296509315c0ecdd588954a5594b8b207c92910b1590fe0b1012102201c252211493503628d809457920a9904218f0c75e0b55a461394d533850939415240043daa3a8d20d0a54e096568d693c354d58b4dcdb35025160103652d16cd62581a24e392563a3fce05a524170112401917ce7235254482f6b049445b8,
  0x18352a0cd292e44498849831776ed160c11b701a498d7b1852d1780c00cbf445194740b1687c058880607f9651d3147b1b8871c409874000587812c156888a9921555a1638597680471bcbf0004b689182f9a498cbd1180d5e0401260c000785e8445da62034472f4452e578101280cd7b1852d1780c00c0b9808b1cc18014151b87a0592b5b87d4447f1d8be0841e018bd5c01b1dd8810d8b78d8d23849831540e82a02177429536502722474054e0809196fc77439a297d57328c1310098741d7c8297cc00058781304f9843046dbd45d1c5e840218185e4602245a001185d88a02e6004c6d3f46b3e4693d5a411d540e8c808da165d53650cd2a4e09703c02cbe08439290bd960860608b1cc7f1c018014159792b975796f0cb600894751896cc13112131d573283b7d400058781304f68a5f1d87e0581e0187d15c1b1dc0a00d888180d16c8a060871c47b1b81d7c809874001e04c300880565e1017b185772f00c00c4495c0b1740987400481784ae5d789520e98810d5584d8d1e41e0181b1d07a0598b5c47d4441d7c8005587e380bf9700d11cbd114b95e0404a0335ec614b45e0300302c5a2201822c73060050546e1e8164ad6e1f5111fc761260c2f821078065ddbb21d1c2f57006c77458306204346dc062de36348e690475503a0a8086859754d9409c893825a304c455cca0261d075f20a5f3000161e04f6891896de25483a6204355613634790780606c741e8161fe5962d711f5112f8212f6584ae57114bc5da0e4683045e1e22e04304c4484c755cca075f2000161e04f689183825a060871c489168140140a00c191c00d16009874000588a1fe59014151c4191c0860607e058891687d15c0a00c0d1792c0cd295b47b44009874000588a,
  0x122c7306005056702266f1326b645fe000161e1a24627111da16f9a3809160c0e165119601520e8ca08da53f5573e8cd3dc6c8692170d2c0cd295b4bc084c14487e058c929d2b1747d15c3802c0a00d1b4783d2980d16c8a060871c47b1b8bf30d55324899bc3b7d409874001e04d05670868c93d5218346804d297046d3e91c9a449831560e9774295365074054e0808774386b3f1a29b80c00c0b1695532409874001e04d2266f3f5a411c6c86921835a16f8c95fd29705160c11c9a51b83849831779b5194740c00c0b16809874001e04d225a29b8334a5c14ae5747031485c66484463d011ba6c68047695c04683045dbb114bc1c4c047cc64651d4b45e0300302c5a645fe0261d0004d225a25de6d3d06c85072050001c1186846e9b0030366902e605dd0a1d015465bf1dd0e68a6a22c731fc700600505666474c51280e13e610261d000161e04c9ae162fe5c3859768047694fd55cfa1b0131acf31c0141cd003c0293b57c1a4f532023334a90f00b0e4a42181832d802251d4626745dbb5da690300302e681bcbf474c53bdfb0edf50261d0007812c7e229a29a83147dc24860d4a8334a4b9112621260c4b45e5ec61000784700d5da6965ce084da011d540e9a53f5573e86c04c6b3cc7005073400f00a4ed5f0693d4c808ccb6011899ccd2a58d1e43c02c1e01917470392901b1d0860607a058891687d15c6f2fd53320ef7ec3b7d41d7c80012c7e229a202e6885556970e165cbe98da011da57011a0c06f2fc0012c7e68916462670c51f709218352a0cd292e44498849831774287405477439a29917b1852d1788b16c0c00c0b9951d3144a0384f98409874000587813015999123025e1f8162245a1f4571ec6e000781301502e650c51f70921,
  0x1064731f457554f91a8131a4fb6804768dbf6950f1b4f73302332d804603045dbb5d8405e460028030345b5ed0c1e27346d1e324a70e00b0f4a622a780edf50261d075f20001612e795bd2c0ccc008529704bd9611c0c52b95d21719921118f4046e050733d06c04c693e1520e9553251f318713004c0384b858bf97157658e409ce36606b3f1a29dc4f9d07f964e14e89e070a3418452d8f20a8f7424789cd917f8f57f0a17e8000588a9e16f4b033300214a5c12f658470314ae57485c66484463d011b81447cc62fcc31c4c01300e12e761cd003c0293b57c32023334a90f00b0e4a42181832d802251d462751a4fb680476950f3853a2781c28d06114b63c82a3dd091e2731fe5913e74645fe3bdfb0edf53d5fc285fa00016229a29de5c2fa1655cfa1b0131acf31c0141bcbf000e01f8681c84b9d96f4b033300214a5c12f658470314ae57485c66484463d011ba6c47cc62fcc31c4c01300e12e67114b63c82a3dd091fe5913e7445dbe680476950f1e273645fe3d5fc00016229a246275084bd960bf9712b95d573292131cc1310e14e89e070a3418452d8f20a8f7424789cc7f964f57f0a17e8000588a13e74868c93d5218346804d292e46d3e84498849831560e9774295365074054e0808774386b3f17b6f5a29c51a0c1199c917470860608b1cc18014159c0899bd553244c9ac00058789cd6f300214b0332f6584a5c14ae5d47031485c66484463d011b8141cd003c0293b57c320235e5bc32d801c4c02fcc347cc6334a90f00b0e4a42181822c7306005056702266f1326b645fe3bdfb0edf5000161e1199c96f300214b0332f6584a5c14ae5747031485c66484463d011ba6c114bc680475da0e695c0468301c4c02fcc347cc645d1c21818,
  0x118c9e4d8350c80a4e5d20dca3662264d4da24cd4184e52d56931d7858d54605570d67b0010f34930410a915e888bcab200668c0208f58155c359ec0043ca92499914287a1457a0905608ce090d1510a6074a59f82321d120bd11398ff3805c045497205f3a9240c927731156e8a9569231358314c61394c75e00000d0f349aba182c4058940c8535a5209007354ce18ccb0847d14284000fe4402243ca715a850405b3585936c96069360d4959453562d03214d49482401c21200aa8ed801057d794938e56a0f8d733c632796f3c45203c32028668c1397485534c3728d98a0cb55a48f480b95053d51d435294f5417f558359ed6d7f40043cfe4402229c561428403c551fc53a042401c633b021200aa8ed80929318c4b55a4359ec0043cfe0888e2e13c5094e5f85614198a0c354ddd14e58d6584536025654d1354ce1400f14e816668035d894002c40c851547f090070867f18cef5a83e3f5b15bde74f836602234ecdd4d4da2dcd726d324f5475b5fd000c63f82229d0415e82028332843728194114660499734865330359ec001899814e810b5076cd094e5300d09c06d2f6a4994d0f80acfb6b5360d5397493373c00269044d0fc666808d4ab200511f4359ec00318a7410570867f1098776d856194a0e0d009147530cf50c00608d2520a59f87205a7a000899f46f05a7a0007d9f06c05a7a000359ec334a56d4b5c32f0214821a2fcc31300e12e791b4f713e043302368dbf32d80460303051245dbb1f8165d840324a71ec6e5e4604ac5d1f4570e00b050050280346d1e0f4a6064730345b22a783853a2781c5ed0c28d061e2730edf50261d285fa000169e843635e462d715583a2f82154cc82f4c230512624770680607c761f8161ec6e05005,
  0x15883c585b608c874482f455ba444e63fce06a848170116a5cb17cea4903249dc95283869d585f55557d5251d4c4ed46265310b5f400122180b4420e8520a5a54d31500f6628f1447d08007094854082c4058914ccf0017c3f8222b8d7a512d2581a3602524e39000b43f8d4250d6a4c090bc9c0c49a4c0343a8284bdb239d9a412914cdcf662900b5f4001083a0985f0fe088ae4d2924d8fca009c06c9b4e1060b400420984d19941291094d9634d7625380d5000b13774503215961142401d95344d5338211f450a3c005f0fe088ae4d198a400f1547f14e810900718cec084802a81e2b68e0017c088ae66050a3ccd1500f1981214e8118cef5a83e5bde7600415fd5f194ed5b5fd0017c660502b68e950d53386332c211f45092981a3057a2d116e1a6121a95657f5594f541435293d51c8f480a6074a9a2905608a59f8ce09149768d161931271841082e0258768831268ea959aba198314c359ec2d7d00000d0f34a8d950d56202120c633bcfea156a0f8239196f79caf5816154d116e1a6121a95656d7f40043daa29c566068c39c5e045120bc5d38115220fea082401c23918af5818088c219fcb735c61394c75e16154c0043d0429d1015e8b048653b4678bcac078ab56d5e0f1616d9120bd1139915220af2085c0442401c5f38423211000b103628d8094d53386332c211f450a24ff590934a0b007cd74b0b34a4948a939370973585a040558ac57a20f9890598a58155d635514552c9d4cc9148461394b55a40043cd24c1042a68a74194115348d99734999a1c5203c0043d302a4f81513824850a2412194ed19e2f2b01e2ad5b5783c585b64482f444e6454882bc82170110900717ce108c844002c40d8a36025354ce0847d142873fe4435d8c,
  0x11f4ae0782001caba7823a74d7630ad571360d5600f1397485534d636dc2522198a81140bcfb4d5136e49a06da81209d4e5ab731080b5260c90760d25720d0091489f9231358314c5f3910c0b90fa6d0b128994c4cf50d5f549a7560359ec0000d3429510410d2a8832495cb49ceb6a0481801169db8174e64429f662a03edb04f0366ad5a4fd4834d452753348c4d60c5317ce44302e43e9b42c4a4d4da4ecdd0000315ca9a8586610423402461da233d823aa324129c4c6310d67b001824d09c348fa662a0208ae0782401cad3b4211f464048508c0678bcaba7823a74d763063279360d432029397485534c3728d635518155c359ec00179342a5106669f0bd136d915221600f02401d5f56c212000058910088aba7825354ce1400f3658a4082c3fce017011184e84502f44c874048414c7e0005e4405435823a742b3e6243f6254c6310d67b00134270fa41198a729a446966a5592981d29695525da3a5a16104261d87425842a54534a8d2d569184e548c4d60c530000343e9b0a0e7668eb269040b430025076cc2f27130a6181a6457a5c2d7d000420e843ca74429a0445f39c5d381120bcfea15156e823919aaa30af580613956154c0043ca74405660699948d53386332c211f4d74b0509289494c8f4813d51d435294f5417f558359ec0043ca7440564c180a602f44ce7454881781109007174e0084833fa922653708e464128b5f5e55a83e5bde72bd60602234d4da2dcd7184e531d78585535b5fd0010f420e829d1015e970c927731253a9aa1205e045a76e05d39800488606a111a58090bc9c0c49a4c0343a8284bdb239d9a4102d41d382681b4cdab275363f02b3edb04f0364fcdf16810164d52529335e943e5ac3558b15cda4d2922bd5d,
  0x116cdc17ce42cd6858d54605570010d158a944139aa8496b5256c6212301923d235983d595d65003750dd45683b5a59331d7557530378262581a36d6124d28376272c01f245215154b254d55656a2d8202e4d82ed426bdff000b22a4592d2a90242f27031269300d0ea0a12f6c8e766904a453373d98a9ce9685841098761d09610d29f949721240c9273ad03388600445d3982121910a957d554994c4a4074a9a853536893351231358314c5f390b35a10c0b90fa6d0b1282d7d00000ca615ea8094d9634d74b1380d49406937744974a996114b407d95344d5620b159050a3cfea40af2082401c23a98002c8924d17c08102662a71159774595345360d45003d3963455340d8094d74b094068974a8b407cd5620b1590fe0b101210531f8002c8924d10266023a98253658d35d2c4e0352501a4ddd125d2a658452d01f654d1355882c5641428f3fa902bd5d665cf5883c4c834585b608c874c49c4482f0b809455ba0c49a6a8483a8286a5cb3a5a1490326104249dc961d875283834a7e526a44bdb239d9a412a348c4d60c532cd684302e43e9b42c4a51d4c57d525f55569d580b5f4000032493429510a94ee19a302b81e1447d2ae9e0800708e9d2b55c35d8c5803c4d83558db7094884e5d2154d34502f6623144db94c2326a0483ada26adcc6184249832615da495c848c4d60c5317ce44302e43e9b42c4a0d67b000034d15e6991041549a90253658d35d2c4e0352501a4ddd125d2a658452d01f654d1355882c5641428f3fa902bd5d5883c585b608c874482f455ba6a8486a5cb4903249dc952838525da610426669161d874258434aa248c4d60c532cd684302e43e9b42c4a2653151d4c57d525f55569d58000032493429510412a38c0673b851,
  0x14f836615da4f4de520381601052dc916cd6498322581a495cb2552c24d286a048358252c01f6adba3658a2d5664502f40aad44c8748c4d60c5317ce42cd684302e43e9b42c4a4ed4651d4c69d582901d2a6b015ea83558b3e5ac4d2b4000032991008eb50242f27031269300d0ea0a12f6c8e766904a453373d98accaf575620f1616d9120bd156e9aa121a972ce9685240c984109277258761d096114a0e0d29f949ac997745360d5393705a04059360b8080bb5b15c0ed5bac423ab503598df58cb407d594b8b14a092a95231358314c5f390b35a0c55dd0c0b90fa6d0b128994c4b750141525475315f5497d555a7560a4074a9ac057aa02d7d00000ca644134ad0d11428f650450017c089962b998acd8734aa261842416a4615da60c5357d5269d5800003295104d149ac81720d17215155983d318225a5d85959130d73510373682650dd43758f205f6000c4500de56eb10c92572d273ada812060045a76e05d39910abdab569231345f3910c0b90fa6d0b1280000c562a6b00b101624ff20cd60942001cd9340251fc5403c5334996115998c051ab8678bcaba7823ab503ab195740d562d34aad39aa85f390b35a10c0b90fa6d0b129635518155c359ec0000c562a510abc1e2b4ed2bc82190120900718ccb0847d000222a866146ae044613a05d381140bcfe0b11321d01210001791040823ab4d62581a2552c1681024d2835825166a92c01f3658a2d566000b2158a935103ab1ad3eaa04d8356669f60c5317ce44302e43e9b42c4a2753334d45000032a5104e134aac12194ed18ccb2b01e1400f19e2f2bc821547f2ae9e0900708c874482f454e818011174e0084833f82c4058914ccf358253552b2481a40d6625d2a2d2a9254d5160103658d,
  0x1631360d5393705a04059360b8080bb5b15c0ed594b892a9999a44531f8d5620fe0b101210002c856260b64090808d5a41134aec3b5652e56eb12481a5756c37d6325d2a2e8202d2b72e4d8254d51601016cdf4f8364f5b03e82b2bd5d3f5ab5883c4c834585b64c49c4482f0b809455ba0c49a6a8483a8286a5cb3a5a1490326104249dc961d875283834a7e526b94bdb239d9a412b808eb53e5ac3558b4d2b448c4d60c532cd68315774302e43e9b42c4a2dd404ed465054951d4c57d525f55569d582901d2a6b015ea80b5f40000329910ae8ee2b81e19a302b55c1447d2ae9e5803c0800758db7094884502f6623144db94c2326a0483ada26adcc6184249832615da495c848c4d60c5357d5269d580d67b000032951008905526b90ed594b95bac492068df58c974a8b4adcaf5755d5b1620f0ba081616d8b936095355120bc58041156e85b37daa1213e0d9a972d3d6c1240c8fa0ad27724fd4d94a0e09c06d497689b4e184109060b58761d09610d2ad9231358314cb35a0c55dd0c0b90fa6d0b128994c4b75013b51941525475315f5497d555a7560a4074a9ac057aa0d562cf96b134ad023ad40000ca644104ae29335e943fd642c01f000b25f0d4088942b8b4adc1f2d5662c5284082c2481a405892552c35825364d01500f14cd2658456663025cd619cee168102b81e2b55c1447d166552ae9e5803c080074e5ae58db7094883f02b4502f3ed3544db93fce02681b6a04817011275396adcc184eb4202d4983241d83495c8340245227e48c4d60c5317ce42cd684302e43e9b42c4a2653133d434ed4657d5269d582901d2a6b015ea83558b3e5ac655d04d2b408eb50d67b0000329910410d2ada1f416324c5aa3e82b3ada234d873f5b161842,
  0x100c5708ec40a0eb268e968430025841082f2718761d300d0d20912f6c8e7668cf60904a013373d8314c9b4c8d151135368fd6c53e0d93b3753d51ca6b042d7d00000c57666c34888c065640f49149d69761b0125440ddad77d4174d4c0e5580ed517795b63d6745d6e0f8dc0988205d6b794df5d4854557c104c688d81580db584ae918b007d11a58b55986138923134b35a10c0b90fa6d0b1288f481435294f5416154d7f559a95655d5b0ba080b9504a6b05af7fd6d7f4817d80000cb608d03b082b3edb03e5ac4f0364d0354fcdf4e4dc16810166bc56eb14ddd137d6325d2a65ab32d2bf665cf3f5ab4c8344c49c0b8090c49a3a8284bdb239d9a412c02bc820900708ebe3a5a16104261d874258434a7e525c84903249ceb40ce218011174e608486442ba5f555505494ed462dd40265312901d2a6b015ea848c4d60c5317ce42cd68315774302e43e9b42c4a0b5f40000329ac174596acd360d599a45356b0f80acfb6c13c0d93f37d393705a04059af15bac4df58c974a8b4afcfd4d89c06c9b4e1060b4b35a0c55dc0043456260b64e9405f1083a0222b904b00df4f836168104f5b0164d53e82b252933e5ac3558b35e944d2923fd642c01f000b2158984e97c420e8088ae3f0b4afc0f144d1154d0650453602565dd135d8c4d8354d5ac3e02b665cf3f5ab4c8344c49c0b8090c49a3a8284bdb239d9a412bd3edb04f0364fcdf4e4dc16810166bc56eb137d6325d2a2d01f355882c5643f82c4048414c7e2cd68315770b5f40010d158982d93a50102420e808ebe4d8fc0ac9c06cf96b09b4e134aed060b4002c856260b64090808d5a3e904af43b5756c5652e2e8202481a2e4d8254d5000b62595a166bc03c513445534194114d809597744d7,
  0x1315774302e43e9b42c4a23d202e54150d4a53d50585535fd5629ac115ec82b4816bdff5b5fd0000308cb5b302230d7331d1536826210173759220d17205f6000c437967b2c172151520d17318225983d30d73595d636826502b13758f205f6000c43796856eca8d8f96bd318c53a0d99934d3f37d3937054a745a040d74b0593549489cdc098df64d680f5654896745c8c0648205c9149c8546db0125ad77d4c0e5517796e0f96b7957c10581580ae919595a911a58b6b0861389020b0ff590db584b007d231345f390b35a10c0b90fa6d0b1288f4813d51d4f5416154d7f559a9564a6b0457b2101210359ec817d9af7fd6d7f40000c234d0b4b25e55a83e5f2905bde72bd60602c73fd6436d612c01f2d6c608ec4666c34d4da2dcd72cd684302e43e9b42c4a29ac15b5fd0000315ec84888c065640f49149d69761b0125440ddad77d4174d4c0e5580ed517795b63d6745d6e0f8dc0988205d6b794df5d4854557c104c688c8f481435294f5417f5595d5b0ba080b9505af7fd6d7f4817d80029cb636980b1e8f1447d2bd60082a7600415f5e55a83e5bdde54039535df6b0496c52724019235225903d5a5d859d925103737026505d336d8e5603b56d2f2501a40d6637d6325d2a2cd684302e43e9b42c4a23d2050d4a53d505fd5624cd44d4da5756c2e8202dcd72e54129ac1666c308ec45b5fd6bdff0000315cb5b19602ba90600415f5e55a83e5bdde54039535df6b0496c52724019235225903d5a5d851037505d35603b56d8f59d17370262081737d752151531a823fd6436d6123d2050d4a53d505fd564d4da5756c2e8202dcd72e5415b5fd6bdff205f6000a715d98089042c6c5a9903b08b35a10c0b90fa6d0b12893350b735d3536999b0c00,
  0x14a903598b4b44359ec0000d342bed3094d9634d54ad380d4920693736c95354004d09635859b483e5bdde5ade5540395f290535df665d26b0494e0356c6214dcdb31d7516010378265753016cd6376272581a256d05656a2dacf2bece3fd6436d6124d282c01f2cd684302e43e9b42c4a23d2050d4a53d5029ac115ec808ecd5b5fd6bdff000034d0b4b455e2aaae5f04114230605e719cf16629c5b83e415375addc2601b5303927536545e13f02b6c0493e5af3edad6b5254e8364d835230194fcdf4e4dc24524168105a23a164d523d2026d322e5414f54750d4a53d505fd5629ac115ec808ecd0d67b5b5fd6bdff000034d0b4256d074998a41380d57d7953736d6a0f8580416f79c5b36580b1cba080b9504a6b0457b2023b34db584ff590b007cb35a10c0b90fa6d0b128afb396d7f40000d342d0b6b3daf4e8363e2364fcdf4e4dc16810164d5252273702637d935a03d5952259d172301920817245272151b6c0496b5df53039545de4c6315b83e666305656a5ade51447d2dac75f041080076056019cee0948223d204f54753d505fd5629ac115ec808ecd36d612c01f2cd684302e43e9b42c4a205f66bdff0d67b5b5fd000034d0b42bece77d4c0e5ac12551779b18856e0f8c75d56b794de0995d4c17c104dd89c9606981580954b0ae919595a8d609511a58b6b08d962861389020b0d562cff590db584934a134b24b007cb5b310121123134b35a10c0b90fa6d0b1288f481435294f5416154d7f559a9564a6b05af7fd6d7f40000c23b341016cd9166bc2e8202dd6a5603b575d551037505d65903d59ecb56eca5a52424019235256b0496c5e154039535dc5a83e5bde7600415f55e2a81e2bd5d5883c57db5442ad40d6637d6325d2a17ce4,
  0x100003b74456663065cd219cf11480f5b83e146d65ade508ecd655d04d2d8156db0d67b5b5fd000035f6dc0b101624ff20cd60942001cd9340251fc23b34d562d34b6103598b4b680000c55b6e3b2ac801447d0825140d8a18cef360255a83e252b735e945bde72bd60600415f6d93fd642c01f2cd684302e43e9b42c4a23d202e54150d4a53d505fd5629ac115ec808ecd3558b4d2d80d67b5b5fd000032d2da098df64cdd89d680f4954b1654896745cd60948c0648205cd93409149c8546c5403db012453349ad77d96115595a94c0e5998c0b6b1d51778673c5818ed6e0f851b596b794ab5788f480b9505435294f540a6b0457b2023b34d562d9574134b60db584ff590b007cb35a10c0b90fa6d0b128817d9af7fc359ed6d7f40000cb45f6d901c2120c251fcfe0b05403d016245333cd6b48580405bb55998c051b597c1058179c673c56e0f96b7714c0e551785b0125ad4948c0649149168b5d03598974a8b4b448f4813d51d4f5417f558a6b0457b2023b34359ed6d7f5af7fc0000d34b6037515d5505d65703b5903d56eca50d4a29ac159ecb37d632d2d1315774302e43e9b42c4a5656a2dad4000034d168b5cf15b83e19aae5ade52ad5e5b5fd000221457db59af4e8363e2364fcdf4e4dc4c6310d67b0013c4d19816ed55797c104aaab98179c673c56e0f96b7714c0e45003d51784551fdb01242401dad4942120c8c064fe0b091491016245333d68b28d6b495aaf0580405b364ba080c55dd0c0b90fa6d0b1288f480b95054f5417f558a6b0457b2023b34974a8df58d03598b4b456d7f5af7fc0000d342dad46bd3a0d8f88d93f37d393705a04059b48d7625318c5000b1998c0ff20c511f42001c673b8252093d51ca6b0457b2023b3497,
  0x1538d351491485717dc0008cde4090e4c8a9b9c090bc9c0c49a4c0343a8284bdb239d9a412e43a59e0b5f4001323494a49173b982e42d764344b308220100231d7b01c5200edd0010e31175b943851dc7525da488326104261c5549c4f60ee2018023a59e0145100edd000d25292441173b91b869848442ad6a5cb17cea00023409aa496e30b5096710760cea0a0d0090e7680cf61400348e841183b898a4082c360253fe4435d8c354ce4d835142304e5d2662e04048424cd44d4da19cee2b81e2ad5e2b4810d67b0002315d7d2d2e15e8c4089720fcc75d57567cde098ea8c8db63904a71580ecfb6c15b5ad3c0d8b80813f520bb5089d4cca8074a754cc35d95d4c1600f10a0b8960695f6d50d5a0dd588954a5100bcb2a99153a10f3950338860b7d318c51321c93350b735d353693b374a55556357581580ae078ab578ad205717dc359ec0008c575f4b4662e03a9240c85e045237292713c5d38da6120060090a0b9ab6e8051450d5a1140bd720fcb207d116d5755ed0f5e0b15855e0f0c688cdab1da95656154ca6074a9b78b735c03b75717dc004485729162600b466060b7c3b5658e57530368262581a37d753756225529318222c81f30d762c5674282e434e417811174e94883249c4f43c4c018023157a014515c83f495c85d59f520383aa3251dd94129c60aa03edb056d6b4f0362e02052d4e4fd4834d452ed422753324cd42dcd74d4da4ecdd4c63100edd5c5f70d67b000572d198180a9b781016cd9166bc2e8202dd6a5603b575d551037505d65903d56eca5a52424019235256b0496c5e154039535dc5a83e5bde7600415f6dc59ecb37d6325d2a2d2da15ec85fd5653d5050d4a2e54123d2029ac1315774302e43e9b42c4a6bdff5b5fd,
  0x10fd75bb141525717dc003715c3f130308a5bcd7a310225c83f31d755d59f378263aa3236d8e4129c5603b3edb056d6b4f0362e0204fd482ed42275332dcd74d4da4ecdd4c6315c5f70d67b000573715c660c22a6f2094d7630d5339360d45003d397485534d98bc0d962861388531f9353680008c572d103bc59f3aa325d03f412ee5cc510100201eef5a52424019235256b04961ddb6c5e152838434e45403951dc717811535dc48a96174e65a83e442465bde72bd60600416a5595fd565855353d505254d3454423d202981d296ed3f6252a6de4c63124cd44d4da5f6e85c5f700edd6bdff5b5fd0d67b0002315cb418198bc03d5959159ecb3682637d7537562318222c81f3157a30d762c5675c83f4282e5d45243c4c5c5f7000b44316801eef610d2091080b4cf6150766d82108e8ba585150003418641005bb83b5658e56eb13682637d75318223157a5c83f5d6ec575302581a37562255292c81f30d762c56742aeb505495c5f7000922d0604c0fc296ed66ce8ba5060b58761d09610d287d058c804008eb67c0714803b74004c0fc29575bb1c8522954903248ce91701117ce44302e49c4f43c4c01802014513a4995c83f0b8095d59f4259c0c49a3aa32412ea0b5f45c5f700edd000604c0fc2d0a542aeb72148a55240c9233a45c0445f3910c0b92713d0f1300600805ba4e966d060b58761d09610d287c03b74002d0604c0fc2950a412ea0a0e7680eb67d82109740fd8515173145717dc00618e8016e90ed5d5b159638ba080dab1cb9504a6074a9b9d3373d98a995b4bcb34a4940690f5a503598df58c974a8b4b8581580ae078ab578a5554ad20493350b735d353680008c575f6e8098dd5d0db8a0c4b94c75ed740fd73b9925b8dab5694b,
  0x126537412fa49c4f43c4c01802014515c83f5d6f93f6254c63114c7e4048415ef82753334d454fd4852d4e00edd5c5f70d67b000232d1342a598bec2e42ce3436aa17011445b8184e26984840ae36a5cb17cea4e236492e43e6242753334d4552d4e6ad5a4c63143c4c01802014515c83f5d6f915ef800edd5c5f70d67b000234d0a966104be9d6500375903d50dd459d235683b238195656a235252d8206b0492e4d8575906c51b5a51816010378262101716ed53757420d144f5b0312e53ea9c43e564163236e283ad9f31d7b24521275332ed4234d455154b6ad5a4c6316bdff205f60d67b000564d0a966175be4283ac9a3a59e0c0095c83f0bc9c5d6e54c034316f54bdb239d9a505d3412805603b3f5b15756c4f8362e8204f5472e54126d322981d296f72a6e74cdcf662a656d2f2cd292501a43d6940d6637d6325d2a2d2f44ecdd4d4da2dcd724cd40b5f45c5f70002315ef80242f27031269300d0ea0a12f6c8e766904bd98715406008e967805145720fd75b94c5bd541524cf50c994c53373c2d7d003b75717dc004d0de4395a664a5bdc4260ee2615863402434d84422910013466498338e861904bd83750dd7515d55983d5703b595915658e5a51836826210173757420d14205f6000de56940316f5bb98776d058c94a0e0eb67d4771d740fd220c973145251380400807bbd69490900648d495ac125b1785500e54d7716a0f96f79d801057f5594f54149534d15108f480a6074a5bcca9bc8c35d90a0b9273ad0f39460bc1318c599748fd6b95d4c1380d4960690d5a0dd58937630954b0b207cd6910b1590fe0b103bc50121093351353697dba1717dc03b75af7fd6d7f4359ec0008c572d2f40ed596395bac4da098df5d4c6088c55e972,
  0x17fd6d7f40008cb429c941810e2c7027957c1056a0f9815816f778ae919500e511a594d77d2371dac125460e1b146d4b76c8405d86bb883451058c804008c4b94eb67c07148d1511495354f5416154d7f559a95656d7f5af7fc817d803b740008ca74c06043975c06ee4163261ddb3ad9f528385d03f51dc75cc5148a9601002442996025301c4c345445254d6a5595c5f700edd0005629d302506043f00bdd0f930df6415c0ecdd588954a5594b8b207c92910b15915b5acfe0b0b808103628bb36497358d80945a040d76305936cd5339360d45003d397485534d98bf941524b7500531f90121057be00008cb44d0a5bfc0f144d1154d0650453602565dd135d8c4d8354e4dc16810166bc25d3056eb1572f337d9330d765a2ef4282e43568375622c81f355882c5643f82c40efd43c4c018023157a014515c83f5d6ec3f6254c63114c7e4048415ef82dd405054900edd5c5f70d67b000232d13429598bf810166bc16cdc25d3056eb14e035572f337d754dd8c3756231822358252c81f30d763552b2c52842aeb24aed3658a184e22dd40505493157a5c83f5d6ec3f6254c6315c5f70d67b000562d1342959840efd48d660f48e065657588d495400ddac12543751b146d5a0ec8405d6964d5d64083450deb9cc4b950f8a8954a5740fd594b8b207d73b9892910b159125b8cfe0b103628974b4d8094d7630d5339360d45003d397493373c5534d98bedab5694b5394552cd351491484531f901211af7fc817d9717dc0008cb44d0a9bf02e434e442d67178112c01f184e22cd294082c2501a3fd8824d2b35025364d01500f144d16504565dd135d8c4d8354e4dc25cd6174e91681048832164de495c84f036520384edaf51dd93e02b60aa03ed352681b,
  0x15a83e605605bdde2ba465403944696535df48dc76b049518386c51b52ddb2101761aee20d1401002312e501c525b5fd6bdff205f600edd0002334148539605f9a84110e18175c1c3851dc752ddb4883261aee4944e0100201eef5a52424019235256b0496c5e154039535dc5a83e5bde7600415f55e2a81e2bd5d5883c57db54402f49ceb454e82b48144c8723d20345445254d53d50585535fd56435682c81f2c5643f82c40d8a3602535d8c354ce1400f154d314c7e40484415372601b275363f02b3e5af4e8364fcdf16810164db15ef84f5473edad4d8354e5d26630426d322981d296ff2a6fc00edd6bdff5b5fd000232d134187060e14b76d4771d86bb922a580400910a658094c6139407130d151149535a956403b7400158a72510443f05bb98776d058c94a0e0eb67d4771d740fd220c973145251380400807bbd69490900648d495ac125b1785500e54d7716a0f96f79d801057d578aa078af5750d5a1620f0b207d5f6d4b1591100bcfe0b1273ad153a10338860c0c95354580405bb55318c4ad205012111321c57be08f480d15113d51d495354f5416154d7f558a6074a5bfca9bf1717dc03b75af7fd6d7f4359ec0008cb44d198c101e2ad5e2bd5d5f0415883c605e757db55b83e4402f5addc455ba530396a848545e169dca6c049488326b525494ea230191781124524174e35a2ef4282e435682c81f2c70249c4f01802014515c83f5d70143f002b48144c8715ef823d2053d50585535fd566a5595b5fd6bdff00edd5c5f7000232d0a74c09418303125b1885ad77cc75d54c0e4de09951778dd89d6e0f9595a96b794b6b1d7c10581580ae919113985c0445f3915d4c10c0b8960690b59cdb584934a08f481435294f5416154d7f559af,
  0x162cf96b003b75717dc00158b44d4a640f130242f27031269300d0ea0a12f6c8e766904c45074e09a06d336ac9d4d82d7d000260ce3a1863f7121098561983b88d0090d3611080b400338e861906413116a8fa0ad30bb0fd6c53e0d93d378580405b364bac3cc4b94b75013b5194152400158f8250a543975c419037af55703b56d6b2e0205670a00056250b6500c52eb0f6a8fa0ad30bb0fd6c53e0d93d378580405bc35740fd731440400807130b75013b51941525717dc03b7400158b43e0942950fc383b5764c56d6b376272e0205670a2ecd925cd6000562d0942d94043c5bc35352681b3e82b265373f5ab412e44cae65c83f5d70b5670a494ea17811174e34282e43f0943568375622caac52d4e5154b34d452ed4227533245213e5ac184e22552c358253658a3558b5c5f7000564d5032a70c0f56748d657588e065400dc8d49543751ac1255a0edb146d6964d5d6408405cde09883450db8a0c4b94c75edaf7fc817d800241443710e56175c2c10164d816cd62e0202581a2dd6a24d2e00056250ba5670a3585a040968a8598a4914854552c00158942a50fc24415f55e605e72a81e5b83e2bd5d5addc5883c5303957db5545e14402f6c049455ba6b5256a8482301969dca24524488325a2ef49dc90180252ae6014515c83f5d70734d844202d494ea41db3178114c3031870643f05415372601b43568275362c81f3f02b2c564174e03e5af256513f82c4e83640d8a4fcdf36025168103edad35d8c164db354ce0847d18c9e4d8351400f0c80a4e5d24cdcf154d30dca3663046a5595fd565855353d505254d4f5473454426d3223d202981d296ff2a6fc14c7e2b4814048444c8715ef85b5fd6bdff00edd5c5f70d67b000232d134c21e55f041,
  0x124019235256b0496c5e154039535dc5a83e5bde7600415f55e2a81e2bd5d435685883c2c81f57db52c5644402f3f82c49ceb454e840ce2183185fd565855353d505254d3454426d3223d2029b153e5ac4d3082b4814048444c875c5f700edd6bdff5b5fd000232d319578aa0797c104af5758179d620f16e0f95f6d56b771100bd4c0e5156e951785aa121b0125a7729ad495220c88c065253a8914905e04568bbd2713c5d38c060090a0b8051450d5a1720fcb207d75c1cb1c090fc15054dc9806c9d4d8fc0acfb6a930c0cad2051321c57be0f96b08f4809b4c8d1511495354f5416154d7f559a9564a6c5495c5cd562d34c21012116d7f5af7fc03b75717dc0008cb4183180b103628ff590d8094b007cd74b0b34a400400b435095c5f0943b0725529184eb5d03f2c81f498325cee42c56448dc7415373f82c496e3518382601b40f0c6ad5a52d4e34d45275334048415ef84d30826d32345445254d53d50585535fd566a55929b155c5f7000232d0a9c58df168104f836166bc4f5b025d303e82b5703b5658e3f71256eb13682661c5537d7501802318223a59e3157a0145130d765c83f4282e5d71043f0e505494ed4633d432dd40265312901d2a7144356837562255292c81f2c5643f82c40f134048415ef83e5ac4d30800edd5c5f7000232d0a6c55352681b3e82b265373f5ab412e44cae65c83f496e35d70b5670a43f096ad5a52d4e5154b34d452ed42275332452115ef85c5f7000233e102250dc2a714af15bac4974c0df5d4580415cbccc6088dd89c5b37cc35d9594b93e0d90abac92bb53d6c1316a8fa0acfdc498715406008e9678c55e805145720fd75c410fc39415253b518cf50cb7500994c4a4074a9c30954b0d6094d962861388d5,
  0x12d31923d2026d322e5414f54750d4a53d50585535fd566a55929b205b5fd6bdff00edd5c5f7000234d095c883851dc752ddb4883261aee4944e49ceb010021830701c5243d692d319345445254d53d50585535fd566a55929b2000edd0002341175c84364f5b04fcdf3e82b168103f712166bc61c5556eb1018023a59e3157a014515c83f5d710505494ed4633d432dd40265312901d2a71b3e5ac4d31f2571c15ef825d2a37d6343d692d31900edd5c5f70002329b2003c513445534194114d809597744d7631360d5393705a04199bdc59af15bac4c55e9720fd75c7941524b7500a4074a9c74531f857be0974a8df58d0f5a4d5620fe0b103598b4c650121095c71717dc0008ca64d31f8c530bb199748fd6b9380d53736c580405b364bac3cc4b9457be10f5a4b4c64b750141524359ec0008c944d0a55d71e03c513445534194114d809597744d7631360d5393705a040593793c0d93b6bd9973cf8c6d32b9d3f520531f857be0df58d0f5a4d5620fe0b103598b4c65012100008d342a71d15586c4806008e967805145720fcfc0ad75b94fb6c0c5bd53c0d9415253b518cf50c994c4a4074a9c6cf96b134c693f37c5a0415b4bc5935457be0df58d0f5a4b4c6403b75717dc0008ca62571c098dd5d0db8a0c4b94c75ed740fd73b91054dc9806c9b4d4fa0acfd6ad25b8d32b9dab5694b538d35149d4cc91484df58d035990f5a4b4c65717dc0008cf82a71b074a9b9ca5bdd3373d9811597745360d4df58d0f5a55b4bd393705a0405935457be1953445003c55340d8094d74b0d5620fe0b103598b4c6501210531f80008ca625534c682b3f5363edaa2701b4c23226537412ee61ddb528383ad9f51dc75d03f488325cc514944e0100201eef5a524,
  0x139423c9c03b74005d50f3f8a5cae324c6314102d6663041d9b19cee3a2e92b81e61d87425842b55c34a565803c6adba58db74502f444862ac801447d3ad9f57d5244f2969d58184e54944e0100201c520d67b00edd0017543ca50872a0c927731233a5aa1205c045a96e45f39c004906069913ca6566ad5a34d450d67b000ea43ca9ca01016cd9166bc2e8202dd6a5603b575d551037505d65903d56eca5a52424019235256b0496c5e154039535dc5a83e5bde7600415f55e2a81e2bd5d5883c57db54432449c4f59ecb018023157a014515c83f5d7265fd565855353d5050d4a2e54123d2029b2037d6325d2a2d31915ef82b4816bdff5b5fd00edd5c5f700023c9c2b3f5363edaa2701b4c23226537413213ad9f26d3229b203e5ac4d325000235d7260dd45755417595c0ed640f55bb2969490900648d495ac125b1785500e54d7716a0f96f79d801057d578aa078af575620f15f6d510c912713d67b2c06008c55e805145720fd75c8d594b89206895c88ad204974a8df58cb4c648f481435294f5416154d7f558a6c81af7fd6d7f403b75717dc0008d34c95ca69848488326adba494ea4502f17aad44c8740d662d3196a55929b200002349910c90df168104f836164db4edaf4d8353e02b4e5d23f536662313edaa2701b4c23226537413213ad9f15ef826d324f54729b200d67b000234d175c8dca69848488326adba494ea4502f17aad445b55783c58d5d2b81e2ad5e5f041605e75b83e5addc53039545e16c0496b52523019245245a03d49c4f59ecb018023157a014515c83f5d72141537595d62601b5003727536515d53f02b5703b3e5af3edad5656a4e8364d8352d8204fcdf4e4dc2ecd91681056d2f164d52b48144c8715ef837d6340d66,
  0x129f53a0c23c9c001414e5f88e2e13c509981590f3fb52a0823c9c0015ca7318fe41351978899f400130151e0c0d42560d67b0010f3a8d26ab4f928359ec0043c566017e2393c5094e14130d3a480d67b000202d0573a8c6180a86a8d2d36470d67b000d2350202a0603a857319946a998d32430d67b000d26a998188c62a0573a8201434b904359ec003490f3a8202a74a900359ec0043cea158202a450d263e0d67b0018015cea318d2663488f4359ec00664a92490f08050d1e3c0d67b0010f084ea349aad1a3b0d67b000b42a8fe5388e2e14215981143458d4359ec00410a715cc62a850d12330d67b0010f2a4ea34821d0e310d67b001984c7428c0359ec006645019b41125af7fc006c1acd0044645fe0019263b3f0fd717dc005d172cf83e5b5fd0016e5ab3d0a8f57f0003d8f2cf0293bdfb000f03b33b070a17e8002889ece8182267d0008a21b3905c817d80021082ce0161f67c0007e1eb3702c3b7d4000f038cd80a0d67b000320db350242d7d0000c02ecd0080a5f30002a09b3301c23c9c0008024cc806075f20001e06b31010117c4000480ecc0030261d0000c02b2f00803b740001804cb8202e5412ed6c2981d2a5215703b29549242285658e502f53682637d632d01f2c567375744282e312e543f2c2dcd731d7b4344b0100201c522cd2935d2c56d2f00edd0017525457cb40708486094854402f4082c455ba404e16a84844f291781169dca174e94883249dc95283851dd96084261d873482433d82412826a5595254d345442981d2972b2a7283fe442d569184e531d7b3ad9f4944e614540100201c5224cd408f2700edd001753585743f2c0445d3985f385100bd000b115221032142401c21ca913ca5a756125138040080714861,
  0x1663482581a2d56315b0a24d2e378265630b36e28605575154b34d452ed422452131d7b3ad9f2576137574312e52c5674282e43f654344b0132e01c52001754d0a9d98364fcdf4edaf168103e02b164db3f5364d8352701b4e5d226537663423edaa413054c30015f2c35f644f54726d322981d297632a728184e53ad9f25761001754d10fd943851dc752ddb48a9661aee4402f4163244ce7454884c7421781109332665d2174e0084834e0353fb574dd8c0132e01c52184e5345445254d6a5592bd605f5e55ab3d5bde7602532981d297632a7283ad9f25761001754d10f35f64c345a04057cb0d76305936d360d539d8941524b750095d84b55a4005d53443ca5d8f424c2ec665d23f5ae0017529539d8b3208483094883f82c4502f44ce7404e14469617811184eb4983248dc75183852ddb61aee415372601b275363f02b3e5af4e8366a5595254d4f5473454426d322981d2a5212954924228502f53682640d6637d632d01f2c567174e3375744282e312e543f603edad4d8354fcdf4e4dc1681015f2d56d2f2cd29164d531d7b4344b4944e0132e01c52001754d095d865118c9e40c850cb35093320dca308486662d5443534f5472981d2972b3fd642c01f2a7282d5693ad9f2cd291681015f2d164d5001754d09543f60b5823c9c001457dd7ec508f27000a715cb166104d7ac008f2700140158982d93a5f0ae421043a10dd76bf08f27000e8158984e97c2d0b2420fc2bb5cadc23c9c002b8b43517c2c894d6eb308f27001965f0ae6635aab823c9c002a86614759a7823c9c00589102af58a5023c9c002b97c3f8d7d5e9208f27000985f0fe4d0ae420e8d5a9008f27000ae4d0fe5f198d568f08f27000ae5f05066354a1423c9c00158fe43d10,
  0x1cacb55a457368f96b134db8005d4a543f7007cb34a4b558c94c28de09958c2cb159cdd5d10a0b8c4b94db8a10fca14552cbb50891484c75eceb67d0d12c04cb8071485736934db8005d4a9dbc2c3fc83404e1083321781109488184eb4536c4983248dc75183852ddb61aee4176d40f6b600415f5e55ab3d5bdde540396a5595fd5653d505254d50d4a4f547345442e54126d3223d202981d2976a15f692a766535df6b3406c51b21338174e320d144282e312e543f653ad9f4344b4944e0132e01c52001754d36e37c5a0413e0d8599553b6bd39748f80acfd4d998d08fb6a89c06d308c8994dc003a8562693c4176d0bd1339d11a585e044613ad260c8004905c6a11448b6cd14ff20cab200511f420cc8b559825214001588e2e1425398140f6b0405936c5b365360d4bac3d39d8941524b750095d84c4b950fd9457da4005d5342976ad35ab730613ad260c92371d460e14b76cd361d86bb9058c931d0999749380d537630d69102120cfe0b103da149534d1510a6074a5d9d01594b207cb54a89606893350c75eceb67d2513895d845d38cb159d0a0b90fd950d12c04cb807148a9d98005d53415f690e14b72547765260c982109237298761da6120d2091ab6e8cf609140bd1339d049fd112185e04420cc86138825214c75ed251398515004cb807148d151149535a9564005d45c15ca740f68bb0fd89531d0999d04673b8ae078ad571600f1636dd140bd11218ab20113ca420cc8613882521451339020b0d4094ff910d7631360d539d89a75615f54925138d94b501594b207cb54a89606895d84b159d0a0b90fd950d12c04cb807148005d534248a5d9c802aa2f0833219b4109485144ce4082c350253fe4435d8c4d835405654e5d23652d2c81f,
  0x1660a52d382bc8c35d95d4c10a0b8960690d5a0dd588954a4b2dfd99e0093351353690fde00015ca9e05b8698484429f6a5cb17cea492e64cdcf34d4552d4e6ad5a5cb73001342a599e01b96a0484482f69dca445b5488325783c495c85855c520382b01e51dd92ad5e60aa05f2a724cd458d542bc8245488093320877e40d662d37d3edb04f0364fd484ecdd6ad5a6055752d4e34d45275334d4da49f79000572a4b26637f0bd136e5153a1a812060045a77285d3a5220c925721480e14776582a805f38599d05000b0678bd11218ff20cab200511f527de4004d09c3494a601aa3e9020877ea9d9973d7d57932b98aa0792572cad570af209a8121600f024cc9a76e15f6d42121910df103dec5f3910c0b90b59cb007c9335135368d35154b53963551ab56972dcd0fde00015ca92c8b4df5ca4883269848495c86a5b9520384482f51dd9454e860aa0182de6669f4d4da2753334d4552d4e6ad5a3edb04f0364fd484ecdd49f79000572a4b417910df29f44486662de08332184e2094854d4da000572a4b417903dec5501b7700187de84f01b7700127de44c01b770010fde32e0177400006ddd9e5cb73000e9dd97a5cb73000c5dd4515cb7300005dd33e5d77200172dcde55f0415ab3d6076b5bdde4082c540393fc83535df083326b340404e1094886c51b178114536c21338174e320d144282e312e543f4f6adcc184eb4983248dc75183852ddb34d8761aee4176d6a5595fd5653d505254d50d4a4f547345442e54126d3223d202981d297712a76f15cda4d36e4944e4344b0132e3ad9f01c5200175dc96337af52d01f56d2f2cd292c567253104282e312e543f70505494344b0132e01c5215cda3e5ac4d36e001752977107cb34a4b159094c38fe,
  0x1001982a5342d0602578f7716acf54c0e56f79d5178580105b0d017dd7dad4945003c8c0645333c91490d691168bbcfe0b10d5a101594b2e3503214551fc24cc821e317f5594f5408f480a6074a5e24b54a89606895e1199e1ca9e049335006ddc0015f8ee2980b1c51d7cdb5857ca9cb007cb735d35368b54a89606895e1199e1c93350a6074a5e24a9e050321424cc821e300015cb2e34e24082c1838b405652c81f2c56136ac76078a3fc831447d2dcd72d52a2581a257846678724cd42981d297892a781000570878c6dd62b7d140bd1339c5e045112185d38d0a0b90d5a0b207cb1584dab1d81e28511f4b735ca6074a5e24a9e04b54a89606895e1199e1c933510fde00015c211838b7956acf57cd516f79caf58000660506078a5d90a0b8c2bcd0d5a0dd588b2a9c21e21153a10338860bb57d5555f548fd89531d0935368b54a95d4c09606895e1199e1c933510fde00015ca5e243c585b658d5d4482f2bb54444861447d001985797c45021e21b14f8363f2804f54726d322981d29786417854cdcf4d4da4ecdd2a7810005766787bd8cf50c994c505e153373ce9dd987de8004d19929786cd02f27031269300d0ea0a12f6c8e7668e9dd8004c905e156640aa72d2440847d3fb55143545f5e55ab3d5bde72bd60602c736d8e5603b5756c2e8202e5412981d2978324cd42dcd74d4da2a7812cd2935d2c56d2f0005725598e1032495cb48ce96a048170116adba184e84502f44db65803c17ce158d5d4002c2bb54444863fc831447d082a740d662d38269d585f55557d5224cd44d4da2cd2949f790005725598297830bd136d911219600f020a9d63575153a103388aed5460bb4ff91093350b34a4d74b0fd89531d09353695f5497d5540015c95,
  0x158d546ad5a2bc8245488093320879349f79001982a53416f986e110d61a6120aa079a972cad57d24b917e105054dd7dd7c9806c5003c9b4d45333cfa0acd6094f96bcd96353a0d9380d53d3793736c9d4ccd35153f5214b539635518155dab56972dcc002a5343f0542b8d41679772d24b91a8121054dda76e09806d10d609b4d4aa078fa0acad57cf96bd7e1053a0d97dd7d3d3785003c580405333c5b358d6910960689d4ccd35153f5214b539635518155dab56972dcc57e38002a4fc150ae2d0943fc92e58dc168104e035164de4ddd14f03665b5a4edaf5f55e3e02b2a81e3ed352b55c2681b5803c2653757db5412e44402f494ea44ce72753334d454fd4852d4e58d543f6254c7422bc8245488093320879315f8e5cb73001982a53417f95121a96e5a7729120bd220c9116d5257215e0f1480e16157147764ac07982a80ab578fb6c17ca9d3cb54934a05a040b007c59aa49d4ccd35154b53963551ab568af209032151522024cc821e4d27de457e3800660a94d0b42cb9404059b485bb54d76253d6c1000b0fadf903598974a8b4e48ff20c9d4ccd35154b5398155dab56857e3800660a94d021e4c10166a916ed52cd654f5b04002c3eb7e40ce2183912753334d4552d4e605576ad5a3fc8315f8e001982a534084b4e498c35a394d8352481a4e4dc25cd616810164de4f0364edaf3e02b3ed352681b26537412e4494ea17811174e34282e435682cb902578f2753334d454fd4852d4e3f6254c74215f8e5cb7343f78001982a5343f8b41839106897358934a05a040b007c59aa457e38002a4b4250b2e4032495c848ce9520381701151dd917ce460aa04302e3edb042d674f2d52c01f168102cd29164d52753334d4552d4e49f7943f7815f8e,
  0x1cc821e8495354b9360580405be890fde057e3800661342d0a5e8d555f35a2901d65dd129d474d8354f2d54e4dc2a79b2bc8209332087a1001984d05be8832495cb48ce96a048170116adba184e84539d69d582901d29d474f2d516810166d225d2a2d3a035d8917ce14002c3fc832a79b40f9c49f7915f8e001984d021e85305739e25ad2254d51601016ed54f5472981d2979f36d6124e392c01f2a79b3f6254c7426078a1447d2cd6535d894002c3fc8340f9c15f8e001984d0212d3a03a114e7460bb531d0800660fc084b4248a5e7f406b5df6c6215303931d75545de378265bb3d376275ade55656a5f0412dac75fd5653d5050d4a23d20001802d0da2515c29f9ee217d5555f5480066021450a5e744869dca6adba488324502f494ea44ce717811174e34282e435682c81f2c5613682637627565d350037515d837d935a03d5952259d172301920b38245272151b6c3406b5df53039545de5bb3d254d55ade5160105f04116ed56a5595fd5653d5050d4a4f54723d206078a2981d444861447d296fd083322d566184e2094852a79b49f7943f7815f8e001984d103e71352681b3e82b265373f5ab412e44cae6495cb6a04869db8443582a81e2b55f5f8415f75f1400f2bc821547f093320879a14cd26584540f0c655d03e5ac3558b4d3996ad5a6055758d5452d4e34d45275335cb7315f8e001982a79b094d7624d9341000b05403cff20c511f4003510214821e6b942cd652d52a4002c2581a3fd8824d2b35397254d51601016f9840c852bc821547f09332087933f6254c74215f8e001982a534e65b94482f6a048445b569dca5783c488325855c495c82b01e520382ad5e51dd95f35a60aa065dd13edb04d8354f2d54e4dc2753334d4552d4e,
  0x17848c065500e4914914d77168bbd6acf50d5a16f79cb2d6d80104959457dd7c6332c5003d03214af208551fc24cc821ea57f5594f5408f480a6ea0d562c53349961159574134e9c06ddc57e3800660b4ea84869dca6adba488324502f494ea44ce717811174e34282e435682c81f2c5613682637627565d350037515d837d935a03d5952259d172301920b38245272151b6c3406b5df53039545de5bb3d2552c5ade5358255f0413658a184e26078a40b9a444861447d3558b14cd265845655d04d3a723d2050d4a53d505fd566a55929ba849f7943f78001982d021ea6f35756c30d762e8204282e2e4d84356837562160102cb5c16cdf425394f8362701b4f5b026d352bc823e82b093323f7120879a5f5554ed4633d432dd402653140f132901d4c7422a79b3558b3e5ac14cd265845655d04d3a743f7815f8e3a77661f7a001982d0a6ea037515d5505d65703b5903d56eca5a52424019235256b3406c5e154039535dc5ab3d5bde7600415fd5653d5050d4a23d202981d297a65f75f1400f5652e14ccf59ecb2481a35ad237d6325d2a2d3a5254d51601016fa21547f09332087a12a79b3177515f8e001984d3a7ac55aaf141524b7500c5dd40016496378a5e9b406c5e16b5255403923019535dc245245ab3d5a2ef5bde743568600412cb5b5f75f354ce143a45fd5653d5023d202981d297a32a79b2bc8209332087a1254d51601016fa201b7715f8e001984d0b4e941f2cd652c5614002c36b9e3fd88575303502525ad235ccf1480f6078a40f9c1547f09332087a1254d53658d4e0354dcdb1601016fa22981d297a32a79b15f8e001984d0b4143a45d90a0b8c2bcd0d5a0dd588b2d6cd53395d5b050d50ba0817d554b7500fd89531d08af20824,
  0x134a1f3e82b4c5b33f71241b115f555505494ed4633d432dd40265312901d43f783a776417b215f8e3e7bd61f7a2a7b7000b429bbf33cd6a4c52e68ff20d03c4c95354580405b37d3e0d93d6c0fa0acfdc48cf50c994c53b518a4074d5ef057e38a9edcf9ef587de8e9dd934eec002d0a6087be6b134eec003e7bd62d34eec00357bc0dd45755417595c0ed640f55bb2967b2cdf58cb4ee969490900648d495acd01b1785500e54d7716acf56fee5595a8b6080bb3645a0417f5594f54143528b95048f4805936ca6075360d4a5e18c5dd457e38a9edd39ec198eb0004d3bb07cb14a0b35a0920690cbbc958e8b950543528973585a0405936d360d569490900648d495acd01b1785500e54d7716acf56fee57f5594f5408f480a6074a5e1806ddc57e38a9edd98eb139ec0004d0b4eeb5f5f04114341605e719cf1663ac0017e5bfb9d1580ed8ff20cab200511f48f480b9505435294f54057e380029cb4087b8ed8abd61116e1a6121a972d24b99ab5698155d635514b538d351572dcd33ebc002a7b7d6450d04678bd98eb000600aaed8a10cbb100195ed49e0cbb100063ed06b0cbb100015ecf854cfaf00105ecb350dfad00032ec5d2663ac00139ec1cf663ac00133ebcd3663ac00055eb8a3663ac00037eb4d9168102e820166bc2dd6a5603b575d551037505d65903d56eca5a52424019235256b3406c5e154039535dc5ab3d5bde7600415fd5653d5050d4a2e54123d202981d297ab5f75f1400f1547f093320879a59ecb40d6637d6325d2a2d3aa14cd265845655d03558b4d3a72a79b15f8e3177500198eb0364f5b04fcdf3e82b168103f712167a64ed4633d43265313e5ac4d3a725d2a37d632d3aa15f8e3a77661f7a00198297abd01ad495b1,
  0x104057e3859fac5bfb400fb8d92ebea0005bfb52c253e9000d7fb2bc56fde25fc12dfe800059fac202e7c92dfe8000bafa81a25fc124fe700094fa56a563e6000b7fa12e563e600093f9c3b56fde577e500158f99d5513e30015df9562373e2000b3f903750fcc507e100144f8c2637fc236fe0000dcf89d6593df00141f8591593df000dbf803d59fc45a7dd00164f7eca37fc2317755a7dd0015bf7924243dc00169f741923fc7237db00090f71256b3da0008df6f406c7d8001acf6960603d7000aff65e1543d6001b1f60415ffd05f7d500180f5c3953fce537d400150f59e55abd30017df55dc5abd30014df533d5bfd20016af4fb95ffd00016ff495929bc6001a9f455629bc60017ff415329bc600161f3d5029bc60014ff394d29bc600149f354a29bc600143f314729bc60013df2d4429bc6000d1f294129bc6000b9f253229bc60009bf212029bc60008ff1c1d2a7b7297c5000a6f18364f5b04fcdf3e82b168103f712167a64ed4633d43265313e7bd15f8e3a77661f7a25fc137fc2000a5f16cb3177537fc200167f11662d3c000103f0d632d3c0000dff092a2d3c000097f041924524235255a2ef6b340435686c5e12cb5b54039256515f5e5535dc40c852bc825ab3d093325bfb9087b85fd5653d5023d2029bbf01b77357bc18fb415f8e000b4f017630af34282e375624375d2cb5c2bc8209332087be5756c2e8202e4d81601016cdf4f836425844f5b0
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 10 68) ((List.range 497).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (10, 68) ∈ E0 ∨ (68, 10) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27891

open PEqualNP.Outside.L_lib_27891

theorem PEqualNP.Outside.L_lib_27891 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 44), (0, 48), (0, 61), (0, 64), (1, 20), (1, 22), (1, 49), (1, 62), (2, 11), (2, 47), (2, 68), (3, 8), (3, 20), (3, 22), (4, 20), (4, 65), (4, 68), (5, 13), (5, 28), (5, 42), (5, 45), (6, 37), (6, 65), (6, 68), (7, 8), (7, 10), (7, 38), (7, 50), (8, 16), (8, 67), (9, 22), (9, 33), (9, 68), (10, 21), (10, 61), (10, 68), (11, 40), (11, 49), (11, 62), (12, 18), (12, 31), (12, 47), (12, 56), (13, 16), (13, 35), (13, 67), (14, 24), (14, 30), (14, 51), (14, 52), (15, 42), (15, 44), (15, 45), (15, 48), (16, 28), (16, 60), (17, 18), (17, 33), (17, 56), (17, 69), (18, 39), (18, 66), (19, 26), (19, 40), (19, 62), (19, 69), (20, 31), (21, 32), (21, 59), (21, 71), (22, 46), (23, 27), (23, 59), (23, 71), (24, 29), (24, 35), (24, 57), (25, 27), (25, 41), (25, 43), (26, 37), (26, 68), (27, 30), (27, 34), (27, 52), (27, 53), (27, 54), (27, 55), (27, 58), (27, 63), (27, 70), (28, 58), (28, 63), (29, 36), (29, 42), (29, 44), (30, 57), (31, 49), (31, 65), (32, 36), (32, 44), (32, 61), (33, 39), (33, 46), (34, 43), (34, 64), (35, 42), (35, 51), (36, 57), (36, 59), (37, 56), (37, 69), (38, 43), (38, 61), (38, 64), (39, 68), (40, 68), (41, 50), (41, 51), (41, 52), (43, 50), (45, 58), (45, 70), (46, 62), (46, 69), (47, 49), (47, 66), (48, 54), (48, 70), (50, 67), (51, 67), (53, 57), (53, 59), (54, 64), (55, 60), (55, 71), (56, 65), (60, 63), (60, 68), (66, 68), (68, 71)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 10 68 edge_ok _ 10 cert cert_ok
