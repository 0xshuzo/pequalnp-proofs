import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28018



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

end PEqualNP.Outside.L_lib_28018

namespace PEqualNP.Outside.L_lib_28018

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

end PEqualNP.Outside.L_lib_28018

namespace PEqualNP.Outside.L_lib_28018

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
  [(0, 4), (0, 25), (0, 31), (0, 67), (1, 17), (1, 42), (1, 56), (1, 60), (2, 24), (2, 51),
   (2, 90), (2, 92), (3, 24), (3, 28), (3, 41), (3, 92), (4, 17), (4, 27), (4, 80), (5, 26),
   (5, 29), (5, 49), (5, 62), (6, 30), (6, 33), (6, 36), (6, 66), (7, 14), (7, 22), (7, 74),
   (7, 75), (8, 42), (8, 56), (8, 64), (8, 67), (9, 12), (9, 63), (9, 83), (9, 85), (10, 13),
   (10, 54), (10, 82), (11, 16), (11, 44), (11, 62), (12, 68), (12, 69), (12, 88), (13, 18), (13, 19),
   (13, 23), (13, 25), (13, 26), (13, 30), (13, 50), (13, 52), (13, 66), (13, 73), (13, 83), (13, 85),
   (14, 33), (14, 65), (14, 68), (15, 34), (15, 55), (15, 60), (15, 77), (16, 42), (16, 60), (16, 77),
   (17, 37), (17, 72), (18, 76), (18, 81), (19, 58), (19, 86), (20, 28), (20, 38), (20, 79), (20, 90),
   (21, 37), (21, 45), (21, 53), (21, 57), (22, 29), (22, 39), (22, 65), (23, 69), (23, 82), (24, 38),
   (24, 43), (25, 44), (26, 54), (27, 31), (27, 37), (27, 45), (28, 43), (28, 51), (29, 35), (29, 75),
   (30, 74), (31, 62), (32, 34), (32, 53), (32, 55), (32, 57), (33, 48), (33, 74), (34, 64), (34, 72),
   (35, 39), (35, 41), (35, 49), (36, 40), (36, 48), (36, 59), (37, 56), (38, 51), (38, 87), (39, 84),
   (39, 91), (40, 47), (40, 52), (40, 66), (41, 46), (41, 51), (41, 84), (41, 90), (42, 44), (43, 79),
   (43, 87), (44, 67), (45, 62), (46, 49), (46, 61), (46, 71), (47, 59), (47, 71), (47, 76), (48, 68),
   (48, 88), (49, 54), (50, 74), (50, 75), (52, 76), (53, 62), (54, 61), (55, 62), (56, 57), (57, 64),
   (58, 73), (58, 84), (58, 91), (59, 78), (59, 88), (60, 72), (61, 78), (61, 82), (62, 75), (62, 77),
   (63, 65), (63, 68), (63, 86), (64, 80), (65, 91), (67, 80), (69, 85), (69, 89), (70, 71), (70, 76),
   (70, 79), (70, 81), (71, 78), (72, 80), (73, 81), (78, 89), (79, 92), (81, 84), (82, 89), (83, 86),
   (86, 91), (87, 90), (87, 92), (88, 89)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]

def cert : List ℕ := [
  0x13c60100000718885d1f03216858a26854f810d8b45d8d3c8580417d908574659a1199d8059f3a1240c84e0392380c4b3b21216a173de153da19395a594e0415e033484d3243a02c3d3d4393ce01000007c05a4996862174899623cc4768e55684e98685b1280e8768613cee0004c6921885cf78a9d63bd640f61ba15678b8005d1f05a1a4854f6162099e607915f61557c3d1f9341813360b3d5f535400622265883d3d43c57e275853e8905d1d8158a67d1e5421d4140022658a0b3d640628435f841634f200188899626017c3d05a84e0385cee488321380e49601134e76704667e4466d1960041158105fe401651762843634f2854f15f4cb12cc8001747c05a4996862226588393cc151e5421dd3e828585803c81e7b57e27826468905d5f8418a64d606411d414002265897c634f23bdd78a9a53ad640f44e03a1ba15678b84d3b4005d1f05a04a854f10e1478554b365700fc42031738dc4136c3f03c00521747c4f00fd718d9738d1ee151d8141f39dddb9ba1c16e19394005d1a4869d67c0ef064915a48f595f2151a211def9d5a19508d18800691f0864e50d13383931829c8135c0131c52e5bf2d92f2b400719c20b4e4605080b4ae07905788ab219dc14414015e19c419238002b1de059068bcdd145e19c5dd78a2e179040b62da090779a0e1660d704e60a1095bceb5b0008a8e877a1025cda70a0e164e80a20d794e7519040b47a059076007d510003a9081fa102b4d74ec70004007ac014e07000400734d644050000008040043450000007d4d542850000006e4d441c500000063cd141050000004ecce40450000004bcad3f850000002dca43ec500000027c983e05000000264653d45000000234623c850000001d41435050000000fc0f,
  0x13fd893f99b399813344a0383c3f04d3b61416a13a121816e1d9584f3ada43be1b9b5d8141d798dac125af3f6178bddb8b1217e5683e0c929c00699fa718883c1746c1f009d000608b58c875798c10cec0a58b930ef72000220f0622273fd1b1681067846164fa676430c4b55f841228185f63f21d6115d16001c6220c86019a624fe139cf971cb7f5aa1211c0c5a99611f7edcd35800699206bcfd0a4ed71cef71624175fc15a298a5ff899623e2273f4007e9c6220f05d1f009d683e0f7864e5694fc0f4cd600415fe43134e78585a6704684e0366e004883249cfb854f94959e3282367d1b33515168105f63f15d1662043164fa635630c4b52281821d5e3b02962e4c3bdc8324a736caa001c6220f05d1f009d6889cfd1057f90d813359c1183c3f19b399a43d84a3c44d3b4005d1f05a17c67a153e4f7864e5694fc0f4cd600415fe43134e78585a6704684e0366e004883249cfb4959e3282367d1b3351516810164fa0c4b5228185f63f21d6115d16620f9854f8324a736caa001c6221747c0275a162898f802c393204a0383b34a0215e0594c4f3ae01000001303c694fc0f5658b5676e612168dc09a17814df6dc0036968851273eda2708e4330230b00932d140bcb1001c632030164fa3de19395a594e0415e033483a02c393204a0384d39d9c1199b801220c925678ca08d9f46ccd4545a3cd278144f3ba1616a133e43d3d4c929e01000005d1f009d6858a26851883e42332d9e3351549032168f349db737826375b95983d5962d48e03324a736caa001747c0275a1628998884cf9689c2390cc08c2c024cb4502f2c4580405b46d9e1199d90c312d57e1048a0617d8fc8758457459883d5813343c02c3b34a0215e0594d9b39839321a43d84a,
  0x17e9c6220f05d1a66c1f04020267846498326764348d9d5f841320fe5f63f001c6221246019a624fe0a4ed71cef71624175fc15a298a5ff89962412273fd894182740000699fa718883c1746c1f05a1003dc4d39e161699c11a1380d9b80122404ca08d9f46ccd456193945a041a5418593e8c941e15420312d48a060875845745800699c6221746c1f00996862506674c83f9220c981911278099b3999e3e44a3c5258117d8fc00718885d1f05a189855082dc2e025c01302d391c3634ba080b9294280202b40dbf68123674b729000699c66c0265a030850c941cfc134e70f4cd67046600fe66e00489013282367d1b3351516810164fa15d160c4b52281821d61001a6718886c0265a189851a532106131bf681c12dcc808c2e024cd454312c85a0405945d8a10d8d3c97d908574659a1199d4142d391c3634ba080b9294280219f3a02b40ccb4044e0392380c4b3b21216a173de153da19395a53f04d4103d3d4b729000699c65d1b07c0265a16289988410090bcb70c4b27004c168106fda015d13320233359f49832496011651a00122329c20b19d414b70b8097004c0b4e470d8d2e8202e4a50a0080ad036fda03202332d01335150c4b21681048e0015d19668461651767e4462843600f4634f25f4cb0e00b854ed674e70ecc90f4f52dca4001a6719b00996858a266204d411b6490323702649cfb36d023d5d16404464caf37cac63cd1001a66c168851220ad037e9ac1251c0c5af3f51f7e121731660f4f60a9656e0f36c800699b05a0f436d027e9ac1251c0c5af3f51f7e121731660f4f60a8f5745656e0f36c990110da3ed932bd260c82a02125678292a18f34400699b0099688512232d010a4ed71cef71624175fc15a298a5ff899623d627,
  0x1339cd3598f34400769ae861688205a60214690c84285a85e8684e2d8705b5903d86e6d59e2b002185a2147650b020292b8272a990110da09993748df6d0f60a8f57393c0d93f845ce139cb7f4f37282b2a51c0c4cc08d217f0cb451b012458041ad98c57465d61419a119d98ad1f7e0dd6e59f3a19d90d660f44e0397e105658b44b3b17d33e121683d34e173dd8f3453b339cd35800769ae861688205a60214690c81310a0384b3b04d39e121699c11a178159f8099b465260c8560412567859450ca08cc9421c1630b8080cd2a4bb2982a020292b9236d4272a990110da09993748df6d0f60a8f57393c0d93f845ce139cb7f4f37291c0c5217f11f7e0dd6e5b0125660f5ad98d658a9d6141d99b61a16e1d9584f3acb72918f3453b339cd35800769ae8602c5a05a851a5424090c4b80bcb17084c160106fda015d130002c169c032508080bb298b96302a021c0130292adbf6802729dc32e0dc098c808c30024df6dccd67ccb4502f2c5260c85804123800574659a1199f3a04e0384b3203802d9d90c3b3317e1057d33c3d34da5958db6e21c16d640f61ba15678b9258104d3b4b7290008602c5a2081698085506155f99e9f733e0a1603a02e079143932df5354008203c5f4cf11da3949a13a60215c4a03a0534c4f32a0100000131a40f4d30304337041361f2151480e1ef8d9478554b821700fd2c0cd737c92b7bd180c11b4103f03c00698d4459fa4a1c6221f05d104094d96acd76c0f04012a0cdb17d92d7c000698d47e928718887c17446d040a4ed71cef71624175fc15a298a5ff899623d6273fd893f99b399813344a0383c3f1258104d3b61416a13a121816e1d9584f3ada43be1b9b5d8141d798dac125af3f6178bddb8b1217e56840000,
  0x113ce812cc8678460e00b676430eccc0004c0f19a5fcc808ccd67ccb451260c8580412380057464004905a3219b428202eca62e58c0a8087010809ca72dca40002c0a05a325090a8f7748f36c992110da099912b8dd2acdf6e8f50d9217e58f344005a4293384e73e1172dfd4f836470314f5ce47dcb734d64ecce001203d43639c4c34d9c1183c33d9b9097c1057f9018a10d9f46d8d4605a429a5426154198191e0a1620950476054794fd620f2079ed5f89e24176274307505000769ae8602c62228581684190a325087058c2e0202eca60a8080a4ae6404464dd209caa3682637db43d82a3d5ce4f0364fe117384e72dfd3cdca47031485fc6c0496b66347df8375b95983d5962a758507650b2dca44ecce734d663cd1001da6ba180b16882180851a41690a16a17816133b1260c84a039258044d39d9c1199b9097c1057f9018a10d9f46d8d4605a4244f3ad236d4da098df6d0f60a8f57393c0d93f845ce139cb7f4f37291c0c5217f1b0125ad98d1f7e0dd6e5660f5658a9d6141d942d3b339cd35800769ae8602c6216860214695091057d33d7f9003d34d8a10da59598d4621c16c5a41a1ba144d3b4008602c621688218085506420c8429c1630b8080bb2982a020292b8272a990110da09993748df6d0f60a8f57393c0d93f845ce139cb7f4f37291c0c5217f11f7e0dd6e5b0125660f5ad98d658a9d6141d942da542615419819045b4618c10e099f18b930b72918f3453b339cd35800769ae8602c6216889d0c1199f8099b465260c8560412567859450ca08d9d39c4c429236d4cd2a42a020292b99011193748272a8da098df6d0f60a8f57393c0d93f845ce139cb7f4f37291c0c5217f1b0125ad98d1f7e0dd6e5660f5658a9d6141d942d3b,
  0x1496299358c10c007e8ee6282c5c9ae7c9884de35769065d03f866755c6367b8547c5110002c5c9ae7c9888a16049566691112401986e7623d68234620002c6b9888a1607c5110e14785549361700fc40031758e0433703f03c00529727cd125858844561895fc15a29725ff718f00a4ed5782d2cc860608b574b407daf7d4ef6a8b3619180c0d60951b7c0d96c52c0cd2b441a5598900661b9d88f5a1f04108d18800351167e8b04a1a6718884105a8550f85cee5a50e1380e48e0012ce667643668c85f8415f4cf0f4d3134ea6884784e84686548611160415824140021a691ae0b228581884466e769068705b0021a6b82c8a160622184450f5f84136db85f4cf5903d0f4d359e2e49604134ed001a40b208621805a21543df35d0f04683052607465ef001167c52b440ab370260a10937db73210a4983216d1848e0063043668c862e40001880b04c0f1243697f43d06586257f0568a5c97fdc63c029625613b55e0b4b32181822d5d2d01f3bdaa2cd8635825365b14b033866756bdf54adef7b854460307ce3876e3546df35d104001a6351167e8b04a1c6221f0410cf0f4ca5f0411380e5fe43134e76710e48e0312cec8485a854cc60415824140a4ce85e2f5a106001ae8602c621da8a160418415f6425fe40668466284367d1b635181690d0002c62169601226710e1199f8099b429260c925430c942429338000b1694899c1690d020272a82b2a4da098cc08cdd6d8cb678df6e829338005a4c84950c428c94245b4618c10d9a3218b9017e1057d33c3d34da595a1c16e1ba15258104d3b4008602c6202882180854cc176259ee27932061618a10e0b91d8d9040062228821810543c57e2758d3f8905d1e01589e7c1dd411d41400228582090500e,
  0x1565644fccf64584108c208987880c76715c0ed59508c5504855014d86141849117aca9251e725ce34c9b54d40007c6b5685e60977548375159650d56318222081730d9a2055800140210c45654269586108d2091854fccf4705c04461485500e54f660d164800799b417982530c55041d29d7d295794482f380274555439551000a83891021540129b3999b76a1e2148d2091e5924d169000799b4339854fd60228183c10021d5b224b42c01f0b8092d58a0c4bb7204d7153e2cd3d5d5f36c5f60017a698d47e8200b1c646df04f40708ca20949d5e0402d01f5de392c5880017a080b27153e6acd8094f0400d761889571757cdb17d800698d47e9c646df02cd3d411c78e9781017728529278b126c005e9a6351167e821284547c6767be368685b5c03f8766e5d6357685075d3c7650b5a50d8553b8653a6751a32d14160105f63f15d16621377cd126bdf55cdf24603016cb252e0846df00c0094b0330b4b94adb07104d358257258a365872d01f62d623bd5f2cd5c0bcb422104001167e8b0351a64a1c641023334a9325090a8080a4ae09caa640443682664dd237db43d82a3cdca3d43647031485fc47df8375b96c0495983d6b6635962a63cd10002c169ae3296875d3c80e1216922436178bc000b05a672145a50d0f5656e169434da4e1238019a4e43d34da595a1c16e1ba15678b9258104d3b4000b05a5f19c862154ec3d5a50d595b83693859e2e496048505a85cee1380e48e0012ce6669390f4d3134ea68847695662401923d687c05484e847be7568654234620002c169f25f19c8653a911801059e1197f320005f19c1303c66939098dd2acdf6dc28425260c8c842923800000b05a490da66d380a4ed71cf171a24175fe15a278a1fd89560,
  0x10001f43836021771ad2e0ed5d8815986d86109520e98530d5530034028332f0fe0b1014a55b66c64048c4088674c0c7664c3645d413d500e4ce091d34994f480d14745e5d8d36a1b6129b38c0634ac5d4896a0f96d4b94d861d18f1b54d40007d0e0d9771ad025596e6092e3850c0b8460350b77c4937cfe0b066049012f4654bc34029d213c332fdd549d5259c600455a5484538dd18f085500e34c9117aca92500007d0e0d9771ad026085c1885e5d80d11ce1124df4302e1981242ddf18d283f82c404bd0d00a0ccbf54967569521952c17d23114e32154038d32445eb2a4940001f438365dc6b409825b52e59c8555d5a0ed440dd5966941650c2088c7665500e54d47c5c044c56485f474d00915d880d369586109854fccf699b2129b78c8614916e0f96d4b800799525a8e26d142539d21998247d5721167510375683b5659a50594576203082231d996184231541540396153f5351f33d1c17011185277504f7452e188121952c17d23001e6548e26d142539d2199825b52e0b90d7810b381000b044035034a84937c00438fe118673815f3b829221003c5c67f8567f5da3e82b3e5ac3b5a93513d3f5d55d5f36c5f60017a7182c7e91646df06993d4f421284005e9c60b1fa4591b7c1a63513d2682401ca207021278a15d1280cd483c12b4409f26000089164b1747c573129b78c9b36996e0f8ce4fd6d48d841085e549833083202835301540e987881578755c0ed5b59d59590855014d86141849117aca9251e725d531c56b1d0e34c9b54d46a04c691ac6d2440007c36025775c027395bd3854f5583a200175561c20d59001523888456d6769586108d2091854fccf699b2129b78c96e0f96d48c5e504d1648c450983878007996a6d14053084,
  0x13fcbc0c80a0d4c36104261e2055e1d00036021824015d6403a54cbf55c730c80a030030d4bd02c6f4002c3fddf4282e434e11180d40d2a124df198121952f18d2b7484f5a83e755275bd24180111751c3382434da5618426161f5561c5683b5658b57590345a76d176114e3536187463c5b58f000a87990e0d8085dce06c9821798b1c80a00d540e80d1d9576f56e0f8e409d6b488e35405c0448205c614848555d500e5440dd4f66143654c462d5386c81561418494d860002a10e021773816c178d05658b0b90b77d0d384fe0b046035034a84937c66048654bc634add213d6a0f9d549d6f49060045011bc5d4700a00cce0900d1ccd364d5662cc60884538dd18f0c3668002a10e021775b05e341593118b088c5660c36454e0e4ce09151484d3478600445d4896a0f96f1d80c00c0b1c9540e9532fc320283530d841098788157874c7670000d808531825b05e3415d6421c5683b5503a5658b54cbf55c730c80a030030d4bd02c6f4002c3fddf4282e434e11180d40d2a124df198121952f7484f755271801118d2b175225a83e575765be32315416d84a114e3536187463c5b58f000a87990e0d8085ddb26085e6d176034473844937d0c0b8660490b77c634a0fe0b1012f434028332fd520e9558715a0ed5962d5d5d9571cd031c0c55040c00db58c4654b05f48c0b1d44538d4d860002a1e643836021776096d63dbc389405503a2114254e1b445eb50612000a85dcc45595962d3f33d91610423082261e2031d9c001e6609b43115d5d8243451d34da8178116d84a185276ce30175227504f5a83e74d2f5b52c1901219cdf1200d11ce14302e42ddf18d283f82c404bd0d00a33da30ccc26092e5bc7655c7340c70030036d53502c6c114e37463c,
  0x12a036021125094e5b1825512e044614845f475500e4d00914d65ccf644c2088c7659440dd415548005c855f05d62ce16ed520e9574b8d3695861098587cc566c83564001b0a8021125094e5b1825515b4b81d2957c29d7a4402f388274555439551000a8448e02157c04c694d06b1b1b21280a00db78c80d1d9b569d6e0f8d00916b488cf470001b0085b0d21758b0f96b4896f8c85c045b612861485b569c5f475500e4d00914d65ccf644c2088c7659440dd415548005c85551140bd115f0a4074a75e8e209db34d0e14c46804c6b1b00a00ce56f40d1cc001b0a8021125094e5b082310d255d2e0b90b77d0d384fe0b046035034a84937c66048654bdd213dd549c60044634ac5d4896a0f96d1c05f474d00916f8c8d36a1b6129b599d012f5e414834029e3920cf68c333098262db34d0e14c46804c6b4b9d18f04538c6d244a9251e725c0007d0e0d8085dd2c034473844937d0c0b8660490b77c634a0fe0b1031c00c00c654b00b1d40043808111005b470090d3694cf64586108c20898587cc566d5a0ed5d72d596e9556cc674c0c7665d413d500e5d34994f480d14745e62d6d63d418494d861d18f0002a1e64383602177381b26098b028332fc352f5520e90064157874000d80860954575cb05c835408555ce209d440dce56f543655560e8c40895386cc36688156000500e031954565ba048654a4634ad000b16a0f8ff2f16f1d9031c0320280c00c353000b1c8000d8085b066555b30b0ff2f1031c0320280c00c353000b1c9540e9576f4e409ce35408205d5386c81561580ed5d6408555d440dd014a55b66d4365464048c4088634acc36456a0f8ce0916f8c8d36a0000d808500e06096c340c6199b76500302c72034705503a4082c54cbf,
  0x141de31f54a7797c87ddc4d5d6054893e02b3edda7f0567fe747b0537a6607765d6993d3f5d57ac010017a7182c4591b7c1fa4f5c2838593a0288468039d6a8885c2481a8847e25478040048368103c808a85e3adc004c7c8bc8e25c854e035060054dd8305c872b077001348787c051068b0771f012011380d4111f9376fe20170e80a223538eb5207e0587b50ce75a80f1dcaa07892068af604975bd080b50565c9562c00051348787c41a2c2b0770a0e96fce7519360d47a059396107f514eb5b0ae07896068ab5fc935b4004d07c2b09441597172219fe2353a0e1647e05a0da047b50e2a178aa07a2f23a1179caf604180150856417210000521e1f22c2b09562c1a24d6d25c854102d0600541d8005c872b01e2bd972558b39d462ad431e8161f57c8be71425e41fd4b7805105489001dc3e5de5f05c8867f88c7f8385904804845c38368103c803a8288a85e3a5bf0447b8b48d4d835058054e58406488054894d5d687ddc000f98b8e62bd970d5397013760cea0a0ac564e95ac1522535758003e5083989562c77038042481a0448125cda8b05e8ad7c255598468004c7f8885c8854d3a5472b544054894d5d687ddc000f9779088b87d5f01e2ad7f2bd844102d4e03541de64dc7b83859040048368103c8000134420ac04a108ad7c078ab5fcaf221040b418015075b81721000051082b0955645278e487964f609526584556d67664c7215400d970445eb54c712a49479c9738d321a8131b4911a46b001940245e07d77250030347602c6c5b83e1a8135ae301a5340006c0216c6cd552f0fe38032028666cc353000043836020465b1553815020817388272157c385311a0131ac6c02803395bd034735583a54e1b205585603b56d2e575cb0006c,
  0x108d9d468cb45058040c94245b2c8300242f2d0880608b580f00a4ef722261762592d7d8fc875845745988420292b99011193748df6d0f60a9657dcf37291c0c4f50d9217fdd99911f7edce139ae125cb969ad95ced712298a5620f161889ba12dbd9adec14de99c95f8918f345cd359b9351eb004000b1b07eda765ccf0f4ca5f041139465fe436704667e0266d0a498324959e328233250816cb20c0097058c0bd0e2e020334a92eca60a80848db509caa36826375b95983d5a4cc8547f60415824148a6295883c57e24586226e84b6f66b7b0537a6722dca46e4d47ac010002c7edd8590de0a1884219e32823490323250849e0216d1b678466754613cca0f0cf66e425f0415fd0e704b70002c8218860214488cc0bd0e16a17816133b1260c84a039258044d39c00851221399d5183249e024959e678463282366d19325081581016d18630436764362e40164b1704b70002c621223302f5fd0e33c3d3297c1044e0397f90c4d39d9c4392380c4b3b21216a178bc000b20862180851693305076e2c75e6c5a03d860cc59e2e0002c821d859028621808547f1f012011380d40f1f5356fa1e170e60a223538eb5207e0587b1fce95ac111e13775e21774003ec7c2547c1e80e011340d4131fd3970222170ea0a21f530e75193775e21774111e0e95ac003ec951ec7f79d080b6101650778e0f709de144e80a1dd9bce75aa2a1789206a2d204951e0100120d9f80f1f61e170131f223539e152ceb521380d47e05935609055fc7b50e217747d5662f238af2209721418014172293775c003ec142ad8ba0a2c17a0e1662b2021179c0e01108564111e09406a0d704935a8e60a0eb700131f1380d535608aa078e951cad510004d814258ae8b87d564778b670,
  0x12a42a021236d4272a8da098dd6e5660f569330df6d2151fcf60a9657dcf37291c0c5d99911f7ecf50d8000b12062208600286bc7f01c2126c25280b007d2c0ccb55752b6c0b36188a060d609489588d56a4875798a10cec0a58d934f17240008928360ee6222936a83840da8b85e77de38ac804182d038044256f04c792581a24d6a398283a5bf0447b3ad484d8351f8164d5824157f1ed430007c251388b0ab2008b3f02b060053ec7c05c841f4dd000f805095210354d5be4dc7b39828040043ad6c04c792581a24d3d425812b81e2acdd8367e03c7d8b48d254848785c0580588dde4e5d80648b3f02b3ec858854d77d4a3a5472b544000f80507d3745983de6845c34182d3a8284156d39d6a000e88310824d3d799060b60e165097921170de0144ea0a1dd9bce75aa2a1789206a2f208971e412010111ed360d535609055fc003a1de4e0948b00e830ab3745e8b4818be71040047805103c7a775494d0351e8164e5841fd452b81e2b48e4256f3ad6c04c792581a2547c1f4888ac8c2ac8624c830508577e5e6a04869d976ae62885dd4ddd705c8a7b0533e82b7a6723e5d97e93d7c5736c5f65d5f34b5f03f5d54683008ca271e3a7ac010017a5e5180b11635c5c88e8087d4c840d71e8161fd4b78051775e24102d41d80002207787c3a9082b48e1660fa0a0d7962c179040b62f375075b89406a1170c975b0ea0a0e76f9340d53961109604ae078e951cad5100005936778922aa2a1f4889fa0c1661e1720fa0a2353a2c1787e05a2b9bc7b525dc1461179de1791080b5055b492068951f107600ac078ab62c7d5662f238af2209721418014172293775e21774003edde050859b2184edd614214435db8b1680f5676e4dc098db2a8260202b2a4cc,
  0x121d6115d1676e65620cc6c0496bd088a6295883c586226e84b6f66b7b0537a67257e243b5c47e8567f506365ae7fddb6e4d47ac01000220b1285c1ac3f52050d0e36ca96751a32d141601016cb20c0090bcb42201822d603c0293bdc88985d8964b5f63f21d6115d16621080a4ae6404464dd237db43d82a595f73cdca470317666447dfb3d4363b5c48a6295883c586226e84b6f66b7b0537a67257e2463cd16e4d47ac010002c481fb6bd08121a7969a9961ca139ae125cf7fdb17f1cd358006b1aa48509436154ed684f2199b1d6141d98d1720fd7585ddb9954a4f5b0125af438db2a59d468cb450580405b2c8300242f2d0880608b580f00a4ed6a4d4094d750d7d8fc875845745988418f50d8ef714000882c4a1706b0d87f520418a9330230a808325090a4ae6404464dd23d82a3cdb209caa63cd10002c3d05a328db2a4a9330230a808325090a4ae6404464dd23d82a3cdb209caa3690e6b93d6751a32d141601016cb20c0090bcb42201822d5d2d01f2c49b0800752e08094a04b0334adb02cd863d43663cd1000220b1286b120158865f0d750c5075d3c7650b5a50d8553b8653d76e656c0490002c6b17c5285a3299c6b93d8d172449d8141f24e9d79b0000b17c5285a671da8653d9b2184edd614214435db8b1680f5676e4dc098df6d0f60a9657dcf37291c0c5d99911f7ecf50d8000b1205f05a670da6bd0e748f60a992110f3729912b91c0c4281fd1f7edae331810560905229368ef71561894f50d98f344000882c4a1706b0d87f520621060fd758e1738d1f2151d8141ef9d5d79b218419db995f1445b0124000b1706b160622286b8cc33c3d3297c1044e5197f90d9c1199f8099b429260c925678ca08cc94245b2c8300242f438cd,
  0x169e5a7284e73dff734d6001c65c1d8485fa3c1626217c674f00c92380d276de12168de53a173dd660f6199b1658a9697e4004844c491a4850cb75d6a41c2729d697e5b17f1a7969ca139cf7fdcd35800719210c214325598ddf03e5720fd758d5da141d78a9640f5678b8005c1d85a17c67a1552d4e3282337db73359f4983248e038485a8562e85cf75983d8666c5962a7585076e355d03f5ce16520f032513158105a5f91651a49601694fc0f4cd600415fe43134e70017076121589885f19d168f03c1f03e5758d5da142143edd78a8db6e1640f567538ca08cdf6dccd67d2652d697e5258059f911a53f03d3344d39e279318a10d8d905801057f90cc944c56040594680076121589885f19d169483c10148db509caa368268562e375b95a5f96c5fc69e5a7284e73dff734d600121378cb59d4e16a158ba173dd660f6199b1658a9d6141db8d5743ce1380d220c80076168589881312469226169484994b3c1f03cc005a1626222616948499743cd0d8553b5a13c8666c75850766345c83f5d6175293d6751a32d141601016cb20c0090bcb42201822d603c0293bdc88985d8964b5f63f21d6115d16620cc8a6295883c57e243b5c4586227e8566e84b7fe746f66b7b0537a6606984876e656ae596c0496e4d47ac010002c5c1ac7f1a86b93c9d1ec14dfe159e9981fb421a63f5eb004000b1fc481af42079048042581a03c7a24d6d4d0774102d41de3778517865f6a909481430447e8805c87d4c775491e816425811fd452b81e2ac808b48d2b4870580588dde4e5d80648b000220b1285c1ac0507c250fd51d0d8553b5a13c8666c75850766345c83f5d6175293d6751a32d141601016cb20c0090bcb42201822d603c0293bdc88985d8964b5f63f,
  0x177e5e6a13c6bd08885dd7f5da4ddd705c8a3e82b3f543000220b0f84a1706b0922aa2a4818b3de19395a53f04d39c3d3359c119803f99b801220c9278161616a1360925678ca08d9f46ccd4545a040892d0592c4c95642e024314e2153c08758457459883a163898f1719fe159fb9c9e814ded989aa425697e520421d9991ae4f1a9979de215fd768d76b4fa0acfd51c952107d37423289c78e9eb004005e42c3e1285c1ac0516a094d961cd56a4b407cec0a4b1620ef57cb3571c413488061c92ec8b2d400718d63c0860c53861cb407cd8094b1620d56a5c4134ec0a5c92ecef57cb357030024883f82f2c59b4e058040db6e1819105b46d640f59e52d678b925810574597d8fc007182c5c0d6761683c189854f008cc9564cd688312e1c2414cb6099c1199f3a04e0392380c4b3b21216a173de1939615405a53f04d3243a02d9b9083932d7c3c03d3d6275a9697e4007182c5c0d6761217e8f0589883a1b7498323794e4959e48e035983d5962d5a5f90012184ccb6083f5d6355ce37768507c0e575e6c00170761a4864e508cc944ccd68856041c2414594699c1199f3a04e0392380c4b3b0000b19a1305a32a135fe377c0f65c83f5d6357685075e2a5903d59e2e001707616869215404fb36caa49832099014959e3282332559335150c4b21681048e0015d19165178554b668466284367e44634f2600f4674f05a5f96c5fc69e5a7284e73dff734d6001c65c1d8485fa3c162622265f0f0620b007dc4134b561dc92ecd809430024d56a4b35702f2d0ec0a4883fcef720007182c358f0622275aa377c1005c83f5d6357685075d6a32823325598554b335150c4b2168f02256262843694fc67e44636410f4cd600415fe4349601134e75a5f96c5fc,
  0x1764f80acfd755d98d1720fd757ccb7290007182d5c0fa46df0481073de19395a53f03d335801057f90c4d39c005c1d85f217674f13999a2084a3c5258121441c2729cc83e800718305d1b07c1a65a0593c1603c10022818001c6219746c1f07e9a6220d70c927809236759e118c83e99d46800718304919a164820a4ed6a4f1580d40948a060d761889570b207cb11ecd96b8fc0ad297b8f974cef714fb76800088862d1fd45c7d0cd2b6c12d280d60942401cd56142126c0008928360b11ec778b67041de31f54a7797c7765d698fd87ddc4d5d6054896b8493e02b6c5f63f5d5000fa481ac46c783de19395a53f04d39c3d3359c119803f99b801220c9278161616a1360925678ca08d9f46ccd4545a040892d0593e8c95642e024314e2153c08758457459883a163898f1719fe159fd768d76b4fa0acfd0a1fb9c9e814dd9991ed989e197dae125aa425b17f1697e52062e2b230ab2189320c145a9ad7d1717c5297b8f974d1635c23289c78e9eb004005e9794602c165c2838593a0288367e39dbe3ad6c8785c4d0352581a8847e4dc7b254780400403c7d8468304c828b85e8b67041de3778517754488dde4e5d824c832ac868ac8c00015780fd0a02d415e542581830592b81e83e7f2b5838805c4d83587c7d4d47a000aa4e22241a1003c7d5ace80a094068e76f8975bd340d5080b53760d07600ac078eb520af5147e0587d511057887b5249320cab219397622377800054fd775442062c178100122fa0c131e6101649606a0f798955b9060b60d9f80f1f5096061e170ae07a21534ad5109320cab21a2b23000056224107d5105e8b4818be71040047805103c7a775494d0351e8164e5841fd452b81e2b48e4256f3ad6c04c792581a2547c1f488,
  0x1674f149cfb8585a8554b5f63f6204362d62220d77ee727a0537b6626a8486a65e7783567d1b635181681084e2d36d02164f05903d5a62c59df8768504783175e6369e57475fa6b0496bd4d35dad766343e9075c83f7c5736c5f65d5f34b5f04683008ca215cb021cb30c4b8335a22d58a7204d714b90a4a52e0202ed8d708e471e3a7f47d3d4367ac012dca4001794602d5c1204585e17a2d2062f9c410011e01440f1e9dd525340d47a059396107f514ae078ad239095bceb5b0131e496068951f07d2222b230ab2189320c14214172293775e21774003edde0d5b95983d370265a62f36db58585a48946855488765684cec690d31280e134e713cca670460f0cf66e4267d1b5f041168105fe401651762843604156264b8905d89dc83b829635633c5602281822544824148a6295883c57e243b5c4586227e8566e84b37db47fe746f66b3d82a7b053595f73cdca7a66047031698fd47dfb3d4366e4d47ac0100056218b47f120760d66bd4d141d79b1db8b21816d680f61ba15678b800761648721552025365ab355853c0292c01f3bd5f2cd5c000b4358ec225448019a119220c99d3c5278161616a1360925678ca08cc95661552d7d8fd8810d9f46d8d4605a0418b588593c08835da7969ca139cf7fd697e52041dd98d1fb765720fdf15ccf80adb17d9757cd2d7c0fd7551a0c1171f4fb76823288572c0872cc312e0cd689c2390b5629c8135c52e5c78e9cd358005e5180b5707f47d08cc929ccb67826021240c82b40d238019a1199d3c616169273ee1552d7d8fd8810d9f46d8d4605a040593c18b5888835e138b4db409640f5698b1677e1da1411e0c5d798da795d1d7e9ac1e0f50d8572c0872cc312e0cd68829294b8080bb635c2391b17d9fb,
  0x120deb005b93508d18800218b45c1fc481ac158d66a07c0a8f3728f76d11c0c4de0991f7e0dd6e5660f5698be1616a1380cdb6d5225184f3299c1183c33d9b9099f46d7c1045a0417f9005945d8a10d810558992e2417627720ee0a58d58cf1582090508a062298a489511620f15f890ed71161889fa159ba12dff9d1bd9adec14d658a9e9981d6141a6121db995ab965b0125af534f50d9b9351eb00400158862d1fc481ac359a8851d82147c7c5688605b238198765624566690d30f0cf5f0415fe4062843604156264b8905d89dc83b829635633c56082414228188a629225445883c57e243b5c4586227e8566e84b7fe746f66b7b0537a660698486ae596c0496be647608386e85134ed234626e4d47ac0100056218b45c1fc481ac359a8854839017e1058a10d810558992e2417627720ee0a57d33d8d58cf1582090508a062298a489511620f15f890ed711618883d34dfa159ba12da5959ff9d1bd9ae1c521ec14d658a9e9981d6141a6121db995ab965b0125af5344d3b5b9351eb00400158862d1fc481ac359a8855d820c2a3cdca3ddb4470313782647df8375b95983d5962a7585076e6536db55a62f6c049489468585a6bd4d856857666d8685b8647c7c5682381984cec87656245661280e690d3134e713cca670460f0cf66e4267d1b5f041168105fe401651762843604156264b8905d824148a6295883c89dc8586223b8296e84b635633c5606f66b228187b05335d862255c7a67257e243b5c42c81f7e8562c47b7fddb365ae3d436234626e4d47ac0100022158862d1707f1204a1ac3f481995b0125da141af535d98d1720fd758e1f2151ef9d5d79b000158862d1707f1206b0d67c2191f023324a732d9e09808490320ad0348e0066846,
  0x16be645ce347608358e267f8567ee727a0537b6626a8486a65e778353e87c69e5a7284e73dff6c5fc4805e7f47d15cb021cb30c4b8335a2708e471e3a7ac01734d6001794602d5c05e3de19395a53f03d3d6279318a10d898fd7c3c44d39d9c1199b801220c927816161699f46d8d46213609256785a040ca08c593e8c95661520c572c0312e0cd689c2391697e5b17f1a7969ca139cf7fdcd358007182d5c1217e962760838fd7c52d8810d9f46d8d4618b5885a0408835c59209758d5f15a19b399da1408e0644a039d78a8915984f3ad640f5a4405678b9258104d3b4572c0872cc312e1c23908d188007182d5c1686c1a67e9d8854838019a119220c99d3c5278161616a1360925678ca08cc95661552d7d8fd8810d9f46d8d4618b5885a041d98d08835c593c1fb765720fdf15ccf80ad757cd2d7c0fd7551a0c1177d1ac1f023289c78e9697e5b17f1a7969ca139cf7fdcd358005e518158860c0cc5c1fc484fa1f2006684648832674f149e058585a84d824959e32823325598554b5f63f6204367d1b635181681062d62164f0221007c5735d5f34b5f04683045dd33e02b3f5db3c5c67f8567ee727a053766647b6626b8496a90908ca271e3a5a5f96c5fc69e5a7284e73dff7ac01734d600179460560c0cc5c1fc484fa6b07c1f1a9979de0d4d76b4fa0acfd205ad7d1297b8f974d1617823288572c0872ccb5629c8135c52e5c78e9fd1f4005e5180b5704805e1f1f15a21816c8e0661d95891599a434c4d39d9c1183c33d9b9099f46d7c1045a0417f9005945d8a10d810558992e2417627720ee0a58d58cf1582090508a062298a489511620f15f890ed71161889fa159ba12dff9d1bd9adec14de9981a6121ab965b01261b9b5af991d821615,
  0x17f486975dc5f1a6285df979fb7651774cd56b1a84f0f80adfd418fd50cfb751af7d4d96c42001c252812c0cd291794b85d740fd737c92b7bd1816423288005e9790b1205c1ac20c1c2857428c9a520380900751e060849e27c980002252929178486a65e6ae62778357b0533e82b7a6723e5d97e8d722562628436263f5f08567d1b6351816810164f069e5a7284e73dff5a5f94808368d652381987677245697c8547c5736c5f65d5f34b5f03f5d5468307be3675e3345df15c05e0a4a52e0202d58a335a22ed8d0c4b87204d708e4714b921cb315cb00b05908ca271e3a7ac01734d6234622dca40017a5e5181660066846488326747c49e0513cee8585a84d824959e3282332559854f95a5f9001c60c0cc5d1f0689216797c2147c5f63f670466204367d1b63518168101648266ce61280e49604134ed8505a84e8413ceb8605b690ef86e6d7605085e2f76e2c5a07d62d62220d77ee727a0537b66259df86a8484783169e57475fa6b0496bc856a65e778357f5da35dad3e8833d4365d5f36c5f67ac01001c6158860c0cc2d0287591b7c21c6892020d4d7666400056218b4480d67f1af2147c5f63f670466204367d1b63518168101648266ce61280e49604134ed8505a84e8413ceb8605b690ef86e6d7605085e2f76e2c5a07d62d6259df8220d74783169e57475fa7edd96b0783e02b3f5d55d5f36c5f63d436001c6158860c0cc0a1d646df0871a2480fa20c23324a732d9e09808490320ad0348e00668466747c13cee8585a49cfb854f95f63f6204367d1b6351884e2d168105903d36d02164f0001c615830330285d1b07c1a23d1a65998a5a07d3f1a411c3d335a13a5801044a0397f90c4d39c006897c1399d1f03045df446df36b0495d03f,
  0x17bd18165177c5d78cd894599b465fd28601000005e9790b17115e1a5d12c32a4460041678465f4cb674e70e00b130fc0f4f558e267f8567ecbb5fe406284389cff635633c5606251666d190ecd2808578165380400000fa15dfc351a52208b32825365ae35daa3f02b3b8293e5d93b5c4000fa350f07ecbb6c4d82192c0cd29179f38e14b85d74284232892b7bd737c9af7d51816589458005e9790b17115e1a7f4a1911801059e1197d32d9d39c3802c4c3f03d3d5638a6281757f9022571d8a10e273fcec0a58d58cf15808a0608926887238b52742401cd56bc212783b349280ce0215d2d8220594d4a449a43bdf2151f122023289c78e92b7bd737c9af7d518165177c5d78cdef8d9894599b464ef71601000005e9790b17115e1a7f5742844d724bb7153e0c0092cd5c0bcb40017a7182c0808926825365ab35d863c0292c81f3b55e2c55b000ee350b421c8e17928219f33714b820d96c4420312c5cc4136c3f03c00089726b82c459887f5747c48812dbb889bd9ad600f1ec14d638a5e99c95f89228175fa22227721fd714ee0a4ed6a4d4094d7618b207cf1580b55748a060892d02e024312c85a2322592d7d8fc875845745988229d8141d798da795d177d1ac20cb11ec2001cd96c4252812c0cd29179f38e1db8d54b85d740fc23288fb7512b7bd737c918165b9351eb004005e9790b1205c0834356842e154ee194e99d46858040000b1f2764565f05a232295883c8a125586226e84b6f66b7b0537a67257e247e8887f4863edd45cdf26bdf5365b108007094a04b0334adef4605908ca26e4d47ac010017a5e42c7c928459a66208a0acf96b0fd76cd4285fe158005e8fa08516699fc7e8884962936961894ef71400089726b82c7c92836188,
  0x10b8093c5600c4b52281884e8468d6521c8e8605b238192d49d13ceb87677245692249a09007690ef7c854355af0849e7c5734a03308ca271e3a3edd44adef45df17be3615ca186cd759ce575e335c0836bdf5460597d4d5234620017a5e42c480ee5d12c154202e4a52ed8d0a0087084c0acac6fda0378263202336db8375b632d9e09cf85903d490325a62f49e0548e008585a66846854ed674e72dca4001c6599747c088848f07e9c03319e134f84699c4e8580405b2c8300242f2d0880608b3b17d8fc8758588228b126d29179f34482001d4b820d96c4252812c3a5a795e1816dac1261d9b9b199423289737c9af7d518165177c4572861b35c005e9790b1713b97476cf0094d56a4d7618ec0a4b207cf1580b5574003b8d82c08b3b08e218ca2d49d2249a09007355af0849e7c5734a03308ca271e3a3edd44adef69e576b0496bdf5460590017a5e42c458ee5d1b04b0e9125b1995ad7e9da1411c0c5d98ad1f7e0006b92075967394bb7e9003c5ab3602535daa3b88e218ca2d49d2249a09007355af0849e4a03369e574b6086b049529126c6655d6357c854768507c6767666d08ca271e3a3edd44adef5cdf26bdf54605975e337be360017a5e42c5c61b35cbb3c5607e8d722818001c63e9f05d1b0698d422086328ca5d6174b608528db7f4a145df1625160017a5e42c5c457868a18a5620f2284955f89161889fa159ba12dff9d1bd9adec14de9981a622929179f344823289737c9af7d518165b9351eb004005e9790b116621fc528db911803d19e1197d32d9d39c3802c4c3f03d3d563899fe159fb2ecf16acd809627720d76a8ee238860608b3283b34a0215cb52760594c892682401da43bcd56bc21279f15cd280cc23289c78e8fb7512b,
  0x10c4b23bc55365b11688c8964b5f63f21d614b03376050620db4a45e7ce3876e3552e175d0007f45815ca186cd775e3345df15c08308ca23edd44adef460590017a5e42c48000024312c82f2d05a23088061d81408b3b1db3c0ef1562592d7d8fc87584b126d8836df34482001d4b820d96c4252812c00023288fb751737c918165177c5d78cc572861b35d7020dfd160005e9790b1205d00012dbd9adbb889ec14d600f1e99c95f891fa159ff76cfc0ad638a4f96b228174d409627720d76a9b9351eb004003e9fc362243bc550384b3984d3e19a1199f46ccd4545a041c12dc592c42e0259d1f0314e17d8fc875858800163899fe159fb2ee13a11a359549360f16ae1816c8e06440030d80944f3ae1d9dc915a44336627720d76a88957da43bdf21514a178d56bcee155f15cd280cc23289c78e8fb7512b7bd177c5ef8d8572861b35d67395d78cd7020daf7d518165fd1608d1883f03c005e9790b1205d12c000b7700f80b809335150c4b2168f367e445a62f49e05600f48585a5f4cb854ed0e00b130fc0f4f50ecd2808578165380400001c60b1665d1f069488898f0522127e96262000024312c82f2d05a230880608b3b17d8fc87584b11ed88218d96c52c0cdd814129179f38e1db8d54b85d74160ef714232892b7bd737c9af7d518165d78cc572861b35d7020c005e9790b1207f458024312c82f2d05a230880617d8fc875848b3b188218b126d29179f34482001d4b820d96c4252812c155d8141db3c023289737c9af7d518165d78cc572861b35d7020cef714005e9790b1207f5741627d8a05d8285889cff81e45624fe5f07c4960182679670467d85566ce67e4d0604cd1280e0f0fc134f867d1b3351516810895c7704b7164b17ecbb3b029,
  0x185604375b637cac490320a80848d9d09ca7320fa1601049e0216d1b678586747c5f63f6205384e8413ceb8605b690ef86e6d7605059ce576e65485fc6c04e895c77ecbb3b029635633c56022818001c63e9ae158860c0cc0a1c05d1d67c0d4871a23b88814ce61280e66846134f8001c6331c05d1f0220f07e96613a126719e160778b67041de31f54a054894d5d687ddc000f977c573e04c3f19f46c3d3d45a041638a45945e281758a10e273fc0071856331c05d1f0220f0631fa89166696126205395da6329ac12400718fa6b8865d1f0350886c04e155fd714ee3b08a060892d02e024312c85a230b11ee2592d7d8fc8758457458d96c5882292c0cdd814129179f38e1db8d54b85d74139d798da795d177d1ac125b17f12000023288fb7512b7bdaf7d518164005e9790b000024312c82f2d05a23088061d81408b3b1db3c0ef1562592d7d8fc87584b126d8836df34482001d4b820d96c4252812c14dfd138572861b35d700fc23288fb751737c9177d1d798dac125b17f120001af7d518164005e9790b174139007ecbb3c5ab3602535daa2255f355af3b8e97c5734a03308ca271e3a3edd44adef45df469e576b0496c5fc480006bdf5460590017a5e42c5d12c14c090c4b20bcb41688c220185f63f21d6122cec620862c49b4a45e7cd120800752e08365b1094a0760504b0e976cf03bdc508ca245df475e636b0496c5fc480006bdf515ca186cd75c03f5cdf2460590017a5e42c5d1fd138537ac01001ec7a001139cd35800739ca12c4b6e4d4001bc6e8441118f34400649900d0344bcad001324c020080b7290002e8b80701c27c98000a22801b06c99194002709a0641923462000902380f0303f03c0010840030b4220180b80922cec2c47b,
  0x18a6295883c586226e84467d1b6f66b6ae62168107b0015fe40165177a672628437e8566264b57e277fddb890553f02b7f5c53e5ac3b8ec63563350252281835d862255c2c81f2c47b365b14b0334a45e7ce3876e3552e175d04e001c63e92a5c9ae158860c0cc2d0220a1c0138e7130d3670460f0cf66e425f04160415824148a6295883c586226e84467d1b6f66b168107b0015fe40165177a672628437e8566264b57e277fddb890553f02b7f5c53e5ac3b8ec635636956635025228182400f35d862255c23d682c81f7c0542c49b7cd120800752e08365b1094a04b04e7be3675e3345df15c03f00022718fa4a9726b85621830330b40a1c05d04e3d5898fc3c3f17c1f04d3e19c16213a104f3ae1816da43bd6389a1b9b5fe159d814167395fb2edfd715db995217f0f15819f46cee14db01388a0605a04227930895885945d8a189a35948e03e1d9dc915a5f2150d56bdf15cd280cc00089c63e92a6b856218303302870174459d67b92c138080acac09ca7378263202336db8375b632d9e5903d490325a62f49e058585a854ed1300e48e0012ce6668466747c84e8413ceb8605b690ef86e6d7605076c6259ce53d436484855f63f6204367d1b635181681016465001ae15830330285d1d67c21c719a26286256520396158b966194c83e800719ae15830330285d1d67c21c6898a16465098db6e0dd6d9640f5240c9698bd278161616a1519613a104f3ae1816da43be1b9b5d8141db18923674df2b0f5745900d1932bc2a0202729cc83e800719ae15830330285d1d67c21c6898a16566194e6668821280e49604134ed001c60c05913a15196576b0496987d6c6655a62c001c66b8560c0cc0a1747c1a2628f4599db1883d5a62f595b88585a36826,
  0x178e480ccc2001947983460c810e54f66151484c408860044c36445d470005305e318cf1f40a0d4c60ccbc658453f82c665ea40de14046f4392c028030dcc103473001945dc0807d571f21c5683b5503a5654255dbd2155100140548c4570e51ec2f4557e44d532a01d20817295792054f215573804e5103756d9b50d953102231d995403953d201781130d911751c33865395331b0137949629c931ac900700607c596de32185245b83e5b4585ac7454c711a46b06c5f65468445eb5061253618000035dc091602f4557e44d532a01d208172155a295792054f5703b3802756e1c38dbc5503a55cc10d80a0d4c65661e0ccc265845608426665061e4a7985278c6261453445eb001945dd526d8a6790e433865090d169cd3695b412986109b399983920006d8ce611e31885278e667964f6c84a658456d535664c71a8130d97079c971b4911a46b001945dc096d81f1642f44d534557e208172a01d2155a295792054f5703b3802756e1c38dbc5503a55cc10d80a5661e0ccc260842614530d4c6658456665061e4a7985278e6633da66c84a6dd36395331b0137949629c931ac900700607c946d63117d2306c5f65468445eb1a46b54c71000035dc095b458088c3668c5655580ed420dd5d5694555c8405c8354d120bd155f8a8074a55e48153ce0138c764cd20915b87cd1691117ad41848005dd52298e43398514c3b5761d565ba5583a555bc3882700140548e4568c63804e139c163029294b8070b5628cd688bb634312e1c8135c2391c52e4872cc572c02c001af7d5737c92b7bcfb75118165c78e823288005e97900081485096b663758507666d8685b866755c6367b8547c5682380f8765624566690d3134e7670460f0cf66e425f0416041582414,
  0x10440a00db78c8614900d1d80065177020a67905e5496f2284f74d2f75527190121801119d2a18d2b175224082c5a83e3fcbc5b4754046f0c80a028030dcc1034735583a554853947b3148300140531d00206a179520d15c609e65b88304c694c46d1b4e009c0c00ce36f00b1c8000206a3915521411175221851e5a83e348245b631345a76d04a6de68798826cd341a0135bc761b46d0300302c725503a33c7d55e1d31d9c00194530081a85e548345748220983204006514c178345756e7988200c0d1d80b1bd6e0f9000b16b4acff4a06204865269032f836028332fd520e955260674c1d413dd34996d48c5e2155b239832050d7a4353199611599229571f1e725c4538dd18f000651770201f1f02e42ddf43ce23f82c1200d4052911cde00044431021949a0b90b77d0f388fe0b048035014a44737864048634ad6a0f96f1d9032f80c00c366cc0b1c800110084316c199552600a0dcc40ccbf618425483a6161f5561c001560d18256c8e86d580ed522155d23800651770201f1795a2148556e1f54cbf610420c88961e20114e35361860c810d4c6658456648a79c97001945dc0807c5e5748e4b10f7a83731c005dc0807d992280d124e211cde4382e19012435e942ddf18d28658453f82c664c740cbe4046f0d80a028030d4c319d2d03476610425b88261e20001941114c021e617832575822247b390273148357482385311a0131ad5260c815bc760300338dbc0d4c002c725503a50612536181b49179c9755c7c001945dc0807c5e5695221522170115a83e185215b631540396d14153d980014c7985e5b982314834885c0456a0f8614796d8c4d2091b44fcd169184108cf1f587880c767000531e61796e6095d2084565e4f664c7790520d80a,
  0x144140298c65495c3915a20d1c33862170116de32185245b83e5ac8a19c0d788525b47079e5043dea6604565cc6404bd0d0836161f5689d114e37463c001945dc081a8a67905e1884f74d2f75527190121801118d2b17522001d0178665ac8a0b90b77d0d384fe0b046035034a84937c00111004386703424345a734d1e6d04a180116ce30175225a83e5bca15b4a01949a6de68435e97988133da3658456088e664c755cc140cbe0d80a0ccbf54883114e35689d001945dc081a8a67905e0d08392986109e620d8330832028373055d209560e96f229418494d861d18f1558718587d5a27400651770206a299e41783454883149e7941e39219811582109973198530c34225878815c0ed5986c332fd522744538d4d86000651770206a299e41795a27424345a734d1e6d04a180116ce30175225a83e5bca15b4a06de68798891949a435e965845664c740cbe0d80a33c7d31d9c001941114c0206a17832574342242c3fd284046f188120280319d2d0347600008408645bca104c694d06d1b5b21280c00db58c40b1d4000206a6d96d2808960c81001941114c0205e0c95d0d1e62242e42ddf434e13f82c1180d40d2a124df198121952f7484f755271801118d2b175225a83e5b47043dea6604565cc6404bd0d09d5bc8a114e37463c001945dc081a8a67905e569522741219d2a18d2b1952f4082c5a83e7484f3fcbc4046f5b631755270c80a028036d04a180110dcc1034736cda61751c5583a33865554853947b6de687988360e1e5603b5748250612536187463c5bc8a001945dc081a8a67905e569520d09d4896a0f85c0456d8c461485b4129500e5b34d14f6606804cc41ec6d4cc005014c1a85e5496e571b63947b6f4e4195560e8cf471551c85c,
  0x10242f2d0880617d8fc8758457459882b48b3b21b9d8000b174088b04a1d6459726b8d87c9f17f8ee2b66b7b0016f0447a6726ee227e856581258a4da7f4880002c5d0224a1165c9ae361f27c5fe3b9882b65d7717c6990477c577edd9355ac000b04a116718f92b0253658735db0355ac2d01f4a8333e02b2cd894b5f03f5d57185f4683045c78465f25c83f2c49b4a49e0002c5d0fa088215c0a551c952107d374150a1e197daa4252050cfc0adad7d0f974c000b0fa089285c1171e1047edd9355ac3e02b69e573f5d56b05f468302c49b4a49e000fa085187191617c253658735db02d01f4a8332cd894b5f07185f4683045dd3355ac3e068465f25c83f6b6635c6332c49b4a49e0002c5d0fa0882175c6851c952107d374150a1e197daa4252050cfc0ad718cdad98c000b0fa0892875cf81a25a699047284b7edd9355ac73dff3e02b480783f5d5468302c49b4a49e000fa085ac461c64585f0e955871573055a0ec360295987833308005483457183100405e400001765e8006f4e420d560e95386d580ed5d6415b23983921e2149e79419811597319012f4342883729155274674c0c7665d413d500e5d34996d48d4f480d14745e189e5258a724c6b2401c0181f1f009161d18f14d86141849117ac4538c1b17d951a00000d77160bf0c80a548a200110500a6340c6550360d0a24ad6a0f8620496f284652690d7a5961159931d032f800650440216c198372908e60cc2568830c80a5761d395bd0dcc15583a00110500a6340c655034548a21159931d977a4366cd0c26000650440216c199552742434da533d9161842308226161f3159b000d03198256c8e05c8354c8555d120bd440dd155f943654a8074c4088a55e4c366881560e0139580ec00,
  0x14ddaf1a18b588ef57c88061892dc8b2d45b2c8300242f2e9c6135c56208756cb007cb52f1a55989003e1b9d88f5a1f0151ef8d9d78cdf3449700fd73859480e147819280cda79752d7c1dc5f11a0c1df15dfb7651774cb32712b27d4b5d4a206ca1264007202c5d023460f915e25581117f0bb6bc688a488624a53bdaa358253658722d5d355ac7edd969e5d7717c77c5786e76695662400f23d680002c3e5727c9d67c4b52f0ea130686884784e84686548605b8766e5a5f976850480fd766640002c7e9a675a1a6908a3b9886bc680242f2d0312c8880605a2dc87584000b1f275a1a22989294293b5c73c5c68905d7f85689e287f625580688a4880002c7e9a4228ee5a212131881a0182256221d5e628433b0296364d3c5c90008a3b9888a4880384b3984f3b99a322161697e1057d33e1543d81056090503d34c000b1a45a21213188582281a2295883c8a111586226e8446f66b7b0017a67257e247e8567fddb3f02b3e4bb7f488624b786e767c0547cd1252e084b0336bdf55cdf24adef4603046cad3658722cb516cb22d01f0c0092cd890bcba7185f7be3645df15c0a575c684a49e2c49b08007000240b1743e82217c1821d5e225623b029629373c5c63bdaa7f856358257edd9355ac0002c228d85c9ae7c9887f0f92ec5b8766e8653a768506751a7648c160105f63f15d160002c7585a7ca1a624b7094d76c0d56b12a0ccf80ad2d7c0fd754003e9283611b2b6295883c8a111586226e8446f66b7b0017a6726264b57e277e856890557f5c53b8ad7fddb3f02b3e4ac7c0547cd1252e08365b14b0336bdf55cdf24adef4605f2c49b4a49e75c6845df17be365c0a50002c5d0fa088217185f16e1d9ba194e9da1419d469d9230580405b2c830,
  0x126cb007d2d6c4b561c00091482c8d9146727a0017e9007b6626c5f66a8484683069e5745df46b13c6bd084842d71d892255c2c81a3c5607c6375c83f001c80b174461fc6a17022c44005e99c9ed989fa401aa121a7969ca12dcf7fdb17f0005d1a87c0f0221c64842d295880a08b06a1b9d9f0151ef8d9d78cdf3449700fdaf7d5737c9180554b5d4a206cb3270a12642217c2528dc98ec005ec2c5d0fa056295883c8a111584167fddb57e273f02b890553e4bc365872d01f2c55b218187f5c52255f3b81e0002c3e8b25c9ae7c9d67c48a620280a4ed71cf171a24175fe05a278a16044629220000b1ae7c48a620ee0784d7158871cba2c01f0b8092d55d0c4b5001c80b0b222c1a439ae4f4db2a59d468cb450580405b2c8300242f2d0880617d8fc8758457459880148b574b407cb106961058f50d921425ab97de0011ad7d1717c5160c1ff76d1b754d96b8fc0acf915cb32714b5d4a206ca1264007202c5d0fa08d1805627890557f5c55783c3b88858e298a0050002c3e8d85c1ac48160229880141560005824140002c5c1ac48160622280150e6b93d36ca96751a32d14160105f63f15d166201a62d622201822cb516cb20c0090bcba3bdaa7184d35825715883558521d5b3d436001c80b14a361706b120580b106a4160005630438a4880002c5c1ac481603b88a62988068017a6727b66b7e8566f0447f6256ee22001fe584161fdae33209050000b1706b120622286016001479048042581a03c7a24d6d4d0774102d0447e41de38805c7785187d4c775491e816425811fd452b81e2ac808b48d2b48705805254841f4dd054280648b4e5d888dde000f83f5e0011d23d82a648343cdca644ae470310a07f3d43647dfb0002c62180821af4807f,
  0x10c0090a0080bcba48db509caa0f4f57182d3685f89dc82255f3b8293b5a935025364510acaf524d8648341000c645d110cdc3d0797c8545a5f97ee727a0017b6626a84869e5a7284b73dff000240b174359a8621d67b9b0484f0588b27c02d07cb561cb156cd809486060d56bc8957d280ccee0792b441f01e48b068b31dd63898f1719fe159fb9c9e8005ed989aa121a795dac125af420f50d82528dc98ecd76b5fd769a9979de0d5d78cdef8d92d7c1b17d91a0c1177c57017119750fa054005ec2c5d1884807a16a153b613a104c3f21816da43be1b9b5d8142178bddb8b1681e43d3d627720ee0a4ed6a4d4094d914549360400321d9dc43371f2150000902c5d0d6621d67b9b03d1a67e8f0588b27c07917cdb408000b174621b03d1a67e8f0589f0520ef5a079401f15cdc76248957023270005d1164b1b0699fa3c0b31dc512cd5c3602522018355a921d5e3b0293bc5f58e263c5c67f8567ee7236d027a0015a62c7b6626c5f6768506a8484683075e6369e5745df46b13c6bd083d4364845c22c447c63776634526165c83f094a37263b35dad465d47f5da6a65e778353e8150017b0b17462170170fc690f6134ed850fb498f316cb20c0090bcba0f4f57190089dc82255f0002c5d188521f0699b05a0da7e8f0588ef17e425f0f266846630436751a62d171601015c5785e0567e023359f498f30f4f589dc83b8293b5a9350253645116cb20c0092cd890bcba718e858e263c5c67f8567ee727a0017b6626a84869e5a7284b73dff5a5f952616766347c6375c83f000240b174359fc6a1885c121170f6694fc8505a134e784d82670463282366d19325135a5f9001747c1210f0cc67a1615c570e1478194b5d5280cca206d2b27ca12642201c21,
  0x13c5c67f85635dad7ee723e82b7a0013f4048562e7b6627865f5983d6a9095a5f9481087f42d094a37263b3e5d34a5ee6b5f445830465f546df35962a8666c758507666476e355d0150017b0b1706bd8802c4362d17634f2160105f64215d196680b0021862121851621682c70a2602cf7694fc1340b8585a84c570f4f50002c86188486145885a70a266680b3d1819117d32d9e1183802d9d39c3b3243d3d400621628999a1340b3d17d32d819103802d9e1183b3259d4144c5fccb6092380c3d3d4000b18848562169c28999a84c5781d2a0cd481452d6c400091282c8d911109480056ae5f22c1a78004365ae2cc9c3f02b08878586253edda3e5d34a5ee6b5f4001c80b17045d887f42d7fd20421ce12dae125cb969ad95da60b5b17d91a0c1177c570111fd76919750fa054005ec2c5d0159da1a295f0151f3370420304136148144d8094d56a4ec0a4ef57c880608b068b31dcf1719fe159fb9c9e8005ed989aa1202528dc98ecd76b5fd769a9979de0d487585880b5d78cdef8d92d7c1b17d91a0c1177c57011119750fa054005ec2c5d1a60b508485096b93c6b657698486ae627b0017a6727e8567fdc63c0293b5a935025364513bd5f2cd5c220185261622c445c83f094a37263b35dad465d47f5da6a65e778353e81521d616202d0017b0b1745c0441a1ae078ef57c880608756cb007cb561cd8094d56bda5599280cc9003d2b4421b9d88f5a1f00b48b068b31dd63898f1719fe159fb9c9e8005ed989aa121a7969ca12dcf7fd201e9b17d92d7c11a0c1ef8d9d78cd177c5701702528dc98ecd76b519751fd769a9979de0d4fa054005ec2c5d1880b44362d17634f2160105f64215c576684685e0567e023359f498f36750570cb816cb232ca8,
  0x13e4ac3f5ae45c78360ec3edda3bdc50002c5c1c622cb0089287f45798dac4f5d61419d468cb451d923058040000b14a769f26b8565f05a0b5f46b049458306c5fc464574800522c1a2cc5c7f42d094a37263b46df352e177ce385d0156bc0b0017b0b17062005979de0d5a84f0fa1e1ad7d1160f0b126d291782001dc762423270000902c4694a7c9706b9887f0b31703c58e2957e248a1257e856584167fddb3f02b5cdf23edd43e4ac460300002c469f26b9887f1c64a0b04583c059ff76d60014fc0acfb0d5df979a84f0d9111ad7d1297b8f974d160c11915c8b0682528dfd0b5af02df38e14b85d1b7cd74055c98ec005ec2c5c188480b2016295883c8a125584167fddb3f02b57e243e5d97e8575cdf23edd40002c7c9ae621fc2c88a464574dd8b588ef57c880608756cb007cb561cd82ecf80acfd76dfe158fb751737c8000b1f26b9887f0b2229197e8570cd2d6c529178d8094d761823270d56a4b2068ec0a48a220f172628495737c92b7bd180c1170b561894ef714007202c4694a7c9706b9887f42d8019a119220c99d3c5276de16168de53a1360925678ca08d9f46ccd4545a040592c4c95642e024314e1c7624b2170f1719fe159fd768d76b5fb9c8fa0ade8004fd012158b9ed989e197d660f5aa425697e52015d7d8fc87584574598802d658a9ad7d1297b8f974dd6141160c1d9991197d5c98ed1b7cddb8d574054005ec2c5c1af02c293b5a93bd5f35025220183644422c1a094a37263b0017b0b128218d63c0b21710e36ca96751a32d141601016cb20c0090bcb42201822c1a2cc9c088783edda7f1083d4364a5ee001c80b1706bd17158865f12015c0b89dc83b8293b5a9350253644470cb816cb20c0092cd890bcba718e858e26,
  0x1599d7078080a4ae09caa640343682664dd237db43d82a3cdca4703147df8375b93d4360002a481670683249d9f4950c33023324a748e03098088485a0a4ce85e2f32da10aca62e81c2e58c001c185169055662400f6904723d6868cea7c0541300e13cee7be756865412ce68585a8610b6684685604676014903249db73782684e2d36db85903d59e2b7605075e636b0496c5fc4800b3ddd2648345a4ce644ae374ab0a00848d9d09ca73202367d1b3351532da10aca62e81c2e58c76e357ce38001c16b97516c0b03c915988f5a1a411df0151a33a9ef9d5a19504c0384f3ba1842c4b39a16169d81419a11a138b5d78aa158119d805640f5240c9677e1276dd1e0c4de0991d728db6c8f20a8f50d9db8d5f38e0005d59e488dc5a0f64800b06ca35d4a12654a0e02201d4781821279282b4d914549859720fd757cc2528cb3625c6135c52e42c015c98ec005ed703e91b024ec3bdc5365b17f0554b0332c49b4a45e0800771d8908c9c2c81a228a58964b6200986e6d4adef760504603075e3345df15c0057ce3876e3552e1746df35d015094a37263b0017b0b0050f0b126d291782001dc762423270b202dfd0242528dc98ed4b85dd78cdf0151ef8d9f38e0fb7512b7bd737c9af7d5180c1177c5700151b7cd74054005ec2c620090a08b068007202c7c9d67c4fa5c9ae620b202db14b033360864a45e08c9c2c81a2281e3bdc5001c80b14a7c9f14a9726b9887f409979de0d5a84f0fa1e1ad7d116155fd15d2917823270b1620b2069c41348a061c72e8892d02e024312c85a0b62592d7d8fc875845745988015af02dc98ed1b7cd4b85ddb8d5f38e174054005ec2c5c0053b0ef154d96b8fc0acfb750f92b1180c00046a247188b2c1287f1161542b,
  0x176cf1719197c8d914549858b3625c6135c52e42c015c98ec2528c005ed705cdff178182255f22d5d3b8292d01f3b5a92c58521cb32cd897184d714b90b0057263b0017b3c0d507e747f8167b001580577a6606b657698fd0017b621d86bd20170148a64d8203c630436751a62d171601016c0b7ce3876e355d03f6be645ce347605759c1a485096ae5f780043f02b6b5f43e5d3458304645546c09586253edda15cb00aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b621707f455125b1995af7edda1411e0c5d78a91d7dd6415d670682b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c014005ed88581ac481d815e4d8a01463043820286751a62d1766d0a1601016d150f4d33302369656324a78714849604134ed09808850150a4ce5a03d15cb032da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b62160599d859057125ad98db17f1d614120069d98ad660f209052299358c10d9d4698b45c580405b02df38e1db8d5740fdaf7d5737c8572c02b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c014005ed885c160464550a19b3983d34c4a0384d3a84f3b9a211e16169a1952138b61842d640f569056150b5a503e1b9b5d8141d70782b298ba070b963000705da7c85a672085983c6e1640f4da09969338dd2ac28020df6dc2729d260c8c8429238019a0a03d34d258104d3b4000a85a67208599a48542d151ef9d5f15a21816c8e03e1d95891598007ca1a6940f4e57d33c00672081319a0f0284e57d33c3d34da595a1c16d9b428c929e1ba15258104d3b4260221405429339680f6199b1658a82b298ba070b9630007045a67208,
  0x17004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b7621c8499d1ddad358253e85736451094a32cd897184d714b90b0057263b0017b5191b351481a00e13cee12ce68585a6684685604676014903249c2d374ab0a00848d9d09ca73202367d1b3351516828134ea6884784e84686548605b6940f86e767c0547ccdc1080c104d8520573edda3bdc532da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b00551e157be3646830465f545df18766e768507666475e335c0550017b621af7f45d521656e214168da09a17814df6dc007621c848dc49c2d0b5678ba1416a173b84e0384b3999a0a2090a6299358c10d9d4698b45c58040572c02b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c0143d34c005ed883b9a48484c168282642201ca006c21278a35d5282b54a0e0d91442528cb3625c6135c52e42c015c98ec005ed4646cfa52057125ad98db17f1d614120069d98ad660f2090a4ef57c88062299348b58d8c10d9d4698b45c580405b02daf155f38e1db8d5740fd7315c572c0872cc2b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c014005ed885c0550a4f1718ed71dfe05a2417560052279f0008a0ee8242907cf1718d4095fe158d76b5fb9c8fa0acd9111e8004fd011297b8f974ded989e197d160c1aa171d9991197d42528cb3625c6135c52e42c015c98edfd1551b7cd740fd7315c005ed885c1af15509480576b45f6ae627b0017a6727e856584167fc5e76634465f27f4550017b621705cc570d5df978fa025a81211a0c1a795d177d0005ed70461aa6b45f95dac425a612120171a9960005ed88761aa6bc5c74d160c0f80ad1b024fb6b4d6094d507cfd,
  0x137042030413614801cfb768cb6842b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c015ef8d970154005ed887f41b05229936080f18c10ddb9b99d4698b45e1c0a058040572c1c0131c382d3208131835c6135c52e5c98edbf2d82c014ef71561895f337042030413614801cfb76970155678add806c005ed887f45a0cc5a8560485cee490321380e49c2d12ce6374ab66846134ea0a008674776884748d9d09ca784e8468654320238605b67d1b33515168288766e7685032da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b00575e333bdc56940f86e767c0547be367ccdc1080c104d8520073edda5c0550017b621fd7601b2782001d280cc232652b7bca006d180c12d820a35d51b15d4a0e02528d177c547854005ed713e94801cea130286884784e84686548605b6940f86e767c0547be365c0550017b620ee8705a7c828811240ca14169270b6173b8dd2ac4e038280204b399236742729d9a118c808d9f46ccd4545a1e19d1dc4d3a9a211e13a11a19521816da503e1b9d9f0151f33704203041361481a0d507cf1719fe159fd175fb9c9e80061d9b9ed989da1411a0c1aa171d9991197d4cb6842b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c015177c547855d78cdef8d970154005ed886bc5c58c8a0618c10c8957d8b45cee0a058040572c0872cc2c01613a104d3a9a211da19521816e1d9b9da141d78cda503e1b9d9f0151ef8d9f33704203041361481a0d507cf1719fe159fd175fb9c9e8005ed989aa171d99911a0c1197d5177c54785570154005ed886bc5a1e02d374ab498320a00848d9d09ca7320233351516810496011651a15cb032da10aca62e81c2e58c,
  0x1465f50aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb65f63f620186751a1601015cb00b0050017b760fa1691a6bc1b3a9a211c4c039a19504f3b84b39a1842e161699a11a158119d805240c9276dcde09a138b4db6e1640f5678add80a169338dd2ac28021236742729cc808d9f46ccd4545a061a503e1b9d9f0151f337042030413614806def8d970154cb6842b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c014005ed88060ee1380e8585a12ce6856046684649032134ea6747749c2d6884784e84686548605b8766e7685075e336940f86e767c0547be365c0557ccdc1080c104d85201b67d1b48d9d374ab0a00809ca732023335151681832da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b621d80a15f3b829220188203c8a64d22d6359e2b63043760506751a62d1776c281601015cb021cb37004c70e0b4c8204c60d7184d714b97263b6fcb60b00575e335c0557ccdc1080c104d85201b0017b6205a062627b0016a8487a67269e577e8566b0497fdc66c5f63c01f6a65e468303502577835465d435dad3e80736451094a32cd897184d714b90b0057263b45df15c0556bc5c7f41b0017b6214806e727a0017e8567b6627fdc66a8483c01f6a65e350257783535dad3e80736451524d81000c10cdc69e577c8286b0498766e6c665094a32cd897184d714b97263b5c0556bc5c7f41b3bd5f2201822d636304362d171601015cb021cb30b0050017b6205a76c283a9a211c4c039a19504f3b84b39a1842e161699a11a158119d805240c9276dcde09a138b4db6e1640f569338dd2ac28021236742729cc808d9f46ccd4545a0cd678add806da503e1b9d9f0151f3,
  0x16242b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d8d76b5fd7699d46858040572c02c015ad98c005ecfb5c05a75d73024ee1380e8585a12ce6856046684649032134ea6747749c2d6884784e84686546940f8605b86e767c0547ccdc1080c8766e104d876850520077be3675e335c004374ab0a00848d9d09ca73202367d1b335151681b32da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b760fa010496c6656bdfb768504783175e2a475ca5903d3c82a59c1a3d436484046b42946c095a4ce3ddd264834644ae0a00809ca732023335151681b32da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b760fa5c004010fc0acf974d160c1197d5e197dae125aa425b17f0003e91a6b121010ab0a0083702d09ca7498323210a496048505a85cee1380e48e0012ce6669390f4d3134ea6884784e84686546940f8605b86e767c0547ccdc1080c8766e104d876850520077be3675e335c01b6751a1601015cb00aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0055f63f620180017b760fa1681b125ad0a5af06d1b025b10cc005edd83e85a5c01b34da59583c4e61c5204d3b59b0a214055680f5658a9d614167069db995217f02b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d97d8fd880619d46858040572c02c014005edd8169b10cc3f5d6355cdf2768504603075e6345df4001d85c11a6b429428c929d258102602214054293382b298ba070b9630007045a66d690a1390f4d366d0a69656324a78714849604134ed09808850150a4ce5a03d595f74703159c1a485096ae5f780043f02b6b5f43e5d34583047dfb,
  0x14c60d7184d714b97263b6fcb60b0055f63f620187f5da6a65e7783551e157be364683045df1465d43e8045a62c8766e7685075e335c0090017b7619c590162ac28020dc0b42729d260c8c8429258121416a173b84e039238004b3999a4e43d34c4d3a9a211da1951a503e1816e1b9d9f0151f33704203041361481a0d507cf1719fe159fb9c9e8005ed989aa121a7969ca12dcf7fd200c6138b51d7dc2b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d97d8fd88061fd769a9979de0d547855ef8d91a0c1177c519750fa0121d9b9da141d78cd700259d46858040572c02c014005edd81691e59414125b1995af7edda1411e0c5d78a91d729640f4f20a967068f50d921425ad17dab989ec005e99c9fa159ff050f7749920d169339912b8280202729cc808ccd4545a024cb6842b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c01519751fd768fa010005edd85c0097b9160c1281111b7ccd8095740fcd507d73178f17182528cb3625c6135c52e42c015c98ecd76b519750005ecfb5c1ff051fb478316b849475f75903d59c1a485096b45f6ae627b0017a6727e8567fc5e5c83f5d6355a62c7685075c096c4330aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b005465d47f5da3e8040017b7617016809425ab98920069ec00566079e99ca09051fa1596105a29725ff718f007cd4094d9111297b9160c11b7cd740fd73025ad98c2528cb36242b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d8d76b519751fd7699d46858040572c02c014005ecfb5c05a75c09069660792142609051ab98a29725ec004f007de99c8d4095fa15961058d9145ff179498582528cb3,
  0x17263b6fcb65f63f6201859e2b86e6d760046751a1601015cb00b0050017b16975050ab370260a00837db709ca7498323210a48e000002a1699b369240243147dfb485096b8496b657698486ae627b0017a6727e8567fdc63c01f35068524d81000c10cdc7c81b68cea1300e13cee8585a8560412ce6475f749032668465901649c2d6747784c1a374ab0a00848d9d09ca73202367d1b33515168148766e6c5f676850468307be3675e3351e1545df15c0096a65e778357f5da465d43e80432da10aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0050017b7600411da1951a503e1816e1b9d9f0150007ba1c689f206c567fdc67ee723c01f7a001350687b662524d86a8481000c69e5a10cdc7284b7c85473dff7c6764801a8685b5983d866845962d0aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0057f5da6a65e7783551e157be364683045df1465d43e8045a62c8766e7685075e335c0090017b76213068ab0a0083702d09ca7498323210a496048505a85cee1380e48e0012ce6669390f4d3134ea68847686546940f8605b86e767c0547ccdc1080c104d8520683541f3c5c67f8567ee727a0017b6626a84869e576b0496bdfb4781484e2d590166751a1601015cb00aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb60b0055f63f620187f5da6a65e7783551e157be366c5f64683045df1465d43e8048766e7685075e335c0090017b7605a050e6669391280e0f4d313cee134ea8585a6884784e84686546940f8605b86e767c0547ccdc1080c104d8520683541f3c5c67f8567ee727a0017b6626a84869e5a7284b73dff4801a855485983d0aca62e81c2e58c7004c70e0b4c820,
  0x17ee7285604676017a001490327b66249db76a8483782669e5784e2d36db86b0495903d6c5f65a4ce374ab468300a0087be3651e1545df148d9d09ca75c03f320235d40b67d1b33515168096a65e778357f5da465d43e8076be645ce3459e2b760040aca62e81c32da12e58c7004c70e0b4c8204c60d7184d714b96fcb60b0057263b0017b006868585a8701b84e2d854ed68cea5903d130095a4156940f7ccdc1080c104d8520683541f3c5c67f8567ee727a0017b6626a84869e576b0496c5f6468307be3651e1545df15c03f5d41459e2b5ce346be6486e6d76004465d47f5da6a65e778353e8070017b168093a84c039a211c4f3b9a19504b39a1616a1842d9a11a158119d805240c9276dcde099a503e138b4db6e1f3371640f44203169338dd2ac41360280214801d236742729d700fcc808d7502d9f46ccd4545a040cb6842b298ba070b9631c0131c382d3208131835c6135c52e5c98edbf2d82c015678ad738d1af9921b9b5d8010005ecfa01e868585a8701b854ed68cea1300984e2d5903d5a4156940f7ccdc1080c104d8520077be365c03f5d41459e2b5ce3486e6d760040017b3e85a0405a85cee856041380e4900912ce6669390f4d30aca62e81c2e58c7004c70e0b4c8204c60d7184d714b97263b6fcb65f63f620186751a1601015cb00b00536db884e2d5903d5a41559e2b760040017b169a4130094e43d34c4d3b59b0a214055c0131c382d3208131835c6135c52e5c98edbf2d97d8fd880619d46858040572c02c014005ec5a69169054ea1300e6884713cee686548585a8610b856044900984e2d36db85903d5a42812ce66684667e44600415fe466940f8203c7ce3876e350aca62e81c2e58c7004c70e0b4c8204c60d7184d714b9,
  0x129c9333d1c070061701106c9518524788525b83e796675b6316d01554c715ac7407c91395336dd365d800000091786d6515c798160ed5b59d5959085500e35e8a6074a95e0c0084bf19804008071a8a5249981141a0199793c1d259e4149e3999b2129531c56b1d01f245b74d94101d4d02111014bd0100302c000246d6515c799b40544565c6966650010027985201c6778c9530021068062fd770749329865796676d00e295793802738dbc5503a33c7d55e1d31d9c00c0b2f4045d800534080015217834078e46d99457414129b79a1b3699e6148ce14de592584109831015d5688405c8354c8153d120bce009d155f8e55eca8074a75dca5248be0841a018c119c1f184060080518c9a0649d5c90e0b90d781000b187311032f836029e39390b7a03331594041b54d4e34c81d240ff1b9531c57600111014bd0100302c000245e0d06b0417b390652a01d29d772f821304670180233da601469796496c84a65845610426de686665061e4a7980f60c405740e78c95294920680607c9454c71074906d5355d8002f40400c0b00009178341ad940403b5656456d67215402a578300212fc660100201c6a6604565e4f7905254c715ac7438d326d5355040753408444052f40400c0b000091ad947895c7980f5ece4194a8074a75dcbe084c119c06009e593c051a596115b79a199941e6030cf1f587880c767176000bd0100302d4d020005485e0d1b4650a45740e109854fd83204000d1b465186339e6030585d8000000302e3c5d800001d1026185d8000014d022125d8000014101deb5d800001110158e5d800000bd010e35d80000045004005ec01001760000c10cdc104d87c81b5206868cea3541f1300e3c5c68768613cee12ce67f8568585a66846,
  0x1665500e54f480d14745e0415d0300302cbd011110154d0214101d7600000025946086b052676d11f7905260c8179e506604565c690100201c6778c9530021068062fd77074932981d2a57e4502f50d5644d5320817295792054f380273940c38dbc0d4c05503a55e1d2155a54c7153d2074d2619d2d07c596de325b83e5b523178105ac7400c0b2f404444055d800000096515d030020146901c676584530021666502fd777980c2981d33da6294926c84a068066d535074901a8132a57b1b5331a46b07c596de325b83e5b523178105ac7461e200d4c05503a55e1d54c7100c0b2f4045d800000096515d3940c090cf1f4d3694c7658d164986109440dcc45098387943559580ec8205d5b59c8153c85500e009ce35e8a6074a95e0a5248c00841a018bf1981d18004008071909c0649b5c50c0b90b7a1940501f5c15d874e56f50f784372f9560e9020b18530d55301012f434040ff1b9531c54d0214101d11014bd0100302d76000000245e040957880f068061a813074601b4160100279e5001c6a660451a46b65cc65761d5583a554c054c7107d700dcbe4082c404bd0d0103fc6e00c0b5d80000009179940501720d532155a4482f570404557e608422a01d6145329d772f82130467018020146326819295792054f27572380274382e38dbc435e05503a4002c61cc455cc140cbe0d80a42de80ccc56501433c186dd36395331b0131ac101a46b3fc6e54c715ac74444055d8002f40400c0b00009178340406730021018022fd77014692985365845610426665061e4a7981660c405741454c7107c913953333c186dd361b0131ac101a46b5ac742f40400c0b5d8000000917834650140f96d8c56f491b412860045b36985d470005a85e6d8cf06065,
  0x103e676d1647905279e4a6184260e1e5603b56d672154038d7a2981d2a5782949230021068062fc66074600100201c642701926d714302e07d7043de10dcbe4082c614c3404bd0d0105740f78e4e42de86500c5ac7454c713fc6e5040753408444052f40400c0b5d80000009030901a813070061b53306c92390832901d29d772a57e2f8214502f3046744d5301802208170146321557268195103707c972757250d95798524382e3102279649435e030d9a20558610424002c5603b61cc440cbe56c8e0d80a60c401a46b3fc6e54c713451d31d995403953d20178100ccc542de878e4e6500c5740f50407444052f40400c0b53408000090d01004c6d4cc6b240e409c1c018e15e41b248a4074a903ca75dcbe084c119c1f184060080518c9a0649d5c90e0b90d781000b1032f836028e36f035301540e957874691acff1b9531c4333150b7a194030bd0100302c000255d03c1720d532054f4482f3804e4557e3957b31d995403953d20178102155a56e1c5503a55e1d54c7144405504075340800009574a903c156d6671b013790521ac0f79e506604565cc60d04078e48608145740c1a46b54c71000096500c99db447de4149e794198115971a4040080719de3254c00841a018bf5dc1d24ca620ce54cc6c04c6b050e35408205c8555d440dd43654c4088c366881561580ed5b238691ad531c4d1475d3498c7665500e54f480674b41f165b78c96e0f96d48c5e0416b1d15d0300302cbd0114101d11015760014d02000025946081419c06008c0084051a4bf5dd96114a607599940a5249e647c1a019b54d41d241531c5d3498674b41f165b78c96e0f96d48d6b1d0e3540a95f9140bd1354c8205c8555d440dd43654c4088c366881561580ed5b238c7,
  0x14d56f1d80c00c0b1b06a04c6923c1a0181f03d0f5c89c0649b18c040080719cc0084bf5dd878801d24c6d4cce409ce35e8e16ed52039d102409030450040302cbd01000574a70d8102285f4756a0f8d00916f8c8d36a0cf68db612982109b355467035b599d859256d1d5011bde41480a00de39380d03d941f1e725dd1024090304500576000006186c4381f03c1720d532054f4482f380274557e3957b2a01d294920681029c0e38dbc5503a2155a55e1d444050015d5480e478d209060044cf1f45f499d213dd54c05d48866260d169d6a0f90d5c5b41296d2809a065b79a1b34d09d191e61486804c06009e52586b240051801c019e393994040c76706d1b56f1d81f03c0c00c0b1c9540e957875878814d021d102409030450040302c0057552068100649b18c9d5c8040090e03c071840302c006180d07c0f4c1d413c66275d34996d48c5e2086b2401c0181f1f035301540e957875d102409030450054d02176000005755206994040426164960da3790523382479e6834da83451d6d84a1788a6cd555a83e19c0d5b470405e04302e42de86500e6d5351a81378c951a48f0680607c0f43d722701926c630100201c67300212fd770749361e201b46d5bc760300302c725503a55e1d744090240c1140100c0b2f4040015d548a7039307504f199b374d265b5230dcc71780e660450d4c065c69294926d5351a8131a48f0680607c0f43d722701926c630100201c67300212fd7761e20074931b46d0300302c725503a55e1d744090240c00c0b2f4040015d548a76500e090d36a0d1475b61285e228cf68db35556a0f982108670356d1c1b599d8592501781e41490c0b9e39390b7a1941f1e725c6d1b56f1d9d1024090304500576000006180d4381f,
  0x102cbd0100029d941786c041556c9765b58f2a57843d722701926c630100201c670240c5d80000c0b000c10d9e66d05e1b182040c40d92c6180f5d8000240c0010e07c0f478d209060044cf1f45f498d169dd213db4129d54c1b38c05d488660496a0f8634a16f284fe0b065269037850e0b9011bd0d5c56d2800a00c9a065b74d80d1b49d1906c04c060086b4c805198e209cbe084e55ecc15e0a8074a52486923c1a0181d0541f03d0b7a194050a7040e16ed5203987880c76714d021d102409030450040302cbd010005740e478d209060044cf1f45f499d213cd169dd54c1b412866049b38c0634ac5d4896a0f96f28465269037850e0b90d5c56d2809a065b79a09d191e614806009e52586b24005180c76710b7a1e3939940514d021d102409030450040302c005741d0541926c6327572010024380f1b49101c6100c0b0018607c0f13dd54c1d3498662905e22436028353196d28196115b74d9991a86c04c060086b4c805198e209cbe084e55ecc15e0a8074a52486923c1a0181d0501f1f0332fce16ed52038a7041d102409030450054d0200302cbd011760000057594050a40d80a19d300d4c67504f6584574d265b5236646a1786201802794961ac90014600ccbf5480e29c100240c11401744095d80000c0b0015d6501d0504260da36164933824790523451d79e6834da81788a6d84a5a83e6cd5519c0d5b470405e04302e42de865045664c70d8105bc76030036d53502c6c1a81378c951a48f0680607c0f43d722701965c6926c63010021b53301c67390273002138d7a2fd770749361e20385bb5480e744090240c1140100c0b2f4040015d29c10090d1474d36a05e229b61296a0f9b3554cf68c670356d1c182641012f434028332fdb5,
  0x10019407414195536eccf699e593ce009db212996114e55edb54d4e34c9b79a199940a80746a04de6040a52486923ca703576000006506c06c15189e52586b240a70340903176000006505e07414008071a80519998114be0859793cc15e1e4148a8075e3254a52480302cbd010a703400651e606c10381544b8373114365586108c4089859258368cc3644c7665e4148ce091500e5e79a0d36a14f480d1475b61285e229b54d56a0f9b35546a04d6f1d86d1b40c00c0b050670356d1c101780473850c0b90b7a194041e32546923c1a0181f03d0f5c89c0649b18c04008a95e00719cc0085135f4bf5dc1d24c090314d021d1024450040302cbd0100029c0d1098530d8387834029580ec373055b59d560e9536ed87928e009de6050e54cc6c04d551c86b1b0e35e885551140bd135f46923c1a0181f03d0f5c89c0649b18c040080719cc0084bf5dc1d24c33315940415d0380302cbd011110140029c0b05194385bb60da35483a338245549d34da819d306d84a31d9955c737504f6cd55540390300374d265b52353d203451d02c6c178101a8131b4146d6677905279e500dcc76604565c691a48f78c950680607c0f43d722701926c630100201c67300212fd77074930240c5040711401744095340800c0b2f404000a7650100ed595915b59d6b8c1536edb2128e009db74d8e54cce35e885551140bd135f5b599de4149e32541a0181f03d0f5c89c0649b18c040080719cc0084bf5dc1d24d5d0394101d4d0200302cbd011110140029de61b4142296a0f8670356d1c1012f434205820416f1d80c00c0b1b06a04c6923c3731db599de4149e794198115971a5e32541a0181f03d0f5c89c0649b18c040080719cc0084bf5dc1d24dd1024450040903003,
  0x128465269037850e0b809030450050b050005bd0c01c24345a734d1e6d04a180116ce30175226dd3633da36084261e4a79852794086140755472028030346d1b0000240c78c050005e5ac0528465269037850e0b90d5c49a0649d1900600805198be084c15e16e0f8a80756b8c0a5249b21281a019b599c1d259b74d96d1d40a00c0d1b409030450050b0500302cbd010a70341f03c001b5e50203a54e1b55cc15603b0d80a56e1f0d4c35740e0cc10001546140710182108353018514d540e9536eccf699571cce009db21280c00ce55edb54d4e34c80b1b0a80746a04ca52486923c1a0181d01db79a187929e6149e50555d038a703576000090301f03de3014001786c000853947b5503a54e1b55cc15603b0d80a56e1f0d4c36104260da33382434d1e18011175225a83e5bca11949a40de14382e345a7435716d04a268196cd34274645b4a01a013018021ac900146061e4a6de6879852794150240c5740e53408504070cc101140142c1400c0b78c050005e1b01d01c4261cc460c400d80a0d4c05503a54dbb55c7338027030033957b38d3202c6c2a01d1a813294921a48f0680661649074965740e0cc100240c29c0d07c0f0006c794150649b18c9d5c8040090e03c071840302c0007c0f939940140078c057a1940140042c1431594014000cc100141a0181d0501f1f17600009030006500529036288674c0c7665d413d500e5d34994f480d14745e1896d1d5551c86b1b1e593c353180a00d961140d1b5999406c055e6041760014d021d1025110154101ca70344500409030006501b014a20dca45549d0d4c619d3031d99658457504f540396646a74d265b52353d203451d01802178140146029c0d50407444050240c11401744095340800c0b,
  0x4121940119c0018c02000004c1d40000019c004ad6a0080018c0213dd1025d300000750000f96f0196d008005a8024985e0000074c0048c5e000005b4021d40a00d6c0f80d1b56b0146c000090316f0180017800268450050d0090301000194017850e0100040c0401d0d008005bc060b90b0510d00800438045c49a00800434020649d00800268021900600800274020080302c050100001802074a95e0a5248c00841a018bf1981d180a7034bd0101f03c0001404
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 13 18) ((List.range 647).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (13, 18) ∈ E0 ∨ (18, 13) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_28018

open PEqualNP.Outside.L_lib_28018

theorem PEqualNP.Outside.L_lib_28018 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 25), (0, 31), (0, 67), (1, 17), (1, 42), (1, 56), (1, 60), (2, 24), (2, 51), (2, 90), (2, 92), (3, 24), (3, 28), (3, 41), (3, 92), (4, 17), (4, 27), (4, 80), (5, 26), (5, 29), (5, 49), (5, 62), (6, 30), (6, 33), (6, 36), (6, 66), (7, 14), (7, 22), (7, 74), (7, 75), (8, 42), (8, 56), (8, 64), (8, 67), (9, 12), (9, 63), (9, 83), (9, 85), (10, 13), (10, 54), (10, 82), (11, 16), (11, 44), (11, 62), (12, 68), (12, 69), (12, 88), (13, 18), (13, 19), (13, 23), (13, 25), (13, 26), (13, 30), (13, 50), (13, 52), (13, 66), (13, 73), (13, 83), (13, 85), (14, 33), (14, 65), (14, 68), (15, 34), (15, 55), (15, 60), (15, 77), (16, 42), (16, 60), (16, 77), (17, 37), (17, 72), (18, 76), (18, 81), (19, 58), (19, 86), (20, 28), (20, 38), (20, 79), (20, 90), (21, 37), (21, 45), (21, 53), (21, 57), (22, 29), (22, 39), (22, 65), (23, 69), (23, 82), (24, 38), (24, 43), (25, 44), (26, 54), (27, 31), (27, 37), (27, 45), (28, 43), (28, 51), (29, 35), (29, 75), (30, 74), (31, 62), (32, 34), (32, 53), (32, 55), (32, 57), (33, 48), (33, 74), (34, 64), (34, 72), (35, 39), (35, 41), (35, 49), (36, 40), (36, 48), (36, 59), (37, 56), (38, 51), (38, 87), (39, 84), (39, 91), (40, 47), (40, 52), (40, 66), (41, 46), (41, 51), (41, 84), (41, 90), (42, 44), (43, 79), (43, 87), (44, 67), (45, 62), (46, 49), (46, 61), (46, 71), (47, 59), (47, 71), (47, 76), (48, 68), (48, 88), (49, 54), (50, 74), (50, 75), (52, 76), (53, 62), (54, 61), (55, 62), (56, 57), (57, 64), (58, 73), (58, 84), (58, 91), (59, 78), (59, 88), (60, 72), (61, 78), (61, 82), (62, 75), (62, 77), (63, 65), (63, 68), (63, 86), (64, 80), (65, 91), (67, 80), (69, 85), (69, 89), (70, 71), (70, 76), (70, 79), (70, 81), (71, 78), (72, 80), (73, 81), (78, 89), (79, 92), (81, 84), (82, 89), (83, 86), (86, 91), (87, 90), (87, 92), (88, 89)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 13 18 edge_ok _ 10 cert cert_ok
