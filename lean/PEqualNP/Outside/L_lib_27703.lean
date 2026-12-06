import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27703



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

end PEqualNP.Outside.L_lib_27703

namespace PEqualNP.Outside.L_lib_27703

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

end PEqualNP.Outside.L_lib_27703

namespace PEqualNP.Outside.L_lib_27703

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
  [(0, 24), (0, 33), (0, 34), (1, 11), (1, 27), (1, 43), (1, 53), (2, 9), (2, 30), (2, 37),
   (2, 42), (3, 6), (3, 16), (3, 28), (3, 42), (4, 35), (4, 39), (4, 53), (4, 57), (5, 41),
   (5, 48), (5, 55), (6, 12), (6, 43), (6, 55), (7, 31), (7, 32), (7, 46), (7, 52), (8, 19),
   (8, 28), (8, 30), (8, 42), (9, 25), (9, 48), (10, 25), (10, 48), (10, 54), (11, 14), (11, 36),
   (11, 49), (12, 24), (12, 37), (12, 42), (12, 58), (13, 29), (13, 48), (13, 51), (14, 41), (14, 43),
   (14, 55), (15, 34), (15, 48), (15, 55), (16, 43), (16, 53), (16, 57), (17, 18), (17, 48), (17, 51),
   (18, 21), (18, 22), (18, 49), (19, 23), (19, 38), (19, 44), (20, 45), (20, 47), (20, 48), (21, 41),
   (21, 48), (22, 32), (22, 46), (22, 51), (23, 30), (23, 46), (23, 52), (24, 33), (24, 34), (24, 59),
   (25, 30), (25, 52), (26, 38), (26, 39), (26, 40), (26, 57), (27, 36), (27, 45), (27, 47), (28, 38),
   (28, 57), (29, 38), (29, 40), (29, 44), (31, 36), (31, 45), (31, 54), (32, 36), (32, 49), (33, 50),
   (33, 58), (33, 59), (35, 47), (35, 48), (37, 48), (39, 48), (40, 48), (41, 49), (44, 46), (44, 51),
   (45, 56), (47, 53), (48, 56), (50, 58), (50, 59), (52, 54), (54, 56)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

def cert : List ℕ := [
  0x134c185a1602c250a19308a810596a8a50e27403fd7ebfaf800969f0a4106549530329eab13376c4dbac31044bc10b1d1cc1458c0122f5130ec92819cad52878b0b51e005f4e214de963e22eaa1acde353550a20308b7b9c8286f792002e8587bf056fbc01c5f2833600270f8434ad521742c3d02f27e0acdc147de00e2f939bde543345062536443c4d842262d89b8266dd61782163a39828b180245a929d0d9131717a427f248c0c120a45fd7e7b988de11066c00524ecde963e21f16540c63f8c8ed1a8437520768a5254932827190dc9b0256a9adae6f0006d4c0d53a912324870ba7c3686a9676928ba3c580917a88628b6008587615ed61b4266fd0a56b76ead1501d230354a4a2291d7f5f9ee600149531da710a240254d666308a583362c5252f844060dca143c6517189a0d634309be1a3383004e254c28b4354a1947c811afb8c0c0e8158de10f303001da2c9087a90611bc245e2d0e17218310dc322635361acd5426f7c4a0672db322e2ac61146520c546802710a953085ea20a1c5ec7375a20306c09a1e3269779acb400451ba6aa1143a6a0eb802c83e780aac6aa7580b9e68b5aa3d854f39d3d4f6004f9da167e0a9d60279804285cea14436ace9a82c83eb1629401f0fc39559ae79a2d6a8f6153ce74532a3d4f6004f9da727cc7c900200aa806fb2400801ea7bbd4900200779eaef2400801c678ba49002006b9be232400801066c85c9002003e971db2400800d65a6dc9002002f955932400800a654568f80000a38014e3e00001324252c9002001d8c8f72400800460c,
  0x123820060d63446b6dbac0b51321640003d388550014585eae80c1d3906cd7421bb504b45c6b66e4d7378003d4090b22e520573604aa653b54d61a03074e5421bd14a4d7378003d40880358c720e01a84370da9e8a520600c12472203492b22d040aece7c2e94f418ca417e8a6e0985c0996d99bf6318a385a896dd608eb70007a710aa0028b0bd95b1d742874d29d70056078f01555a60ea95002b9cc7619b0c3cad4caacca34050500a3750064d50216404acff5f84cb6e413b8578e33c00096ae0b0c97b86860ba6c3587e126b198d0c10ca98baa80138854adbd2c5f461f0ba470c012c6110bd44c3b24a066009c42858c4964a95e163dc1cff068e0c6282f8fd1e27443e97001208829d5c0d24ae08eb4960cdb82694d91b761612b656a86fd68628b9ee6000769c42a92447c305502e86e1a1ea89b0d65ab89ac662f16240350ca923adc00769c42a92447c37a56a852246490e174f86d0d52ced2517478b0122f51000ed38854f060c2952b54891924385d3e1b4354b3b4945d1e2c048bd452b5b9181ac3b091566da1337eb43145b0042bdadc405f13a237682a6561256515c52febf3dcc520714bce51c00000dc10ed388555cb6ac530354e000dc10ed3885524b6a65606d372f4ea8d70201e02d769d5b95872531b0281c041aa7c225d4c90876320004865012b1381403830b412a684b4c92b20041292a6061da710a2da9867297c4ad526e50a1e328b8c4d06b1a184df0d19c1c305d0f5445d54f967158212d5c37d6a5b591214c0801c2cfd393e1dd2c34050dd41021602c9d01,
  0x11742f0b0fc24d06b1a184de35198bce5e2880c1b0268b8aa1dea6974b18446e0a316ca717c9cde92a19a102f29bfa061b2d5c3e0564806bed9e475896020c3b096da6da134205adfad4149a4523b00420801af6b60d294415d441bc85900b25b76826b2d20cd8000f4314f06a1159f9165f501b1859a0d672f1850ba1f848d0c26f1a8cc5d10183604d171543bd4d2e963088dc1462d94e2f939bd254334205e537f40c365ab87c0ac900d7db3c8eb12c040aed48bc7d181948c7974205ccbd341b4ea8dfa791e02c48071c94c427d2db4c1c04a60e6102d089769e8783a12002c14022066a15984300561d848ab36d099bf5a600857f5fa40e2979cab0eaa7885ed6e20ae90b2282e382b802a626ed04d65a419b132421d8c8460ca3802aa0100099fd50090791d0c0b2d94e63660286ea019a62042c5507a02695699800fe570d02eca591201a5a0811d6e57674a95af85430ec24559b684cdfad0c516c010cf730bfafd20714bce5587553c44415cdda0a9956bd5d48590596902c9d4171c185b0570054c50942988242a04194c629300597a3361c2cfd393e09d001f3b19dd0afa739e694700554020025d42ba9f3b2ada85608530725b5353d57481c52f380d2655874a80ed4f10a5a1c4193393e42cfd4700554020025d403c9f3b0c82904a0028b0a655b38ac107c2a0b6a6a40e29760600857f5c890be2b45540754a4a2291c100306b197abaa3800001e3b4e21504a0028b0a68832626c21121952c75d3e59d2a57958212d5c16d644806b16c4475a3704cdfa12a03aa7572949445,
  0x1468b8122d44af042c7b1b06b46b2d00218305f458e4df660ba178587e1268358d0c26f1a8cc5e72f144060d81345c550ef534ba58c22370c98b65950ce5ab824035876122acc8eb194dfdf02b7db3cd65a004322cfc2cb6d46d87eb6caed4a60e69e87140205685840b60a4d0400c1a52a20de8253a1b920ee132048c6cc8fd1e27446ed04164b0f9d8cee818a517f5fa40e297999f0da77229ecc9341b4ecc22f1f46065231e5d081720ba3801324200099fd50095751d0c0b2d94e57749b8646809ca9b86d78ce06b35c2cde350a17220310fc222e308789c6860c21131ec719483151ade130b812dbac0b512bc10bf5b6c1aec505f118215da27a0b4105a7f84c249f2018830071dc5824a06b2d1f4b800a843060be8b029b9128f41a82530ba061a857a3e056720a3ef00717ca0cd8007e1ba5632058f5463929a70360e0226e5e112b8ec64992100024b905850e6fa38bda583344062536443c4d171b37ba4d01336bc4d65a004e654c36e0e69ed5a69f4b0101001cb6d0129e4460c00540acfd6d8adf7807cc3654334005e5afa42bd0e41437ba4d01336bc670359bc68e2f69ae151018850ba536443c4e1f8445c6184228d0c18f638ca418a8d6f0985c096dd605a895e085835d8a0be23043d058ff09900c63b8ba03617f5fa40e2979918a527c369dc8a2f1f46065231e5d0827b325ccbd341b4ea8dfa791e02c48071c94caed4109f41c04a60e4225da7a1e002c14022066a15985bb4189d123f47419b0d65a3e9728e004c90876321183000267f540241e474316ca78350832da,
  0x115bed9e475896020fd6d95da94c1ccf6654f43a68362804276610f81a45fa5b698ad0ab1a7ae840780ac205ae661add36754ac1d98325e89d00b90584cb6e413b857867742be9c7776d1c00532a26484e33c0009750aec102cef450b812be518c5231a18466408e0ca36442d494e86d3f7745f050a17001210e9e3f0b30c51d7e90385f28e979918a528e00003f0b30c8b4fddc0814a1c5685a70e6102da6b520ad12b3b20ecc5395e2f1f5fd7e9038a5e6462949f0da7b329dc89341b460653b3048c7974205ba6c64bd0bb2a1b0247bf06a9613a01febf5c82c265b7209dc2bc33ba15f4ea38013242719e0004ba8574eeed01834980b242a03a4606a96804559b684cdfad30042bd448b012ddb10bd1ac4758249b0416c25a64959168205951bf5b600a843060be8b29a0c56760754b4054931b4260600dbf636ead01648630888c0d61d908ab69436270de440610eeb45ba8010c184594cfc2402188eb0ea9680a9263684c0c01b75680b241181a455b4a0672db337ec6c6114ac64c3899bdea00533f090086221dd6050a988326131048540832b84528400098cc1683b32cd2c19b18452b1930e266f7aa18308b75225bd396c316c4dc1337d98db519cde8840bca6fe8186be056fb67a0cd800860c17d167e165460917a405a8c8c0c184228dc618f15000c22cc445ba85d0bc2c3f09341ac6861378d4662e008645a70896f5998c22960cd86dc958c8dee93404cdaf13596800fc9431272d8099b5e26974ce06a6e0a4d70b378d1c5ed0a17220310fc222e308789c6860c21146520c5,
  0x1a815a0d3c0550619161814ca71fa3c4e88dda0a99d800a815a0c0aa0c322c305f14ebf481c2f9d94bcc8c5293e1b4ee45178b29cae8c0ca18310dc1a3e40898bc61dedd5630db92b191bdd26809a2e366d78bf5b73d99268369d982e840b905d1c006b2d2648400133faa012ae9582d065b24090a88e4e5e61843c5913148b0c188228da458e8e180245a929d0da7f99a50e2935f17a297c2160d7628ab530757b5852d01b4266fb268e00004f1511c45309b918778e29799a4d7e7c365f08676925ea24580918a4634308bc590c1844c505e8d620898f6360d6a8e00004f114c28c37d92b694360880d62d888eb4003f091396eab02c7f849ee092018c405f1fa3c4e887d2e002391453aac3eb3ab2c58b0c171401f0fc39559b385342e02740aad6a27980165a40b273a8510616b9e934171c250aaa0f188242a042b4cc65318a4c0167789d001f3b19dd0afa73a66aa00e27d567776a8e7e532a0009750aec1150102bb38b6a67c2a08af06fd68628b600857f5fa40e2979cab0eaa788883257abaa3802aa0100078ed04a0028b10a9c29ac2c256b684d2b5bb76824606a994c0d295106f43390700c1b56125653dcc520714bce51c00000f1da0940854e2ae306f110b6a664a9d5d21640003c76825001458854e220c9a1a903aa7a0c418ca9263704c0c01b6d6609238003d40053788af01c526bf4bccaf8433e1b306b53b492f512de130b012db598c5224406c6860495c45e2d2c19a18312bb2b76c4898a0bd1ac46c22e37381acd59650079558eb40fcdf0d19c1acead0c51ca6fef8,
  0x1a24760cd89c37a5364443d9842263d8e329062a35bc2617025b75816a25782160d7628ab8edc1a8256c9b43c060e9ca8437a2948180304935bb41a094e082d5341062945fd7e9038a5e6612d32d040b2ee7eb6c16f36b9be8e0000542790c8b15a7e1a8341609072729c9600a84322c569f82de6bd0bb295e9a1b028669b1aa596c203b055771e3cbf5febf5c82c265b7209dc2bc719e0004b3a245da8a170257cec0054219162b29a0c2c183b2c4c475b704c3148b7ded1a18466408e0ca36453a1b4fe08896f4e5e6db599101a49591682117c1165470a17435f4a72591c900a7acf6649a0da76610f81a45fab1a7ae840780ab9986b74d9d52a325ed0dc9077085cc664093f5b6637015da20926c11507776abe9c677409d00ff5fae416132db904ee15e26484e33c0009750aeaa2bf481c2f9d94bcc8c5294700002a0568329a19169fc1226c264a18308b8c46860009e45910df8c3da8d1c79a903aa9a1379ecfd6d8004cfea804aba560b4196c90232989139798adf37f7db3e50332c0425ab82dac890f66fb2586dc958c8dee93404d171b36bc670359ab2ca00f2ab1d681f9be1a338359d58d65a2995000567e2c2784686be84cdb59b75584406801f8469cb7890f607945965563cd06ab40fcdf0cb3ab431e93979c7717401bd14a4a926124920c01cf6649a0da7660ba102e416532a2648400133faa012ae820ac16835096cb04843814f50ca36448f904e86d18184fd291b488c0a717c14285c00a815a0c90874f01541863d06d3fccced254a1c0b01349af8bd14be29d1c0000,
  0x1274760d0616d15cb09711982463889961c2943d38734d6a415a24558159dc314a4f6649a0da7666bfafd20714bccd1c0099210027f0c8b062b81aa8448122f468b512c4112f042c3b231ec6c1ad4a066de134ad6edd5a4b7024606bf2104924b6e800c01a903a098529e20a9a4480631fc602ca3421bc760d45398780c1d3ad68775973505c6314a4f6649a0da7666bfafd20714bccd1c0099210027f0c8b570344431c45b92b5bce1bcc2111181a887b31ec6495ac6520c546b784c2e04b6eb02d44af042c1aec5156dda08c5293d99268369d99afebf481c52f33470026484009fc322c448e29e200815a144e5f840b4280583b842e6300062082832c3877597356cea62090700c677287ce74484125645a08195c2597741a0a0b79bf5b73d99268369d99a6484009fc322d5c0d540acee143a66aeb8028038780aa7cfc7580c285d0f521de18e7a48cd30919200219169fa89570d102de38bb4ea3032360523df8354b24648b997a68369d99a6484009f8c8ef0cad30042de132f512dba00b012a40eb76c42f46aa498c47583006098529e111d830c528bfafd20714bccd1c00009e06a19169fbf01448a242050eba5b9e68ae0f27838ada6a867ca39cd6876f014d64e8ed373bcf400ae3a1541b858c63f8c90d2284375407682505292801448e298130a048b5122f752f042c1aec5156314a2febf481c52f334700002790c8b3f27f1c53c21bd396c2203129b221e26c277a2dd519483151adda0aa68b1455802790c8b3f0611c538bdd4060e9c83e6da10ddb025a0e2dab706b9bc001a,
  0x17e1655c33484f0ecc21b4fe093b9145e3ea76d230330d8123df827403fd7f516f980225d6bb38813d99268369d982e840b90584cb6e413b8578992138cf05f2a80097062b50832b648078eeb91fa5034040125e4e0721a4d720322338800025b348d94970d2c83d98e4acf2cb00f1281ab1db267694bc9d982365ce19240b491926b9afb08004b67100692fca4cf27641ed887967b7586d731b4002bd6865ce130325eaa83caf338625cada6995ce17300a0102b4289d000025c26b73102854c4173018824280419dc42b428004c18324265c0815a145260840b42c0582b802a6231048cee5a20de86518393800260c192800b968b60e4e84a1414a615020b2d514a1e9c39a6b520ad10007a14263b4e281502bca83caba62be97581dba8515b9f3a66a00ae39958a18d07d635259d41e42a740a1ef3c75cd9ea7b002d1cca38a9b43ca66c09682716a9adae6f00410b00a851da701b890ba167e87a90eeff7442d3c1c55c35433e51ce6b43b780a6b274769b8351248c91de7a00542b8189fc322c4122b4048040134e5407202583495965987b65b680c8369230019c926490004072300c82d21232046d194b2e4c051fa5034cdb7a5e5a006724ad246048bd1a2d44b1044bc10b1ec6c1ad3784cc3b236e812819a903b2dc0aa498fc84030072b5bb75680b241181a314a4f6649a0da7666bfafd20714bcc82614a7884760d47002648400224fe19160d5109108048bd1a2d44b1044bc10b0ec8c7b1b06b52819b784cdba04ad6edd5a4b702a40e9181afc842a498492483006098529e200b,
  0x18c0c5231a18466408e0ca36442d494e86d3f20a7cfd17c14285d5d54545be6008975aece2043e06780acf5849176ae416132db904ee15e38cf05f2a80096187e120ec74a22aa18c90e28e72a19abc052e885bb4dcef3d002b8aa4f06e7713610890c1863d9912de960ce72d8003f219164531255286c099bef66ed0512de533ae72d894ad9b6b30491c62918d0c000fc244f219168c3108b31102ee60b78e270368c0ca6e648f91a6484005c2427ac2102ee60b78e270368c0ca6e648f91cf1470f819e02a779d245da759c4364eb182bae96ae614a6fef815bed9e475896020fd6da7e7a576a560774c1cd6e634f4385cc0280416da62b42c205a27402e416132db904ee15e57551516f980225d6bb3880992117caae33c00097048328c14336d0d52c19338dd340025abcef3a0fad6aeb3a84385ce81442e02e77f001d4b0861d671168b0c10c188dc8513144806588d845c6d1b1c9c0d56c209ab2d77302803d381b2ab1d373247c8d681f9e3ea6f868ce0d6756299513242002e0acfc234a1610d93871473c50cd5ec2a740a1e75273d3dea7b00279d4b1828da7e419dc8a2f1f460661b0247bf2baa8a8b7cc0112eb5d9c4048bb4ea959ecc9341b4ecc174205ba6d720b0996dc82770af13242719e0be550012c30333bb686d3f82cee45178fa30330d8123df8766106e173d99268369d983a694ba102b03c9176add36ab4c1d52a325eae416132db904ee15e57550fd6dd45be6008975aece20264845f2ab8cf00025c182c562cab984a386bea1f0358d3cf0157330c8eb13aa540056,
  0x1af00c1a4904c28900d53d048eb46e3bd873b45c6d53120002a89189cc727844aa80c1a4904c28900d53d048eb46e3be7a9317024628e63089873b22ac0ac102db41f95462c51101843c585a8f2cb49171b54c48164e0041e89189cc722f540183492098512158a7a0b71df3d498b812314731844c36e4ac64a9891bdd268099b5e22d47b1628880c21e2c8b8d9acb4000551231398e45df95407135804f41400582a043fcd0272f800504a81056a74973455541e510715b4d50cf8009e5a2bab75002854be19320981066090ad0463731381d581d935815ba6c005817652b03cff4f2ad302942195c20083d709434812b867484dad84032052e416375004cbc001a2ea07470ca463c8f7e2e8407661add3632052e416375004cbd0216405804c0713d042a043fcd0272f8500a19321982463730d532173356076ac8d56e7ca00e2be96a38abaa0ae7a78a50865708020eb4ae279184a58d1042c1b02f5134a1c0b01349cc0bd2747000017c309ed0e82a6853704c0801b7d6a0d249201a475bca9b8dbb0802720aa247088c39dc294eab0400e2b4506930000aa2471531207945965563cd06ab40fcdf0cb3ab14ca800584e21ac703074ea1f3806e255a1dbc0530b3f4e4f9599ebb66eef3d002b90405160ec9f75c294eab0400e2b450693150ef61b71171b9c0d66acb2803caac795addbab48ec19681f233e8373b58c1567568ce0e6f8629950015c05159f8ea9e511550d4f361d6098529d571d8306e7715aeb0042bdac3684cdf64b0ec9286c4ad6edd5a1181a4598b151abf450b8128b,
  0x12803e18902ab3671663cbf52019170251b1f16a3e2d5b2cb488af061d85b4266fd697f5fa40e29760600e8164e299528e000041e801e510c1b88e9f5bd645a081201a576711d6ef8554a9450bc14b6ccc6113151a002c37888c25f45c5f38b3040b6b22bb38900d7c2a48eb7952885c0961d86178243c585a8f22bc1b4268b56dbf5a600e9bb6c18da672900d0183e709fc321b0247bf1e0293b3addb374f578f2970e9d46c0aad0ec674805938b2d2779e800348141c94ae82502b15cb6339f0aa2b0425ab86fad4b6b2240348a4785e0810038b2241aa75fd654f4123ad0164e2cb480107474f8373818376d8a97cb3a54332b0425ab82dac8900d94d910f132291d84220400d8b6223ad01ac66e0ea220163a39828b05938b2d20041e801e9c0c6d21844c5d0f138c0c184228da458e8e182258b625fd65b83a60d6e2f82850ba1f8745c6c000aa023a193e0f4e5212148066343046c8a32909d0d85c099ed0c5a895e085835b0023a7d165f0c112308dc863290480645c0946c885a929d0da7b98a40e2976018a2e8e000023a7d1660d6c42bfae2f6b11217b684d15a2b7e84a80ea94940801a9d5c0d6344403216400015400f371803a1c52f3949afd5874be10d4f10bdadd1c015500801811100b7184ef958c9baac7eb4092492d04018032bac01247225567b234706523218d0c22f5437ba4d01354c49171b36bc63b069c31e3383a29ce193846bec3c063a054366e3bbfdd829740a1630578ce5d75151071695005938b2d20e9d5433e73d25541e56d34d65a779e801075756cf09e,
  0x1188f11cc6110c112c5b12feb2dc1d306b7178b30e2600474f83d400521c69595f225b83a18a39835b6308a2f1661c4d0ca962d94008e9f07a800a9c3e256241cd3dab513f96020240395d9c213b88c1800a6169f21a2233848020134652051fa5034931a25d760721b30460027b48044568090080267ca0063e00019a4931a0d2679697e46d03daf0f2cf6eb0dae63686508ecb2b64c95241a4ac992ebbb1b10004f6608c6933cb4c725681ed807965b6d7ed52fb3b2047679632e4c00b13312b264dad840322b2e4160080ae824568fa30331618245fb19c19e2e70c484e2d33f4a46d22305d23ee2a39f87ced5cb6565cd4171c1506620909810af3399cc82b410600a4e07056a60b270a508657080069020b1317507255bd9cf855158212d5c16d644806915e0dfad30042bd5d4e6e6797ea40330bc12363f1644cfe669c0da6e5eb8102dee8bfac91d68dcb782c9c596926484001a2ea0f400f2891c305d339f0aa2b0425ab82dac8900d22bc1bf5a600857aba9cdce17828b2267f243ca5d20191b0291b1c19a6c164e2cb48003483d003ca2470c08cbe5bdd050e99abaea2a00e39dfcb40fa7cf8740aac58ab3ab1de045007c3120556694ca800055003ca2471e27d39b9d45d4285a07dd33559d5962c550072182e2803d3e7c87e1caacd9c29a170173bf8e8153ca5c6c0a19a6d6c205cc74eefc05938b2d22995000345d41e09400f2891f71102e65eb78e268368c0ca766691924fade99210017507a007944306e23ade2874cd5d75173bf9401c5a07ce8154f9f162c559d58ef02,
  0x195d9652b62bac1882222035871363d8c92b5239210c186f10c149045c6d13178c0c14eae88805835b90b20005a7c23a353e0f50219169c9dc56fdc0bed9f2c19960212bb2b1045295b15d60c3899101a860c31ec6495aa262ede21c606117c14285d0d222c58a5007c3f0e8b8d9559b381f3a66aa00e27e7b581dd6dce640919dcb441bd0ca2a72591c900a1ebe4345b1f94ca800830aa98784746a7c1ea018ab8a2228a1d75173bf9681f3a05567563bc080078742c21a44b13704cc41136eb0c74730e26bc108c112860c2fc5e898bc44031818306b6004746a7ca64537a2c4317af9131100b7ec63147306b6c61145e2cc389a1952c5b2ca8672dc0bf056fb6796021295b15d6044069247cf90d11c90a725802985a474f817381f020528713a0e9c39820b6a2d684b4c010615530b63f19cad5329b221e26c21131d1c3044c5c7ec5b13704cdbac2f042bf17c4402c11f3e4352d5c37d6a5b59002988e9f29a70491f2aa1782004e1bd2c7c2fa2e3f0eaa68aa5a04505eda1344eb8ddac8014cde882fc5eaa5fd7e1782a40e22d5ba5d828e000023a7d386f4b1f0c11f2c48c0d2c0408af02db59bf5aa80e58001a7a1e20c62492450080600caed113a0c124d820b612249cdcc010615530f08e9f07a80a2050f5442e04b0ec30bc10b51eda1345ab6dfad30074dd1e8c4792b123e4344523820065b698349e00a623a7c1ea002a7109122be178216a3e5ab88b224900d62d897f5923ad0008e9f4e0892a183747a3394d925ab861088900d62d888eb46e0e98e8e60a2c001ea0028892a,
  0x196112801e7c42a71171e0795f4e5699ab83b0b016b2e60a98800aa0c568c6ab48c68603004c66402f4523832be10a36442d492f6b0c1aece86cda13451573f8837682a6854760c4523a45fb17c14285d0f8180278de0486a1879a2086ab3863c670600052c2893c224721b255bca95b0b3f4e4f8c3b09181b3d919ddf8da13115e08e5d37eb43145b7682c000a994f1063124920c018249b04b612d7e1a0328e721f383c052ed9ba7abcbb4e9e52e36050cd30aa0f02c9c1d3aab69b5a1dbbcf40083d020434ae5615cce650597aff5f80068ae1912d7e2c7fa7a0269190282c051ba68326700050690257b1058ff4f404d232050580a374d064ceae0f2ae92e6143ae6ca20e2b69aa19f568775973054c46209195c89f9bd086eec14d74ed4539bc4e06771078ef0816d04a10526820060d5dba5ff03a38d52c760a9e5fa7580aee3cc389a1830898bc60600b57c6e4317c14285d0fc3a2e36ef3d0021939474f922f82d418ef596e0997c896fd8c628e630898b65950ce5b8194ad9b6b37e0ac880d7db3c8eb12c040aed1820b6124f249240116474f984f82d4181abb15bf702fb67cb06658084aecb295b15d60c4111101ac7b19256ade21a9c96472430e26860c2262f18180011516474fa34f82d02d5f82850ba2c7787e1e70a286911d34a56079574c0694ab03ba20deb675a19c8380658d48366e790a9d8297bcf1e33951115f21a2d8fcf29757a69ea7b779e80106155306e8e8d4f83d40315708a2d8293612240400c163e0041a985a474f83d40064e1442b7ee05f6cf960ccb010,
  0x11722030913bc3f0e8b8dce1532a19a1e572dc0ca56d3f99bf0564406a7036fb6791d629b9796020f90d2e0405b1faecb14d6e848085c0883cb2616cb804ed2013957c2b411381c112e9350300160a2a6ff3412492992117caae33c0020c152b0351d0c252da0431383c0521e033b66e1d3aa78395a1da86355d74198246371d006e1b53d0f18a75747863217ca8e6cea1456698e7a4aa83d45294742ca9263bcf40006991d110572b02c70780a43c0676cdc3a754f072b43b50c6aba5c0d9ada8256cdc9de7a6b9bc00645639ab0a290be5c6620950190677407cec0032486ba5c5748612a60e9f82ca5a31ee0e7d2e00151108e85852ed373c6721a83288391caa2866b161827cf8e894c670677814d59650079559a797ec6e42ef3d14ca8009ca46890786bdd3436052b83c334aab694740aba2527781430ef3854a1e573550a2dee720a1c5f26f794a866800bcb7028587ca56cfc159101afb6791d6258083e4345b1f8ad044e0712d78e013b94b6122b1358100163fcd0ab32cfe4903a3aee3c492495da30416c249e833638cf0003c0d1228e06d320c150a2ee2f1661c4c013e470360c5a7c21e560f2ab34a2c59c0d560449be18a654001e268e886ca452ed373c6721a032887aef3d000f106155327c8e05500381e941d6b43b0e01ab2e60d9b8c445760a6bb3f78ce5443da094010030f9cc1a528dc867f24779e800781bc18554c48a381545228da7f339dc89381b46065372f47c7570205ba6c640a48bf46e974c908013c1a2e8f326048c4782f454ad52be5521e2c2d4780014de,
  0x120cee45178f802795086062b88dac034924923ad018036e3bc122161c4dbef643061171844b7a34309cd563320470651b229d0da7e418be0a142e87c0d53128ec18013c4854218440c02ab81aa21e6a84c2bb44004e1327a1b3c829301c4d6012d7900163804eff4f40cbce52d8c81412058d538e33c0009c365cbea7d5a1da80395d7428e7266093c0526572564e8ed375086e1a83507171c77d14a4a92630db80c01cad6edd5a02c908b8d919f53863ac60aeba31de0519c1bf5b751848249a63703bcf400869589d3c134153c4c308a81018028a50217319301c6409054ca4b5419dd0aa0f57234ada2b9dfc334aa8038740aabe96a39b1e6015184800ec4e131893ceba301432610ad4c540814a0606a0260386c0a25af46a990b998004e132b864ada281432610ad4c540814a0606a0260386c0a25af46a990b999591a19b0d401c57d2d473675415cf4f584b13f37760a6ba76789c0ef027eb6ea309779e8010d2b13a78260fd01b8c277aa6252b5bb75680b2422e36467d4e18f19c1d14e71db83504ad936b5cde008695a78fc0fac258ea533b05c0918a4634308cc811c1946c885a929d0da7eee8be0a142eae9d8366b8edc1a8256c9b522fd87c0dfadb6b9bc01060f958f33ca8431d440250399ed726a04b81114020c2df15a20be55000989d51848da7e41a8a2277228bc7c5408460667ac214a05231e26039720b5d51c9ec10997a04315ba6c640a25cea1b0247bf06a961397c6e9a0041ab8180a9595e0d3bc1c122f498b5183148cf06cc25dc68613b9145f05198ba30330a,
  0x19e1d8141b4f9588907b68389ec126a06042c14021fe681397c296b80da096a315d520ee10b98cc81233b968837a09420a4d1ba5d22fd004f0f30c0506a846255026d81e5799d5b6a0c01400365505a0014b58b1fe9e819a8640a0c0146a990b99800360a4015b6a13b957ce12c9381c0e9313580e33c002787925406d0918d0c060ec8cc805a922bb451c199d0da082d46d627e41a8a2212850c984540814d9d4e4b8be0a142e87c0c013c4857034798609a0c0bb38de82e3a29ccc4120f018cae70e9d6b43bacd31541e56a655e6733990680a0c014669e0a9a1fc2c80c981e597009e06c172af89d09a859e9e870b9806e978be0a142e87c0d4e4ba1945c678004f1215c0d1e618268302c53672c2ea4c12020d53e112e8027879074064c308cc8236914706460ec46c885a929d0da7eee2bb529839004f1215c0d4322d065353aa167395086e1c03514a5417a07dd40c0195da20926c105b51444250b0f8180278903cc303506050aea80917a346291624c492498d0c1fadb0600e332016a48aeb00491d1c199d0d8895446d627e41a8a20540832b84528405938013c483aa19164f570302683a3450e7a4ba66aaa0f28038afa728e7e00752b13d5daf48a7436460667f0c47bf0013c480c8ef5da4b9850aa0f3a66aad332803816662be9ca39f99dd15caa1d670b18282c9c009e2404d508627888183241dd5541dd65cd5b3a988241c0319dca1f39d12a81bae1e02a777e238328dac0027890a84313c440c1901474ae55038a19f28e735a1dbc053593a3b4dcef3d0013d5c0dd706d3f,
  0x151ce5e029769b88b6d6fdd51efc3b2b68e00779e9ae6f0006e187805414dd989e2b6903861d86976018a2db42695add80016ed048c0d883194ca72492418030493609729ce1e1c2e85c04e815a09c43e6d6c095aa6b22db5bf75a3801ae6f0006e1878051d95a0227039a6d926a04c01114020badd13a1a997215a16102d25a8e0ed22c29a82710f9b5b0256a9adbf759ce1e1c2e85c04e8152f955ae6f0006e1878051da09725a370744606b06b4495ad04e245b687cdad812b54d6d737800141b6fdd4d014b53f858acaf406d0eb800dd2f036092c8ccc11802789eae93cf3741ea3e413f9246060905245c792d5c1201a47589614d39c3c6f090e1742e02740ad04e245b687cdad812b54d6a39cbc052ed373e4345b69c205aef3d35cde000506ced041541a990c6f1e2e564940cd84a58b8f256a996ae1beb57c868b6d3240369add840b48eb12e0460e842c298c2d9140220a4d6900856820400c9d2a06db90f199a0d6167e9c9f0ef029be1a82710f9b5b0256a9ac8b6d2f955ae6f004f04d0d0506d3f2a00c418cc1ad03006de780248f413887cdad812b54d6d737800141b22db41029408ad0a4c074205a4b51c149a0801836dd07b695e55518487cdad812b54d70b3f4e4f94138b5cde009e098ec0a0da7c9c4495585b426612b5bf5a18a2e56b760005bb412303620c65329c9249a09c43e6d6c095aa6b9c9f2167e6b9bc013c3b06d3e4406db84cdbb0b7eb4c256b00032b5bb756910631181a0c019256409269682104530c6d25969504e21f36b604ad535ce4f90b3f35cde00,
  0x187e1d171b7db3e703e7c868b0102d8fd4e4b239229add0500cb80f068c4c2d925919a4026608c5682273ea22015c082074760d827f335dcc294004e05e93984dcc91f2317a4d6e9b1902800341b0560c082b4327a5a19caecb295b310444406b1ec6495ab785ea725cb7020a01bf0560d5dbed9e4758be434580816c7ec346535ba2c04afa865c078c522616cc44031a18348042b41306c13f99c5e3e4e7d528009c0ba3032b861527309b9923e462f49cf0a8917e9e02b19c19de04754a8c814354f8249a576880202361327a0d05869548ccc1192ad04e2600202264f4161a799e15213501c93d834f43c085828043fcd0272f8505400a60d9595c0d0a8cd428010a4b1d83514e645238780c0801874e40b28801601a9e43419431c0de82e3a29ccc4120f018cae70e9d6b43bacd31542a000d9595c0d19a0014a10a80c1f39874eb441bd69574171988241933994c6ae0f05ad6001b2b034668005284aa150e28e000052a9000153d4f6007b3c85229779e800f07609c4ee33c001c8e012895ae6f00361a81b0da6484004e2682e17419b000844004c266b2d000d86808844be5500180b80f0794ca8002a14018071183000241001d16c0008c01310178bd14be554b570df5a8b51e007c4294d388b924ba2772af9c259270381c0426b00225d719e0004a09404080917d985a929cdce2d5b9d0da7f24480651b589ee617f5faeba03264a8b5a903861d84cc122d042976018a2db42632b90b2b160005bb41a10dc8c0d883194ca7a294892490600cc6e02bb44124da09c43e6d6c095aa6b,
  0x119a61d75155079695056d36b43b57b113f37acb982a627609cc412ae9d9e27033b883c34840b6825082934100305abc1b2b9fccd38174dcbd70205bc711819430611f2044c5e30303ac062f820022a04345d418b4f832242171a1a048cae433b8a8437840b68250829368b8d0400e40ae0592d4c2f6fd8c1abb63089868c16026220117a4d7c8960d6e78369fccd38174dcbd70205d9602404801ee77225bc71181948c84629162d94b6d07e0c8dee934044daf125919982300059f08e9c9d22d2b27c18c51b3d8de8250a2e341003902b8164b530bdbf6306aed8c2261a32220116025835b5f50c5e939fc32795d3b054f2971b1eab6e7a1b90c81233990300519a782a687f0b18b652db41f83237ba4d01136bc606c118a45232100059f08e9c9d22d2b27c18c51b801eee93d6127cf8780ad7076b94e1dd2d59a60d014aab5854d0334f3f85903608002d393a13d2100ad0d8f516432a62c309ce1e3784870ba16598cc80010c31059f04f95a3cf0e73204ab43b33992b34c0c015556b0a9a1fc2caedd203261ba5cf0154f9f8eb0181b041e5970095cabe3bbf27b23001882c4f47c2cb2b6940cc880d95aa4925d43c5a2c309ce1e3784870ba17013a05633203bbf11c6f46c716c205c9b14e4b23ac65b817e0adf6cf7c868010c9e1e1754c83168b20b360fa72779fc9120197c868010ca6418b40b46238de19489dd1b229c0fa74369fccd38174dcbd1f1d7c868010c9e5320c5a05ae4d83395d9652b662088880d63d8c92b561a31bc2f160257d4318a4634af8be0a5b81850b9f82b,
  0x11c4e18f19c1c3270b182baea2b4a827e6f1db806cd75a1dbb04ed40dd65cd5d3b3c4e0d936988241e94195c81d395086f41281148e08018011c788d4fa0c2aa61d55c0a33510181b3987849441bd04a008018349f0816c156f437219024635599c280b37ce4ef0d811d82a797ecfe48f90d16c7e2b4141ede1734c0e8e354fd35ba5c07985b2d2011381c4b5e3804ae52d848acbb8f135800080a39228c3a2f8672dc0ca56cfc15cad524406bed9e4758a1e564924960200c0195da209268011d3e83169f138054156e03049341a14820b4280584b8832640b9a46a9f004069906471e0149133850481f454205aaf62565cd4171c15c015310006874815320c8e9c02a7c635585d3b334dcbe7c365c08277225bc7000ba9e23555683c0567b233bbf001013a1291e8bb41e02b3d919ddf88e3d9d6024b2333046000b4e49f0132242167b5b4a0664406cb702495abf056de17bed9ea72591c9058080280657688249b0416c25c466094acf6631d03576c3460b01311008bd26be44b06b73c1b4fe669c0ba6e5eb8104ee44b78e230327580c5f043148c6868f90d16c7e2b41535ba5c07985b2d20141ede4d602ecb0120212c8ccc118d53f0360a2e36000b4e49f0132242168e3d8adfb817db3e58332c042576594ad8aeb062088880d63d8c92b56f0bc8e4853ab8143a90b203e8a57b12b2e6a0b8c2a6288805bb5900408685a7c1d180bf6118c74153bbfcf297740a06c0a73d24669875d45541e5a5415b4d4fcdeb43b7609eba76789c000343a5615c1f45054eeff3ca5dd0281b029cf49,
  0x169b64c00f2eb76989c25af1c02581979ca5b0902d70c29e0da7722460642e6313a0e082d8493e0ee10023a7c6506a41381845c6d13179c2a63030950ce369196e0460097e0ae536416a31f6cf43cad84bb2c041f21a2d9b4aed1820b6124f83b862f1f17a4c240b5c30a78369dc8918190023a7c6506a42989ca98500a2943864c34e1c8a87f516b05cc70770c0cbc4b5e3804ae52d800ca13a616cda369dc8a7ac24606522fd3c055729c3ba58008e9f1d06a6b5bbe434004702a0d4c9f4e20a5a2b1cc3c24a20de86e4a0940c8120400ccee20693c008e055327d38314248a730f0928837a094010030693e86e4840b4c812338520ab731aac163e9c9de1b023b054eafb46115f21a2d8fe9add2e03cc2d969008568283dbc9c0e25af1c0257296c245681d1e7f245dc78f2fd0b9a46a9f26b000101472442837a0b8e8a73310483c0632b9c3a7533992b43b0c014375cacd302a65aed79541e56d29d75174111681f58b14a00c4f9f0aacd59d58ef029c0fa186fa1944144557a686c0a19a54e8be3cbf67f242d8fe9add2e03cc2d96900856822703a0f6f25af1c0257296c24560b9a6074726b01771e1aa7c01014724518451dd66995daf2a83cada53aea2e8222d03e9f3e2c58ab3ab1de04500656dcf0c3b9559a64094e16e63704105b092783037452299c28797ec6e433f923e4345b1f8ad0507b785cd303a3d35ba5c07985b2d2011381c4b5e3804ae52d848acbb8f13580af4d0d814334a8d53e0080a3922750511444c747316283004a2030878b0b51e2f49b0e768b8dc58613c,
  0x1a3c0858ff342acca14028645efd6dd4612576889d061731d6dce334a800ca755d46a004e829281c4d4092d7a28042bcce2b308002c3227098322f02864c215a98a81029409301c4b5e3804b032f394b61205ae1853c1b4ee448c0ca44484f0134db26007975bb4c0e834ac353585cc60032a384d3e3a090c218028a81015340a502fe161301d03a392ddb010a2ee3c000b2384c741a1392224241181a0a019155609254aecaa40eb1044c7b1aa684495ab0d18de178b012be448c5231a21a9d6c8b8dce048f90d16cda1205ae1842f49c44033c1b306b73b9145e3e8c0ca45394372000cb4c474f8181d252903a0801aa6840b57b788600474f819162d3e114a68d10c6f41285171a0801c815c0b25802840c8829d6c2b7ee05f6cf960ccb01094ad8aeb000169f12a22aad6d28939101b0c9c1256447242c60afd6d968200a01a7e7a57688249b581dc121d5da73ae96596a8a50eae0f538727435ab5335184ae41634a393d82132f40858ff342acca272f8500a194e40428bb8f05cc75b73800cb4c474f818914e532b03b5507abb5e56d29d75174111681f4f9f162c559d58ef022803218772ab3670247c868b63f5799c566183b86b6e73cbf40065a623a7c0c4886538730f0928837a0942102d0400e0ab7058fa0ee1a1b91f21a00196988e9f030b53812158163e9c9ddf21a2d8fe9add2e03cc2d9690089c0e26a0450081598430050a9a21b027f0b207473b05496ed80851771e3cbf5209c13a0e082d8493c6a6b0b98e0ee10023a7c7432834ac050c9842b53150205281260389e02,
  0x11742cfc9eba07ced5c1dd6698aab5ce4f4153443e06917e8dd2efe161e02b0145cf646777e05cc75b73c0d824b2333046f90d16c7e2b41535ba5c07985b2d2010349f0816c15390770800ca7427a3d6c50a029810032cac416480041018769c07a14475a942803c0400c164b531765ab86fad400f8064e03d0a2245c923c2582806a62e834924806c58604555c6e312b54a2942878ccd06b37c34305d393d43e06917e8dd2e780ac05170b2cc6640777e239386f79200268587bf056fb6791d62580818dc057688249a1731d6dce4b2333046f90d16c7e2b4141dc34d6e9701e616cb480400329d09f054e28517189a0d634309be1a338386435473fae0eeb34c555ac2a687f0b2727a808106e9d0996174205ccbe2f1f5bc713417460653b3348c927c240b98eb6e781b0496466608c4e8337bc9001342c3df82b7db3cb0102bb45f21a2d8fc568283b869add2e03cc2d96900800653a13e0a8e4e0eeb34caed79541e75d455b4a5a07dd1294f9f162c59aa8567563bc08a00c37bca187745c6caacd4004e70a942c3e54ab7e0ac880d7db3c8eb12c040aed1820b50f2b8493c92497c868181d2d8fd5e67a6b7430052e03c2a6830b65fc2c6900a06c115a089c4a808527f243cbf5201946bec2e6383b86b6e7001951c75252184c08a6074528115a141a4f2603a102d25a8e0a4a83b85771e8dc867f2480851201946bec0065471d49c4a6e308452b1931628c7471bdd2880c0c0126808a1e2c2d478bd268b8d9b5e316184f0993863c67070c9c2c60a9f9ed60775da73ae96ae0f2b53234,
  0x19be1800769a288f10d630142a650b98d541e320495b4531b804e8327a083261820b4543f84b4ccee857d38015d830ca985b62c79746c481127b23952acb010471bdf21a46bece8152bac000769a28a0c78865308a0b2d2ec61199045c788e37be4345b591201a472402806095da35f71bc24e70f0e17436530b809d02a003b4d1d01e831e2980c222c97741284149a003b4d1d01e831e2980c22025776a562d86e97001da695d80050f2be5123e413f9246060905245c78480691d6b39c3c6f090e1742e030d949d02af90d16da70816800ed347407a0940061120d4c3c2ed9b3853150190bc2945960b2416562003b11c3d04a04d56f357411162c550072182e280313e7c87e1caacd9c2de17013a05400a23b241f12b9a1e0882e87a921b868bc5a6c35432a40076483e25734854e16f86860ba6c35859fa727c4f57a1f0375c00015d3b4d158795b426a0a813a00004eae92d390e82b4452812b410980e5395c96daae106a3090c9a84e5f099627c36810b0296b5d2aa77228bc7dfe9e5ba6d569846064655d86c091efc0b98e0ee19eb0972fa001949d00480d8ee575c1201b2c1991557297c4ad526e50a1e328b8c4d06b1a1811d6b37c3467070b3f4321a9eba28e7e1f3b57076780ad669877862aad6334f054d0fe164e4f501020dd3a132c2e8413d992e65f178fade389a0ba30329d99a46493e0ea3d6c0d27c205b054e3e4345b1fd35ba5c07985b24b2334804cc11c0d822b4105cc70770d6dce00329d09e7ab23094b2819c5c792d5c1201a475a915572b54a1e33341acdf0d0c,
  0x10b99958b687c0dd70048bf46e973c11001343b5760c441d30d18bea18b0123148c6886a75722e371100ce144c1b04fe67178fd28009c0ba30334171d27309b9923e462f49c84b862094f2e8653d40d821f3b19dd0917e9d52a32050dd2ef90d002bb063c8d13d4c061689e5c488c1d91a180b52519904e86c8e124fde6a725c5f040a7ac285c132c43498ba104f584b97d546124f3d50dc8640918dc0576889d06092699dd000aec186c9087058e8b67f27961054924460ec8d0c05a928cc827436470927ef35392e2f82053d6142ea1b921a4c04934c812820b4c66284a1426580a2f854085d0827ac280b0052815cbe8980e2780896a869b66a27f3003c48072eb74aed413a18427d33ba122fd87c0c2e663aa556e9b7fa78640a1aa646e974fcd1634f730a1d34a562d9d7003c11000769a5760d4d54048c6e03298e082d0b01612850c9842a6515021541e14a055b45260389e0225aa1a6d9a89fcc00f1201cbadd13a18427da611066953a054cee857d3800769a5760c78220c22e3c8cc80900d471bc8e480500c12c8550795b4a742c81abb22911f21a2db143e7657d38669546bee37849ce1e1c2e86b19473f85c04e815001da695d831e298445123e413f86c6061171e1201a475ad04a1052687ceca39fc6f0939c3c385cf90d03576003b5760d0a86530b4445582590102bb44b2b1820b48c0d8493c924900418b44406aee41181823a57178b4fe480c01a1952902202d772a558248f1bc24e70f0e174358d0b809d02af90d000ed3451418f14c2d114881c4f9f143359c0d5d129,
  0x17421e330bc2854ca334c2a83cad4cabe9d3966950185165cd088774b41cb84724034a5441bd0ca20a5b002ba353ad020aba1bd0dc94529190240c0198dc00926c116c6774002ba35a00296ca686321f21aa6aa0900d2291c10032db4c1a4f23ade102d0f9d9541e56a655f4e85e1668443ba5a0e5c005746b40054116c02270bc300569b642e633003cc8942eb744e860a9946698002ae134d5459184a5940ce2e3c95aa50f1985e1672cd2a030a2cb96ae0001e9a830884986be14c02270bda6d90b980c00f0c4b850082eb744e8615a140032849929a94634d5970c17140190fc39559b385342e02740a9dd2c344a1e4b94171c15c06209195c2596902c9c1f3b19dd0a39f802bb072e5ce71699fa5060ba47dc5769d1b0283e7651cfc164e82b8282e331048cae133ba0f25c19a61541e56aa15f4e005760e344a5ce71699fa5060ba47dc5769225a004ccc1aa642e660f9d9473f059382a6282b8282e331048cae133ba0f25c005760ead545aa02041ba742658000515a4a5da48b0bab7848084d60402d4354c85cccacaf27d244b23330470360938b8eb800dd2e1f3b02c9c5969054c50570505c66209195c26774002bb073c9714d0b3f4e4f8777fba050e79a0003c0a2c41280ea4fa494d0b3f4e4f877ae8cd309eaf2a83cadb54f58501602e5f44c0712d381f3b2be9c0b27165a41531415c1417198824657099dd0374ba45faeb80002bb073c938b85f0a2f84c0880b005281260389e5c2db4c56850693c96a3840b60a92a6aa1634f4fcd1fe9e5ba6cea95730a0640a74d286a99,
  0x17e1d85e640918dc0274199dd000aec145ebb0600c8aab059b256a92c041f21a2d8fe9add2e03cc2d9690085682270be06a05da767b2325afc6c0a4712866953a054f303870ba1aba9cb34a80c85e150f1928b2e684457d3a0e5c1aad8124d13a0caed10b98cc81231b80cee8005760a7617a98900d06aec8aab23ac656a92c041f21a2d8fe9add2e03cc2d9690085682270be06a025afc6c0a19b0dcf4f5831c3e7657d386ab613a0caed10b98cc81231b80cee843c6672cd2a030a2cb9a1120e5c005760a7686aeaa614028a50219179301c0013058644a811385e2f0c0149e7a0b98cc81231b804e83822ea3383860ba1f033c054eab619a602a6585e15541e9a1115a993ba58cee857d3a0e5c005746ab6c24385d1a184354d171e1201a0d5d915564758cad5258083e4345b1fd35ba5c07985b2d2011385e576889d07045d0acc319900600a8e2505cc6640918dc7405b07cec677421e330bc2854ca334c2a83cad4cabe9d3966950185165cd088774b41cb800ae8d4eab6c24385d1a184354d171e1201a4555cad52f90d11d6b4d5416da60d27c205a1f3b2a83cad4cabe9c878cc2f0b3966950185165cd088774b41cb800ae8d631045d0c233208de111c6f870ba1aa68b8f0900d22aae56a97c86a9aa82db4e102d82ae81a52a20de86512392014b60f9d9541e56a655f4e43c6617859cb34a80c28b2e68443ba5a0e5c46bec015d1a9d680b6c24385d1a184354d171e1201a4555cad52f90d16c7f4d6e9701e616cb48042b30c66404e178600a8e2505cc6640918dc0274187cec67,
  0x14f5195f4b51cd832643304aba2f001d84c4e320c9cc6204441d69ca5aba8aea142b234e99ad745e001313864e6509d9ef3863c3270b182bae8c9f75965a40b274185b5d17800ec26271d5226284512085c96828dd41388680c1d3a87ce15a1dbc04f599ebb66e9e0e28e2ab5abc385d0d225745e00131589c643c39a14189e2820a459682a5541388680c1d3ad6877599ea78981fa05745e00131589c640c4f20b0d220da77229eb0918195cbe922fd1ba5c008e9f138f243121d49400474f84c65120089c0e69b649a813003c50082eb744e86a610c568525a8e102d828be0e5c005745ee33111680a2058f91f209fc923030482923784870ba1aa68b8f0900d22aae56a97c868b6d343c648eb59cb34a80c28b2c3e760693e102d828be17859a110ee4383970015da610c487525191282743530873f860cd388f7e4205b0517c1cb800ae9dc868c610e858095f50c629117a4d835b8d10e78aa8bc7ceafb45c6d186f5392e70a2050f682e331048ca1d7c8683e7633ba1473f0693c56852db4e102d828be0e5c47bf21b029fc30f2975da7606a01b028669c1aad8015d3bd3086050c9a82a5f810b04c0880b005281260389e9c0bb29fe9e57d386ab625a8c5685840b60a2f83970015d3b8cd382e859ee1f879c28a7f334e05d37329e2aa9add460657658a0b8cb80f48850240431048c2d9800b0ca7a6900a06c10f9d8cee825a8c1a4f2db4e102d828be0e5c47bf21b023aa542eca7fa795f4e1aad8015d3b8cc9e9c5040858362bc0580ff4f1301c4b4e0ca18919213cf53e121d4948f,
  0x1340500afe1605cc103608a0104e848ad10001340031513cdba7b980600e900022bc0172da5d81bf5aa09c580010d01a20a756d343a7551ce43e70ad0ede027accf5db37ae8bc007613191cc080c27c00d32d28a102d83972727c4f57034060e9d6b43bacb9a82e331048cee50694a881b0f9e69a4532892ba2f001d91d3e131d6081b75965a40b275745e003b4113f072e0de8672a0b8c380631170375c84a149e824fbac54082cb4852840593a0c1b480651afb0f9e69a45ae8bc0076474f84c758251036f79c31e193858c15d73651071427627a08540814a120c1b4fcddd827a29cde27019a55cefe480651afb0023a7d4c131d6081f3c94684370506e82e35799cc4120c4b8cee215a141a4f840b4ca243cbf63721480651afb0023a7d4c131d609448306d8f397bc3270b182d14e6eb9b0780ca20e06eb89f75874ea596902c9d5a1dc185b5973415c1094a18852a13b24032e77f235f6334a9d02a7921994484f0134db2fd3c9801e2403975ba576a09d0c213ed745e003b23a7d4d22cf6b0a70f9c1e02751cf1db377b0a53d0579d4960b656d29d02875a72220160d829400a4e605e939e114124d821728ae584b8832643304a17018dc85427673bf866953a054007613159f84e321e122621480c172d06a9e82710d0194eae90be43a75ad0eeba2f00098c8e60c02220ac5107ab0a76e308452b1931d1cc58a1bdd23004a20306808a1e2c2d47a2e366d78c58613863c67070c9c001f8758d0b9d4b05b4b41403a09c41aa70d0194eae0e9d43e7090be6b43b7809eb33d76cdd5b45,
  0x10803006680895d600923a2e366d789124b3863c67070c112a6251d832c60a1bae4f6649a0ba76660b27165a54572d745e009fa35d50733a78220304c281a4953c40910822ac0ac102db5aa1588bc7e7b324d05d3b3305938b2d20c9923b06a2b96ba2f004fd1b073386a1822622ba9103608c8144e218dd2e35359e02a7514a7cb8ad334185a1602d15cb0971064c86611415064b40054be260dd745e003b23a7c1b63ce5ef0c9c2c60aeb9b28838a18d24032e77f235f75d178011d4483ab13c7514b1e72f748066193846bed63053a055d7363ca728a73510703c0650cf83a75ad0eeb2e60dd70c4124f970cae1830882a5f82a0c4c1bae8bc0076474f8cc221131628c747220303004a1e2c2d47c58602f49b0e768b8dc6e433c1c4e18f19c1a40330c9c235f6740a9e5384523820060b28ac60b1d835086eeb9b514e6a20e0780ca19f074ea1bae568769f14d65cd417198824650e8349f0816d348a152fc1506260dd745e003b23a7c668308988ae450d4d6757dc0d828c0c93886917e8011d3e0a5603e794e1c03ca27809e727c76cde9a450693cb6d3840b60a831306c0076474fa0d404f8a69aac0f56876af62565cc1531188246714c1d0817304f06d00160a0113b913fd3cab4c40d822b4123032320513886917e8dd2e35359e02a750d994495d17800ec8e9f098360073cd13c5586168aed104936082d0a01612e20c990007613190683680cf42d06338a5042a04138522943bf5b74e1cd44f2193219824637015da3040dc0428797ea40328d7dd348a6512000ec8e9f098ea1b,
  0x13b23a083206925704555cb0672b54802708694118b4f8148e01a4fa10a6102d828ca182358c14375c3abee7b325d081732f4d05d3b335bc71181948c91d700ae8bc008e9f9e61d064f08c0a1932054d0173019824fe160a010653d40d822b41404a84e2618dc02741800e93c3ca7a1b05190389e7a26a04c81214020c6621397c282933b88568580da2102d25a8c6e97001d278795dc183542820a454ad495745e005d8d8354225400cc1414b88cc2a840b6036856a4a0a8325a002a5f1359e86510508e7b325d081732f4d05d3b335bc71181948c906e97ae8bc008e9f9e61d060d43046790c9920368330489646329e9982327426a0f413a0caeb0a00de082d224228a528493c92490600c136c55d30c6e6ac0eeb675a19c838060f8a4eafb8bc7d181948c927b324d05d3b33ae8bc008e9f9e61d060d430142301826140d24a9e204884114531d83514e6757dade39178fa30322baa246493d992682e9d998011d3f3cc18350c0507c52643304830050a8c4ca7a81b042e60259009d09140219ed731b804e832e03e082d30b7e124fa83a818032bac0124700238e8b69e1e60d0c050a83e4514b5aa0ee2d040aeb0224461a228ec1a8a730f0183a7558c14375cad0ed3e5cacb9a0ae031048ce1132b84b2d20593a2f1f9ecc934174eccdd7003c054eafb4606523249f06eba2f001d91d0708b41f92c2d040aeb0224968a73004f014585807e390d110004e8304936085c73cd13c110c991d7003c054eafb4606523249f06ccae1001d91d0733845dec36e375592b193f5a049249bdd25a,
  0x1a6560775b73990375d17800ed05831e02655801e46e9a0c99c4e83004160c9e86d455e330691556492ecad5316184e6371b8c22942878c802310a2d3e08c6e534d4642373bfa1a3285c0466953a054f21b4f8011c11001da0b063206c960a01a98ba0d5d9201a4555cad5316184e6371b8c22942878c9bde53494a0026e9a52161eac0f3f056af4d3ed9e47588d8aaf90d16021001616c7eff342accb4d6e8500a5c0785cc0616c8a010d20140d822b411388919904f646092689d065768864c8660918dc00047c160c644f1e2150d192ac88bb959e018037c868166c2c040b63fa6b74b80f5da74c2d91b029a40215a086a990b9989c7656469401c51c556b57870ba7b23049344e832bb44c6e0ae8bc008f82c193c7819429cd0c11b6df8c9a8c24940e559949e590a0149a810b980924914020180315d5017673ace2142e8686d630587c0dd70048bf67b2347044124d13a0caed10c9928ae533048c6e00dd713e00ae8bc007682c18c8790d8142a680b981fc2c1402206c115a0a0254271104e832bb44326433048c6e0004f20a644f1e61a1b0039e68092689d061932198246370000ed053227c006433048300031b804e8304936083232b9eb43baccf5cf344f08e0e1187a90f0158bc7ceafb4606523249f06eba2f001d91c1133ab83c18972ad50274353034f81496da6475bc205aada53a050e79a3ae006573d04e21a03074eb5a1dd667a1f383c04eed9ba1e33297c1b943341acdf0d393e22e311a18467070c1742cfc9e11c1c22780a9d5f70f5245e3e8c0ca46493e0dd745e00,
  0x13c84e1a1b4f970cae114a111c1182802ba2f001da0e134c8d17eac8d12a88e77f235f6334aac03ea00e1d02ab5a8abe96a39b1e600ea0dacead3d91a38220b27165a5451086eb89f2e414006570d745e003b41e1a1b1dd65cd5b3a988241c0319dca1f39d745e003206a8a21a62a9b1581dbf5a15b3a968201c0315d601f111124b1d8306eb8b182d745e009e028b09e75436881b1337decddb122628c498bf5a04924968200c01b6d6657580248e440c5143701b412d00152f8982717c14285d19904f6460b27165a41bae0dd2f0f81d745e0047c1d3c798604c1a475a12492dc7783006c38982442860c37dec896f4e6ab3d91a2e311a1845f050a1743e0719902a6251d830011e0a0d1e6194422060e542150700c677287ce6adb55745e000d0d82900a286cc218468a8102942245faeb8045f050a1743e075d1780279074f1e6182609e0a142e8b2361f0348bf4f0153ace1630586931d74627a0832614f800540832b8452848304cc6e013a0e7b2347046ba2f001da0a001bd04a63148d14a55184c68600c0193cb317c102ecf0a17434470f81a45fa7809aae989f9e86ce9581dd6dcf437205cc6640dc66413d91a3822092689d06576898dc15d17800ed058304cd014b5bf8590360c04a84e2609d06374b80279050b27954798688d764555830072b5482c97398da98648a50a1e333494ba694ac0f2bc666f79200268587bf056fb6791d62f90d16021501c96c7f4d6e9701f4f43985b22804348042b41138990c11c2e02e77f0cd2a740ac66413d91a3822092689d065768a7e7aab,
  0x114020badd13a1896a315a16102d8384e0a00001da9a1133ab83c18972ad50274353034f806a7822ada6d68775973505c6620916da667714205b0709c14015d17800ec64068e16305a10ddd736a2885441c0dd727b23470441a4f8605682e350cfab43bacb98c41233b8a102d8384e0a00ae8bc00763227822a6240348aab95aa48eb743c643e709a0d5e0279c9f1db370693cb6d3840b60e13828026f86860540076a03e13e0d0691556492ecad52f90d53528a725a1e2c334a8295b16181d02a1a0311d6b1bc21e6066573874ea1f384385d5a1dbc04f0b3f4e4f9599ebb66e9e0c466408e088349e5b69c205b0709c14015d17800ed0c0a91c88180400c1651a10de82e3a2884c41232888f0153ace163057587c375c470441a4f33b8a102d8384e0a00ae8bc007686278305f13020296b14a05574c2603ab03b279eab6e70b98c5685840b6028b4704496a38384e0a001ba5cf015ae8bc00763a19444d969008c00f27518badd13a1a981ba1b922c303204a73878de10c6e6870bab03b74cd61701add41401c3a0556b5157d2d47363cc02332047044cee2840b60e1382802ba2f001da189e7587cba4806a9c964724028060928500364555cad52f90d0349e5b69c205b0709c14010b809d02a878b000ec78744e22f42a606c1a491e11d6f345907ce7441b8349f0b809d02a4555cad52878b3e4345b69c205b0709c1400003b1e1d1388bd0a99400d8142b530c99206a0330486c0a25af4c6e657d2c6a990b99ab03b750a1591aadcf9d3355007147155ad5e1c2e85c05cefe19a54e815,
  0x1acd31cf49550795a663298c2c050a9a1fc2c81d1e02145dc78f2fd8684c6a0cae8bdd2114783400ae840612215ac230333d612463cb905aea8e132f408362943d3873516b168201933d745f0d09a3c1a350600298af082aa7a5a5d9602805090102e69801e6a039a7b54b0102bb444e83820b612e2461be0e4e33048140331b8c1250a0060ca150687c32671ba68973a8684c6a0c47834ec00005315e5a08020526015a204e830b016a039820b42b07a7b560ed22c040aeb02207e124f0c99cec00ae8bc014c579681a1f1b4fe113b9145e3e8c0ccf584918f2e416baa384cbd020d8a509065d86e16ab4c0c814374d124934529434268f068d4195d17ba42200579681a440fd4c28c425ce86a0c3b00000af14408362d83a12132e1454c4e5f0a31206185342a0a4d2291c10030594684378ec1a8a2132854326725ce8370b55a60640a1ba686a0cae8bdd2113b000014c57d0018181b4fe213b9145e3e8c0ccf584918f2e416baa384cbd0d09a3c1a3506002384453c0c305780b0123242603a7c1d279e8973a3aa54640a1ba68ec00478346a0c005315e0c328560476000021a137f9d8000074845f876000011e0d4b1d800001a8313f00210d014374d2b83cad0653422aba606ce8334ad6076741156dcf43721901a67710ad0b0816c1c2705005745e003b0006f4128514e608018796a0b241185329b23094b2b54c5c37396695018878c9459734949e52e36053a694354c8349f0c0ad0dc8334ac2e0274111901af90d534225b69c205b0709c1400003b2b4180227039a6d926a04c00f,
  0x10685a1a1347834ec000053064290a346082d2b0c60e841454c28050b999581688805835b8bc7d6f1c4606522158493d5e100c86c961f81a806c0a328767f0c8684d1e0d74844ec001a830014c190342c5606074ea4a47834014c9f1943abf19b695e100c86c6a0c3b000014c2587c734f43d4612280409d004a07134364f3d1d494640918dc7400f99cc82b30a3c1a00a6064361d0693e7f0c840b4669e82a0dfc2c1302202c014a045661819aa0e1b57840c81231b8e801f339911e0d3b000014c0c9343621250389ac0800b1fe9e5ba6c650c48c927c1d0f9cc1a52a20dc9e7a3a92a86e432048c61f33992066a8386d5e103b0011e0d0053033400fb4608a32b2e4ec000041832b6a1079204b10a31843a160257c8918a445e9360d6e34af9e2aa2f1f3abed171b461be70a2050f43e707809ddb374f07147365da74f297750a06c0a9fc31cf4919a61541e56d35433e0693eb43b840b6b2e682b81f21a2d8605661819aa0e1b578406a0c478361a1374844ec00ae8bc014c0cd00c61f67565cd417198824657099cc903350d4195d178015c198386d9d5973505c66209195c3061fc0cd467320acc2180c2bc2035065745e00a616c30a713a0c124d820b60ecea09c434060e9d547360fa2ab43b750a2b34c73d25541e569982c050ad4c96bc70094ca6d81979ca5b0902e22015c309835b9f90679588bc7ceafb4606522155784212d314a1e9c39a8b586a0cae8bdd211478361a1300530b6180c4b4146e13a0e082d83b3a82710d0183e707809ddb374f0703a7551cdab43b50c69d428,
  0x103a686c07002bc1424478344e059f8000065048286a0c19810003603c30ec0019810013f000da77229eb09181948c7974205c82c26079f810370b7fa796e9b55a611e0d74846ba2f000cc080e26b0096bc800b1c02581979ca5b2780800fe0981e3e8c0cc59dc919223c1b0d09d745e5704d4408000d4fc08026981c004f01364c0070034c0e7f1201001510203cba10001800e071081000240237698030017420d4a600c005704a1a98030009c0a7da600c0021020102658801e57420a8105732f8bc7d3417460653b3348c927c031397c28050bb29fe9e5ba6c64092587c321b578421a13ae8bd1e0d1a830014c018ba167b87e1e703e0500c1a3127038aed1049349ac0820b6002c83d22065e0902d70c29e0da772246065221584cb8ca1d2d860961f5ba6c4e5f0a0142eca7fa78640957840321b8684d1e0d1a832ba2f005327c035141d9d39c3d04e30e170680d0b8087ce07404bc04eed9ba78381d3aa8e6d5a1da8634ea1456698e7a4aa83cad330580a15a98a4280d0b40d4036054fe18af0816c30190d92c3e8f068d4195d17c3426e9089d80000a60c8128c610e8c412160257c8933b94629160d6c5e93a20de34348be0a795da1946142e489dc149087e1d171b9c28a0ecea09c434060fa29f21a2d861769d328767f0c068583a75ad0eeb34c550795a660b0142b5314850961f81a806c0a0c86d5e101a8311e0d3b0021a13ae8bc014c191d0122e859ee1f879c0f8140304936082d48852132e801e44e5fa80e49c0e0a0169e8783a109a810b980b6180c86c961f328767f0c,
  0x116c24070700c1400000013410000041400ce5782ab20e8181eba2f1a83282010041c02a70f840ca090c8084e055682eb20e51821ce04888000008001c43406005040201608000111000183a0f0f840001a0356e7e00478362e1100304007078040001f0847d18110045c22277684000f0080651e0d48844008c08cdd3c10003b420155782a12030c808009108871421051820009e081845402000640475ad044001d07cd9d40f0028c1008138145202000a8043bae8beb20e00568231a5682eba2f7381000a1080a1d2117381000ea07a049802000a4054c5503c015907525540f0039c080e27808960400130041e578295a0b002a81ebf1a830660457828004b025146604278084e055782800ad05a506604a600cca090042406a01b01c0103
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 10 48) ((List.range 413).map (fun i => i + 1)) 9 cert = true := by
  decide +kernel

theorem edge_ok : (10, 48) ∈ E0 ∨ (48, 10) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27703

open PEqualNP.Outside.L_lib_27703

theorem PEqualNP.Outside.L_lib_27703 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 24), (0, 33), (0, 34), (1, 11), (1, 27), (1, 43), (1, 53), (2, 9), (2, 30), (2, 37), (2, 42), (3, 6), (3, 16), (3, 28), (3, 42), (4, 35), (4, 39), (4, 53), (4, 57), (5, 41), (5, 48), (5, 55), (6, 12), (6, 43), (6, 55), (7, 31), (7, 32), (7, 46), (7, 52), (8, 19), (8, 28), (8, 30), (8, 42), (9, 25), (9, 48), (10, 25), (10, 48), (10, 54), (11, 14), (11, 36), (11, 49), (12, 24), (12, 37), (12, 42), (12, 58), (13, 29), (13, 48), (13, 51), (14, 41), (14, 43), (14, 55), (15, 34), (15, 48), (15, 55), (16, 43), (16, 53), (16, 57), (17, 18), (17, 48), (17, 51), (18, 21), (18, 22), (18, 49), (19, 23), (19, 38), (19, 44), (20, 45), (20, 47), (20, 48), (21, 41), (21, 48), (22, 32), (22, 46), (22, 51), (23, 30), (23, 46), (23, 52), (24, 33), (24, 34), (24, 59), (25, 30), (25, 52), (26, 38), (26, 39), (26, 40), (26, 57), (27, 36), (27, 45), (27, 47), (28, 38), (28, 57), (29, 38), (29, 40), (29, 44), (31, 36), (31, 45), (31, 54), (32, 36), (32, 49), (33, 50), (33, 58), (33, 59), (35, 47), (35, 48), (37, 48), (39, 48), (40, 48), (41, 49), (44, 46), (44, 51), (45, 56), (47, 53), (48, 56), (50, 58), (50, 59), (52, 54), (54, 56)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 10 48 edge_ok _ 9 cert cert_ok
