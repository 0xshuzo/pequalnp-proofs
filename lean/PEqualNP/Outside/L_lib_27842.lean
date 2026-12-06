import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27842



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

end PEqualNP.Outside.L_lib_27842

namespace PEqualNP.Outside.L_lib_27842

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

end PEqualNP.Outside.L_lib_27842

namespace PEqualNP.Outside.L_lib_27842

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
  [(0, 5), (0, 28), (0, 52), (1, 21), (1, 39), (1, 55), (1, 61), (2, 26), (2, 33), (2, 45),
   (2, 60), (3, 7), (3, 10), (3, 16), (3, 20), (3, 32), (4, 20), (4, 25), (4, 37), (4, 41),
   (4, 54), (5, 9), (5, 23), (5, 33), (5, 51), (5, 58), (6, 8), (6, 20), (6, 31), (6, 42),
   (7, 28), (7, 56), (7, 57), (8, 28), (8, 35), (8, 36), (9, 40), (9, 56), (10, 17), (10, 35),
   (10, 57), (10, 61), (11, 18), (11, 27), (11, 28), (12, 22), (12, 27), (12, 30), (12, 40), (13, 15),
   (13, 44), (13, 45), (13, 59), (14, 24), (14, 34), (14, 50), (14, 56), (15, 18), (15, 30), (15, 40),
   (16, 28), (16, 52), (17, 18), (17, 27), (17, 31), (18, 49), (18, 53), (19, 34), (19, 35), (19, 46),
   (19, 51), (19, 58), (20, 35), (20, 49), (20, 58), (21, 27), (21, 28), (22, 24), (22, 29), (22, 36),
   (22, 50), (23, 28), (23, 43), (24, 26), (24, 33), (25, 50), (25, 56), (25, 59), (26, 29), (26, 38),
   (27, 61), (28, 38), (28, 39), (28, 42), (28, 48), (28, 53), (29, 40), (30, 34), (30, 50), (30, 57),
   (30, 59), (31, 49), (31, 57), (32, 52), (32, 55), (32, 61), (33, 47), (34, 52), (34, 55), (35, 48),
   (36, 39), (36, 53), (37, 40), (37, 56), (38, 40), (38, 52), (38, 60), (39, 45), (39, 46), (40, 41),
   (40, 44), (40, 51), (41, 60), (42, 57), (42, 60), (43, 49), (43, 53), (43, 58), (44, 47), (45, 47),
   (45, 54), (46, 48), (46, 55), (47, 51), (54, 59), (54, 60)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]

def cert : List ℕ := [
  0x168e158b79a70e6a27fa693ee2523f9edfe49168a0664091930015e613381276408307eb820adab03b6b096b6a1aeecdb2a817026042c1b028626380a606a8f0c01486bd141d1ab180a9aae83f3d05ae77c0b9b8fa776208a37ce63de85a287f92466400057985703f1daa27f1949f9725c446860d612c5e1ed5861d02a7985b484919e6b470b4e1cd44f2778b580796390366354d27dc4a52326002bcc267024fe7b382a6a0435edd07f73be05cdcc41146f9cc7bd1de2d601e58e4000af30ae07fa89e608700a4a8666f7d4a4d268099cd806d811201ac01091ccebdb9560775dd9c08595b5c9ad67014c2fd2a400641f7c28380fcc9601e0500b63904b63a193611484ff24802bca88d1082c763f9c22e780ad88787530d863ed78c802bd1a3b1f4ef0e3c055b0253a985aea71a0286e9015021ab1813a44664000468ec283d9d0266d811a5f4c0109b828bfb81c6092a19ca4d273601201a4733af52826044b63a2b499f82d07df1f63f601e58e2e780a9d4c2d75b1ad6640061ecd43f321148400af2a234423b0a02a701bd17794383c205a700a4176e6f81d040000831ca526919caee12981af8426e0a30604737e1b026697ea903aa7611c57e00541aa58bc2399c6525e549f1318183604b1787b5619232600234d63a9873ae800802da01cd3a002009e97f2ee800801ea56aeaa80000a0802b4aa00002464cabaa800007f926a8aa00001da47a63a002005091a66aa000011a45922a8000040911e8aa00000c643622a800002290946aa0000066404d2a80000168a086aa00000061e,
  0x1ba0fd8c22b8aed8a6e1f0302c703bc5ac03cb1c80015e611fc811ab92a084704b9bdf473601a02648069adfc47612983aa5a72a647701fa102f7329a0c940a01835211b88dd57a6d5a1e02a42061d6183f5a914848122000112c3b41a9c406aa641a496011d84724ba983aa57e9bdf468099b56842382a646840ba0c940a01835211b889e02a75863504ad75b1ad661732b66352d8e9de2d07df580796390114848122002bc083fd388265824a866700a4a4d20096418dc724b8c22fcc8ce8e9839770a6a25178939da470053a340d482094f4f20af2e43fbadf4326f63088baf125b418b79790aa9c3984efdefada8e197765b10f2703569092c3169bc4daf0d68c28ec813f9eee252a693dea56004d2bcc2670251c256ac61b2a83d0586c0a3ea486a8f14208664000359750825170307e20299041d52bf552c33404c900d35bec8ebf38050e708a20de87bb830b60bb737c0e503396dc580215ea504c0815a66042c80ec97f73ad0eeb28295c70f8163dc61a825aeae9b2b736ad0840c1f9ac8a42a0801fe49001f9acba84128b81820298508219cb6e32981b00426e0a2fe02717d9a826697ea903a7376aa59860089381c5f779359cb8102f6e4b7b4801744a2e298d92aaca0859034cc07642a04568762748d75447a0b0c0127d358bcc41602d657015323fc922d14000fc18140fcd62c81a6603b215022b43b13a46baa23d05860093e9ac5e620b016b2b80a990528f1f030680a21adc6ea86c095af88920ca4fcb8d0c22f0f6ac3082bc3a056e43f3cc2eeb7d0c9bda4246308a33cd,
  0x112b5630d9541e82c36051f52435478a122a7912082f752a214960c0182ca119881d82a7530b5d6c33202048800af020fc78a8104c2308bf3237a4a60e5e029a7941de4d7691c01508c02ca122532450417ba9510a4b0600c528f05934680a770a46ea878e91b0258d185ab0c6bad9024419901da4700578107e209d4c22262df18e6fb90fc306bb8aec7c0c20a44528f53c88680a4105c86b71baa2ea544292db0250600daf8805935ab0c920c9dc293a0564fcb78e90f3118d26cef0a19901024491931da470057984083f3452c215fdc18296950cc540894c6c4e913d058fa9c96c14e4145ec00defa38afcd01323034daff24b0d501d52d3ae03fb9af0d6b322908015e3f5d14c2820a445b09dfc176f621e4a067618fcae392d82c1f77421bd16114100002bc733ea70672db8cae08c0109c028bd801bdf473601a02648069adfc47612983aa5a75c07f755e9b56842060fd34415b3584b5dd9b6550a991c085836052102f014c2fd2a3547dcca683250a0e9298db56301535028067a0b035207d3b9de154fc291484ff248cc808122002bcc2041f9a31a4d8142e6e0c98d8822180258f7d17a86e83fad0eee2bbacae05a28003082972ae0fd343293f2e4b888d0c1ac258bc3dab0c3a054f30b6909233cd68e169c653bc5ac03cb1c81b31a91930015e61338107f3825cdefa39b00d01324034d6fe23b094c1d52d3ae03fbaaf4dab4211c153234205ee65341928140306a4237cb930ca4b886b095aa9920995b31a96c74ef1683efac03cb1c808a4240912464c0057984083fd38cb7d,
  0x10db884e9ba3394f09d3ad987a1e03597a41b3e4ced169b7000ace05d8728e701eda7a9656e528705007d278e536d51fab1217da87d11e1dbcc11c18848091fbf844b20f2ab28469e0e3367ca39da58349570160205b73cc8692f9824e4e860c224ca8b649381d67b6cc6ce4d672e040bb78155aa57712dec76d00a848c0067b22404a58450c2651eda7a9656e528705007d278e536d51fab1217da87d11e1dbcc11c18848091fbf844b2ca11b367c960d24e720f2aa7838a3a52d03eb395a56516d00a848c006448161142a59912651234e16d14b1e02a09409de2d601e58d1a24039d62421444d0607f19000455e613389879b894aa039041969f79620898f779f0da9b849de059c329e97c015e611fc6470049ec00c2af1fd9c321fdcef9715db10443e0631cde433306104a791175e24b682082ef2155d4a88525c277ef7d683007621e4e06a0b285862d3789c6620d7869d8604130d470cbbb29e616d2123452c7f380251cf52b2048800af4d184ce180898b7c639bee43f0c1aee2bb14a3c7c0c1a02886b71baa1b0256be22483293f2e3430baa462f0f6ac30e81519902464c0057984083f1e08076180ce5b7195c118021380517b0037be8e6c03404c900d35bf88ec236ad14c1d210314b4e54c8c7e9ab80fd0817aeecee6534192a042c0500e02985fa541a90141d2531b0a9aa9fcd3d05a30303e9deea912290902447f924015e61020fc403b45a34303a1e82c294c1f4ef001646f4903d9bc0535c4d054c97329bbc9a3e0602806435e834a8ff24bb48e00af308107e201daea91,
  0x13a356307a0b1f4ef1b88b661c780a9dcaa7584b3848d10556d422e049fcd843330c4c6180285cd0640934f06677ccf86d4dbc4eeea1536b08993d2f98c862d143fc920011578140c1fae082b6ac0edac25aeecdb2a8810b06c0a80a606a8f141d1ab183d058fa778df3aa039a7e14ef0a7f92466400057a98423f569a20a061056c43333584a1802b563015351e82c3f5db661c7d3bdc0fe780a9dcab1be7540734fbc85cd0c41119024c7bb99df33e1b537093bc09d612ce261fc646321cf4be0011579844c02044b20f2ab28469e0e3367ca39da58f08b649381d31b39359cb8102ece14be4155b6132ec50caf9d2b8720b1b0175e24b683c854f7d6ce06b35443250a20038951b621e5862d378995dc4b7b1a848cf52b000455e679dcaa1c51d293f395a07d241a59cad2b28440610e78509180056584c114963c040b6e72cb8264344a06a5f3049c9c0056982590e7815bf760fb3d5b87c1c385afab461c527a7661ed95b8500794da85e08da6dc61785b402002b171c0f82a529767015bf760fb3d5b87c1c385afab462f04cb4973cc485f113c225904c074ced04f67ae840b97794da85e08984ca57712dec721e892da05d78ac6c0e1c83e74af2153df5b6d00bd4ac0067b227314328d25f3098b990c182c04117292db840056992212e7917437830f6c478625407c7786516cc87a30bd43c854f7d6bd4ac009c94a22781f5bfaf6b2f528700e025278e112e5b40200a304a265e0d2567a939cb28469e0e334b4a32ba848c0064258265a0816dd4597355875301a54e852f9fd572898,
  0x10e9e9f42b7cebad43eb7f5e9438a4f4d3746b30f6d2de2a03e8fc628b66202f8a8baaa9e1702462a229b52b83b2f046cb6cacda65f662ebb96c205c96627a0770a5e24e06022b6b966a1c480710a2ebc0a8ef3c9ed230bcd6b627ee9dec2a79eaeda01168a1da477a95800220f0aa6a5a5d104b42e86f0616d68f0c4a00f90f14aadb8ef3e1faa7b0a9e7ab7a9580135294545c1f58d21672b4f071101851ced17294b1652ae02c040ae5543b1c940e98d9c9ace5091800cc2d4709cb4892e4b22f8af16225b900c41c048fdfc225909969942364cf1241a0033239124a258b21c4fd21473b5807d2c1a59cad2b28440611732990d25ee549b7d4246002d260862b9552e6f7d1cd8068099201a6b7f11d84a60eaa646840b9b5688325108180a01a969c3f5d824a57026104100d4853f0ad01246e22d385cb7730816c1e6e8e0ca450824038851705ded781419360ad264521204888d2280044ce611fcf2530182ca60927dc87f4c1cdd6fb51bd31844c5200018418a703081702603086bd1f992e83f0a016e77c0b9b80018205c18a4001824a40b255c07e820bdd6a08591aa011735e2048800110a818410440980213604d7f7034bea54333725e526939b00900d2399d7b72ac0eeba0896ee6102d83cdd1c1948a10480710a2e0bbdaf028d6b3adae48a42469140022151055008349cd8128199201b2bb811ccebe10af52826040a531001640f66c1ba4b7730816c1e6e8e0ca450824038851705ded781445213fc928d22800442a352a2ba081dd65715dd98f81902161056d014c3584a28,
  0x10f9ee3d5e052348a001133984d129840aee82cb9aa43a980d2af4499d05381b4c9ce5f660d0183e7ea50e293d34dd1acc3db4b78a80fa3f18a2d9aaa7a202f170262a2e18a88a6d4ae0ecbc11b2db2b3692ebb96c205c9656b627b0aa3bcf79ead77652db926835690926f1368c28ec153c8b227a0770a5e24e0600c12520592ae03f4105eeb5042c8c9ecc5419ee6bcadae4d6b33ac559a879ca283a715edbcc2ed2303492c0391a6503395c725bb9840b60bbd83cdd1c1948a10480710a2ebc0a168a1ea567691d0244229091a45000899c7d2091b0b4e48340491b88b4e160067034f22c6cc405e5007c4f40556f3b853681ebc71967a33784c9a0db6e5a99a1218311517548589da0a2e64536a225915a1dcc8685e089301d65b6566d32fb3175dc4b66ad840b90e4c5cc9570160205724d75744206104b4fdd3b9724b5b1185e64f693d8551de7bcf563f5aaeeca5b724d06ad412b48493789b5e1ad1851d82a7929b66342b4987ce4758ab350f39453771d421bd17790816c1e6e8e0ca450824038851705ded7814ed23bd4ad41002348a0011339847f0f861132b45ca5641f4b069634849ce53c1c5195c245ea3f4ac83db4b78a80f28b4d0ec729b68b8112503a2459b3db4beef26b39424600330b51c2718168945c8718e862a9281d31b39359cb8102ded3581dd6c5953740003cba272d1c8fcae15c92060e9e836767d0adc0277ceb9c794b50faa83ab7edaae9f810b0600980ec85ea1b6805fe49168a0001e723f2a55b16040aee82cb9aa43a980d2af4499d05381b4c9cc3406,
  0x16103ceb153dc7abc0a3190e7a5f000899c0f0da64e69ba30680d661e87cfd696f528705407d1f8c516cc405f13d03b852f1c63784cdb96d24ae860c4545c9da0a2e64536a22591321a178224c07596d92fb3175dc4b66ad840b90e4c5cc957016020570d2d6c44f693d8551de7bcf57341a82ca13789c6620760ad470cbbb29e6165b7234848d1299048c61769c8d32819cae381d389f02c7f0f9d62a7b8f3350f39454b772ddc75086f45de4205b079ba383291420900e2145c177b5e053b48ef52b504008d2280044ce6103d8e862a9281d31b39359cb8102dc344f692d6c4f6153cf56f52b00044c23f1017550054d4ae1a1d5572957a23884e9c0db84ec9939a6e8c1a035987a1f3f5a5bd4a1c1501f47e3145b31017c4c35492bc545c536a225905e089301d65b6175dc4b66874e261769c8d32819cae387c0b1ee3d2ddcc205b05dec1e6e8e0ca45082403885175e0513da4b5b139724fdd3bd854f3d5d4dd0f52b2348a0011308fc405d54015352badc35d5a30e2d43ea59fade600f1242404aeae81e582103190231f9ad973d0c9bd281a630892f2962de51418a70e50f2da693db4260400dbf8c06939e02977e80225c66a1dbb8ea10de8bbc840b60f374706522841201c428b82ef452923e058f71eaf02926dfb6805da47a08011a4500089847e202eaa00a272d1c8fc2ba2291130d03caade28b66d03d880becfd389f1c016429452925726064cd712910818084c8fd6ad41283458d9871e02b4fc29de14758acb7730816c1e6e8e0ca450824038851705deb5e3241231f02c7f,
  0x1c0ce804006780aeb3a01001860f1b4f4bf3f0100274029c2401000848209006010027e020ca348a8f0780120080100c3c05040000c02460880e00b081d1222038026e18430880e00658490622038011e0f400880e001d8288222038000a0810b06e8bf80d70766a09d6570695956d423e060b81243330c4c61802854dac20d104306d7e1c8d2bdb7ca0672b8e1f02c7f0405cd0640919df33e1b4ef02ce07cb7730816c1e6e8e0ca45082403c177a7b8f085175e050b4506321cf4be8d2280044074d054c83e06576e843333004218202fe0371a71a8cea40eaa4340d28d407373be53ef2c41153708c7bbcf86d3bc0b381ebdb7a9d844606925807234ca0672b8e1f02c7f041ee3d2ddcc205b05dec1e6e8e0ca45082403885175e051043045212348b3d2f80044c20d00c12520592ae03f4105eeb5042c8d0244005c818a90d0e69f79a894588220600d877b04948164ab80fd0417bad410b235419ee6bc35ace9b8463dde7c369de059c0f5edbc8c0d24b00e469940ce571c3e058fe083dc7a5bb9840b60bbd83cdd1c1948a10480710a2ebc0a409108a42469167a5f0008882184b9bdf473601a02648069adfc47612983aa991a102e832502806a5a7024a46d5a5c0804206104100d28d40734fbcb1044c3368fcc814028ad2619364b7730816c1e6e8e0ca450824038851705ded78154dc231eee173419024677ccf86d3bc0b381e4521204886321cf4be8d22800447f042d47c0c6a09482466bc64f8166cc38fe6c21998f0150c014ef0a0b9a1a02432049a78333be67c369ddd42a6d,
  0x10130c1e003a818ea9c0d8780c99a286c33641ea6c3969b74ced0ba102dddc5c08d9dba5f6a1485d1400d4d5e3805985e63d57074e2f6151f02d1de7bcf567b8c4d06ad412ce628d98735d6c7f0fdcd785971ae6c83b053d4ad370c00082d13c811dcb61017022bbb717da9681e948af67e9d968b481c260374b3f274ea1e0306c329b0251c02b9b2185e60068c71ee1c8a00471492bd2fa8536a5a07a5e08d96d85d772d840bbb44c83967a3165c6b9b2185e753578e0163d570ec140068bde29464d81046cdc0324b1201883808133047f88112e5b87d1217dafab11e332c256d008023914a38042e839121496a60e83006a5a7024a5701fdd43c0b285470cd21246620d1851d82a790d2a586480691d7e700a1ce106f81d106f2819d0f772bdc4185b05de9d62b5e194b63a812233c04452150401090430c1e00b91fc3e39a7de69a4f62088100363df41a5405942a38669091a30a8cc41860f678080077ba8787b65e959dbb461c1485d4be445035493e8700c1b0ca6c3969b74ced0ba102dddd5357970223805985e63d573d854f3d5ae6c85971cd06ad0124e628d38587ce45f761c02873845106f43dd9be072819caf710616c177b5e194b63a3b053d4ad370c33c05090430c1f4100000fe790d040b6ea2bb96ac3a970d2ab4398d000058a94c9361c11b3700c92c480620e0247f88112e4485f11e3518714beb84cc16e1f5af5cf815d24fafb3d4779efdd3bd854f3d5b2c256d00bd4ac009ac503a1a1d5572957a23884e9c0db84ec9939b972553578e0163d570ec14007ba683619,
  0x126b3832033f8485a28a98288a422d8094e015a854c21a2786400b9000fee77cb8aed88221f0318e6f2199aea066183c8204000640603049481a4bb80fd0817b9d3d072205806ea064091000a7008b60fbb82ef68437af2728b08848228200001f4e600578e01400a9828163b050f430001c02ac4f60a8016a1579bd82a0030869a4f60a8009e19573d82a001e86054f52b3cc2a007b05644a6412082e1933214964206030063f5d824a5701fdcc2a5d7892da07f092ec26410242410d703a04880b00dd40c0079854dec61106104c5be29e9e4b68175e2c3079fc24bb0990409090435c0e0079dcc2a50a880632150002c021e3b018017503440ec06004642b0d3b01800d703854ea063c81c007603619a4010054403656900400bb09c2da401001e40ee469004005b010919e026880400d20094ae04c0400c326605934840c770a47eb578e85a8258a005af190e9c4f8167b0a8f71e8ef3de7abaf0f26835068b2c7179cc51b30e3c0569f853bc2882046183dda473f849ea56b081e6e1867808ea0600344021d54b0d4afd24034d01335bec8ebf36ad0e01421030e70837c0c7eb5a20de50336a09687bb95ee1af0d830b54f4f3b0560bbdb907cf21aaf0ca5b1d6cc688a4220812820084820ea066183c007f09050defa38afcd01323034e70836bfc92c3a20dd501da1eed4f22830b5041782ef50a4baf184180352d381252b80fc1650ba87a33103b056a3863cc2da42468810fe1fb9af0d6b32290a82008482102443a8199e020010408153c810ef0a3a818004168810615f8acd624cf,
  0x504d703a9c03090410408bb09864067f09174004b0100000ee5b000005d003356c000012c04205d84d7200002d8006a0a014f4160b988fa0017024e41418a7ce2bfab0e88c0daaba492c32c041501d2b954deeb52b290ec72e044940e98d9cbeef
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 28 38) ((List.range 472).map (fun i => i + 1)) 9 cert = true := by
  decide +kernel

theorem edge_ok : (28, 38) ∈ E0 ∨ (38, 28) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27842

open PEqualNP.Outside.L_lib_27842

theorem PEqualNP.Outside.L_lib_27842 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 28), (0, 52), (1, 21), (1, 39), (1, 55), (1, 61), (2, 26), (2, 33), (2, 45), (2, 60), (3, 7), (3, 10), (3, 16), (3, 20), (3, 32), (4, 20), (4, 25), (4, 37), (4, 41), (4, 54), (5, 9), (5, 23), (5, 33), (5, 51), (5, 58), (6, 8), (6, 20), (6, 31), (6, 42), (7, 28), (7, 56), (7, 57), (8, 28), (8, 35), (8, 36), (9, 40), (9, 56), (10, 17), (10, 35), (10, 57), (10, 61), (11, 18), (11, 27), (11, 28), (12, 22), (12, 27), (12, 30), (12, 40), (13, 15), (13, 44), (13, 45), (13, 59), (14, 24), (14, 34), (14, 50), (14, 56), (15, 18), (15, 30), (15, 40), (16, 28), (16, 52), (17, 18), (17, 27), (17, 31), (18, 49), (18, 53), (19, 34), (19, 35), (19, 46), (19, 51), (19, 58), (20, 35), (20, 49), (20, 58), (21, 27), (21, 28), (22, 24), (22, 29), (22, 36), (22, 50), (23, 28), (23, 43), (24, 26), (24, 33), (25, 50), (25, 56), (25, 59), (26, 29), (26, 38), (27, 61), (28, 38), (28, 39), (28, 42), (28, 48), (28, 53), (29, 40), (30, 34), (30, 50), (30, 57), (30, 59), (31, 49), (31, 57), (32, 52), (32, 55), (32, 61), (33, 47), (34, 52), (34, 55), (35, 48), (36, 39), (36, 53), (37, 40), (37, 56), (38, 40), (38, 52), (38, 60), (39, 45), (39, 46), (40, 41), (40, 44), (40, 51), (41, 60), (42, 57), (42, 60), (43, 49), (43, 53), (43, 58), (44, 47), (45, 47), (45, 54), (46, 48), (46, 55), (47, 51), (54, 59), (54, 60)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 28 38 edge_ok _ 9 cert cert_ok
