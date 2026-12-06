import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28022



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

end PEqualNP.Outside.L_lib_28022

namespace PEqualNP.Outside.L_lib_28022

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

end PEqualNP.Outside.L_lib_28022

namespace PEqualNP.Outside.L_lib_28022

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
  [(0, 6), (0, 57), (0, 67), (0, 69), (1, 37), (1, 50), (1, 51), (1, 79), (2, 34), (2, 41),
   (2, 42), (2, 93), (3, 7), (3, 18), (3, 26), (3, 77), (4, 12), (4, 21), (4, 73), (4, 92),
   (5, 11), (5, 13), (5, 54), (5, 72), (6, 38), (6, 60), (6, 84), (7, 22), (7, 70), (7, 86),
   (8, 31), (8, 45), (8, 63), (8, 68), (9, 38), (9, 45), (9, 66), (9, 88), (10, 48), (10, 49),
   (10, 55), (10, 76), (11, 25), (11, 84), (12, 84), (12, 87), (13, 48), (13, 84), (14, 39), (14, 60),
   (14, 71), (15, 54), (15, 72), (15, 82), (15, 91), (16, 35), (16, 44), (16, 60), (17, 19), (17, 50),
   (17, 79), (17, 81), (18, 60), (18, 80), (19, 56), (19, 60), (20, 28), (20, 40), (20, 54), (20, 82),
   (21, 40), (21, 82), (21, 87), (22, 29), (22, 44), (22, 63), (23, 29), (23, 44), (23, 60), (24, 37),
   (24, 51), (24, 53), (24, 78), (25, 28), (25, 36), (25, 54), (26, 78), (26, 80), (26, 86), (27, 49),
   (27, 57), (27, 67), (27, 76), (28, 59), (28, 62), (29, 58), (29, 59), (30, 60), (30, 88), (30, 89),
   (31, 60), (31, 70), (32, 82), (32, 83), (32, 87), (32, 91), (33, 60), (33, 71), (33, 80), (34, 39),
   (34, 60), (35, 53), (35, 78), (35, 86), (36, 59), (36, 84), (37, 60), (38, 58), (38, 61), (39, 85),
   (39, 93), (40, 62), (40, 92), (41, 60), (41, 89), (42, 46), (42, 81), (42, 89), (43, 48), (43, 55),
   (43, 84), (44, 86), (45, 58), (45, 65), (46, 52), (46, 56), (46, 74), (47, 83), (47, 84), (47, 87),
   (48, 72), (49, 72), (49, 91), (50, 60), (51, 75), (51, 85), (52, 64), (52, 66), (52, 90), (53, 60),
   (55, 73), (55, 92), (56, 81), (56, 90), (57, 59), (57, 62), (58, 63), (60, 61), (60, 64), (60, 68),
   (60, 77), (60, 90), (61, 88), (62, 76), (63, 70), (64, 65), (65, 66), (65, 68), (66, 74), (67, 83),
   (67, 91), (69, 83), (69, 84), (70, 77), (71, 75), (71, 85), (73, 84), (74, 88), (74, 89), (75, 78),
   (75, 80), (76, 92), (79, 85), (79, 93), (81, 93)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93]

def cert : List ℕ := [
  0x17267e1cd1f6c4f81681015cf01c46216460000ed021d879cae561da140961b9d79e5362b9c4135c72b5e34746e0507347de62f5d958ca00709f319c923415210d96d4a35a8312e5b13e05a040573c07118859180003b40869a0b384c424d4d760503802776d583954f2586e4d8af7104d71cad78d6575d626c4f81681015cf038c7c16460000ed020d87209f3186e25d4f4d835390274d5503854d248c47605075d622781c284bd79e7e76e7b4e61238c7c00008288d8051c9234486ae696a4b57504f0b8097448d0b48474cac001a60c01521037505ad51555350252581a35db12555750ca8000d8249d9310141bd1d1cc8978852060057956605c8b1c462001e6050a12f44667e5766cc3630430c80a62df00d4be4482f444b00dcbc300212f58f454cb585c03a0283acc8674ab2fc6d39c3e001880f5a72ec41606365fcc15883c0d00a57dec0ccbd5f64c0dcbc300212f58f2fc6d0016069d112c05780e6e816156b8494e0356b66a4d610805c56c4f81681015cf016460000ed4d9c52bc578161580e6e4e0356b8494d6106b5a17104d320237267e335a6805c56c4f81681015cf032c7016460000ed4d9c679cae08ccd698c9685e6149ac125e59f5af9accb1c0006c1e271cad09ce1534e51b8920680c00c955440b1cce31f000020964dc6e9116c00400884019056c0040074cac8f96c00400674ab8ed6c00400614aa8e16c004005cca98816c0040050ca88396c004004c48e7496c004003ec886f56c0040038c7c6ad6c004003447967d6c0040032c706356c004002fc6d6116c004002e46952d6c0040023c664916c004001dc6346d6c004001c4624316c00400194613d16c00400164602b826000007ec002a0260000039c3e180260000000c08,
  0x1585ed0d4be0ccc34482f66846444c967e57455f10e00b630430f4f362e530eccd6264f640446084264e1b61e184f8364f5f3460f78685b8667663e582fc6d674ab614aa000ed3f8088713a709bf42e768605b6f84c86cf770dfa4683045df24e836706594f61a64106465f65503a55e2d4fe1e000ed3f80854a1c88d099498e111883cd933383c02c3b31ce80a0eb711740fd719183933e1216a159d217621c0130ba081bf9d8b76261816e1b3ddc33d0e70f9732a4b91a4003b4fe0221c461904183045df846dd96f84c4082c70677405de000fe461c286cf716a1762213918ba081700fcb7625757121816cea0a21b9de15340e931dc01303a02dbf96039330b91a5732a4e70f800871c20f18f3d43f5c6465d5c48485a3a828854d03a4c70e80b0f4f3626520e4cc6384485e7564e5a5cca939c3e000ed0219070cf42b9e62f5d958ca00709f5a0a32320616018016092e017214152102e024312d82d2c5aa12086061a9934895097e1057d3908b3c50b319813b60b385a72ed61700e80a0eb320e70f8003b4086203d3ccae798bd765632801c28c8c0600505c850b80927d680b4b781858825ea4302e0548443d400c4b342cc682ce1000ed021a622cf13189e071c99eca3591da141d93c5c52bd371b897555440ddd76c1416b4d4094d76d0a15a4d941e081606604a077a463421432a065184003b4088290b318354e6124d5507204d248c471e7a000d84d9c4764f11199f95d9b30d8c10c320298b7c0352f9120bd117b15e0f1638d8373091532d61700e80a0eb3219d2ace70f8006203d604ed064915248d5110e0b8b007cb55fd0d4fcb34f1620f0880615f8d0875048f198005810a2297d39158768502586e75e794d8ae7104d71cad78d1d1b814,
  0x184dc584000809e272135318ae6264f640446084264e1b61e1863e584f8366f84c4ee1c705f94f5f38785c4603088e2d46df7558e17a8537a5da45dd73f82c4047f0400403c7b3e02b70e7840ddf3f5d6870c604c837b68a1a50c78687614aa884013ec8800235020ed2b90954e283fdda7a0537ace155e2d8885c87e1c4e8c688401000081a1ec3b61c318151d5201e5105483a1b013556291ad181dc6300068559eb384151d5201e5105483a1b01355df7556291ad18468307a853465f37a5da45dd74f0363f90b4fcc61dc63001ec020683b61c4e8c63d58e111c33d1912b83d3cd8993d821099386d87861852a800020ed8713f318ae798bd765632801c27d6828c8c8185806005824b805c85054840b8090c4b60b4b16a848218186a64d225425f8415f4e442cc622cf182ce169d8f2f021604c2304bc0d80a0ccc3585ed0d4be668464482f67e57455f1444c9630430e00b62e530eccd0f4f32fc6d674ab000083b588644ae00c0b1d80d1c5de145320d1dd4512f4453123800780081a50c42d3b8721e1722342621004003f8083b552871092b9e62f5d958ca00709f5a0a32320616018016092e017214152102e024312d82d2c5aa12086061a9934895097e1057d3910b3188b3c60b385a763cbc08581308c12f036029617b4352f83330d120bd9a119113259f95d157c43802d8c10c3d3cd8993d82109878613e0d98b94d3d8683b335903d1c242d852a99d2acbf1b4003f8083b61c4e90b131bf42dc1418003b4fe0221c4e9c242d0664659465f9000ed3f808871c1418ae798bd765632801c27d6828c8c8185806005824b805c85054840b8090c4b60b4b16a848218186a64d225425f8415f4e442cc622cf182ce169d8f2f021604c2304bc0d80a,
  0x1581a6766065f48d6b5400dcd4235456bdc8134d8311c584093541c79e9432a00002160699d98197d4d48d5010e0b88a3910b420620486741cd80950d7a8d76d0d56c208161d61420b5a9db590a2070a143c9f595e2319c9436073d1e73cd340d5373c57c1057f42c6518400022024e160601a6760c62e4302120a160142f6095a400699e6818a143db0758503508d76e7b00008581a67617d819c9434b2220f40b809054840c4b3228e442de90b4b700202581a67617d4d6073d08c060052881c05c85284bd0b809054840c4b3228e442de90b4b78188d27d62355ad758505003779e7e76d5851555720f12586e50ca800008581a67617d4dcf15010e0b88a3910d7a90b422081606204a0b6d46741cd82346518400021606997d724d48188d23415210a35a8312e60a162096d0d609400021a6724d4818d82341218d0819d074282e36025435ea35db443d40820582281881cb721cb10b0090bc850580582d6a0648c2881c27d62355ad284bd758505003779e7e76d5851555720f12586e4d8354d4f4054840c4b66a8486a64d225421946150ca80000880938699d85fd0b048634206741d0a0b8d80950d7a8d76d10f502081608a062072dc872c42c0242f214160160b5a819230a2070d56c09f589d6141db9edc8319e3224a12f5e73cc6518400809d822030051353d01218d0819d074282e36025435ea35db443d40820582281881cb721cb10b009355b00bc85758500580582d6a76d64064892881c1c81427d651bd1d194611c462001d822030050a078c89475e23186e051c99f87347c71188008093579cf3145dda09df1da0015c0a00e058540d1d00078008809391d05075e7976d587104d2586e71e1100008761c84dcf19bdb02b60415dc613601,
  0x184ccf63ccc0e00b0f4d06348d445ec5783c58e36584c80ecc6614aa00008809384693a871813b4364f61a4fe18640446184263e5260e4f620ed64cce614aa0013a6043d340283acc63a4c739c3e0011a4ea1c0ecc630c322359a119120bd9f95d157c59d2ac00022024e1106348d10d8b94d8993d90111821099386d878613e0d93d3358d7c5140bd8f331113243802c3b31a13919700fd757103d320ea0a1137b4e9701852a9732a4e70f8004693a87161321882e8208585a2dd89856748605b7004c86cf770e5a6fdf83fdd764844458306461a465f32e4690011a872126393d3343045df8465f36f84c4f036706774fe1b8685b648448658963cf52d82070e752ed888585a854d0644cd0f4c884e465c03f5d5c42e4695cca90011a4ea1c3ac3b319c05808c3a028604ed69cbb3acc80f00b0e4c94402f44c8d0ccc36684667e57455f16304362e530eccd6264f640446084263e5864e1b61e186f84c4f836705f94f5f34603045dd73f82c70e7840ddf39c3e674ab614aa00008809384011a4ea1d3108c69d8f2f021604c2304bc0d80a585ed0d4be2fc6d00008809380c91323485058050b809054840c4b60648c2881c27d680b4b78188d42d081881219d07360c428563760c619461002024e160021806988c9357e105a81217d391ab2d88b2cc00581806990a0c4b62d9aa120303c5a9934895097e1057d234d8310000213858180699d98188d1b897555360d5440dd35541416b492310d4094d76c5432a00002138764d83101821cb122d400b0094382e435ea0bcb842d08820581881282db519d07194610020622030364f15010e0b88a3910d7a90b422081606204a0b6d46741cd831093534e009ce553c961b9360d53523465184e31f00002138,
  0x1220182354721d3e428b83502535cbb82cb922cb30c0090bc8a0648f7504f746670b4b423c6674cac001c6758d82c1a73108b2801c0580527d68054bb28d648185876850825b4765b1001c675818828d72ec2e435ea43d0a820581981281db318d05194610020a428d52e05881db382d6a350252881c35db1285637605076cbb27c8a05005824b805c85001c6758d80602f2285278e7c795667104d2801c7267b28d6427c8a79d1f1c8141bc871c462001c6055db2ec283adc43a4c75d03f0e80b5c6460e4cf0f4ce8485a64844856746465985d887004c2e8206fe762dd898605b875d63f02b3e47b038040447f86cf74002c70dfa40dd946830465f65503a55e2d8885c87e1c63e1945df24e88d54e283fdda7a0537acf14e47480dc63b8293b4ae1a50c04c833c5ca786877b68a39c3e5cca92e4693ec888840100235020ae2ed89949a62318e11181341933383c02d617003b31ce80a0eb711740fd719183933e1216a159d217621c0130ba081bf9d8b76261816e1d758fc0acf91ec0e0119186a1b778111fd3c0d9000b1c37e93f7d1037651a234e70f9732a4b91a4fb2200004808809383f93a234364f61a4fe18640446184263e5260e4f620bb64cce0f00b0e4cd6348d444b06988c604ed0ecc6584c8875d63f02b3e47b038040447f400c4614aa3ec8800012022024e13a4688d3113b8721e172238b51b7dd563850176e210040002068809387acf10d93d8693f86190111861098f9498393d882ed933383c02c393358d235112c1a6231813b43b319613221d311852a80080938400084693a3104362e536264f640446084264e1b61e184f8364f4cd84ccf63ccc614aa0011a4ea1c630393344362e536264f640446084264e1b61e184f8364f4cd,
  0x17f51a7ec0000164128801e9048a45d46d0a091126ccfc1701117d007c0547bd927cd3730822210173159920d39838598350d7d46b49de2844e94202d1380e68e6547dff41de7375ba14cee134e511ce21850431d9d6666000164128801e9048a5fd4689c1100d08007124e008ca3271105203852d2e1f8161f5307c0547bcff51cf9001641e846371f20905d4482637db836d5c5a03d2601b59d7826d5a2b10b00164371461fc9c440557e5fd7dd9648031310224760130d98000c6479f48350d06c9b58099565480e0aa0794b4b8af4a0005189c2b07f42c0201c6b014676904765845686616565b00c0800198689f51ac324960548cea6d04a1400f6dca7154a1001b2149260950a0c927819233a9b61285003db5298532802201c21270440344737c9a06c993dc9d584252914a0e1494b4ad49d257847c059060b47f4c5097a0df6ec553bc4938df2151fe159f14d9fd3948205c4c038854e84f3a5473e5b33f1ef3fdfb000005904a2007a4105d845050f5676dd695e4dc098ae078db570ab56400590de2b0993dc416064e5f5416a848218186a4b5224b20b8090b4f422d3d2d01f0c4bb69cc42cd7e5fe35001c6758d8584b03d5b43582582058354b882deb4382e4353f2201881cb721cb122d3d42d47230192454623c66000d82d42d3d1b43582582058354b882deb4382e42d4781cb723019245462d01f4353f2cd3c2201821cb10b0090bcb56a0486ae4e22d43600415fced0c4bb69cc40dcbf4502f5f634445ec2c57d23c66001c6758d84495f3cc21305912f4ba6a8480c80a6a64d0d4c12fc6d000366997f3b41f2d5462cd3c24019220182354721d3e428b83502535cbb82cb922cb30648623c66001c6758d82c0312ec1f2d5462cd3c24019,
  0x134d2c0cd240c92981d23811b24952b82e2617625979f365194114c608997970c5659f648447388533b8dd6e8005904a1e83e8a05e7f52630998514161fd101f52d274e0520381200d51ca21149c0800708ca66d04a6dcfe52cfb18011175120950a001641e85e11852371267c9b24965c7d92165845665732a01d29d6c4a8334b4d71080c104d34903249de24202d41de77f0567fd2448e046c84a6dd236565e4a60a30d9b8905d89d036d4fd524fa7ec00001641287a0f9042922817d231660d806116691c0c4c60891f7f0c5659f6155f5985a011da31a804009f9974071a198115975c8a6074a95b52c479260c9257860f3a1060b44c039a599921801097a04f39803020001283e410a46d0c2651227fd243a9220c85003d25784532802201d060b421481097a0553bc4938dfe159fd485f797196115995cca8074a75b12a0cd2d825278182529dfb000005904a1e9042914830928651b748c5983d998350d3102231d977e055844e97d46b1380e68e6547dff134e50004a309987d9fd484567f4e27fdbb1180d3791c1149c7ec00001641e9481202148007094a708ca06d84a1480f6ce04144ea4883249d1e0851c6d4fd524fa178111751b495e14182d425e837dbb154ef124e37f8567f51a4b60c185047ec0000164128801e83e41229468334a6074acd66c84a1000c6de0610cd40003e4b1b449d1e3dcad49c9806c7c0589d5847f4b89b37d4a0e0460354728845270005907a120de520214703249e0648cea6d84a1400f6d4a614ca0088070849c1100d11cdf2681b27561094a452838264f75252d2b5271f0161fd317c8547c5933102230d9883059845057bcff6ccfc51cf931d9d124e3154ef37dbb83ce81300e13ce6495e14182d425e87f856,
  0x1178111fd31185015e5cc1f52a7c8543d02a7c5937bd353cd32310222001731d9a2153a3ddd0546277ec00001648bdb45705c308826ea115543249e06494eb6d84a1480f6cca51449f0800708c9d1180d48de04102d41de453839536226e04b6f672425e8154ef124e3001506d1ba090447fd540ed598c55b8bd76101660f57b5f1695e4005915c5e0af540e67f8561380e7f5217ec0000198309f61304a538172153720d337c8543d02a7bd2f3cd291e9237c50017811184fe6d84a6ce0448924415e30fcd85303953e236e84b6f6726e4962049312c907f856068067f4e50749107c9b3ddd0546277ec00001648bdb429228170c26504d490020146a01c686884766045686616565b7d0557ddfc7e59747831318224760130d98830598450565d4c3154b00c0800164128801e90429228179206920e4a905405f252860044c20885d414c7668005904a2007a4105e838c484505155f5985f77f1a011d1e0c5a31a91d8040400a0c164071a211669f965d98114c608995978c366c0302000481a4838c465a25534334a60a4b56d8905d2a01d89e5f29d72000a48a12a65d4c11da1985a31a9f415404009f9974071a198115975c8a6074a95b52c0cd959792982a2417627671f76580302000292286912a3154b05c854e8834da10165f01520d661ef648002020e7c8c3529257cd376cd48210174ae0b20d398985d838598959b835983094549de2844e94202d1380e41de7375ba14cee134e511ce217d238a51a00164128801e83e410a47f5451762767225408c40885c044c765061405f2495b35212b5b0a6074a95cd9851447388533b8dd6e8005904a1e83e29228179fd498c25140c10cd7104d34b033490324a60748e040003e4992a6cd480304335c41,
  0x1151f1401493e85e0445d448006d15c7b8607f4f65908259937210177c912205321ed293c82a3d510094a76d84a6ccfc51cf911ce2375ba001b4571fd3d9642085d4482637db836d5c5a03d2601b59d7826d5a2b01e2ad261e8161fd10274e01200d115632bd505e5cc1f52a11ce2375ba0015c7f564518243d510078ad568ab4989a06c7a0589d5847f4b94a0e14928c2201c993782127000518241f0ae1156301c2328c21271480e0440354b584493809c06c99570da098df6e1680f5675e09b568ac078ab498af5407a059797307d4a87f4c42529cf40a9f2151b6128f34c9ef3fdb33f1473e48005c5c554854ea101660f665f164e0d434c4088c767628490a557847388dd6e91f7fdbb9c4f7741f51ad99564a75b1a3994007f5b48bd2b20964570c25780708ca30849c520381100d52d61124e02701b26d5a2b01e2ad261e8161f52a1fd31094a73d02a7c8546d84a3cd327bcff6ccfc51cf9200172655c171552153a368268405937db883d997c5932bd505a03d8350d310225e63259e2f31d585683b655715656e11ce2375ba47dff6ee713ddd07d46b6655929d6c68e65001fd6d22f4ac825915c308a55783b5656e56c642901d010022a57301c6800c08000a6571995665c7d855658457d46b6646801802014645683b5656e291248a59d7e59700c08001a28bd2b5915c650c7560567fe007f665480316886b475fb7d0557e5973182247e023159983859845556ec9720c9407006834e706c901294e135247de5c658456565e30d9b175028905d07c9b6d60889e0b57570665732a01d29d6c7ec00001648bd2b29228491ba7f0563702637db87fd5436d5c114de5a03d2601b59d7826d5a2b01e2bd5027561094a45283851d2c2ad26524fa1e816,
  0x13c85a042019b4573d80f1f9e97685918000558ff4d9ad41c720210c4d035786844e615001361a605334131a50c1ad1502472778514d03577685786844e6158c05f810578cdc980dc63b8293b4b68d68a1b5198066d3c4f21681015cf6164600000e4d9ad7b4bd01011208131ea3217cd209231720cf69cd11e40003a343b4b602c393343b318006321c4e83c468b00283330c352f99a119120bd9f95d157c59d2ac004403663461094d76d0d56c208161d61420b5a9db590a2070d941ca143c6604a077a4634206518400761a67989e42c12094d76d0d56c208161d61420b5a9db590a2070d941ca143c6604a077a4634210a0b90f524900648d510b007d0d4fcb34f088210b55fd81341620f03c02da72c15f7b0393249f594651848f198004e9600e9d878de6444894f8860610a2d88b2cc3021000581d878de66998022084224a12f41521000761e3799a6220302102434da933c783c029038043bdc9044828c85f3b5098d4ae34479000fe54a3004a1c020741721f8ae23879520e93e0d9557d93d7cd180c11775cfe0b1578a90377221004004e91a401ed18cf14e47480e8377851776858c05f8d4ae0246f4b834785164cd131b0131a50e1d0151e522559828ce891ad184c48e1dc630013a469007ac157cd180c13c0d9177d53f605520e868385558a4004e91a401eb559820b103770ff75dec14d160c1eb8a5197d9540e95748878055e945c754391b7d1538ae1e172238787718e21004004fd001a58110d8b94d8d94590111861098f86583859852a800621924ed793d0b407c2c024b34f02f2c8002c0d80c0893d00e13ce912c90840590680683d39074940020c1301e20ce9290244414a0e1474b07a0587d4a8f40a8f34c88005c854dc7f4c5f2,
  0x1834b831d9d8a05d8960a4a0334ad6c2981d295747284e7364a5e0405ee332a5704b609570b96d84a89d037c5006d4fd179085ddcb20532134e507c9b73e81001647f62f6c9263ccb967226174c408a292e0c36620c3a6254088205c5c044c7650854dc61405f2494473884d394533b8dd6e87b4a4814c800591fd079b2498f317908660c208a0c3a4c765082449f24945c044c56705f40e262dd2d824613f9b6128473884d394533b8dd6e81f26cf77407b4a4814c800591fd8bdb2498f3571b42e46b665597d10d29d6c31d584a8336565e4a60a8905d8a4b8830e9208b7134e547dff68e6507c9b001647f62f2015c6d12c898b71adf443599980c76751f7fda3994007f60d8a4b81660d4360f665f51acc408999980c76762817625829280cd2b57a114e8c31608405d1f7fda3994f774000591fd8bc80571b44b226208b71660d4360f665f51acc408999980c7676281762740e115545e494c3161f34c5b52987e0582201c7b4b05d3e421289464415d8cd7a10179730834cc7d4a847388dd6e91f7fda3995bb9c4f774025428533b800591fd8bd766ca24498f522de34102d53039425e253cd9499481000c0fcdb7284e735752981d294252a56d10cd74b03365e5f4ae0b4a6078985d6c84a8a5046dcfe181668959b7bd9241de75462773e8100164571fd3da2f6d08230c58564a75bd981155a0ed955c5595b80057196294250242d2dc3121a0616018016095a41722ca00709f094d52e20b2e4a359c1521c6e0507347c7118800761e72282e4281c6d0d609608160d96c9da142075a1d7588007620a3509f094182253f21cb14302e0b00943deb0c4b90008a0b90a82cb9a1e342d9e0144ec0a5dfa0cef71a0215e05335dd45068385ea14ded2f4f1,
  0x10d60157939548960689555dd8141d79e535841c4135c95889354d400dddb6c9456be05554ed2da35a29432a0007b40e779c636564125ad2f5af9b9378520215e01579b19b13984a05554ed2da35a28007b40e778927256209ce11b0e553c0800c960680d1dc955440b1cde0145360d5dda093584ce31f000778924e2015785f8c6858cdc9770513b829786843c5c7002343b1de8155508cc9690cd68de2149b0125e7071ad2f5e59f5d99e9af9ad37844cb1c0007b40e2282e429c75261c8785c4e81588e1e46df44f91863d44405db88401000324503a7ad4448a19775c0130fe0b1c37e9037651a056173443c02dbf9613b864393310176c000e9eb63d44080bb62cb761a1c16e1216a1b9de159d0b91a40085a18705228693c0d9901113b5e5933383c02d897bc39325100bd13458000c9140e93e639188693c0d9901113b5e5939518c10d899559a1199f314360298b7c0352f99d2ac000c93e6391345839535e353cd94102d1000c425e210cd4001065403e49d0f139cb925cd5d576100a60757b8cca95c000291ce5e15d43a495d88b7284e3d02a735753ccb92981d49e06295716d84a650456ccfc65c671701101002185042a57001c658a05d570588959b308223159317d007c10e6650d47dff3ddd073e8100c08001fd20a26830c65922f6d058139cb925cd5d576100a607579730a55c4f40a994114f34c99719c040097b8cca95c0071955c59861405f2151ef4d48005c85424f7741cfa0403020007f482830c6661648bdb47c10e0c52180d1d7ee10165f41560f665f7658c4088c366e2417629981f99740047a26830c66650d088c5664c364a0e165ee152114e9f34dc00830c67c085424223159930d92838597b8548453a7cd372101720ce9,
  0x101c2529c23281b61285203db3810513a9220c92578527351060b4420310578c3f3614c0e55189d4f88e2e179ba12e2b265b92581a0181d2444c039bd9c9097a0553bc4f39841359b5820004ae2c0784a081ff61a66690477f856686617f5ff7d0554790d7e65d6604568c6a65c670100201c6557184094a4528388353806c9351d2c200171e816215371fd3189e0b1f52a20d337ec0000c08001644acf531994521f67cd8526e2e1781e01a2b8941d25d4c0e5ba5514f79151369060b442031057803f349220c927819253adb61285203db32945127c2001c2327446035097a0553bc4938dfe1584558dfd440af54041359b58207d4a9797322d73dfb000005912b3d5460682457184761180c10018d1b60d3b5e5939518c10d8b7c11775e19774007b4ff0c98844d7948a17345c01303c02dbf960393318e459c37e93f7d03b328008603244d1b60d35200177b854215097c5933102230d9b8905d8a5047cd0100226208c683061608d50f80c4a03310cd44ae084990a6d04a6dca7000521012c095b25fc1b2655c27561368265283837db851d2c5a03d1e81659d7826d5a1f5272b01e2ad7a5d8405edcd1fd2b3d82a3cd3220017215097c500524fa00164370f45e0ae830c62085f5a968834b831d9d8a05d89d03184fe179256d84a7cd313dd2b6d4a61f816088071ed2c174f9084a2519105750e73cdd1080c104d953839536258a85e8b5cf5e5cc20d331f52a11ce2375ba0950a14cee0fcd52956b8960a001648b9fd6c9264a5503d56905c814d485425ee599f14005e04400591fd2095c171b43da0c318605a04d725627167924d56758f53656471d4942d470bcb223019220182454622d3d2d01f2cd7e23c66001617b40e219de2c1678520215d36,
  0x179c054f90a070860608b2cc300242f214160141923dd413c89509d199c2d2d17e105a662d7d3001521c6e0507347dd32b071188000cdd879d80460e422d405f0414382e5fd424353f42c122208479d1f1c81427d651bd1d788ad6c4f81681015cf03b0293c5a93482433c78038043bdc9044828c85f8d6877805177d151a8131b5134c834774754bc6f7667a02074719798c68854e2b69d8f7a0538785c2f0217b5dc04c801a58188e1e604c2304bc4082c7ad444f9180d80a3fcc50d4be0ecca585ed1c46216460344794c48e884012fc6d0011363914871000c8be02c393303d3458e1121648991964008603a649c16304d72612714af4e0354de1480857805c53b0293c5a93482433c78038043bdc9044828c85f8d687816847805177d151a8131b5134c834774754d4724bc6f02074875df04c801a51754e288c688344794c48e001c63f9e940d7914ded5e5e9769eb511152fc3b329899559a1199f31436028352f99d2ac000c9133fcc58613e461861098f865838593a18d1b6283362c3b31ce80a1818d9157b8eb7051775e19775852a8e70f8007b4ff6996318ced0dcbc5f841300215f4c02f4ba2fc6d001a66003362dd84603040063001ed4593a4686348a17345c01303c02dbf960393318e461c37e93f7d1157b83b31ce80a0eb704e70f800861630c91b62a5c658457d9216565e30d9b001fd6604a8952197196115f64859597a24176292e0c36604b39c00899fd6620d61c1e2ad7a2b5785d8405983d5ee335a63057159661217f0567fd86084a212ce7518388310907c9552d2e2bd28210171f816205351ed2f7b8547cd857dd967c500524fa31022178116565e30d9b1750229d6c1f52a20d335e5cc8b5cf7ec00001644acf53186089585,
  0x17b4bd0447f7addb3c4f21681015cf61646000136405ad038360d93d8693f86190111861098f9498393d8810d8b7c1120bd933391532c3c2c18d18437049112243b31961321852a800761e678d1a4ea1c0b8e422d405f0414382e5fd424353f42c122208469d8f2f021604c2304bc27d652fc6d001d8799e358037048e422d405f0414382e5fd424353f42c122208469d8f2f021304bc0d86163087444890ecc6584c846dd94082c3fc85874664ec3a4de1127d656b0496c5a333023325a4788527967d6be6b2fc6d32c7000180761e671d00198464fe180c8be6184263e5260e4f6204362df04482f454cb0f0b0584c8614aa001c74013a8711a4418c21c157a85346df77b4bd559077a5da03c7e4ec3a001366b5003fc85055ea14d1b7dded2f55641de97680f1ecfe0b0f80ad0377cfd7593b0e8fb220004d9ad4021d199073f82c55df740dd9468b00f4ce648446461a4f0364ec3a6b0496c5a333023325a47885279d1860466636576784666cc34de116be6b7667a7967d32c70674ab00160638334f9c74021c11a67698487404f6a4b57548f0b81c0600542c197985278da432023335a36c0496b4852c57d5783c58e3622d436ad91300212f4ba636576784666cc34de116be6b7667a7967d74cac32c70674ab2fc6d001600cdc74021c6046607cb5518b34f090064880608d51c874f88f19800228b042c1941cfe0b1577dd037651a2c03d3413b0e800631364021c605ad2145f8d6878c5c8780513b02977e833bdc680857814cd775141a0e18ce897a8537a6285483a555f6460307b5dc46dd94082c3fd0755e2d8885c87e1c45df28066d3c4f21681015cf6884011646000136401ad4ec3a0141521c172146e0502e0707347c71188007608a0610a,
  0x17c5937cd01310221801130d9b175020005e7b8c6894ab5fc41371b381dcc139280cdcf5d92d5b400149ca0952a2a4a965cc6609f81562797df7970007d20c1848265c89608c765c834d9f8155f0151f7971f34059611460045959785d3f224175b212a292122782db5821f51ada399400590ae5e1fd178f27b95c661b68312b21c1b2655c274e0368261200d37db8115635a03d0957f59d786ccfc51cf92b01e170112ad7a26d601f52d17cfa5d840520615edcd3d8694b60c1850411ce214cee375ba104d66d6080015c590ae5e0f27f60c4ae29211681751220d333d02a1850431d9d0015c590f27f60c6d2293d86906c995709d584da0994a0e0df6e1474b1680f47a059675e09b5687d49cac078ab5e9761017b7347f4ac00590ae5e0dc520f71841d2a5762956e7384e5603b7364a56e320015c299ca5e45a2c82e0708806000761e72190a228440bd152fd117b036028353057e1057d8d15e0f1636291360c33461810fc00861d879d1b5804399da6121d013da92d5d523c2e070180150b064b15f55e0f1ab939638d88b50dd32b000761e7581810fd131b0134c8341a5171ad154bc6f7a05377851020ae7b68a78687776828d05f800578cdc980dc63b8293c5a9348248c48133c784c48e34479001ea810ec03c207c18a10d120bd8d18511225899493b8658e111933391532c370483c02d617003b31ce80a0eb711740fd719183933e1216a159d191965c0131c37e91a21217620ba081bf9d8b76261816e1d758fc0acf91ec0e0d9e22b5e7699b13e0cc08c5a040c9684573d937845d99e9197621b778e70f9732a4b91a4fb220cb1c0591800071d016b4127c93a0b9160c00076118799e38711a210293bdc93b4b68c85f8c6888d4837a05304804,
  0x1a062d899ce1394e0e5cb36d4d360008a9507303f32103178118985d184fe8960a6d84a4a0336cd484b4d749d0f1080c001068a1504a840171b40f8c65150578c3f3614c0e551891bc12c7b4a5b92584b240f20a81a018f74d01f255bb9c400591fd3d0a45381c2008530c060749407c92208171380e2053812ce70004c06884834c20181f2541d2448405c4c038814e04b39e0c1660f8091e0c51d7ec834d9f4155f015211669f965df3650c62ae24176298322797df79712c0cd96095295aca40755d8c0a75bd680f55a189675e04f3992180000591ff4a81a2a17a179ee2b4ad01c25290212714a0e044035495804737c00120225189b2083b56631576305d8405a03d5e57b59d78001645e95a2b46206c9d56c993dcae07800590de2a89a2b02e47de60b8720513b0e86f475ac125e22b5b13e05a040573c0ec08205855380d5351c80e011d99e9af9ad37844081d011209c65e631a21538a232309e814e1d77ded7711b765020b0711885918000401ea048fe050537b4637a5da001a658dea3fc6304c6b4546d44dde145320d1e1a1ddd1d52f1be3417c081d231a21538a06945de814ded771020b131238007a812871008c8fe308040447f04c7d4002c3f02b3fddd3e5d48604340dd93ec88001d879d600391b10c2d41de4415e05383948832544da49cd4001084914c10cbe61e0c21e2782d2a2c1b729c2458c44035f51ac49381995649c06ca75bc995715a0ecda0995d8c0df6e1680f5675e0ac079cb925598c5ef4bd474b0f34a4ab499761007a0597b7347f4ac47388533b8dd6e9a39945f3e87d4b49b58000590ae5e1fd524f72e85d8a60c894ab31d977e05589e5f7de5c4b033658254a56b2901d2a4a900052179ee7295c299f40952a2c054,
  0x180e6e6b8496c66c7204d80613716104d0356b4854dd1d0246c380274e5523954f405db38c7c000ff7adc625d1f431e11dc683c40c00e038500b1cd39548091b0e009ce553ce31f0007ac974dd1d435981160d30995978c7650854de24175f21522740df14005e0445d3f1b212a29831b78192c0cd260c92b3592534c4d3951f7fc007f5966d0607b81a4892810514435981160d30995978c7650854de24175f21522740df14005e0445d3f229831b21292c479b7819260c923781040b509795500e54f3652534c400304d3950779d1f7fc007f442659b4181ee0694c0f90b06c9b58099379480e0440354b2904927800119462702541c3953cd9536251000c8a8ce10cdd738e4545e5571105e5cc4202d3d0cb415e00fcd21e925488324ae084960549cec274e00949e6d04a1500f1200d6cca51449f1149c6dcfe7cd0111ce214cee375ba41de717cfa1f52d5203852cfb00164200617f546084ce35c420312c0cc41371295adcc138a4439cb925761017b8cc004a83e5e15d738e431c3a510e80a1ea18d157b8eb704e70f8003fda60c96318cc5448d00cd8b5783c584f5604b158c63224f469cc40c4bb365b27685075cdf7b0537a5da03c7e000b07a8ff719d8314090bcb50b4b16a048218186ae4e22d430003069888604b1068955449753d360d4e409d351c8e11b00800c0d1c5320d12f4446804c6b4540b1d9de58939849c8135c59e4935586d464e31f13123800039ed719d737db2360f376850001c67615f449d6340bf4502f0d8ed44cc55f8410cd8b000ff699105f18033c405ddcb5e57b3c82a2b10b3dd2b1f8161eccb3d5cf8b05e8be815ee4b0022a519f22707c201cf3381720d36215347c0543d82a7bd2f3cd29001f2200f41eccb17a2f,
  0x1355cb36c00591fd0903f318f28314617c710a8f7184f5440af541791695d19406008a75c80519cdd6e800591fd091ca3c946521971c06d6005c69c6636434000ff71896758b01401a2555724d53760505003476db2515af00096758d90d0b1224f40c4bb001c6758b0699813606d6c9da198d83100071896758b069c661593984937545c813494069c59e4935589747c003fdeb719d715953500342481a515af25557360c476050000b07189669dda7586699da62c5d00f8892c9d523c312182e070180150b0648b50d80461e6149e3690c8084cd68db0125ad215e59f5d99e9af9ad37844003fcb00cd0071c6354c92069400d09555d456bdd8340d83cc0057d12718967586033d7d8d1117b15e0f1611716318c3362c002c0ff69980170030246c03471380244c82b3954f4bd112584f1a01375cdf1ad1502c7671d49779671b5197b0537ac5c0bcb22201842c1921d4122d3d5f0412d01f5fe352cd7e03c7e7a5da000b03fd805845c111e6199d99e9c61710176c875057c1057f8d50b0648b4f4b407cb35f8002c0ff601617ac5c5453615939849c813494069c59e493559d613c9747c002c0ff585eb7185c1c808109340d5ad2150176c003fdeb719384d8560689555c9354dd8141400d1db6c9456bcd83d4002c161718967584f3360415c683c6039b9ae125b19b1c81360184dc5841340d4007adc64d9ac021381085c884010022287801159fb000007f9fc0004f74cac001d47403e109852a800619820dc3750ca800144500340d131238004c92e0ac2b3ec88000fc3e0280a0e70f8003a8e809c2738c7c000e438024090d11e400338d208c2332c70000cc32021084bf1b400300bc04010164600005a15808008030200001804008cd810571a0f1,
  0x1349220c9253ac5203c5127c2001c23274460344558c7d4a8834ce2d73c4938c4f398553bd097a0003195c299ee4a0406d06051824498f57fcae3d15411563094a76d84a6d6084a8334b5116ccfc894ab1701117cf46ec97070065462707c9b06c937bd350007c3188151860570a67fcae4a22f3d25f658258985d2901d8a60c2a56d0015c29a244b5115504558c252914a0e1b53f5493e8001f1467fcae541ba17cf412dbb88db92594e0e41a0195189c1f26e2e17a2da01cc139cf92c1d2517a1008205e2b7397772c814c94d361cb36c000fc845e1bc3ccd0151ef4d5f34c48005c7e058834cc7d4a8007c0841e8f533c2e2ad7a2b52726d5d5d8401f016370615edcd1fd2b001485e0de590ae1e8f72ec007f5ff7fe664790d6914b66045310226565e30d9b8905d8a60c294254b03365d724ad6c0012889a0c3195c29cac1762597a29831941152c0cd975c92b5b0a62115d2a129355cb36c005903f2be26660aa0cd2d8312b5b228174a607625978a55c5941159719c04008a95c007194004a2266615d2a01720d3920535838597b8548459a7cd94001f02120c31c8e1c60d308c7650854ddf2151f14005e0445d220ae079ef4bd474b0ab4984d394613ecad1e49d584dd6e929355cb36db51f12334825290533b81b264f373800591fd52c3f8ac7b1c44565c67655712901d010022a57001c6566660570848a05d89e0b29d6c4a8334b6096d84a895026ccfc001644a1ca6d0af174885417916800591ca2bca65708403c553b05127d260c82001d25814232980014824489b51f02637db836d5c5a03d2601b59d7826d5a001643709c2b479210af541791695d5c0a8074a75b12a0cd2d8322817625978a55c594115971c1994362740d493e91f7fd29,
  0x1714af4e0354de148085781684805c5780513b02977e863bdc9000f04d1dc71a332d4f0158083b02016cf8816156c0494e0356b4126be6b4de11001ea4040f4d1c72145c46d8a7040b000324503a58d018608020012051020b0007a8fe40063131c39e1bf7e21c16d160c21b7791976000861c0469011703c58dc157cf33a82744cca3a4c7001c6758d85803b159164482f4fe1b63ccc444c96498c0e00b0f4d185922002180c9147043a02c777810c030030246c1a013380241ad1502c763954f77964258341b51975cdf001c67b40e364501dde04300c00c091b06804ce00906b4540b1d8e553dde59096140d81b5d737dc75242f2d5a81210b065ab9388b50d80171a718c6d465ec14deb159e97680f1f8002c0ff121180c80a798520d4c178da45f8413202160543335a3228636c0496b4bd7967d7667a6be6b4de11718850648f0dcbc7503e30010746675f64c2f58f03c7e7b0537ac567a5da000b03fda718c777810c030030246c1a013380241ad1502c763954f7796425850360c475cdf03c7e1b5197b0537ac567a5da000b03fda771885084cd68cc9691b0125ad2f5e2149e59f5af9ad37845e7015c63140f1f9ec14deb159e97690b064002c0ff0608a760630150b0648b50d801057f304340281923c372f1d40f8c0041d199d7d930bd63da647de6149e3690c8084cd68db0125ad2143318de59f5d99e9af9ad37845c61590176c002c0ff7ac562d42e071a81210b065ab9388b50d80171d99e9e6149e3690c8084cd68db0125af9adad215378450176de59f5c6158002c0ff7ada647c5075c5625d1f000b03fdeb71856088c3528c564e0f3a1f01504c039f34dc4b2408405c1a018813d01f26e2e1781d25e2b895ba5514c2f951368420303f,
  0x106c968b85e6e04b8b6266ee2389e0b486006f672084a5174fc001644adff6cc808a95c53cbd09597970a4491f615629675f965c005912b5722f7d0c72d4de2601b1100d26d5d11c9d37061088073d82a084a53ccd06c84a0f80c6de0610cd4498b5074942087527561094a452838104d66d608524fa124e36f672001644acf417c7e210c67fcae5e1461d40607c9b06c968b85e6e04b8b6266ee2353839535e34102d41de1544da490321080c48cea0fcd08adce1400f3c82a14ca03dc61088823755d2681b264b5124e3154ef425e86f672094a4275615283800164100f45207e211ff2b9785181c498b517a2da022b895cc1394c2f9cf374420303f349cb925220c976101253ae2f7417b7345203cf60a85127cf34a42001c7a058232747d49c46034ac3dc453784938c553bcdf6ed097a000590403d07e7fd7809126264b517a2da022b895cc1394c2f9cf374420303f349220c927819253adb61285203db32945127c2001c232744603445379cb9249806d761009b5762f7417b734dc5a8f60aa0d4e0f34c88005c4938c553bd097a0252909d58400590c6101b43d05f211ff2b97852c821d41117475185048a05d894ab17c857f8007f46f2bd505e5cc6655989e0b001643195c299ee4a12b3d46f290246114a0e01b24d474b08005c7a058854dc7f4c5f2151f1401493e87d4a8834cc005915c7b92b3d45f214f449e06094a76d84a6ccfc51cf9104d66d608000c6570a67b9284acf52b9ff1805d1d4ba520613d9661858283587375ba6d60889e0b20d332bd505e5cc001643195c661ee4acf57f46f04c6945c6b455e814dde145eda29e1a1e3417e332d5c72146d44d320addd1d5351c92f1be31204f16a4d208ccf1e0007a90103c090ac4d72612,
  0x14814a0e1b4129494b5b33f1473e47c0585c0447f4c461405f2528c2088c56705f40e262b0a61695d345b78244938cc76687b4a4814c929355cb36d78340854ea10165bd9c8007fe0c838f30fd644b4d101c2529023298214814a0e1b4129494b5b33f1473e47c0585c0445f40c7f4c46140626175f252a25534c2088c5331f5985a011da31a99719c04008071944938d21801a59987b4a4814c9b782629830007fe0e318f34a1644b55d3465d660a87e05589d9c7dd9600128575f4314cc0181f2541b2408405c4a038834e44d3a0000704e2020f3240607c9506c902108e1280e83601134e847031318228394d47dfc315967c5007d855178117d66130d9b17502680478905d68c6a65c678a6607e65d01002660a801c65570751100d11c9d088070849f1400f14ceb4903249e06184fe094a76d84a89e0b6d6080749a124e313ce6154ef486006966648cd24a4d50022d7fdb20fd644ac753e54658c5c1d47d49cf60a8ac078f372cab5e97610179168af210f573d7b92dce139cb36dcda00a75b0008b5ff0fd644ac241155c1d42d415e341de15303949032544da49cd40014e4212210cc58091e0c60e1651d7ee11669f4224c660860044834d85f4020d4e1f01508032df31d5ef4bd474b07a0587d49d96094ac078a4074ab5e8a95d976101ce13979168af2a9cb36e2782cf573dcda0199564a75b1218007f4ac005912b8b57a571ff170f70fc751d45e044c7650614047f4ac854d0005912b3d1ff170f72b978519f31d44e7368072cdb8b05e0f80c8be2710cda5403953cbd73e4b576335e8408adce5ddcb20532104d6001644adff5e1b3530f331100178117c1091858231cb57d5fb4703147e02838598453a21017834e720c94129860700607c9b,
  0x1831ff3cc147e91a0c1c2131177d5bf9d9c1419521d21816e1b779197621d75900050fc0a1eba24131e8ff1f8f91ee3217cd208c0e2da31720cf69e352b800020ed04dfa468307084c45df56fe7670506548748605b86dde465d8875d6400143f0287ae8904c7a3e47b8c85f34823038b68c5c833da73b0293c4f21680815cf66b0496c66c7204d716104d0356be6e4de143bdc6808038d4ae024664e41f3fc48000b0719a70204486dde465d8400147ae8904c7a8c85f34823038b68c5c833da73b0038d4ae000fe4e008808031dc0c00de04300b1d8683c5de145ea04c004e0088d2023b00355892069d6198955449753d360d4e4091351c8e11b13907c002c1c669c09199191b0137b0531a50c7a688784778c05f030038ce861ad1502c767785100138809ea8d0ec020130d53584d371460015e05554004e2028d0ec021de145fa7084c46830705066fe7645df23b0298605b4e88d3bdc9875d63c5a904c7a8c85f3f028348238c4813e47b33c788d4ae000fe80938021188680f112797104d758667261225d52000b0719a74e41f2bcec081c4135371ba05855c98489754938230090ac0e010131f4fc0a0f975218200111fd0018deb5103362d157b9818d83b31ce809ceb704003f96058dc6809a6070293bdc63c4f280857168088066d15cf6000ec811ad066677403e698b160041224b27548f0c4865f5410b81c06005218447985278da432021335a36c0497967d7667a6be6b7187342c1922d3d2d01f5fe352cd7e000b0811ac4d961014496be6e6c66c808577204d80613716104d0354e4f0000b0811ac4d96171873145dda09e11de0015c0c00e038500b1cc00021de81137146797104d7584f7261225d52000b0585c64e4f001c252902329821,
  0x1690c8085e2148cd68de7461b0125ad049e59f5d99e9af9adc6021a662c3202cb15f4004061857d8002c5c7040b46d8369d8f4482f2f010454bf304bc0d80a445ec0d4c15f8415f634001018615f6003202cbc0d80a300100d4c12f58f5f8416980b5f6345783c58c5b0cd187005c6043f46c43798527967d7667a78da47184d320217266c335a36c0496be6e808578061371610865d43e0283f47d048040447f0010103a046b1604d44331ce809c3a201157b8eb70400406180c96316cca0e80b4482f454bf0d8ed5f8415f634445ec00218601c10c9a657c0b0181f2541d2448405c4c038814e04b39e0c1660f8091e0c51d7edf415611669f965cc6088c564df0145218004f399fe001fd130c366c5d40a24445f79712c0cd96095295ad99564a4074a75bd5a0ed4b4b9f34c4834cc001fcf50692a560a8570517ed1c0c5f41551f809f965e0e164c64260d39c4a5384d2441c01a114e81f2548433c7b4bdee150007c8f5069987d8c2481f0144cf1ed2c21509518387c500524fa31d97178117e055184897d46b8358768e6520d337de5c89e5f0014a3d59865c5c7f44c1017b92d79731ce138f40a9cb9fcf3738003d9767322b110c321017205323c82a3d5cf0749a001647f4f62094e2922d0c096068066e04b0749a6f62407c958b05e540c8210178be818adce205327384e3c82a7364a3d5cc72cdb001ba3d8820fd790a560520382682e51d2c2ad261e8161f5307c0547cd0152cfb180111741f37dbb001642b05e7b9b67fc7e08d2d520381f01652d611ed262701b2a82e26c8208ca66d04a6ccfc51cf9124e3264f737dbb001642b1b67fc7e1741fa062e179ce13a2d269cd9281c325781020e3462b7397772c814c9cb36c4f398005903f5e92d,
  0x1888008b1bc0694d0f885178117bd92174f9308225198431d9d184fe094a78a05d6d84a89e0b6d6086ce078960a001643d55c4a4c40692b0ac456565e65e5c8905d7d8558a59d7e597318287d5fb4703147e0231599838598442089e0b4a83366559001643d55c29a0c4812c4a028648c2089ee1bc00590f5570a64a12b310c60a1357b86f2001731d9a2153a20d33001643d55c299284ae110816d2a0514b0334ac6f7bd3506c932001731d9a2153a8405983c104a56b20d3329d6f5683b5740b5e5cc2bd28001641fcf55620c480a5060334b5114ac6f8959b7bd923082231d977e0557d5fb4703147e02315994a56b7de5c65825001643d55c299202960f0401e2ad7a2b5785d8405983d5ee335a630001642b9785740b041800240f04c0040560024354de144d4436b41980803814360246c8c6883fdda380247a0534e5523954f7b450258343608a0b8090c4b32281821d3b75c572c00871c200648f7503e22542746670b4b45f8416998b5f4c00c80b7addb3b4b68d483865d43e0283f47d0480403c130447f001015818002421325a4335a37885279d186c0496b4127967d7667a6be6b001016003371c20082050d8ed04e352b8090ae31205eb76c004040f04e86779558c85f002303b2058d0360f16316d5f02c0040560600328600b10d340d5ad0da0555537851dfa1a0200e3217c091b231a20e0091e814d39548e553ded140960d0d81b5d715da7020ff120b15f55e0f1c7041638d9eb76ced2da3520c12010111fc004040e581810426e6b849808576b4198055e8155577e868c85f8c6886c66c4e6127a0537204d7b4df7167924d563b4b6001ea03a34719d715da43202178852335a379c3f6c0496b4127967d7667a6be6b001015818171c10,
  0x12a45c8b5cf5e5cc1f52a08ca6124e337dbb001646d4a47fdcc8b8f51705e8ae7f8be277284e54039734dc53cd91000c10cbe5345c0fcd54a03373d764b56d8b5cf425e8496054ae08000f5591ff6d4a9170456565b65d4c7d0558a59d7e597318223145c7ddfc47831476018305930d4a8453a7cd3783cc921017074972049312c906e84b0683e6e622415e320d338b5cf13ce648600696666f672665732956b4a0334b56d000f5591ff4a8a95345c4bc7a469ee1522852df164c3f354a55ac00591a44a9294104a201f23145c131960945d3fca4075ee2c0a92a42401d2b8205f3f423299b416c212704403449381f51ac9c1e5a3994dd6e8533b847389fc001ff0614b4b9cb924ac078ab5e999564a75bd5a0ed598c55d02d79730f40a8f74acaf4a0005907f3c97783018129b381db73f9280cc600452b82c5f40e261752d5b625978a807594114a509597132291a45d4494b4b8834cd995655d02d79730f40a8f74acaf4a0005907f3c8a6831fd6d05b2a4a81442401d2b82023299598c5cb924001fcf55717714820069b510c11174f9184fe51963111546d84a0957f6ee236d60514ceb17d0053839490be7c0545343e7bd3506c93200172153a8405983c2b544da1080c6ce070fcd54a028104dc7304e73d764b56d2a01d294186f67248600425e87cd311f52a20d338b5cf72e4929d6f5683b566315740b5e5cc2bd28001641fcf55de0c7fc1833c85424c7675f1402283185e0447b4b05d3e4613f94658c44551b6128255fdbb88db581507784533ad4e0e5242f94d0f92b0ac1b2404a038c56644d3a07d4aa2d73d5d02d797304f399097a1bd9c9b381d51368420303f35400590ae3d60c7fd2c1012983c2b0181f26c1d25e2e179ba12e2b895b9,
  0x18a47765df8154c6089f511cc552d971a8004a9a4309f6568a48a0768051c0c60c1651f7f211669f6155f965cc6088c352a0f1d0814ca2b110f20a9cd928f573178101775e8aa079f34c4f74acaf4a07e1b8ad1892581521800006d55a659f47fcc45907a5e86e364400314e0e4432f95189d4d0fa2e1783f0a41b2422d269bb25c4a0381c324834e44d3a04f399097a1bd9c8814c8f20a8f573000491ff3d9798aa0f1d0d91000c5383910cbe546275343e8b85e0fc2906c908b49a6ec971280e070c920d39134e883859836014703147dfc7d8557e597318225e04030d928adce5ddcb205327b8543c82a8453a7cd373dd347c5303d52a2105f1f0164960513ce6425e8486006f672001b5659f47fcc45907a5e8ac1f86e7f1f61551e0c5f965d1d804c608a0c17cc552ca51b92b82121800c3649ee08e29410600445d07db729c2401c21481494b47c0584938c232985f3f5f511da599800591b57fc7a2b07e6588417c3147dfc476017d8558305f7e65d314cc6604557025655714a56b486007d44769666001646d5ff1e8ac1f996210a51b83b574655656e018022914c014670012a56a2865c6a7f1f61551e0c5f965d1d804c608a0c17cc552e2941060044c36485d07dee08db729c2401c21481494b47c0587b0b8ad1897b734854d07f4ac232985f3f52b8204938d218015b5bdf511d975c9a599800591b5291ff29cf7198822682e51d2c2ad26124e337dbb00164089ff2b07b0b8237bd926dca7308220900731c8e085207c5305252d1f01608ca617cfd124e3001646d5ff1f8842b0c48307a17c020146a01c686884766045686616565b001a4659f511c161ed2c1fd28518822b81e2682e2ad7a2b4625d8405ee4b7384e56d6f72e7f2981d8a85e,
  0x13bc007fc5f570ab2022a4b03e229fb7d0b5470314a8c647e02174ff8a59d838597b854319098453a7cd37834e7210171280e20c9413491070788b85e8b626538c5544da1080c13ce6486006f6727c50048c860852059577524fa124e31ed266d4fd154ef535e34102d425e8001ff17d5c2ac808a83e4184022807094a708ca06d84a1480f6ce04144ea000546d02048c86030433143f3614f2f54c310413592a0cd2981d097a0814ca2b738007fd5c5e1643cd2c489b321439546275343e8b85e06c9053cd98b49a1280e1000c070c9134e80fcdb8394d7284e3154b7357565d724ad6c2981d294808905d8a60c2a56d10cd713ce648600696666f6727c50089d0373e4b205328adce001ff17d5c5917b3cd2d205fb7d055470317e59747e0231909838d1834e70f80c210171280e104dc20c94134917de5c7304e070796582572d7413ce6486006f67273e4b2053210cd7001ff7c15c5917b3cd2d294800587b4b07d49d460e0ac0794b584af56c9c06c9b09800379482615c1f9782a82601c25290232754a0e0460354757c453780012020520991f9b659150368262b81e3755d2b55a000de571782a89b098a4528380915451d5f114de524fa6d4fd001ff17d506e8991f65d7e055660457d447001a47d9946587b098dd574db6d89a06c9957d645409d56d460e0ae079494b4ad49c7c0587b32df34054b3ec600445d40a2444400378803d07e299782a92d1795c1e81720d33214953d02a078063cdce06c998a85e8bc78534d80f80c8b680104dc7304e73e4b3ddcd0008072842071bc5ec7912dbb88db92594e0e41a0195189c1f26c00071bc5322f1e16e290765603b0012a6915c309f68a15a1d8547c5937bcff310221701131d9d185040005e7c8c2,
  0x18405983cb27de5c5e45a6582572d7430d9b2901d89111124e337dbb486002a56d6de093cd327bd3583538214b1001ff5712d204a62cc557d5fb7e597470313182247e023159900120309f683cb222460045960945d408a407624444a72bdf57ed1c0c54d0f91f8085f401797322d268832520e165f0150f40a81c01a114e9f34dcf74d01f25521801bd9c84335ca95b41b24cf34c9ef4d60d4e0007fd5c4b481214b1364400314e0e43f36d5189dca13a2e179cf92e2b1117a101778c5580edcd5d55b5bc00570423da2c5e14c29caf155f57edf965d1c0c4c60891f808c5665f79720e16596094c366e114ea0d39ca4076244448405c4a038a75d4832504d245cc3201c1e15189e2e17a2b2b84f39921801bd9c94d361cb36ca95b4007fd64571760fd2d4aa2c200ae649ee08cc21d87f4adf14d8f60a88205cc56705f40d5b8c8f5730ad5ec8525626175781001e01a2523d7b1e41d040f37381b265bd9c84335ca95b5b782629830007fd64571767292d4a8808acae8051c0c60c2391f7f0c6089f61d921801a5998007fd5c8a12a2115a311f030876040a4074a75d60e165cc110f40aa114e8f74d20d39c8405c4a038832504d2444f39921800f3738007fd64571762a0808ac1d041963114d7d87665c6a56e325e0405ec7983cc913ce648600696666f67230d9b001ff57176201ca10a288952a0708f26a2c1781c1e62f89d7a101500e5791694f2f4a75b1bd9c94d361cb36c007fd5c591762003f109b38a92b2358612ce707c9583028210cf8b5cf3d02a3dcbb2bc845e45a29d6c4a83337dbb486007c50008520524fa124e34a4d572cdb001ff17d5c5907a0fcf24b08c34c4022907785240c9274792321821481655dd493e84938c7b499b53f455,
  0x1210f4571484997a0fcc44ac7e098f60a8ab5e8f3341761017b1e579169cb36c3e03043314991f923810212944938cdf6ed097a1bd9c841358a75b0007fd2b210f42001c5714e521b330011184fe17d236d84a8a51a6ce04415e0488c51080c5962e295740fcdb5603b7285a56e325e0405ec8a5ddcb1eccb3c82a3d4c053e236e84b6e49606806074911300e2053812ce7830598453a7cd373dd3407c9513ce6425e86f672104d66d608001ff1720e2995c4b12b2148a0587d49c7f4b8ac0794a0e0ab229493e85e044613f947289b612820219b381122314420303f36dca139cda022c311cf92caf5f0553bd097a041359b58222b2654f88dba12db92581a0181d2444c0384f399bd9c8007fc5c5712c4ac1e128801e97b228161f5271fd2e2b01e528382ac8a524fa17811184fe6d84a0fcd86cca551ca253078081868b85e6f6726d6088ac9906806074911300e13ce6001ff1715c4b12b0784a2007a2ba2c310161ed2f1fd2e7b854528387c500524fa17811184fe6d84a6cca551ca2081868b5cf1f52a6d608001ff1712b079f2128f53000c104dc0fcd87304e5307873e818b85e8b5cf3d02a3cdcb8ac995d840068065ec79074911300e12ce7831093dd3407c952101720c7a5e45a72d742901d204b32a56d10cd713ce66f67229d72574650180201467001ff65df03192d2f0a50807e6c84a260266d4fd524fa1787a1fd2b3d82a3cdcb2ad7a5d8405ec793d53307494124e337dbb6f67210cd76de09204b35e45a72d742901d2a56d29d72574650180201467001ff65d2d20c7a659f61ecc453521801a599995978007fe25839962d0bb3d82a2bd503d4cf595771ed262a8262647e084a51fd316c84a7c8546d4fd524fa7c593178ab3102231d9a,
  0x100c002c1c60106c02042380244e5523954f001eb719366b0970203c57c6058dee44d16451440cd8b0ec566046d364345840163e194fe186183760e164e81546dd94082c7a8633fc484040369c08000b0719d62580562c32459811b512180d90d15e0f1d75596307092068974760385095545610058f8653f861860dd838593a0551b765020b1ea18cff1210100da7020002c1c64dc04011c784536004002c1610043a6b005814cd1a0e155e2d8880187e1c4e81546dd94082c7a863404033fc48000b058536005567584f2481a25d1d255517a863404033fc48000b0585c64dc041cdad06537852050da0200e31a20091b1e814ce0091ed140e553cd83d49613d393c1d715dc7048ed2da3520c12011600240f04deb76c111fcff120002c10100e6f810056c0496b4126be6b4de1158009000b0405c704973660452a01d6565e29d6c65e5c8905d4a8c67d8b230d92174ff8a59d838597b854319098453a7cd37834e7210171280e2053220c94134913c82a070783ddd0535e38b85e4102d8b62641de4104d913ce6425e8486006f6726d4fd7c50089d03001ff17cf45403e2922a53cde05c814c883250f20a81c1e0f77414d78e2e179040b62d899077914e31523345658ba2b9fd580edca1695b8c8ad5ed78329cf37551368420303f311097a1bd9c9493e841358a75b0007fc843d05f4992b5717a3282e08ca01e91c1480f08086144ea124e3154ef37dbb524fa6d4fd001ff17cac591233443953e23536256e87d8a85e260268b6808bdd01fd2b7304e3d82a72e493cdcb2ad7a5d84037dbb524fa001ff3d05f5717a541ce5e0ca098991f87f4ac2127cf60a8ab5e85003cf334176100533ad79169240c9cb36d233484938c553bcdf6edbd9c8007fca6,
  0x182a2d269979711c0c44a03a241741c325f62c91f8084d3a2296760e164c64244f39921801bd9ca2740d7900e114e87b4bc814d4c3649ee151f34ddf140165004007fc5f3d885830040cd2d2052b2d55d8ce2e1797a1022b7397772d7900d2982a24176296762740d65004007fc5f31e2c7d0f3011ce8a8743c82a3dd342108e834e7318221280e31599134e8838b430d9b65c6a8905d8a60c4b11e498324acd6494d31000c0fc0410c0348cd156e323d5cc2b57b13ce66d4fd7c50089d0359401001ff17d7900c2a3dd343cc1421004834e706c901280e134e8838b48905d8a60c4b03365d724ad6c2981d294055ee4b2a5767384e72cdb4a4d513ce689d033d5cc7364a59401001ff17d790fc0425dba0a41c324f74d0814d484239ee1520d805f36511c0c4834e4c60891f7f0c53320e2d0c366df61edf511e241759719e2998004009982a0071955c0ed955c5595b84f39921801a5999f14022740d5b8c929354007fc5f5e43f2940530a0c2384d3a0c608a0e2d0c366cc552e24176298312c0cd975c92b5b0a6075a5999f14022740c007fc5f4a01a2a0842900437a2b9fca55d03f36dca1394e315cf37551369097a0f5731cd92923344ad5ed65004007fc5f5e44300d802c001001650040a0d4c10dcbf5f8414502f5f634445ec5783c58c056043f7985278da432021335a344d166c0496b43a0cc467967d7667a6be6b4de11718044fe186183763e1960e164e815875df46dd97a8634082c58401404033fc48000b0004c70e9443a027455ee3adc10cc4671804584014fe186183760e16875df63e194e81546dd94082c7a8633fc4840403000b058c051c808109340d539849c8135c59e5d601497021ad0e9370113a0551b765020b1ea18cff12101,
  0x1084a58905d6c84a8a60c6de09124e313ce637dbb69666524fa6d4fd7c50089d031fd2b215342ad7a5d8405edcd5e403001ff17cf74b408664c408a0e2d0c366e24175972f2298312c024c723a0d02085015f14022740c007fc5f0f8f601660660a88a05d4a56b895852910e4a8e473cdd1080c104d34903248cd12b5785983d5a6305700a49d1e6d4fd5e4031858220d333d02a3cc0989d0331c8e834087c5002140559401001ff17c3e3d92c0267f8a85e7284e8be2773d76540392a01d734dc53cd929caf1000c10cbe494eb1480f1449f2956b0807e4a033260264ad84124e3154ef37dbb425e85e4032ad265343e06c932001720d336f6728b5cf094a41fd2e5283851d2c1e8cf3d02a3cc09214057c500524fa59401001ff17c3e3d92c5700a17a2f1e22d8994d78d4e315040b442031077844134d240c9274792d2055d8cc1d251232197a1008205c214822b7397772c814c87b4a44938c553bd097a1bd9c9493e9b53f57900d65004007fc5f0f8843cc0917a2f1e22d8994d78d4e315040b442031077844134d240c9274792d2055d8cd232197a100214822b7397772c7b4a4f20a8f54cc1d2448205c4c038814e04b39c4938c4f398553bd097a1bd9c9493e9b53f57900c8501565004007fc5f0f8f68340873cf40aa2c178f372e2fa057623dce1395d195cb5d006008a45300519d962d224176298312c479260c9cd3712b3592534c40030433154f88dba12e2b265b92581a01a0f3a01d2444c0384b39e0c0112321821480814d47b4bdee151f34dc1f2544938c4f398553bd097a1bd9c9493e9b53f5f14022740d65004007fc5f0f8f62140535d2c0cc422bd2b5b0a65655d02caf4a07e0587d4a8f40a8f3011981154d0f9f57ec1b2419597929,
  0x13f4553bc007fc5f570030c927819253adb61285203db32945127c00151b44882104c2a3cdcb3d5cf5d8408b05e8ac995ec798bc7806806074911300e12ce78300407c952101720c7a204b310cd74b00a3dcbb1ec092647e124e313ce637dbb6f672524fa7c500534d872cdb0f8052bd505e40329d7259401001ff17d5c65c20048e7129868b4758300407c956cc85210d03c88c4a8336f67248cd24a4d50f8053dcbb1ec092647e124e37c5002bd505e40337dbb524fa59401001ff17d5c0812c029317c8541f8267bd2f2ad26000de521f05e15c2607b0241720d33205383d0ca83013574a84a8334a56b2900a666608a05d8940949d1e4b4085edcd215343d8056d4fd89d03001ff17c3e0144e73d76736802a01d8b05e29d6f8ac995683b068125740a8bdd05663172e495d8405edcd3d8055e403001ff17c3e2900a328f50a0a72b15d2a12a0cd21800854d17b735274792d020f6015b53f4c76759998228176250262740d65004007fc5f0fa0c4a0132f94d0f8420322da0041371cc139253adcf5d85203ca80745127ca75bc201f95a0ec980995d0284938c553bcdf6ed097a1bd9c9493e87f4acab5e9598c5cb925761017b734f60157900c007fc5f0f81a290120c92534d2334440030ad5e043375660f5ce439698c17900d274792d020f6015b53f565004007fc5f0f8a45740a23a0d308c60884d3a0c53320e2d1f511d9719c04008071955c098991f5bb88d4e0e54d8941b2662a17a2da01cc139cf3755136842030413592a0cd29828c366cdf6eda5999493e9f14007f4ac854d22f740ab5e9cb925761017b7357900d2d020f6014007fc5f0fa25024e78308e1280e31822134e8314cc838b47d44765c670100201c65570262647e30d9b4a607,
  0x136c3e02165004007fd5d21578048dd1080c7390e104d32956b490324a08848cea170111400f49e06184fe6d4a614ca06d8230882e72e491fd281e8045d8402b80b5e408154ef17c035ee332b5785983d5a6303dd347bc0559401001ff574850f8085d1ca138a4075cfa04a75b22e1792a0222d269241d01c3260e02a2b738814c87b4a4f20a9cd928f57304f39921800a95c0dd6dd660f5698c1f511d9719c0400807195a5998f74d2114e8c564df0151ef015f34dd65004007fd5d2143e5e408155f77f1f965d1e0c4c60891d804c352a0c16400481f47ca10310808380a01c232742542846495b35202127d273505003c42030533ac4134c553bc5f00d65004007fcdc7c83e1e92a4940834c40031241d03f0520e1660d8044335d1c0c52c0cd1f7f12981df6155b2129f965db51b8c60892b82cc567226176250162b738f20a8f573178011b73fa291dc60044c3648814d47b4bc5d3fd218005f00d7b8cd5b191f511d9719c0400807195a5998f74d1f34de114e965004007fd5d215ef01574291247284e4a8c673e815462741de1104d38b85e490740fc298b49a6ec976d46e070c920d39314cc838b44a60a13ce65ee3356c647d44765c670100201c65696667364a8adce3c82a3d5cc5e00459401001ff574f61707a20228894054a8f40a87c058f372c7f4a176100ae02d7b8cd6500400574f61e978010043dd342108e834e71280e31822134e8314cc838b430d9b7d4478905d65c678a66001002660a801c65570034a4d50f80589d037c50013ce669666001ff17c032c480324841d81d268c552e0e2d0c366e2c2bd5b5bd2b5b224174a6074a5094f702229830a95b44335d970492c0284f399a5999f14022740d7900d4d3602104d233483e015b5,
  0x17d4472b57865c675983d010025a63001c65486006966617c0359401001ff57405981982a2281762782d2a0cd293543e04a254085c0452d824613f85f00c007fd5d6dc12221295acae02ca407579928a75d5cc139cb9fe2a17a2d8994e315cf374420304134d240c92321821481494b5b517c7c0587b0484938c553bd097a0a95c19719c0400807194ad5e1660f5698c0850147f4ae2f740f6021278185c044613f85f00d65004007fd5d6dc3e0490e5e64a2956b7304e4a08872e7f8a85e8b626538c573cdd1080c104d34903248cea1400f6d4a614ca02b81e0882e2ad26154ef425e82b5785983d5a6308bdd03d80849e0617011184fe17c0359401001ff575b70f87b048dd7390e1080c104d32956b0fcd5490324a08848cea170111400f49e06184fe6d4a614ca06d8230882e72e491fd287bd351e8045d8402b80b200175e5cc20d333d02a154ef17c035ee332b5785983d5a630214053cc0859401001ff574f60219a318228400a3159c8985d8a5047cd011801130d92174ff7b808894b483d3920817205324860017c037d44765c670100201c656966621405001ff574f3020334ac754a4d50f80c10cc553e268b05e8bc78535e34102d41de1104d34903248c86085204b60949e065252d6ccfc6d8231f0166d45f170111fd31185017c854124e3154ef425e86f67217c0365c670100201c652b5785983d5a6301ed298adce074947c53620817205322140559401001ff574f37b80802a0f324814c81d25cf20a9ba0a4f5731780483e020c564c834d9f0151ef016114e9f34dcf74d04f39921801f511d9719c0400807195a5998007fd5d214050445d220613f9b5299b608c220b87f4a07a010ae02c5f00cad5e1660f5698c0f74d1ef01529355cb,
  0x15662782ca75b000572286592b0640c0fc8d10cc553cbd48e046c84a6d608104d68adce5ddcb4a8333c82a4b47a3d5332081721415425e857405205356dcfe18011174ff17c033dd2b1f81259401001ff7bd2865c15030413703f361cc1394c1e1cfa062e17a2d73cf40a8f372d761022b2657b1e41a019791681d245cb5d04c038a40744b39ca95b44335e0c1652c056114e81f2544f399bd9c95d0145d3fc814d4f74ac7e048a75ca0f2c9f7970c364921800007fdef4a197214150a8f3064f74d08405c831e996068a95b44335d2c0cd2b821b4049f14c0f54a87c0587b4bc814d4007fdef4a07e048af5e4745343e8adce06c903c82a8b49a1280e3dd34070c9134e82981d2105f838082942513ce66f67257405205352b5273d52a1f0161ed2f4960559401001ff7bc7e6d4422a196068c60fcae41de4104d94b033538394acb5546275343e8b85e06c908b49a318221280e070c931599134e8838087d44765c198adce5ddcb3c82a3dd34210126c84a13ce6696666f672574052053530d926dcfe8a50418011174ff17c033d52a7c53059401001ff7bd281f5b4048405e45a5ec8072d742901d2a56d4b01583cb27de5c29d724860057405174ff30d925ddcb59401001ff7bd287c0853cd97064334ac8a57405001ff17128214a68392c054bb2bc845e45a3d82a72e7f3cdce8a8bd538c04a8334b47a29d726580883d39074942081737dbb574051ed2f205353d52a5252d59401001ff7bd281f5b32101266a10028c6088c567226176252d1f511d21801a5998814d4c3649f340629410600445d3fc5f00c007fdef839960219a8400a31822314cc4a60783d396c84a7cd01208176d45f1801130d92205351ed2f1741f7b8236dc121fd2b3d80821405,
  0x1004007fd964a6283d8803cc1258d473e4445505c318255fdb5814533ad242f907790413654d0f94e0481b2422d269bb25c4a0381c3244d3a20e02a114e8af4a08405c7e058834d87d4c1f01504f399097a121801bd9c9ef021f511db381cc552d2b065a5998a50955d0152d35d51368420543f3547b4a62b738007fd964a6283d8803cdf20499a318228400a30d4a7cd311f81a6de064983248de04110512c151ed293c82a83cc93d5cf0749a8b0128ac10734dc53cd9494d31000c13ce64860017c037d4473154b4ac1969666294255740559401001ff6583e8a0f620042055272b0231f01617c037bc0859401001ff1e9b61f81a0c9232192781821481b608db517d494b4ad49c7c0587f4c5f2528c2088c766885256101641e01a0d39c1b2404938c553bc5f00def0220f3244f39965004007fd96310804901c1e84b0540a8453a7cd372101720d333d02a3cd291e90583cc90749712c906e84b0683e6e622415e353039546278b85e13ce6486006f67217c037d4473154b4ac1969666294255740559401001ff65a283d88053a2a8b012074a72bca95da2d73d79731ce138f40a9cb9fd4d894f373800570a43d8427322b0402a3cdce3d45c8a85e8be2754039734dc53cd91000c10cbe5343e3dd3406c908b49a210171280e070c920d39134e88380865e5f496058985d6d04a8960a6ce072956b0fcd54a0108a5046dcfe1801120535174ff13ce6425e86f67217c0359401001ff7bc081d12534e2b04040031778c43f0a5580ed782bd5b5bca6074a95b44335d2c0cd2b0654d0f81b2422d269bb25c4a0381c324834e44d3a20e020a509597054f74ac7e0484f399bd9c95d014814d629410600445d3fc5f00d65004007fdef4a010979941162417599,
  0x18ac1a8bdd05edcd215341fd2b3d8124ac19154ef17c037bc0829425574050fcd559401001ff659298a0125d9ce138a8075cb924a75bd761015a189795ed65004002917a730ad084822681b08ca0275611480f52838144ea51cf9488321701149e06184fe6d823264f75252d2b527124e3154ef37dbb17c037bc0859401001ff1f9241f41f471494b4202187c059b517c7b0b8ad5ec23281781005203d77924513a9ca13922315cf3744938c553bcdf6ed097a165004007fd961f8845e94e730430701e2b5272ad7a1f16351cf95d8402bc8411154170c60957f5e64a29d756ee236d60541de114ceb7304e53839490be73cdd544da4b4d71080c1041a72e7f53625425e8574050fcd56ce075edcd59401001ff291298a12a3de2b0692d5211c1f0161ec2e08ca01480f08086144ea4883249e066d8236d4662b4ad2981d2a5767384e734dc494d3124e3154ef37dbb17c037bc081fd2b5edcd06c9972e7f59401001ff2912a3de2b1041a17a2f89e2b041500e5cd3714f36440030430694d0f8af5422d73d797307d4a8f40a8f34c81b24c80049bd9c8a50943f3552b0655d01565004007fd964a6283d81258d473e4445505c318255fdbb88db581507784533ac4134d4e0e5242f9513692d35d097a03f355b381c007fd298a12a1f0ae53043068d9538391002b5343e834e706c901280e134e88380a8453a7cd372bd50210178b5cf5e5cc20d333d02a3cc12544da4b4d71081513ce6486006f6727d4470fcd53154b4ac1969666294255740559401001ff659298a0f6200121e14d78e2e179040b62d899077854e315240c92321821481b517c1d251494b4ad49c8205c7c058854dc7f4c5f204a2b7387b4a44938c553bd097a1bd9c927350420543f35565,
  0x1898f573e2c090ad09cf706d473e45c0452d8306141228049b381c3f3544938c553bcdf6ed097a05f00def020a50955d01565004007fd964a4122501c1e08205e2e178854de2b738814c9f2150f20a9f14c0f54a87c0a07f4b94a0e0445514928dbb88c2201d4e0e42127d51368255fc5003c42031b5814533ac4134d240914d070553bdbd9c95d015ef020f706d473e45c044614105f00d2d830007fca40f9b28a62c0902a3d5cc3cd295e1501e8162b963594010015c518f6090451f87c0a2236e9545383911563544da0957f1080c6d60514ceb104d3490245341c8b4262bd505e57b1f527574053dc1b51cf9170111850417c034b60c59401001ff2903e6ca292b427528c21ddf34c60f3247e058814c87b4a4f20a8f573c1d2684f3985f00c007fe293d87c8b42617a2f89e2b041500e5cd3714f36440030432f94d071097a15d014007fca40fa293d9248b024528c21ddf34dc8405c834ccf40a8f34a47a46e0f3241d25c8124c4b241ba12c1a0f9b98890578c4f399bd9c85c044614105f00d65004007fe293da2c5341c5504558c255fdb5814533adbb88d242f94e0e54d8955136a2a178420322da0041370af541cc085795ec7d49cac06a2f7417b735097a15d01565004007fca40f9b24b1463dc1b4b5484707c0582001c7b0b8230682529db608c4938cdf6ec5f00def0207f4ad65004007fc3e518f72b01a184af21179928a75d5cc139cb9fe2a17a2d8994e315cf37442030dd5744134c9a06d240c89d585233a94a0e05003d4928c53280553bd097a15d0162f740993dcdf6ed27819b608def0205f00c7f4ad65004007fc3e518f72b023068ea1400f4883214ca049e060882e6d8232b4211e8161f41f494d31000c10c1c7368053e268b05e,
  0x1175024860017c03574057bc0829d727de5c6580a001ff4b12b89414470202187b4a5494b522314f20a87c0994f898f706e2c091b33f1473e4f51bc5c044c7674614104938c553bcdf6ed097a05f00d5d015ef020a75c996029b5820420304135965004007fd2c4ad282903e8a41206db33f1473e45c044614103f052280652a0cd2d054f602929048a50945f00d5d014007fd9602821735752b0232981d6de092a56d17c037bc0829425574051fd2b5edcd3d80a59401001ff6592d054a3520c40880749e06094a76d84a6ccfc3d46f1701131d9d18504084138a0196d60829d6c154ef17c03574057bc084a412215345edcd3d80a48cd259401001ff6583f4ac1458c445507d4c1bb25df01501c1e15189df34dc2529e2e178843422b739b612a2da00f20a9b33f1473e5cc138f51bc5c045cf5d8c76746141179168af210a807628065b5820a75b12a0cd2d029cb36d4d3603e055bd9c85f00def020a50955d0152904965004007fd963d80a668c608a10028c36620f3260c050814c9f34c4f20a87e08cf573c1d268ad18a2c1797b92e2f89dce139503222b041cd5d55b5bcc552d2b064a607629831b7824a95b44335c4f399218005f00def021f511da5998a50955d015cb36c3e05565004007fd963d92d0283e530af8b5cf5e5cc3d02a3cd3206c932981d200158a60c2a56d10cd74b0334ac276f67229425574054a412001ff658f60f81547020219494b5223147c0994f8987b4a62c090f20a9b33f0f51bc5c044c7674614104203228065b5820a75b0413584938c553bcdf6ed097a05f00def020a50955d0152904965004007fd963d83e4ac2731442031232184134db517d2407c854dc7f4b821471f21514a0e07b4a5f14c1494b4f20a87c0994f,
  0x10e1fc00165004001f1466d0414a122068f272948056717f000001bb052657f000001a304dff7f0000011f049e77f00000107029ba7f000000dd024ee7f00000053020e57f0000004d014e27f0000004700c007fc03001fc0000c104dc0fcd87304e5307873e818b85e8b5cf3d02a3cdcb8ac995d840068065ec79074911300e12ce7830595e45a83cb28453a3dd3407c9572d7430d9b210172901d204b38911120c7a2a56d10cd74b0037de5c29d726580a574056f6724860013ce6001ff00cc51080c48c86104d36d4a64901f088071fd2e094a40851c528385252d1ed291f0263c82a3dc1b51cf91701153e263d5cf185048b0248a14c6ce072956b0fcd54a0334ac08124e3154ef37dbb425e817c036580a59401001ff4b003470202187b4a5494b522314f20a87c0994f898f573cf706e2c09042030a55ac3f35528021b33f1473e45c044614122817625051b5820413584938c553bcdf6ed097a05f00e2797d9602965004007fd2c4ac0858c7d4c044551f0151bb88df34dd4e0e48404d4d070f70562da01cc138af211cb5d1cf37551368a4048420303f024f51bd5d015ef020a75c841358c7675473e42529db6129b33f05c0446141228176250522797d960285f00db582165004007fd2c4ad28022236e9545383911563536251f5278a85e2b01a8bdd0001ff6d1460903e540ae8b0f705478074948b85e208178adce205325341c3c82a6f672001ff8a4f48b0843d8130a8f3340f72ec854dc7b025f2151f14c07c58c991f8440354928c472742201d791682104caf2a9cb36d233484938c553bcdf6edbd9c9ef0222797d99564a75c9960295d01565004007fdb4518243d03f0241720d36205387c054830592148a8459a7cd9483cb2318ab30d9b,
  0x168c13000f63d54c4b5b45701937040031cc0544335126065b5041f34c55d0107e0587b4b021289460347d4a979730004aa283d8f50f81082a24175280ce2740d2d8245e495b6129b3520530204700d65004dd024004aa280f87a7c9b4498198c558145761101b25a2a179b812ca95b62f89dbd8912c4795043e2d73db50415d011797307e0587b4b07d4a82128946035bb05107028004a8f63d43e73127054435d84406c968a85e6e04b734dc8be276f6241000c5410f10cd44983248cea1400f154a1090074960508ca68b5cf14c086ec1441c0a000f63d43e0807f571b50403249c0d48cea1400f154a109019494d36d0101000c10c1514c080012a3d8f50f9460352f7b8b01e8167d46b1fc43665595d84472e7f06c9629caf8a85e6e04b535e38be276f6244102d5410f425e21f52a8b5cf734dc1000c17cfd0849c1100d1249e5740b2bd5b27107090196d01010c155e5cc14c0868c136ec1441c0a5940111c030012a3d8f50f94649c0d0e54d895517962a179080b62fa0505781ce391221f15c441797322d73d4f3644003043055070285302165005fc000004a8f50f9466d42406510574e40950a6cd4873cdd49cd45e5cc594017f00014c080012a3d43e51843055e5541694202d8be81415e0738e4488325711049e06094a76d84a6ce074a010494d31000c5e5cc7f0005940141c0a0012a3d8f50f9466d042040252901065c4c6655929caf5740b2bd5b2710752ca40900708ca35201572e7f3cdce06c968a85e6e04b535e38be276f6244102d5410f425e24994848e04174fc084a56c84a6de094b0331f52a5e5cc8b5cf734dc1000c7f0005940111c036ec1441c0a0012a3d8f50f9466d0424a0104bc7a059ee451971c07f4b8613ec252914a,
  0x123a0d308c35281b25a0f4e5f14d9b812c8530ca6074820c1bd890a5095500e5971a94f8981d2695b8ca2c179781022fa057b92ca95d9ce064814c97772e2b739f30694b290241f07b4a54d78d040b509789260c92303c5f3f4f20a8f5041258144d015bb051fc001650050702853020004aa283d9b5570190e54d8894f899b812e2c179bd2622f2e41e42151795273b1080b45403db381105780513aa2b739bb05165005fc0010702853020003cc5e48c0f98df8155a452df7658c4088c3529f3069f57ed1c0c52180e10164c723a0f4e5f14da0d308820c08530ca55d01d2681b259ca13a2c179b812dcd3714f3662f89dbd890400315043c3f06443351260c9233a85003d4b290552847b4a4814ca2b738f20a8f50405f3f5258151f0484d015fc00165005bb0510702853020004aa283d9b5571ce094190e1494b5473e47c0585c0447f4c461404001e85e529f30688920ce9834e71801107c9b1292117502658257d46b8b85e891112901d665598b68029d752a4a97304e4b03372cdb4a4d5134057f00068c1314c080012a8a85e571ce0943f0644c1750265825891112901d6655929caf5740b52ca40907c6d0192a56d10cd74b033534d84a4d548cd20f8108b5cf5e5cc7f00014c080012a8a0f63d41041c9d56d474b0ae02c7a0104700d65004003d9780955d02d38830582001731d94215377c85489d037c5008b85e178118ac71184fb52838524a308807095072755b7bd2f51d2c2b80b1e80457019174fc084a56c84a20d335e5cc8b5cf534d86de09594017f00011c03000f63d43f4b5b40659731968184fb7e055834e75284c7de5c12921658257d46b891112901d6655929caf20d335e5cc8b5cf10cd72a56d174fc6c84a6de09594017f000,
  0x14a8f789d467b9f30694c4a4102e948184dd02565005fc000003dd782b819078ab498af56c7a0689c41d4b290241f123781040b509794ad085500e5cd3714f36440031b442c5f40d9797c614043f354a55ac4700c5302107029fc000005ea27519ee7cc1a5312910810355280cc3e42d2d82461405b6129f2529ef3fdb33f0c20885c07cc56722608d97070c766a101660d30a0f324852544f2481e0181b2594d78db812d040b5bd89109794433695006c1d26a2c17a2f065b503e2b738814c8f20a8f504107029bb0504d015fc000004aa283d80f1159597999436241751f048008a20c3199689823529f3404c208860044c56705f40c002020e3185c89c1f1017b1e5798c9cb5d15a1a8a4530814c97772c1d26a2c17a2f065b503e2b738f20a8f504043369bd8915006c004aa283d9970720a8905d4a03389d034b609179086d84a07c986cd486f04b49d0f6e6220fcc85303953e26736808b05e8bc196d40f8adce3c82a3d4107f000594016ec1441c0a0012a8a0f65401b2e5b35212743c3f0655189c7b4a62b73965005fc00107028004a8f63cdb48bc195a061608c765c833a5f81560d61df51ae2797df79705d3f19956596095b21295d010a4075b7824a95b579928a75d52c0cdcc321293541f26d5189d65005fc0004d015a304c004a8f61ea2a6d22f0fc193203e43d5189e2e17a2d06dcd929780115c0654d78d040b5f3069097894b291260c8241f12303d258145f3f47b4a4814ca2b738f20a8f50410702853020004aa283d9b503ca84a60a6650d8905d89d9c3102231c8e7c53630d4a834c22081783cc92149513c920780606c966e04b6f6245403953e260749a47c12134056ec1400228201f25315d8b41b829282b22417627670c4088c7,
  0x15303e2bc4307cf91701151810185013d80f06c937bd352000917d038985d8960a4a0334b40e0012a8a14c7cc104987a058aa0707d4b4af56d480e09c41d4b290241f1b4129b33f1473e45c0392306db78244335c7f4acf603c4700c53020004aa285312d038a56c84a080076d47c095072755b2b81c08ca35203851d2c2ad2652cfb1e816180111f53017d007c00e1fd2b3d80f14c0811c030012a8a1b64885c0397b2b01e5e019000f72a8ae070192bc845e63272d745686a2914c29d72574a84a607658236650d6c84a89d036d4fd178111850131c8e7c854215343d80f7bd3583538200095940147c120012a8a1b6171f0038192bc845e63272d745686a2914c29d72574a8658236650d31c8e834c206c966e04b6f40e6de094b0334a60a175028905d89c097c5360749420817215348bdd03d80f5940147c12134056ec140012a8a080024ce51ca2180110800717cfd08ca66d04a0950a6cd4849d0f0fcc8736808b05e8ac99068065462407c987f0005940114c0841c0a0012a8b8800705c6d9bd039256cd4849d0f0fcc873680546241eccb8b05e6f04b7cd948ac996e49631822068c230d988300e3159c17d038bdd03d533208172153414c0811c03594013740941c0a6ec14134050012a3dc8089c095ecac07978064ab498af56c7a0689c41d4b290241f12306db4129b78244335d2c0cd290414d8881b241f2529ef3fdb33f1473e5b812c4a038c20885c07dbd2604f248c72381e3a5f14da0f4e48205c854d05f40cc56704700c53021bb0504d014004a8f7202278300e0e5517954f365080b440031057803f34907028005304248c1b064af2115d39179928a75d5cc139cb9fe2a17a2d8994e0e5cf37551368420403f3557b7362f7416500400,
  0x100165005bb05041024003d94e8b43e0420b4a8080022703e084a808001b50356c4a808000a7028d64a808000410243053e268b00a20ce907c986f04b6e622530083dc0f2956b4a033834b84b60c8a0097f00059401134056ec140012a020161ed2c1fc185180d1f52a5d88b3d02a8b85e3cc10834b80fcd56ce078960a4a0334b60c8a0093dc0f8ae2549de24202d415e353008594017f00041c0a0012a8b00a0607e0597622c7b4b22e5a5460347d4a8f40a8f30422d8994e0e55136927350420220d2e03f355b381e25829280cd2d83228024f703d65005fc000004a94c0205e8bcb98adce594017f000001b249a2c3cc104d8820c1f0151ef3fe2c179f30694b2905c0462b7387b4a4241f05f3f4f20aa2f89db4478f5055500e5260c9cd3714f3652534c400312306c614103f354a55ad280cd2d83228024f703dfc0016500453020004a94c10808498aa0707a058af56c7d4b49c41d480e1473e54b2905c044241f05f3f5b4479260c92534c400312306c43369500e54f03d4d0387f4ac614120d2e03f355280cd2d832280244700c53021fc000004a8f703e4a7304e5e01972e7f2bc1f73cdd8a85e1080c8b626104d90fcd54a0334b60c8bdd05340e834b88a0097f0000012a3dd4f03c93200170680620ce90749a07c988b05e6f04b8ae256e622215348bdd0134056ec140020c3dd4d038060749a07c988b05e6f04b8ae256e6225300e06c93200098bdd03d80f6ec140012a8a0090c9274792534db51f0400312306c4307c2541c9d56cae071474b0ab4987a0587d4c1f0151f30403f355280cd2d0387f4ae2f740f603def4d480024530204700c004aa285300e3915c21179928a75d5cc139cb9fe2a17a2d8994e0e5cf3755136965004004aa2e,
  0x172d746557165c675983d2901d010025a6302a57001c65104096ec1489c0f47c125940129c0a000f68315d01c07084a508ca36c84a520386dcfe52cfb180110950717d002755b7c0542b81e7bd2f51d2c2ad266d40d11c03000ac7c85c1ec0301c212942328db2129480e1b73f94b3ec600445f401f0151ef4bd474b02502c7a01179929cc1395c5605d409cb5d1955c624174a449229675f3650c6160833a60d055cfa041f26e2e17a2b0422d0184d015fc0022703da304d2a02165005b5034003d94e018a30880752038084ce52cfb1801117d007c0547cd372101720d333d02a7bd2f51d2c3cd290940b1e8045e64a7304e1750272d748905d29124570b78a4b82053873e814b4d71080c0fcd853039546278b85e8ac108b4067f0005940189c0f4a8086d40d10409000f653a0d054ce080071801108ca317d00520387c05452c717bd2f51d2c0940b1e804175027cd37571598905d210c2661878a4b820538830100f80c10cda5e5cc540393d02a536253cdce06c997f0005940129c0a89c0f1340510409000f653a2b040872bd50665595740b09007084a56c84a6dcfe18011175028905d8a59d3181017cfa08ca35203852c717bd2f51d2c1e8161fc5b1f52a5e5cc3d02a3cdce4a4d57f000594014a80829c0a6d40d89c0f000f68ac3f830102a1994355c1be2703d1f0492a020a702965004003d528831ee31810238c64360d30885255f14d9982a01e018820a55c1681b25978101b812d7b92dbd891ce13950321cb36d293543e0422b7397772cf20a9cda00f573c1d26a2703d1f0484d015bb050a7028003d94e8b4063a41f2620d39c820c1bc12c4a514a55d1b98890578dca1394c0e5cf3755136842031cda007b4a4814c8f20a8f573c4d015fc,
  0x1064f600979000af004000005a29c0a5740072c0300179000845740029c0a5940172c03000af0067f8a803001cb00c5e8bc078b4030022a00e26538030022d00c3953405544030014e00cda108030015100c0c104090fc030004200c195e45a2bcaa72cdb3d8025740029c0a664035940189c0f0003f00d5929c0a574000019900c161f5301ec03175027c08e7cd948905d3190d8a660660a82b5784a56b5983d2901d5a6302a5701fc04834002140689c0f47c125940129c0a0015d0000e3d802834000014d0140c10cdd0fcc87384e736805462472d748b05e6f04b2901d8ac996e4962a573068c266187104098bc076ec1429c0a214061340589c0f7f0000020d001d03d8020022f01d343d802000850192b3d8020007f0118531d94185013d02a7c8033cd291e8045e64a7304e73e818b85e8ac0b2b46272d7456c645ee332901d0100217502571592a57301c688905d661878a4b8830078b626538064a8085940129c0a89c0f7f000000f6008041ec035e5cc7cd373d02a210c23cdce06c99175028905d8a4b82b46256c640100201c685ee335715966187830071340529c0a7f00089c0f59401000f68ac0b17a2f2de2b738814c8f21a52d446281762502d5d01e2d8994e01965005b5035fc0022703ca7028003da0c01c9b078e98b85e208178adce205323c82a3d42021509840597c59383cb231022485fd31d977e0557de5c658456565e4a60a30d9b8b626538067d46b66559574071340529c0a4a8085940168c13000f68322502cdd1080c7384e0fc297364a5e0041ec0320d3983859175028459a7cd948905d3190d8a660660452b578
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 6 60) ((List.range 651).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (6, 60) ∈ E0 ∨ (60, 6) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_28022

open PEqualNP.Outside.L_lib_28022

theorem PEqualNP.Outside.L_lib_28022 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 57), (0, 67), (0, 69), (1, 37), (1, 50), (1, 51), (1, 79), (2, 34), (2, 41), (2, 42), (2, 93), (3, 7), (3, 18), (3, 26), (3, 77), (4, 12), (4, 21), (4, 73), (4, 92), (5, 11), (5, 13), (5, 54), (5, 72), (6, 38), (6, 60), (6, 84), (7, 22), (7, 70), (7, 86), (8, 31), (8, 45), (8, 63), (8, 68), (9, 38), (9, 45), (9, 66), (9, 88), (10, 48), (10, 49), (10, 55), (10, 76), (11, 25), (11, 84), (12, 84), (12, 87), (13, 48), (13, 84), (14, 39), (14, 60), (14, 71), (15, 54), (15, 72), (15, 82), (15, 91), (16, 35), (16, 44), (16, 60), (17, 19), (17, 50), (17, 79), (17, 81), (18, 60), (18, 80), (19, 56), (19, 60), (20, 28), (20, 40), (20, 54), (20, 82), (21, 40), (21, 82), (21, 87), (22, 29), (22, 44), (22, 63), (23, 29), (23, 44), (23, 60), (24, 37), (24, 51), (24, 53), (24, 78), (25, 28), (25, 36), (25, 54), (26, 78), (26, 80), (26, 86), (27, 49), (27, 57), (27, 67), (27, 76), (28, 59), (28, 62), (29, 58), (29, 59), (30, 60), (30, 88), (30, 89), (31, 60), (31, 70), (32, 82), (32, 83), (32, 87), (32, 91), (33, 60), (33, 71), (33, 80), (34, 39), (34, 60), (35, 53), (35, 78), (35, 86), (36, 59), (36, 84), (37, 60), (38, 58), (38, 61), (39, 85), (39, 93), (40, 62), (40, 92), (41, 60), (41, 89), (42, 46), (42, 81), (42, 89), (43, 48), (43, 55), (43, 84), (44, 86), (45, 58), (45, 65), (46, 52), (46, 56), (46, 74), (47, 83), (47, 84), (47, 87), (48, 72), (49, 72), (49, 91), (50, 60), (51, 75), (51, 85), (52, 64), (52, 66), (52, 90), (53, 60), (55, 73), (55, 92), (56, 81), (56, 90), (57, 59), (57, 62), (58, 63), (60, 61), (60, 64), (60, 68), (60, 77), (60, 90), (61, 88), (62, 76), (63, 70), (64, 65), (65, 66), (65, 68), (66, 74), (67, 83), (67, 91), (69, 83), (69, 84), (70, 77), (71, 75), (71, 85), (73, 84), (74, 88), (74, 89), (75, 78), (75, 80), (76, 92), (79, 85), (79, 93), (81, 93)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 6 60 edge_ok _ 10 cert cert_ok
