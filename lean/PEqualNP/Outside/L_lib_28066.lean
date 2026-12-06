import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28066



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

end PEqualNP.Outside.L_lib_28066

namespace PEqualNP.Outside.L_lib_28066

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

end PEqualNP.Outside.L_lib_28066

namespace PEqualNP.Outside.L_lib_28066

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
  [(0, 21), (0, 22), (0, 23), (0, 53), (1, 55), (1, 56), (1, 60), (1, 63), (2, 8), (2, 30),
   (2, 79), (2, 88), (3, 24), (3, 52), (3, 85), (3, 99), (4, 30), (4, 40), (4, 68), (4, 92),
   (5, 11), (5, 18), (5, 42), (5, 72), (5, 86), (6, 38), (6, 71), (6, 78), (7, 18), (7, 59),
   (7, 74), (7, 86), (8, 14), (8, 54), (8, 67), (9, 20), (9, 58), (9, 59), (9, 76), (10, 23),
   (10, 26), (10, 47), (10, 98), (11, 60), (11, 92), (12, 13), (12, 37), (12, 74), (12, 94), (13, 71),
   (13, 91), (14, 21), (14, 44), (14, 79), (15, 24), (15, 35), (15, 82), (15, 89), (16, 43), (16, 57),
   (16, 80), (16, 92), (17, 70), (17, 71), (17, 88), (18, 33), (18, 36), (19, 71), (19, 78), (19, 81),
   (20, 27), (20, 34), (20, 90), (21, 58), (21, 99), (22, 58), (22, 59), (22, 77), (23, 77), (23, 82),
   (24, 25), (24, 53), (25, 35), (25, 52), (25, 65), (26, 30), (26, 77), (27, 30), (27, 84), (28, 35),
   (28, 73), (28, 89), (28, 90), (29, 39), (29, 41), (29, 96), (29, 97), (30, 34), (30, 37), (30, 51),
   (30, 52), (30, 65), (30, 67), (30, 85), (30, 98), (31, 37), (31, 78), (31, 81), (31, 94), (32, 51),
   (32, 56), (32, 60), (33, 70), (33, 72), (33, 88), (34, 59), (35, 84), (36, 37), (36, 70), (36, 81),
   (37, 77), (38, 42), (38, 72), (38, 75), (39, 62), (39, 80), (39, 92), (40, 49), (40, 56), (40, 63),
   (41, 55), (41, 60), (41, 80), (42, 71), (43, 51), (43, 95), (44, 54), (44, 58), (44, 76), (45, 51),
   (45, 62), (45, 93), (46, 51), (46, 64), (46, 93), (47, 50), (47, 82), (47, 89), (48, 71), (48, 88),
   (48, 91), (49, 62), (49, 92), (49, 93), (50, 57), (50, 66), (50, 71), (50, 98), (51, 68), (51, 69),
   (51, 96), (51, 97), (53, 82), (53, 99), (54, 73), (54, 87), (55, 64), (55, 95), (56, 68), (57, 87),
   (60, 97), (61, 72), (61, 75), (61, 88), (61, 91), (62, 96), (63, 64), (63, 93), (64, 69), (65, 84),
   (66, 73), (66, 87), (66, 89), (67, 87), (69, 70), (69, 95), (70, 83), (71, 74), (71, 83), (71, 86),
   (73, 76), (75, 78), (75, 94), (76, 90), (79, 85), (79, 99), (80, 95), (81, 83), (84, 90), (91, 94)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]

def cert : List ℕ := [
  0x10b101288ff2a0bf2240084c216b9aa2f42636dc837d2e698481c8146a5b71c52a3748d0006e6a8cb290968d8978a6727266c5d03f5ce683a5d548e255c66d002136b826305b528c496b69a6c5317d0551e0157deb61dd367a8537b5a9300212f5a41d532758507649f76ea57e6967204d6a84871e6b715d709cb17a5cb69dc85c83f39828368265d6693add637d2e6d84a1c8146d5ba6a5b71c52a328233349c6bdf63a5d2325bc5c66d1bca56ccab2fc893748d0021308501288537aeb67b5377d8551e0157d69a1d52f6b0496c4b60a8081dd330a4b8001ae7a0267e1d927c537b6b77ad367e0551d8157d69a1d52f6b0496c5251b0137de951ad216a04869c991e534768507a5a775da42f021304978dc96764988a6727266c5d03f5ce686d04a09c906ddbb6adb81a52648e255c66d3a5d26bdf62fc89002136c9013349c054754bdac125b1a71f8155f7ad8774d9ea14ded734de099f5a50db720dd234006b9e81e1a72642839dd73acb37104d0a80871ea40a4b8000e87202676498020292e02b2cdd8140ea0a1d7a8ce775dc4135c7a9e381823b6b1db698003a1c809a3630497125b1891ad3e5260c85003d258a4533f4553be261744e03a25aec4b3d84d09c00489ae8a2372585076da676533300211d8152f5a71d5357a0537aeb67b5cd7d855378267d69436dc8698486a5211a8137e69c1e5311b5256c04975cb76b4b42fc893748d000686b9aa09c9073ce20040074c01718e2004003748d688e2004002fc89678b60000093c0066cb60000080488660b60000065487654b60000062484648b6000004ec8363cb6000004d482624b60000033c815acb6000002947e594b60000027c753c4e20040013427258b60000006c20204b60000003c0d,
  0x117627af2253f2381805003e3b3e0553bc0014a288d84f2ed34768501e099764987a5a7725d92f0213a828304a375cbb3a4bd6984809c906adca3782639dd436d2c6c84a1b8146d5ba6a5b71c52a328233349c1a526325bc1cca740caa6dcad2fc893748d00213095ae272b77e0557b0537de957ad366a0481d81569c991e5347685076498725d93a82839dd46c89c4002c7d69a3fdf51d52f6b0496c4bf7a5a72f021304a375cbb3a4bd09c906adb81a52640caa6dcad2fc8900213095ae3349c121a9485a72646a04c794c46d494001a1ae6a9e86c4bf0a0eb764e7751c8261b2129d8141b528ddb699d72ec0084db66b8263a0c128dd46c84a398bb6d4a330021716a32f5a42fc89002136d9ae098e875cbb125ad7d5b12d8fe0b02a02101748292c800409ae098e92f6725d03f8a0965ce6b8d8977184d725d93a82848e255c66d002136b826710c1398e82ec21304972f5a48dcf6758501280e76cb913cf5764980a8087084c7266c09cb16fcc05d03f398280b0095ce683a5d50bcbb6d04a1c0146ddbb1cd2b3302332ca40c4c56ad22828581b0138269e706981ad240a4b56b8bd3add34082c404a281cae6ccab3fca81bca51a526325bc5c66d2fc891342700213084a20a0e775ce92c9c413428021c9a942b2e5da141d7691c79acbc085720fcc16a5759a5ec14dd927db6129ebad9e972db56e9f6154da098ca08df9a58df728cd6e1aa2f5f5a68272d1ac124c96f1719b5b32aceb74db17dd020b101288ff2a0bf224dd2340084c216b8bdaddf8155ec14df7a55eb4d9a812076055a7264794d1da141d9261e969dd7691c99b0bc085740fcc128d739a0e9755b4129b76eccc08ccb290c96f1719b46f295b32ac272d0754bdf5a69ac125b17dd02,
  0x1838596f04b836856e682001466ea1063cee07cb5614b35fa46188ee0a6439cced76976100b16197b8324818d140be4b92a4591d1382000930f05e1104dcec1863fa4a3d7eda211d040b5a5915097e80090106681393ad73360d62b81e7f0de2ad7a8785c8853f1f0161fd3d34824345c05983d594d51eccf0e0e788eab738c12b57533c81001625a1464309a6ecea5dcaa07a183a0ad5ed93a10af5da20171bc12e1faa5b9a81ca139cd3643a02e235003d3447e389bb305cf39c5f42400589f25190c25530470383a411185131750e8705b7b85486e207c61d47831484e4001f21793047192860e811191a258f8de1a16d2e0d21d8853386c004c192861213903147ce4484e2001f225530471ce6e87e3883c57e01584d34282e0e80b43e060f4da001624303873ce7192538fe51395320d0400312f8643f3864f0000010930474e5380ab5de1f37a1816dfd35a1d44cd9434600445d439ee1521b881f18745f4249b55c007c8951f9ce6e91f390446468964e848685b6f04b865776e5742a8e087cde7f4d63650d18011174c463e374b834876214ce1b17d0926d57000954c07e739ba484e212db9a81bd5d9ca138ae079cdaa8ad5ee201722333000269ce6e8d8878aa3801d2a57029d397f8561f0167eeb81ed3e2947e0007e7f21f3781b275642655c630433502562e8035dc3624840009a361fd3584362e80635647f0562701b7edc22655c3502535d722b01e7feba2bd7c624840009a360aa88ccc70dfc158d6095ff5c0d95cca8074a74e47c059fbae07b4fa1e17221aaa235f1cc138ae079cba80ab5d1b812dbda119211191a24ad5e21a16e19444d542ca51f8001f9ce6ea1c6385d3102e42e0443e007284e52838736a15265300146431ce6ecc1,
  0x100186900f6932343f22a188f2775e20b4ec0a466048ef7846547a2c17a2f3dd2b3d000900f6932348a862461063c0f40a8f378cf5269280cc1c0192d8c01f2841b080003d92a8bcf7849380d51a0c1373b117859118363017e338c9798b1352080093234460f04acf407cb3610b55fe44188f00a6439cced769761017b8b57982d2c0cd120bd298c5118363017e3385d180c11784cb160182108f80ad859f52b8bcfb7ccef779a211e2c179e4149e3aca47921a59151b849158262f47de74723c185380d46604a3f7f1377e465455063c935208003f186900f6932348a862680f28363017d103b2338c9798b12a0cd2978cf20a8f52681c0192d8c01f284f177e2e179e614a2d479e546c64048670b5e37c8f80acfb604b207cb53c8b161a4818e4b929360d5393ac1b08135208003f2403da4c8d22a189a0418f28363017d103b2338c9798b12a0cd2978cf20a8f52681c0192d8c01f2862e17a2d47864048670b5e3774ec0a4ef3c8f15fc1b08000900f6932348a862419372d4f21863face3d7ede4149040b5e7471094580090106788670b5e33c82a4a0333d49a4ae32070068c85f07ca14b62d8c60d8b85e5e840440ec8b5e15e5db3c57f5de739086291d859164706c20000f6932348a9372d4ef3c93f8805c1f01687cde1fd3d34824345c05983d594d51eccf0e0e7738ef88ccc7f4d6364f072ea02ad746e04b8768a6f6846484433c81001625a10c1789a641ba638f10f56770165354d00903802cd34f43d3447e37a1e3be21aa83b365cc139fd358d93c0cf204005a05e269ba63a1c2a9ca738ef16e1b5e219444ac0785c044af5cc614340017a1c2a8d93c0c4170111fd401850d8885c360e00005e269ba63a1c2a9ce8821e3bc385265652e54,
  0x1a11bc12e195ddb95d0d55c4aa4619521c0058968259580d1ba2449a4311806c9d57899558d809492068d743095424002589a3505f464ce660450d80a65e8c0ccc983859518ee846635703b83685638f16463856e354c0d664e8a86511870f01701117d092501a24d562601b2755e1850d360cc654870009158968259580d1ba2690c2a91882d78101120bd779cd118364218a3017e456123385cb207d180c0b16011784cf80ad82108fb7cd859f5e4149a211de3ac9a1a4647921a59151b849158263c185380d63f7f1377e506459e777d7b770b55fcf03f1298b8ed7822a3c93520800900f693234618fc188f2839120be3217d113b231859799d1160c11985184109839f244189a03ae479211b84915825380d53792a4a18e4961a4360cb007cb3604fa0acf97c9e245135208003f1869024c8d0624a0b479906458121951b19c2d7905200240189e6419e24505278eb279d1c8f061198128fdfc19515418de444ec795de5e5db3b829001869024c8d0623b1283c0fc0cd2b8c92d8b63217d7a1023183577828008d1285e1113b03045e16466148c05f610428ce0e60e7c4482f680eb46e12456094e0354dcec4d482001869024c8d0f05e106440de3a11d39443375f35540024618179924c0d64fe201707c05a1f3787f4f4d2090d1701660f5653547b33c3839dce3e623331fd358cf20400589684309a6e8d82a8cc0f565355677003802cd00903b364d34f43d345cc1387e379cbaa61e381fd358cf204005a09a6e8d82a9ce3e42f4460a44e0e5d8408c85f5e6748c616910624583091e4846e12456094e0354de4a928639258690d832c01f2cd813e82b3e5f27885279ddf5eddc2d57f3c0f4796b341dfc466148f861610428f69160e7c680f24d482,
  0x11850d8685b3602586577355712a81e2bd388768a64844646832b5756e84b6e47e0e4d25783c73605586024302e6f65443e005283863e8551e5535d5d0016226c5c4294883539369ce1383c02dcbaa43b3421e1707c07621ae5fc159fb708d4096235f0d95ccd7575ffa058c10d8b58d892100026dcc0e0af4e01e2b57b2bd738805c3602587eb8355c27e8567f41d1f4d00e80b88eab0f4da7384e72ea02ad7435d5d7fe816304362d63624840009b730386e47e0587b4f87f4ea1e170a807621ae4a75bca51f8008887c7f41d06c9d584995593e0d8920693d2389522c160141524c1924a541960415e57ac203ab5de145dd414560405931c34475e121812010114cd3b20e012200f034002445a58a585a0965609a4dd1d26d3505d2d77c850d47f0009116962961682595804533078af5e4ab5c61c16cd44661b4485e35a19a21318d58e1115a0ed93a1d5d98e104c191a0cad5d5464cdba47400169625a096560910d09a474050648f0548a4f8362481a4f560255574ec83000960589b4d4c6158100c80a165030dccb430ea52838526536e91d00091169625a096560345189a4cc4565e8c664ce838590d80a836550ccc96548700034841474c051776af786ae950658105795c9480c918048800258778174b4d617d1986577355712a91a474e54c63587ea95683b7284e5766373ea264e842bd76840596f04b83e8c836556e6526584551838664ce52ccb0d80a0ccc61581073605525ff165034311810cdd7cd556548700091169625a096560346e89a4741a254e224d561fd402601b8885c2755e8857b360e02b01e001f2259ba268ae73a1e4c11c2a91a339981143602997a30333260e165463ba0da161198d8e3c55c0ed918e15b8d5303585f46593,
  0x1686918c05f8f0618ce7a8fe5c3eded5f841538396967e606785465a618de534725ac785f47b4d482000620263493240378334ae2f4b62d8b05e5e8408ade05ddda001285e22e3b4fc600f80acb007cfb7ccb3611e414a44189e3aca479223c185380d63f7f1377e6439cd0645976101e777d7b770b55fcf0379798b12a0cd298c5118363017e339ea2d2817e1041c019817ad2d7941f26cf63c8fd4dd7d1ed352081b08000188098d24c901863791f8b85e198128ade0195153b0fc418de000628d24c901868b1104a1783c0de17a2d8be2b7812a0ccec0a52d8b4f17717a1017982d120bd298c5118363017d779ce3385e42189180c2479211b849158262f47d380d46604a45611377e4ef7786546cb207d06451e4148b1619e3ac91784e4818e3c1858210a4b9963f971859656c0f94e0e5e77d16f7c5517b8b56094d1c96b1e13520800188098d24c901863f5370d12f8dd318698e1111e0c593a29218851d8721c16dee1521b449f143c5e04461434d8096195dcd55c4aa078af4e0394f9cda84ad5d5ba12dbd4e9b94ed338d95c0ed91a195b98a0e1660d4e611a35981159733549328340290b4083331856040594185d421de4b492068164d4d75749555c9a4dc3720012010114cdf35559521c0f034002445a58a585a096561330b90f8190d809ce139600f1cb3615f348005890a730394f831486214761c8705b7b85486d127c50f1781147e1a1850d4c034360254be378657735571638442a93a64e84001f23585c641326f53a348381f95e0f1cd815618090c0b90f8014a0e147948005889b429486e53b151ef871f143d1c0c45e045218846144d1f86a1c16d300d219a212f8de1b5e18e110ac07993a10af5d8007c85c641322a9bd4e81117d12,
  0x1148f9459e3ac9e74723c1846604a3f7f065455063ae47921380d537845180c1a19f11784d35208001891a900fc4a17860d3f17e339ea318597e105160c1819e11b85586109839f185965a011d4e0e5a5a4d51976404fda391119845360d53992e4c3794d1c97d1ed3520800188098d0de1863daca3f971e24514e0e5e77d1517b8fc0acf94fd4d1c97d1ecb5621077e513821360d53992cfb7c16c0f96f99a4c3796b1e13520800188098d2404fc415fe7a605eb8c85f3d82a8c6313cde34a1373d49a070064b63007ca18b85e8ade05ddda8b51e3b029190123c5df3bd7e19c2d799142c81f78df22c58006c20000625f2342d10644a403e53f831140bd7a101113b1798b12a0cc008d1125d92c4a1370486546c6747de414a2e3f1e3774ec0a4f17717a101779ce4218a45610ef5f8b207cb161a4818e4b9956c0f96f7c4b5608fc0acf94597982d120be4792115825380d537845180c1298c517859118363017e339e97e105819e11b85586109834dd85964fb7b54e0e5e7ad1a5a4d51976403794d1c96b1e17d1ed3520800188098d24c378121951b19d1f790528b8fc78ddd3b0293c5dc5e8405de7390862915843bd7e2c81f2c5869206392e655b03e5bdf12d5823f02b3e5165e60b4482f4a6314460d8c05f8ce174603091e4846e12456094e0354de44688476867c45e134d482000625aa34931a4798fa60d3718a439ce4561176100b207d7b770b55fcf00a4ed3f22f47c66048ef7786546de4149e37c8b160000189e6919285e0f94583e5b6655bdf1928633f02b925863e5802c01f2cd849106290e735d8405eddc2d57f3c0293b4fc3bdde790528bd1f79d1c198125e60b195154482f418eb91e48456094e0354de44688474a6314460d78eb2,
  0x102472315ae41df9466116764192e4a000623f1378d2405d92d2780607c9e0749a678463d02a66e5e3cde606c200019c3d9531ed1e190128b05e19c2d8ade078ddd0006241a408b8ed1e273908625d962915842c81f2c586920639364b91e484e0354dd653b56492e655b03e5bdf12d5823f02b3e5513eded538395465d9014e3d5ea5f8416067b4b6334560f8d0de5f47b5ac78534724d482000620247282976589100be4591d13820004512c3d0b43b1375962f4a8338b05e4a4a08bd1f198121951b790528ade078ddd4b6333d5ea5f8416067b8d0de5f47b79eb49014e00062024ed590a08bde24a0333c0294ae2c3bddb5e0405ed5f0012c3d0b4911763b16207cb160cb35fa42188ee0a6479d4f1770002d2443b17b57c2f4460a44e085d8404d8355ee754e648919165e62c4a8334a4a08bd1f198121951b7905278df24560f4b6333d5ea5f8416067b8d0de5f47b79eb49014e4d48200062024f9545862c01f920639364b2cd849106290e735d8405eddc92e653c0295b03e3b4fc5bdf12d5825e62c3f14e4a8334a4a03bdde7905278eb291e488bd1f79d1c8f0614e035198128fdfc4ddf919515418eb534725ac7846e184b6333d5ea616775f8416067b8d0de5f47b4d482000620264053806074a007c9b8b05e3d82a8ae2e3cde306c20000f48b929282444d835688474e4eb686918f0618fe5c538396967e5465a6184260d514d4820014c46984901063ac354de114e4eb460306867c45e134d4820011a9010660d510486747065455e6459063ae47921380d537911a211da1a463c184f80ae3f970fb7b54e0e5a59f95196986109834fd798b12a0cd4d1c91b8612d8cd859dd7e105819ee343797d1ed352080018809900fc4a14e7ccfa0ade4,
  0x1315ae466116764192e4a000084de342c94e5b0ec5d92d285e75503a3d02a54c7b3cde93dde55f0414b0335fe7a4ae328c85f8c5666055155db23182230db35a83e5be6693063925862c01f5b5f053ded2cd813e82b3e4a12d5859186290e734a62b3b5da5d89e02472315ae41df946611676419164792e4a000623f1378d24027839536585447460842030036167702c7c5f84161e15468305f67945e16000084614e602315983a5547654c7b028033ddeb0347d0000867156605510a4f177cef5f9e6450b207de37c8b16000018906900ec2d0f9286765f0416094e605eb5b0a13d8f78b85e8b51e1901219c2d78df23e02b3ed643b5515fe7a4ae328c85f8c6318ae2e4a1374b49e0247241df944e08000623f1378d2405d89e0f96b6cd6f998c208a4c18cc76ca49619560e8b007d531ecb55fcf726cf00a41e018ef7855579c1d26a2c178f42822f2856d7c0b3604c56b99d9064b92a2b8b81b08000021375d92c4a52a3b0fb5906392664935885a83e2d1625bcde3d49a55de8070063d8f707ca1315ae9164792e4a06c20000084dd764b12a3b16c8bca107cb5620b36064c18cfa0ae49990f97bd6a0f96d5396f379839d97c105817ad577a0f63de2e1e0b15f4091c8c56b9077e64b9292b8c97f9e800188fc4de408cced5461561842468eb6165953839535ec544743e02b030033edf002c79000083f106901825b54e0e9536c1551d8c20880a00cc76d40d1e800020c45596f3783045e1646e158c05f618428ce7a6167760e585f841530395f5e96047d544743c82a030033d5e702c765503a54c7b55db23182230db35a83e5be6693063925862c01f5b5f053ded2cd813e82b3e5f27891479ddf2d57f3c0293b4783bddb5e0408be305ee2d3dde5,
  0x137a41ad16e0f96b9924818e4d621e6148b407de3774b15f4ec591280cd2b285e57cd6d7c0b3604fa0acf90b577829100bd819ed2d8cd1583e3427a4b92a4591d13821077e4c56b8091c800188fc4dc2d7a57c104f20a97f1f0f77a00a00d563780d1e96e0f96b9924818e4d620b407cb160e4218a479d57a101798b0f579000020c49124a601762c96c4aca10181f26c1d268f61ecf4280f378d282862f47d571dc660480c00c6546c0b1cde41494e0e5e7ad151976400b5e37c94d7b0091c99d9052d8cd77829100bd1583e34279138201b08000188fc4dcf90b6755e840919165e62c4a833000624b1763e5e64a0a117a2b8ba2f3dd280cd2b790f40a8f77a0f37a62d479563797c104640496e0f97f9dc670b56d539843ac091c8c56b9077e52d8cd819ed8384d160c11b86234279198454d7b16b7bde37c800188fc4dcf99002d0cd29280f52681c0192d7941f26cf61ecf37a57c1057f9e92b8ca3217e31859160c22f47d1b855811f5571dc66049861080c00c6546d859640b1cde41494e0e5e37c94d7b0f80acfb285839f1a011de7ad1a5a4d5197640278091c9198459d905a39101b08000188fc4de34279e75503a3d02a54c7b0019c558f23d87b79d540e8f40a9531ecf37a4f77957c1052c0cd7f9e92b8ca3217e3159981545576c8c6088c36cd6a0f96f99a4c18e49618b007cb56164618a439cd298ad76284ed775e2149e57cd6d7c14f7b4b3604c56b9198459d9064591e4b92800021378d1e63eca18ca3217d2a592318c5284dd2d28513820b36054f7b56d7c000021378d0fb3b176284415f5e95fe7a3c82a8c85f3d5e78c5665503a6055155db23182230db35a83e5be6693063925862c01f2d57f3c0293bddb5e04054c7b5ee2d3dde5,
  0x15e4de3b5dd7885279d1c198123bde11951e8b05e8ae2e5de2b4a0338bcf74ade43d02a3cde95f0416067b4b6338d09e3dc465fd37795f35b5f02cd810247291e484e0354dc2d4d482000623f0fb279dc5e8403c0295e4de3b5dd788523bde179eb48b05e900f48bcf78ae2e5de2b4a0a14ac9e91e482cd81795f35fd373dc465b5f04e0354dc2d024724d482000623f0fb8d09e1d80a00d540e80d27553118f52681c019577a01f26cc76bd9f9081b08000021395b0f7118405eddc5e4de3c0f43b5dd41dfc788528f86179d1c8f65b19812530391951e5465a8b05e618f28bcf791e489364b2cd8153ded795f34ac9e5de2b8ae2e466178c85f8c6314a0a15fd375b5f04e0354dc2d024724d482000623f0fb8d2403d8f4275531180c00cf57a80b1f0c76bd9f90800021395b17f4dc4261e786161460041460305f67945e168c05f8ce0e4482f444ec5e4de3b5dd60e58788525303979eb45465d900a14560946e1291e484e0354dc2d2cd8153ded795f34d482000623f0fb8d1285f8a107cb160cb55fe42188f00a6459d0ef76c00918b23b1793781f2c5832d57f908623c029916743bddb5e0ec4402f3b47844e0e41dfc8c85f8f8618c6798f65b5f04153039606785465a618f24560991e489364b4e0354dc2d2cd8153ded3dde58be304b0334ac9e4d482000623f0fb8d1285fa402865d900f23dde854039536586084261e78600415583a5fc7c55476028030349d54c4661614460305f67945e168c05f8ce323d5e40247231daf46e1267e429364b4e0354dc2d53ded5b5f04d482000623f0fb8d12b2782230db3315b15a83e5503a5bc7a55c77000c65b1520349d0181d2741f26d9c118f60a99b978f37981b08000678f454c463dcf77a22e1e156,
  0x18b12a0cd1b84a47920f80acfb2792d8ce342856c118f63c9380d5370b4091c93520800188fc4a0a1a45a011e3c185a39f63facd84109e414a4197587969e7471500e4660494f1cc65479839d80a00e2c1797c1040d1ea2f3dd7f7a95579d2b790f40aa2b8b8f378d283c8091c8c76bda5915380d5370b54d7b16b7bde37c8f80acfb279819ee342853520800188fc3d8f23ad07455859dc640497e10641ad0674717d7a5e6458f20a9798b0f57912a0cd1b84a47921380d5370b54d7b0f80acfb2792d8cd819ee342853520800188fc3d9283cab479852900eb7951b41d1561659190125383919d1f544748b8a0030033d49a02c79070065b04607c9b3d8f24a0a10247246e124e0354dc2d535ec78df23e02b3ec9e06c204d482000623f234284f29065d61e5a5403953c73028030347a555e73d02a0247231daf9364b4e0354dc2d535ec5adef3e02b3ec9e3cde34a0a14d482000623f2343d8f2088c56d0c36c16c0f9520e96f1e9571dc003196a5500d1e94e41d1560d3f19012906b419d1c799165e62c4a8335b0464b5e53d8a10247246e1291e484e0354dc2d3e02b3ec9e4d482000623f2344a0a197d9c1ed540e8f37a5536c17c104c20897f9e8c56d23217d6c0fa31835811f56f1e9571dd100bc0c00d1382c0b1cd784594e0e5e7ad15197640284091c8c76bd1582647921380d5370b54d7b16b7bcf80acfb2793520800188fc8d1283d8a11057f9e97d7a63217cf20aa31834f579d100bd540e91382d536c178458c2089e7470c56d0660496c0f8654556f1e9571dd063ac0c00d859640b1cd4e0e5819e151969863c8091c8c76bd158251b84a479224d92d380d5370b54d7b16b7bcf80acfb2793520800188fc8d1283da40285dc5e8403c029,
  0x10b6795f0418c05f6047d8ce0e030034482f02c73444ec538395e674534769106290d832c01f2cd87928639364b91e4846e12456094e0354dc749266430db3024722d582545ee3f02b5fdea8bcf74ade43d02a3cc2d4d482000624a0f6902345ac76109879e18585180105180c17d9e51785a3017e33839120bd113b179378ed1e1077f23e1863d96d839600018928902345fa2e4511a918b2534766c9561ecc60899d904c56b8003d8f2309371d2735d840908625eddc915843c0292c81f3b4fc2c5865e60b920634482f9364b91e48456098bd1f4e035198124ddf93bdde1951b419147905278eb28f0618fe5c538744460d8c05f8ce7a5f8416047d0300392e6502c795b02d5f5e9024722d58279df43f02b4d482000624a2408d0f30b4405de735ed5f90862915842c81f2c5865e60b3b5dd920634482f789149364b91e484560941dfc4e0358f8614de118f65b4616653039024722d582545ee79df43f02b4460d4d482000629024a60231538741863f9723dac94e599e245119845077e63017d360d6339e9396bd7e104c6275811f40c00c0b0b56a0f8091c96f7c5e77d0fc0ad537997d7a5352080018928902343cd6c0b42f444ec44e0e5e4de8c85f2cd878c61692863458309364b91e4846e12456093b5dd4e03578914466144ddae41dfc61042310228f86161e7831db28f65b60e58600415583a530395fc7c5547653c73545ee79df43f02b54de65f5e930db3926644d482000624a2408d0f35ac0b0b6b479852900eb7951b41d151901219d1f8b8a04a0a1616595383954474030033d49a02c79070065b04607c9b3d8f278df2535ec3e02b3ec9e46e124e0354dc2d0247206c204d482000623f02b45506539834fc6404a41ad067471e645979,
  0x110a3f971878554e5991a0c1a391119845077e4091c9e77d0fc0ad17859859dd7e1057d9e400189808c5370be73908625d962915842c81f2c5869206392e655b1379364b91e484e0354dd653b42d5f8415f5e93c82a5e62c3d5e44a8336067b4b6334560f8d022024722d5823f02b4d482000624a0f6088121951b19d1f790528b8fc78ddd79df43f02b000624a1783b42d0486546c6747de414a2e3f1e3774ec57d7a1017982d120bd118363017e339e97e105779cd7d7a642188f20aa45610f579cb207d540e8b1619536c24818cc208a4d92e4792115824c76bd380d5371cd811f5571dc0c00e4b994c56d00b1e56c0e4091c8b5609e77d0fc0ada5a4e400b53520800189283da340883045e1646e158c05f618428ce7a616775f84160e7c5f5e9680473c87b68e446764146611000f669234559804dc730e54d9614f1cd821080a00d879e00d1f58585180105180c17d9e51785a3017e33839120bd113b179378ed5f4b007cb361e4a18d7f4de4d92e479211b84915825380d5371da49990c36cd6a0f8091c8b5609517b96f7c4fc0ada5a4e400b53520800189283da345b0390c1178591b8563017d8610a339e9859dd7e10581545839f1576c97d7a5a011cc6088f21d1a39119d90519844c56b800020f669234309371d8121951b19d1f790528b8fc78ddd3b1625de7390862915842c81f2c5869206392e655b1379364b91e484e0354dc765f8415f5e93c82a5e62c3d5e44a8336067b4b6334560f8d02d024722d58279df43f02b4d482000624a0f69002d775e2450ec595077e4b5609e77d0fc0ac0018a404512c3d1371d8354de414e5af6707b3187a55c770300302c795b03e5ac76555e73d02a3cc2d024725bdf13f02b4d482000624a0f690234,
  0x10c593a29218861c16e1b4485e04461434d8096195dcd55c4aa078af4e1cda84ad5d5ba12dbd4e9338d95c0ed91a195b98a0e16611a3598115b94ee0d4e4d757597335493289a06c340289d584372013e0d8120113d2381121416015de1451d870995585d4201522839349dd4150b40833319ee150920695e0f056041f1934955696150859401420dc8205de1ac5459448551819256584cc81199411bdf35555900d9521d3b20c0f0340000c96245625a05a01917188030015900de44a8033d02a3dc063cde34a0220006200ddd788523b0297951b3bd7e190122c81f3c5e219d1f2c5868b8a0920633d49a92e65070065b04607c9b024722d58279df43f02b4a0229364b4e0354dc2d06c204d482000623dc0600c0b1e40d1e96c0f96b9924818e4b61cb20bcef7862c1795579e2f3dcf40a8091c96f7c4fc0acf378e2b8b928088c76be4d92d380d5370b535208001892a3d8037717a100f00a579378ed5f4b007cb5608fc0ad778ad2808a47921380d5370b53520800188ee2c82f46de414864049e37746747cec58a2e280f52681c0192d7941f26cf60b64591cb5609e77d0fc0ad778ad280881b08000189370b479028035b03e034775adb35587b30874024725bdf13f02b3cde34a02267641000624dcf60b673908625d962915842c81f2c5869206392e655b0469364b91e484e0354dd654560f8d05f8c42f3b42d8ce325e62c3d49a4a833070064b5e507c9b3d822024722d5823f02b4d48206c20000624a0229ce421897658a45610b207cb161a4818e4b9956c4de4d92e47921380d5370bd7e1057d9e4091c8b5608fc0ad817acf52681c0181f26ced0b5798b12a0cd2d794f6089352081b08000189288c42faca3c185e245241a4da411da19f182,
  0x1841306e652518385243026d3505d2d77c850d47f0400452ccb04c800d82b03c0d56403000915885a0e10a259cc9602b078af5e4ab5c61c16cd44661b4485e35a19a218e11191a0cad5d40025891269924c1bb0ce63841305703b5182a56e354c02f64e842bd766f04b87ea96e6a07284e73ce76ee53435ff5640300096245620e1cc0d09a524303585f466195dcd55c4aa4691d39443375f35540025891269ba73a1e2b9924c02f0b90d40d0f800580414a0e057319474c032028350b4170821107d490adf355400258915885a0e10a732580d82bac256195de14655089dd415e121856040120105931c111fc0f0340016a58058350b4d617d1986577355712a91a474e54c42a26d3564e842bd7605d2d6f04b77d0687ea96e6a0160107284e51cc915cc673ce70c80a6ee53435ff0d4ca10cdd7cd55000962456216838732580d9490acee84663638445703b6463856e3556403001ba519924c42a0689556893229420dc140154594419256581965508817081cd815497fd0c0b90b804393495e0f257515615088205de141d0f410854043732081199411bc0000c967c96216c2915e03ab605249de14418015ddabc1524e012200078016954220d12f8dd318698e1111e0c593a29218851d8721c16dee1521b449f143c5e04461434d8096195dcd55c5338d8aa0795c0ecad5d591a195b989ba12e0e165bd04a0d4e4af4e1b94ecd75749a06c9d584995585d4213e0d8920693d2389522e1107d5900d3b20c00259f2588360e10a521cc05c20028353343332596115460e199a354b95d9521c000d9488441f8d9324e95c0ed91a195b98a0e16611a3598115973343402833325460e14b9515900d9521c007c8365205c35a0c6f4120d12f8dd318698e1111e,
  0x104a1107d490d5ffa058c10d8b58cd75749a06c9d584995585d4213e0d8920693d2389522c16089e141c373205a0ae54195f3554cf205892113b20c00258910f10e1625659a580acd9730300e80b001f20f05c26e106f0380e44b6f6a26e5747384e2a81e736aa2b57b2bd738805c3602587eb8355c27e8567f41d88d401f8161f53c3402434dc15a03d594d51eccf0e03372e044282e6ee53435ff35d5d7fe816304362d6333c81624840003c4396626d490d44b6f6a26e47e7384e734d90e80b0003c26dba728380cd746e04b2a81e6ec2f2b57b2bd738805c3602587eb8355c27e8567f41d1f53c3402488eab34dc17384e5a03d72cd8594d50e0306f4127fe81630438441f62d6335d5d0dc802681b04804275612655617508044854f8362481a7792d4f48e2548b0582b73605525ff4302e42d020ccc6158107cd5533c816248403c0d4ec83000962450e161669605a0ac2f6e84b2bd386e47e35d5d001f27305c26e106f0380c255518388301252e54001f25205c0d8d66f4120ed5b9895d8da0e165320d20da152f8dd318698e1111e0c593a29218851d8721c16dee1521b449f143c5e04461434d8096195dcd55c4aa07991a0cad5d55900c007c85c35a102b9bb0bea97284e8782f73ea22bd766f04b6ec334c6355683b64e8757663841306e6525183852ccb0d80a0d42d26d3556403000962465816832521cc0582b329480803402837200120101121416015de14415229dd4143331892068560409556859401420dc8205de1ac5459448551819256580adcd3643a02d0b804393495e0f161520880608b5303d35d680185b0a481198871a5411bdf35540f0340000c962456201aa97284e8782f73ea22bd766f04b6ec334c6355683b64e8757663,
  0x14305b109469612d2101777d0620d000008005c59104d97304e0e80b72ea90f4d7878e05a0cc2ad713655e351192701b1781126556175082481a2555a508375164e185107c8414c6355683b2bd7664e87576636f04b841306e6525182b0d4ca6ee5373ce7435ff5640300140259f0589490e09a0ad5c351192601b178112755e1850d1750e360417b854000967c16252438269922b9307c8418e1903c5300ac5f46494068d5570935589806c9d578d83316935c3c02c3b365cc139cba818fa08ab5d1b812dbd109bb94dcf39d0d7fc00500967c16252438269460acd97304e0e80b72ea90f4d7878e05a0cc2ad713511917811185107c8413655e2701b26556175082481a2542b4c42a64e842bd766ee5373ce7435ff00140259f0589490e09a519bd108d90e80b7304e0f4d772ea95a0cc8791a2ac404761c7b8546ee5373ce7435ff000967c16252438268ae64930361f2104e817d19865773557100096269924c1f2470ab1021c470e97b8547ce4e5103750d5a001407c16243038519302542b5d1b812caa079bb0bcad5ecaf5ce20170d80961fae0d5709fa159fd076235007e0587d4f0d0090d3705680f5653547b33c380e9bd04a1107c370f9ffa058c10d490d58b58cd75749a06c9d5853e0d93d23816014995585d420152289206895569420dde1ac54594419256580ad6752e5751459400880608205d0f80c8b5248550c3d35162019f355481198871a5411bccf205892113b20c0000c9624406145dd415df21456040100105b320132000f03400161e00dc3e0e5bd04a1107cd7574007c83c1709b520380d83a5d1b812caa079bb0bcad5ecaf5ce20170d80961fae0d5709fa159fd076235007e0587d4f0d0090d3705680f5653547b33c380e5bd,
  0x15d4ac078ab5c4d9578d44649c06c5e044995585d4209206895569420dd4593861441f211d318d55a0ed5d98e104c0351885b10881198871a5411bdf15508e064910188d1b01718caf5d9cfa89460e14b9514917d5900c0000c965889a6f50c17824345c034d3d5983d1f8475a54c22818225485803c594d557cd20e0616ed752b01e2ac404761c7b8542bd7664e8433c8100086259f05889a6f50c4c1f211cd70f00b5a0610ecd97304e72ea98791a6ed752b01e2ac4064e844761c7b8542bd7673ea2000967c162269bd431307c8381841b27561265564f8362481a4f48e2548b4ec83000962681718d5a2501a5083724c8a51651050059602d064928105780ead778517750515810164c778486048040447f8048803c0d001402585a0d4161884e734d972ea90e80b8791a0f4d12ac401f8472bd7664e8473ea24761c7b854000967c162269bd431f26e8385a1301855c351192601b178112755e1850d360cc2ad746e04b6f45f1750e7b8547cc5e1fd3d34824345c05983d5a54c22818225485803c594d557cd20e02b26d3505c4616c426ee53435ff0d4ca2046621c695046f7c55423819244062346c33c8100003259625245f1493011d93a110d7fdbb94c00259f058949269681f9f26f45f330ab5c4d9578d44649c06c5e044995585d4209206895569420dd459386144000500965890c6e89a5a1f317a1c470477b854000967c162431ba269681f9bd4c1f211e63841305703b5182a56e350d4ca6ee535640300149649311481b265562755e2481a360cc254e22ac4064e8473ea2000965890c6e89a5a07e6f5f24713011c0a0dc3e0ccc6786ae15810810571644180c9180488000800d05a05c460f15f805615090a0b88205d0f410854040020162,
  0x11785b87579866882b81e63844646832b57564e876e84b841306e6525183852ccb0d80a0ccc61581016503430740d46216d07780222ad71950653511986d1296495178113647306005175080548a2481a95e502555a508375164e185107c8296f45e05c6321c695046f5245f0000325962268290f1615215f348880603839c8b531ce305683a9474c211a1d921118fa221816e1d5e4ae07991a0cad5d5ba1d000219625209a6f0d8868aa0d10c1d05b8757986d122b81e178e82ac40866884c635638445683b646832b57564e87576636e84b841306e6525183852ccb0d80a0ccc6158101650343076364730d4624761c1750e16c297b85421c695046f7c55423819244062346c5245f05c636f45e564030000325962269f20a43c5854857cd2220180e0e722d4c738c15a0ea51c76736a1646836e87400086259625209a6f1f2470343610c1d85b86d1287579178e82b8722ac4087ea9866884c6357284e638445683b73e0664e87576634382e8413042dfe5640300096269f24703443190731471d83c57e01585484282e2201843e0022d4c528385a0cc51e522ad746e04b0008658948269bc3610c6e874570d44649806c5e0449d57861434002589a170d91cd752b01e6e8e02ad713655e351192701b1781126556175082481a2555a508375164e185107c87387ea97284e736054305e73ea22bd765046f0000325962269bd178722ac404c6355683b57663841300d4624761c16c297b8545046f7c55423819244062346c05c632bd7664e845183852e545245f87ea97284e736054305e73ea2564030000325962269bd7c8735d4ac079ba46800259ce268ae4721e7c8aa4c0723483802d5e0f03b36561521cc13888061cbaa48b5303d35e1e38168179bb,
  0x1210000f16626c5c841bc7c839078ad5ecaf5ce20170d80961fae0d5709fa159fd076235007e0587d4f0d0090d3705680f5653547b33c380cdcba80ab5d1b812cd7575ffa058c10d8b58ccf20589210000f16626dbc6e8339560c165460e20f1794b9521107c00100d65205c0d9bd178404c6355683b64e8757663841306e6525183873605525ff52ccb4302e0d80a42d020ccc6158100d46216d0778022950659645f05c635640300140259f0438589589a0881e2bd792ad718705b3511986d1217811175082481a2555a508375164e185107c8408668863844646832b5756e876000967c09a731b8501924c04016e1d5e61b880ae0791e0c4ab1011d871ee1512139000259f0269924c0ac861f21001a2555a24d0850837170115164e185107c87217d1987d7a355712a81e73ea22bd7600140259f0269924c0ac6f4725c4d4464aa3805e044d91cc5d4209206895569420dd4593861441f21ca1faa5ca139cfa88af5d9bc12c00500967c09a731b8649306e8761c8ab1011d871ee15000259f0269924c0ae73a1e7c8720689556893229420dc140154594419254005009605a5917e02430425803c1681057e0115d02428740dc3e786ae81057175081644180c912481a0593525557268295245f20466104dc23819244062346c8048800003259620a40c10ce60fce194864470319463e47e1a4c0344be376384464e8a8705b86d1217811865774861e185102a81e7c8302bd380e53e736a12b5756e84b6f45e4ce365703b6468656e6283859835396e53b35d5d8441f93c0056403000405894826c5c0d90a1d00c10ce60fce194864470319463e47e1a4c0344be374861e638447c81264e84646864ce365703b56e6293c005640300040520d61703683dbd,
  0x11bc371f40000cd46e9f21e82e42e04435ff7284e5201273ea2000367c85c3590e731bd1f87f0d0290400416cc804c8003c0d000030dc7d0f56970565354d20903802cd14f03b340cf204000f1661f424159fbae1fd0761e172235007e0587d4f0d0090d3705680f5653547b33c3802e21aa83b364cf204007f83c599cd1f010164c715d020d0294282e16c424347b43e008857b528382b01e72ea051e522ad746e04b6f47a52479844782046635d0c178111750e7b8547c64d508375155b5046f1850a25806000036e9f22b9fe5887a159fd075fbae07d3421e1703a02e23aac3d36839349ce1395e0f1cd81561808007f96272a204347b33596114344c199339460e0360494b9519521c007c85c35a10521bd1e84216829435ff0d4ca2046600003589491e5ff5201f430420dcc8168290d4cd658456668d20466654870000358a111e00a0ccc60dc3e158101650020817786b12154696065954930500505c46204660648c95e50508375155b258065046f000030d05a0a53c340241f01d34dc17f0565a03d7edc2594d5350250e13888d7c365732b81e2ad778605b8768a6484463c774c47686d12178114861e185107c839736a1646832b5756e8336f45e8441f0dc3e786ae810577fe811750880c91630432481a524350593562d6335d5d255572682259d4b95d4516500220182081743e0322d49215430f4d4588297c554104dc23819244062046621c692346c5046f33c81804886248400003258060ed5b9895d8da0e165320d20da152f8dd5900c008413063c77030433983f386521911c0c6518f91f86a4f00000101204c4764f07c074d0091fc158d3705fb709680f4d409565356235f0d95cc380e4ae0bcd7575ffa058c10d8b58dba0cccf20589,
  0x162484000036e9621b0253657335d0c2b81e178112ad77175118605b8768a6484486c8163c774c476104dc238194861e245557c86f8441f64683526532b5756e8662346c1850a258060dc7d00003350665ccae0bcd8094d74305e0445d439ee15061429f1935420dd4556c96019411be1107d4994dba198371f40000cd47c86f370401d88e0652187891555f21e9301dd8e1648d1b21107c371f40000d486f47a430d60485e0445d439ee15061429f1935420dd4556c96019411bc371f40000d486f5f21e8111751117d0c8605b3582587579365732b85c86c8172ea063e822ad746e04b6f48259d4b2201843e0322d490f4d4588664c476104dc238194861e245557c87a21c692346c1850a258060dc7d00003351ba198567eeb87fdc48785c7f41d3602588eab8857b35d727384e2b01e734781f424000d40f1662a9ca2b85c1dd8e1661107d497fd0c0b90b811ca139cd1e1cfa88af5d8000d8d44c03c439666f482078ab5e8ad5ca1e170d609623ae8d9711fe1f221aa8003503c598ae734784461816c5c0461b2045f430d60961d5e4d95ccae078ad1990c0a50f8014a0e1cba8147948ab5d1b812dbd1658f1dd491e6111e06142896019311d8413708e064915548d1b121879f21e80000cd46e962198344ce394be1964844470316468947e20001204c18e86c81711fe1ecd8096215ecd75c800351627290d2b4660405931c57408340a50a0b85b108811980000d624390c0a45983e8683655640445183864e8452e54002105218e6f459ae1fa15a1e171fd07623aae215edce138ac079cba80ab5d1b812dbd1f87d091cd1f16752c880610f80c8b5243d351621e9ff710af5ccd8094d74305e0445d439ee150871a461429f1935420dd4556c9601941,
  0x16d84a715d76cdd4398283a4b20a008726a50acb97685075da42f021305a93add37b0534082c7aeb6404a97d8557649f088077d69a3fdf509cb40949c6b0497a5cb6d5ba6bd2436826328231a8137e69637dca335b81b5226a829084a25c66d325bc1a5262fc893748d001b00ba130a40809cb70acb3758503a828766a43a5d87184d7266c5d03f5ce7176da68985d30021896bb716a62f5aa8d8bb1380e12cf36f84c70cc20c0090b4c339dd1818583f82c82cb040caa0900708c698a62a498328269e7069849623405f614cfa0a4b56b82948e255c66d084a22fc8913427001b00ba136a829020272dc2b2cdd6140ea0a1d9a90e9760e7751c6135b2129c99b1b79a5740fd739c5db69a26174c008625aedc5a98bd6aa362ec4e0384b3cdbe131c3308300242d2e86e290ca08ccd199b52b0c96f1719b4bf2244d09c000ba136a828149c08a0231a40809cb70acb3758503a828766a43a5d87184d7266c5d03f5ce7176da68985d30021896bb716a62f5aa8d8bb1380e12cf36f84c70cc20c00939dd40b4ba6c84a1b8146ddbb1cd2b1c4a66d4ac2fc89134270002e5c028149c08a0233346608ccd4accb290720506f2e82c024313160a162092bc712982201e07a7425271ac124c96f021288006c02e84daa6b8290a50d1ed635248a0608952d660910f8183d369ce139cb3607c074384e2235f0ae079cda84ad5d5ba1b221ae5fc159ffa058c10d8b58c9a06dfb708ab5c499570d41989d56096018871a5892100000c061e9bc0cd490d56752c880610f80c8b5243d351621b0871a49a06c99570d41989d560960180000dba1b02943e004347b5283872ea051e526e04b6f47a52479886b97f0567fe816304362d632681b2655c27558258067edc235066,
  0x189a1416a171a4cb2906f295b32ac00849ae098681d1227d0216a84f761c6134e825dc59a8c0039700fcbd69d759a5e813db6129b32adc91b23725a298a9260c925899739ba1416a171a4cb2906f29400849ae098681d1227d0216a9b413e695d03f6d84a5c66a6d5d57104d3a09871ea4000266c972721d91bc5d89ebc896708e0605c03f8eea85d66c001728a2367246c121a76d9a9484c808c6a04ccd6f86d4a0001a1aa32a171a6b77e0557b0537de957ad366a0481d81569c99001ae1d1f46a9e81e0646d9a613cc808ccd6edb6129b32accb2906f29400849ae1a074489f4085aa7a1b413c5d8a6bd896708e8605c03f8e6a75ce6b7184d715d7398283a4b20a008726a50acb9768508ddaa75da489e292f00e49032305a95d66f49e277b0538585a7aeb6855277649f7d8551a8137e6961b5226a84f7a5cb69dc83681c37d2e3352b1c8141bcba0b0090c4c53add3828584082c824af6d4ac404a91c4a60002e849ae098681d0fe489f48182315c50766a475da47184d2f00e726a8305ac8e8608e6bc8985d8dc9676d34896707166a8a62a1e0155c03f498321dd365ce6e496267a8538505a5d6697b6b785d286d84a7e0551b0136cdb97de951ad21320236a04832ca4002126b8681d1227d1b41b8cc699e86a84f4cd5900c005a258588961689100d1d5640300034589682589a2445a1151856403001620d0966e89a43168244431924f0000094a500005780488002048083b13dd300400751d00044565487001986583610d89210006318a09c3b564030015a570260d93b20c004f93c084263748d000de3681c084bf22400300bc0381c27c75000a22800d0384d09c001384a0180403c0d00012040040080301800018040083f5ce6b5d6697184d,
  0x1094aa3000e4082c2f5a46cdd43fdd17585039828766a43a5d87184d7144f3acb376cb90a8080002e0a052401c0820268a0ca5c9c815cc20c0097084c0b4c36fcf3818581280682cb013cbb0904f8dea60002e0a0527020809a2832972721c513c663302308807325b9084ab6c86f7605075ea35c66a76cb90a8080002e0a052700268a0ca5c824721c513c4f81e9d7d69a48e223fdf51d52f1a52309cb46b04984c29001b00b9ae124643a4bd6dcad40caa1cca7090070844f08c57002126b8261a0743f9220b9f48184f038bd690c16a5d6141ec14dd927debad9e972df6154da071f9a58df729aa1a61616a15899240c9278aa281d5739a0cb6e9b4129b3750e60a1dba94eb765c8190006b8261a074489f41ca126d8e81906c8dc96001ae489c95ca281d43f5c66a5ce687104d6d04a71c758ddaa6cdb989e292f00e3202349032305a932d2a5d66f49e277b0531c0148585a7aeb67a5cb1bd2c855277d8553681c1a8137e69637dca335b81b5226a864002126b8261a074489f41c9b63a1c81905a8562685c79490325ce6b49e2a7184d8a096716a68d8973000e2f46476498002126b8261a074489f46d8e8721aa191341e064768507a5a775da4001ae1d1f4761aa2f464129b399db56e9700fcca1a5759bc001a1b66a97285c79129b59a1b7759720fcea0a1719a8e775dc4135c71d4e92c828021c9a942b2e5da142376a9d7692278a4bc039240c8c16a5759bd2789dec14dd927e16169ebad9e972e1549df6154da0706a04df9a58df7286d489aa13db32ac00849ae098681d1227d02113c5d8a6bd896708e8605c03f8e6a75ce6b0017489a3671c754d078191da141e969dd7690bc038c125ce9755b413dd91bdc91b23725a298a9260c9739b925,
  0x10b1b3750ff744e60a0e913e258a1220c9271a5db2e4eb2cc2a020000ba120a0521a900491c08202613da4758502f00e764983049700026768e88d9c81e40708cac084ae6d04a818586dc7982cc5002121aa086c8240c45713dc4136299c9c99b1740fd739b8cb6f61416a171e97199cc96e5b2129b72b47329c2415dc7761b5754000ba120a0521a9007020809a243a44f070df728db4b1aa1206e051a96dc714a9a7480ca08c6804ccd6f86d4a0001a872322171ea6e8505a5c83f85c6f5c6676c84a6dc790c0090b4c06f84c70cf51380612c6c5d66c720576d5d571dd80002e848281486a401c082026890e9090574a2161686c04e156f469480ca191a61d4008486a820316dc79176293fa279c45403d721b0513b40014a247244b1b01c37dca36d2c6a8481b8146a5b71c52a328641ccbc00208699b70c4753fa281b05403e373d8513b400149c95c84b1b0ae818580806482cc51ccbc002086dcca0c4649c9740fe2815d739b8cb6f61416a171bd719a9c4134000ba120a0521a9007020809a247182472057121ab729a96dcde070ca08cdb4b0c94a46e050712982201c212ba061620b314732f0300242d301be131c33d44e0184b3b45003c553fa28176279c5a7481720fc6804d759bccd6f86d4a0000b8521a9c0822240917085c6f0b0ff745032a8e60a02401ce9754232b1b4129b7190212ba061620b314732f0300242d301be131c33d44e019b399c4b3d9700fe361b1759b1c815d739b8cb6f61416a298aa1789ceb2cc2a020000ba120a052401c08202649c690506f4a471298c808c2201ccd6ec252b40032872081b719023335bb325296d84a1b8146d4ac1c4a608807084ae8185882cc51ccbc0c0090b4c06f84c70cf51380612cf68d897,
  0x10d80a786b10ccc696065158109549316500050052081705c4616c420d4ca435ff00162524189588420066504801095e0f05a12561520880608713d672f82e0a48b53db18f1d4005320d1d15412f8648c0651c3a091359439348f5505f43df015219445ef439cfa88353290d7fd3114993a1000589bd525f27f85d15c4e72cd87347c0e00b0f4d70ecd35a03d5803c5954a57d4700162739fe5988713c3e0d80a786b10ccc696065158109564f95d451650050037208172054151471214685783c01802585480146a001620d142168891244c8269e7069849623405f61ad2414cfa0a4b56b84984c29001b00b8291e8c96e616169b212a159b9b59a1720fd759ca282ee37a99719a9c4135c71823b3e04e0184b3cdbe131c3308300242d30e061620b2c07329c24198212a0fe0b1c9765b77590374cea0a0e915dd72dce72c42613c00848281486a401240b9c08204c038bd6a8c169a36181da14239a9dd9a900075a3a71c608a1220ca241bd2789e1616a159b9721997199db2129b52b02201c000ba120a0521a924702086d82009066a9a362edc41344e01a299c9c99b04b3cd740fdbe131739b9c330a1416830026171e82d30d7199cc96e606161b212a0b2c1b72b47329c2415dc7761b5754000ba120a0521a924702083a4578a1220ca241bd2789e1616a159b9721997115db5755c7760000ba120a0521a924702083a42415dbd328668505a8a67285e6f5d03f0002e84828149c06d0245c172198f57084c138066fcc012c6c0b0097204d0c457896707166a6ce670002e848521a9c0821c60917115c663302308807325b9084ab6c84a6de695d03f0002e0a052701b409228329725c0661b1c81e6373d84a0184f3d5c2131bf3002c0243115c252a902,
  0x11b23b3e04e0184b3b45003c533f626176299c80015224759751b00f14cfd144ed8985d128068a6bd13cf88e8607184d7245375c157a45569db63202332dba6d04a6dcad0900708c2c896707166a6ce675c03f5d66f335be154fb1e53140df77e69c001b16b8e85c82085c7527c272c5d8140e60a1dba94eb764007e1ae3a1e8759c914c537b5a97ad363000e1d8152f5a41d532000787a1d7054486a6956adca7d8553781c7d6b536dcb001f8699e9154283add639dd16d84a3f82c6d4ac404a9001023a1b208c2c3b44a0185003c4f2ec533f637a9a26175c4136299c9c99b2258a1740fd220c9739b92589a1416a171bd7199cc96e5b2129b72b47329c2401c232be08190212a0fe0b0262f5c7761b575501748553ed037dd27891b00a6131a4000b9ae3a464481a612068241ab728de070db4b06e050714a9a9484ca08c6a1e8cd6f8006b8271c8c885c6fa9a362edc4136299c9c99b0007185213d751b0ed128061400f13cbb14cfd8dea68985d7104d8a6727266c896285d03f488325ce6e496268505a85dbe330235c667325b96c84a6dc6432d2a1c0141bc6c1ccbc0c0090b4c381858154fb49e2482e9f6c02984c696d5d571dd80002e6b8e9820643b44a0185003c4f2ec533f637a9a26175c4136299c9c99b2258a1740fd220c9739b92589a141697199e171e9b21286b485b71d5a8121a748068241ab728de070db4b0c94a4553ed27892131a5b5755c7760262f5037dc732f0300242d30e061620ba7db00a4000b9ae3a6081bc6c28db7758c0038ea0a0bd69ce92f5e82fc27241ab728de070db4b06e050732f0300242d30ce774606160fe0b2092bd012a4712982201c25271af4906a04c21288694986d495037de0ba7db00a4000ba131a43e,
  0x1224092309611c18199f193657515421248205c5b108353290d7fd3114993a10851a006008051a800589bd5249a7c88622480024547be4c7c61d50037478315155b474e52584310cdd240192355050c7023c6d74001010027554f01c6b22818225485803c57d4120042168080d4ca435ff4c45264e84001ba589bd5249a7c920219680208c0606625847205412146895e507c64d5783c0180250849585480146a2201822c070d4ca435ff4c45264e84001626f549269f2480865a05a020547be4c7c61d50037478315155b474e52584510cdd240192355050c7023c6d74001010027554f01c6b001620d130269f2481681688b01cbe0b806001670184c8269e7069849623405f61ad2414cfa0a4b56b80684c690002e018321bca57a0150800775850094ad764b86d84a08c2c0a0086cdd409cb13982876ea53add972009335be8585a8566e6d6685c8063a4640acb61e53140df77e69c6c02984c690002e6b8061620730e092bc2c0242201c312f02529c72038c96e4212adb2129b7758ea0a237a98e775dc4134794c60ba7db00a4e9191b59a1c79ae1616a159b97201a131a4000b9ae72009265a6121e969dab728bc038de070c125cdb4b0271bc6e050714a9a96dcca08ccd6f8001e1ae3a21772236320720380f14cfd144ed8985d128068a6bd13cf88e8607184d7245375c157a432896707166a1bca55c03f080755d66f335be8585a85413154fb1e5317e69c6c02984c693a4640002e6b972018a4328236adca325b63781c6985536dcb001f83306e7a43203c533f4513b6261744a01a29af44f3e23a181c6135c59a9700fd751b1c914dd7055e9156258a1a7481220c86804d258986b49c553ec6d494794c527891f9a70006c5ae3a17285413181c6,
  0x11a15e0f00600961520051a8880608b04c91555f20a14008c8713dffa041923d8c09d3e0858b58d3d5809555c9a021cfa8967018006e9626f5490201c17457001626f549251fe505f20a25095866508372054151471214685783c01802585480146a2201822c15435ff0648f4f8214f560001625249b2194008c7050837010025141501c6b001624309b5008b0541117d0f1850a7c0542581a7be4c24d59000947c85c5041c196555125725080108164d45a00e599449756d695309004c005890c26c8b5141505c81510851a2541940600a57940051c1420de5917d41564920681718c97560954249c06c5e04483508995705d42d600f0d40395f51c86060890508b04d459389155461441f202000589bd6e94926808565400ac920689723018199f19349556a57515421248205c5b1088150439348851a15e0f00600961520051a8353290d7fc005894926889050192355023c6d74001010027554f01c6b0009022c130303f36c4338c8c065200248f551f0151ef03c1718c4137e1b5e097560a0034ac0789c06ca35a89154883508ab5c4995705d42dd4005600f0d4039d15355f51c86020af5d8006e9626f549269f20206595e509554450837200175147121468018020146d9645f238195064c235530008224096059ef03c5b8661f87513470311801147e1d17d0f0005c869207c409931ee151400ddf143d4556d431c05e3c0961cc04008d833169530071acab5dc5d4448a062183921d88489025200210d7fd3114993a10006e9626f549269f221808139cb361cd1e03802c3d35c3b34d680f5600f1655295f51caf5d9cfa896701800589bd35087038092201822d4c5a008001626f549269f26e920218080f15f5056152080024006f549269f258886,
  0x1015421241524e541941711a59ac435335e00f85b321960d83607d99a36100ad311d84103657514594008205c8150439348851a15e0f00600961520051a8880608b04d218789155461441f20a1cfa8949020006e9626f486268281dd8e164006f5484c2100ac017556a745502880d23019284df23cdc000901040d365cc1383a02dcbaa43d35e1e381683e4ab5c4d4464d91cc5e0445d42092068006e9ce268600e0942582939842032520004137e518f8a0035301dca35a98e165d40061107dd15403f36c370f88c065e1ac48f55258195f01525593def9314004a57514594008205d451c4911b8851a006008051a8880608b00c81504393495e0f1610a193a11460e1490214b950006e9626f486269f20a0050549305c46950650d47f966b1040047803e16cc804c800d81235d0c178111850a0648c258291750e7b8547c64d508375183852e54001626f548269f20e080510589594004a0573040430614c6355682657663841300d46216d044382205c6364e846e652001626f547269f20e058959407c0960a42656e35576634c0d684130865110d42d1701105c9417d0f958657c0549564f7be4c1850a5003725803514239654616d012101750c7020c6701002240135a54c01c6b00162649477c88022c0319657ac259519de1448405ddd414813fde121856040120105931c111fc344c21198d5c0995b8d53035a194445c04461428960a05f43df01525593def931400dd4508d431c0040085b4109004d69530071ad0e0b88a0610d808895208350993a110b7f9460e1490214b950006e9626f486269f2584283fc8005c56040855185931e5800c3410c006e96226882431682445a2582800e599449756c00589682445a51423516561988205c8150485,
  0x1018006e9627c89a2182c5ccae170d8094d5570d74309806c5e0449d560614285d43896089ee151f1935420dcab5d1cba8167018006e5f226944438589583c50032250160b6561943402a5593c33319400dc560414508e595185b4048405c815043732d5e0f14a0e161809497fc5940d0c0b1695308a061431c0891a88319c04008071b947949b812dbd020006e9627c89a218910b0375064c5155b7b854259197c50f1782c3555c2601b2755e360cc2ad746e04b6f40850c700100201c6e001ba589f2268915a10c0b0d64c63864e8a86511640f1870ef1701163e8272ea073ce70e4d55903d1850d360cc2ad746e04b6f40859c06001ba5889a245684305e0b0172146820544018029506595e50014709645f50837505592481a25509178115164e185107c8547c4287bc0f05c6325d582701b86d7826d632b01e628272455220d422ad712655c1750b63681750015803c3500e7f84f7454d57d472180873ea22bd7659c06001ba589bd0200c0fcdb10ce3230194800923d541040d0005c2421a7c42805c81504851a0830115e0f0060083607d61520051aa100ac88061311d8410348b04d2187891555f20141923d3e0853d5809a0a149020006e9626f486020db230190f80c23d5410ce37c054480767bd0e4c02b170748441f0dc041040d208172446e21468018020146a2201822c03205415783c5842964e8442dfe5183852e540648f4f8214f560001626f5482189b7c8050141524c174b654195df21659ac410011e00f813200594025751400060830dc040995d98d5b8d6104c1303583531c5f43c5804219445f0150573fc5c071ef9305b4108000d400549004d0e0b88a0610d808895210b7f89555c005899251c8626df2584290a4972309556818,
  0x14245e0445d0a83d35c83509680f5600f1655295f51c8606089050ab5d1cba816701800589b9181205108a8689a05159500222481a25d582701b2655c3502c35d0c25509178117c4091742a0f4da7384e7360595d45165004302e2081743e0042e012054121468528385783c0180252414585480146a2ad7451e5272ea0001626e4604821a2688905173360252b85c2ad7472ea059c06001b90f0d63502c5e61c16cae17219444d542d67018002a9ca8683c1742a19a57515484ec8205d0b80481504851a15e0f00600961520051a8880608b04c910548713dffa041923dcf3698c09d3e0843c0cd8b58d3d5809a0b1b812dbd02167018006e9627c815359310a993a285f43e1c31219445f01505c071ef931400548a060891a804008071b9479498fa089555c7f3448713dffa058c09d8b58d0d815cc139cf3683c0cc9a0b1cba81b812dbd02167018006e9627c891055732b85c360253555c35d0c2601b17811275581850a258429606595e509554450837200175064c1750e51471214687b854018027c5540146d238192343f245520f4d720d42750015a03d5803c7454d5954a57d472182c2ad7472ea06e04b6f40859c06001ba589f22682c17c1718c002694096496109792b85c8705b3550b8661f170284703186c814c47647e1d484e37c0541080c7bd530fcdb2ad7463e8272ea00f4d75a03d5954a1040d24552750017454d59c06001b97c8872343f5e4ae1721c16cd542e1987c5c0a11c0c61b205311d92138c420303f36c8c0651f8748f551f0151ef931400c83d369ce139cd81657514594010c0b88205d0f8010b80481505451c4851a14a0e15e0f0060094905161520051a888060410348b04c910b0ab5d1479498fa09cba81b812dbd02167,
  0x150d0f80d62020006e9f2269440c8091742a86c814c476484e31080c0fcdb2301923d540f4d41040d2440122d492ad7463e8272ea0001636e5f1025034302e1603e42e040d87e7284e734783555c35d0c2601b17811275581850a25842786b19606595e50508375064c7b8547c428174439554415cff2001720c1573ea22bd760f4d42154343e0359c06001637c89a511bd05503160104302e16cc842e040d8827284e4c47673478484e3355711080c2a81e0fcdb2b578230198682823d540f4d443e031040d2440122d492bd7673ea259c06001636f456171f10a0824c4760dcc8484e3168101080c165030fcdb4302e2301942e0423d547284e7c054734787bd0e3550b0f4d443e031040d2440122d492bd7673ea259c06001637c9bd1585d10c787307e3555c35d0c2601b178110dc04275581850a0648c258225064c7b8547c4151741495d45165000f4d443e032bd7659c06001637c89a511bd20c1520837011311d8192552138cd55c65819442030aa07a5593c3f36cad5e1400dc8c0661a0a1439348f5503d3510f80c41034910048b524af5da57515670180058d446f483171f1054820dc044c47606495484e3960651080c9564f0fcdb500372301950e4d23d547c0547bd0e3550b0f4d443e031040d2440122d4995d4559c06001637c9446f4831741406087534891a9d000404009d5548071b800228910046695d455213b2081742e0120541214685783c01802585480146a2201821c4f7fe810648f73cda630274f8210f03362d634f5602681486c814c4761040d22c135164e4861e24555185107c81563e826e04b6f40859c06001ba5880805c851a0815100600a5419657940051c259109420dd4156492068975609c06c99570d40b0d743095,
  0x12701b5003a255091781117428185107c80f2655c3503f001ba6f49a0e9034302e1601042e0416cc87284e0d882734780f4d443e034c4764861e7c80f1040d2440122d492bd7673ea215cff2001720c32215435880859c06001ba6f4d40fc2e4350342e041603e7284e0d882734783555c2601b2755825842786b19606595e50508370f4d443e035164e4c4764861e7c80f1040d2440122d492bd7673ea2955442001720c32215435880859c06001ba6f49a5003a0101923c361793e085490d53d5809a0c83d3510f80c41034910048b52562020d74305e0445d0a061441f203d67018006e9bd20c325654008892068970c90f80d6202095425f143c5e0445d0a061441f203c5940257514006e9bd20c9a0c95c350822601b0dc04275580648c0f4d443e034c4764861e7c80f1040d2440122d495880859c06001ba6f483268970c95a508372501a5064f25c8c950650600495d4520817204ff966b1158107803e165034302e42e0416cc87284e0d882734783550b24d080f4d42154343e035164e4c4764861e7c80f1040d2440122d49588082bd7673ea259c06001ba6f45d0a0ff200171581020c0416cc80d83a17414165030e4d84302e7284e42dfe7347c518387fe810648f73ea252e54630274f821524356f03362d634f560255572680f0f4d42154343e035880859c06001ba7c80f0508205d4556c813fc960685610c934208550c0058df2251bd174140a05d10dbc12db90fc573fdf01508c064860608005def03c8f1b4891a88319c1718c040089756c071c5440c88550c910048b52562020006e9f22680f0b0d5570d74309806c5e0449d560614289610a58196555108005c83400580ca57941420dd419305d439ee151f1025b812dbd0543d35085,
  0x158812355712a81e2bd7642dfe5183852e5459c065240f2b409001bd26812935f0101420dd4193e5419659254972301801036209311d921879f2055451c40600a575140519d93a10d55c5b95d0aa078af5d83d3510f80c41034910048b52562049cd0a967018ad024006f49a20c2c359318d45f43d5a099f01515d98def932104c1400dc3531d431c0580414508df3554040085b4109004c071ad6935d0e0b88a0603c02d0d808895203b34d600f15f504573fc800488703993a10d55c6195dcaa078af5d90b7f9460e14b95039361ca139cfa89cd0a94903cad024006f49a588121c94193df19365419542126592549723035334180105b321960d83607d99a36100ad311d921879f204a575148205c851a006008051a84103488060910048b0b193a1087038d55c4aa078af5d8ad0254903c006f49a5888004876484e34c02b1080c8441f0fcdb0dc04230190649523d54960657c0549564f7be4c500120e4d87284e73ea21040d24401514711650095d452081721468018020146a2201822c2c21c0e355712a81e2bd765240f2b4097342a001bd26962201f2049557c8032401364e845183852e545240f001bd5888022c2ca85ba020007342aa0dba020006442894dba020005240f5d5ba020002b40905c83400815105808a541965794259109420dd4156492068975609c06c99570d40b0d7430954245e0445d0aa1b205f1025cba818fa08ab5d09b0cdb812dbd0a1311d9459392187861441f203c41034910050f80c8b5248550c3d3516202167018006e80840c580410c0b85b3210b7f836179460e1490d49a0e8573fc8005c830c8d74305e0445d0a14b9503d3508550d0f80c41034910048b5256202061441f203d67018006e9bd0a01a25d5824d59,
  0x1a1df108dcd0a94903c00268834c1406e2110ac4464e3963c774c8348441f4be190dc044703106495484e3960651080c9564f0fcdb500372301950e4d47e1d23d5495d45514711040d2446e0180201467644285240f000834c1f108c123555c35d0c2601b17811275581850a258145064c1750e7b8547c55423819234db0f80c8466310ce3570264807656e351040d2446e01802014670009a7c8834c4150890f0501718c59402575140026883841f050096050620d1305183852e0016d045240f00210500960590f051732b82f360256e808001f28405c350d604877638448465764e39528384c83451dfe4be194293e470314c4760e00b47e1d484e30ecd37c0541080c5803c7bd530fcdb57d47230191040d218182440122d4c0f4d75a00e23c6d2246a0100201c68644285240f7342a001622009a7c88503a8784130648035180e0d42d05c94958659564f5003751423240132281821d4a5903d16d01965462246a50c700100201c6859c06001622009a7c8855a00e31832028560403732c5940d4a0e10c3a94903dba020005889a169680d146038ff200171581020c0416cc80d80e165034302e43e0321543588050648f4f8214f5602681242dfe5183852e545240f001bd0161e7c814480761705e4c082355712a81e2bd762555735d5d268120f4d443e031040d2440122d49588055240f59c062b409001bd0d80e05c81504851a0830115e0f0060083607d61520051aa100ac88061311d8410348b04d2187891555f201487038d55c4aa078af5d81923d3e0853d5809a0494903cad024006f5620146d010022381901c71234db510150f80c7ce1e10ce3480764c0820dcc81681015cff2001720c2c165031040d4302e2440143e0322d49215430f4d4,
  0x1480810c80a8685b0dccb8768a528386484451d3063c77844034c4000d42d05c9486511958651701c9564f500375155b2582050c7023c6d2246a010029654616d0101c68255572680e59c066e8085240f6442800162201f2214008090c39d600f1ce13d5f51c86060394f88b00d0b7f9460e193a1d4b95dffa058c09d8b58c9a03967019cd0a94903c00588807c8888440336c3e0308c06441034910048b531680f5653543839dce3050d40c5804057318320283732d4a0e1474c04339a1198e520015c09a518f95b8d567019ba0214903c005885a238344c400080394f8370f90b409e1ab856042040ec5910603244164d49a039cd0a94903c00588807c85a2582006c995709d560d409496068d95ccd743095424ae0785e044ab5dc5d4461816e1da2a1b205921118f1de1107c3701019256581965593c9356540052575148205c851a006008050b1311d8410348b04d45939218789155461441f20394903d910a0ad02400588802680e094d95ccd7430ae0785e044d5570ab5dc5d4449806e1816e1da289d5621b20592110960518f1de110adf108cad025910a000268604813020d4005282638446e02b64e87644280009a4c083502110ac1b2655c27558350252581a3657335d0c255092b81e178112ad77175118605b8768a86c816484463c77846575283851dfe4293e0e00b0f4d70ecd35a03d5803c24d595954a57d47500372181850c702246a2b409644285240f7342a59c06001622686048144229300142c0548205c850380020162269f203a82638446e02b64e878402c5064c7b8547c4234c415644280009a7c883054123555c35d0c2601b17811275581850a258141750e5064c7b8547c4234c4150009a7c8838402c23018010961003607d93,
  0x10f5ef439653545c0e43839c3d369ce3054701e110289a00d0d809600f15f50480001910a167019bd015ba02000589f200ce77384f0e53e2182942dfe5183864e8752e57436025803c57d41200007fe816302762d632680359c067342a5240f001627ca1102a394c834648444be1963c77470314c47647e1d484e37c0541080c7bd530fcdb2301923c021040d2440122d4c5a0ea51c078440395544436025803c57d4120000644286e808001627c89a00c123555c35d0c2601b17811275581850a258429606595e50508375064c1750e514717b854018027c5540146d002547c89a8408f0081016d04164c74382e0d13042dfe15cff436025803c57d4120000001628414701c1821d4a22c075903d5a4d70f00b484e40e53e0d4cd866884c63542dfe16cc8658366384456826518380d81f6668d64e875766352e570ecd3225485803c57d412000059c067342a644285240f001627c89a8440316e1da2a1b205921118f1de195de1107caa07837010af4e08205c39348851a15e0f00600961520051a8880608700d311d8410348b04d2187891555f20001923d3e0853d5809a039cd0a8ad0254903d910a000588800005b8768a8657786c81648442a81e63c772bd73846573602552838355c251dfe7e8564282e7f41d1f4244360288eab43e060f4da5803c7384f57d4735d5d7fe816302762d632680e4c4764861e1040d245557c800644282b4095240f59c06001622008700c0c10ce30fcdb48076230194c02323d547c0547bd0e170301040d0e4d22446e8441f5783c018020dc04585420146720817214000648f4f8214f5602680e6f4057342a5240f00162201f2000db0f80c230191040d2440122d4c5a03d594d50e0e7738c1435031601010ce315cc6,
  0x188c005ccae00000364084305e0100035c044245e0100025406078ad024ab000002b800044610085d01000178045de18000002ac0044618000001740416e1b0021d0100086000a29920100087404205310152100d8f0000086c00111910a18f00000648041dd31016110000063c0093d4008a541949b581f108e57514594013c0848205e592553f23c97230813fc180105602d0f001310148501c00844001d8410212100c004c405939f20040051401879f20040048403441f20040018402006110101923d3e0853d5809a008007c8018e5320d1921112f8658f1dd1c0c5311d92138c420303f36c8c0651f8748f551f0151ef4385c0e5bd015670183d00c9100441021910a00026df28400105c813fc830105602c3607c8501d4903c0006211010028440b9554415cff2001720c1521407001f2268028e5320d1921112f8658f1dd1c0c5311d91f8752138df015042031ef54c3f36c8c0648f0089100441021910a0007c89a95210009034302e1601042dfe16cc8518380d81f52e5743c005240f000568440b0349100400104080048b0200024401091670183d00c001f40a80d620000043c00525620000022c0850d62000002140735162000000f4031965794259109420dd4156492068975609c06c9b58d8a09d8da05fe159fb70899570d4094d95ccd743095424ae0785e044ab5dc5d4461816e1da2a1b205921118f1de1195dfd0754a0e223501477f87e0590a4f87b33c3802c7d0903d35d680f56552886061311d8410348b04d45939218789155461441f200c895203b34d600f2555115f50480000ad025910a14903dcd0a96701800588008e5320d1921112f8658f1dd1c0c5311d92138c420303f36c410348c064910051f8748f5508b531f015168,
  0x5449500020002000001965900257004009500005c8501c830080020002941420040095c011089b000970114101800964000509b000610092100d31015410180020c020dd45005410180050801564920180050406068950189701000248065609c0100025c0406c990209b000002700458d8a0000026c0009d8d0000062800a05fe0000063400159fd001fb010007f800708d4010007ec04570d401000264080747d02a23000007f400094d7010d902000350045f0ae00000
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 30 37) ((List.range 702).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (30, 37) ∈ E0 ∨ (37, 30) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_28066

open PEqualNP.Outside.L_lib_28066

theorem PEqualNP.Outside.L_lib_28066 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 21), (0, 22), (0, 23), (0, 53), (1, 55), (1, 56), (1, 60), (1, 63), (2, 8), (2, 30), (2, 79), (2, 88), (3, 24), (3, 52), (3, 85), (3, 99), (4, 30), (4, 40), (4, 68), (4, 92), (5, 11), (5, 18), (5, 42), (5, 72), (5, 86), (6, 38), (6, 71), (6, 78), (7, 18), (7, 59), (7, 74), (7, 86), (8, 14), (8, 54), (8, 67), (9, 20), (9, 58), (9, 59), (9, 76), (10, 23), (10, 26), (10, 47), (10, 98), (11, 60), (11, 92), (12, 13), (12, 37), (12, 74), (12, 94), (13, 71), (13, 91), (14, 21), (14, 44), (14, 79), (15, 24), (15, 35), (15, 82), (15, 89), (16, 43), (16, 57), (16, 80), (16, 92), (17, 70), (17, 71), (17, 88), (18, 33), (18, 36), (19, 71), (19, 78), (19, 81), (20, 27), (20, 34), (20, 90), (21, 58), (21, 99), (22, 58), (22, 59), (22, 77), (23, 77), (23, 82), (24, 25), (24, 53), (25, 35), (25, 52), (25, 65), (26, 30), (26, 77), (27, 30), (27, 84), (28, 35), (28, 73), (28, 89), (28, 90), (29, 39), (29, 41), (29, 96), (29, 97), (30, 34), (30, 37), (30, 51), (30, 52), (30, 65), (30, 67), (30, 85), (30, 98), (31, 37), (31, 78), (31, 81), (31, 94), (32, 51), (32, 56), (32, 60), (33, 70), (33, 72), (33, 88), (34, 59), (35, 84), (36, 37), (36, 70), (36, 81), (37, 77), (38, 42), (38, 72), (38, 75), (39, 62), (39, 80), (39, 92), (40, 49), (40, 56), (40, 63), (41, 55), (41, 60), (41, 80), (42, 71), (43, 51), (43, 95), (44, 54), (44, 58), (44, 76), (45, 51), (45, 62), (45, 93), (46, 51), (46, 64), (46, 93), (47, 50), (47, 82), (47, 89), (48, 71), (48, 88), (48, 91), (49, 62), (49, 92), (49, 93), (50, 57), (50, 66), (50, 71), (50, 98), (51, 68), (51, 69), (51, 96), (51, 97), (53, 82), (53, 99), (54, 73), (54, 87), (55, 64), (55, 95), (56, 68), (57, 87), (60, 97), (61, 72), (61, 75), (61, 88), (61, 91), (62, 96), (63, 64), (63, 93), (64, 69), (65, 84), (66, 73), (66, 87), (66, 89), (67, 87), (69, 70), (69, 95), (70, 83), (71, 74), (71, 83), (71, 86), (73, 76), (75, 78), (75, 94), (76, 90), (79, 85), (79, 99), (80, 95), (81, 83), (84, 90), (91, 94)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 30 37 edge_ok _ 10 cert cert_ok
