import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27984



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

end PEqualNP.Outside.L_lib_27984

namespace PEqualNP.Outside.L_lib_27984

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

end PEqualNP.Outside.L_lib_27984

namespace PEqualNP.Outside.L_lib_27984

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
  [(0, 36), (0, 65), (0, 68), (0, 84), (1, 6), (1, 28), (1, 47), (1, 58), (2, 3), (2, 27),
   (2, 41), (2, 76), (3, 10), (3, 14), (3, 85), (4, 8), (4, 25), (4, 26), (4, 29), (5, 22),
   (5, 23), (5, 48), (5, 53), (5, 63), (6, 13), (6, 31), (6, 71), (7, 49), (7, 50), (7, 75),
   (8, 54), (8, 74), (8, 86), (9, 20), (9, 28), (9, 47), (9, 56), (10, 75), (10, 76), (11, 36),
   (11, 60), (11, 64), (11, 68), (12, 35), (12, 42), (12, 70), (12, 86), (13, 14), (13, 59), (13, 80),
   (14, 27), (14, 71), (15, 54), (15, 67), (15, 75), (16, 75), (16, 76), (16, 87), (17, 20), (17, 38),
   (17, 49), (17, 78), (17, 79), (18, 20), (18, 38), (18, 39), (18, 56), (19, 40), (19, 44), (19, 77),
   (20, 46), (21, 32), (21, 52), (21, 53), (21, 63), (22, 33), (22, 37), (22, 60), (22, 79), (23, 33),
   (23, 35), (23, 46), (23, 81), (24, 34), (24, 57), (24, 75), (25, 34), (25, 75), (26, 54), (26, 75),
   (27, 57), (27, 80), (28, 31), (28, 46), (29, 34), (29, 55), (29, 74), (30, 57), (30, 75), (30, 80),
   (31, 50), (31, 59), (32, 40), (32, 44), (33, 44), (34, 41), (35, 84), (36, 51), (36, 72), (37, 43),
   (37, 44), (38, 67), (38, 70), (39, 67), (39, 75), (40, 53), (40, 65), (41, 55), (41, 57), (42, 62),
   (42, 73), (42, 75), (43, 45), (43, 60), (43, 68), (44, 45), (44, 51), (44, 52), (44, 72), (44, 75),
   (44, 78), (45, 77), (46, 49), (46, 50), (47, 75), (48, 62), (49, 83), (50, 66), (51, 64), (52, 64),
   (53, 81), (54, 61), (55, 76), (55, 87), (56, 75), (58, 71), (58, 73), (58, 75), (59, 66), (59, 82),
   (60, 63), (61, 67), (61, 70), (61, 86), (62, 69), (62, 74), (62, 86), (63, 64), (65, 77), (65, 81),
   (66, 75), (68, 77), (69, 75), (69, 87), (70, 78), (71, 85), (72, 84), (74, 87), (75, 82), (75, 83),
   (75, 85), (78, 83), (80, 82), (81, 84)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87]

def cert : List ℕ := [
  0x16a5720fcea0a171888e76a9a6121ab921da141d9448e9431d7000005d1a86506b3f05983e50836437004c6804770e2d6962a68cca001be8417b3e80e134e513ce0820584082c81e2e3fdbf5d8405ee2a69047686438305983e505e62c7004c82cbc70cb94049b68cca0004a6fa100dcf70d1337dd3161d92110be0858f858bd62591324003012e594e409ce3688e5501060b48a0610572c875056a0f96f879801057f280892502201c2537d6d34c460357d8c445355821098737821370e1264006344842184238e1088c5634c74c4f40a88405cf36cc814d5400dd437fdea14c834e5e95417e1048c065812854527891260f76e1ed8e4c322c006348e5f02537c223158d31d313d02a210173cdb3205355003750dff7a8537a550230195149e244980900708cdd20d334f0364fdfd3ddb87b63930c8b4ecb10018d2382061cde0a8f36ccf5635400dcc4089454dcc74c48405c814e17c1057f28143275818cc834cd3c0d93f7f4c322d3b2c4003d98708cdd109878cd8335580104440357f8744734d6c0f96b72d040b507688e209d6f50ce55008a060894f0ca08ccd524900657d27c8d2588724ce1264c923800121086108e084dc965c60040080c01959c6004007dccd94dc6004007c4cb905c60040068cca8edc600400644c9851c600400584c782dc600400554c47b5c60040047cb37810a0000075c007690a000006ccb275d0a000004ecb17510a000004d4af7450a00000444ac719c6004004049b6c5c6004003bc9a6910a00000384996490a000003248e63d0a0000030c8b605c6004002e485599c6004002847f581c60040026c70569c6004002546d4990a000001d451401c6004001944d3f5c60040017c4b329c600400104322c9c6004000bc2e,
  0x1080bb615cf1f5e614812011e55b15b5a4111d9c12e0b1240d35789c06c992281a0181f23ca20709f5881d22034028332d146400372f065134b92149b1c0a11fc001283c1e9e203a0b29d140ed595f55b5a4b6080a6074bb614a95b5e6149e5430592195d40cf91e0a51d4151c83d315200c51d1b1b183d620f15f1bcb92156131d1f2cc00128091507a7880f4441016cf215ce72a01d1400f29d6c14cee00054290587950c15e0192605219ac12418015af3d01720a03004006c014164860f56986d673adf21505203def978513b5f132c001516478d065dcb007d4c0e4b35ed51825c0132103e9c38b57a101776fcfe0b103381bf2dc4e03832029798bc4d394352ee081620731a0b401475889e070a323c372241e0181d4041b2289806cb55d89d578d20914f6e8d1658cf54cfa0ac92068fd6f8975610126ca11fc9b1c0951b4001283c1e8f8575030e95748953318720503802c6f474714603b2f8ec0a47c058f16bc7f3f998115a988d97881720fd953fd7580d4a0e1492d43402971894332e837225475889e070a323d55310ef268a11fc000f07a07e073182c3fdbf40ce05d8401380e5e62f134e58205882d005ecfa81cba51cb40c80a0dcf784609540396fd7a535772c01f2cc910d4884049b0004a0f07a538b407501115996bd976a0f00a4e80a0ed474e74686e05073489560e9533183802c714603b2f87c0587f3f8eb3f5953fda93884c0397589c4f398ef26955310001283c1e94682d000e1498094b3e1720fc600457187c5d3e45f12c0051974654ff0a4f16bced475981146e051976a07146ce80a0eb3f4e742c6804c6b3f06d42873464ef268005d1a81fd943f83f5c6225ce2069848658456adac665a9001746a1943acfd1159788199,
  0x140cf9404fd455b183d620f15f1bc1f318a74640f4443d315200c51d1b11f2cd6131c00128091507a78a075391a07cb55f0b1241c21301a019c12e01d22034028373ddbf93e0c1661141c6604863409ca13a0f821cd814b35e14e404f840d5c0ed595f4b6080bb615cf1f5e614812011e55b15b5a4111d8332e81f31865134b9214001283c1e9e203a0729d19090d15d4d3578b207c9c06cb1240992281a0181d404b55e5500e4cf6554d6e49b1c0001283c1e81e3e54e4045279d6d7950c2a01d294f01581016c8306005164860547e05c730f80c0400410cce04c7d7384e72d021881219d078405983e0873605539198364f6f84c70d7c2d01f2cd1629d142c4900680607c8f704b8074882881c0d00a27d620ccb4519000dcbc0f4c5480314746c6c60f5883c57c6f03d11104321944d2847f584c747cb30004a024541e9e282d16074a55a0a91dd580ec120115b6f4111e4fa0ad5d40cf96e54c0e4fd455b183d620f15f1bca74500f445515e4b407cb3458b12401a0181f23ca20709f5881d22034028332d1464003d315200c51d1b0372f11f2cca11fd6131c00128091507a78a0b53919074a55a0a91dd580ec120115b6f4111e4fa0acfd4555d40cf9654ce0914f5e0d15d5b183d620f15f1bcd35789c06c992281a0181f23ca20709f5881d22034028332d146400372f0a74500f4443d315200c51d1b11f2cc9b1c0a11fd6131c00128091507a78a0b2cd16149e75b5e5430a8074a53c0560405b20c1801459218151f83e03043339ce139cb811cd1f0171cd4c0e410011516ec131e8410c8006c0547880e2994e3f5150486741c6340a10165ca13a0d93e0f821cd815be1314e0e5c35f1515e4b407cb35d4d00914d6e4cf654f840d5c0ed595f4b6,
  0x11512949de2444554a059218151c827199b183d620f15f1bd6131c00128091e92e03d29125ad3cdaf2a456040280205b3a42b29027199b183d620f15f1bd6131c0002458155280202b29c2928cc03905203d64418513b4000992e78c5449d1e73cce1080c0fc7e03c720508629cf11601015cf36b0496bca90a00816ce90aca41512309c660f4c5480314746c6c60f5883c57c6f10432584c747cb30004a0247a4b94e48d013e1270003c1e94e2984a039ce4782c3fdbf40ce05d8401380e5ed1e5e62f134e50d4bb8205882d0051d622781c81cc628c8f079012847f4049b0003c1e84a538f94043b56dbd565683e82b2901d3f47a2a4770480404526575030004a0f07a538a6039ce3e1270e54d811516edca138fc0adcd1f0fb1e400539ce3e011498080aca70a4a3300e41480f59106144ed7892209c660004a0247a4b94e15123074a55a0a91dd580ec120115b6f4111e4fa0acfd454a74855d40cf94783d315200c51d1b1b183d620f15f1bc0f444352ed7a101776fcfe0b1033804e0384d395798be081620746a0b4590126d6131d1f2cc00128091507a7894e488202ed852dd7d798525603b7956c56d692e485001e2570a7484b76f8fa0c80a846090dc895403907901535b90004a0f07a0d17b538f9478830547e05c730f80c0400410cce04c7d7384e72d021881219d078411d83e08736052cd785391a29d1907cc60ccba0f4c5480314746c6c60f5883c57c6f03d11104321944d584c747cb30004a024541e9e281d1a07cb55f0b1241c21301a019c12e01d22034028373ddbf93e0c1640012832078b283a104745279d6d7950c2a01d294f01581016c830600516486001b0151e22981605083074a55a0a91dd580ec120115b6f4111e4fa0ad5d,
  0x1575033e5010004a1e83c53854789b03145279d6d7950c2a01d16486294750547200054788a66c00f2f41e2bd732b4c1468300e80b45d2c0e4bd1e8ed0f4c5480314746c2ac6947cb300118128091b02c40ce03fdbf1380e5d8405e62f134e55ecfa8205882d006fe4f81cc651d2f83059845071981218d027284e73cce1080c0fc7e0508616128150ed83e08736052cd785392214ca30a0080aca7300212fd6f2b01e2bd734683045de92f5864b91d09c662ac690f4c5480314746c6c60f5883c57c6f4049b1944d10432584c747cb300118128091e8ed20c151f8a71d8171cc3e0301001043338131f5ce139cb408620486741e101660d90da011da58a97a101776fcfe0b1033804e039798bc4d396081620746a0b4580f445e33b45003db183d620f15f1bdcd8160f8214e488410c865135a33290126d6131c00128091e852150ed33842031ce4783f1f80f1c814218a73c4584a0544883d315200c51d1b1b183d620f15f1bc410c96131d1f2cc00128091e852539223b45003de248800128091e852538544882c3fdbf40ce05d8401380e5e62f134e58205881cc682d0051d2f5ecfa6fe4f83059845071981218d027284e73cce1080c0fc7e05086161281512983e08736052cd78539230f4c5480314746c6c60f5883c57c6f4049b1944d10432584c747cb30004a0247a4b91d4741f318332e8001283c1e8b283a1081cc623ca20701e4749f588332d0a11fc00128b283a1051d2f20c151f8a71d8171cc3e0301001043338131f5ce139cb408620486741e101660d90da011da58a97a101776fcfe0b1033804e039798bc4d396081620746a0b459e349c27199b183d620f15f1bdcd8160f8214e48c0f4a4410c865135a33290126d6131c00128091e92e,
  0x10a0e96a196115ab89199885d7000001a8ea651752f81b2655c2748c338240780634575074912c81f06c872d49251c6e5d6270dcbc26c70001942c0d27020b2f03b56dbd565563e82b2481a3f59725d552546d000f8570d32343852d64524b52881c0d00a27c8d0cc872847f000365181b21c1c28d6427c8d5283806806524b5074880d00a0ccb76f84c70d7c07c922847f001c00d9462d49211597881993ed720fc60045718045d3d85f12c006517451c6e0689355897555580ecd20915b6f4d1658fa0acfd6ed500e54d5dccf5d0951b400538f8570b10c41d2a56d294f07985215810794ee164e81480f144a20980816cf50acaa6c0837384e72d021881219d07840c029cbe83e08736052cd785386e78d06154b3594e4305702b81e2b46a0a46702803034314bde92ad714583046c0b0246c1944d001181287a0f00b0b0ff6fd03381761004e039798bc4d3957b3ea081620b401bf93e07319474be0c1650126c001287a0f0b283a10300830547e05c730f80c0400410cce04c7d03cbd1043200054788a66c1cf20cfa6fe4f5e840830595ddbf845073f82c1981240ce018d021380e7284e5e62f134e573c7d820580480481d1982d1403c783e10357121044764049b1944d0004a1e83c789cc838a72f83d59d8a2f8212f4a5098085a4ec0aca40002830164154b31a80a00cac0780d0c4ab3003802c3b2f87c058af5cc7f4b8000207a0f11b02c1d2a56d294f07985215810794ee164e81480f144a20980816cf50acaa6c0c529d2178d06594e4305702b81e2b46a0a46702803034314bde92ad71575033e5010004a0207a0f14e151171b80b0e4c30ecc1470312b01e4846e2bc6b47cb30003c2a80d0c479040043e82b04c7d3f5157391e03cbd29d21,
  0x192e0415e0121014015af3d01720858295653a8272885003c532a4191d012010111e5e35ac0f1d4fa0aca4074fd6f8a95a95c0c4091b0af309752f9956b4ec0a4f147da9304eb470720506f481520e957320714606b4247c0587f2fc3c02ca72316131e0300555310ef268004604a1e854538f8300547ce607be1979852590a5794ee164e87c4cb00118020ae151e214ca92120015c140160592c17209b01245828daf2a60300400150186b02928dbc3e0315603b5757f2e8202dd837885279e607c8547be19590a57956c56d69164f10246c2bcc25d4be655ad3b0293c51f6a4c13ad1c1c8141bd205483a55cc81c5181ad091f0161fcbf0f00b2e4857c4cb554c43bc9a001181287a1514e29c8c090cf570d15d49806cb207c9d230b52481e019c12e01d220340281b21c332e8372da061614a0e20989949809720fd7131a0b300d3234b10c5471b89b1c000129945d1a85395c3e0310384d3944f38e08161aa12207895a788800129a882971318a21400f0980814ceb5983d5a58b0aca7300212fcc34cdeb4683045d712f56e2a81e2b4a50a4c500118020ae15058590a50f1631c55f8340c00dac28c0b19d6131c0002054160293144464e1863df55a03d4b83459d8a4c587644c9001644c8bf30c3d5a58b59ceb300211480f2f4a5144a2098080a4a36b60d5783c58c710ac68030032fd6f02c6a584c70000815058590ad294c034c8d2c43100194538f882d5c300131b5131a50b7685039828766473a5ab75c000006a3a9a9304598464583607690475303968628545795d8402d01f83e505e62c2cd7b700bc5ee3068cca00194538b034a0b3001016cf515ce76c0491400f6bca914ca3000546b0580a4a3141d991ddb44da81206c04da76a86942ce6,
  0x12300f1ee0f820fb6e8b35e14e1f0091b0af309471b9752f9956b4ec0a4f147da9304eb470720506f481520e957320714606b4247c0587f2fc3c02da33286513555310ef268004604a1e8541f17a6f84c2c01f7062c2d5765e040348805ee30001942c9c25da0b20183788a92d8201480f2ed7f144ea5703b590a556d69164f12e48500118020ae1515829ca55e8b007dbe130b5249c12e034028332e8372da061614a0e20989949809720fd7131a0b201778a1a011dc3945a5916101660d4146204867411ce1a0a71d810010d365c131e8091b0af309471b8b35e20f8200f1ed4e1f1a9305752f8eb4706b425956b4ec0a4f147c720506f481520e957320714607c0587f2fc3c02da332865134ef26955310004604a1e8543f48c5e8b007dbe130b5249c12e034028332e8372da061614a0e20989949809720fd7131a0b201778a1a011dc3945a5916101660d4146204867410d365dce138fc0adcb1ecf91e1471b8b35e0fb6e9cd8160f821a33286513400129945d1a853c0f1ed7a6f84c2c0bc7062c5e0405ee3000194349c25da0b2006873e0654039535b903c783e0c029c8c0246c2bcc20f00b001181287a1514e1f0715883c0300357e0d02c676b0a30a00809ca20646a0ac68594ea1400f14ce8160e3584c7000082b85429918039ce1a04e72ccc7347c0f80c0400410c8004c74104320000e738191a9eb4c8c3468302f82145d712f56e2a81e2b46a02803304a70346800118020ae5902b1a00c10c800fccc060057284e054817347c05c73158100400416cf204c772a01d2956b788a91480f144ea590a51043200118020ae150a6039ce160e37ad3230d1a0c0be085175c4bd5b8c129caa0782a020ad1a82919c0a00c0d1c5620f15f835ac125b1,
  0x1654141bd173ad0d1b0136a6471ad127605076c0b4b5e81a5082bd734683045d2c1e8050246c75c000011812854538f80a4141cd1f1c51b3c0293a0283b5ad39da73bc9a0006e3a995050315d4be3e5bc575582581a24d562546d0004a1a9a83a94e565940e8334a5f24ad0f7d0551a8137e65d1b5137dccd000684b1db02c016b47179cef16ce90aca41507c6a4c15d4be655ad3b0293c51f3ad1c1c8141bd201c5181ad095483a1f01655cc81fcbf0f00b0246c3bc9a554c4001181287a014578164b804846c049050056bcf405c821601015c8129c20565bc3e02b3f47a04804044730646a73d041981218d05830598446e03c7b83e083edba2cd78538851944d80c01001746a05a6504a799ac004496c64b6bcf481057160108048415c810500529c7605c7380c010005a6b00e060111cd7a2c01f6f84c2d492704b80d00a0ccba0dcb6818585283882626526025c83f5c4c682c805de286804770e516964551c6e68cca0004a651746a0b28446e15e0592e01211b012414015af3d0172085804057204a7080191a9cf819500e5596f14d6e40f1e0f82320300400651746a05a7984a6b14e2140404c77044732a01d05805294f0054810000e060a615c81080b760cbb5fde21495c0ede55b15b5a4b9214007995829c2015e0592e01211b012414015af3d017208191d05804012010573c00f1d4a4074a75b1e4148111e5e360cfa0acb6080fd6f8bb5fca95a95c0c603004b921400129945d1a8169e66b14e3e08c00c0d1c40b19d620f0280215f834272a16131c000202a6b4715e8b007dbe130b5249c12e034028332e8372da061614a0e20989949809720fd7131a0b201778a1a011dc3945a5916101660d4146204867411ce1a0a7295596f0f80acfd,
  0x12ac692b572460054049b2546d0bc2e0004a15194539a8024a71cc0e13ce0134e54082c820583fdbf81cba5d8400c80a5ecfa0dcf78460954039535772c01f5e62c2cd7b7004c6fc6870c570d45506c8a2601b2d5762755e52e0382e274049b26c700004a5397534c6c0181d2441f224b207c36028b15e8332dc002d01a0d1bf1a02c3fdbf40ce05d8401380e5e62f134e58205881cba0c80a5ee2d0dcb94049b0004a8283470c570709f588a323d460e01e019492d41d220a11fc005281a0d4550f96f8796d34d80104460357d8c4453558210987374f76d5440dd417f9e814d7f28143275eb8e02201d8a10c213718d38425261ed5496b0c0894f0ca08ccd524c9238006208e24448421841242738da2395404182d22818415cb21d4138499000884216b0c0507651276c0b1a8131a50e4a03375c000012a1b12c02c212f5862fcc34b8344ccb00c0090b4ab596194a0337b8544b5107ce601b013798201a5085643a1e8163acfd1fcfe1acfc1f52d4ade74c5ea460050bc2e7c4cb0004a6514e6a0c029d740a4016b47179cef16ce90aca4150295d4be654143ad0d1b0136a6471ad127605076c0b4b5e84683045d2c1bd171a5081e8050246c75c0000118128050acfd1e8f96f01201158294111d8a61a1cf41066048634160c166111b80f1ee0f820fb6e8b35e14e0a4091b0af5cda991d752f9950506f45ceb4346c04c6b449d8141db02d2d7a11a0c1174b0694207a01465135d7000004604a15029819500e5ce1a14d6e40f1e0f80a4a7295590e8091b0af5cda991d95050eb4346c04c6b449d8141db02d2d7a11a0c1174b0694206f45c7a015d7000004604a1514e0a47d04804738680447903c753e82b2901d3f5be2a56a570315d4be29ca55643a,
  0x103c51288260202928c191d012010111e5e35ac0f1d4fa0aca4074fd6f8a95a95c0c569861921118f7d52e0d1332c0300242d2ad280cd2d4406c04c694207a0587f3f87d4b46b3f12b79d317a918015ad1c42b29cc01f0a70a4091cdf132d913242f0b800128546514e6a1743e0313ad660f45203d6586451289ee15026021f39802b29c29315e6080c00a4593c4091cd590e8eb3f569861921118f7d52e0d1332c0300242d2ad280cd2d4406c04c694207a0587f3f87d4b46b3f12b79d317a918015f132d913242f0b800128546514e6a17429c29381020b04e038ff6fc4d3957610208161798b2072e9c013032029c315d7b3e8373dc35155bf5e81b240b007e11824b55e4b35d5500e4d00914d6e4cf654f80ecfd4540f2f5cf20de349d2f2b82c024312b52c02c6d434ea0a0e76a8e96a1a612196114d31b20b89dab891998854b80d741f0a71cdb183cc15c1620f0ae0795f1bcab1a427198ad5c92b79d180150126c2f0b96131c00128546514e6a0091cc3b57558565682581a2901d24d532a477338240480456dbd34596045263e82b2546d0014e298d27380e3f0f80ecf3158106b00116cf22a01d2956b7885279e60794ee164e87c8541480f7be19144ea590c32f8212f5864b8344ccb00c0090b4ab4a0334b5101b0131a5081e8161fcfe1acfc1f52d4ade74c5ea460057c4cb0bc2e0004a151946a0c0299741f0e04082c1380e3fdbf134e55d840820585e62c81cba7004c0c80a70c575ecfa0dcf70d4556fd7a06c902c01f846092d57954039535b93e02b3ed962cd753402434c6c33d532481a3f5be25d585712178d274bcae0b0090c4ad4b00b1b50d3a82839daa3a5a8698486584582e276ae246662152e035d0294ade709c66305702b81e,
  0x182976301e28243a1bc0800d5e0f0281ad6383d6131c002b054301e2299b11206703cbd00054539e2348a63e1b01157a6f8fa2c01f846092d57954039535b93e02b3ed962cd753402433d532481a3f5be25d582546d0014e5ecd25743a5dcb007d4c0e4b35ed51825c0132103e9bf1a01b2289806cb55d89d5789b1c000538347097b34c29381020b04e038ff6fc4d3957610208161798b2072e9c013032029c315d7b3e8373dc35155bf5e81b240b007e11824b55e4b35d5500e4d00914d6e4cf654f819db11ac0f0e82900ca74855d0c5e341965390c1621320d12f2b82c024312b52c02c6d434ea0a0e76a8e96a1a612196114d31b20b89dab891998854b80d740a4091ccad5c92b79d317a9180150126c2f0b800128546514e6a028074a95b4a53c1e614856041e53b8593a05203c51288260205b3d42b2a800151e2298286c46b0ecfd455cf20c001514e349e22980e3e1b019c0f14cee144a2790520980879d6d0acaa2a01d6c0bd2947500054788a60a00f0e81e2ad6e2bc6b2f021030032fca602c67000ac020c00a403381020b04e038ff6fc4d3957610208161798b2072e9c013032029c315d7b3e8373dc35155bf5e81b240b007e11824b55e5500e54d6e4f80acfb658b35d4d0090cf54c92068fd6f8975614b80e0b89cd31b10126c951b4001294e5d55d0c45279e6078d6b7c8542901d7be192a4f25903d16810794ee59ceb164e81480f144a2098080a4a315c810646a73e0654039535b903c783e0316b4710aca73007c29c295a6186484463df54b8344ccb00c0090b4ab4a0334b5101b0131a5081e8161fcfe1acfc1f52d4ade74c5ea46005024737c4cb644c90bc2e0004a15194539a85d029151f3981ef865e6149640f5e53b9673ac52,
  0x1460057360583e085382829c201944d68cca0bc2e75c000004a151945d1640e8080a4a30646a09ca26b47173d041400f024691981214ce82a81e18d051603d2bd700aca7830593007c8446e03c7b2b572460052cd7883e085382829c201944d0004a151945d1646a03a381020b04e038ff6fc4d3957610208161798b2072e9c013032029c315c351560b89d4b80d741ac6d4412c0cd292ac2c024312c13219cc10f41b21c373dd7b3e9bf93e0c165474be1141c660496586463409ee151ca139f3981cf1f5e608012011596f00f1e0f80acfd0e8593c4111d8ad5c92b79d317a918014b35e0fb6e9cd8160f8214e0a10126c2f0b865135f132c0012854650a7080405e62f5ddbf820583f82c81e2582ce640ce05c03f1380e5ce23134e26a0131f52d460054049b0004a6517a1b1741ad081e8161a0131fcfe1acfc0007c6506c5d1a804c212f5862fcc34b83400130590c04c867288260205003c29314533ac091a5660f4aa0796962caf5c02b29c002b054161643043d1ed752f9a991c6b449d8141db44ceb4346c02d2d2b4300242d2b92e0d1337dd921118f85964419e24840e0115d6f8131e92b79d317a9180154e0a0111d9d70002f0b9913240012854650a73f43a028373dc35155bf5e81b240b007e11824b55e4b35d5500e4d00914d6e4cf654f8115b1120a74855d0c4d31b14b80d740fd71894332ea06162090e9e341965390c1621320d12f2b82c024312b5776fd2c02cfe0b06d44e0b39903381da1404e039d991d7388c4d389a80a0ad5c92b79d317a9180142f0b90126dd700000128546514e0a17a6f8fa2c01f846092d5792cd755403934024535b933d953e0456c44829d215743a34c295e84070c575e62f0d4bb2b572460050004a1514e,
  0x1460050bc2e2847f17c4b0004a151475381b06c9d57899228d20901a018d15d41d2449b1c000078ce2cc06028373dc35155bf5e81b240001294a0ca102c40a234d211400151e2299b05395c3e01d139cb409cf1f462048120106741c0f1e2104bcf80ae0f821cd814fb6e8b35e14e068fd6f95c484111d94b3e0600445d3e5e341965390c1621320d1317a92f2b82c024312b52c02c6d0519403c7d4b52b79d18014651342f0b85f12c001285451ca7059171b8141e8163ad0d1fd0a0007c6546d0520954039840f7535776fc682c01f2d41a2cc910d80a070060d45506c1d0ccb407c8f2881c27d622847f0004a529475395d0682b3e5b93ed9653039340245457934d763f5be33d532481a25d582546d0014e574b506839535b9545793e02b2d01f3ed962cd753402434d5e2701b2c4902648a3f5be33d532481a25d5826c702546d0014e5741b074486c08378d06594e4305884c8344bcae0b0090c4ad4b00b1b4107384e72d021881219d078400e82e2752e035d00f29c2083e08736052cd78538282b5724ade74c5ea460050bc2e1944d0004a1519403d12760501a8be76d133ad0d75c00001945d46d040e04082c1380e3fdbf134e55d840820585e62c81cba7004c0c80a70c570dcf75ecfa0d4b56fe4f520388305951d2f4049b0004a2ca0e52a0a8400e91da8005d8141ad3cddb44c560406c02c5b3c92d2b4a807430024a55ac2d2b9e21492e0d1e7981337dde53b8593a1f2151921105203def8658f858513a9640e92b79d317a918014a7081d70002f0b9f132d9132400128546517403c4e72d0273c83188126c44819d0730588840594c834836434bcae680470b0096962a0c4ad5e86b4b00b1b51376850766476a03a78d062b5724ade74c5ea,
  0x10a00809c66020000aca41500f4c5ea4ade7460050bc2e0004a5d14e650031e812010fc0ec11498a73c40f1c9cf338420303f1f814219b183d620f15f1bc584a0080005403c410c96131c001294e348f8004016a6475d410760506541476d131b00b4b4ad0c0090b4ae4b8036b4711f52d4ade7460050aca416ce979cef1500f75c000bc2e0004a020002cc2900d65390c1621320d0ad5c9317a9180145403c00128084b8030486741c6340a10039ca13a0f821cd814b35e14e075cf20db1120a706e0b89d743fd47059e341965390c1621320d12f2b82c024312b52c02c6d0514b3e0600445d3e59403c7d4b4ad5c92b79d317a918014651342f0b85f12c001285403c4c706506fd7a8380e2c01f846092d5792cd755403934024535b933d953e03b34c6c3f51570c5782e275d0ff0d4b55203851c1652cf818011174f973c8303cbd6c4482b57229c1b78d06594e4305884c8344c5ea4bcae0b0090c4ad4b00b1b4146500f1f52d4ade7460050bc2e17c4b0004a1514e0744e72d0273c7d188120480419d0703c788400e3e02b83e08736053edba2cd78538313f5be571210447652cf818011174f978d06594e4305884c8344c5ea4bcae0b0090c4ad4b00b1b4141f52d4ade74600582e275d0ff51c166500f1944d0bc2e17c4b0004a150a706c1219d0718d028412f7284e83e08736052cd785381b73c836c44829c162b57278d06594e4305884c8344c5ea4bcae0b0090c4ad4b00b1b4146500f1f52d4ade7460051944d0bc2e0004a151470580a2c01f846092cc062d57954039535b933d953e01d5741a52cf818011174f90ccb407c8f2881c27d626c44878d06594e429c16305884c8344bcae0b0090c4ad4b00b1b4146500f1f52d4ade74c5ea2b572,
  0x18756c0f98100d6b72d040b50773d9c1199f3696f3504803445011877e9380d53767047340dc098df681b6129b5935fc159ff668d8095eb544d752c2325cdb169891759b181fb18cc322d3b2c5352bdb32c8d50000000d0823c056dcf40a98a10cf76398d8e4c6089ec14cc54c1e97f8f36cc8205d40004814e17c1058100c854d13e0d97f8c93d7f184109833556b3482325deb544c322d3b2c4006208f61845010182254221c935b03e080075be1e094a108c9722d3d3302332d483248e0008f5a98100c3750d365149e2081709007205380849f00022211405f40136c4a00000354000486741c6340a10039ca13a0f821cd814b35e14e0060b89d4b80d7400dcf338420303f1f814219b183d620f0584a15f1bc080005403c65134410c96131c001280015dc213035155c1941bf5e81b2420e038b007e11824b35d5500e4d00914d6e4cf654f8004b5010d31b14b80e0b89d7400c001294e004fa5e86b6fe4f654ff8305951d2f845071981218d027284e83e08736052cd785380373cce1080c0fc7e050866c60f5883c57c6f161281b5104b0334a4ab0b0090c4b04c8344bd862f021305702b81e2ac692b5722fca60a00809c66020000aca41500f4c5ea4ade7460051944d0bc2e10432584c70004a5d00302a11824b007d500e4b30194d6e4cf654f802cb50101f23d5d068a20714b3e09f588332d060045463fc5d3e59400c5f12ca11fc001297453803234d2004001294e570f802db9530393e0015457934d760004a538b50117a6f8fa2c01f846092d5792cd755403934024535b933d953e00134c290d4bb8205881e255c03f5ce2382e3070e2d6a0135e86b1f52d1b5104b0334a4ab0b0090c4b04c8344bd862f021305702b81e2ac692b5722fca6,
  0x101c854e825284c322c00081443d18102a38628437a853634e17b663425d07f856678467f64d674d96d04a1180d6dda0124d16245d66c607ec637a5502300623c05114d56084261c096ccb200003610df0164d7f0566d04a7fe636dda07b053378267ae383759c628434d835634de4e5fa36c5a6245d7ec63084967a5502300623c056ccb24d4af0000361c0909ce568ce34fd080b4880610773d0572c875059c1196a0f99f3696f350480344535582109877e9380d53767047340dc098df681b6129b5935fc159ff98dec14deb8e16d8758a10d7e1058d37cdb169891759b181fb18de95408c0188f0148b254e1265352bdb32c80000d84600255f008021080140000c8f014537a5fe7ae3850037515376284350c9d21017634de0880720d33205380849f4f0365f041606334fdfd5fe1d618425b03e615f960cd55acd24d8351100d4e59d124d1378263759f6d04a6de4e7f8567f599358257b5523654c094982401923c0811cd96704667dd05bdcd4200636c5a6245d66c607ec634ecb14d4af6ccb23540000003230066dcf40a98a10cf76398d8e4c6089ec14cc54c1e97f8f36cc8205d40004854d13e0d93d7f184109877e9380d537671838c4814e0dc0997c104df6817f875b61296c0f98100db59356b505fc15886061ff6688b4f4d8094cc08deb544d752ccb5202325cdb16989175fb18d6f734894fce209ce568cc322d3b2c5352bdb32c8d5000c9238e12640000d0923c087e5360d5841253967449344de098dd67db4129b7939fe159fd664d6094d9530900648f014db16989175fb18d352bdb32c8d50000000c8c420066dcf40a98a10cf76398d8e4c6089ec14cc54c1e97f8f36cc8205d40004854d13e0d93d7f184109838c4814e17c1057f,
  0x11e5253d82a3d40e20d333759c4f0364d8354fdfd4e5fa124d76184260e315f010516007b0537a637746343cdb66200c7ad5100c051d4514ecb14d4af0018423c0c2842401d80104212717f4e5400dc82039436d0f40a8f749478054774a9d203d6d02c2325cf36d945801ec14de98dd88031eb54475144006108f5f010671360d4dc099397e8df171861080600983354db33c05184440259c1199f8fd9b021d413dd18d188031090188b4f4cc08ccb521352bc03014c9238006108f5b1d203c172053521531500373182250db43158d30c8b00144208f5038537a6617b6397e856630437f46462c5e0100201c0c7ad517fd9a3602535d4b00c05354000018423d880304261cd760e311200d5f00b11cd35b0091140474e356284367c626345f37c5c22d3d3302332d483248e0018423d8801c0c0d537671397e8dc09986010db33d352bc0023d8837845010035ad4160041218185fe1d2254222d3d3302332d483248e0008f5f16d02c3e5adcb5bcd44102d1200d41dcf11cd96704666c08424060008a679d21116c0242f455e544dc97504f4182d7463d415ce444ac001d24219b0201821d412253f5a83e388275bdcd395a3384990008a5b1090182a3cdb33dd8e500373182250d363153020817205385f0416040a3d5b76284363639516007b0537ae627f0567fe4e6d84a6d59f370262153437d9d4f8364e0355fe324f5fc4ddf9610057a55008496230067ec636245d36c5a30c8b6ccb24ecb14d4af000030140708ca0094085f8416040a3d5b76284363639516007b0537ae627f0567fe4e6d84a6d59f3702637c055f6316084236c5a6245d7ec63084967a5502300661c096ccb20000361005088c7638c54c0f60a88205cf36cc814d5400dd4327422,
  0x1415cb5a83e5bcd41201a4240608ca023c0c3cdb61d4513248e001846256c1119e5fc161199d3659b0684603400610f21119e5fd081201a0dd456d5437fcf60a9ea14cf5491ed5487605490064794ad412708d259d413c2001dd379025255120bc8a01915728f36d9d18d1e98dc75145112b000239895b0224240649478054f60a8774a8f5059d2020213708f0307514400610f25fc4866d0806830224945a83e088075be1e094a1600415fc163d02a3dd251e0151dd2a7484f084dc7563f425d0124da23c0c3cdb674634620101d451001845f16c67c18279440382401c834e42328000080f55fc1649478054f60a8774a8f5039d213d45279d58fc2401d9e118834e4232819d1857e1042137004009818790973449344071716e0f8de0459b3616b3488f030f36d9d18d1880407514403014006117c5b045052007b0535100a7a5500849623019244127ae383d5b7628436341367cda1200d114d56084261e33600415fe1d41dcc11cd35b01023c0c001845f1880404666dce674614102d010024240f01c5f00c05001066798d04c0a60041516005fca07b053088077a55008496230192441209495228091141167c6237c5c018027ae3874e353d5b70145e628436341023c0c00c05001845f1885b010159fb985fd665e814cd6095ed548d9531eb8e1ff1940600805178d5000030140062c91048354e5fa4dd9c618423702660cd536ccf4d4af0018437845044192454923496330230800732d3c08c94220305a83e5bcd4120e14240f094df23c0c3248e001845f16c6341013dd18f5d37919a119120bd9f74115729d58d99d184040080717d112b003014006350903c020146101c5c670463782666cd836ccf1100d11cd367e3f5b00f7504f74d2a1d815,
  0x1098db33cdd16c44034040084936807188df03847030030140067c020259f369d38d4480358a10c450108b4f4cc08ccb5218d00047030df038c9238005b08f62000159fb985fd191e814c04009ed8e40717deb545ff668d8094d752c03014d50000023d8d001344f810000850419d4e00e000df038364ecb14f4100013e040354d4af4dc0e0013803a32610080017f021fc610080013d041f96100800137038d66100800047030151dd2a1e5257484f3d82a7563f746343cdb667846620436746162c5e0100201c5c3781166cd81100d11cd35b0083d40e515372101720d334f036634de4fdfd124d76184260e31205380849f5f01023c0c1d45100c054ecb1001840200201c5c0146137811670461100967e3f7504f66c0874d2a1d8151e5253d82a746343cdb66204362c14425cd22d435b83e5ae1c634de23c0c0849f3d40e51537210172053820d334f0364fdfd6184260e315f01000c051d4514ecb1001845b008024450459f188df17006009d38d4051788b50d6e0f96b8717c04003014006116c62c140b505739097299a119140bd9d8f913791d213dd54ac7805477490f40599f368480344535582109878cd801057f875077304734d6c051e98ddd18d0f36d9880408f031112b075144006117c040537adff7b55250837240195049c234960800a515b53d82a0008e3c9e8604f4058192454923496330230800732d3c08c9422030424065a83e5be1e094a1600415fc1667c181141423c0c620103248e001845f16c0509c500370800a515b53d82a3d5241d8151e52b7504f74de450c9d4482f08806455ca3cdb6746341d451444ac0008e6256c605090182a3dd253d4161e015084961dd2a2301974808245496684633023675cf32d3c4182d22030,
  0x10588f000f300cf5009e900400604000a8f5008f300c003d8048dd88004007a4016d988004003cc0310d8d0158b00400620010a8f7638f36ccc6089400dcc54c145801432748205dec14c22004814e1e95417c1048c0658100c91049eb8e0f5008c322c850417f0208f0000062c010057c02c2325d6c0000023c00088c7638c54c0f60a88205cf36cc814e14000485040f5008c322c005f4220044f746347552b620431e01562db71dd2474c02634051d451000f50082d415ce425ca668464502f6763e44de441c0467c02444ac001d30081367c0241c040018d015cc5b000001070112b7504f1e01574e3e1dd24670463d02a66cd83dd8e1100d31822124d4315305b83e208175ae1c205385f04160400746343cdb6620041d45167c0211c0c30c8b214105fc080016c000192454923496330230800732d3c08c94220305a83e424065be1e094a123c00620043248e0016c60400801ec14d440dde9541416cc8c064f20a891049eb8e0f56dd8a10d8d04d0773d9c1199b360f763844034c608849351434d8c54c16e0f88205d6b870814e17c105810108f0019f00847030c322c850417f020005b188010192454923496330230800732d3c08c94220304240f6304362c035a83e5be1e094a123c003248e0016c62181012007b0535100a7a5500849623019244127ae383d5b70008e6058b00d2b7504f1e01574e3e1dd24670463d02a66cd83dd8e1100d31822124d4315305b83e208175ae1c205385f04160403746343cdb6620005fc082141030c8b11c0c67c021d4510016c23c00494f60a878054f56d0774a9420ddd202541270453482001d6a00c252842325c8b4f4cc08ccb520f36d945801ec14de98dd88001eb544751459f008c9238005b08f60403,
  0x417214102040020c01000004c0c40040020c014e17c0000020400088c322cc700400310011057f02181000005f000638f60100031c01
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 44 75) ((List.range 612).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (44, 75) ∈ E0 ∨ (75, 44) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27984

open PEqualNP.Outside.L_lib_27984

theorem PEqualNP.Outside.L_lib_27984 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 36), (0, 65), (0, 68), (0, 84), (1, 6), (1, 28), (1, 47), (1, 58), (2, 3), (2, 27), (2, 41), (2, 76), (3, 10), (3, 14), (3, 85), (4, 8), (4, 25), (4, 26), (4, 29), (5, 22), (5, 23), (5, 48), (5, 53), (5, 63), (6, 13), (6, 31), (6, 71), (7, 49), (7, 50), (7, 75), (8, 54), (8, 74), (8, 86), (9, 20), (9, 28), (9, 47), (9, 56), (10, 75), (10, 76), (11, 36), (11, 60), (11, 64), (11, 68), (12, 35), (12, 42), (12, 70), (12, 86), (13, 14), (13, 59), (13, 80), (14, 27), (14, 71), (15, 54), (15, 67), (15, 75), (16, 75), (16, 76), (16, 87), (17, 20), (17, 38), (17, 49), (17, 78), (17, 79), (18, 20), (18, 38), (18, 39), (18, 56), (19, 40), (19, 44), (19, 77), (20, 46), (21, 32), (21, 52), (21, 53), (21, 63), (22, 33), (22, 37), (22, 60), (22, 79), (23, 33), (23, 35), (23, 46), (23, 81), (24, 34), (24, 57), (24, 75), (25, 34), (25, 75), (26, 54), (26, 75), (27, 57), (27, 80), (28, 31), (28, 46), (29, 34), (29, 55), (29, 74), (30, 57), (30, 75), (30, 80), (31, 50), (31, 59), (32, 40), (32, 44), (33, 44), (34, 41), (35, 84), (36, 51), (36, 72), (37, 43), (37, 44), (38, 67), (38, 70), (39, 67), (39, 75), (40, 53), (40, 65), (41, 55), (41, 57), (42, 62), (42, 73), (42, 75), (43, 45), (43, 60), (43, 68), (44, 45), (44, 51), (44, 52), (44, 72), (44, 75), (44, 78), (45, 77), (46, 49), (46, 50), (47, 75), (48, 62), (49, 83), (50, 66), (51, 64), (52, 64), (53, 81), (54, 61), (55, 76), (55, 87), (56, 75), (58, 71), (58, 73), (58, 75), (59, 66), (59, 82), (60, 63), (61, 67), (61, 70), (61, 86), (62, 69), (62, 74), (62, 86), (63, 64), (65, 77), (65, 81), (66, 75), (68, 77), (69, 75), (69, 87), (70, 78), (71, 85), (72, 84), (74, 87), (75, 82), (75, 83), (75, 85), (78, 83), (80, 82), (81, 84)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 44 75 edge_ok _ 10 cert cert_ok
