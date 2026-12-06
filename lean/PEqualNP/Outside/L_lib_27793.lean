import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27793

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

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

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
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

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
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

end Trie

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

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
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

def Good (Q : Prop) (k : Cont) : Prop :=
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

end Soundness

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

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

def E0 : List (ℕ × ℕ) := [(0, 1), (0, 12), (0, 29), (0, 41), (0, 50), (1, 7), (1, 21), (1, 49), (2, 19), (2, 23), (2, 25), (3, 15), (3, 31), (3, 43), (3, 46), (4, 19), (4, 20), (4, 42), (4, 48), (5, 15), (5, 34), (5, 38), (6, 18), (6, 23), (6, 43), (7, 12), (7, 14), (7, 19), (7, 22), (8, 9), (8, 10), (8, 11), (8, 47), (9, 18), (9, 46), (10, 31), (10, 33), (10, 46), (11, 24), (11, 33), (11, 36), (12, 38), (12, 45), (13, 14), (13, 20), (13, 28), (13, 36), (14, 27), (14, 30), (14, 35), (15, 24), (15, 25), (15, 30), (15, 50), (16, 18), (16, 24), (16, 25), (16, 49), (17, 20), (17, 28), (17, 40), (17, 48), (18, 26), (18, 37), (18, 44), (18, 47), (19, 26), (19, 35), (19, 45), (20, 35), (21, 22), (21, 34), (22, 27), (22, 35), (22, 46), (23, 26), (23, 33), (23, 36), (24, 34), (24, 47), (25, 31), (25, 37), (26, 41), (27, 34), (27, 41), (28, 29), (28, 50), (29, 40), (29, 49), (30, 34), (31, 41), (32, 37), (32, 38), (32, 45), (33, 41), (34, 39), (34, 40), (34, 42), (34, 48), (34, 49), (36, 43), (37, 41), (38, 39), (38, 50), (39, 45), (42, 45), (43, 44), (44, 46), (44, 48)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 24 + 2 * 0 + 2], [6 * 34 + 2 * 1 + 2]] ++ ((List.range 51).map vcl ++ E0.flatMap ecl)

def asg (col : ℕ → Fin 3) (x : Nat) : Bool := decide ((col ((x - 1) / 3)).val = (x - 1) % 3)

theorem lit_pos (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 2) = decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 2) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 2) % 2 = 0 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem lit_neg (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 3) = !decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 3) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 3) % 2 = 1 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 24).val = 0) (hB : (col 34).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 24 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 34 1 (by decide), hB]
        rfl
      · simp at hu
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    refine ⟨6 * v + 2 * (col v).val + 2, List.mem_map.2 ⟨(col v).val, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lit_pos col v _ (col v).isLt]
    simp
  · obtain ⟨e, he, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h2
    have hc' : c < 3 := List.mem_range.1 hc
    have hne : col e.1 ≠ col e.2 := hcol e he
    by_cases ha : (col e.1).val = c
    · refine ⟨6 * e.2 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.2 c hc']
      have hb : (col e.2).val ≠ c := fun hb => hne (Fin.ext (ha.trans hb.symm))
      simp [hb]
    · refine ⟨6 * e.1 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.1 c hc']
      simp [ha]

def sig (p q x : Fin 3) : Fin 3 := if x = p then 0 else if x = q then 1 else 2

theorem sig_inj : ∀ p q x y : Fin 3, p ≠ q → sig p q x = sig p q y → x = y := by decide

theorem sig_p : ∀ p q : Fin 3, sig p q p = 0 := by decide

theorem sig_q : ∀ p q : Fin 3, p ≠ q → sig p q q = 1 := by decide

def c_Kw : List Nat := [
0x2ef000017800611f8007859995c4c325adcc2b017425e4622d24074455400240f36bb4a3ed5004752467002fd34003d300a46888be1beab92a3d541e709c5888092075c6191a8fc5e0613050222c0b0f5d8d12b824560002800064807040340c0a800042d1a05c1a0b1f158101b0c04c08012108c1425788840eac1103c6495,
0x20000430e40000001f8918500224240011c0000301780000003ee4698000000049270017cae218008ce04f9a6424f5eb40f899759de34ea00314c800091040000003e894551ca38c61f2d8a61e30640018ecb532310800428e000e5661be20e636c70ec9e332e4d4933a43898e9280814ac9449d5b2867b28c000078001f200,
0x2005117466000000000000000000001533d520080001740028a6c009689bb46c7320205280037001fe0043b39648d7a2854ed81880000fe0000001082207076d3630a0b2e786bd400de5b41dba0026801fa003d80139066e1adb43c8bae244b500359628345800d85f2c32a16cd2e2b5487f0036d2e004ec786ee46094d7726,
0x200002bce08250228a8f73c800fb1600466291b774600115443a000b46a09c01050000208000040c0000810000101]

noncomputable def c_K : List Nat := unpack 9 c_Kw

def c_P : List Nat := [
0x2296facc561f6000a1010659897e28829857a3920000280621924326022c9c00167d09a0c3e8dcce08d018802573281b40620092cc604d018802033080b4062007acbe00d018801df2e7fb4062005ccb5fcd0188014f2c7ea4928008ecadf8d018801072a7da49280031ca5f4924a000bb287ca49280022c9df0d0188004726,
0x3131d8bd7102159d818ff3b9d56c1a1007668795bb60550198000982c3d079a8d69b0962a78898ee042b3b031fe773aad834200ecd2227625048f2652792c60096bad45e7580cc0004c161e83c899a8a9b3056aad0fc163a030fa643b928007a6b1e03b340436c36dd31a30024601a44744908b3008c91923ce8f80a8a048fd,
0x2bc52064a81754b70a24e450b0f41644ad4fadb2ca5d4f2c001490c7e6bce02e5534144f67e0b158347d6d9652ed69b16c9aa80cb560ca52621858899a87d77261f48db47b5d1a07a6d4b22cf4f61e21066f34aa04f22d33ac01a0810ad5720d3329e592598bd65e8395000144c59148d52d9b84896762792e2025180262a78,
0x21d321f02c7b351d568d41536672d79c06d83221f49cfc7f601b07a694e21d36f21e20066f74d21532315fad01a0c10ac4a0095f4a0692d9bcae6483953d65f2598c066000262c8a40a354e857033ebfcf81e104404b131d87495154c1d8184e091d4d24b278b0122f3aa20588b6e9e56f0198000983043069b3390d15d7a5b,
0x2163d9a9a82a6cce436c1910f9af38939f8fec0360f4d29c43a74ea69790f058097ba6a2a981892d680d2704962e0259fc040e179440a1c054ea033092cc5eb2f000189852591aa793a358d8a6df598749ac305871580f02039563501b780006574be761227a60964f8a0945809889f2263b17ae1fc2b3b032067d3cb083c20,
0x32598800d07e0dcfc54d99cb5e70874da0066854c8c57e0c1082e7a095f354d41b70ca0687a0b4b5727f342d01a540bac500514f2a81ead1b1f4a46a9e20e552b990000cae26149653e1536672d79c21d3a2c048c4964e0912cfe02070bca2050e0000c4c291f834d405cf44b113e44c76fe159d819033e9e5841e10074c87c,
0x2340203a52be01b8a5732000196009a10a9b3396bce10e9b400cd0a9906084173d6ad00373f3f9a22a981892ca81727048d2e328a78967f04b89540f010395a3f02875653e41ca800ae03130a54112c44f9131dbf856760640cfa7961078401d321f02c7b351d5690198002287e0d356803d369f8d652930f8f81691b04f6e1,
0x2995027616e02b198aae38519612639480134e438d1808cb203243c46018f800494210dc836110ccd83820904a83b63c600a3541c5d3f1e1742827214143cd63d631164f1d9580234cc861ce8a060a8b433088b01610108ca060e530005a350486d1008c962b2c808c00918069183925884593801988e6fd0c1ab55cacc3b2c,
0x2dfa1a3cb0a005c2cae9f518e54a27511164e000b371f4a2661be921083a921289140921c1315a221b44480060a264686db4086fd0d1e585002e16574fa8c4ea237028e74738d19ca8766a8546867e055f26d52066370c54b714f2c0005934dc7d22e9143479d1bc0814091b62613b22094486514568500059b91a661ce8e14,
0x200208a17c025e8e428061aa0c86490c9823c2e8d51e428239028df4938d19ca8766a85822951a19f8157c9b5481954934b41a2bc345809179d5102c45d208b278ecad4f2c0005934586e0c10cfaa500c8e4024a1194041b0886ae564878666e1d1047d331e8be35448604e1e89840420ea4140905688480060a264686db408,
0x2000a018865a0c96580025e8c130144ea31c946380287e1e39d1d90040005934dc5f328dd1a6653008cd08b243c48018f800471b9059634110dd1633364805c3820c7d143b651c0147364b90ace150260289d5330004bd1c8500c43248f45e19301164f1d958002c9a5f329c46e8dd2c06472012508ca020d844c90f0ccdc3e,
0x20086d107f0e82b2178021309182a6149d138144700532a046b99c0564f02e1e6b72b25465b15a14e40a38d346a372300d223a24844868d66532374b22c9c00164d37140be65388dd4e16c580a1403464a8192c90000c0010fcdcbd180c844980a0dd169d464805ce4a347d151d958002c9a5f468843438d340b192a45c5a40,
0x29a6e3eea2014686d1e746d02050246facc561f840420e538604e1e6f8d016334f8b8b60a610a018865a0c96580025e8c130144ea31222772159440b8595dc2cc4fa8c72a513a88dd4e00269b8a05f05994e2a800c9211238dd98041a089921e199b86f0f1f00078412095076c722c9c00ca1c10a334f02c5d3f192a4282640,
0x2061aa0c86490c9823c2e8d51e428239028e34637d25ca8766a85822951a19f8157dd448b278ecac00164d3e1b95410835320b28a10662e04a05362d4ea1a9431a93eea209a12c500aa07b7484ad6f9659e52a0a0e5400032b82c9a2654c1c033f814384a09028424f258357e00031301031a9541c6e7659717ece50b340016,
0x3534d9742ea72f01dd71357c48c31103c41eb2f80cc1df2e2eca00133abce10e9d6b0a858096cadc62653c030ee4a6ad003820000ba28740f148fc1aab19038203e058373f3fb00d83d34a71e43c7ba69680d598fcd6365603d569e3d939eb2f002b9601e28d5406472012508ca020d844c90f0ccdc3e0010450be012f47214,
0x24f179449412054e89b58279c00d3b73bb65c1898bb1663f5603e675700148e914551a95d5975bb630f18bc404aea6844dd4e974bbe5c008a3989b5806ad534b31fbd878ac07bcd38ab719a27e1aab1fcd0540b946aa5321372a81f3ec0856ff3e1d62d1012c562af075bb628f9472c5c0e6680081d13753a5d22f74015864c,
0x25a0046030bc21d7816a166a8c4efa0aa4002f9192358a004f3f11cc9ae828e68237a96402e1c1063e831db963b2b001c07835ae01cbe2330bba6018123c25eed10bbcbb2899d5c47260039eb6f010bbc4aee73340c00774c68be2375c6660182704a5ede259fc47262eca2675700130075a061dc767932c484a3004c44ec2d,
0x2cbb18051a1b488e9b40866011bb5f00279bcfc6423995621d330089000b26ba8fb00ac3f08084144c8d0db6810ddafb2cc507789000016030fc7015168013cde7e060e0428bd8414732d9bd44a20589848a12c0a4e8004f1c0548fb00119a1164d7490034790c8e6322c9c009e7e329bb5f030545a1747c580abe0146c92c1,
0x36582899b4086ed7d97640c910c0072f88e6018978d5540f568fd640d7eaa96aa92eca267570027a30ae6f2c21407b30182a2d0bbc62c0583042366f84a2401180c4121f652f4302670ae43cde3d17c680b171c0f80034b190ebcbd543e02afb2e104c4008c429f81865d904437420ccdc48018f8004720104c445938008434,
0x2c8023f2be8f218001c9e8c06138dd6632ad3631ad7086491e8bc007065c6ed163650106b5c648787a2f1f0023544208a02e8f5f008875e608a57a307e05530147db3536f25002c20ab668e9462709b45200147d80561f840420a264686e0e5338978000e4f461f0184e435b767b1326ba8fb00ac3f080841ca6712f430270f,
0x2db134580b04b2c6cde7335c38270db51164e004f461bd0a7c038309cb5828decc39a41c05633155c6f3329c534144c8c1795e210007e388b015ca878dda1f9642098995696684490032398db8086dd9ce25e31ca48b27000393d186f429f0184e436d428200017c0221d797a304c05136f2082ac26d1480051ac51f8798229,
0x3184e428e1066f5b6d69d2f86488600397c46f9474c03002074be7607b342d5cb14ac887cf21e49cfcf74b37d5aaf229b07a540b9a57451271ea69197a35d6a5d944ceaf2598bd65e00021e0a46a0e8393c89b6159c2cc71bccdc0a4d050e2ac4c8c1400b5e579ca8751a1884007e5908262655a59a112400c8e636e0207e38,
0x2276684520012400df65c47b488e4022c9c009e0b1c9b88c65dc45d1f454851670050d844351b9bd4a33361180638a7924224346b30091d959164e008c9c990cab8035663f5aaa5580f034ed5635002b9612fb7a5dad342c068f64e2b9ec00780e968a36e0f8aac1080823ac5051332464da043e2d6ddafb2ec80007279f818,
0x2af229fcd0540b946dcfd49aa032a5262185889b622e365b490c0129f580b4d20f489d0187d321dc945d944ceaf2598bd65ea796000082e3c148d41db98097ece60969f41521001f2321f879917065dc51a1b6d021bad3830421289399ae0a615e8e61c130a01a1a81209502eaf00279f8de850623372051c5586fa4a8016a3,
0x22613b2209658704e1a5e14bd4010a0c37a308c38dd43f08080aac107299c4bd0c09c3ecb051336810dd21a38029113a8816a16a9d8188d6a1d5220eb5be51c020701ecc00021e214ae5806138de8c27ae88e01039f16b03d9a33724e97c32443001cbe23980625f6f85ab96295910f9e43c939f9ee96360f4d2ba3d059bead,
0x27802271bd78b832cb8c90f3e82a3e003f452432d30004bf6ba6aa8412a05d5e008caf0e4dc7c5dd1ebe0105aa8c114b7486fc0aa3802fb73a45a2e22b04956e1502f4600f6b260289b38990aae56499d2072051c6ea118e1d818f958a35cc75581bd469eba18e52003c4295cb00c27008de8c5d8028f21a4510dc040a848db,
0x32899d5c00043c2b214de0c2baf5786fab4a81728a793a5f0c911540f3001d5aec2f88e601897dbd6295790f1ee9657c74d83d85ab8d2da910fa4ebb0f0803b732eca267577acbe4b31000105c780d148d579b832ee2c91927d62f8bba3436da04375a70608425127335c14c2bd1cc38261403435021757c62ec00852b96018,
0x2a0058e083214128cb63d6347656006f27874fc39dfa8b1bb41c81471be0ac3ecd08c20204801b2abf0769a3c8647319164e00374113d0c7e376fa014889d1ad85102c4c2450ab052f5002791c2a38df0122d348c524740616adc7725070401f591f82c7b270005c780d1f0a37b0397c46612fcc0309cbc4bc6ab1402a81e5d,
0x2031f0011a1b238dc82cb6d02068226edf46e8b7ea192227199b2402e5102c70418fa2a1a5e50ab076ca22c9e3b2b00378dd044f0f08471c05c1923265dc5f17739df91a1b6d021bb7d7ea4d5019529317a39430b0280686a0512f41db1c2eaf53cb000de0c1ba088a4f466ff6321b9195621b089935d1aa0d1e58199b23c2e,
0x319bfa7d600f489d0188b6e9dc94d81507040d74b87d76580d4987c572448d5d174fc15ec6f2bad88f0abd2ec8c9d2f86488600397c47300c4bc6ad5352a81e7a0b37d5aaf229fcd05b5e1502e51bdab46c7d291aaf333ab97650b996c966263948005c780d010a582b1326ba006f279948e7e60408cb6933422c90f2380248,
0x208003701c9e7e05978c865109bd8629c1adb0c099c6ea0007279f8de46272310e0c42b0a1385a7e1b448b0140016824621d1ac20a080005f0087e38609662c050c596366f002f085048c43f07540ba3df28e6eda57c02010399aa1608a40eaa7e6057a304c0513671321551f6033a40568565da0e40a38e0086491e8be3405,
0x23d630ad0b1bc40013c165e1092034841cf12d8460044c2447d80568539028e3873795e14138694c52a4830420a610a01a1e6f1e8bc3260002782c901a4223788110dd1633364805c3820c7d143b6547656001a0f0e387c01c0146f2bc2b0a3d17864c11ac243f0719b81ccb69d8fa88161255a84b0118f4144c8d0da3b02da,
0x28d0db6810df62334224801a3da4472032b1445938001c9e7e059b8bc6462c04bf14304b240000600c3f1c0545b1602c66e073c4c6f110959b7b0c351b91806911d124224346b30084593801b80e4f3f02cbc6432b14001f8e082288b0157c028ca0582598604c300685bd82a61820420ea4140904ed8460051f6038e1e1e6b,
0x247540656e4852af4ac1a2dc89b02a6a9a8f4163fac83c206bc8542d50e928ec0c3ae31ba423ec80b2cf296094f2c5ccb4bb2822c9c00780d0b8098dc5b2464bd543e2a89b2e85d4e5e039848cfd49ae88ea80cadc90a55e958345b490c0129f580b4d20f4897650b996a9e580017161b875c65a0e37c8d51c5688395c52001,
0x2273996c8b27002782cc846370e04051e42b44dc7000078fc686ceefe15c0cf0796cc52b02f7401587019839eb60026e380b1bc445c71090f8f800351b8aac041141180671a32f804490890d1ae5463054d19b8330089c0a32ee28e00a65ac8d6a2444e732d83b16a205b2464bd5427d62f8aa26cba17539780e61233f526ba,
0x2048b8b597710a018e6900c910cc553001cca712f97535922eca0c72922c9c00165e321189e4c3732791208a0e3465f009ca8c60a993814002782cbc6423130dc4d64a8f1bb41cae2ca02334749000a3cb0a005a8f20000b32118dc4f1c08191c44680a351bc5c7046018f801090f9242243468aac119b8330088e00b2ee291,
0x35f4790ca6422398db9934cb591ad43aa46573201e3c9b8e99d5cbb2853cb08b27002782cbc643f01f961b2b01e6aac800e914551495d95b942caf18029b81517b090cb4734806488c001198aa6003afdae653897cba639497650004f2f1f8de3846937940f8aac108c41c70e351b8f45e8e00918071a02a44744908c66e0cc,
0x209179ccb01a2b9eca0175a9c8aa4595cc8078f26e3800522d0c15f971a4a4a12d332c01a0c10acc3a0b0e0101c0738138244b27824ce2c048bce6580d15cf6500bad4e45522abb2aab1acb83131119780e612fa70289bca455b2313296c9a78062a032776ac6ed0a536a801671be3e02aa3138ad10df623ecb8900092006ca,
0x280354e9600d59874161c0263436777f0ae06788a0962276250496aa9279c00d4126e3a033000148f02e892bb32482b0696c472c9cd764617024c0071693cbe232504a6018279c25e3503505559557e5e2ad918995732d2eca09b8e99d5c00522d1d0f3981a4a4a12d332c01a0c10acc3a0b0e0101c0738138244b27824ce2c,
0x25d944ceae4dc7000b41a291e33a0f568d95680354e9600d59874161c26e380052572d00b9c9d1aca4b30e82c387cbd8131a2f3996034573d9371c0029168347828e6e746b292cc3a0b0e1f2f604c686ceefe15c0cf11412c44ec4a0913c96500b8c32e5522abb33131d8bd7076061e73101981371c002d148e99a07ab46cab,
0x25c6557ca6426e62d4f2c002797816643f01d9f9d2cc7e6b1b2b01eab1acb83131119780e61232e88eb72415834593982ca22e04abf2e31329e33a2d3486d6c74cd2e65a5d944ceae4dc7000b452cf4e9663f358d9580f558d65c189888cbc073091974475b920ac1a2c9cc1651176340b9c5aaa40d4157914a81728e6d732d,
0x35d7c8c87e1e6468000164f2f1f9a23d228588419a266a813c8b4ce0810834cc1f594b0687e0b4a4a07b271f4a4b0069402e6a9e2d4e4552294c84aea9b72a89b6bbe4da87262cc3a0b0e2f804a40c8101cc114aa526075520e544dc74ae64a79600f1e000b2f1fba1cf83f2c000b2f13cc87e6833c5b26aa032a536be02afb,
0x207553f34887261ec9ca40c9402ea926955785acf14c84dcaa26cba5e039848818033e550151caf3465d9429e5803c7cae644dc720e54004f05b4a5c6557df41500279f0dd7e69344fdd08013c165e68ec071c38ac3e3d17c23111a028d5971716900001403466ee432d064b291139ccb6c00128816bf6737486a12c3e82a8e,
0x25ad315c90b623aec8c9d2f9800ebf4797d4e6394cae6533ab80f1ea7962e65a5d940002fa819a14f4813ca28580810a24ea0b288b8122d27928244f380364683951371c00182180fa7679603452cf000ac5ad31e9142c420cd1335409e45a67040843eb206998fc16960d0fa5294940d53c580356a7259874161c5754c080e,
0x2002deb0588b3d224ea84198b812813c8b4ce0810834cd2c1a4a4a0b006ad4e4ae9dcb831317bacc3a0b0e0101c07d380f1f33abcae6483950006086d5ac53da9003e755a50bea0009ed4c94cc55960d0ca719494134145803532305a9c97802574ed822997061f81598bddf72459874080e03e9df26d439314819549346292,
0x40e5d94187685fd98036a465d6c80061da17535b10017f66475ccb56fb0002eb65540bea1f3aa6eebc009ad8920adae002df6042296b400ddd7e98b7ac0015b5d9e2deb00052d6ead0e4c52065524d18a494f2c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 9 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 24 ≠ col 34 := hcol (24, 34) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 24) (col 34) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27793

theorem PEqualNP.Outside.L_lib_27793 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 12), (0, 29), (0, 41), (0, 50), (1, 7), (1, 21), (1, 49), (2, 19), (2, 23), (2, 25), (3, 15), (3, 31), (3, 43), (3, 46), (4, 19), (4, 20), (4, 42), (4, 48), (5, 15), (5, 34), (5, 38), (6, 18), (6, 23), (6, 43), (7, 12), (7, 14), (7, 19), (7, 22), (8, 9), (8, 10), (8, 11), (8, 47), (9, 18), (9, 46), (10, 31), (10, 33), (10, 46), (11, 24), (11, 33), (11, 36), (12, 38), (12, 45), (13, 14), (13, 20), (13, 28), (13, 36), (14, 27), (14, 30), (14, 35), (15, 24), (15, 25), (15, 30), (15, 50), (16, 18), (16, 24), (16, 25), (16, 49), (17, 20), (17, 28), (17, 40), (17, 48), (18, 26), (18, 37), (18, 44), (18, 47), (19, 26), (19, 35), (19, 45), (20, 35), (21, 22), (21, 34), (22, 27), (22, 35), (22, 46), (23, 26), (23, 33), (23, 36), (24, 34), (24, 47), (25, 31), (25, 37), (26, 41), (27, 34), (27, 41), (28, 29), (28, 50), (29, 40), (29, 49), (30, 34), (31, 41), (32, 37), (32, 38), (32, 45), (33, 41), (34, 39), (34, 40), (34, 42), (34, 48), (34, 49), (36, 43), (37, 41), (38, 39), (38, 50), (39, 45), (42, 45), (43, 44), (44, 46), (44, 48)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27793.no_col col hcol
