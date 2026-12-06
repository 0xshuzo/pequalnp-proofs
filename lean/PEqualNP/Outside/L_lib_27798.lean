import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27798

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

def E0 : List (ℕ × ℕ) := [(0, 27), (0, 32), (0, 40), (1, 10), (1, 24), (1, 27), (1, 32), (2, 27), (2, 29), (2, 40), (3, 7), (3, 15), (3, 40), (4, 6), (4, 18), (4, 24), (4, 32), (5, 16), (5, 40), (5, 49), (6, 9), (6, 21), (6, 37), (7, 10), (7, 24), (7, 34), (8, 17), (8, 19), (8, 48), (8, 52), (9, 13), (9, 30), (9, 51), (10, 15), (10, 33), (11, 19), (11, 43), (11, 49), (11, 52), (12, 19), (12, 27), (12, 43), (13, 21), (13, 40), (14, 15), (14, 33), (14, 41), (14, 46), (15, 39), (16, 22), (16, 37), (16, 38), (17, 40), (17, 42), (18, 22), (18, 28), (18, 37), (19, 35), (19, 38), (20, 31), (20, 43), (20, 47), (20, 52), (21, 24), (21, 34), (22, 40), (23, 31), (23, 40), (23, 41), (25, 31), (25, 40), (25, 43), (26, 40), (26, 43), (26, 49), (27, 33), (28, 32), (28, 40), (29, 33), (29, 44), (29, 46), (30, 35), (30, 40), (31, 36), (34, 40), (35, 48), (35, 51), (36, 41), (36, 46), (36, 47), (37, 51), (38, 49), (38, 51), (39, 40), (39, 41), (40, 44), (40, 48), (40, 50), (42, 47), (42, 50), (42, 52), (44, 45), (45, 46), (45, 47), (45, 50)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 2 + 2 * 0 + 2], [6 * 40 + 2 * 1 + 2]] ++ ((List.range 53).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 2).val = 0) (hB : (col 40).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 2 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 40 1 (by decide), hB]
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
0x295003bc009600285c25c003447a5b27b05986f700f800ee003fc001d0f001fa000000000007680000ec4e441762e4f00054bd238d5841a003ac0119002e5a000000c01a7a1590410262fc1432250d800ce070103818150b9246e39089282c1c65028bc3b1184806481883c441f1210c12010c1401604190402800032e826d7,
0x25846c1914006695401082c8022e0078801a663631c8c86a83800a90f001dc851a519d4f10d732d496833842800f0002c400565c00152be49801aad452c505884149f549181a2f0da5348b61325d58085ced939b4988004095c00b289a3d7ee8001a136c84835800364380088464fa60d8057f0cc9c4c30a245e9726c254400,
0x20087001f2001e324c49250298ca8e302d1566b28c48ccaa1fb0cfc3a599a400e9003e000e338a5000f70020800c53d8e0010300000a47c00001ec0067001169d4d0004e006f37c0028003d400e50042c00f40043000e44000200007980202003f801e4002280111112d2be2ab642c7980798eaa1bb1c65add188616b1c40a7,
0xb7000ae711d000ac8136800008245880ea56801b71b679b800fc00001f600003e80076]

noncomputable def c_K : List Nat := unpack 9 c_Kw

def c_P : List Nat := [
0x2002e1085b307dbd0240098cbdf4f4090024b2e7cbd0240086cb5f0f409001df2c7bbd0240068cadecf409001732a7abd0240056ca5e8f409001432879bd024004dc9de4f4090011f2678bd0240044c95e0f409000d72477bd0240029c8ddcf409000472276bd024000bc85d80e6b001632075839ac0052c7dd4f4090000b1e,
0x2ae0d969240963a6d2e290601412191f0012a9e208105c0a18cc45b3005a754c1554a7086d756ca54b1f00098dc842e336644955a295e8961120e44763a6d8a5b38b0018050e03c365a049183e6e4902454034a964528841089028767051a6864b9155b2968cac002637210143198884be2030bf880000c04c7efd0abf02f21,
0x22725ae6545391801b05a65171c3368242e070f81440bcb40844e02b31bc365ab19000229199a8d97e7060c01b80d48175b6c246bfd1f26002f1bcf99a02863311781016c1200005b3021abcc0212f9bcb01e2b9287e5c640599b3200098dc8465168b93324aad14af44b08907223b14b671600701e1f370a80629442084481,
0x3390b33538c92e2a02a3e0029d3a4160a963e00651081738188954221504b05462074ad3e65313a00ce730bad1734061e005371c9dc3ed605b5588b61c19ce3396c2ed86e4008f02ee3268ec9823912e654003a4a1b0e01c0a66e0b6b8e5aac49b0316c389cb6176c31e05c72b11d930a0231400caab01598109339a97cdf05,
0x21b1e89806299b8e5625011955602b3021044832c87478239114e46003a4a1b0e04025678171d9c87ac39b03174389aac96ec45cca800389c356760b6aac9ae1f9a030ec029c8ecf28b75019d29f950aa5aa1120c5cec510a80c40e9ba34ca6311c88007494360cce39d11ce28c37c1dc401430e9ca7145c19132500380e467,
0x28b9a030f0029b8e4ee1f6b02dab3b1ccf9d33d9c990ce71158c800749436100e59f8890ab041a20a8231400ca2b113c20a7230020054399f0c44aa110a82582a3103a569f329884722004a0cce99e8c44aa110a82582a3103a569f32989d00673985d68b9a030f0029b8e4ee1f6b02dab3b9c991c80171ce8cf39399383c0f,
0x33616cc086af30084ba7665ad0be6f76198b01e789d4b6747e069f63e6e035f3346face40078f9ce245e88b65b6652ba895b2977cb00074942f238d88a45e824861a298a5b55124380f57a243e4e394e4cd3a71005cb3f63a6c18050d9681246490252b3c40a1d9c1469a192e4556ca5a32b001d250d87002863400339cc2eb,
0x2001b120fd029ed1434fd3abeceef0331603ced3b15e12ef96000b4f82ed101e1d2d86cb4c42424812c74da5c52004a079840da1878ae4a2c9bd90162f0859ad730abc005a6517087422430d14c52daa8921c07abd121f271ca72669d38802e59fa055c1b2d24812c74da5c520c02824323e002553c41020b81431a002e70e1,
0x2d8701d28c8a55125854357a243e4e394e4cd3a71005cb3f40ab924094b8a41805048647c004aa78820417028634005ce05b3021d09c3362ed11967b7ccd164106f9416a7a2d90634258bd0633358ab6db268991e64c4097b6a3a785eada52a39199cea8f7f090f41122020644f808fcfab5238ac6a8e56ca5632098cbe4b2e,
0x219040141a2d540554e921493498420f939c40127adce539729c61018334f60a27740193c1b75a454626960aa567c838cc8c08738b096a422a40e94670cd8173816cc0874252c7d432800121945c2d20250d8a3d0d868a060155449048655e890f9387c00394e48204334e85c0a710052b3c18d01cb3f56ca40042160290128,
0x2a7490a49a729c93084e200b84be4f5bb94e3340642030669ecdd910513ba00c9e0dbad22a3134b0552b3e41c66460439c584b521152074011dd8e34278cccf22204e4fb27341e58cd8a382e702d9810e84a58fa865125970006c4865170b48094520062b3009c7a84110681e832c874789404a5c8a30050bc08400024c8c3f,
0x30c77cb0005c2d3e6980a189145e044b0248000499187e1900108589404d2c0a0d148243296048f800954f104082e050c50cd20a33d0e93573465600210b01481a50d9830b5fb2938c93e045330a3db713727001f97905a480c5660138f508220d03d06590e8f128094b914600a178108000499187e19040141a2d540543e4e,
0x2481e18a6929a79218ecd6296d5c490e03d56cc0db2d5b29003083c6fa704166375a94630256605a36508ba89924a6f034ac1e6e8f8b2777d069f34c7e9fd205d6da4d1a7e5e526081884b7a0e335106c8c084fb748aa394521034a05ce05b3021d09632047c994328000d8907e65170b54d109861c5f37bc0cc580f3b61a57,
0x214699119e4342088580a419645e9e68cac003040256a4d98b096205e8ccd62adb991e65eda7f092267380b3a632f0040a351fa8819d2c8738b26c0c3a00a727d3cb1801343b3a9b3501c2ed02b74036016380bb5c723b393554d36061d005391d9e516ea033a4c464071dca4674a918102418b9d4a455188528b99508e4400,
0x275533a80cd405ba590d71cb650336062e8713568add00380b8ec982801ce4c82b192e654003b3984c3c72d56a48117250122601a5da02b3707a9cc35d24c8c080282ea6c766ab892ab661b88e732a2287487299881c7146194c62926ab652899280018303338ea8b901ae00ecf61121501562c3d4e9d02c794b1f003181753,
0x2a20d918109f139157623912865000240306105ad11cdecc38b0154490e03d5ecd0fb815b2900068e4c7acd3e6a5f319a5c001728c87a960012252e215d61c0c6a98781e0a0286cb40923248129788210448344075be00062012829abd3e6a5f319a5c00172d547a562a08ca255138b9cea529c8c00483b4a5c481ab008f28b,
0x31c03b05c52170b781b149ab76229b93800fd1e8236a335d70c526b2003c604b1d3545cca008d479b75c07874b61f68310909604b0d7493230200a0ba9800181a4a31ab60f0e96c3ed0621212c0961ae9264604014175363d64e65772005c24b0d8f44c0315d6053574ad49035671d50ce95120c44294940aa5a26959f0ee52,
0x2a194000903e18416c03e7d069b80d7ccd1beb39001e3a785ead8f4113ed79b75c82d6a3f51189ac1a34210007e5c2088190162f08636417e9d19ae530a08b54d000d8907e81328b95f1f3e834dc06be668df713006cbd71a61929d72420310753afd949b93801f9046d1f6bcc94eb9132e384061783683a9d7eca3e044f678,
0x2003f408bafc822f2c7347c511be502d904005d5e46ec41884b7a0e335106c8c084fb748aa350ca00048824a6c24739950decb450e8340f4394c3e6e31038540338a30ca6314935c556138b901520e8f1280933a552697120c4580a10a505e04940a880009689a567c3b9492e29218d1441b23020195a4f89c8abb44c944722,
0x28992800907e810d8b9670d3ec7cf99a3701adf59c800f1d3c2f56c7a089f6bcfd3a1683c57514584b19aeb6eb8003f162351e8259ac905b03f4ea310ebc0cc1809bb4ec3f7305438ef9605e4200241fa045db2d78f8116da4cf6b65e58c01022e9f9f904b2069f63e7ccd1b80d6face40078e9e0f4113ed79b75c8fd463762,
0x36581c54ff1424c4c6f12004fed04b1300dc00115d61c66332038c653430e9ca5745950e5590d969240914d5cce956354d2abc120c4140510a51028704866502a670507c009689a567c69a192e45219ad441b23020615a4f89c8abb8259a3f518d9e81a2d5a0415015599ed4e992cad082986557d4b1f58c81432868cac4722,
0x2380bb5c723b390f52d36060a807391dcd4be2725ba80ce000ba4c4e331ae654006a39850e432da8962601b80022bac38cc6640718ca6861d394ae8b2a1cab21b2d2481229abb1aa6955e19d2a0a0289062814382432214a338283e004a054d34325c8a4335cacf830ad11810455da264a2391346560082cb0800c245a6ce5d,
0x226018a6ae95b6800800c151c9016e000fc3243358200a30a902d7800200310095b68007e19219ac10051854816bc4a55d02552808caa561e05c72805b0e176816c02dae399b0326a5f1d931c001145a9c66329c8d732a0010018d47319670e4b60aa569f94a51d006100c5d6d212a544722004b1cc67b58e176815ba01b00b,
0x26e238c2a871461cca8e200a2874e134a1ca66207196e0e5b799ed6e7163554c74011e4d848b49dda6c35c13084025c93d7a0d1681d9ea80aa9d32414c12d50d195a264a058f2963e0082cb197711dba80d38b63a4c40020031a8e672196e0562a08c7955289544e2e405b8e657158c8a72300100187673396df596356c363d,
0x239404d818b61c4e4fabb40b6016d5744888127738d89ed70f8d58e76014d4c2751614e46b9954965c001903080787239ee86970004c40e71d50000c18390c866b99a4c40e70004cb7071d51cb6f33dac626b738b1aaa621000e8021f970eed364058984266a709ebd0012a58ca06100f0a9b95b90287159b99c140f539a686,
0x203289544e2e405ba72643995c5632725d9ab75189ac84001f864100505a754c1554dc8f26c245a5977125aa1732a29c8d4b1f00416583206102ef7332dc0cf6b73dd1ab75004b0640c201e060e4bb13c6ee71ab1e4c403b00a46e83aa9a4b2e000c8f0d5badb529574095450032808c4e4b2a958569670004781771a347672,
0x3789c990e657158c8a7230003060d442396f75b4ad498f59408b8363d00030607213de820b31bad4a31812b302d1b2845d44c9253781a560f3747c593bbe834f9a616d046010ac640006d3f1945e2e5e416d71cb650336062e8713568add00b99500270d41cde016d71cb650336062e8713568add00380b8f4ac3b261504628,
0x21d3c9b03013245942a1c2e5e4be2017810817765dc5a32b0bc84007e81415b52c7e0c8197fb9996d467b5802580c18351c828735f846512a954ac80110f02e83440ec985391801083814df4c464b9ba00c67b5b9c5874011dc3ed605bac76d93e802580c3c0c1a8e49cdf046512a954ac80110f02e83440ec98280189ef439,
0x2256e8fa32378ba89f41a59040ac1e7cd316a512db94b26f66058bd7964970bae658c8000da7e3287f810189c962b4b380023c0bb8d1a3b390a6fb36060e6f1393eb6016d70f9d80535309d458003c351c88473e000627258ad2ce0008f02ee3468ece536064d4c2e6bf0a6fa39bc4e6f8e5bda1488d20a33c862c05356ea31,
0x2273db7096a868cac2f2152c7e7f6847c994328001fa0505c2df473781400e7264158c9c983001e1a81c424b04d84313a00c64073ac766334ce2f0e0008e2fae3268a30467b5b9f0000961e1a81c42099c983239c518732a1bd96e200a28741a07b84d2872987cdc62070a80665b52264a006a0704ce4731985182283781b1a,
0x21883a9cf8113da108a83001fa092c9de1c60698b1b5aafe120d89f011f8d51c6b9200204329ee1b0827172148880a907478d20a25012cf21a4d2e2c050c43a1809854385cbc97c402f02100003fc0b56ea796a138844d492982aa916a5c52431a032fecbb88cd7cfd3fce85e902ecb44d3d5ab6d268d3f288367c08af2929f,
0x31b20978425aa11855e5dc44170a003f4099443c5032723b9aac9d4066a02dd2856b87cec023c9b091456c9a06ed593100d8309199cea8f348d465869e0be778796a84483173b1442a03103a6e8d3298e0b8592cb8d7249fda04722001fa046671e24eaf0333f2c8ed3b4170aef96000fd022ee20552b3e4a6c246041262f08,
0x291248a0f8119661cf68422a0e742f9ee18678b40d285b3005ce0878a2ee220b8552c7e7f68001fa04ca2d383193e1c4ec56329c8edc80175019a80b71e25d2856b87ccf6b3b009cea5968a0f26c9451891456c9a06ed59e0be4c40360c276be9199cea8f348d5034a9fda24b2e35c90007e81108142c700cf17668fd44b26f,
0x27e8116f1c523b5408c0875a4492289661c8a839d0be7b861999e4440939a1b1369a97dc18c2ee220b859fda24b2e001fa04ca2d634062b3009c7a84110681e832c8747894a58200a29268345a1f2738802a80a9ca72e538a9d24669e93084e80312d48e7309d00534a813d6e794d1dca5080c3628f29b08dace460441d4eeb,
0x228c88f720633489c965391800800c231e1a8e1c9240e80222020ee85248a1d006965add6d233038cb6a73e01ca3242980540300118f0d4131885191aba56da812a940462801954ac2b4b14e4600200304c3dc859a3f518d9e96810599ecb2b465634b78e82e156320001fa058f37962cd1fa8978431b20985045dc44170a00,
0x229aba56da811706c7a26ca356ea794d0d89e47158d51c899280064400630a7b95239cca8714622874e2009be9c8729b94641f3718b222a018a7263dc8387248992800800c61118f0d413650c938bc39002380bb8c9a3b26001a8e01e0a7269022020e802248a0ee1f96611ac0b42ac1b27d2a08e717828ac470171d9303adf,
0x2a194000640c20417307676198b942789d4b67477cb000ca21bf72e265106e59714f89e09668fafcf8113da12742f9ee5586b8012e6367a068b40ecf5a0415015599ed4e992cad0829850ca27f6802c79632052c7c007e1932f2c903a00888083ba1492287401a596b75b48cc0e3194ccb6a73dd10c3a7295d1654395658d5b,
0x20a188765a260c04d441b0a8713e272e5e6099a68cac2f2150ca0012019328182e2f0f8fada7e674227b421f7353a17bf72f3dca90b3305cc30f36cbcb4fed0003f480640c20672a6c78c0280a065c82574035c0163c000630f366a8e01db55e8fafc0120823f0fb9a0c8200a3e0002e7000650308042cc899441b965dd3e27,
0x22c9a540e80215980f29a6c51cee52420886d4d94d848c08419643a3c75a4492284a52d034a9661c5b3082d24ba765e9f9d866461748797789d5227f2d9d1f99d6d9aa38078fafcf8113da108a831f864100565e59df2c47c98007e900c8180a1717a779ebe8e6f028bf4e6f8e7c0396f68522356ead20a1e4d8cf21922c02c,
0x3219fda0007e900ca200cd15f47378145fa737c96e81cf8072ded0a44690519e4316029a32b000305c463c35061a1011dd0a75483a00c44043ad2249140008c78734b7401666945924a5a040ac1e598dcb3198c0962e656d035bea92d9d1632000329b91a7ee7c7a26018681e292687c9ce2009ca72e53899a7ae803384bee7,
0x2c9252d020560f2cc6e593bc604afa0d45ccaf96116d04dabc98042b190001951a7e178b9a30b334a2c9252d020560f2cc6e593bc604afa0d45ccaf96116d04dabc980425d0e05026190e8c342fdcfc6d57142f44ce6dd554780ed5bac74f0794d1e82236279f56a47158d51d3c17cef3c5f100bc080b6090338cbcb2c64017,
0x2b2084604ab528c5ccacc0b36b02c92e0f80041d23f73f1b55c50bd1339b75551e03c74f07a089f56a4715ac640003f48220ca21258f0d49ee96f038bece4c828c8b93006362b9b412cc209c5c8522202a41d1e348289404b3c86934b8b014310e86026150e173465f100bc08d19585e420065258f0d423469f841d20599a51,
0x3520e8f1a4144a0259e4349a5c580a1887430130a870b9792f8805e04200007f817e9fd205d968991a7e5106d79494f89e09a66d9aa38078fafe0ea73e044f6849d0be7ba56add5979668cac2f2147c9943289fda0007e900ca20424b130f1a7011d548772912884460413d6e4914420312cc391506003f130f13b834134c37,
0x21790a963ea19442754002413a77ac8e9fb500090eae387ed400213aa8d9fb500060ea4ecec331729af13a96ce8fccd1f0227b424e85f05544f51c4a210d09e4f6a124d8374d1e34e4d492982aa916a5c52431a03344cbcb4455a331acb8f268184cd59218d1b4b102c7bbe593fb42963f31979ae48003f6a30827172148880,
0x32090eacd7249fda00079d69e65ead99ab2205e81092267380b3a3c078aaae3a6a8d67db40d6e9c17c365e9f9185d6faa5227f7e069f6777cd30b01e2da08c0212e87028132b928321d2f881901618568819866a701a2d65dc55015968994e925106c98424f89c96a8820620e3323021fee922a0c66be98cbe43ab60ea51f26,
0x2b208176c4b53d16c831aa8c780f1d36b5016fe12364d1032c498806c1848cce691aac64121d5c965c6b9200200bc061d1ace819eba940b9c2028e2d9810e845db12f526cb3db681ab20837ca0b53d16c831aa8b75551e03c74dafe1240cb06c184a546691a910103227c047e47158d51d3c17cef58d96313da849360dd34b1,
0x21a7d9ddf34c2c078b68230084ba1c0a04cae4a0c87622ad6405861a1971e596982f8805e0499ab081956add6058619eb9d2856b87cec023aa90944261e6d9a9c27af41a2d808fc8e2b90eac2f213ceb6632f004f498bc6e2a75f3b1ccfa723b15981d40642089cea541966513c4a52d034a040145b3005ce1c33621d09967b,
0x200218d019b320ec9fb9f8dec622ad971e666ac6add60586238ad632098cbcf3ad004f5b8ca196d32ac3cd8027a322003367a1189141a294b6c05e043ceb400466e329a91a20ec80f1f39c74d5122f3681b1555b7ca121d5801b9108dec748fdcf9e75a002337194d420a5a35b039c780f122f474d51555b681b1acfb7d52fc,
0x2e51938d1a2a9f4d818389dce476ea0339d4b28a320694e19b0b6605db116c831aa8c780f355910c691d36b50160cd73f848d9343a50ad70fc0cb126201d8046c1848cce75479a46a32da32d320b4ea982aa9d7b74e0be1b4047f21d5c965c79d69ae48a58fb0752009e93179b51bac8211812ad4a31732b302cdac0b24b83e,
0x247159e75a009ebf1951a6a0c819b8020bb4240d98376cd5ba8cc6a68180c43a6d2c06027021205438ff36972991c03be0351f553ec7cdc06b7ca05b20c047e47159e75a6b9205e4321d58027b2c6d3f07d1bdbe104e2e4291101520e8f1a4144a0259e4349a5c580a1781080004b8a486343ceb5a32b004b07c306a0376c01,
0x26b922c640a58f8027acbde81e3a6d8fd45fc2481960d830348d465756a6ee37b71fe06023f90eacd7243ceb4013d96369f8cade6e81bb9238ac013d7e3287d1a6a6ec16d93435c3f26201d80523339d51e32dc1e75b2597001f8ca8d4f5a80cdd69080004b8a486343ceb400467e3287d1a6a0377245186852da41781081b3,
0x2613a8b1cda01fe0659bc65ef6023f238aca7233ceb4d7240bc8643ab004f5b4fce00105da1206cdab75238acf3ad004f46032066fc0f1d36c7ea2fe1240cb06c181a46a32bab5376cbdec047f21d59ae4879d68027afc1f46b7c078e9b63f517f0920658360c0d235196ce367a068b5681054055667b53a648298808fe43ab,
0x2365ea4db5c165ef4f3ad60ea4013de10d97e705e9f9b80d46175bea9489fdf9c047c9983a9004f5b5c1050b52e2f0224812400025c52431a0337e95a9204aa5011954ac3c0b8ece536060e6f1393eb6016d5ba8cc6a68180c43a6d2c06027021205438ff36972991c03be0351f553ec7cdc06b7ca05b20c6b7cd70f9d80535,
0x267b598ca665b539ee8861d394ae8b2a1cab2c6ad8a6ae95b6a045c1b1e89b284719cb451060c1235905cc30f364f5e8345aa80aa9d32414c3578e79d68cf888992c27553ae1a963e0065f22ea79d68cf88006af1dd33ae1801ffc641ceb860022f157d3ae180067c417cfed13de100275c3479d00432da1dda6dd381336abe,
0x2006df2efa39bc0a2fd39be396f6852234828cf21cb44c2c0528836310ea7c4ee71606027040c1d004150e41c6677291734646d917c402f0210392fdcfb578e79d6b4656a19405e4309d532f90006e4687c0ce515dc976395ea5a28136509008238ce0c18189ae0b9821001879b3ceb467c46af1c8bc584ea8003e06103920e,
0x3cc000ff9a365f9c17a7e6e035185d6faa5227f60ea5b7cb47c9800fde66d8621d9689830135106c2a1c4f89cb9a382060be20838cc8000236e48634067287e5c640599a515a04166377ee7e30258dec622ad971e666ac8109202ce6e9c23c075f0da3a6a8b9957a936af1c2f2150ca197c884ea9632098cbdffc690ead83a9,
0x3d6000b3ae1d0c7540031eb04c2f210af500018ea870b9d300057a9796df2d97c87ef30bfd200173a62020740005fe901081d0000bfa3c91ff341bcf00103a1ce1887430130a870b9792f8808000218d02f217ef3197c86df2c7fcd000379e18838ce0b60230209228966d9abc722f147fcd84ea8000d1873b02dbe5b2f90fd,
0x20de7cb7c631eb3578ee5f100273e414123c20096f8ef631eb3578e0de7a17be0072f8ac031eb0ff9b04ef00091e1161d3ba0073f8088d2ee0010bdf0c4275507ed80209de011e75a77ed000e9dd0a34656cfec801a5dc1991bb00083f6ca446ec000efda218b3ae0067f67420de78bfa2d5e39e75a31eb0008dd8050bfa231,
0x1bea17be39f30a3ca00f3de1abc79cf900039f35f81bcf96f8dabc773f8063d672f880028f2df0f3ad]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 9 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 2 ≠ col 40 := hcol (2, 40) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 2) (col 40) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27798

theorem PEqualNP.Outside.L_lib_27798 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 27), (0, 32), (0, 40), (1, 10), (1, 24), (1, 27), (1, 32), (2, 27), (2, 29), (2, 40), (3, 7), (3, 15), (3, 40), (4, 6), (4, 18), (4, 24), (4, 32), (5, 16), (5, 40), (5, 49), (6, 9), (6, 21), (6, 37), (7, 10), (7, 24), (7, 34), (8, 17), (8, 19), (8, 48), (8, 52), (9, 13), (9, 30), (9, 51), (10, 15), (10, 33), (11, 19), (11, 43), (11, 49), (11, 52), (12, 19), (12, 27), (12, 43), (13, 21), (13, 40), (14, 15), (14, 33), (14, 41), (14, 46), (15, 39), (16, 22), (16, 37), (16, 38), (17, 40), (17, 42), (18, 22), (18, 28), (18, 37), (19, 35), (19, 38), (20, 31), (20, 43), (20, 47), (20, 52), (21, 24), (21, 34), (22, 40), (23, 31), (23, 40), (23, 41), (25, 31), (25, 40), (25, 43), (26, 40), (26, 43), (26, 49), (27, 33), (28, 32), (28, 40), (29, 33), (29, 44), (29, 46), (30, 35), (30, 40), (31, 36), (34, 40), (35, 48), (35, 51), (36, 41), (36, 46), (36, 47), (37, 51), (38, 49), (38, 51), (39, 40), (39, 41), (40, 44), (40, 48), (40, 50), (42, 47), (42, 50), (42, 52), (44, 45), (45, 46), (45, 47), (45, 50)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27798.no_col col hcol
