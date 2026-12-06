import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27691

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

def E0 : List (ℕ × ℕ) := [(0, 11), (0, 41), (0, 42), (1, 2), (1, 14), (1, 28), (1, 32), (2, 33), (2, 41), (2, 53), (3, 4), (3, 40), (3, 48), (3, 55), (4, 6), (4, 29), (4, 49), (5, 9), (5, 16), (5, 24), (5, 31), (5, 39), (6, 20), (6, 33), (6, 40), (7, 29), (7, 39), (7, 44), (7, 49), (8, 13), (8, 46), (8, 51), (8, 53), (9, 15), (9, 22), (9, 57), (10, 12), (10, 35), (10, 43), (10, 50), (11, 23), (11, 25), (11, 52), (12, 24), (12, 42), (13, 30), (13, 37), (13, 54), (13, 56), (14, 20), (14, 33), (14, 36), (15, 16), (15, 20), (15, 36), (16, 44), (16, 49), (17, 34), (17, 35), (17, 48), (17, 50), (18, 21), (18, 42), (18, 45), (19, 26), (19, 29), (19, 39), (19, 45), (20, 49), (21, 34), (21, 38), (21, 48), (21, 55), (22, 36), (22, 42), (22, 56), (23, 41), (23, 51), (23, 53), (24, 43), (24, 57), (25, 26), (25, 42), (26, 27), (26, 52), (27, 42), (27, 45), (28, 36), (28, 42), (29, 55), (30, 35), (30, 40), (30, 48), (31, 43), (31, 44), (31, 46), (32, 41), (32, 42), (33, 37), (34, 42), (35, 54), (37, 40), (37, 53), (37, 56), (38, 53), (39, 47), (39, 52), (42, 50), (42, 57), (43, 54), (44, 47), (45, 55), (46, 47), (46, 54), (47, 51), (51, 52)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 22 + 2 * 0 + 2], [6 * 42 + 2 * 1 + 2]] ++ ((List.range 58).map vcl ++ E0.flatMap ecl)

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

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 22).val = 0) (hB : (col 42).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 22 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 42 1 (by decide), hB]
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
0x1078ca194793e86e1e839294b61b01f23d513ad0229145338ab150d50014a000004bc9c52d2e45928000004e00039000374dc000e3410fd08c0404c32040f9048820200b1480a1d00010c1100800164b11550d061120584101d30470843589d1a4003201b088b52a4170848e054c31209912c0600c050040f0248d46d003b127,
0x12247b4394f5300c2f870494004e80048c00378b7281184cc003d4f21c50638000521153a91a43cf74b4df001241300000000001392fc42000c70d0000ec662e8900f04a0aca34b0b024c310b0760cc3a1585c1fc770e06b1bcd225c371806d284c50b8240c0203a4262bce80f87529c1a1000e0007822c25218c00b46721c28,
0x13d0004c8000004d138ff000ee26ccb2b0e73cd032c92b000004f40000000000004f0473c4c93411e2b800000004500036063310d141c7e2d07d1901d248c11a92a3190916c00288004ec002500012547000e147519480f03e10c3940047c531148a11050309460a80038888244bd298510a5290009f334db1c92235cfe3f000,
0x1278aa3d8611a0852f0352585e09c3f188da4847c1189a169173640051000001430003d1cc8c1601c15c000000053550000cc4981934d0a050b9204cf00142001052a00d0014100149000d417c830bc953b44f2cc983ed1042cef2b48053901174b80d8bb39800500004c40000136001340013f0010844d114d4004dc004f800]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_P : List Nat := [
0x14186c3514b57c8149d0f495182e8401a8a82dcb71a50b000b84886c3555e50d003ac0056d5d509003ac004c55c505003ac003455b501003ac003155a4fd003ac002b5594f9003ac0029d584f5003ac0026d574f0864980054d564ec864980036d554e9003ac001c5544e5003ac00135534e086498000e5524dd003ac0001551,
0x10ac6609cc40780e1e81a1f4c30748a1fce14a811180204a48917450188161944f19c74430090900042c4e084252f0152fd604b4af43c2b08c0d17c410003b069163002847831584074845d474994680a4280946482434ec001164790e2fd603e12f3813337c682a0422606b3dc413d8d61503f465041cd09164d92e13157000,
0x132caa02d27319110408c30cd303d4436d552b5593155a000c8048f9590211e47c1dcc53c001280833bc553b48b27d100b8024e8310c5614f4a947c670003b0682c1d0a2458c00a13e4dd63138bc0550a024bf5810f1ed2001d1d158ec0050d1d4ef1542e008315851f19d3603d39274f10f0000ec1a0b116300284d13f58804,
0x14d4b90c805244ed0dcc604c8e3bd660003b320340682c1d0a2458c00a1455a0423ecb13f4e323868018ff2350500ce201551000903e04559d610c00247c1b0bc550003b0682c458c00a0ef5984711c9f125324f031270d54ed102653126d570013e1109f594b037d30375282b92f1608d2ad2e15d2d16c9e0211a33017034d4,
0x123c9a50812515683bd660003b321400d01a0b07428916300285ac094347543c7b0b80242c4e480070c5612f01547c262fc824600a46c8f0d805474840ccb90003b0d01a0b116300284d56a004ed22cf11f13a0c4780853d44877314001d0ee4f8a15a4013b48b3c47c4e8311e0214f5121dcc52808327d65115673e5644fd62,
0x1054bf5800008916300624790e5b8740900019816084251944f2f015430092fd6042c9943c2b470070c00247c1b0bc553b9692808327d65115674fc9d48460244ab000220b07428916300f8189395b48d1652815cd6370b01e81a37d451fce136d550007c168615b1052306811165244ab278834e00f285694dd634fd624d56a,
0x14d0a846ca54cd10145131f476084791f0751a41b0b0f0004b0018ef154b31d82e00823034b50d515184a7560000ecc85003454462458c00c0ec4e42c5c08327d10285694e8314fc3c3c0013b4563bc55470070b8024847b0c42b4396e4f4a947c67000220b07428916300624dd6f0586513c671d10c024240010b13821094bc,
0x10dc19074b50d4003c9511e92a0b572040f71a8f50e02a01016020292802709c150787c0681a0387f1881f1dc1d2fd2c044b2019290c0b10dc2c5c13803d35210ed1592b1111c01c64059211ec6710c310ad0e5b82303419074b50d4631407b240000ecc83c9400d151175163013647971334cc05c12590cb0d8f85b4285aca3,
0x15b4285aca35cc1b0b0b001875070b31d8ec5c02e0082d5c92b110640586710c310ac23034b50d515184631407b240000ecc83c9400d151175163013943d74145114cd131f4a446c76084a94d0794a4a7560004507428d73040f71a8f50e02a01016020292802709c150787c0681a0387f1881f1dc1d2fd2c044b2019290c0b1,
0x104943269452388e1a0125908d4a8f85d475070ec5d82d0c90a0250f5d0912ad3803d352e4320143723d1a029190990d114ef06d1e5c4230351518463140000ecc83c9400d15117516301365dc390c1703c0010003b321400d15118916300ee4e42c3b1765b4a35cc000891418916301390b0f81d175334cc05c12590cb0d8f8,
0x134ce43455b000844886d5ed1c498811b15f48cee354b72d8402ecac3d810494f93d438001063c8b852c175e8074749948457428093c001434753bc550010e3b11e0bd795bca35cc751a4b0018b31d82e0082d5c92b110640586710c310ad0e5b91f19d365dc23034b50d515184631407b240000ecc83c9400d1511751630178,
0x11f01a000f25447e0b47a600020c4390bc763c0012c8063b41c2c4691d17e3bd660003b321400d0b445116300280682c5fd6b28d730003b321400d114458c00a01a0b0745f89e330171696c32c361f4a0000c8184295f55f3555e1b57b48c6d0500805d7a0641d21446001063c8b85454b5f0c720d1d204d7490813390c49d1c,
0x1364ef4c55c000d41086d60c103dc6a3d4380a8040580809c270541e069810a57d1802017578304b24207345c95414d85180352d7c0641d17c410003b418c83c9400d0b8521516080e07c66074bf0a8042c80609cc42c4371e9800b17f2d435454611fce10a57d180201757817c410003b320f250034545163001a605724acc3,
0x14680a464822f815235052f4254dca911165080004f0314fc3c0942d4ed103c001278833bc63284c51d82128d731d4b34405100022321400d0c0459121e0ec45186100b73b8bb40122204d815125460d73dc002e1263506b614c720d1d21513490813490c48d1f33d1e3455b0012620069610980fd47104f64b8f8358544cd46,
0x11e4910c47e2d00644cd92ccba538221c8b4534c81bc483240c504181c5540002238434540c0458b0205890250f1ed0b1392001cbc0551f098bf208003011c43119620125148e50c9a04964238683e16723505111654fc9d244ab3240c50418000e127d3961c8e510120496450c9a3e16723868244ab4e00f4d4b90c8050dc8f,
0x11bc4808c0d3240c504181c5540003b38434540c0458282058c054bf208bd3e918029041cd1b2ed0916400418c04594b62d8310d141b0a8420731ad85414d8354ce001062e1261a1476280f4dc674d4b9478070c8054845d0dc8f4680a465884e5872788343475284c50b8021d82128d73474560b45b1d4b33b186440514545a,
0x10ac6a3d8103d4380746b058082c4e5054645302253cf0208c7214cf064784998d2058c08c0d17c413240c3cc13504180003b418e10d0b8540c0459470a18f070ec00474084f10e47941830008ef599145fc000ecc850034301160a01a2d02e1d82c639841a18a001062e147201266357e4545a1d4690b43706c2c1c8b42c189,
0x1188f80b1392c5920bc20000ec004251d0f10e46605830008651102f24800088620b0ee4ad911150c0251e5b90f10c66058651112a045290c10b0c800088c0458624b02d64045430094796e43c431981618c5017020184e11f81a1f4c3194444a8114a43042c320b18e1dcc00bc762c8064b4772d4850780e1ecc406c2709804,
0x1384342e1483011665106451751e0211d41c3b0013c4390c0021dcc00bc762c8062c5922d4850780e06c244a0114ad914e00f4d4b90c8050dc8f4680a4dc67464263bc1b0b59000022418342e1503011651c1c188f84b11f64ccf210c74998d204481b8b420cf01cc5a5382245175534e51d4691c55400022418b8540c045947,
0x11206e2d07316914618833c1131f54e088760854d394751a4b0018b52141e038791f01b090f000528044ed1592b248ef154b31d91c01c2e009211ec310ad0e5b91f64c2d6412d1887e068f95907b24063140133345c080cc05c615f4cb0d87d2801d2182863d4600d4b62c230345f1055160941060f304cc903071550000ed06,
0x11451565913364833c14e0894d394751a47155000418b85411c52d38238b165c0747c67484574d80f3c0014d4f53b48b4e8314f595114f4260d54fd07274f32888327d363bc63284c52911b1d8212a5351e50626d5729d580011c4e08e1d11565868234f2244f14d00f120474dca911c9f00138238444f59533c8431d2663481,
0x12e15052d11668d5274f3264f42888311195285124f0314ecf54d00f4dc67478074fc3c484573c0013b41c27d0826d570011c4e08e3b8756641a1f4c31fc6c4a8110a8040a46e4a42409c273d0100680e3dc7907cb506008054645302253cba074bf000f2540161e92c2cd9857cd55786d5ed232b48031c8524c722d06f28510,
0x10d0b8520c0678161944419cbc4a8111802018cc14a4d017490428091e99b4b4af43c2b0005e3c950430162c0316747d448511d821455961e4911d5992d0063bc552cc760011c4e08e2c1100bd9c660b20192d2bcb51f8003c950058b01e83166d5f3555e1b57b48cad200c720cf021493538221c8b4535201bca11c55400106,
0x10812d148612f0660586513d0c025290c10b0c800178f25410e188162c02d67c7d1d821448511e47c455963c0011d5993bc1b478074847b4380942c323b45b0b0020c59d0bd9c4459a2c59723c9a5081205d7a434ec514c64e43a528032f8150d80551c954743e2f42e0cc494599417c4154582504183cc133240c0003b418e1,
0x14410d688020c59b0b59f0bc751ec9017020184bc198161944f0005e3c950438620590d2c1a12f066058600806513c5d2410c6747a66c300082d67c2f670b165c175e91166800179063c8b85410e1894b4e08e471a0040f51b8f71e428010180202709c150781a0381f2142b1b0b40187e068b36607d30c1d2287b2412a0445c,
0x146c5e43c94424b20941f3019e545825247a2e46f0d4a214814504183cc133240c1440b08c0d17c410003b41854385a401437318332e5440493403d43269373988e68000179063c9400d0b85410e1894b4713868c211e5061dc63450513b80144cd93c439538220c002534e51d4690b4372c1a10bc750005e3c950438623b016,
0x11892c1eda84bcaf4c0ab4b8de2c008468dd4a00b528ad564db554000305969c514553544c7d2a11b1d821295361d50829d58001101e09f6991a0254902d27309110408c31d4804d013155a0000e030fd6940a4642645c49478070c805484600dc3a4e1a34749942809435a24459a05d7a5280351cd83b42f18c194107308000,
0x11c42b1b015290273449b55cc556800329503cd380388c4a8741fdab230133341149ccc05c0a468c9368094b4562345969c003280e1680c6a8314ecf54fcb64d00f120474dce611c701156723868245023f0423e4d33eca3309110408c31cd404d153155a001380388c4f00d6a4161944419cbc4a811180204a4d0174900005e,
0x11f85a6b890170201e81a1856c0005e1f85a1f1ad0687d2807b6a0280112d1dc2b19800178261887e07dac11c494c84559c9c35491408994c4fc1089e20cf934cfb28ca14484727cc2444102313c6a4c7350134540c6a8a34a47808477300b2018b13954c0894f32416020b5214192d41e0381b0901d21928044280112d1885b,
0x16c8020b45b0bc763b0012c9af3c47c00150440303b8796c4dc008ff3e04201cdb3ecb112047114f411c70260d523996274f3450512888344c7d284c51d82127da60155126d57001104e11c1d0fc1e1b00894f3654d39512144b001915418b524400541102c8796bc17324da334961588d0a804165210a4a01f1ad0005e32826,
0x1540200b0b247c5a3287e3cdb602017324192d54e0881e0394d3941b0b0b0018b51f8300082f2481d228005402c2c8144adb500d4b2ed494591a029061cd170b9053e80046108518bd6d14c558fc39058554fb38d4b54d56000e014db36b85b26c7f6ac0c6948d3c8fc6c13403c2734400178ca540f344136470781d12a03938,
0x1381b7170d6150b8100d9438bb2f44226054050413a4d533851435061cd466d1053e8bc054c12510e0250b30462058671492c0452b6d4536cc3f48c4a309091344f4889627093130bf3a09539d5840c22001293415d12c250fc7a0683c1287d21c652943b1045e6b8e104cb753427344152910d115190984d54d5b5743954800,
0x148cee494f92d840058082ecac064793d8103d46e0a00449d1c09cc41b0a81e81a1a4e02e45c1acf71f4874b8f835854178204ccdf3650e17450184be10898188160f04a0fd23194a60ec0d128c20880013d22094ae4c55c0e55213553000201f8f2198140a840350976e14f550fc3885855cfd3954e1501414db354d5600050,
0x12fce8194a60010c198bc08dbb014331243528916028520511b2ec55220000d9181414b6e9851a8a82e47f1a5843d01049c783dc790600805c6b0700e06c27099ae17c410e84a1b5830f44b10cde57103138c25644c12cdd2489c25db807c7719c52104e9254fe0e55256d5d13553000202005a3287e3c92d0502a41cd46e481,
0x1130bc6ec9539d5840c220015d12c250fc3c1283b1045e6b82709c1a0381d1ac16020196f0bb2f454050d7200531e94800d0d115190981f1dc671495b57439548000808047c5a3287e3c92d05050529466f4a81b4ef1ad8536054354b72d8402e47f1a5843d01049c783dc79000803c8d62e8196f00943c9442cc13001518816,
0x106c27000ca3c81e050e009dc01fcb8634f4041271e0f71e418020171ac1c0381b09c266b85f1043a1283d6f897135081cd076e505360d5339466f54b6e82b258cc05cc9030e06dd190981f1dc3954800080800d91f168ca1f8f24b414141bf270931309539d5840c220015d12c250fd5b57400080960f5be13496271086d093,
0x105ccd410e4160e3424f4040f72b0ba10147434e102cb74910d1151909839548000811f168ca1f8f2198b8145c26d0bc6ed0913422000966f8250fc3c1283b1045e6b82770147434e102c506fd0d115190981f1dc671483954800080800d91f168ca1f8f24b414704103d5093dc7938858060083950405c6b330170700e3245f,
0x133c8431c833c0292194e0881c0394d191231b41b07814704671481f1dd1909800540202003647c5a3287e3c92d714dd128c22489c13cde254fe109834198d354ce1355300080498b81b49651dc40805d140612f8620583c128652983b03439548001985e08dc36d0bc6ed0913422000966f8250fc3c1283b1045e6b82717cc8,
0x11501435c8014c7a5200352dba145c24642600150080b22003647c5a3287e3c81a199462e1c733d266108431c682a0834746b460002006c495c6100b72dcbb2f4d415054050d7200531e94800d47710972b8240002370c5f21c7c0687b310260102b258cc05cc90314b6e8e06dc51708d93bc6c2a0b94286b461242046961127,
0x11a584354ce000802e09651d267288149ccf48c6d210c70500820cf005cc953822535c8064793d8104950a3d47f001502c8803c81a2e5c90381f2141d1acb401816020b139415190002c81a0614d7200e07c850746b2d006058082c4e5054645302253cf0208c7214cf49881495c61b4ef3605448cee354b72d840065bc2ecbd,
0x10687b3401b0910d1151909800540202c8800d91f168ca1f8f24a5ce040f5424f72b0e2160ba100e102cb7490003c8e42e0517340943c4342c4e199c32f015088003045e2fc97094ae4680a4198d259ca45c954344546426000202011f178b849947730f053822208c7535c8214cf06478001502c8800692772ca81b5c41ad85,
0x16d47d30c2f2481d2292a045297392d714f36d90d1151909800540200b0b23b8800d91f168ca1f9cf3bc6c2a0d81506b614d52dcb6100d7200bb2f54800c540514b6e851734532883401433125160291b178c0054bd138bf3a10a024220010f10c251d06671d47730696112772cb9724e5410cc05cc9368562345f21c594847c,
0x14380942c4e2f0153045e194a52fc974680a179cc4198d45c954344546426000200b08047d2c498b851dd02014800cd6151472554b6e8d52dd1602851734b61011b178e5348bb2b0c0054f6040bf3a0f51b822644d93bc28010bd138633046c7182b1990a025242041e0392772cb9724273110f0ad231b41b0787a0683000814,
0x12c8800d91f3282a4b01a750c95382205808535c8064b50780e074860a00409cd1054a4001502c82a068f374c040a46e09c5f3d010320173dcd233504391cd000ca0a8b8144f2748ef1b0a8360541ad85354b72d8402ecbd1501435c8014c7a5200352dba00036461261a0b851850744114a4894ac92188160b80219c430c42b,
0x12e5c949dcb464263cc13381b7001500802c2c8800d91f1407a069d8758cb2a8102305b26c1345400540200b0b23b8800383647c0d75dd54b4620ac6c1f9cf000200b0b23b8800d91f5405a329d60452b6d529090150781a750000802c2c8800d91f329500a92c755d151dd0145d22e5c93cdd31a58449dcb46426001500802c,
0x1035d747807484600dc3a36d55001500802c470b23b880240f80393976dd151dcc1a58446426000202003647c502e05e499da7454773069611271e018020b91fc170e05f21cf40407c068f71a87f1b02a0102709c150781a76119098f304ce06dc00540200b0b22003647c500a07a7641a1fc621f4874b1d0179cc519d11a584,
0x135c80330172ecbd520033240c1501452dba381b7001500b0b22005a3283614918439462e0507701e05008069cb06478499da17c292e47f05c38370b03d01037c283dc6a1688d0a80415cd609cc41e9d90a436328173cc133240c381b71452b0c8050d43350812504ca5148e334cd230680488c23cb1044a33e842165a73f5a5,
0x14b12a77c75431bb0b80219c520c4af0002c2f0234b5de1d50c6ec2e00867148311f92c044b40192b6d529090b10b015078005402c2c8bc08c1b774c1428091881643475194a50b802179ad1fc6219c520c47e1f4a04b0112d0060a0044adb54a4242c42c09c270541e069cb49881495c61b4ef3605448cee354b70ac962d840,
0x1084750709f6993b22c715509b55c055440054078440ed038362e1e217cc805c266b8cd2587f1b000168ca1782b785d20ac663cca40780e051b50748a4a9df4b5de06ddd088000943f0f04a1f4870ec410e552001500802c1d0b203938230ca2f0b81445f781d23cdab0ac6c1f81a1ecd04a011001501d00e4e08c328b81447c,
0x16d52a6c815290f27482b7845f780507708d3c85b26ccb2a81023013404532890f1ecbd0b947255160291b1752001d1f75c0c694fc6c1190ec34014332e53403d3976cf9370023fc0736c913c44811c453d0983549d3cc4727c811206e2d07316914145131f4ef18cb33011d1582d16c210bd372a53c0c53f41ca220ca131476,
0x1070715509b55c055440054078440ed038b9179e46d52a6c815291372a4cb2a81023013404fc6c13976cf9370023fc0736c913c44811c453d0983549d3cc4727d3c0c53f41ca220ca13149f6993b22c811206e2d07316914145131f4ef18cb3300760842d16c210bd1d15875070715509b55c055440054078440ed0385e3cde3,
0x11d41c0e5521c55426d5701551001501e1103b40e0d9e51892c0447e6b92b6d5290902709c150781a724f378c5b26c0c694cb2a81023013404fc6c13976cf9370023fc0736c913c44811c453d0983549d3cc4727d3c0c53f41ca220ca13149f6993b22c811206e2d07316914145131f4ef18cb3300760842d16c210bd1d15875,
0x10a9d3054a43c9c94b5de06ddd088000943f0f04a1f4870ec41179e42e1e22f42e4580a46c5d480074643b47dd70d0050ccb94d00f4dca9031a53f1b04e5db3e4dc008ff01cdb244f112047114f4260d5274f311c9f4f0314fd0728883284c527da64ec8b204481b8b41cc5a4505144c7d3bc632ccc01d8210b45b0842f47456,
0x12510e024c06210d1d5186d10b1382e008bc778312bc2d16d1d15822000250fd09134966f8210bc003b5460f52d79c094347542c4e0b8022f1de0c4af4b01143c7b4a4d0480071e81a47db61fdab4adb5054a41f487088000943f0f04a0ec410e552001500802c1d11c2c80e4e08c168ca17cf3798d01e81a4a0111fc6c4adb5,
0x127d3c0c53f41ca220ca131476084750709f6993b22c055449b55c715500054078440ed039ea1982a7481e038b97241b078146d41d2292a7a12d79cf37983c1287d21c3b104210bc2d16c750711d159474343954800540ed2c880039382305a3285117de90901a72528044b877c00540742c88003938230ca1447c3c92c4a9e8,
0x10781a724b87485b2782b258cc05c005402c2c88032051178f2329eb748b9790f378c2b7845f7a4506dce1061400494531836794cb2a85b26c10231432680c694134048d3c88e658fc6c13403d3976c210bc2d16d1d158b3300ef18d372a4811206e2d07316914145131f4913c4f9370023fc0736c4811c453d0983549d3cc47,
0x116c9e0ac963301732ca74643b388580d005394cb0dcc65101250dec3840b0cd2b0e552001500802c470b23b93d1108032140145ee0452d189290907e6b92b6d41a74c2734415290f27ac2b2585b278cc05c005402c2c880320513285e7b43a4e1950d80523c9a0d4330013d1103250dec1892c0447e6b92b6d5290902709c15,
0x1540200b11c2c8ee4d8801403617cca7c49a5081223996514c64e43a0007447115500377c0954580a519d14643b0d0050ccb94d00f4e46046c5d4800747dd62e5c93cc13381b71a58449dcb001500802c470b23b93620050168ca068367bdc92e1cd3cdd306ddd088000943f2f42e0f04a4580a0ec4146c5d179ed4800747dd6,
0x17252772c332e41b09d3403c26011391811b1742b1b12001c7e0691f7647b3585623459330290d8ca7c45b0a0de2c0dd0a47d21cf304ce06dcdb55400540200b11c2c8ee4d8801403617df21d42e0090c024311f90b138b40190f1ecbc774b10b12001c1a7bd1f7585b0a0de2c0dd0a422000250fc3c1283b10439548db55400,
0x10b11c2c936200500d85e0a1f5040f71a8f50e02a010160202709c150781a7cc196f0d72014800d47254bb2f5160294b6e854051190ec5328834014332e53403d391811b174f304ce06dc00540b24d880140360a1217d1d11a5842e5c949dcb3cc13381b7001502c8801403646146069f32551602946745190ec6961034014b9,
0x10a1f517df20ddf0145ee504ea32453039ea204484dca9114f41b8b44f031260d51cc5a4fd07274f3450512888344c7d3bc632ccc0284c51d8214ec8b474561d41c0b45b0842f27da61c55426d57001501e1103b5f6078140201a72c191e126768b91fc170e0f4040f71a82a010273107a7651e01d217d0f304ce06dc0054020,
0x108800484570c4390942d3c0013b5f63cc1350418381b7001501e1101402c2c880470203b9f97685f7c93719c00540500b0b22011c080ee47d262e0367e1f20dc8f179c34680a19c5245c2e4b0112f1dd4a424001501402c2c880470203b8234a9184d81b7ddb54a8114a4240541e4b462069ef1f9ad16c9e3301732c361f4a0,
0x13045e2fc974680a4198d45c95519f32e5c949dcb3cc13381b700150140b2200bc46036069fc269420488e66545319390e800500ee470750ddfb018b11a4b51f874084300087718c2f154001e02c2c8ef7e9b03f5021d5992406823c9a234f2508124d00f514c64e43a0d9f82e5c949dcb06df74dc67464264ac92478070b802,
0x1001501e1101402c2c880472001e1267f418020b91fc170e0f4040f71a82a010297f85f294640587f188671492c045290902709c150781a7f0c9030f304ce06dc00540502c92a200622f1180d9ff2405c0807a068615f47d280003207e178297f8153045e2fc974680a4198d45c95519d11a58400050200bc460362e1267f415,
0x104509134de2c129224966f8dd0a47d21c620583c1285e70c652983b03422001053e821094bc054bf208b91bd18028520511b23c550a8c9030f304ce06dcdb5543954800140244a88045866300378045144c7d455f01d8211d5fb0d9ff464262f42518c1947807081f950418381b7484574ac920b8020c4393c0013bdfa3b5f6,
0x1069494587f1881f1dd061cc5b0a12c04509134de2c129224966f8dd0a47d21d053e8620583c1285e70cbc6ec652983b03422000c9030f304ce06dcdb5543954800140244312a20066082022dcb6100d46e4bb2b015078f60401a038f51b81d218280102b258cc05ccb3305823457358273107a0687f1881f1dd061cc5b0a12c,
0x13206f12071550005411020604209187fcbe054bd094630642080837804c12506710d0e025170f90b2651c800250b50d1d52b2482e008310e4f0004ef7e8ed7d80054078440500b0b22020305055220531bd4a00cb810147338b72dcd46e4bb2b015078f60401a038f51b81d218280102b258cc05ccb3305823457358273107a,
0x14886b3dc962706d5ecd6150953f8413a5233b8d52dd065e8b610016020bb2b0191e4d92e1315704d54c003c814210922e14b3de0606cee7ed1e01d1d0f9160291b23c367fd19208be055211ecc12510e0250d13c64058671492c04541060e06dc63064bd0940054080140b2429281d4214aa0514513365151694e088722d14d,
0x1469498289c254fe25d2241873138c24151912d2313553000924203f824a81a4e01acf74b8f8358544ccdf3650e4c55c000d41b0438208d164cc15cd616c28328171e81a378b0334961fc6c374290a804179a20a46e05c383240c3cc1336d5500150440ec384621f0264390d3d60737c42261323e03f48d2f3804a308682a04f,
0x12b03f82400140923dc14421482120c100b73b8b9171225ecd61506c820d943842260413a5061cd05360d5338002e9080f88451e0b11c471c0492d84559c8e1a13e0c53d1c8913b53b3d48d3c8ee005440493403d39180f115d430cd371952001c340151d0f833124370a91602854051190d0531e941060e06dc003b0503e11e,
0x10fe092ecac494f9058080647900050248f7051484220e260413a443439061ccd815105360d53394600d4b22054050d7170531bcb8100b73b9222052733c84831498283f8251b179092c8c00551f114bf3b0930f4bd094bb2b1253e416020191e4003b050084f73e0144360d1bc52050b8818552214a00d4782cf304ce06dcbb,
0x12d485538220780e5346406c1e20604001501e1101401c056102554600d165b94b164c12c908839498291b1752001d1f06c2308cee004f10e4300091d2642d0c90a0250d83463064930f4003b050084f74382e3e01483c98104e910d0e4187336054414d8354ce5180352c881501435c5c14c6f2e0402dcee4888149ccf2120c,
0x1088781d1143b214120807f06e2d151184731687155000141180d8bc2c81a4561359c913b444595440489e20d430cca35cc34618c903141060a1315131f53f0f0f0004ef18c7608400384c0458221e0743b0f84521201433124370a91602854051190d0531e9488391b179092c800140923dc34050c1844372c0060b2032ccba,
0x1088503d4800d918864114acc34b4771f01a0780e1ecc406c270001c4a07e09e181e1267f418020b91fc170e0001408005036460bc3d6171112a7fc6405800141180d950200bc2c86618a16049453b5430cc901a0340148d3c8332e40050036239358548e510120496450c333e2120d1863240c5041844c7d1d821000e130116,
0x11f92819062874c720cf021493538221c8b4535201bca11c55400080541118719f2c43700016540621790e3c82d86ca81b5831ad853552c0f89810cde138c212cdd2489c254fe104e94199e3041f25cae0d43b52434135530003b384b84986846425868ae09000259ca08425519d12f2172e47f1a58449c780600805c3800014,
0x1598632242d0c1288607b3101b09c26010297f8671d0f10b4230345f1043a1283d0fc210950b138c9030f304d41060e06dc395480020116300252f4500d82a0707e87ca81acf71b583358543552c0f89810cde138c212cdd2489c254fe104e94198b364b81355300068258c04594b8781a1f4c31eda84a8114b452198160005e,
0x104cc903125428f51fc531bce06dcb872851434671d0972b8230345f1043a1283d0fd0b13839548002011630126094bd51e2020c9f594a15a53f2d84811c471c08e8553403d395d44559cf9590913b41323944049430cca35cc3460515185507613719cb31d91e01c2e009211ec310ad0e0251d158750710d13cec00464058ef,
0x11122120c9f594a15a53f2d84811c471c08e8553403d395d44559cf9590913b41323944049430cd37194a35cc3460515184751a550724b0018b5214ef154b31d81e0382e0081b090310ad280450e0252b1110d13c2d64064058631405c0812d188613847e87c1d1ac160202b1a8191e4151b4370a8f6041222045405141060f3,
0x12fc97104e94199a424595280351c952f42e2e46f5247a00053108225411145e261fcf4040b8100f7348b7490e4160506dc003c8e22e8e0895673e564244ed04c8e000c811545890114a4d04b4771e81a0780e1f4a0074860012a0687e0a6237d8796c51187000200303b8ed5422220c9f594a15a53f2d84811c003b874118a2,
0x141e2724c4c561035744b0f04a254e70ec0d10e0856d5d0e552001481b0d408e290ad0e5b8300091f06c2f154ee004f11f078850c12c9081cd053614600d4b57d0789ced0bc930f463064200004382000385484506c35074458240b0228a04d422092589c0f898254fe104e9000422490789c000843d0941f24a09300150f898,
0x1000e114c28205508b18c0e84a3041f0f43f0922a0d4a20e552000e114c282055045a2b361041cd4600d092c94b57cc06250789cb10dc930f42c8a0200003528915168722d06f12043820238a4d5579232b4b91bc6d390d2430cf35d491e8752cd10810d156c71550003845320550458248a8d841073518034244d52d5f2589c,
0x13cc1336d55000e118816540b00b82817e2f05ccb330cd258582342a010573582731000320281687b8b8000941f0843d3001524a272fc9708e2910e084195f3555e1b4e43490c48cad33cd72e46f2f42e5280351c955247a3455b0005345c818b62645a2b4420410e0808e293555e48cad2e46f1b4e43490c33cd75247a3455b,
0x10a46e3d0103dcac2e8402dcb7350540bd9c35cf62c597100984459a5457c05d7a0fe0941e2724c3d18c193cc134e43a364b84245923c9a50812514c650418000e12e11c0dd4b108218c0850780e0748a06c274a811098044a4302d0060ac6c0b0022cd981f81a0c59b1ee2e16c284b452378b019816374291f487194a53240c,
0x1086301440b3240c3cc132e46f4743e4e43a424595280351c955247a23c9a50812514c60d8050cc490d4a250418096312f42e154fd558fc554fb36d5556d5d0e55254d56000e114d1710a3225d06690be0543a128c107c3d0fc3954800384542f0258c47d448511d821455f01e5b11d5fb3bc1b478074847b0c42b439a017e2f,
0x16c54c088780854f364771f512145157c0757ec5102cc9030f304d41060db5540038548470374209205950440b0180ee8cc28378b016a2e374290a46e178203d010174903de0e1e99b054640c1b1530221e02153cd91dc7d448512c5974459a5457c05d7a41e2724c4c56103455f05744b184be1d5fb0f04a3bc230ec0d08800,
0x13ba330bd9c184be2c5970f04a4459a5457c0eda405d7a1440b3cc132e46f4743e4e43a424595280351c955247a23c9a50812514c60d8050cc490d4a250418096312f42e154fd558fc554fb24cdd128c213cde10a320e5521355354d56000e114d1741a340a0de2c05a8b8dd0a4291b85e080f40405d240f78387a66c1519030,
0x10b6378152b229290c10b0c8746581c8402c80d14144796bd13364b32e94e0894d19111870001411c4e08e20021540158d8ba2c9af538221e210534640520e3d8103d46e074861440b3cc13000e15210824950440298d4ba2c9af538221e210534640520e3d8103d46e074860a22f179a343c7b18c19480070800047c1b08c23,
0x1820d55786d5ec002e043211228ea031e5af2ce380b63707cb50600805c383d0103de0e056360a6354461c1440b3cc1318c19000e15211c4e108238802490e085508e5a817e2f1e99b4b4af2c42c0c0020680e0bc76074bf3cc13000e1189500a0160782c2ce388bc2f6705e86cb10dcf304c003851c4e08e43862541100a016,
0x113cde10a32096312062d23c9a5081242459514c64e43a528030d80551c954743e2f42e0cc491440b3cc13504180d4a25247a154fd558fc554fb0e5521355354d56000e114d178f0383d010058083de0e0546d48a3a214460641d1440b3cc132e46f424595280351c955247a24cdd128c213cde10a3213553000e114d175463b,
0x1548003845354108248680581e49910470200de3e0381d2fc1b0b0b26bcb08cc787d8612f8ec0043c128ef08c3b034395480038548541082481607910470373c0238f4383d01005a333de0e2c4e5054645302253cd944851455f0184be1d5fb0f04a3bc230ec0d08800086394461c5463b43c94300152fc9741a3424cdd128c2,
0x10043c128ef08c3b03422000258fd180291b174f115d2001d1f19d3603d35854378f8c9030f304d41060b91bd178f111870818b0db554395480038453541082486805828079264708e4e0209004a0ee1a0f43f0e552000e12e068499190963f1283b8683d0fc24000238f4f115d2001d1f099180291b23cb91bd491e9178f039,
0x12f815190163049419c430963143a392f42518c1908240154fd558fc554fb45e3c1a4e04b8f84ccdf2062c0a46e07cb549c780600805c383d0103de0e24cdd128c213cde5247a425141440b3cc13135534c55c54d56000e114d50050434708e4e2412c0dd0a4df0a05e0805a8b85d2407a660b26bd2d2bc787d830888612f8ec,
0x14c55c000e114d5005043472430102b1b02709c7e0681a0387b8b81d2285b0a12a808de2c06710cdd0a47d21d0e0245e768258810b13821094c117946744bc85d1a029190990d1151e01d21180370e85102cc9030b91bd178f0291b81f2d5271e018020170e0db5540038453050683d4804713990a190de01464824ac4408ca6,
0x1385503d41e440ec428239140e0748a06c274a811098044b4620ac6c1f81a1ee2e16c28378b0374291f4874a489179c318816194a636d55000c80a01e08c66910050dcc60ccb9510124d00f50c9a4dce623a414e642504180d4a21a4e04b8f84ccdf2062c0a46e3d0103de0e24cdd128c213cde5247a425141440b3cc1313553,
0x10250f250c0054bd09463064200011f098bf208258fc5102cf304d1187000384b854068058282001e498ec42822466462c0df0a0dd0a45a8b85e0807a0685d1407f1b06281c2a0102709c1a0387d30c1d2292a045290c02c0082f1d50c0252d1490f10c66910310e4612f8f00043c128ef08c3b034c9030291b8db5543954800,
0x114d50050f508a4923c368651a0280014116050f5200224624823c368651a02919918239150b264ed1591c90d11871271e01f2d4818b018020291b8170e0f4040f783869380933752e3e04a3093337d094504f3785102cf304cb91bd491e9178f1315704d54c00384535401410e4780c796bcb38e02d0dcb08bc5e6882f5e50c,
0x10f04a254e70ec0d08a491a5844461c49c7807cb52062c060080a46e05c380d4a256d5d0e552000e114d50050f592e031e5af2ce3818cc10b4321440b4461c000e1540160a0800790b92a031e5af2ce380b43242a463b42f18c19080000963f462481440b2e46f45e3c07cb54461c1a58449c780600805c382062c0a46e000e1,
0x12d8402ecac2e46f494f905808064793d8103d64b3cc13000e114d500501b938624b0111f9fe4ac4417ca5000c84a0291964d110640592a044631412d1885c0807e7f85f1043a128671d03d0fc615f43954800321280a4259300f4dce64d4b923a400c8054e6420de3e474560842f3b24542e4a4244d2589c24c4c561035744b,
0x105ccb0d8c90300038454050f70882e0a4659420f3b42f0800043c430947400050050f70882e3e06793d934796e4b45243c43198161964d518033061152e0641e2724c3d18c19080000964c3e56404ccd3301732c360a0044a42409c271440b3240c0d4a245e3c0ac6a0746b08e291b58310e47354b75247a214cf4988148cee,
0x14a4300b18e17c410e84a3041f0f43f3240c504180d4a245e3c2d4854b4770780e0e552000e114c1c0881a0b8760a0270965293024001292242106462058659406793cf959013334cc05ccb0d85102cc90300038454050f70882e0a65183ced0bc20000258c4bd1390a0250f0ac300082d0c1289350d13c5102cf959013334cc,
0x15b8ee0050f0acf10e4300082d640c1844ed0bc930f46306420000259482601029944773002f1d92d1dcb27201e0381b938238a46d60d4c088d52dd4f3241d1acb610016020bb2b02b1a8191e4f6040f592c4391c5102cf304c35288b91bd491e8553f5563f1553ed178f15355800384535401494c20184e1174501fa1818990,
0x1135530004e12a5712839548000f03a958ff015510000600a5523d1a0283685919918671481f2152c044b40192b22829219290c10b0c8b10dc1c8402c80c69610796bd2772d11870818a8258c4ed0bcbd094630645102cb91bc553f5563f1553ed178f01b07817324b32e94e0894d1901494d535580038453540220865406d1e,
0x1086543240c0d4a2154fd55a5e554fb45e3c06c1e48c6d2ccba538225346405253000e114d5008a61205257192772c005401a488b21b0809810356d5d0015c5625f3f1535580055954978f84c55c001324ba5d2c0db55400378dc9710c3455b000d233a5b444c556800318c2968d526d570009c262592d071550001c86e960c2,
0x15382253464052531440b3240c45e3c000e114d509880a46c8f465880d805474840ccb94d00f4e5754344f3e5644dd6f1901604ccd28d7318c89330174545a0b4374a24c32c361d4b31ca582c1890a22c442041bc48202601b5833552c0f89810cde13a5712cdd2489c254fe104e9419a40ea563041f25cae19c740f43f09000,
0x1000e114cb109014994103d4383de0e058080546d48a634244d2589c24c4c5625f5744b0f256254e70ec0d1440b3cc132e46f5247a0641d2144654262000e114c23992293555e1b57b000b85208408d2298e4419c5207c854b0112d0064ac8a0a4864a4302c437072100b2031e5af4461c2062a0943f0f2560ec0d08a612ccba,
0x107c3d0fc249981b0b0c9030f304d4106035289178f15098800384532c6678a0d55786d5ed231b414994b91bd491e9178f0851191518550988239902d0dc751a400384532c42499a281b583354b710d142d8404220e2ecac3d8103d438058081440b3cc132e46f5247a45e3c0641d45461542620b4371d46924c3d0800008e64,
0x12f815001160882e188bc3b12c3026a010299442b1a8f6040f50e0160202709c15078f304c553f556979553ec19074239902f1d8b2018b199cb50d550988003845306e691a8f60402a010f50e02993016021290902709c150781a6043a958c107c3d0fcc9030f304d4106035289178f019075509880038453096686043a958c1,
0x106420000259a02f1d81d2fcb2018b199c23990b50d48511950989178f1491e8b91bcf304c00384539b0103d4383de11058081440b3cc130d4a20641d24c3d3026a4b4770780e06e69074bf3b42f2f42518c1908000096680bc762c8062c6672d4355426208e6445e3c000e114c149ac1b479603b80143c2b3c4390c0020b590,
0x1248210ba6e8bc5e67cb10dc2c80c298d4796bcb32e8173e511284811214e089242046e961511192733c7324c8482d4600cf304cbb2f54b22054050539b05102d231b54d1910f2503f825092c80038415304921882e5226d3614600d041cd4b5f10789c438e9231b4149ad092c8c09a92d1dc1e0381b9a4ed0bcbd094930f463,
0x10ba6e3b42f2f4253240c504180dc2a1501414e6c1440b06c1e5346443c9446c5e000e1054c1248219c0832856928d73000ee4f914278749bc020b4320c439428093c001434453bc1b47a0a3e56404c8e5101250c330d0050cc494580a464345226d3240c504180dc2a1501414e6c1440b43c9446c5e18c193b42f000e1054c1,
0x189144049430cd3719434014331251584d16028c903141060370a854050539b05102c1b0794d1900038415468ee2c8bc462720894f365510d512144b4019112ccb11a400530b2450759c42253cd954435448512d006444b32c4691d26f27d65116245101250c330d0050cc49456134580a4fc3c464263c001479793bc552cc76,
0x12f83c9583b03422000219c02507c2f9cc003841530492522747d8796bd112846e961511187324c8482d4600cec5e5490d11f099189c8bd1390a0250d1d4b31d8bb2f54b22054050539b05102d0f2511b1783f825092c8ef08c22000219c02507c0038415304920be739bc9f61d3f2753803d358548f1c046884a35cc759c445,
0x1424b246c5e000e1054c124a760c90a0242c0090d114310e51e828f00050f2511b17800140c13b82e524f83b2751887e0692c0447b8b92b2285b0a01c840298d4796bcde970b32e911284dd0a47d21d4e0886e9605e081511187324d292245d1408482c629b54600cc9030bb2f54b22054050539b05102d4d1903f825092c861,
0x10f44b0ec0d5725f088005644c0843d24a760941f000e1054c19dc9d4e00f4f8314d6154f49f23c7011a2128d734ec8b1d41c3b2753e5641162404c8e45461510125402250c334dc6553cba0d0052ca720cc492f4fa4580a410734643441d16522740be733bc2308800086703240c504180dc2a1501414e6c1440b534640941f,
0x11d1184d8622f0f89ea2111c701162423a15510124d00f50c334e56d0d18128d29540221e02153cba1dcc03240c3cc13504180dc2a1501414e6c1440b06c1e534643067708c0d000e10543b458ee0b0744d8623e0b39e64c4a4890a1611896e0900008c0d0ea560f44b5725f5644c0843d43c2b000c8068c024d160c51e9e256,
0x14344547a7843c2b2d47e0c0021d41c0b45b3b0013240c504180dc2a1501414e6c1440b06c1e306773c42d0900008c0d0ea560f44b5725f5644c0843d000e1054930b9163ba7b891440484488543268471c08e8553403ca35cd395d51584cb39e4c903141060370a854050539b05102c1b078c19dc2303400384150ed163b82c,
0x11dc633ba7b1b58345c95354ce3240c06c1e3067710cde13a5712cdd17c410900008c0d0ea560f44b5725f5644c0843d000e1054930b9479f604444b3202601d021544351e4912d00606c1e48c6d000151b0762c0b29f0c02ca131d98e4517f0d4330a43650812328175148e334cd049643e27a2f44e18cc1428094dc6746426,
0x15644c0843d464345200352c881501414e6c1440b000e1054935182d9fc501702018816184e1194441fa184a811098044b4770ac660780e17c4119c740900008c0d0ea560f44b5725f5644c0843d0001a24d280a01c9f820184e1174501fa1818990098044b4770ac660780e074bf2ca7c0a64c4a4302c4370b0020c67847c1b,
0x14f8311162423a154ecf5510124d00f50c334dc650d0054e4600cc4948007459664f47247c1b3240c504180dc2a1501414e6c1440b06c1e30677000e10543b0b028470efa00d733a5b201f334ce4544351b27c2d0062ccbf0727e1dc630a64c3b8014a4303b45b2c4373240c0dc2a06c1e3c42d0900008c0d0ea560f44b5725f,
0x119434014331253b22d169ecec004efa00a35cd1584d1d264bd1390a0250d13c6405863225280452b22829218c903141060370a81b078671d0f10b424000230343a9583d12d5c97d59130210f5190d14800d4b22054050539b05102d0f0ad2d2bc751a4b0018b51f8300082d9fd479f4003841524c2e2c81da0447124b611c70,
0x128d733be8045613474992f44e428094344f1901618c894a27e3240c504180dc2a06c1e19c743c42d0900008c0d0ea560f44b5725f5644c0843d464345200352c881501414e6c1440b43c2b1d4692c0062d47e0c0020b67f51e7d07681000e1054930b8b20a2822753803d3e0c5358553d27c8f1c0468844589144049430cd37,
0x184cbd1390a0250d13c64058632252893028a08c9030671d024000230343a9583d12d5c97d59130210f50f0ad190d14800d4b220370a854050539b01b0785102c751a4b0018b51f8300082d9fd479f4003841524c2e2c8eea0c9d4e00f4f8314d6154f49f23c7011a21116245101250c334dc650d0050cc494ec8b45a7b3b001,
0x10581333463224cc05d28930cb0d828a08c903141060370a81b078c19dc671d024000230343a9583d12d5c97d59130210f54800d4b22054050539b05102d0f0ac300082d9fd479f4003841524c2e2ca842753803d3e0c5358553d27c8f1c0468844589144049430cd3719434014331253b22d169ecec00541060f10b4a35cd15,
0x18908e8553b3d5440493403d39181430cd371952001c340151d0f833125169e13d1c91f06cc903141060370a854050539b05102c1b078c19dc003841524c313be8511c471c0492d8458908e8553e0c5440493403d3b22d430cd37194ec82834015391811b174331252001d169e13d1c91f06ceea0d1d2650a0250d13cf959064,
0x12c8ee1d13a46117a1c9d4e00f4f8314d6154f49f23c7011a21116245101250c334dc650d00528d730cc494ec8b1d41c45a7b3b0013be85454615402253cba2ca840c0020b67f51e7d3240c504180dc2a1501414e6c1440b534643c42d0900008c0d0ea560f44b5725f5644c0843d000e1054930ba8611c492d8471c13e0c445,
0x1050539b05102c1b078c19dc003841524e8a2753803d3e0c5358553d27c8f1c141060370a854050539b05102c003853a4d847a24a1441f61ba58544611e5061cc5a000ed456882753803d3e0c5358553d27c8f1c0468844589144048a35cd430cd371951584c34014bd0b833124c903141060370a854050539b05102c003841a,
0x111e893240c504180dc2a1501414e6c1440b4ec8b28d73456881d41c000e13b8ed4da8b2ad3803c901a1358548f26942049458908d4144488447a24a35cd15a213719d1e01d211751a02917a1d196213b22d1d15875070ec0050d1d4ef154b31d82ea18f10b424000230343a9583d12d5c97d59130210f4c903141060370a854,
0x1480070c80547c670d4654da8b45688474561d41c0b45b0842f0dc2a52c881501414e6c1440b48c6d5346430677000e1054ee3b68d93129224285f8620583a958671d03d0fcc9031410601b078c19dd1712432014370a854050539b05102c00384150b0744503419025a30ab4e00f240684d61523c9a50812516242350511221,
0x120448538221ba58544611cc5a4526f27d1042c994e831470074f4a947c673240c3cc130dc2a1501414e6c1440b06c1e534640942d484574fc3c2ccc01d8211e47c3c0013b68d000e1054ee1d137a385144cd94461c53822204d75444633a5b2117b34ce41b229088000968c354ce1944f5180343188524344600a46c5d45c49,
0x142c322c4374ac8a0a4860b203072102e5c91a58449dcb05cc9444a120448538221ba58544611cc5a3240c3cc130dc2a1501414e6c1440b06c1e534640942d1e47c3c0013b68d000e1054ee2c915a3e132f425466460800008e4419c5207c854b0112d0064a4302c4374ac8a0a4860b203072102e5c91a58449dcb05cc9444a1,
0x12f0152589c2fce8254e7000ba300922111808e9220ca1448a33cd3c0c49c9653b45c993d0004f89e11691269420488e855458913403c445953961c9e9bd15a3d37a38b330076084c903141060370a854050539b05102c791f13f0f0f0004eda3400384153b874a42132f425466460800008e4419c5207c854b0112d0064a430,
0x1a54ce352295180352434462920880008693194444a8111b57b4a43042c32214464b4770b002542100780e0bc76074bf2ecbd52c881501414e6c1440b06c1e48c6d3067724e8a0942d0c4391e47c3c0013b68d444b31d290000e1054ee2ce940250d3b10f10cbe05466058bd09463064003010a19021a4e0b0fe09519b44244d,
0x14b4770ac660780e000c8068c00882e4791607298080613845f1047e8603a958260103d0fc2993024001292245d1402106400320220702a18e9759013238f8829440491b175430cd4800d2001c34015472551d0f833124c903141060370a94b22054050539b05102c003851e3b117a5a714568f2ce941d29053464000e1054ee,
0x10b91e2d116a6a20519d12f1fd09000466462e5c9086051a5844a43042e4a206040b1fa49d1c07c85544611e5061b27c2d006452714ac8a2ccbf0a48605c6b0729845e96444b33b41c2c4693240c3cc130dc2a1501414e6c1440b06c1e534643067708c230bc551dc6347c1b3ba95000e105475a642b0c0024396e0b59018e97,
0x10cd37194c903141060003853a12035a704711624124b65101211e894f83150c334dc654ec8b0d0053b2960cc4945a9a2d4911e0211d6994f47247c1b1dc630bc5508c233ba953067706c1e3240c504180dc2a1501414e6c1440b000e10569b22528044625b92d2bd0f0ac300082d0dcb00192b228b32fc1ca60003201a30022,
0x1201ca5441d49c78060082e47f05c383d0103dc6a0a804518030a64c524344a4242c42c09c274600a06a9a45c490c8050d69c124b646c5d2d47e25cae4f831480070c002090004ec8b474560b45b0842f3240c3cc130dc2a52c881501414e6c1440b0569b08c230bc5547c1b4f472000e13bcc03b69d8904411d4404847a2543,
0x15b8c9030f304c370a854050539b05102c15a6c2308c2f15517a58eda751f06c2709cb10b12909000384ef3003406c62a7e46462191a584205895441d49c78060082e47f05c383d0100a64c3dc6a07c66090000aa9742cc1084193240c3cc130dc2a1501414e6c1440b0569b2c42c4a424000e1088c03b1160d01b07063a7989,
0x10d2a19191886469610b91fc81624f404151075271e0f71e41f2d41802029218171ac1ca790b30462a7cb10b0f304c370a854050539b05102c15a6c2308d17a58eda751f06c00384ef3003406ea091918864696108162551075271e018020b91fc170e0f4040f71a82a0101f1dc299352c6410b0c8640582c0086710c310ad0e,
0x104c370a854050539b05102c15a6c2308c2f1547718d17a58eda751f06d190ec34a8400384ef3001aa8a46462192e5c91a5843d0102058949c783dc7942c322c437060080b0022ccbf0a48605c6b544350c47e07c85072982d29a06ea03240c3cc130dc2a1501414e6c1440b0569b08c230bc5545e963b69d47c1b000e13bcc0,
0x10b02709c1aa890b2651c01d211751a029190ec34a8517a58eda745102cc9030f304c15a6c2308c7718d1f06c00384ef302a5244b401878084b32e8752cd4e089108114d320001d8b020550a9293080001964d0964c000c8088c0429280a6a3864f404081810f71e5112cc1802074084171ad510d4792441ca60b4a68c9030f3,
0x142e4a1a51e2044807cb533a5b1ba58060085444649ccf34d131cc932e47f0a46e05c382120b3d010518033de11524340d43b4600a45e960fe093b42f24c3d0800046c5e424b20941f302a547c1b08c233cc132ecbd52c881501414e6c1440b0569b000e13bea607550a901802080920170e0f4040f71a82a01029a8d29090b1,
0x118e970746b058080ac6a064793d8103d6a73240c3cc130569b3bea60d43b2fc8247c26000e10891646550202a90f420000928442507c5102c15a6c00384220d0f7306a80bc20000ec918252b869610967290b929271e01f2d418020b91fc291b8170e015a6d4600d490d14b22054050539b05102c003842246550200f5a9e46,
0x12c9081ccc00550789cbd094930f42000025aa8438206d390d296ccf35c80aa4350ecbf208d5339053614600d490d14b22054050539b05102c003842245919542ab6303a958c107c3d0fc291b8f4040f71e418020173254e0894d32015a6cf304c00385160d15020425aa82d3c001090003b622084250c42b2f0154396e306a8,
0x1a6cc1178310e4791f063064bd09420000250b4f0004edab5211751a02919ab0efa98003842245951ab867478074da8b474563bea6000e1480edab4013b4563c42d47007090004847b084254396e2f01518e97306a80ac6a3d8103d4380746b058080641d542ab47c262fc820d43b3240c3cc130569b3bea6000e108916466ac,
0x13deb09a82f1d92d1dcb27f01e038370a854050539b05102cc117863064bd09420000250b4f0004edab5211751a02919ab0efa981d1ac813214c0894f32551ab800384224581706aaf0102786029a8c7f189290c10b0c92c9a82c0082f1d82b1a8b2018f6040b11a4f50e01d1ac748501602115184b50d419074c9030f304c15,
0x1aca144545a1d4b31ca58442041bc48202483d0103deb0546ae1e47c3c0013b6ad4845d3045e4680a466ac1440b3cc130569b3bea6000e108916ac4114ad914b4520b4321981642aa31964d0a0044a42409c2706aaf058080ac6a064793240c0569b3045e18c19080000942d3c0013b6ad4845d4680a466ac3bea6000e108916,
0x10143312516ac4370a854050539b05102cefa98813214c0894f32416020191e4f6040f5ac8f304c15a6c0038422540b2ace6f1d4b34545a442041ca585441d1bc48060082021905c380569b4643b27d65116245101250c33504183240c4fc3c3c0013b68b4dc650d0050cc4945ab10dc2a1501414e6c1440b3bea6000e1088f5,
0x10b0020c4393e56404c8e5101250c33504183240c18c19080000942d3c0013b68b4dc650d0050cc4945ab10dc2a1501414e6c1440b3bea60ac6a0746b05808064793d8103d6b23cc130569b000e1088c00bab493c2f248668592a7fcbd0b9190ecf95901323944049430cd41060c90306306420000250b4f0004eda2d3719434,
0x11954800c34015472543312516ac4c903141060370a94b22054050539b05102cefa980038422ad8691d26f2c006454612d435542b327d65116245101250c33504183240c4fc3c3c0013b68b4dc650d0050cc4945ab10dc2a1501414e6c1440b3bea6000e1088b2ad4621fa184b011098044ac440a6a3190164a43042c3219e4f,
0x1ad8003842e526b8970dd0a4df0a05e0805a8b85d2407a6612d148669101f2d418020291b8170e151118f40408482cf78394600cc9030f304cbb2f54b22054050539b05102c15a6c612f83f82509134962709539c931315897d5d12c3c9583b03422ad800384b3522b7ad0c19d42f1d8b2ad4f95901323944048eda2d430cd37,
0x13cc132ecbd52c881501414e6c1440b0569b0fe094244d2589c254e724c4c5625f5744b0f2560ec0d08ab6000e1522b959013238f89d544048eda2d430cd371943401433125160291b178c0054bd3e9041cd190d107458c903141060370a854050539b05102cefa98bf3a10913496270931315897d5d12c3c9583b0349539c22,
0x14b45230015199bb2f4fa4ac92434752cc76410730bab84643441d1635c80522b94244d2589c24c4c5625f5744b0f2562fce8254e70ec0d08ab63bea62ecbd0dc2a1501414e6c504183cc133240c1440b000e1ae9f63b24542e4a1e5af07cb5444a120448060081ba580a46e05c38544461cc933d0102120b2ceb73de0e51803,
0x17b0350cc33af0004f93611143b01b01d5994e4ab2406823cb13e8423f5010488c234ca03cea000ee1e11c440103e141afd0d142bb00147af924142bb000b7af52b142bb00033af1b7386ba00050aedbc061c8204c8532711d26f27d654fc3c116243c001510123b68b50c334dc650d005456130cc4906c244580a4a01146c5e,
0x121c7c0685e7847f1b05b26c2a7480c694cb2a8fc10810afcfb2c4f93708e1a002954913c40736c4811c47b048d3280f3a94004943b0045a449f698791f13f0f0b91fd4532ce4160e342450aece1ae8003b8f1471361e8f53c910b080f4d4f54e4ab4e831240684f49f23c700013e4d88c11ec103d353d5390e93a0c4360153d,
0x17840c694cb2a8fc10810afcfb2c4f93708e1a002954913c40736c4811c47b045f21c8d3280f3a87c069400487f1b143b002a74c45a44f2b089f69911b0cd41514532cd9400e4160ba100e3424b91fc791f13f0f0e1ae8b7af4002c8d63b8f1471360687a540f5b115e1b57b2149348cad1ca582021c1bca1001502e0d5446c3,
0x13e0423eca33f5a50408c0349b03c53169e13201732ca738858394cb04c8e51012506c550ec01169127da61e47c4fc3c33496386ba000ee3c51c4d82b17910b189b169e1031a532caa3f042042bf3ecb13e4dc2386800a55244f101cdb1204711ec1234ca03cea1169127da61e47c4fc3c000ee3c51c4d82b17910506c526c5a,
0x13880032942114c8b242253cc9535c805808064793d8103cdd30aec73d6c4000b2358ee3c51c4d81a1e950052c8400d8150ba100d5578b94286d5ed242048524d232b472960808706f28510b19271e0180205f21c171ac7c0681c0387f1b01f198b7af400358ee3c51c4d81a1e9500502bb1c47124db11ec101a552352a00cdc,
0x1350134540c6a85b1c47e88c280102717c0f14cc8b24fd38c0695403388445949e9bd15168752cc72961108106f1208072543494cb29cb8100e2894bb2b02b1a8f6040f329014b20f5b10ef1552b2493f0f0b7af4e1ae8002c8d60bcf1471360687a542ca28c10230fa1080f3a8f9591400481333545890cc05cfd38c0695403,
0x1ae800358182102a32ecf88c7f1c4280105ab302717c0f14cc8b34004a81a1142a040cab385838d253950450ac933017386ba00045328c8b3515031aa0488c000103285a03acc400d8150ba100d5578b91fc6d5ecf4041231b4f329014020171ac1c038f71a81f198b7af4003581a060840aecb108f934cfb28cc296810230c7,
0x128c2717c0f14c10b38c8b34cbb3c2bb2cfd38c0695403388445949e9bc759c54d72115184851181907550b287b3401b0913719d1d265280451e5e50a0252d1490f10d0d1d52b2493f0f0f0004ef154002c8d60bcec19ed05786d5ed231b414020d4150b91fc170e0d9400f4040ba894f7348f3344e416026010e329c290d8e1,
0x1954c8b349ea4403388791f13f0f0002c8d64a8f132845b4c5436500356c32e8402e50a4908148cad2021c5441d49c782debd000d644419b485436500356c32e8402e50a4908149c780600805cc948cad538222021c544352d0062c42c0541e535202debd000b23591106ed13500c6a8c69685b1c4c334c7e88cf810828010fb,
0x1b013f0f050aec002c8ee3c45e4d8ca1101a062d7029170f91b23d1c01c360151f19c3519433af000461204ded69bc759c4002c8ee4f89e53114b545a4526f1ca581d4b31bca1000ee4f89e446d4350c69680c6a8c334c5b1c4f81087e88cfb28c2801010b382bb2c19b481bb448524c729606f284fd38c2717c0f14d1069806,
0x13e6da724b8748f374c50aec002c8ca069502002ab65a503c530349b32017169e1334960005e328fd0aed8370f810802954fb2c40736c8e1a04811c912ac47b053803c8d32935211400491cb18fd6940f14c0d26cc805d4532c5a784cd258e47342a748b9724f32901402017324818114e0895118514b554d72111b509f59543,
0x13c8105441d3dc79062d70aedb3e6da50ec0446d427d654fc3c000b23b8f117936328443d01ab74f1120472406811ec10013e4d8442388cb70ab4e00f240684d484234ca472c6500125148e0488c23cb1044a33e84203c53320173f6d833496000ee3c45e4d8ca441423e02bb6c47124db11ec101a552352a00cdc0013e4d844,
0x14ac924fc3c17ca5000b23582f3c4654d8cab809b031a5169ae03c531fc623224d4b0110a0044a42409c2717ca50012a194ca0a8fd06edf93428011290902709c1ab74f5424c914ce21600e230e532c1323944049413288cb708f2c41128c2bb6cf9b6943b0111b509f5953f0f05f294e1ae8002c8ee3c4654d8ca110fbb79d3,
0x138ca7044aa4fc3c386ba000d63b8f14d8cb0aae311884b3d50b0c19b48b91fcf4040f7348e4160d4150d9400ba894f334426010290d8e329ce1ae800358cb0a911b881250ec0504ea114e20388c00a5504d0101ce30013e4d810510fdb86d9206045441d062d706edf3f0423eede0aedb3e6da50ec0446d427d65116d33bc55,
0x1201190d0ef1550d1d4e1ae8002c9492f02f3b2e51a08d3288f2c4912ad40048fa1093803d43b00f9b693521045a451cb189f698791f13f0f0003b8f117936510fc0ad10b9068234ca23cb1244ab500123e8424e00f50ec03e6da4d48411691472c227da6446e23d0103ccd11ecc4098041e47c0a4363dcd23f6e1514cb39058,
0x1358ed32ee8b2c1b0b08511819074b0019506bcb524478084771f51214511b987507115a20002c8d63b42bb9c93212cb1ca58066d206ed11bca1000b23582b446e624c84b2c7296019b481bb446f28510b902ab8cfdb854532ce4160e329c112a8cab8137b585f294640586306420000236ec67b413f0f12115c250b4f0004d7,
0x1108e2160f9590e541013334cc05cfd409453b4e1ae8003285a244c8bac5f09804320170a6233349e1fc710012a0a8ca0685bba8d4031aa31a5a16c7130cd31fa233e0420a0043f4e33eca309c5f03c5301a55042ce322cd00ce20012a0a8ca06845ba6cf214460641d541af1e0211dc7d44851446e21d41c456880aee7000b2,
0x13bc5535c80000b2524bc0beefbb45bba9392753e0c53d27c8f1c04688445ba4003b92a1d13a2882a3281abb81733504324533905803acc38d250455050812514c60d8050d4654d80f504ca4d4f2232ec0cebc386ba0008e4f0ca4e05abb5aa035a903c53322eb24068000ca2393c4e05a232ec3a80eb31400481128d43494fa,
0x1954c8b340338844884fb2c4471c0001d0ca288ee1688fbc809434ec42cc12f815188163041f19c74000bc43864096f11c04611c8ebb4492d9391813e0c52001d3d1c91f06c5bba845ba4eebb8001d11c4e82a328a20692abc0211dc7d1e491448512d006446d12c42c06aee32ee80aee728d73456884ec8b1d41c3b2e54ac92,
0x1bd9651150527a6f230684fc9d244ab4e2f323ef228d7300074450ca3b85abd6f323ef216c284e46037a5c480073742947c45179c3431bb3bc23000bc1d11c328a208c66bd0d330a5a3e04231cd43eca3031aa042cc3f4e303c5301a55322cd00ce2111954f2ed0005a3293823af3968c334cc7350f81080c6a8fd38c0f14c06,
0x1875290c0631402c0085c080310e4612f0f00046670cef08c652987f1c45f0a4dc970df0a0000b8ec16c23bdc2017c29174903725c1e81a37c281fc7116af5184be0f2563bc230ec0d08800096f11f4c3194444aaf006c2c2c00643c2b2d47e28d730c00232ee80aee7456884ec8b474561d41c0b45b0842f000b2358bc0b8ed,
0x1211170f89f4211c01d37b5874085211ec792450e024b40190b0c8b10dc33af0002c918038fc1d91e4302dbe4423eede3e6da116d34ac441921d4a43018c194ded60b002080004fc3c484570c4390942d3c001464341fc7117c293725c37c283f5a503c53320173349e0349b08ef73b6f635c800beef000b2524bc3285b3baf8,
0x143c2b2d47e000b2358bc1f826178223bc640c6fbb2c8511819075506bd11b982aba81b0b0b0018b51f8787e8300082dbe52b1110d13cd7201190d0fd6940f14cc805ccd2780d26c7718d1f06c002c9490b8ca16cef196fa04941329452388cb70122308f2c41128cfa108f9b69430cc45a44340153f2743723d3803d1a02935,
0x1000ca1693c03938bf41f0900030015084192fcec18a1d432f94a4300b0020c6fb196fa47c1b1dc633baf808ef73f5a517c2909c5f03c533725c3201737c283349e1fc710349b464343b6f60beef35c80000b2524bc3285bbf2cb214460641d541af446e60a8040a4860700e07dac18c191e1fa080000b43706c2c096f12c006,
0x1326fe206a4544352d0064a43042c322c43708c231dc6347c1b4f472000b2460bc3285a3bc640b6ff0805f1045d1403a958620583d0fc6710c240010e58021a4cbe054c11791a029170f91c01d2118138bf4615b07d48458234573680f14c2308d1f06d3d1c800460bc3285a3bc64428c9bf80f4d4f24dce6231a923af3031aa,
0x147c1b1dc63000b2460bc0b8ca168efc0ecd324531130003afd0005a3293c4e3021791a028c0a4d170f90b26400460640851dc04314ecf54fcb64d00f120474dce611c7023af3000ca1693c11138c00314ecf54fcb64d00f120474dce611c7023af34e460480074743e4580a46c5e302a30a00409c2706ad90ac96116cd33017,
0x142c322c4370b0024fc3c484570c4390942d3c0013bf0316efc464343b6f60beef35c80000b2524bc32b05029170f91b1791c01cc00551f114bf3b000460bc4810dc1027099ae06ad91fc62206a44b0110ade1544354ac4417ca52d006192ff4a4302c4370b0020c42b439602f8153045e4680a45c3e47007484604e3024f472,
0x10942d35c800beef044aa514cb3905838ca732b054ded64370446434386ba000b2524bc480f1c1ee4446e60aae33f6e14fc3c044aa514cb3905838ca7386ba000b2358cb4d8f1178eec1ad92060406c27446d4099ae27d651fc62116d34b0110ade14ac4417ca5192930800008dbb3049419c434380943704544352d0064a430,
0x12743723c310ad3803d1a0290e02535211170f90b2651c01d1f06c7718cee004f1c1d0dc1137b59190d0edbd82fbbcd7200112a94532ce4160e329ccac1433af0e1ae8002c9492f120c22c05081211517504ea4e83103af94f47247c1b1dc633bb0617ca5192930800008dbb3049419c434380942c323f6e10b0024fc3c0c439,
0x1446e60ab0a06c2c2c0062d47e1e1fa0c002000b23582e32cef0b30bb3c8511819075506bd11b88002c8d632c790ab0a0a05a234de97057358dd0a47a0685e8747f1b02a0102709c1a0387d30c1d2281f2152a044b4019290c0b10dc290d8593312d14866058002c8cb190620b7093a9400480ebe5430ccfdb84340142c0093f,
0x150c330d0050dc8f4ded64845d4680a45c2e2f30c464340cebc51ebe000b25242d3230e2c48e1a0fa1088d328fdb85400494532ce4160e329c112a8e1ae8004d9422413e3e0cbc34190800018b09096f11944f4300942c320b30b08c233b80143c7b3c4574830832b053b6f60beef35c80000b2524bcc32cb214460641d541af,
0x128c004d9424f844038fbc405018990170204b4621856c1f9ae00116300221782d328261f05ac3c2706ad9098040ac960a6a33301742c4e304b24a430206a45443532f0d3e6da1169127d081d0211e4912d0062c4371dc634fc9d244ab4e00f4d4844700747c1b3b8013b45b3c42d0900008c0d0ea560f5be25c4d421b408425,
0x1108fbc402717c0f14cc8c38cbc34f9b6845a453f274912ad3803d352109f4211c01c740851f06c7718c79244ee004b4018ed16cb10dcc12c937b5921175430cc340143723d1a029170b85f104f10b424000230343a9583d6f897135086d1190d021094bcc3147af833af0002c9490b71104941329452388cb70122308f2c411,
0x14ac444344f1901618c501702007486184e10a0041f9ae0aed827d6516c9b32f0d11567031a52450242c4e4ded64845d50c330d0050dc8f4680a45c2e17c4119c743c42d0900008c0d0ea560f5be25c4d421b446434084252f30c0b71103c5309c5f51ebe0cebc000b2524c94f8f83f712c3c7d2805b26c280100c6942bb60fc,
0x10aee7474843b0014d00f3bc724e4ab4f031241674ed171131023cb1044a33e8423f71235c8042c4e4ded64845d50c330d0050dc8f4680a45c2e3c42d0900008c0d0ea560f5be25c4d421b446434084252f30c0b71103c5351ebe0cebc000b2524c94f8f8c4e88452d53b001535c83bc55064b50b8020780e0c42b06edf43809,
0x101911b44b10b01aba52b2482e008310ad0e0250d1151e01ccbba02bb9d1d158ec004ef1c93c0c49ea453b45c44b68f8c4cd72010b13937b59211751a029170b8f10b424000230343a9583d6f897135086d1190d021094bcc302dc4547af8002c9493253ec519c446d12c42c06ace4ac920b8020c42b43809434454780732ee8,
0x1af8002c9493bb16244786c0b401911b44b10b01aba8fd6952b2480d26c2e0085abd4310accbba02bb9d15a20750710e024ec0050d114ef06d1e01d1d2113403d392753ec500f14cd72010b13937b59211751a029170b8f10b424000230343a9583d6f897135086d1190d021094bcc302dc4547af8002c9493271524478698b4,
0x1418b854319278cc05c5ac0c2f154002c8c83bcbc460cac602c06a9a2c0062d4911e1fa47c1b0bc553bb16327150b71108c0d0ea560f5be304b225c4d421b445c2e084252f30c4643451ebe000b252717278cc05c5abd4cbba115a2075070ec004d7200f10b424000230343a9583d6f897135086d1190d021094bcc30c9c5547,
0x10e83601538c00350ec5b27918c6045b34cc05d3d1c833af0002c8c83bcbc32b1b0381f1981d1ac2a010160202734415290f25f01907550c64b9170d6c2c290d8cac61192090725cbe054bd0b916a694a00d49c5c2308c2f1551f06c1b0b0b0018b5244787e947af8002c8c83bc2c3031a669106bd4a00d49c5d47af8002c879,
0x11e1fa42459528035271708c230bc5551ebe000b2320ef0b31f1b5228e814020851181907550c7417c708135cce96cd33906c2a0693812e974f72b13337cba10042260b91706b3dc413d81b0b0b0018b5244b7af4002c8790f82835f1e871106bc002c87920150c740409cd10ac663c8100780e3d4380746b0001a0a0f605f1c,
0x1094ae2fc8225a1e4600a46cbb0014b0886830116c8c402e45c2ed0f35854499843550b2debd000d820069c88190800018b09096f11944f4300943f20528035271742c3251ebe000b20891e0b4cb2f32162d170f90725d1c01cbe055211ecc12500052d1e2f10fc830b35f1e0a43632b1b0fe092f42524c3d080000941f3031a,
0x11f8300082f1d50c6211d1582d16cec00492270f10b4c107c972b8efc951f099180291b2ed4a00d49c5d47af8002c8c8458940972607cc0c8c24001170b821094bcc9069c8881a91510d4b4018b10dc2cc7c7718c2308cd92e14a00d49c5d47af8002c8c83bf25c84cac6c2308d1f06c2cc7c002c8c83bcbcc9025080002f015,
0x1ca46d48a6305008214460641d5421c204d74405133a5b44c7d34ce405f1c1d8211b0a83dcd21e71e2e45c1acf73905835ae838ca70a43632b27456883bf250fe0924c4c5625f5744b0f2560ec0d42459528035271706c2c1d469386ba51ebe000b2320231a0b13b7282785abd4cc05c00320ee1d11432b270b0b00181a9e0b5,
0x1cac0f4dca94d4844f3004700716c28116cd37a5c32c36374290a244179c34847b19c4343809434750b8020c47e07c852d0062c72947c264e43a0d8050d43b0cebc000b232119428231a02ccaa230a2441fc6207c774b0114a4891881619c43439794ac920b8020c4393c0013b72806c2c3bf25194a6000b23211e08c680b0b1,
0x132b2b23ce64d80f4d484470074845707c853c0012d0064a4303b45b2c4370b32a1a4e04ba5d4ccdf10a2724c4c5625f5744b184be0f256194a60ec0d0880009726254fe4187342c4e414fa08425424593bf2547c264e43a0d8050d43b4600a46cbb52803527170cebc51ebe000b2321162f72c2785abcccc05c0032138238ca,
0x133cd735ae8202223b1790b8020b4304a0114b45219a443bf2543f202f72c47c264600a46cbb528035271751ebe000b2321160a0cb078305412a08f2e0102b1b02709c7e0681a0387d30c1d228000a07a0792bcb4040ac6c09c271f81a0680e1ee2e0748a16ef71f4874a8110bd79178204b45243c431745019a4418b090a436,
0x143f2047c260941f300152f72c2fc824600a46cbb528035271751ebe000b23211632cb1cc4020c4390bd793c001000ee4790e0b0eccc1790b8023b42f0b7210800008f2e4af2d544350c47e07c8543f2047c260941f300152f72c2fc824600a46cbb528035271751ebe000b2321160a0cb1e8b5cbd132126334a5b2e45c48cad,
0x12ed4a00d49c5ce1ae833af147af8002c8c845828ccf303b42f0b7210800008dc319cbc1802017c293725c37c2816a2e174901eb2f2d0062c7313bf2543f2047c260941f300152f72c2fc824600a46cbb528035271751ebe000b2321160a0cbcc9132126334a5b48d1f33d1e1a3292e45c0880035ae80842f3b3300b4373bf25,
0x12113403d373988ecaccb0d828ccd390e8360151f098350ed180291b2ed4a00d49c5cefc9433af147af8002c8c845b34a2114b54ec0054d720f115c191e52001c9f594f60411d2113f2d8f5424f33441b09d3403c4811ce21602601137398471c0e54102b2588ecac45b34cc05ccbcc8efc951f099390e836014350ed180291b,
0x1000b2321213f336889510d4311f8812b4b40192298cb1ca08524c69380729612e9746f2853337d106c04226079c783f824931315897d5d12c3c9583b035091654a00d49c5d1d0f916cd139180290d8413d8b9170d6ba0cac9d15a2075070ec004f115cefc9547af8002c8c8484fc08f35c9d15a2075070ec004f115d2001d1d,
0x1238684fae1234f24d00f24502114e200a5501ce300138041443f536cdf1c0580806c2c054a42c0063c97c2d4350641d5419a441b01e71e0fd194107341c972f8153041f0900008f354245952803527172f42e4743e45b344e4600842f0a4362e45c35ae83dcd23905838ca732b27456881d41c3b0013c4573bf25386ba51ebe,
0x10b45b0a4362e45c35ae83dcd2504ea0388c04d010d46523ce64db373f336514cb3905838ca7044aa32b27456881d41c3b0013c4573bf254e460480074743e45b34386ba000b23211e2c7390201529019074f26095065d0725cbe0543a958c107c3d0fd4a00d47af800520c82f11c4e0b850034238b105825ce04711c70124b6,
0x1af8002c8c82d425cec000941f08e6330015214932fc971ca5848cad4199a1bca120222441f6544351e4910c47e2d0062c7392e45c35ae832b27456881d41c0842f3b0013c4574800752803527173bf252f42e4743e45b3451ebe000b23211ece9132126334a5b48d1f33d1e1a329088000973805f1c06c2c527172f42e0842f,
0x11654a00d49c5cefc94bd0b91d0f916cd10d1153719d1ece8311f879245510d547af8002c8c82d423cf8960aad933017000b2321500688032b3dc9ccbba115a2075070ecb40efc94002c8c819c2f35b3c170d6ba0b8668cac9d107d915a20750710725cec004be054f10b4c107d4a00d49c5cefc94bd0b916cd079245510d547,
0x1afd43b00f9b6845a449f698112a94532ce4160e329ce1ae8003b91c4d8784f8cb4433f049453b541afc90c34112a8cacf543b00f9b6845a453f0f09f698f000511870ed8888135cce96cd33906c2a0693812e9753337c422606b3dc413d8d6cf03f8241b7742e008931302d0c95897d0a0255d12d0f10c3c958666ec3b03509,
0x10f0f0004ed0bc630642000023cf825ced510d4efc950d1151ece8002c8c82d742b982ab8cd7d008524d232b472960808706f28510cfd1d0f916cd13719d1ece879245510d43f824930f5091654a00d49c5d3f0f0f0004ed0bc2000023cf825cecefc9547af8002c8c82d4cbd063a108982e45c104f60003e4888435f4004941,
0x1ce81b0b0b0018b5d08e1ae8002c8c82034543d26204ba89525475231b4f32908231c140208511819074e1ae800200e205951d1061453275433d3bf2506c2c1d4692c0062d742000b23208032b436d42d0c92a0450a0252d1490f10c660586593428011290902709c150781acf48181111b509f5942b25845b34cc05ccbd053f,
0x12e3460942d527174dc6747b3a32b274545a1ca581bc481d4692c0062d7423bf254420420345000b2321503c7470f4200009289c2398c438e9066694a00d232b48524c729606f1211081147af80052081540242e3460f0f00053ecfced7d91187079c7551d1017c70f7348e4160e329c290d8cad0cefc951d0f916cd13719d1e,
0x1160e329c290d8cac9d151688524c72961232b46f12080d14751a41b0b0b0018b5d08bd0b916cd0efc954a00d49c5ce1ae947af8002c8c8d24153041f2fc97093464199a2e45c35ae83b0013c7474420452803527172f42e45b3432b274545a1ca581bc48203451d4692c0062d7423bf2551ebe000b232150d22e60aae335c5c,
0x14fd624d80f4d56a4e43a0a46e0d8053d0100d43b3cca4461b445c2e050082f01505cf92fc97490814195f49d0f3dcac3555e2e840424593041f0ea560f43f0cebc51ebe2debd0014b4886c1d0a20601a0b0252e34a07c24000c0054210f4bf25c9289c2398d065f0438e8b91fcf4040f3290140201907550d2017c70f7348e4,
0x10a92ad37030bc553baf516eea4af4b464822f8152f42e45b2332ecf1a50b0aecb3505435c5c2e34a08c0d0ea563041f0f43f364b8528035271748cad214931b4e434a5b33cd728d731d671534c84545a1ca581bc480641d06c2c0b4372c0062d43551ebe000b2205510974c0ad0ebc430008651102f248000b0252f12bd2d63,
0x12b48524c729606f12147af80052081090d7d42f40880019cbc084191802018a1d4a4d0174901e81a194444ab4d1f4a00a00428d731fc7117c293725c37c2816b4e0002645074068242f11c3282ad3c604e302480074f47247c1b3baf5001141d11c3285ad38604e300480074f47247c1b3baf5116e916eea001141d01a470ca,
0x118c1916b02080004f47208c234e43a3bb3043f200d80547c260d43b4600a45c3e3b4564734f46cbb528031d6714545a534c80b43732ecf0780e074860a0040aecb35f500974c527170641d214931ca581bc4809c5f3234906c2c2c0062d4350cebc51ebe000b2205512f3510f420000928242398c3ed00b9171091654a00d23,
0x11c4612f85abd43c958ef08c3b0347d280cb0d800450740a423d4c2017c29174903725c1e81a37c281fc71184be16af50f2563bc230ec0d08800084252f3511f4a00a00432ecf0aecb35f500974c06c2c2c0062d4350641d5271709c5f32349214931d6714545a1ca581bc48534c8000b220551d48293725c179ac37c281fc71,
0x10242f5e4360150f2511f098350ecc0c8d18029170f90b2651cd3ced0bcbd094200011b2ec2d0dcb0018b52141e0381d2186942cd4150d7170b8748cb0d8f374d51d48d92e14a00d49c5c23d4c280102717cc8d24759c54d32115168729606f12033af147af850aec002c8810682a093540805f0a45d240dc9707a068df0a07f,
0x116cb10dc00205503c02dd5b4d4af4b4743e2f42e45b233041f0935408f531a50b0b437350542c00635c5c2d4852e1d20780e32c36074860a0043cdd3364b8528035271709c5f323491d6714545a1ca581bc48534c854752142bb51ebe000b22041a0ab550a4dc9705ebecdf0a07f1c45ac093d1c86513c30009390e8eecc10c,
0x106b57442045475242459528035271751ebe000b22075858d3603d3f589355a82dd59390e836014350ed186d1170b8bc0543a958bf25cf10b4c107c3d0fd066682921824d40b91701c038d6b981f1982ad55091654a00d49c5ca35cc759c54d32115168729606f1211081151d4833af147af8002c88106b5718cee00476a90ed,
0x1000b20942cd707116b4e1fa2332c360011c4a914068740a75bb2cd7c782a0102717cc8d2419074851181b0b0b0018b50d4002c83e544790a35a004ed7d8ef7e91187079c7481d60002c8f00b150d658843475461b40b8022f015474560b7562fc973b0013c42d3041f4199a3bc630c47e093502e45c1daa42d00635ad12c42c,
0x1d710d3b0be054bd0b916878f10b4c107c972b869c8881d60d92e14a00d49c5d47af8002c825d746d0500848b4005f1c35acb3dc6a0a8040a75b1d46906c2c2c006454612d435214460641d543594af4b09c5f323493c42d4743e0fd194107341c972f8152f42e45a1e1a72220758364b825cae3041f42459528035271751ebe,
0x12c82d2f10dd84190800018b5e08ef73b45b4a4300bc751944f000240b50d16f60014370e8350ed38c0918bfc5bd786513d0c02463064cbc850fc80200013d1c91f06c2308d4a00d49c5c25d750b0c9290c033af147af8002c82d2f0efd7c293725c17a1d37c281fc71001281886416f5ec811f06d0e024ee0050b0c8ed16c2c,
0x1c8c236ed1ec80c12506710d0e0250dd8445a453f0f0f0004efd7c0f14cc8d2469c88d92e14a00d49c5c25d74ed16d0b0c89f69911871510d481d6079244b4018b10dd47af8002c82d2f362330cac08582345bd813d2a53603d390e83601535210350ed1c01d18c111f11457368c8d2425d752115cf0004efd7ced16c33af000,
0x1d8d3d2a53603d352111c01d2115c612f9390e8f00043c95836014ef08c652983b0351f098350ec22001186d021094bcd89290c0ed16d091654a00d49c5c57368c8d2425d7433af147af8002c82dd90cc32b021608d000564e13c16b63b641bb7c2bb18fc1092b1105f294fbc4064a4d43b00f9b68cbcfd1d0f8200013719d16,
0x100928d781f6b09313115a20750702f1d4631415897ceccc10c0245c0815d12d0f10c612f03c9586670cef08c652983b034220010b13821095091654a00d49c5c2717c25d742dd911f19c7f1c45f0a4dc970df0a05ad8d390e836014351953d2a457368c8d2433af147af8002c9372f7650805f0a45d140dc97062d78df0a05a,
0x101c29d4d5897c5c08115a211d158750715d12c612f0eccc03c9586670cef08c652983b035091642717c2dd905f0a4dc970df0a05ad8d390e836014351953d2a457368c8d250fc80bdd951f19d4a00d49c5d47af833af0002c93708f661b41402122d008511819074171acd6b9d50d641c0382a010f10e41b0903f82429d4c30,
0x10bd793bb300fe093b42f24c3d18c190800008f6643f202f76517c293725c37c281fc7116b634e43a0d8054f4a947c670d46542459528035271715cda32349207580975d0b7640cebc51ebe000b24df671b414021228e8422608511819074b9170413d817c701b09150d64d6b9cf71a83f82528d78f115c2a010931306314120,
0x1da1091654a00d49c5c2717cc8d2425d742dd907f1c45f0a4dc970df0a147af8002c85b47b690687d2807b6a028d692d2bd50c7430008787e82f5e4eecc10fc803f824ed0bcbd094930f463065091654a00d49c5c81d602dd907f1c45f0a4dc970df0a147af8002c85b47821da01a1f4a01eda80a35a4b4af5431d0c0021e1fa,
0x1145131f47608479c78d6b9d15a207507081d602a0102717cc8d24002c83e0a0163b76a1b5228e842260140208511819074b9170413d8171ad50d64d6b9c1c038f115c2a0101b0903f8252001c29d4d28d781f6b09313115a211d15875070631415897ceccc05c0815d12d0f10c612f03c9586670cef08c652983b0342200021,
0x1b18d6b40f00042ebdcedda8171ac2a0101c038292801b0903f8247c06928d781f6b0931307b240631415897c5c0815d12c612f03c9586670c652983b035091642717cc8d2481d6137d9c7f1c45f0a4dc970df0a0ef06d1d0f916029190991eda51b2ed4a00d49c5d47af8002c85b08f6b1b522d001402085118190755087110,
0x13f5a50349b03c5332349207580975d4df67000b216f6dd01231b4d6b2c140202a010171ac2988c1c0381b0b0b0018b50d485118190741f6b02717cc8d247f1c45f0a4dc970df0a12b644630642dd90ef06d1eda43f824930f42000023dac25d75091654a00d49c5d47af8002c85b5476c1b522d001402085118190755087110,
0x1d252b2482e008310e4f0d642dd90002c95018b6f148660592c04465b7d290901ab6481d60fc108f934cc2968c73500c69cfb28c10b30cb33058234573685bdb40f14cc8d252b2482e008310e4f0d642dd90002c9501882adbb103e84250ec03e6da1169127da64461c5476c4fc3c1e47c3c0013b42f0800008f6b3bc1b47b69,
0x146cbb52803527170cebc51ebe000b2dc40f4e43a4d4840d805471880d43b461b42f1de304944b01143809088004a48942cc10841918b6f4ac92434750b8020c4393c3594245952803527170975d0b7644df670cebc51ebe000b254370045293412d14866058652947a0685e7847f1b02adb87d484cb330582345bdb457368c8,
0x1b684545d430cd3a0c4340153f274912ac3723d3803d1a02935211170f91c01d3d1c91f06d37b5833af0001f82617920460efdd8ba2cb710014fdd4c02cb7100077dd0762cb710002fdccbf2cb710001ddc8050d43b0dc3a4600a4e30245c3e4f4724734e3baf51d4692c006454612d4355437032ccc1608d16f6d15cda32349,
0x12950b0c827860640582c0081a0387f18867148312bc1f1dd2c04463064bd094ed0bc77dd01ddc82fdcc000852a4a378c400f14cfa108c805cfdb7ccd2782bb6c5a6b85f295112ccf9b6943b0045a449f42074084791f13f0f077dd0004a87e06c65099363b8f132b77108fd694fbc400f14cc805ccd2780d26c5a6b8cbc34f9,
0x10852ade8ad48a3a2034410a2705f1c4197c528033dcd23ccd1524802e45c390580980435acf38ca70a4360641d214460ac660780e51ebe386ba07772001512481a32f79b91453b4fd4082a01090c34290d8caddd43b00f9b6845a45112cc9f420740853f0f0791f0f0004efdd937b5919208be055211ecc12510e0250d13c5f,
0x10dc3a4e3024f47247c1b3b80116c713c4391f81a0c00232f791ecd00b43006c2424c3d3b42f194441f4c34ab7a0cebc0bf730015108529dec4f193014643b4300942c99470070d005484600dc3a4e30216eea32f794f47247c1b3b80143c2b3c4390ac660c0020780e0b43006c244a37824c3d3b42f0cebc0bf730777200151,
0x11f4c3194444ab7a24c3d18c19001510877e2a53cc093603d390e83601535210350ed1c01d18c111f1150c0250b0c82c0092115c310e4f0004efdf0bd094ed0bd0f10c660586306433af02fdcc0008464168cadf7014643b470070d005484600dc3a4e3024f47247c1b0cebc000211905a328efdf3014643b470070d00548460,
0x119c520c4af17c874b0111f01a4af2d07c661fc6c0a8040bf73000204a028099241907ae04402ed0f2e45c498813585448d1f3550b1a323364b845c2e528032f015524342fc822debd51ebe00124088c0467809f892de4290d81ddc8005452832c1adfc6c1f81a0a8041ecd609c271588d06b79164cc0a43632b7d16f5e4a77b,
0x148382467803c42d3041f0900008dc319cbc1802017c2942cc13725c18b5e37c281688d1749015cd61eb811fc6c0a804000204a0281602649064e0c094344543c2b478070c002474560b45b3b0013bf760bf73000261f90a178f046120e082e4580a2f2f146c5d43c7b48376467803b8013c42d3041f3b45b090000b00208dc3,
0x142f86008312bc2d0c92c0450a0252b1110d13c64bc4bd0b9160291b1750f1ec2fdcc004a11809521e147b483824380942c320b002467800c4af3c42d3041f4b011090004ac444344f17ca508ca6193831fc6c494f90a8040580809c270541e06b7f164cc0a4360641d0877e0bf73001514a0cbe102e4580a2f2f146c5d43c7b,
0x116f5e2f5b418c504244d17020259be43c43184bc0f256199c33bc23194a60ec0d0880009788454610877e32f840bf7351ebe001514a11817b89e08278607fe1d0be1921e14f10b4671d01ddc8004a11817825e20161944418c504a811170204b462184e100128178661ff870452d2bd2bd2c30008bd1382d0c82fdcc004a025,
0x14793808f8c2a53cc093603c5bbdd35210ed1582fdcc003293808d1de2c0942c32437040b002484570c4393c00143c943b41c300151d2f52f5b43bc232fce84244d0880016c28259be0943f37a5c0f256374290ec4117b89454610877e32f840bf7351ebe001514a118e280942c32437040b002484570c4393c0013b41c1d2f5,
0x10082d0c128e342fdcc1ddc8005446532b8e1982a7481e038f32901b07814020b9428173e524e00c107c2400023e31390e8360151f098350ed18e28cbe10190751518421df850aec1ddc833af00054528e342017c29174503725c18b5e37c2816af51d41c3b0013c457480074778b184be0f2563bc23194a60ec0d001144a0ca,
0x1e417c528033ccd1524802e45c0980435acf0a43632b8e41c972f8152f44e428094344f190163041f19c740641d2144618c890ac660780e06c2443c2b0c0020b4304a38d51ebe0bf7307772001510978f18138c092001d3d1c91f06cee004ed0705bba874d35151842b1981e0381b090f10e52b1111d2650a0250d13d0f0ac30,
0x1af147af80032864188c00a7963407a06928d787f1c400190621f05be55205339100111e50c85339100081e4c645339100015e482253f75547900014ce47273245f32f790980424c4c0a7535625f1d41c5744b3b0010f2563bc230ec0d088000978f3c4390ac660c0020780e0b43006c244a38d0877e454610bf730777200151,
0x1138966f8bc0543c958ef08cbf3a03b0342200021df45b27845b34cc05cc917c2601029e58251d10f10c6605833af147af8003282a1906230397d4d15a2075070ec004f115d2001d1de2d390e836014350ed1f115186d10c025091350b138966f8bc0543c958ef08cbf3a03b0342200021df45be547d280251d10f10c6605833,
0x1190244391a3239a029170f9190ed1c01c3401521180370e938e6033af0003291a1105a08d1ee666f456881d41c27d653b0014fcb63c457120474800711c9f4778b4f3023bc23000ca1105a08d1e4e3989bd15a20750709f594ec0053f2d8f115c4811d2001c4727d1de2d3cc09390e836014350ed1f115186d10c025091350b,
0x1004f10e4300082d0c90a0250d1151ee644559c91408fc108f934cc2968ef08cc7350fb28c220000c6a810b3021df45be547d280280102717c0f14cc8e691b178c0e5d0f10c251d0660582fdcc003282a19062e6ef5456881d41c3b0013c4390c0020b432428094344547b993bc23088000877d16c9e116cd330170bf73000ca,
0x13e04231cd43eca3031aa042cc3f4e303c5301a55322cd00ce2000ca16845e79b44643b2f0150d0053045e0dc8f51ebe0cebc000be4211be743a4e3980d8051169147c260d43b4fc3c461b427da63c0012f1bb1e5b13b62219c430c42b438093bc230cebc51ebe447945479020793000ca4285a08d084339cd4d15a2075070ec,
0x10a4dc970df0a05ae85292245d1402106481e4d47af8003282a18fa213508e70966f90d1143c9591ee7c3b03422e80210650b304003282a18c5ae85ae1ff8717c410ea5609c5f19c740f43f3229709000084194a48907772000ca0a86316822e804d259be4239d0f25646b992fce80ec0d1179e000ca0805a47823e7cd330a5a,
0x1456881d41c4ac4406c24474994280943c2b0c0020b4304a3a34344f1939b18fa20bf73000ca0a8ede93221a21e364b845c3e528034718852434463883041f25cae090000877808ca617ca54344f4ac442079351ebe000654a3a3c8868878d92e1170b94a00cbc055490d0bf20918e20c107c972b8240002370c672f0600805f,
0x10b43242b9c434454244d47b9f3bc23259be088000f2560877d0ec410947416f5e17a1d198161fc6c197a34a4240680e07c660aba60bf7307772000ca18ba7e9463e88003282ae98604e302480074f47247c1b3b8013b7a4474994280943c2b3c4390c00216eea0b43006c244a3a34ac444344f1939b0bf73000ca0a862e974d,
0x1e4d47af82fdcc1ddc800328be16fa9c8868878d92e14a00d170b9490d0bcbc518e20c107c972b82400023e31391812001c5f0a51f114dc9710c024df0a10f0ac5ad383000915a211d158750702d16c65e8d290901a0381f1982ae98210650b30462e9c81e4d47af82fdcc1ddc800328edea2f5456881d41c3b0013c4390c002,
0x132bace710913422000966f8250fc3c9583b1045e7842ae98210650b30462e9d0dea8003285aeac3f0f256090000ec4108f9f179e116fa947c452fcec0aba60841918ba7000ca437aac8868878d92e14a00d170b9490d0bc05518e20c107c972b85f0a424000dc97023bdcdf0a1290901a0381f1982ae982106462e9cedea081,
0x17191c621490d124e0d18e2065e8d290902709c972b8c107c81e4d47af859eb829eb4004305e0802506fb2348e4ec0003dfb1160e1ae8e3ebc00393b029ccaeb00038faf330caeb000167ae0d8caeb0000a7ade205f0a51920824000dc970beea423bdcdf0a05aeacedea02106462e9d290901a0381f1982ae982fdcc1ddc800,
0x1cb45bd792ade06306459eb81fee029eb529ed465edc00087bb1043a9585eec83d0fc240001aecc0043022083ba1b02aed8001ffb91982aed80007fb8e8d29ed400197b701029eb427ed0000abb60901aecc004a7b509c1aecc0009fb4020192d417c701e03815e4829eb4f7ec41ddc80006bb3c8868878d93bd170f94a00c6c,
0x170c5ff0067f100008fc52f060f0c0019fc40805ff005df0800183c314062f0400177c287465edd29ed47fee45ff000018bc12345b0a057358de9707a068dd0a47d21c59eb87fee40017fc0c8881e4cd9ef8001a7bf3bc6cef400367be71881e4d24ef0001b3bde0c65edd29ed427ed029eb459eb821eec00493bc358562347a,
0x72308fc51a7bf307c945fcd52bce003cf00d47af949f300052bce0b8bcf2c0045fcd0d118f2800527cc054bff20c1f24002f3cbe2129ed45ff0024f1c00463ca07c24f1c00307c93b10cf18002ffc800021eec23f1400093c7ee821eec23f1400433c6]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 10 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 22 ≠ col 42 := hcol (22, 42) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 22) (col 42) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27691

theorem PEqualNP.Outside.L_lib_27691 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 11), (0, 41), (0, 42), (1, 2), (1, 14), (1, 28), (1, 32), (2, 33), (2, 41), (2, 53), (3, 4), (3, 40), (3, 48), (3, 55), (4, 6), (4, 29), (4, 49), (5, 9), (5, 16), (5, 24), (5, 31), (5, 39), (6, 20), (6, 33), (6, 40), (7, 29), (7, 39), (7, 44), (7, 49), (8, 13), (8, 46), (8, 51), (8, 53), (9, 15), (9, 22), (9, 57), (10, 12), (10, 35), (10, 43), (10, 50), (11, 23), (11, 25), (11, 52), (12, 24), (12, 42), (13, 30), (13, 37), (13, 54), (13, 56), (14, 20), (14, 33), (14, 36), (15, 16), (15, 20), (15, 36), (16, 44), (16, 49), (17, 34), (17, 35), (17, 48), (17, 50), (18, 21), (18, 42), (18, 45), (19, 26), (19, 29), (19, 39), (19, 45), (20, 49), (21, 34), (21, 38), (21, 48), (21, 55), (22, 36), (22, 42), (22, 56), (23, 41), (23, 51), (23, 53), (24, 43), (24, 57), (25, 26), (25, 42), (26, 27), (26, 52), (27, 42), (27, 45), (28, 36), (28, 42), (29, 55), (30, 35), (30, 40), (30, 48), (31, 43), (31, 44), (31, 46), (32, 41), (32, 42), (33, 37), (34, 42), (35, 54), (37, 40), (37, 53), (37, 56), (38, 53), (39, 47), (39, 52), (42, 50), (42, 57), (43, 54), (44, 47), (45, 55), (46, 47), (46, 54), (47, 51), (51, 52)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27691.no_col col hcol
