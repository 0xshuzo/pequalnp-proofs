import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27704_aux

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

end PEqualNP.Outside.L_lib_27704_aux

namespace PEqualNP.Outside.L_lib_27704_aux

def Ed : List (ℕ × ℕ) := [(0, 15), (0, 42), (0, 53), (1, 30), (1, 40), (1, 46), (1, 55), (2, 10), (2, 11), (2, 38), (2, 43), (2, 45), (2, 59), (3, 7), (3, 9), (3, 22), (3, 52), (4, 21), (4, 34), (4, 50), (4, 58), (5, 6), (5, 36), (5, 37), (5, 39), (6, 18), (6, 31), (6, 49), (7, 30), (7, 32), (7, 33), (8, 36), (8, 37), (8, 44), (8, 55), (9, 30), (9, 44), (9, 55), (10, 24), (10, 42), (10, 48), (11, 23), (11, 24), (11, 25), (12, 14), (12, 38), (12, 45), (12, 51), (13, 28), (13, 35), (13, 36), (13, 39), (14, 17), (14, 56), (15, 23), (15, 25), (15, 47), (16, 33), (16, 38), (16, 41), (16, 51), (17, 34), (17, 45), (17, 50), (18, 20), (18, 27), (18, 37), (19, 30), (19, 32), (19, 40), (19, 49), (20, 31), (20, 56), (21, 31), (21, 40), (21, 49), (22, 26), (22, 44), (22, 54), (23, 35), (23, 57), (24, 53), (25, 53), (26, 52), (26, 56), (27, 29), (27, 56), (28, 32), (28, 33), (28, 38), (29, 37), (29, 44), (29, 54), (31, 58), (32, 39), (33, 52), (34, 40), (34, 46), (35, 53), (36, 43), (39, 49), (41, 52), (41, 56), (42, 47), (42, 59), (43, 46), (43, 55), (45, 46), (47, 48), (47, 57), (48, 53), (50, 56), (51, 56), (53, 57), (53, 59), (54, 56), (56, 58)]

def xv (v c : ℕ) : ℕ := 3 * v + c + 1

def vc (v : ℕ) : List ℕ := [2 * xv v 0, 2 * xv v 1, 2 * xv v 2]

def ec (e : ℕ × ℕ) : List (List ℕ) :=
  [[2 * xv e.1 0 + 1, 2 * xv e.2 0 + 1], [2 * xv e.1 1 + 1, 2 * xv e.2 1 + 1],
   [2 * xv e.1 2 + 1, 2 * xv e.2 2 + 1]]

def Fm : List (List ℕ) := (List.range 60).map vc ++ Ed.flatMap ec ++ [[2 * xv 20 0], [2 * xv 56 1]]

set_option maxRecDepth 200000 in
def fk : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
  41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 0, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 0, 114, 115, 116, 0, 117,
  118, 0, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 0, 132, 133, 0, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
  155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 0, 188, 189, 190, 191, 192, 193,
  194, 195, 0, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 0, 210, 0, 211, 0, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 0, 228,
  229, 0, 230, 231, 232, 233, 234, 235, 236, 237, 0, 238, 239, 0, 0, 0, 0, 240, 0, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 0, 0, 0, 0, 0, 0,
  256, 257, 258, 259, 260, 261, 262, 263, 264, 0, 265, 266, 267, 268, 269, 0, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 0, 284, 0, 285, 0, 286, 0, 287, 0, 288,
  0, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 0, 301, 302, 303, 0, 304, 0, 0, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323,
  324, 325, 326, 327, 0, 328, 0, 329, 0, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 0, 354, 0, 0, 355, 0, 356,
  357, 358, 359, 360, 361, 0, 362, 0, 0, 363, 0, 364, 365]

set_option maxRecDepth 200000 in
def toks : List ℕ := [365, 111, 0, 363, 122, 238, 366, 189, 0, 363, 122, 254, 367, 89, 0, 364, 340, 210, 368, 161, 0, 364, 340, 284, 369, 167, 0, 364, 340, 287, 370, 251, 0, 364, 340, 328, 371, 305, 0, 364,
  340, 353, 372, 311, 0, 364, 340, 354, 373, 329, 0, 364, 340, 361, 374, 353, 0, 364, 340, 362, 375, 349, 290, 152, 146, 284, 68, 62, 0, 275, 145, 349, 289, 47, 286, 218, 95, 345, 293, 48,
  294, 176, 67, 11, 64, 169, 149, 24, 150, 182, 73, 12, 70, 178, 143, 184, 155, 23, 140, 25, 156, 211, 93, 216, 97, 16, 376, 301, 36, 218, 40, 82, 0, 137, 43, 325, 241, 7, 38, 119,
  33, 6, 34, 123, 221, 129, 239, 36, 222, 39, 236, 204, 85, 205, 81, 14, 377, 237, 36, 218, 82, 0, 128, 33, 205, 81, 6, 34, 14, 84, 123, 221, 204, 223, 36, 378, 239, 300, 48, 9,
  130, 0, 71, 243, 68, 183, 306, 197, 324, 299, 49, 296, 251, 117, 260, 129, 21, 132, 259, 247, 40, 244, 249, 119, 20, 120, 244, 187, 247, 199, 30, 184, 32, 194, 139, 47, 141, 45, 8, 379,
  119, 300, 242, 130, 0, 249, 245, 252, 299, 40, 246, 49, 296, 259, 133, 260, 129, 21, 380, 45, 202, 170, 198, 0, 141, 195, 144, 201, 32, 196, 33, 204, 289, 173, 293, 175, 28, 381, 47, 118,
  198, 182, 0, 139, 185, 142, 197, 30, 186, 32, 194, 244, 121, 245, 117, 20, 382, 319, 138, 20, 0, 368, 161, 109, 25, 283, 163, 4, 22, 26, 158, 105, 137, 263, 135, 22, 383, 203, 102, 170,
  232, 0, 221, 101, 292, 173, 17, 98, 28, 174, 223, 231, 296, 235, 38, 384, 315, 46, 170, 198, 232, 0, 370, 251, 308, 201, 326, 249, 41, 252, 227, 103, 383, 203, 380, 45, 33, 204, 8, 48,
  146, 385, 241, 318, 20, 242, 182, 130, 232, 82, 0, 207, 85, 307, 199, 325, 301, 14, 80, 379, 119, 196, 171, 381, 47, 384, 315, 52, 316, 108, 23, 309, 203, 4, 24, 380, 45, 100, 49, 8,
  386, 227, 180, 0, 365, 111, 369, 167, 240, 113, 298, 179, 19, 114, 29, 176, 239, 169, 285, 165, 27, 387, 331, 20, 224, 9, 218, 191, 232, 82, 0, 71, 243, 68, 183, 255, 131, 133, 41, 269,
  139, 303, 181, 382, 319, 385, 241, 386, 227, 37, 228, 127, 37, 376, 301, 377, 237, 39, 238, 306, 197, 378, 48, 100, 25, 4, 22, 143, 199, 99, 47, 108, 317, 32, 194, 52, 314, 288, 171, 384,
  388, 315, 170, 198, 134, 266, 224, 242, 182, 218, 191, 232, 82, 0, 368, 161, 255, 131, 133, 41, 282, 159, 384, 46, 26, 162, 381, 118, 264, 139, 379, 300, 22, 136, 376, 36, 266, 269, 127, 229,
  44, 270, 37, 226, 301, 181, 386, 389, 119, 46, 198, 182, 0, 243, 185, 246, 197, 30, 186, 32, 194, 140, 49, 141, 45, 8, 390, 197, 240, 170, 82, 0, 289, 173, 306, 239, 28, 174, 39, 236,
  198, 85, 205, 81, 14, 391, 319, 170, 198, 176, 20, 266, 224, 182, 40, 82, 0, 365, 111, 109, 25, 382, 138, 4, 22, 267, 271, 99, 47, 44, 268, 300, 179, 29, 180, 299, 229, 37, 226, 126,
  35, 240, 113, 19, 114, 132, 43, 7, 38, 119, 33, 135, 297, 6, 36, 130, 241, 389, 119, 390, 197, 32, 194, 245, 117, 305, 237, 20, 120, 39, 238, 253, 301, 324, 299, 49, 392, 170, 198, 20,
  266, 224, 9, 218, 191, 232, 82, 0, 373, 329, 387, 331, 54, 326, 302, 177, 268, 135, 71, 243, 68, 183, 255, 131, 133, 41, 388, 315, 391, 319, 385, 241, 52, 316, 390, 197, 108, 23, 32, 194,
  4, 24, 305, 237, 100, 49, 106, 139, 39, 238, 22, 136, 378, 300, 266, 269, 376, 36, 44, 270, 127, 229, 301, 181, 37, 226, 386, 393, 198, 20, 266, 224, 9, 218, 191, 232, 82, 0, 373, 329,
  368, 161, 370, 251, 387, 331, 54, 326, 268, 135, 392, 170, 196, 81, 288, 195, 291, 201, 294, 231, 14, 84, 32, 196, 38, 234, 207, 241, 306, 239, 225, 103, 39, 236, 377, 36, 127, 229, 37, 226,
  386, 180, 301, 271, 44, 268, 266, 137, 22, 138, 106, 25, 264, 163, 4, 22, 26, 158, 108, 317, 282, 315, 52, 318, 310, 205, 327, 253, 33, 202, 41, 248, 221, 101, 226, 99, 17, 394, 197, 240,
  134, 20, 266, 224, 218, 232, 82, 0, 368, 161, 370, 251, 306, 239, 390, 170, 39, 236, 291, 201, 294, 231, 377, 36, 38, 234, 127, 229, 225, 103, 37, 226, 386, 180, 301, 271, 44, 268, 266, 137,
  22, 138, 106, 25, 264, 163, 4, 22, 26, 158, 108, 317, 282, 315, 52, 318, 310, 205, 327, 253, 33, 202, 41, 248, 221, 101, 226, 99, 17, 395, 319, 102, 200, 0, 370, 251, 310, 205, 327, 253,
  33, 202, 41, 248, 221, 101, 226, 99, 17, 396, 36, 240, 48, 9, 218, 191, 82, 0, 255, 131, 133, 41, 376, 301, 377, 237, 378, 239, 39, 397, 335, 218, 60, 54, 12, 191, 232, 82, 0, 373,
  329, 368, 161, 78, 11, 157, 53, 166, 59, 2, 8, 9, 50, 10, 56, 150, 225, 153, 267, 101, 21, 387, 331, 54, 326, 268, 135, 393, 198, 143, 49, 290, 175, 307, 241, 396, 36, 127, 229, 37,
  226, 386, 180, 301, 271, 44, 268, 266, 137, 22, 138, 106, 25, 264, 163, 4, 22, 26, 158, 99, 47, 108, 317, 282, 315, 8, 44, 52, 318, 144, 201, 310, 205, 395, 102, 33, 202, 225, 235, 292,
  173, 38, 230, 28, 170, 294, 398, 37, 199, 218, 60, 54, 232, 0, 373, 329, 368, 161, 290, 175, 143, 49, 124, 223, 127, 229, 36, 220, 148, 53, 9, 50, 150, 225, 153, 267, 37, 226, 386, 180,
  301, 271, 303, 331, 44, 268, 54, 326, 163, 59, 266, 137, 268, 135, 10, 56, 22, 138, 101, 21, 106, 25, 264, 163, 4, 22, 26, 158, 99, 47, 108, 317, 282, 315, 8, 44, 52, 318, 144, 201,
  310, 205, 395, 102, 33, 202, 225, 235, 292, 173, 38, 230, 28, 170, 294, 399, 199, 278, 218, 60, 54, 12, 208, 191, 232, 82, 0, 255, 131, 133, 41, 143, 49, 247, 121, 307, 241, 398, 37, 376,
  301, 377, 237, 396, 9, 39, 238, 2, 10, 324, 299, 75, 281, 49, 296, 46, 282, 251, 117, 316, 211, 20, 118, 34, 206, 379, 242, 311, 400, 240, 48, 36, 278, 218, 12, 208, 191, 82, 0, 377,
  237, 133, 41, 376, 301, 255, 131, 396, 9, 39, 238, 2, 10, 324, 299, 72, 245, 75, 281, 49, 296, 46, 282, 260, 129, 316, 211, 21, 132, 34, 206, 259, 247, 311, 243, 40, 401, 11, 241, 48,
  300, 198, 278, 60, 54, 208, 191, 232, 82, 0, 373, 329, 207, 85, 14, 80, 196, 171, 255, 131, 133, 41, 72, 245, 75, 281, 46, 282, 316, 211, 34, 206, 311, 243, 379, 119, 40, 246, 250, 121,
  20, 116, 242, 183, 381, 47, 8, 44, 98, 21, 385, 318, 109, 25, 382, 138, 4, 22, 267, 271, 269, 331, 102, 59, 54, 326, 10, 56, 302, 177, 162, 267, 391, 224, 44, 268, 150, 51, 154, 53,
  9, 402, 48, 36, 278, 218, 60, 54, 12, 208, 191, 232, 82, 0, 133, 41, 376, 301, 399, 199, 255, 131, 400, 240, 401, 11, 2, 8, 68, 183, 71, 243, 379, 119, 381, 47, 8, 44, 98, 21,
  385, 318, 109, 25, 382, 138, 4, 22, 267, 271, 102, 59, 10, 56, 162, 267, 393, 224, 44, 268, 150, 51, 154, 53, 9, 403, 9, 241, 186, 198, 218, 60, 54, 191, 232, 82, 0, 255, 131, 68,
  183, 71, 243, 30, 184, 160, 59, 10, 56, 101, 21, 162, 267, 385, 318, 393, 224, 382, 138, 150, 51, 267, 271, 9, 52, 44, 268, 154, 404, 11, 186, 300, 278, 208, 130, 0, 69, 185, 72, 245,
  75, 281, 30, 182, 46, 282, 242, 117, 316, 211, 34, 206, 311, 243, 379, 119, 40, 246, 20, 120, 250, 405, 36, 278, 218, 60, 54, 12, 208, 191, 232, 82, 0, 399, 199, 255, 131, 133, 41, 376,
  301, 377, 237, 402, 48, 140, 187, 404, 11, 2, 8, 68, 183, 403, 241, 30, 184, 39, 238, 160, 59, 129, 35, 10, 56, 6, 32, 101, 21, 162, 267, 125, 225, 393, 406, 337, 208, 191, 262, 232,
  82, 0, 369, 167, 373, 329, 368, 161, 133, 41, 79, 13, 158, 55, 167, 61, 340, 265, 43, 260, 320, 219, 335, 279, 399, 199, 405, 36, 124, 223, 127, 229, 130, 241, 36, 220, 148, 53, 9, 50,
  150, 225, 153, 267, 37, 226, 386, 180, 286, 169, 301, 271, 303, 331, 27, 164, 44, 268, 54, 326, 285, 177, 163, 59, 266, 137, 268, 135, 10, 56, 22, 138, 101, 21, 159, 183, 106, 25, 264, 163,
  4, 22, 394, 197, 26, 158, 108, 317, 32, 194, 282, 315, 52, 318, 288, 171, 391, 407, 195, 118, 296, 240, 0, 245, 117, 305, 237, 20, 120, 39, 238, 253, 301, 324, 299, 49, 408, 60, 198, 37,
  12, 335, 218, 191, 232, 82, 0, 373, 329, 368, 161, 133, 41, 121, 43, 7, 38, 135, 297, 130, 241, 78, 11, 2, 8, 68, 183, 166, 59, 397, 54, 10, 56, 155, 271, 101, 21, 162, 267, 44,
  268, 393, 224, 266, 137, 300, 179, 297, 177, 29, 180, 303, 331, 54, 326, 268, 135, 22, 138, 106, 25, 264, 163, 4, 22, 26, 158, 99, 47, 108, 317, 282, 315, 389, 119, 52, 318, 407, 195, 32,
  196, 390, 170, 291, 201, 294, 231, 395, 102, 38, 234, 225, 409, 317, 200, 46, 24, 0, 108, 23, 309, 203, 4, 20, 33, 204, 98, 45, 146, 49, 8, 410, 198, 37, 12, 335, 218, 191, 232, 82,
  0, 368, 161, 373, 329, 133, 41, 121, 43, 7, 38, 135, 297, 130, 241, 78, 11, 2, 8, 68, 183, 408, 60, 103, 25, 161, 187, 164, 271, 30, 184, 139, 47, 243, 119, 407, 195, 32, 196, 390,
  170, 291, 201, 294, 231, 38, 234, 225, 103, 395, 319, 409, 317, 52, 314, 107, 21, 282, 159, 4, 22, 26, 162, 105, 137, 264, 139, 22, 134, 265, 267, 268, 327, 44, 268, 54, 330, 300, 179, 303,
  181, 29, 176, 393, 224, 297, 411, 135, 270, 20, 9, 218, 191, 232, 82, 0, 373, 329, 265, 267, 268, 327, 44, 268, 54, 330, 300, 179, 303, 181, 387, 224, 29, 176, 297, 412, 319, 200, 174, 232,
  0, 310, 205, 395, 102, 33, 202, 225, 235, 292, 173, 38, 230, 28, 170, 294, 413, 61, 138, 20, 9, 218, 191, 232, 82, 0, 103, 25, 164, 271, 4, 22, 411, 135, 105, 137, 22, 414, 138, 20,
  12, 335, 218, 191, 232, 82, 0, 78, 11, 2, 8, 166, 59, 413, 61, 397, 54, 10, 56, 155, 271, 162, 267, 411, 135, 44, 268, 22, 136, 266, 415, 46, 199, 12, 335, 218, 191, 232, 82, 0,
  368, 161, 290, 175, 143, 49, 8, 44, 98, 21, 144, 201, 412, 319, 414, 138, 106, 25, 264, 163, 409, 317, 26, 158, 52, 314, 282, 416, 47, 12, 335, 218, 191, 232, 82, 0, 78, 11, 2, 8,
  68, 183, 166, 59, 99, 23, 139, 185, 30, 186, 161, 61, 10, 56, 101, 21, 414, 138, 4, 24, 106, 417, 225, 36, 52, 218, 0, 125, 33, 150, 51, 6, 34, 9, 54, 123, 221, 149, 223, 36,
  418, 55, 224, 36, 218, 40, 0, 365, 111, 149, 223, 152, 229, 36, 220, 37, 226, 123, 35, 240, 113, 6, 32, 19, 114, 119, 39, 132, 43, 7, 419, 12, 335, 218, 191, 232, 82, 0, 373, 329,
  365, 111, 157, 53, 78, 11, 133, 41, 2, 8, 416, 47, 415, 199, 410, 37, 417, 225, 418, 55, 397, 60, 9, 50, 164, 271, 153, 267, 393, 20, 44, 268, 104, 135, 266, 137, 300, 179, 22, 138,
  269, 331, 54, 326, 302, 177, 29, 180, 299, 229, 37, 226, 126, 35, 240, 113, 6, 32, 19, 114, 119, 39, 132, 43, 7, 420, 21, 180, 266, 58, 0, 373, 329, 101, 57, 104, 135, 10, 60, 164,
  271, 44, 268, 266, 137, 300, 179, 22, 138, 29, 176, 269, 331, 302, 327, 54, 421, 171, 236, 198, 82, 0, 196, 81, 288, 195, 14, 84, 32, 196, 207, 241, 306, 239, 39, 422, 139, 180, 266, 0,
  373, 329, 267, 271, 269, 331, 44, 268, 54, 326, 300, 179, 302, 177, 29, 423, 46, 318, 20, 170, 198, 232, 0, 384, 315, 52, 316, 108, 23, 309, 203, 4, 24, 380, 45, 100, 49, 8, 424, 180,
  170, 266, 198, 186, 58, 232, 0, 420, 21, 422, 139, 382, 319, 423, 46, 99, 23, 139, 185, 4, 24, 30, 182, 103, 61, 159, 57, 10, 425, 36, 198, 186, 58, 52, 218, 40, 232, 82, 0, 365,
  111, 377, 237, 417, 225, 418, 55, 9, 50, 153, 267, 421, 171, 424, 180, 299, 229, 37, 226, 126, 35, 240, 113, 6, 32, 19, 114, 119, 39, 132, 43, 7, 426, 119, 296, 246, 130, 0, 249, 245,
  252, 299, 40, 242, 49, 300, 257, 129, 262, 133, 21, 427, 139, 318, 200, 46, 0, 368, 161, 106, 25, 264, 163, 409, 317, 26, 158, 52, 314, 282, 428, 180, 266, 228, 52, 0, 386, 227, 37, 224,
  150, 51, 297, 177, 9, 54, 29, 178, 155, 271, 300, 269, 44, 429, 266, 138, 228, 52, 0, 373, 329, 428, 180, 301, 271, 303, 331, 44, 268, 54, 326, 266, 137, 268, 135, 22, 430, 198, 335, 218,
  191, 232, 82, 0, 419, 12, 73, 247, 70, 187, 166, 59, 157, 53, 255, 131, 133, 41, 425, 36, 121, 43, 127, 229, 130, 241, 7, 38, 135, 297, 426, 119, 407, 195, 32, 196, 142, 47, 390, 170,
  196, 81, 291, 201, 14, 84, 198, 175, 412, 319, 427, 139, 429, 266, 162, 57, 265, 135, 10, 60, 22, 136, 103, 25, 105, 23, 409, 317, 4, 20, 52, 314, 107, 431, 46, 24, 134, 199, 232, 0,
  290, 175, 143, 49, 8, 44, 98, 21, 144, 201, 4, 22, 412, 319, 105, 137, 427, 139, 22, 432, 267, 199, 246, 186, 58, 52, 218, 191, 232, 0, 247, 121, 255, 131, 133, 41, 153, 51, 162, 57,
  265, 135, 9, 54, 10, 60, 103, 25, 431, 46, 139, 185, 30, 182, 242, 117, 20, 118, 426, 296, 135, 39, 7, 42, 121, 37, 417, 225, 418, 433, 47, 266, 120, 246, 186, 58, 52, 218, 191, 0,
  365, 111, 255, 131, 133, 41, 99, 23, 139, 185, 30, 182, 159, 57, 242, 117, 10, 60, 20, 118, 103, 25, 426, 296, 4, 20, 135, 39, 420, 180, 7, 42, 299, 229, 121, 37, 132, 115, 417, 225,
  19, 112, 37, 226, 240, 434, 335, 218, 191, 232, 82, 0, 133, 41, 157, 53, 166, 59, 419, 12, 70, 187, 73, 247, 430, 198, 143, 49, 247, 121, 290, 175, 307, 241, 432, 267, 433, 47, 8, 44,
  138, 183, 144, 201, 30, 184, 412, 319, 243, 119, 427, 139, 20, 116, 429, 228, 251, 297, 127, 37, 376, 301, 377, 237, 49, 298, 39, 238, 324, 435, 171, 46, 139, 232, 82, 0, 196, 81, 291, 201,
  14, 84, 427, 318, 198, 175, 412, 436, 247, 282, 8, 208, 0, 73, 13, 313, 211, 2, 10, 34, 206, 75, 281, 314, 279, 46, 437, 36, 55, 52, 218, 40, 0, 417, 225, 418, 438, 197, 139, 240,
  232, 82, 0, 142, 47, 390, 170, 435, 439, 266, 194, 240, 246, 270, 228, 52, 56, 218, 191, 232, 82, 0, 373, 329, 428, 180, 429, 138, 44, 268, 303, 331, 106, 25, 163, 59, 54, 326, 10, 60,
  268, 135, 161, 187, 438, 197, 32, 198, 247, 121, 431, 46, 433, 440, 47, 194, 118, 246, 8, 0, 139, 185, 142, 197, 32, 198, 247, 121, 20, 116, 242, 183, 248, 243, 30, 186, 40, 244, 70, 13,
  72, 11, 2, 441, 199, 46, 134, 118, 246, 56, 8, 232, 0, 143, 49, 247, 121, 431, 24, 8, 44, 20, 116, 103, 61, 138, 183, 248, 243, 10, 58, 40, 244, 160, 185, 72, 11, 30, 186, 2,
  12, 70, 442, 187, 118, 246, 8, 0, 70, 13, 244, 121, 2, 10, 20, 116, 72, 245, 248, 243, 40, 443, 24, 318, 22, 200, 46, 0, 4, 20, 409, 317, 107, 315, 52, 444, 218, 208, 191, 262,
  232, 82, 0, 406, 337, 255, 131, 133, 41, 434, 335, 55, 332, 77, 9, 156, 51, 165, 57, 338, 261, 43, 264, 322, 223, 337, 283, 36, 220, 148, 53, 9, 54, 152, 229, 155, 271, 436, 247, 437,
  36, 121, 43, 130, 241, 7, 38, 135, 297, 426, 119, 407, 195, 439, 266, 265, 135, 440, 47, 441, 199, 32, 196, 390, 170, 438, 139, 196, 81, 291, 201, 22, 136, 14, 84, 105, 23, 198, 175, 412,
  319, 442, 187, 443, 24, 100, 49, 103, 61, 8, 44, 10, 58, 138, 183, 160, 185, 30, 445, 25, 46, 186, 50, 336, 0, 100, 49, 103, 61, 106, 139, 8, 44, 138, 183, 30, 184, 160, 59, 10,
  56, 162, 267, 165, 333, 55, 334, 157, 53, 9, 54, 429, 228, 152, 446, 335, 60, 194, 24, 46, 219, 232, 82, 0, 373, 329, 202, 81, 14, 84, 207, 241, 147, 51, 157, 53, 166, 59, 9, 54,
  10, 56, 152, 229, 162, 267, 428, 180, 429, 138, 303, 331, 438, 197, 54, 326, 32, 198, 268, 135, 431, 447, 60, 194, 46, 8, 246, 118, 219, 336, 232, 82, 0, 147, 51, 442, 187, 445, 25, 202,
  81, 14, 84, 207, 241, 198, 175, 446, 335, 55, 332, 165, 57, 10, 58, 102, 23, 4, 20, 104, 135, 441, 199, 32, 196, 390, 170, 291, 201, 412, 319, 443, 448, 22, 56, 194, 24, 46, 8, 246,
  118, 85, 232, 82, 0, 207, 241, 198, 175, 4, 20, 104, 135, 441, 199, 32, 196, 390, 170, 291, 201, 412, 319, 443, 449, 138, 136, 270, 50, 0, 22, 134, 265, 267, 44, 268, 154, 53, 9, 54,
  429, 228, 152, 450, 139, 194, 24, 46, 240, 232, 82, 0, 368, 161, 264, 163, 438, 197, 26, 158, 32, 198, 263, 135, 431, 451, 194, 46, 8, 246, 118, 219, 336, 232, 82, 0, 147, 51, 442, 187,
  445, 25, 202, 81, 14, 84, 207, 241, 447, 60, 164, 271, 450, 139, 449, 136, 105, 23, 4, 20, 448, 56, 101, 452, 195, 118, 240, 32, 40, 0, 305, 237, 407, 296, 39, 238, 135, 39, 129, 35,
  7, 42, 6, 36, 121, 453, 8, 246, 194, 118, 219, 336, 232, 82, 0, 440, 47, 451, 454, 297, 240, 32, 40, 0, 135, 39, 323, 237, 7, 42, 39, 238, 121, 37, 129, 35, 6, 455, 138, 46,
  335, 194, 219, 232, 82, 0, 147, 51, 157, 53, 9, 54, 155, 271, 152, 229, 166, 59, 202, 81, 14, 84, 207, 241, 198, 175, 449, 136, 429, 266, 105, 23, 162, 57, 265, 135, 10, 60, 103, 25,
  431, 199, 32, 196, 390, 170, 291, 201, 412, 319, 443, 456, 46, 335, 194, 219, 232, 82, 0, 202, 81, 14, 84, 207, 241, 455, 138, 106, 25, 450, 457, 9, 194, 219, 336, 232, 82, 0, 147, 51,
  68, 183, 77, 333, 55, 334, 157, 53, 166, 59, 9, 54, 152, 229, 456, 46, 99, 23, 139, 185, 30, 186, 161, 61, 10, 56, 101, 21, 162, 267, 4, 24, 429, 138, 106, 458, 118, 282, 219, 336,
  208, 40, 232, 82, 0, 202, 81, 14, 84, 207, 241, 122, 33, 452, 195, 457, 9, 436, 247, 453, 459, 208, 191, 262, 232, 82, 0, 255, 131, 133, 41, 406, 337, 444, 218, 122, 33, 147, 51, 202,
  81, 320, 261, 14, 84, 43, 264, 207, 241, 337, 283, 454, 297, 458, 118, 243, 185, 426, 246, 436, 8, 68, 183, 77, 333, 457, 194, 30, 186, 55, 334, 141, 45, 140, 49, 161, 61, 157, 53, 166,
  59, 8, 46, 10, 56, 9, 54, 99, 23, 101, 21, 162, 267, 152, 229, 4, 24, 429, 138, 106, 460, 219, 240, 336, 8, 246, 130, 40, 232, 82, 0, 122, 33, 454, 297, 426, 119, 452, 195, 453,
  461, 240, 336, 222, 8, 300, 246, 191, 232, 82, 0, 255, 131, 133, 41, 460, 219, 434, 335, 36, 220, 55, 332, 148, 53, 156, 51, 165, 57, 9, 54, 152, 229, 155, 271, 437, 36, 121, 43, 7,
  38, 119, 33, 135, 297, 426, 119, 49, 298, 452, 195, 442, 187, 324, 239, 440, 47, 439, 266, 445, 25, 39, 236, 265, 135, 450, 139, 205, 81, 22, 136, 14, 84, 105, 23, 448, 462, 355, 274, 262,
  232, 82, 0, 366, 189, 371, 305, 118, 31, 304, 193, 31, 190, 133, 41, 255, 131, 459, 208, 113, 29, 231, 107, 312, 245, 315, 281, 5, 26, 110, 129, 115, 303, 21, 132, 50, 306, 259, 247, 262,
  301, 237, 109, 40, 242, 18, 104, 71, 9, 233, 273, 45, 276, 343, 283, 46, 278, 335, 261, 43, 264, 322, 223, 340, 337, 461, 240, 130, 37, 207, 85, 14, 80, 202, 219, 434, 335, 36, 220, 55,
  332, 148, 53, 156, 51, 9, 54, 437, 463, 20, 60, 46, 182, 40, 241, 232, 82, 0, 373, 329, 207, 85, 14, 80, 202, 219, 196, 171, 307, 199, 130, 37, 423, 318, 109, 25, 382, 138, 4, 22,
  267, 271, 269, 331, 102, 59, 54, 326, 10, 56, 302, 177, 162, 267, 44, 268, 391, 224, 154, 53, 417, 464, 60, 46, 82, 182, 40, 241, 232, 0, 463, 20, 98, 45, 101, 57, 8, 48, 10, 58,
  140, 187, 160, 185, 30, 465, 191, 241, 274, 262, 232, 82, 0, 374, 353, 371, 305, 207, 85, 14, 80, 202, 219, 325, 301, 307, 199, 462, 355, 57, 350, 117, 27, 133, 41, 255, 131, 459, 208, 434,
  335, 113, 29, 231, 107, 312, 245, 315, 281, 5, 30, 112, 133, 116, 307, 21, 128, 50, 302, 257, 243, 236, 105, 40, 246, 379, 119, 18, 108, 250, 121, 235, 277, 20, 116, 45, 272, 242, 183, 341,
  279, 381, 47, 46, 282, 337, 265, 43, 260, 338, 333, 55, 336, 167, 61, 464, 466, 60, 46, 332, 242, 118, 40, 241, 232, 82, 0, 464, 182, 68, 9, 159, 57, 242, 117, 10, 58, 20, 120, 166,
  335, 250, 247, 55, 336, 40, 244, 79, 13, 72, 11, 2, 467, 61, 332, 40, 241, 232, 82, 0, 207, 85, 14, 80, 202, 219, 307, 199, 130, 37, 161, 187, 167, 337, 55, 334, 157, 53, 166, 59,
  425, 468, 40, 132, 42, 241, 262, 232, 82, 0, 207, 85, 14, 80, 202, 219, 325, 301, 307, 199, 130, 37, 7, 38, 119, 33, 135, 297, 6, 34, 49, 298, 123, 221, 252, 119, 261, 131, 36, 222,
  21, 128, 322, 265, 257, 243, 43, 260, 338, 333, 467, 61, 466, 46, 381, 182, 68, 9, 159, 57, 242, 117, 10, 58, 20, 120, 166, 335, 250, 247, 55, 336, 40, 244, 79, 13, 72, 11, 2, 469,
  266, 60, 22, 270, 52, 228, 0, 44, 268, 429, 138, 163, 59, 106, 25, 10, 56, 4, 20, 101, 470, 209, 282, 104, 274, 0, 231, 107, 315, 281, 18, 108, 46, 278, 235, 277, 341, 273, 45, 471,
  333, 104, 210, 244, 17, 0, 93, 275, 90, 263, 77, 9, 338, 261, 43, 264, 337, 283, 470, 209, 34, 206, 436, 247, 311, 243, 40, 472, 60, 22, 332, 270, 52, 228, 0, 469, 266, 153, 51, 162,
  57, 9, 54, 10, 58, 158, 337, 166, 335, 55, 473, 13, 104, 210, 244, 274, 0, 73, 247, 76, 283, 40, 242, 470, 209, 311, 207, 34, 474, 182, 119, 332, 270, 52, 228, 198, 0, 243, 185, 389,
  46, 30, 186, 99, 23, 161, 61, 472, 475, 183, 12, 332, 270, 52, 228, 0, 68, 9, 159, 57, 2, 10, 78, 335, 55, 336, 167, 61, 472, 22, 10, 58, 102, 476, 241, 17, 82, 0, 374, 353,
  366, 189, 365, 111, 371, 305, 87, 233, 90, 263, 93, 275, 462, 355, 57, 350, 117, 27, 130, 37, 307, 199, 325, 301, 465, 191, 31, 192, 134, 43, 256, 133, 468, 40, 120, 35, 131, 113, 136, 299,
  6, 32, 19, 114, 49, 296, 125, 225, 241, 229, 251, 117, 260, 129, 37, 226, 21, 130, 151, 53, 386, 180, 111, 29, 258, 245, 301, 271, 5, 30, 114, 211, 116, 307, 50, 302, 236, 105, 471, 333,
  473, 13, 475, 183, 474, 119, 20, 120, 244, 187, 250, 247, 30, 184, 40, 242, 69, 11, 71, 9, 2, 477, 228, 48, 270, 266, 52, 60, 332, 240, 232, 82, 0, 429, 138, 472, 22, 106, 25, 99,
  47, 450, 194, 8, 44, 141, 478, 229, 218, 240, 26, 262, 232, 82, 0, 365, 111, 366, 189, 127, 37, 241, 115, 377, 237, 19, 112, 39, 238, 131, 41, 129, 35, 324, 299, 376, 301, 6, 32, 49,
  296, 119, 39, 260, 129, 7, 42, 134, 193, 31, 190, 255, 131, 459, 208, 21, 132, 113, 29, 112, 31, 5, 479, 52, 228, 60, 54, 184, 12, 332, 240, 232, 82, 0, 9, 50, 153, 267, 429, 138,
  267, 271, 475, 183, 477, 48, 30, 186, 140, 480, 11, 12, 332, 240, 26, 262, 232, 82, 0, 69, 185, 78, 335, 55, 336, 158, 55, 167, 61, 340, 265, 43, 260, 320, 219, 478, 229, 479, 52, 148,
  221, 151, 227, 36, 222, 37, 224, 124, 37, 125, 33, 377, 237, 6, 34, 39, 238, 129, 481, 53, 332, 240, 26, 262, 232, 82, 0, 148, 221, 151, 227, 157, 335, 55, 336, 340, 265, 43, 260, 320,
  219, 478, 229, 36, 222, 37, 224, 124, 37, 125, 33, 377, 237, 6, 34, 39, 238, 129, 482, 337, 228, 52, 120, 12, 332, 240, 232, 82, 0, 158, 55, 167, 61, 9, 50, 479, 184, 153, 267, 139,
  47, 243, 119, 429, 138, 20, 116, 106, 25, 245, 195, 450, 483, 60, 58, 228, 52, 120, 182, 332, 240, 232, 82, 0, 10, 56, 101, 21, 162, 267, 429, 138, 106, 25, 267, 271, 4, 22, 477, 48,
  99, 47, 143, 199, 450, 194, 474, 119, 245, 117, 20, 484, 58, 228, 82, 52, 120, 182, 332, 240, 232, 0, 483, 60, 103, 25, 161, 187, 164, 271, 30, 184, 139, 47, 243, 119, 20, 116, 245, 195,
  450, 139, 429, 266, 153, 51, 265, 135, 449, 136, 431, 199, 105, 23, 32, 196, 390, 170, 196, 81, 291, 201, 14, 84, 443, 318, 198, 175, 412, 485, 228, 52, 120, 182, 12, 332, 240, 232, 82, 0,
  482, 337, 55, 334, 166, 59, 484, 486, 244, 210, 104, 17, 82, 0, 374, 353, 476, 241, 87, 233, 90, 263, 93, 275, 462, 355, 57, 350, 117, 27, 471, 333, 473, 13, 480, 11, 2, 8, 68, 183,
  71, 243, 40, 246, 250, 121, 481, 53, 485, 228, 152, 55, 478, 218, 9, 50, 147, 487, 229, 52, 240, 26, 262, 232, 82, 0, 152, 55, 478, 218, 9, 50, 147, 488, 266, 228, 52, 332, 194, 118,
  240, 232, 82, 0, 429, 138, 267, 271, 438, 197, 44, 268, 32, 198, 163, 59, 247, 121, 20, 116, 484, 182, 242, 489, 120, 58, 228, 52, 332, 118, 240, 232, 82, 0, 20, 116, 484, 182, 242, 490,
  228, 52, 82, 332, 194, 118, 240, 232, 0, 488, 266, 153, 51, 162, 57, 9, 54, 155, 271, 158, 337, 55, 334, 166, 59, 10, 60, 103, 25, 489, 120, 247, 199, 32, 196, 142, 47, 390, 170, 438,
  139, 196, 81, 291, 201, 449, 136, 14, 84, 105, 23, 198, 175, 443, 318, 412, 491, 332, 245, 240, 26, 262, 232, 82, 0, 366, 189, 249, 119, 258, 131, 312, 209, 459, 191, 31, 192, 256, 133, 21,
  128, 260, 297, 407, 195, 481, 53, 487, 229, 490, 492, 245, 240, 26, 262, 232, 82, 0, 366, 189, 72, 11, 249, 119, 258, 131, 312, 209, 459, 191, 31, 192, 256, 133, 21, 128, 260, 297, 407, 195,
  491, 332, 77, 9, 156, 51, 165, 57, 338, 261, 2, 12, 43, 264, 70, 187, 73, 247, 79, 337, 322, 223, 440, 47, 453, 219, 445, 25, 478, 229, 36, 220, 450, 139, 148, 53, 429, 266, 265, 135,
  441, 199, 22, 136, 32, 196, 105, 23, 390, 170, 448, 85, 196, 81, 14, 493, 104, 17, 82, 0, 374, 353, 366, 189, 87, 233, 90, 263, 93, 275, 462, 355, 57, 350, 117, 27, 476, 241, 492, 245,
  486, 210, 114, 31, 313, 247, 316, 283, 5, 28, 40, 242, 470, 209, 111, 131, 257, 129, 459, 191, 21, 132, 31, 192, 256, 494, 145, 70, 212, 18, 0, 374, 353, 371, 305, 366, 189, 179, 73, 272,
  217, 12, 68, 35, 214, 83, 15, 200, 83, 3, 16, 87, 233, 90, 263, 93, 275, 462, 355, 57, 350, 117, 27, 476, 241, 492, 245, 493, 104, 230, 207, 236, 303, 50, 306, 116, 31, 5, 28, 111,
  131, 113, 209, 459, 191, 34, 210, 31, 192, 313, 247, 256, 133, 40, 242, 21, 128, 257, 495, 70, 96, 142, 212, 152, 18, 0, 494, 145, 23, 140, 177, 69, 211, 93, 12, 72, 16, 94, 185, 157,
  215, 155, 25, 496, 71, 64, 146, 18, 0, 84, 17, 181, 149, 3, 14, 24, 150, 80, 63, 170, 67, 11, 497, 97, 286, 2, 258, 0, 61, 7, 219, 289, 1, 4, 47, 284, 63, 257, 329, 255,
  42, 498, 321, 348, 361, 0, 334, 259, 97, 19, 65, 3, 276, 147, 279, 153, 317, 213, 350, 291, 355, 345, 56, 346, 274, 143, 348, 287, 497, 97, 495, 70, 496, 64, 172, 257, 175, 293, 42, 254,
  48, 294, 329, 285, 346, 289, 47, 499, 105, 26, 262, 244, 82, 232, 0, 371, 305, 366, 189, 230, 207, 236, 303, 50, 306, 116, 31, 5, 28, 111, 131, 113, 209, 459, 191, 34, 210, 31, 192, 313,
  247, 256, 133, 40, 242, 21, 128, 257, 500, 211, 26, 262, 244, 82, 232, 0, 366, 189, 114, 31, 313, 247, 5, 28, 40, 242, 111, 131, 113, 209, 257, 129, 459, 191, 21, 132, 31, 192, 256, 501,
  209, 104, 282, 78, 0, 367, 89, 231, 107, 470, 274, 18, 108, 192, 77, 209, 91, 13, 74, 15, 86, 186, 502, 26, 282, 262, 244, 240, 82, 78, 232, 0, 499, 105, 500, 211, 501, 209, 34, 206,
  311, 243, 40, 246, 73, 13, 250, 121, 436, 8, 68, 183, 77, 333, 481, 53, 487, 229, 485, 503, 262, 244, 240, 222, 82, 78, 232, 260, 0, 374, 353, 366, 189, 43, 264, 337, 283, 340, 337, 502,
  26, 110, 129, 117, 351, 57, 354, 304, 193, 462, 274, 31, 190, 342, 281, 255, 131, 46, 278, 21, 132, 74, 9, 259, 247, 262, 301, 461, 504, 27, 32, 244, 85, 82, 232, 0, 374, 353, 366, 189,
  207, 241, 204, 223, 110, 129, 117, 351, 57, 354, 304, 193, 31, 190, 133, 41, 255, 131, 454, 297, 21, 132, 259, 247, 262, 301, 40, 242, 426, 119, 71, 9, 442, 187, 452, 195, 461, 336, 440, 47,
  79, 13, 167, 61, 2, 10, 69, 185, 30, 182, 138, 45, 159, 57, 8, 48, 10, 58, 100, 25, 102, 23, 448, 505, 130, 128, 8, 246, 32, 85, 82, 232, 0, 366, 189, 207, 241, 204, 223, 21,
  132, 256, 193, 262, 301, 31, 190, 461, 336, 133, 41, 79, 13, 167, 61, 454, 297, 2, 10, 426, 119, 69, 185, 442, 187, 452, 195, 30, 182, 440, 47, 138, 45, 159, 57, 8, 48, 10, 58, 100,
  25, 102, 23, 448, 506, 246, 32, 244, 85, 82, 78, 232, 272, 0, 371, 305, 367, 89, 504, 27, 40, 242, 71, 9, 257, 129, 311, 207, 505, 130, 111, 29, 5, 30, 114, 211, 116, 307, 34, 208,
  50, 302, 231, 107, 236, 105, 501, 282, 18, 108, 343, 277, 209, 91, 45, 274, 15, 86, 192, 77, 186, 75, 13, 507, 209, 104, 78, 272, 0, 367, 89, 231, 107, 501, 282, 18, 108, 343, 277, 209,
  91, 45, 274, 15, 86, 192, 77, 186, 75, 13, 508, 104, 8, 247, 78, 272, 0, 367, 89, 507, 209, 436, 282, 343, 277, 45, 274, 192, 77, 234, 107, 13, 74, 18, 108, 186, 87, 209, 91, 15,
  509, 105, 210, 26, 0, 371, 305, 230, 207, 236, 303, 34, 208, 50, 306, 113, 29, 116, 31, 5, 510, 244, 85, 82, 232, 15, 0, 367, 89, 207, 241, 204, 223, 86, 231, 38, 234, 190, 79, 92,
  273, 89, 261, 503, 262, 321, 221, 336, 281, 36, 218, 122, 33, 504, 27, 506, 246, 313, 211, 509, 105, 508, 8, 74, 279, 46, 282, 343, 277, 45, 274, 192, 77, 234, 107, 13, 74, 18, 108, 186,
  87, 209, 91, 15, 511, 275, 104, 78, 0, 367, 89, 192, 77, 234, 107, 13, 74, 18, 108, 186, 87, 209, 91, 15, 512, 247, 104, 245, 240, 82, 78, 232, 272, 0, 511, 275, 45, 276, 343, 283,
  258, 131, 259, 133, 508, 8, 21, 128, 74, 279, 110, 27, 46, 280, 492, 262, 336, 513, 262, 274, 245, 240, 82, 232, 0, 374, 353, 492, 26, 462, 355, 117, 351, 57, 514, 104, 245, 85, 82, 78,
  232, 272, 0, 258, 131, 249, 119, 72, 11, 207, 241, 204, 223, 511, 275, 45, 276, 343, 283, 512, 247, 513, 262, 321, 221, 336, 281, 36, 218, 46, 278, 122, 33, 74, 9, 2, 12, 505, 128, 79,
  337, 260, 297, 453, 194, 407, 515, 263, 282, 246, 130, 118, 10, 85, 82, 232, 0, 207, 241, 204, 223, 321, 221, 336, 281, 36, 218, 46, 278, 122, 33, 74, 9, 2, 12, 505, 128, 79, 337, 260,
  297, 453, 194, 407, 516, 82, 232, 15, 80, 0, 366, 189, 374, 353, 86, 231, 38, 234, 190, 79, 92, 273, 14, 84, 207, 241, 510, 244, 72, 11, 249, 119, 258, 131, 312, 209, 514, 104, 230, 207,
  34, 210, 313, 247, 316, 283, 515, 263, 492, 26, 459, 191, 117, 351, 31, 192, 57, 354, 304, 517, 8, 246, 336, 118, 50, 318, 200, 194, 0, 442, 187, 440, 47, 445, 25, 427, 139, 443, 22, 102,
  59, 105, 137, 449, 270, 155, 55, 164, 61, 9, 52, 10, 56, 157, 335, 165, 333, 55, 518, 46, 335, 50, 318, 200, 0, 157, 53, 9, 54, 155, 271, 152, 229, 166, 59, 427, 139, 429, 266, 449,
  136, 162, 57, 105, 23, 10, 60, 443, 24, 103, 519, 9, 336, 50, 318, 200, 0, 68, 183, 77, 333, 55, 334, 157, 53, 9, 54, 152, 229, 155, 271, 518, 46, 99, 23, 139, 185, 472, 60, 30,
  186, 161, 520, 265, 245, 50, 318, 200, 194, 0, 312, 209, 249, 119, 337, 283, 340, 337, 519, 9, 436, 247, 517, 521, 336, 245, 50, 318, 200, 194, 0, 249, 119, 72, 11, 519, 9, 2, 12, 517,
  246, 73, 522, 245, 50, 318, 200, 194, 78, 15, 0, 92, 273, 89, 261, 72, 11, 312, 209, 520, 265, 43, 262, 336, 281, 521, 336, 79, 13, 2, 8, 74, 279, 46, 282, 316, 211, 343, 277, 34,
  206, 45, 274, 230, 105, 511, 523, 9, 280, 244, 78, 272, 0, 374, 353, 366, 189, 71, 243, 74, 279, 40, 246, 46, 282, 259, 133, 313, 211, 343, 277, 45, 274, 511, 104, 509, 26, 110, 129, 117,
  351, 21, 130, 57, 354, 255, 191, 304, 193, 31, 524, 27, 184, 8, 60, 296, 318, 200, 194, 0, 374, 353, 366, 189, 110, 129, 117, 351, 57, 354, 304, 193, 31, 190, 255, 131, 21, 132, 259, 247,
  426, 119, 442, 187, 440, 47, 30, 182, 138, 45, 159, 57, 8, 48, 10, 58, 100, 25, 102, 23, 443, 525, 210, 26, 8, 244, 78, 272, 0, 509, 105, 507, 209, 508, 247, 34, 206, 40, 242, 311,
  526, 337, 244, 296, 318, 200, 194, 78, 15, 0, 92, 273, 89, 261, 79, 13, 167, 61, 340, 265, 43, 262, 336, 281, 523, 9, 2, 10, 69, 185, 524, 27, 525, 210, 114, 31, 313, 247, 5, 28,
  111, 131, 426, 119, 442, 187, 440, 47, 30, 182, 138, 45, 159, 57, 8, 48, 10, 58, 100, 25, 102, 23, 443, 527, 211, 336, 296, 50, 318, 200, 194, 0, 366, 189, 374, 353, 519, 9, 114, 31,
  313, 247, 517, 118, 426, 130, 111, 29, 255, 191, 5, 26, 31, 192, 117, 351, 304, 355, 57, 528, 296, 27, 244, 8, 318, 200, 194, 220, 78, 15, 0, 374, 353, 366, 189, 110, 129, 117, 351, 57,
  354, 304, 193, 31, 190, 255, 131, 21, 132, 259, 247, 89, 261, 526, 337, 426, 119, 517, 50, 147, 219, 156, 333, 36, 222, 55, 334, 322, 265, 339, 263, 43, 529, 337, 186, 46, 8, 318, 200, 0,
  79, 13, 167, 61, 2, 10, 69, 185, 30, 182, 138, 45, 159, 57, 8, 48, 10, 58, 100, 25, 102, 23, 443, 530, 27, 244, 8, 318, 200, 194, 238, 220, 78, 15, 0, 374, 353, 366, 189, 89,
  261, 110, 129, 117, 351, 57, 354, 304, 193, 31, 190, 255, 131, 21, 132, 259, 247, 528, 296, 323, 237, 39, 240, 307, 199, 32, 196, 142, 47, 246, 119, 442, 187, 529, 337, 517, 50, 147, 219, 156,
  333, 36, 222, 55, 334, 322, 265, 339, 263, 43, 531, 51, 336, 220, 260, 0, 147, 219, 156, 333, 36, 222, 55, 334, 322, 265, 339, 263, 43, 532, 336, 211, 8, 318, 200, 194, 238, 220, 260, 0,
  313, 247, 531, 51, 517, 118, 527, 296, 246, 197, 323, 237, 32, 198, 39, 240, 307, 533, 244, 8, 318, 200, 194, 238, 220, 78, 15, 0, 92, 273, 89, 261, 530, 27, 525, 210, 313, 247, 532, 336,
  526, 296, 323, 237, 39, 240, 307, 199, 32, 196, 142, 47, 246, 119, 529, 186, 442, 534, 8, 318, 200, 194, 238, 220, 78, 15, 0, 89, 261, 533, 244, 72, 11, 522, 50, 2, 12, 531, 336, 79,
  535, 280, 9, 78, 272, 0, 74, 279, 523, 244, 46, 282, 312, 209, 316, 211, 343, 277, 34, 206, 45, 274, 230, 105, 511, 536, 232, 15, 80, 0, 92, 273, 89, 261, 86, 231, 38, 234, 190, 79,
  225, 103, 296, 175, 516, 82, 197, 173, 203, 221, 206, 239, 28, 170, 288, 195, 291, 201, 395, 319, 534, 8, 535, 280, 336, 263, 43, 264, 340, 337, 519, 50, 531, 537, 336, 220, 9, 200, 318, 260,
  0, 519, 50, 531, 538, 103, 200, 318, 0, 370, 251, 222, 205, 227, 253, 33, 202, 41, 248, 309, 317, 326, 315, 52, 539, 228, 22, 52, 266, 332, 182, 200, 318, 0, 429, 138, 267, 271, 427, 46,
  472, 60, 139, 185, 161, 187, 30, 540, 317, 240, 82, 34, 52, 266, 218, 9, 200, 318, 0, 365, 111, 366, 189, 77, 333, 68, 183, 108, 23, 309, 203, 33, 204, 146, 49, 539, 228, 127, 37, 241,
  115, 396, 191, 6, 32, 19, 112, 31, 192, 119, 39, 131, 41, 134, 43, 7, 541, 9, 200, 318, 15, 80, 0, 372, 311, 368, 161, 365, 111, 366, 189, 536, 232, 224, 101, 538, 103, 17, 98, 228,
  309, 51, 312, 195, 79, 295, 173, 92, 273, 89, 261, 77, 333, 535, 280, 336, 263, 43, 264, 340, 337, 519, 50, 55, 334, 537, 220, 147, 219, 153, 267, 157, 53, 123, 35, 203, 83, 14, 84, 198,
  175, 207, 241, 28, 170, 540, 317, 52, 314, 282, 159, 26, 162, 264, 139, 429, 228, 127, 37, 241, 115, 377, 237, 6, 32, 19, 112, 421, 198, 119, 39, 131, 41, 143, 49, 7, 42, 396, 191, 134,
  193, 31, 542, 335, 51, 138, 8, 15, 80, 0, 365, 111, 366, 189, 153, 267, 147, 219, 536, 232, 295, 173, 89, 261, 78, 11, 157, 53, 166, 59, 2, 12, 429, 228, 70, 187, 73, 247, 79, 337,
  127, 37, 241, 115, 531, 220, 19, 112, 123, 35, 203, 83, 131, 41, 6, 32, 14, 84, 377, 237, 376, 301, 119, 39, 198, 175, 207, 241, 39, 238, 7, 42, 28, 170, 324, 299, 134, 193, 421, 198,
  49, 296, 31, 190, 143, 49, 247, 121, 251, 117, 433, 47, 20, 118, 8, 44, 243, 185, 138, 183, 30, 543, 51, 138, 200, 318, 15, 80, 0, 372, 311, 541, 9, 536, 232, 224, 101, 538, 103, 17,
  98, 228, 309, 51, 312, 195, 79, 295, 173, 89, 261, 147, 219, 156, 333, 542, 335, 55, 336, 340, 265, 43, 262, 321, 221, 36, 222, 204, 85, 14, 82, 206, 239, 534, 194, 141, 45, 288, 171, 28,
  174, 293, 205, 33, 202, 145, 47, 529, 186, 8, 48, 140, 544, 195, 334, 50, 138, 8, 200, 318, 172, 0, 141, 45, 288, 171, 28, 174, 293, 205, 33, 202, 145, 47, 8, 48, 100, 25, 140, 187,
  443, 22, 529, 337, 102, 59, 105, 137, 55, 332, 449, 270, 165, 57, 164, 61, 10, 545, 185, 336, 194, 50, 8, 200, 318, 0, 69, 11, 243, 119, 2, 12, 517, 246, 73, 546, 247, 244, 8, 78,
  272, 0, 374, 353, 366, 189, 259, 133, 313, 211, 525, 26, 110, 129, 117, 351, 21, 130, 57, 354, 255, 191, 304, 193, 31, 547, 191, 119, 32, 240, 246, 0, 133, 41, 255, 131, 454, 297, 426, 548,
  193, 244, 8, 78, 272, 0, 374, 353, 546, 247, 40, 242, 257, 129, 256, 133, 304, 355, 21, 130, 57, 350, 111, 29, 117, 27, 5, 30, 525, 210, 114, 549, 119, 191, 246, 194, 50, 80, 0, 255,
  131, 133, 41, 246, 197, 426, 296, 32, 198, 135, 39, 323, 237, 307, 241, 7, 42, 39, 238, 547, 32, 121, 37, 206, 83, 122, 219, 125, 225, 14, 84, 418, 55, 204, 223, 9, 52, 36, 220, 148,
  550, 118, 194, 50, 8, 246, 318, 200, 0, 517, 336, 440, 47, 442, 187, 529, 551, 194, 50, 200, 318, 15, 80, 0, 372, 311, 366, 189, 541, 9, 536, 232, 224, 101, 538, 103, 17, 98, 228, 309,
  51, 312, 195, 79, 92, 273, 522, 245, 546, 247, 548, 193, 31, 190, 549, 119, 550, 552, 138, 200, 318, 15, 80, 0, 541, 9, 536, 232, 295, 173, 543, 51, 551, 194, 288, 171, 544, 334, 28, 174,
  518, 46, 293, 205, 145, 203, 33, 553, 200, 318, 15, 80, 0, 372, 311, 366, 189, 536, 232, 295, 173, 224, 101, 92, 273, 538, 103, 17, 98, 228, 309, 51, 312, 195, 79, 541, 9, 552, 138, 267,
  271, 427, 46, 99, 23, 142, 197, 145, 203, 33, 204, 293, 175, 28, 170, 288, 195, 551, 50, 32, 198, 147, 219, 153, 267, 156, 333, 247, 121, 44, 268, 422, 180, 154, 53, 163, 59, 299, 229, 539,
  182, 469, 60, 242, 117, 475, 12, 161, 187, 20, 118, 73, 247, 433, 191, 249, 245, 31, 192, 548, 554, 197, 244, 184, 60, 266, 224, 26, 210, 22, 44, 0, 365, 111, 366, 189, 142, 47, 246, 119,
  8, 48, 100, 25, 140, 187, 4, 20, 30, 182, 101, 57, 242, 117, 10, 58, 20, 120, 163, 269, 250, 247, 253, 301, 44, 270, 40, 242, 301, 181, 257, 129, 311, 207, 386, 227, 34, 208, 37, 228,
  113, 29, 241, 115, 5, 30, 19, 112, 112, 133, 131, 41, 21, 130, 255, 191, 261, 299, 31, 192, 49, 296, 134, 43, 135, 39, 7, 555, 131, 40, 300, 0, 366, 189, 255, 191, 261, 299, 31, 192,
  49, 296, 134, 43, 135, 39, 7, 556, 242, 130, 300, 116, 244, 0, 40, 246, 379, 119, 250, 121, 20, 557, 130, 300, 116, 244, 109, 0, 371, 305, 237, 307, 50, 302, 115, 27, 232, 211, 556, 242,
  257, 129, 311, 207, 21, 132, 34, 208, 112, 31, 113, 29, 5, 558, 51, 8, 109, 238, 220, 22, 198, 44, 260, 0, 371, 305, 365, 111, 237, 307, 50, 302, 115, 27, 232, 211, 150, 225, 153, 267,
  531, 336, 79, 13, 167, 61, 2, 10, 69, 185, 72, 245, 554, 197, 32, 194, 245, 117, 305, 237, 39, 240, 325, 301, 557, 130, 555, 40, 131, 113, 19, 114, 241, 229, 37, 226, 151, 53, 386, 180,
  469, 270, 301, 559, 33, 228, 50, 220, 0, 122, 219, 125, 225, 36, 222, 37, 226, 149, 55, 151, 53, 9, 560, 237, 131, 8, 198, 44, 0, 261, 299, 258, 245, 305, 195, 323, 297, 32, 196, 49,
  300, 142, 47, 246, 119, 253, 121, 8, 48, 20, 116, 140, 187, 242, 183, 248, 243, 30, 184, 40, 246, 69, 11, 73, 13, 2, 561, 131, 50, 8, 238, 220, 198, 44, 0, 365, 111, 560, 237, 39,
  240, 130, 37, 325, 301, 555, 40, 120, 35, 131, 113, 6, 32, 19, 114, 559, 228, 241, 562, 244, 186, 300, 130, 8, 109, 0, 557, 116, 242, 183, 248, 243, 30, 184, 40, 246, 69, 11, 73, 13,
  2, 563, 245, 8, 210, 280, 0, 72, 11, 312, 209, 2, 12, 34, 206, 76, 283, 314, 279, 46, 564, 300, 244, 130, 8, 109, 198, 44, 0, 557, 116, 562, 186, 245, 195, 140, 49, 32, 196, 8,
  46, 142, 565, 8, 109, 280, 238, 220, 22, 198, 44, 260, 0, 232, 211, 558, 51, 561, 131, 563, 245, 564, 300, 253, 121, 262, 133, 325, 241, 21, 128, 39, 236, 257, 243, 305, 195, 40, 246, 32,
  196, 73, 13, 142, 47, 246, 119, 2, 10, 8, 48, 20, 116, 69, 185, 140, 187, 242, 183, 30, 566, 49, 60, 182, 22, 0, 100, 25, 140, 187, 4, 20, 30, 184, 101, 57, 160, 59, 10, 567,
  109, 280, 260, 238, 220, 22, 198, 44, 0, 365, 111, 565, 8, 68, 183, 71, 243, 74, 279, 77, 333, 46, 282, 337, 265, 43, 262, 339, 335, 55, 336, 167, 61, 566, 49, 8, 46, 142, 197, 381,
  118, 32, 194, 305, 237, 39, 240, 130, 37, 325, 301, 379, 130, 555, 40, 120, 35, 131, 113, 6, 32, 19, 114, 125, 225, 241, 229, 37, 226, 559, 50, 151, 53, 386, 180, 153, 267, 469, 270, 301,
  568, 318, 15, 80, 0, 372, 311, 367, 89, 536, 232, 295, 173, 224, 101, 189, 77, 92, 273, 89, 261, 553, 200, 144, 45, 220, 99, 291, 171, 308, 315, 17, 102, 28, 174, 52, 316, 229, 313, 198,
  85, 290, 199, 108, 23, 51, 308, 14, 82, 194, 75, 203, 221, 206, 239, 13, 78, 187, 91, 193, 277, 15, 86, 45, 274, 208, 105, 234, 107, 342, 281, 18, 108, 567, 569, 238, 198, 22, 44, 15,
  80, 0, 370, 251, 372, 311, 367, 89, 536, 232, 189, 77, 224, 101, 568, 318, 327, 253, 41, 248, 226, 99, 17, 102, 229, 313, 51, 308, 194, 75, 13, 78, 187, 91, 15, 86, 208, 105, 92, 273,
  193, 277, 45, 274, 234, 107, 18, 108, 232, 211, 342, 281, 295, 173, 89, 261, 567, 220, 203, 83, 321, 263, 14, 84, 43, 264, 198, 175, 207, 241, 337, 283, 28, 170, 39, 236, 46, 278, 288, 195,
  74, 9, 32, 196, 563, 245, 560, 131, 142, 47, 246, 119, 564, 300, 8, 48, 253, 121, 140, 187, 20, 116, 242, 183, 248, 243, 30, 184, 40, 246, 69, 11, 73, 13, 2, 570, 198, 22, 44, 15,
  80, 0, 536, 232, 295, 173, 569, 238, 206, 83, 306, 197, 14, 84, 32, 194, 198, 175, 288, 171, 28, 571, 199, 44, 204, 172, 0, 143, 49, 290, 175, 8, 46, 28, 170, 145, 203, 291, 201, 33,
  572, 8, 237, 118, 186, 198, 44, 109, 280, 0, 232, 211, 563, 245, 560, 131, 562, 300, 253, 121, 20, 116, 242, 183, 248, 243, 30, 184, 40, 246, 69, 11, 73, 13, 2, 573, 82, 171, 44, 15,
  80, 0, 370, 251, 372, 311, 367, 89, 368, 161, 536, 232, 295, 173, 568, 318, 310, 205, 571, 199, 288, 195, 32, 196, 246, 119, 283, 163, 26, 158, 263, 135, 570, 22, 105, 137, 22, 138, 267, 271,
  99, 47, 8, 48, 140, 187, 102, 59, 189, 77, 224, 101, 327, 253, 41, 248, 226, 99, 17, 102, 229, 313, 51, 308, 194, 75, 13, 78, 187, 91, 15, 86, 208, 105, 92, 273, 193, 277, 45, 274,
  234, 107, 18, 108, 342, 281, 89, 261, 14, 84, 421, 236, 204, 223, 572, 8, 74, 279, 77, 333, 46, 282, 337, 265, 43, 262, 321, 221, 339, 335, 36, 218, 55, 336, 147, 51, 158, 55, 167, 61,
  9, 52, 10, 56, 154, 269, 162, 267, 44, 574, 9, 220, 238, 118, 139, 58, 280, 260, 0, 365, 111, 366, 189, 267, 271, 71, 243, 74, 279, 77, 333, 46, 282, 337, 265, 43, 262, 339, 335, 55,
  336, 158, 55, 167, 61, 10, 56, 162, 267, 422, 180, 44, 268, 299, 229, 154, 53, 9, 50, 147, 219, 150, 225, 36, 222, 37, 226, 124, 37, 126, 35, 240, 113, 6, 32, 19, 114, 119, 39, 128,
  237, 132, 43, 7, 40, 39, 240, 133, 191, 136, 299, 325, 301, 31, 192, 49, 296, 256, 133, 251, 117, 260, 129, 20, 120, 21, 130, 250, 247, 258, 245, 40, 575, 171, 44, 15, 80, 0, 370, 251,
  372, 311, 367, 89, 368, 161, 568, 318, 283, 163, 26, 158, 263, 135, 536, 232, 295, 173, 310, 205, 571, 199, 570, 22, 105, 137, 22, 138, 267, 271, 99, 47, 8, 48, 140, 187, 102, 59, 189, 77,
  224, 101, 327, 253, 41, 248, 226, 99, 17, 102, 229, 313, 51, 308, 194, 75, 13, 78, 187, 91, 15, 86, 208, 105, 92, 273, 193, 277, 45, 274, 234, 107, 18, 108, 232, 211, 342, 281, 89, 261,
  288, 195, 32, 196, 246, 119, 306, 239, 573, 82, 203, 221, 574, 9, 563, 245, 572, 237, 39, 240, 325, 301, 564, 130, 561, 50, 153, 267, 156, 333, 531, 336, 422, 180, 44, 268, 79, 13, 299, 229,
  154, 53, 2, 10, 475, 183, 69, 185, 30, 576, 51, 8, 220, 186, 139, 260, 0, 267, 271, 153, 267, 156, 333, 531, 336, 422, 180, 44, 268, 79, 13, 299, 229, 154, 53, 2, 10, 475, 183, 69,
  185, 30, 577, 8, 238, 220, 186, 139, 198, 44, 109, 280, 260, 0, 232, 211, 563, 245, 576, 51, 561, 131, 564, 300, 325, 241, 39, 236, 305, 195, 572, 118, 32, 196, 246, 578, 44, 15, 80, 0,
  368, 161, 370, 251, 372, 311, 367, 89, 536, 232, 189, 77, 224, 101, 568, 318, 327, 253, 41, 248, 226, 99, 17, 102, 229, 313, 51, 308, 194, 75, 13, 78, 187, 91, 15, 86, 208, 105, 92, 273,
  193, 277, 45, 274, 234, 107, 18, 108, 342, 281, 283, 163, 26, 158, 263, 135, 310, 205, 295, 173, 89, 261, 571, 199, 570, 22, 99, 47, 102, 59, 105, 137, 8, 48, 22, 138, 140, 187, 575, 171,
  28, 174, 198, 85, 14, 82, 203, 221, 206, 239, 577, 8, 68, 183, 574, 118, 389, 579, 9, 83, 58, 46, 139, 182, 280, 260, 0, 206, 239, 203, 221, 267, 271, 74, 279, 77, 333, 574, 118, 46,
  282, 243, 185, 389, 198, 337, 265, 30, 186, 307, 241, 43, 262, 161, 61, 39, 236, 339, 335, 10, 56, 128, 33, 55, 336, 162, 267, 158, 55, 422, 180, 44, 268, 299, 229, 154, 53, 9, 50, 147,
  219, 150, 225, 36, 222, 37, 226, 124, 37, 126, 35, 6, 580, 187, 32, 8, 220, 58, 139, 0, 267, 271, 70, 13, 161, 61, 2, 10, 10, 56, 78, 335, 162, 267, 165, 333, 55, 336, 422, 180,
  44, 268, 158, 55, 299, 229, 154, 53, 9, 50, 147, 219, 150, 225, 36, 222, 37, 226, 124, 37, 126, 35, 6, 581, 199, 244, 8, 238, 220, 58, 139, 182, 0, 247, 121, 307, 241, 39, 236, 128,
  33, 580, 187, 30, 184, 69, 11, 243, 119, 2, 12, 20, 116, 73, 247, 248, 243, 40, 582, 186, 118, 244, 8, 238, 220, 139, 182, 109, 260, 0, 365, 111, 30, 184, 576, 51, 69, 11, 2, 12,
  73, 247, 40, 242, 248, 117, 20, 120, 253, 301, 562, 130, 261, 299, 555, 40, 49, 296, 120, 35, 131, 113, 323, 237, 19, 114, 39, 240, 241, 229, 130, 37, 559, 33, 6, 583, 83, 58, 46, 139,
  182, 109, 280, 260, 0, 365, 111, 232, 211, 203, 221, 206, 239, 579, 9, 563, 245, 581, 199, 389, 119, 582, 186, 161, 61, 244, 121, 580, 32, 10, 56, 20, 116, 119, 39, 125, 225, 128, 237, 162,
  267, 251, 297, 39, 240, 422, 180, 325, 301, 299, 229, 49, 298, 37, 226, 136, 41, 240, 113, 7, 42, 19, 114, 132, 584, 220, 244, 8, 222, 58, 139, 194, 182, 109, 260, 0, 36, 218, 122, 33,
  580, 187, 30, 184, 69, 11, 243, 119, 2, 12, 582, 238, 73, 247, 306, 197, 40, 242, 32, 198, 248, 117, 247, 121, 20, 585, 185, 132, 244, 8, 171, 82, 0, 69, 11, 243, 119, 2, 12, 73,
  247, 40, 242, 248, 117, 257, 129, 20, 120, 21, 130, 247, 199, 253, 301, 261, 299, 421, 236, 49, 296, 323, 586, 8, 171, 222, 82, 58, 139, 194, 182, 109, 280, 260, 0, 371, 305, 237, 307, 50,
  302, 115, 27, 232, 211, 563, 245, 584, 220, 321, 263, 43, 264, 337, 283, 340, 337, 46, 278, 314, 207, 34, 208, 113, 29, 5, 30, 112, 133, 585, 185, 30, 186, 70, 13, 161, 61, 2, 10, 10,
  56, 78, 335, 165, 333, 55, 587, 15, 80, 0, 370, 251, 372, 311, 367, 89, 89, 261, 92, 273, 536, 232, 189, 77, 224, 101, 295, 173, 568, 318, 109, 25, 327, 253, 41, 248, 226, 99, 17, 102,
  229, 313, 51, 308, 194, 75, 13, 78, 187, 91, 193, 277, 15, 86, 45, 274, 208, 105, 234, 107, 342, 281, 18, 108, 578, 44, 98, 21, 138, 183, 141, 195, 382, 138, 4, 22, 267, 271, 99, 47,
  102, 59, 583, 83, 14, 84, 198, 175, 204, 223, 28, 170, 586, 8, 74, 279, 77, 333, 46, 282, 337, 265, 43, 262, 321, 221, 339, 335, 36, 218, 55, 336, 147, 51, 158, 55, 167, 61, 9, 52,
  10, 56, 154, 269, 162, 267, 44, 588, 63, 284, 292, 258, 0, 171, 255, 174, 291, 42, 256, 48, 294, 330, 287, 346, 289, 47, 589, 71, 140, 214, 18, 0, 84, 17, 178, 143, 3, 14, 23, 144,
  587, 80, 272, 217, 199, 213, 35, 590, 69, 62, 148, 18, 0, 83, 15, 180, 147, 3, 16, 24, 150, 81, 65, 170, 67, 11, 591, 348, 361, 0, 360, 325, 334, 259, 97, 19, 498, 321, 53, 322,
  66, 5, 277, 149, 280, 155, 318, 215, 351, 293, 356, 347, 56, 344, 273, 141, 347, 285, 588, 63, 589, 71, 590, 69, 12, 72, 179, 145, 185, 157, 23, 142, 25, 152, 212, 95, 214, 93, 16, 96,
  61, 7, 219, 289, 1, 2, 47, 286, 62, 255, 330, 257, 42, 592, 287, 92, 4, 258, 0, 218, 95, 330, 257, 16, 96, 42, 254, 61, 7, 62, 3, 1, 593, 73, 323, 361, 0, 351, 293, 280,
  155, 277, 149, 66, 5, 591, 348, 349, 289, 334, 259, 182, 151, 185, 157, 24, 146, 25, 152, 168, 63, 214, 93, 592, 287, 47, 284, 329, 255, 344, 291, 42, 256, 48, 294, 172, 65, 176, 67, 11,
  594, 69, 323, 361, 0, 351, 293, 280, 155, 277, 149, 591, 348, 275, 145, 334, 259, 97, 19, 177, 141, 183, 153, 590, 62, 23, 142, 25, 156, 588, 284, 212, 95, 216, 97, 217, 93, 16, 595, 323,
  361, 0, 591, 348, 349, 289, 334, 259, 97, 19, 66, 5, 318, 215, 351, 293, 593, 73, 594, 69, 12, 70, 84, 17, 589, 140, 3, 14, 211, 93, 80, 63, 592, 287, 47, 284, 329, 255, 344, 291,
  42, 256, 48, 294, 172, 65, 176, 67, 11, 596, 285, 361, 0, 360, 325, 595, 323, 53, 320, 317, 213, 279, 153, 276, 147, 65, 3, 334, 259, 97, 19, 217, 93, 329, 255, 42, 256, 172, 65, 330,
  287, 496, 71, 497, 97, 495, 142, 16, 94, 212, 597, 361, 0, 97, 19, 334, 259, 360, 325, 591, 348, 349, 289, 595, 323, 53, 320, 276, 147, 279, 153, 350, 291, 596, 285, 47, 286, 345, 293, 48,
  294, 588, 63, 176, 67, 375, 68, 11, 64, 590, 148, 169, 598, 325, 212, 144, 346, 0, 319, 217, 357, 349, 35, 214, 56, 344, 271, 143, 273, 141, 23, 599, 287, 18, 92, 258, 284, 0, 597, 361,
  218, 95, 330, 257, 345, 293, 348, 347, 592, 4, 16, 96, 42, 254, 588, 63, 66, 323, 213, 145, 332, 357, 58, 358, 96, 17, 3, 14, 83, 69, 587, 80, 199, 213, 598, 325, 53, 320, 276, 147,
  279, 153, 350, 291, 355, 345, 375, 349, 56, 600, 212, 70, 142, 4, 348, 96, 18, 258, 0, 597, 361, 374, 353, 494, 145, 495, 152, 23, 140, 279, 321, 273, 345, 56, 346, 356, 323, 53, 324, 67,
  7, 319, 217, 1, 2, 35, 214, 62, 255, 200, 83, 42, 256, 333, 359, 58, 356, 95, 15, 3, 16, 87, 233, 90, 263, 93, 275, 476, 241, 493, 104, 462, 355, 513, 245, 499, 26, 57, 350, 117,
  601, 70, 154, 142, 4, 348, 96, 18, 258, 284, 0, 600, 212, 270, 141, 317, 321, 23, 144, 179, 73, 12, 68, 183, 153, 25, 156, 281, 325, 53, 322, 277, 149, 351, 293, 590, 62, 588, 602, 18,
  92, 284, 258, 0, 597, 361, 599, 287, 47, 288, 219, 97, 346, 295, 349, 349, 16, 94, 60, 5, 212, 143, 215, 155, 601, 70, 84, 17, 3, 14, 95, 357, 58, 358, 333, 257, 359, 323, 42, 254,
  62, 3, 1, 6, 67, 325, 53, 320, 276, 147, 350, 291, 496, 64, 48, 292, 175, 603, 321, 294, 66, 258, 0, 597, 361, 350, 291, 358, 357, 48, 292, 58, 358, 175, 65, 333, 257, 11, 62, 42,
  254, 171, 604, 325, 95, 19, 258, 0, 215, 155, 60, 5, 85, 73, 82, 67, 67, 7, 278, 151, 281, 157, 1, 2, 25, 152, 62, 255, 183, 69, 42, 256, 12, 70, 172, 65, 181, 149, 11, 62,
  24, 146, 168, 605, 323, 66, 258, 284, 0, 597, 361, 351, 293, 359, 359, 588, 63, 58, 356, 11, 64, 332, 255, 172, 257, 42, 606, 325, 92, 258, 284, 0, 602, 18, 85, 73, 82, 67, 278, 151,
  357, 349, 604, 95, 16, 96, 213, 145, 219, 289, 47, 286, 345, 293, 348, 347, 588, 63, 56, 344, 11, 64, 273, 141, 169, 149, 23, 142, 24, 146, 178, 71, 180, 69, 12, 607, 261, 46, 318, 200,
  198, 280, 78, 272, 0, 535, 9, 335, 279, 338, 333, 46, 282, 76, 13, 316, 211, 2, 10, 563, 245, 78, 335, 546, 247, 55, 336, 529, 186, 140, 49, 442, 118, 8, 44, 389, 182, 138, 608, 183,
  220, 260, 46, 318, 200, 8, 0, 427, 139, 138, 45, 159, 57, 8, 48, 100, 25, 140, 187, 443, 22, 529, 337, 102, 59, 105, 137, 531, 51, 10, 60, 449, 270, 164, 609, 246, 118, 334, 220, 260,
  46, 318, 200, 172, 8, 0, 427, 139, 442, 187, 529, 337, 531, 51, 544, 195, 550, 610, 105, 170, 19, 0, 367, 89, 372, 311, 94, 277, 91, 265, 88, 235, 208, 87, 233, 273, 15, 90, 45, 274,
  187, 79, 192, 77, 342, 281, 13, 74, 535, 9, 188, 231, 194, 309, 38, 232, 51, 312, 224, 101, 295, 173, 229, 103, 28, 174, 17, 98, 290, 199, 293, 205, 220, 201, 395, 319, 33, 202, 145, 47,
  607, 261, 43, 262, 321, 221, 339, 335, 608, 183, 389, 119, 609, 246, 313, 211, 546, 244, 563, 611, 228, 33, 138, 220, 0, 125, 225, 559, 50, 37, 226, 153, 267, 151, 53, 429, 612, 78, 318, 46,
  182, 8, 263, 104, 236, 218, 170, 82, 276, 0, 365, 111, 366, 189, 321, 221, 36, 222, 149, 55, 124, 37, 336, 281, 511, 275, 45, 272, 191, 75, 341, 279, 13, 76, 46, 282, 189, 233, 76, 13,
  316, 211, 2, 10, 563, 245, 69, 185, 30, 186, 140, 49, 161, 61, 8, 44, 98, 21, 144, 201, 423, 198, 427, 139, 307, 241, 39, 238, 129, 35, 324, 299, 6, 32, 119, 39, 611, 228, 241, 115,
  19, 112, 131, 41, 376, 301, 7, 42, 49, 296, 555, 131, 134, 193, 251, 117, 557, 109, 31, 190, 18, 106, 399, 208, 231, 613, 200, 98, 318, 46, 182, 220, 104, 236, 218, 170, 82, 276, 0, 365,
  111, 366, 189, 36, 222, 124, 37, 538, 103, 427, 139, 17, 100, 221, 203, 33, 204, 146, 49, 8, 44, 380, 198, 247, 121, 307, 241, 39, 238, 129, 35, 324, 299, 6, 32, 119, 39, 611, 228, 241,
  115, 19, 112, 131, 41, 376, 301, 7, 42, 49, 296, 555, 131, 134, 193, 251, 117, 31, 190, 20, 118, 243, 185, 249, 245, 30, 186, 557, 109, 70, 13, 18, 106, 231, 209, 234, 275, 400, 278, 45,
  272, 341, 614, 318, 46, 182, 260, 8, 263, 104, 236, 218, 170, 82, 276, 0, 372, 311, 371, 305, 365, 111, 321, 221, 36, 222, 124, 37, 336, 281, 612, 78, 195, 313, 51, 308, 228, 99, 613, 200,
  144, 45, 308, 315, 8, 48, 52, 316, 140, 187, 143, 199, 108, 23, 30, 184, 389, 119, 566, 60, 69, 11, 167, 337, 2, 12, 531, 51, 73, 247, 76, 283, 46, 278, 314, 207, 341, 273, 45, 274,
  234, 107, 18, 108, 232, 211, 237, 307, 567, 238, 563, 245, 34, 208, 50, 302, 129, 35, 40, 242, 113, 29, 115, 27, 6, 32, 248, 117, 257, 129, 5, 30, 559, 228, 20, 120, 112, 133, 241, 115,
  253, 301, 21, 130, 19, 112, 555, 40, 131, 615, 44, 46, 182, 260, 8, 36, 280, 220, 104, 276, 0, 371, 305, 365, 111, 8, 48, 140, 187, 143, 199, 30, 184, 389, 119, 69, 11, 2, 12, 73,
  247, 76, 283, 79, 337, 46, 278, 531, 51, 314, 207, 341, 273, 45, 274, 234, 107, 18, 108, 232, 211, 237, 307, 563, 245, 34, 208, 50, 302, 40, 242, 113, 29, 115, 27, 248, 117, 257, 129, 5,
  30, 20, 120, 112, 133, 253, 301, 21, 130, 561, 238, 555, 40, 129, 35, 131, 113, 6, 32, 19, 114, 559, 228, 241, 616, 186, 238, 118, 139, 182, 260, 8, 263, 104, 276, 0, 336, 281, 321, 221,
  30, 184, 69, 11, 2, 12, 76, 283, 46, 278, 341, 273, 45, 274, 234, 107, 18, 108, 232, 211, 582, 244, 563, 617, 46, 182, 260, 8, 263, 104, 236, 218, 170, 82, 276, 0, 373, 329, 321, 221,
  36, 222, 124, 37, 336, 281, 614, 318, 109, 25, 310, 205, 615, 44, 98, 21, 141, 195, 144, 201, 382, 138, 4, 22, 33, 202, 267, 271, 269, 331, 102, 59, 292, 173, 54, 326, 28, 174, 302, 177,
  290, 199, 389, 119, 32, 196, 306, 239, 390, 240, 325, 301, 616, 186, 161, 61, 244, 121, 10, 56, 20, 116, 162, 267, 251, 297, 44, 268, 49, 298, 154, 53, 136, 41, 417, 225, 391, 618, 238, 119,
  44, 198, 22, 182, 260, 8, 36, 280, 220, 104, 236, 276, 0, 365, 111, 567, 109, 39, 240, 18, 106, 325, 301, 231, 209, 234, 275, 45, 272, 341, 279, 46, 282, 316, 211, 34, 206, 311, 243, 379,
  130, 561, 50, 555, 40, 150, 225, 156, 333, 120, 35, 131, 113, 6, 32, 19, 114, 241, 229, 611, 138, 37, 226, 267, 271, 151, 53, 474, 619, 40, 116, 44, 198, 244, 8, 263, 104, 218, 82, 276,
  0, 321, 221, 36, 222, 124, 37, 336, 281, 376, 301, 555, 131, 564, 109, 556, 242, 18, 106, 311, 207, 231, 209, 234, 275, 34, 210, 45, 272, 316, 283, 341, 279, 46, 620, 198, 182, 260, 8, 263,
  104, 236, 218, 170, 82, 276, 0, 365, 111, 617, 46, 139, 185, 30, 186, 70, 13, 2, 10, 72, 245, 145, 203, 142, 197, 99, 23, 321, 221, 36, 222, 124, 37, 336, 281, 380, 45, 32, 194, 381,
  118, 245, 117, 618, 238, 129, 35, 6, 32, 125, 225, 619, 40, 131, 113, 19, 114, 241, 229, 559, 50, 611, 138, 37, 226, 156, 333, 267, 271, 151, 53, 474, 621, 228, 33, 232, 240, 60, 12, 184,
  54, 220, 82, 0, 125, 225, 559, 50, 37, 226, 156, 333, 151, 53, 479, 622, 182, 260, 8, 263, 104, 236, 218, 170, 82, 276, 0, 365, 111, 366, 189, 321, 221, 36, 222, 149, 55, 124, 37, 617,
  46, 139, 185, 30, 186, 70, 13, 161, 61, 2, 10, 72, 245, 620, 198, 290, 175, 307, 241, 28, 172, 39, 238, 295, 233, 129, 35, 324, 299, 6, 32, 119, 39, 621, 228, 241, 115, 19, 112, 131,
  41, 376, 301, 7, 42, 555, 131, 49, 296, 134, 193, 251, 117, 31, 190, 557, 109, 18, 106, 231, 209, 234, 275, 399, 278, 45, 272, 341, 623, 40, 244, 116, 263, 104, 218, 82, 276, 0, 321, 221,
  36, 222, 124, 37, 336, 281, 376, 301, 555, 131, 556, 242, 557, 109, 311, 207, 18, 106, 231, 209, 234, 275, 34, 210, 45, 272, 316, 283, 341, 279, 46, 624, 41, 183, 260, 36, 220, 0, 365, 111,
  120, 35, 131, 113, 6, 32, 19, 114, 125, 225, 241, 229, 559, 50, 611, 138, 37, 226, 156, 333, 531, 336, 267, 271, 151, 53, 475, 12, 79, 625, 211, 280, 104, 276, 0, 232, 109, 316, 283, 18,
  106, 46, 278, 234, 275, 341, 273, 45, 626, 260, 8, 263, 104, 236, 218, 170, 82, 276, 0, 336, 281, 625, 211, 563, 245, 321, 221, 36, 222, 124, 37, 622, 182, 242, 117, 624, 41, 623, 627, 40,
  275, 8, 263, 104, 236, 218, 170, 82, 276, 0, 372, 311, 373, 329, 511, 78, 195, 313, 51, 308, 228, 99, 234, 107, 18, 108, 339, 335, 626, 260, 338, 333, 55, 336, 167, 61, 336, 281, 625, 211,
  563, 245, 321, 221, 36, 222, 124, 37, 376, 301, 555, 131, 623, 116, 562, 186, 242, 183, 248, 243, 251, 297, 379, 119, 49, 298, 324, 239, 39, 240, 307, 199, 564, 44, 381, 47, 98, 21, 144, 201,
  613, 318, 109, 25, 382, 138, 4, 22, 269, 331, 102, 59, 54, 326, 580, 32, 10, 56, 302, 177, 125, 225, 162, 267, 391, 628, 41, 184, 60, 12, 332, 36, 220, 170, 82, 0, 365, 111, 368, 161,
  120, 35, 131, 113, 136, 299, 6, 32, 19, 114, 125, 225, 241, 229, 611, 138, 37, 226, 264, 163, 267, 271, 151, 53, 26, 158, 472, 22, 475, 183, 282, 315, 99, 47, 108, 317, 30, 186, 52, 318,
  140, 49, 244, 121, 310, 205, 8, 44, 141, 195, 144, 201, 33, 202, 292, 173, 28, 174, 290, 199, 32, 196, 474, 119, 390, 240, 20, 116, 325, 301, 251, 297, 49, 629, 8, 263, 104, 236, 218, 170,
  82, 276, 0, 372, 311, 373, 329, 336, 281, 625, 211, 321, 221, 36, 222, 124, 37, 339, 335, 563, 245, 626, 260, 335, 279, 338, 333, 46, 282, 55, 336, 76, 13, 167, 61, 2, 10, 69, 185, 628,
  41, 376, 301, 555, 131, 623, 116, 627, 275, 242, 183, 248, 243, 251, 297, 45, 272, 30, 186, 379, 119, 49, 298, 191, 75, 140, 49, 324, 239, 39, 240, 307, 199, 381, 47, 464, 232, 8, 44, 189,
  77, 98, 21, 144, 201, 13, 78, 195, 313, 51, 308, 228, 99, 613, 318, 109, 25, 382, 138, 4, 22, 269, 331, 102, 59, 54, 326, 580, 32, 10, 56, 302, 177, 125, 225, 162, 267, 391, 630, 139,
  180, 46, 60, 182, 0, 106, 25, 422, 266, 162, 57, 10, 58, 102, 23, 566, 49, 4, 20, 8, 44, 98, 631, 117, 82, 170, 298, 198, 0, 245, 195, 251, 297, 32, 196, 49, 300, 390, 240, 325,
  632, 121, 132, 298, 242, 0, 250, 247, 253, 301, 40, 244, 49, 296, 258, 131, 260, 129, 21, 633, 263, 52, 332, 10, 228, 198, 118, 0, 365, 111, 366, 189, 321, 221, 339, 335, 55, 336, 79, 13,
  158, 55, 2, 8, 9, 50, 71, 243, 147, 219, 150, 225, 36, 222, 37, 226, 124, 37, 126, 35, 240, 113, 6, 32, 19, 114, 119, 39, 128, 237, 132, 43, 7, 40, 133, 191, 136, 299, 31, 192,
  256, 133, 632, 121, 20, 116, 245, 195, 251, 297, 32, 196, 49, 300, 325, 241, 39, 238, 306, 634, 92, 284, 258, 66, 216, 0, 597, 361, 605, 323, 606, 325, 53, 320, 276, 147, 279, 153, 317, 213,
  350, 291, 355, 345, 358, 357, 603, 294, 35, 214, 58, 358, 346, 289, 271, 143, 333, 257, 47, 286, 42, 254, 218, 95, 348, 347, 171, 63, 16, 96, 56, 348, 213, 145, 375, 68, 23, 140, 177, 635,
  321, 284, 258, 66, 216, 0, 634, 92, 211, 141, 317, 213, 355, 345, 603, 294, 35, 214, 346, 289, 271, 143, 47, 286, 23, 144, 348, 347, 275, 349, 56, 636, 284, 258, 72, 66, 216, 0, 605, 323,
  634, 92, 59, 3, 214, 153, 635, 321, 53, 324, 67, 7, 278, 151, 281, 157, 1, 4, 25, 154, 63, 257, 184, 71, 42, 254, 12, 68, 171, 63, 180, 147, 11, 64, 24, 148, 169, 637, 325, 146,
  344, 92, 258, 19, 0, 85, 73, 278, 151, 357, 349, 604, 95, 24, 148, 56, 346, 16, 96, 181, 71, 274, 143, 213, 145, 12, 68, 23, 140, 177, 638, 258, 19, 216, 0, 597, 361, 85, 73, 82,
  67, 636, 284, 217, 93, 329, 255, 347, 345, 42, 256, 172, 65, 333, 359, 11, 62, 58, 356, 168, 147, 358, 321, 637, 325, 53, 322, 280, 155, 318, 215, 356, 347, 35, 212, 56, 348, 270, 141, 275,
  145, 23, 142, 178, 71, 212, 95, 12, 68, 16, 96, 183, 153, 216, 157, 25, 639, 323, 285, 72, 216, 0, 347, 345, 217, 93, 280, 155, 318, 215, 356, 347, 35, 212, 56, 348, 270, 141, 275, 145,
  23, 142, 178, 71, 212, 95, 12, 68, 16, 96, 183, 153, 216, 157, 25, 640, 69, 142, 156, 92, 0, 177, 141, 183, 153, 23, 144, 25, 154, 213, 97, 215, 95, 16, 641, 325, 285, 19, 0, 347,
  345, 344, 291, 217, 93, 85, 73, 82, 67, 278, 151, 281, 157, 352, 295, 357, 349, 48, 292, 56, 346, 274, 143, 640, 69, 175, 65, 12, 70, 11, 62, 181, 149, 168, 147, 24, 642, 285, 19, 216,
  0, 638, 258, 64, 7, 85, 73, 217, 93, 639, 323, 641, 325, 53, 320, 65, 3, 279, 153, 317, 213, 1, 4, 35, 214, 60, 95, 271, 143, 16, 96, 216, 157, 25, 154, 640, 69, 184, 71, 12,
  643, 71, 97, 346, 216, 0, 216, 157, 213, 145, 178, 143, 184, 155, 23, 140, 25, 152, 270, 213, 279, 321, 35, 214, 598, 325, 318, 323, 53, 644, 92, 346, 292, 94, 72, 66, 216, 0, 16, 96,
  216, 157, 643, 71, 12, 68, 180, 147, 183, 153, 640, 142, 25, 154, 271, 215, 280, 323, 35, 212, 317, 321, 53, 324, 278, 151, 352, 295, 24, 148, 48, 290, 169, 65, 174, 63, 11, 645, 325, 146,
  292, 66, 0, 278, 151, 352, 295, 24, 148, 48, 290, 169, 65, 174, 63, 11, 646, 321, 140, 346, 216, 0, 317, 213, 355, 345, 35, 214, 56, 348, 271, 143, 275, 145, 23, 647, 82, 80, 240, 194,
  46, 139, 0, 587, 15, 106, 25, 14, 84, 450, 232, 201, 217, 87, 17, 3, 18, 82, 67, 85, 73, 638, 258, 64, 7, 331, 289, 642, 285, 47, 286, 218, 95, 345, 293, 348, 347, 644, 92, 59,
  3, 211, 141, 214, 153, 1, 4, 66, 323, 646, 321, 53, 324, 281, 157, 645, 146, 25, 154, 180, 69, 184, 71, 12, 648, 287, 294, 17, 0, 597, 361, 96, 359, 58, 356, 332, 255, 81, 65, 330,
  257, 345, 293, 42, 258, 48, 290, 173, 67, 174, 63, 11, 649, 285, 140, 348, 156, 70, 0, 217, 93, 347, 345, 56, 346, 274, 143, 23, 144, 640, 69, 179, 73, 12, 650, 325, 17, 214, 0, 597,
  361, 96, 359, 58, 356, 332, 255, 84, 71, 67, 7, 281, 157, 319, 217, 352, 295, 357, 349, 35, 212, 270, 141, 648, 287, 649, 285, 47, 288, 331, 259, 42, 256, 606, 92, 63, 5, 59, 3, 1,
  651, 93, 292, 154, 148, 4, 70, 18, 0, 59, 3, 214, 153, 217, 285, 1, 6, 25, 156, 64, 259, 185, 73, 588, 63, 12, 68, 590, 652, 157, 323, 70, 18, 0, 66, 5, 277, 149, 280, 155,
  351, 293, 651, 93, 185, 73, 216, 97, 12, 68, 16, 94, 177, 141, 590, 62, 212, 143, 218, 287, 174, 291, 23, 144, 48, 294, 272, 217, 346, 289, 639, 285, 47, 653, 117, 41, 262, 46, 198, 139,
  0, 597, 361, 136, 299, 120, 35, 245, 195, 251, 297, 32, 196, 49, 300, 306, 239, 325, 241, 39, 236, 128, 33, 205, 81, 6, 36, 587, 15, 124, 223, 647, 82, 200, 215, 203, 221, 36, 218, 320,
  261, 43, 264, 91, 19, 3, 16, 81, 65, 84, 71, 96, 359, 58, 356, 358, 321, 650, 325, 53, 322, 66, 5, 277, 149, 280, 155, 351, 293, 651, 93, 652, 157, 25, 152, 183, 69, 12, 72, 182,
  151, 24, 146, 168, 63, 11, 66, 173, 259, 176, 295, 602, 284, 48, 290, 344, 654, 285, 150, 15, 0, 597, 361, 95, 357, 58, 358, 359, 323, 333, 257, 80, 63, 329, 255, 344, 291, 42, 258, 173,
  67, 11, 64, 169, 149, 175, 293, 24, 146, 48, 294, 276, 321, 352, 325, 53, 655, 70, 92, 15, 18, 0, 597, 361, 95, 357, 58, 358, 359, 323, 587, 80, 199, 213, 83, 69, 80, 63, 12, 72,
  494, 145, 182, 151, 654, 285, 602, 258, 173, 67, 331, 289, 11, 64, 47, 286, 169, 149, 348, 347, 24, 146, 598, 325, 276, 321, 53, 656, 287, 154, 92, 15, 0, 597, 361, 95, 357, 58, 358, 359,
  323, 587, 80, 199, 213, 218, 95, 348, 347, 16, 96, 213, 145, 216, 157, 598, 325, 25, 152, 53, 320, 279, 657, 284, 286, 92, 18, 0, 602, 258, 47, 288, 331, 658, 92, 15, 18, 0, 597, 361,
  95, 357, 58, 358, 359, 323, 333, 257, 655, 70, 184, 155, 656, 287, 657, 284, 329, 255, 654, 150, 42, 258, 278, 325, 64, 7, 53, 320, 65, 3, 279, 153, 1, 4, 25, 156, 60, 95, 216, 97,
  16, 659, 157, 289, 15, 0, 597, 361, 346, 295, 331, 259, 95, 357, 58, 358, 359, 323, 83, 69, 185, 73, 281, 325, 12, 70, 53, 320, 181, 149, 276, 147, 603, 66, 24, 150, 170, 660, 289, 15,
  18, 0, 597, 361, 658, 92, 214, 153, 95, 357, 58, 358, 359, 323, 587, 80, 199, 213, 219, 97, 349, 349, 659, 157, 25, 154, 184, 71, 494, 145, 495, 142, 274, 347, 56, 344, 598, 325, 355, 321,
  53, 661, 321, 346, 284, 152, 68, 62, 0, 276, 147, 350, 291, 355, 345, 375, 349, 56, 662, 18, 16, 0, 597, 361, 3, 14, 80, 63, 83, 69, 95, 357, 587, 80, 58, 358, 199, 213, 359, 323,
  658, 92, 214, 153, 217, 285, 660, 289, 47, 286, 348, 347, 661, 321, 53, 324, 281, 157, 598, 144, 25, 154, 494, 70, 184, 663, 41, 262, 10, 46, 198, 118, 139, 0, 366, 189, 374, 353, 133, 191,
  136, 299, 31, 192, 256, 133, 304, 355, 57, 350, 117, 27, 653, 117, 20, 120, 632, 242, 71, 9, 257, 129, 311, 207, 2, 12, 21, 130, 76, 283, 111, 29, 258, 245, 5, 30, 114, 211, 509, 105,
  34, 208, 473, 274, 315, 281, 93, 17, 46, 278, 335, 261, 43, 264, 91, 19, 662, 664, 86, 90, 0, 367, 89, 15, 665, 112, 114, 0, 365, 111, 19, 666, 158, 162, 0, 368, 161, 26, 667, 190,
  192, 0, 366, 189, 31, 668, 308, 312, 0, 372, 311, 51, 669, 350, 354, 0, 374, 353, 57, 670, 356, 358, 0, 597, 361, 58, 671, 323, 18, 0, 662, 16, 84, 71, 81, 65, 66, 5, 277, 149,
  280, 155, 351, 293, 652, 157, 651, 93, 25, 152, 183, 69, 12, 72, 182, 151, 24, 146, 168, 63, 11, 66, 173, 259, 176, 295, 602, 284, 48, 290, 344, 672, 18, 262, 0, 662, 16, 87, 233, 93,
  275, 96, 359, 670, 356, 358, 321, 671, 323, 53, 324, 650, 214, 200, 83, 476, 241, 493, 104, 462, 355, 513, 245, 669, 350, 499, 26, 117, 673, 325, 19, 0, 85, 73, 82, 67, 281, 157, 319, 217,
  641, 285, 638, 258, 331, 289, 47, 286, 218, 95, 345, 293, 348, 347, 645, 146, 644, 92, 180, 69, 214, 153, 12, 70, 25, 154, 184, 674, 105, 278, 276, 10, 0, 208, 87, 233, 273, 664, 90, 45,
  274, 187, 79, 342, 281, 535, 9, 46, 282, 2, 12, 76, 675, 36, 218, 40, 52, 228, 0, 417, 225, 37, 226, 126, 35, 240, 113, 6, 32, 665, 114, 119, 39, 132, 43, 7, 676, 49, 60, 198,
  118, 139, 182, 0, 381, 47, 630, 180, 299, 229, 267, 271, 140, 187, 566, 22, 30, 184, 102, 59, 69, 11, 10, 56, 162, 267, 165, 333, 44, 268, 154, 53, 633, 263, 663, 41, 672, 18, 91, 265,
  43, 260, 320, 219, 675, 36, 121, 43, 124, 223, 130, 241, 7, 38, 36, 220, 119, 33, 203, 83, 452, 195, 32, 196, 390, 170, 647, 80, 196, 677, 10, 52, 332, 194, 228, 46, 198, 118, 139, 0,
  32, 196, 306, 239, 633, 263, 663, 41, 672, 18, 91, 265, 43, 260, 320, 219, 675, 36, 124, 223, 130, 241, 36, 220, 39, 236, 203, 83, 205, 81, 647, 678, 37, 218, 238, 194, 46, 139, 0, 124,
  223, 130, 241, 36, 220, 39, 236, 203, 83, 205, 81, 647, 679, 60, 198, 118, 139, 182, 0, 381, 47, 267, 271, 106, 25, 630, 180, 299, 229, 676, 49, 8, 44, 98, 21, 141, 195, 4, 22, 32,
  196, 102, 59, 306, 239, 10, 56, 162, 267, 165, 333, 44, 268, 154, 53, 677, 10, 69, 185, 78, 335, 30, 186, 55, 336, 244, 121, 158, 55, 20, 116, 9, 50, 251, 297, 147, 219, 150, 225, 37,
  226, 126, 35, 678, 37, 675, 40, 6, 32, 136, 299, 128, 237, 49, 300, 39, 240, 325, 680, 194, 26, 260, 8, 263, 198, 118, 139, 182, 0, 90, 17, 662, 18, 94, 277, 336, 281, 679, 60, 161,
  187, 30, 184, 69, 11, 2, 12, 76, 283, 46, 278, 341, 273, 45, 274, 192, 77, 321, 221, 167, 337, 32, 196, 306, 239, 616, 104, 208, 87, 610, 170, 509, 210, 664, 90, 291, 201, 532, 318, 187,
  79, 395, 102, 13, 74, 229, 313, 194, 309, 668, 681, 41, 52, 228, 198, 118, 139, 182, 0, 679, 60, 161, 187, 30, 184, 69, 11, 381, 47, 120, 35, 133, 191, 663, 262, 667, 192, 90, 17, 321,
  221, 633, 332, 304, 355, 662, 18, 77, 9, 156, 51, 338, 261, 669, 350, 82, 67, 85, 73, 673, 325, 9, 54, 559, 33, 117, 27, 149, 223, 6, 36, 36, 218, 130, 241, 202, 81, 680, 194, 305,
  237, 39, 238, 206, 83, 14, 84, 201, 217, 638, 258, 642, 285, 64, 7, 331, 289, 47, 286, 218, 95, 345, 293, 348, 347, 644, 92, 59, 3, 211, 141, 1, 4, 646, 321, 66, 323, 53, 682, 239,
  300, 40, 52, 228, 0, 129, 35, 324, 299, 49, 296, 135, 39, 7, 42, 121, 37, 675, 218, 6, 32, 122, 683, 263, 8, 220, 260, 36, 170, 44, 46, 182, 0, 90, 17, 336, 281, 662, 18, 94,
  277, 610, 105, 615, 684, 262, 260, 0, 672, 18, 43, 264, 91, 685, 195, 52, 228, 198, 118, 139, 182, 0, 681, 41, 679, 60, 161, 187, 30, 184, 160, 59, 381, 47, 141, 45, 245, 117, 288, 171,
  305, 237, 20, 120, 253, 301, 682, 239, 39, 240, 130, 37, 675, 218, 122, 33, 320, 261, 6, 34, 123, 221, 684, 262, 336, 281, 683, 8, 574, 686, 52, 228, 198, 118, 139, 182, 0, 679, 60, 161,
  187, 30, 184, 69, 11, 381, 47, 685, 195, 32, 196, 677, 332, 306, 239, 77, 9, 338, 261, 2, 12, 684, 262, 76, 283, 90, 17, 336, 281, 662, 18, 46, 278, 94, 277, 341, 273, 616, 104, 45,
  274, 208, 87, 610, 170, 192, 77, 664, 90, 291, 201, 187, 79, 427, 318, 395, 102, 13, 74, 229, 313, 194, 309, 668, 687, 171, 333, 198, 118, 139, 182, 0, 338, 261, 684, 262, 90, 17, 662, 18,
  94, 277, 679, 60, 161, 187, 30, 184, 69, 11, 77, 9, 2, 12, 76, 283, 336, 281, 46, 278, 341, 273, 45, 274, 192, 77, 381, 47, 288, 195, 291, 201, 32, 196, 427, 318, 395, 102, 306, 239,
  229, 313, 616, 104, 668, 308, 208, 87, 194, 75, 664, 90, 13, 78, 187, 688, 228, 198, 118, 139, 182, 0, 679, 60, 167, 337, 161, 187, 686, 52, 148, 221, 151, 227, 157, 335, 37, 224, 55, 332,
  125, 33, 77, 9, 338, 261, 684, 262, 90, 17, 662, 18, 82, 67, 85, 73, 94, 277, 673, 325, 687, 171, 610, 105, 616, 238, 129, 35, 206, 83, 6, 36, 124, 223, 36, 218, 202, 81, 14, 84,
  201, 217, 638, 258, 642, 285, 64, 7, 331, 289, 47, 286, 218, 95, 345, 293, 348, 347, 644, 92, 59, 3, 211, 141, 1, 4, 646, 321, 66, 323, 53, 689, 198, 118, 139, 182, 0, 381, 47, 679,
  60, 161, 187, 167, 337, 688, 228, 127, 37, 152, 55, 299, 181, 422, 266, 153, 51, 9, 52, 148, 221, 157, 335, 55, 332, 77, 9, 338, 261, 687, 171, 684, 262, 683, 44, 90, 17, 141, 195, 662,
  18, 32, 196, 94, 277, 610, 105, 306, 239, 616, 690, 216, 19, 0, 673, 325, 85, 73, 82, 67, 638, 258, 642, 285, 64, 7, 331, 289, 47, 286, 218, 95, 345, 293, 348, 347, 644, 92, 59, 3,
  211, 141, 1, 4, 646, 321, 66, 323, 53, 691, 170, 8, 263, 174, 0, 90, 17, 662, 18, 690, 216, 201, 85, 94, 277, 28, 172, 610, 105, 197, 83, 14, 80, 202, 219, 205, 237, 629, 692, 104,
  8, 260, 118, 139, 182, 0, 689, 198, 307, 241, 684, 262, 90, 17, 662, 18, 690, 216, 201, 85, 290, 175, 691, 170, 196, 81, 14, 82, 206, 239, 39, 236, 128, 33, 88, 235, 294, 231, 38, 232,
  224, 101, 189, 77, 197, 173, 94, 277, 321, 221, 106, 25, 616, 186, 442, 246, 580, 58, 102, 23, 4, 20, 98, 45, 571, 204, 222, 103, 17, 98, 228, 309, 668, 312, 195, 79, 13, 74, 508, 272,
  191, 693, 8, 260, 118, 139, 182, 0, 684, 262, 90, 17, 662, 18, 88, 235, 336, 281, 689, 198, 247, 121, 20, 116, 245, 195, 290, 175, 691, 170, 291, 201, 294, 231, 38, 232, 189, 77, 692, 104,
  208, 87, 233, 273, 664, 90, 187, 79, 13, 74, 194, 309, 668, 312, 229, 103, 395, 319, 427, 46, 440, 246, 313, 211, 546, 244, 563, 694, 105, 9, 280, 0, 208, 87, 233, 273, 664, 90, 535, 78,
  187, 695, 232, 60, 54, 12, 332, 84, 234, 220, 296, 199, 139, 0, 307, 241, 290, 175, 264, 163, 666, 158, 263, 135, 106, 25, 431, 46, 38, 230, 139, 185, 294, 171, 28, 172, 197, 83, 14, 80,
  202, 219, 205, 237, 398, 37, 39, 238, 628, 41, 324, 299, 376, 301, 49, 696, 260, 118, 139, 182, 0, 689, 198, 247, 121, 20, 116, 251, 297, 290, 175, 106, 25, 684, 262, 90, 17, 321, 221, 336,
  281, 339, 335, 662, 18, 88, 235, 690, 216, 201, 85, 693, 8, 74, 279, 77, 333, 46, 282, 55, 336, 76, 13, 158, 55, 167, 61, 695, 232, 224, 101, 295, 173, 28, 170, 196, 81, 14, 82, 206,
  239, 574, 58, 102, 23, 189, 77, 4, 20, 98, 45, 571, 204, 222, 103, 17, 98, 228, 309, 668, 312, 195, 79, 535, 272, 13, 74, 191, 697, 78, 9, 76, 280, 0, 535, 272, 13, 74, 191, 698,
  204, 263, 118, 139, 182, 0, 696, 260, 320, 219, 321, 221, 36, 222, 124, 37, 689, 198, 307, 241, 204, 85, 290, 175, 247, 121, 20, 116, 251, 297, 90, 17, 662, 18, 88, 235, 338, 333, 335, 279,
  336, 281, 46, 282, 76, 13, 149, 55, 339, 335, 55, 336, 167, 61, 695, 232, 295, 173, 28, 170, 196, 81, 14, 82, 206, 239, 39, 236, 128, 33, 6, 34, 120, 41, 291, 201, 267, 271, 106, 25,
  571, 44, 33, 202, 98, 21, 145, 47, 4, 22, 630, 180, 102, 59, 299, 229, 10, 56, 675, 52, 162, 267, 154, 269, 44, 699, 263, 118, 139, 182, 0, 696, 260, 338, 333, 335, 279, 320, 219, 689,
  198, 247, 121, 20, 116, 251, 297, 245, 195, 290, 175, 90, 17, 321, 221, 336, 281, 339, 335, 662, 18, 36, 222, 46, 282, 55, 336, 88, 235, 149, 55, 204, 85, 76, 13, 316, 211, 167, 61, 695,
  232, 189, 77, 224, 101, 295, 173, 28, 170, 291, 201, 698, 204, 222, 103, 310, 319, 17, 98, 427, 46, 228, 309, 668, 312, 195, 79, 13, 74, 697, 9, 191, 273, 563, 245, 440, 246, 546, 700, 102,
  60, 100, 76, 200, 276, 278, 296, 194, 139, 0, 17, 98, 395, 319, 228, 309, 427, 46, 668, 312, 139, 185, 195, 79, 13, 74, 191, 273, 45, 274, 342, 281, 511, 104, 46, 282, 697, 9, 316, 211,
  524, 27, 509, 701, 60, 172, 118, 139, 182, 0, 696, 260, 320, 219, 699, 263, 672, 18, 690, 216, 201, 85, 689, 198, 290, 175, 28, 170, 196, 81, 14, 82, 203, 221, 36, 222, 124, 37, 307, 241,
  206, 239, 39, 236, 128, 33, 6, 34, 120, 41, 88, 235, 294, 231, 38, 232, 224, 101, 189, 77, 291, 201, 94, 277, 335, 279, 247, 121, 20, 116, 251, 297, 245, 195, 267, 271, 106, 25, 700, 102,
  222, 205, 571, 44, 33, 202, 98, 21, 145, 47, 4, 22, 630, 180, 102, 59, 299, 229, 10, 56, 675, 52, 162, 267, 154, 269, 44, 702, 172, 118, 139, 182, 0, 699, 263, 672, 18, 690, 216, 201,
  85, 696, 260, 338, 333, 320, 219, 689, 198, 307, 241, 290, 175, 28, 170, 196, 81, 14, 82, 203, 221, 206, 239, 36, 222, 39, 236, 124, 37, 149, 55, 128, 33, 6, 34, 120, 41, 701, 60, 167,
  337, 55, 334, 157, 53, 9, 50, 675, 228, 153, 267, 299, 181, 422, 703, 118, 139, 182, 0, 264, 163, 666, 158, 263, 135, 267, 271, 106, 25, 689, 198, 247, 121, 20, 116, 251, 297, 696, 260, 338,
  333, 699, 263, 672, 18, 88, 235, 690, 216, 201, 85, 702, 172, 295, 233, 431, 46, 99, 23, 139, 185, 4, 20, 30, 186, 101, 57, 70, 13, 161, 61, 10, 58, 163, 269, 166, 335, 44, 266, 55,
  336, 153, 51, 158, 55, 9, 52, 695, 220, 148, 704, 262, 191, 108, 337, 170, 173, 0, 295, 233, 197, 83, 672, 18, 406, 208, 610, 105, 231, 107, 18, 705, 332, 81, 53, 173, 60, 12, 298, 244,
  184, 0, 148, 221, 202, 219, 36, 222, 124, 37, 196, 171, 157, 335, 197, 83, 55, 336, 628, 41, 376, 301, 555, 131, 49, 296, 135, 39, 251, 117, 7, 42, 557, 109, 134, 193, 667, 190, 704, 262,
  90, 17, 662, 18, 94, 277, 610, 105, 623, 706, 81, 53, 173, 60, 12, 298, 244, 184, 0, 197, 83, 196, 171, 202, 219, 205, 237, 705, 332, 77, 9, 338, 261, 684, 262, 90, 17, 662, 18, 94,
  277, 610, 105, 629, 707, 18, 0, 662, 16, 672, 262, 90, 708, 235, 0, 707, 18, 88, 709, 265, 0, 707, 18, 91, 710, 277, 0, 707, 18, 94, 711, 216, 0, 707, 18, 690, 712, 85, 0, 711,
  216, 201, 713, 333, 173, 0, 708, 235, 707, 18, 712, 85, 710, 277, 197, 83, 14, 80, 205, 237, 202, 219, 295, 233, 38, 230, 294, 171, 610, 105, 77, 9, 338, 261, 629, 263, 684, 714, 266, 173,
  139, 182, 0, 712, 85, 713, 333, 703, 118, 243, 185, 249, 245, 252, 299, 30, 186, 70, 13, 161, 61, 197, 83, 14, 80, 706, 53, 295, 233, 140, 49, 267, 271, 422, 180, 299, 229, 477, 240, 474,
  198, 307, 715, 173, 139, 182, 0, 712, 85, 703, 118, 243, 185, 30, 186, 161, 61, 70, 13, 252, 299, 249, 245, 267, 271, 197, 83, 14, 80, 706, 53, 713, 333, 714, 266, 153, 51, 162, 57, 9,
  54, 10, 58, 152, 229, 102, 23, 472, 716, 82, 332, 139, 182, 0, 712, 85, 707, 18, 710, 277, 715, 173, 703, 118, 243, 185, 30, 186, 161, 61, 70, 13, 252, 299, 249, 245, 267, 271, 106, 25,
  14, 80, 196, 171, 202, 219, 28, 174, 610, 105, 290, 199, 389, 46, 631, 117, 99, 23, 4, 20, 101, 57, 10, 58, 163, 269, 166, 335, 44, 266, 55, 336, 153, 51, 158, 55, 9, 52, 148, 221,
  36, 222, 124, 37, 628, 41, 376, 301, 555, 131, 379, 242, 557, 109, 71, 9, 311, 207, 18, 106, 2, 10, 231, 209, 75, 281, 34, 210, 625, 717, 8, 300, 198, 104, 44, 50, 83, 12, 119, 0,
  710, 277, 246, 197, 32, 194, 245, 117, 206, 239, 203, 221, 249, 245, 2, 10, 561, 131, 75, 281, 379, 242, 557, 109, 625, 211, 311, 207, 18, 106, 34, 208, 231, 718, 81, 44, 50, 83, 172, 12,
  119, 0, 707, 18, 206, 239, 203, 221, 196, 171, 202, 219, 205, 237, 28, 174, 610, 105, 36, 222, 39, 240, 290, 199, 124, 37, 325, 301, 717, 8, 71, 243, 379, 130, 555, 40, 120, 35, 131, 113,
  6, 32, 665, 114, 559, 228, 241, 719, 198, 44, 50, 83, 12, 119, 0, 707, 18, 206, 239, 203, 221, 246, 197, 32, 194, 288, 171, 305, 237, 610, 105, 39, 240, 130, 37, 325, 301, 717, 8, 71,
  243, 379, 130, 555, 40, 120, 35, 131, 113, 6, 32, 665, 114, 559, 228, 241, 720, 267, 83, 172, 60, 12, 119, 139, 0, 708, 235, 710, 277, 206, 239, 249, 245, 106, 25, 153, 51, 162, 57, 10,
  58, 102, 23, 4, 20, 98, 45, 718, 81, 719, 198, 290, 175, 307, 241, 571, 204, 28, 170, 39, 236, 222, 103, 288, 195, 291, 201, 294, 231, 323, 297, 38, 232, 189, 77, 224, 101, 17, 98, 700,
  278, 228, 309, 74, 9, 341, 273, 668, 312, 195, 79, 546, 247, 548, 193, 549, 191, 667, 721, 55, 220, 332, 0, 149, 223, 158, 337, 36, 218, 55, 334, 320, 261, 339, 263, 684, 722, 332, 139, 182,
  0, 715, 173, 703, 118, 243, 185, 30, 186, 161, 61, 140, 49, 70, 13, 267, 271, 716, 82, 203, 221, 206, 239, 720, 267, 422, 180, 44, 268, 299, 229, 154, 53, 469, 22, 474, 198, 99, 47, 307,
  241, 8, 44, 39, 236, 141, 195, 128, 33, 721, 55, 9, 50, 147, 219, 150, 225, 678, 37, 37, 226, 6, 34, 126, 723, 139, 182, 0, 712, 85, 707, 18, 710, 277, 267, 271, 703, 118, 243, 185,
  30, 186, 70, 13, 161, 61, 715, 173, 722, 332, 77, 9, 165, 57, 338, 261, 10, 58, 684, 262, 163, 269, 44, 266, 720, 83, 14, 80, 196, 171, 202, 219, 205, 237, 610, 105, 629, 724, 82, 333,
  0, 712, 85, 707, 18, 710, 277, 338, 261, 684, 262, 77, 9, 14, 80, 196, 171, 202, 219, 205, 237, 610, 105, 629, 725, 119, 22, 104, 236, 36, 333, 182, 0, 710, 277, 724, 82, 206, 239, 39,
  240, 307, 199, 338, 261, 684, 262, 336, 281, 321, 221, 77, 9, 246, 197, 618, 44, 32, 194, 141, 726, 187, 46, 118, 244, 170, 198, 8, 138, 0, 140, 49, 442, 246, 8, 44, 98, 21, 144, 201,
  380, 202, 382, 319, 221, 101, 423, 232, 538, 103, 17, 98, 189, 77, 228, 309, 668, 312, 195, 79, 13, 74, 546, 272, 191, 727, 118, 170, 198, 36, 333, 182, 0, 707, 18, 710, 277, 338, 261, 684,
  262, 336, 281, 77, 9, 610, 105, 625, 211, 563, 245, 321, 221, 156, 51, 723, 139, 381, 47, 726, 187, 683, 44, 30, 184, 98, 21, 141, 195, 144, 201, 382, 319, 529, 337, 545, 728, 170, 236, 36,
  333, 182, 0, 707, 18, 724, 82, 206, 239, 39, 240, 307, 199, 610, 105, 727, 118, 389, 46, 725, 22, 99, 729, 104, 236, 36, 333, 182, 0, 708, 235, 710, 277, 728, 170, 294, 231, 38, 232, 224,
  101, 189, 77, 724, 82, 206, 239, 39, 240, 307, 199, 288, 195, 32, 196, 246, 119, 142, 47, 291, 201, 338, 261, 684, 262, 339, 335, 336, 281, 321, 221, 713, 173, 77, 9, 723, 139, 625, 211, 615,
  44, 563, 245, 98, 21, 382, 319, 609, 246, 538, 103, 17, 98, 228, 309, 668, 312, 195, 79, 13, 74, 546, 272, 191, 730, 236, 36, 333, 182, 0, 708, 235, 724, 82, 206, 239, 338, 261, 684, 262,
  339, 335, 336, 281, 321, 221, 713, 173, 77, 9, 39, 240, 307, 199, 728, 170, 288, 195, 291, 201, 294, 231, 32, 196, 38, 232, 142, 47, 246, 119, 189, 77, 729, 104, 208, 87, 233, 273, 664, 90,
  187, 79, 13, 74, 194, 309, 668, 312, 229, 103, 395, 319, 609, 246, 313, 211, 546, 244, 563, 731, 247, 105, 333, 0, 208, 87, 664, 90, 187, 79, 233, 273, 338, 261, 684, 262, 336, 281, 77, 9,
  313, 211, 546, 244, 563, 732, 105, 237, 333, 0, 707, 18, 710, 277, 305, 195, 205, 81, 156, 51, 77, 9, 208, 87, 233, 273, 610, 170, 664, 90, 45, 274, 291, 201, 187, 79, 192, 77, 13, 74,
  194, 309, 668, 312, 229, 103, 395, 319, 731, 247, 550, 118, 249, 245, 549, 191, 548, 193, 667, 733, 318, 100, 76, 200, 60, 184, 244, 210, 296, 194, 8, 0, 538, 103, 524, 27, 17, 98, 228, 309,
  668, 312, 195, 79, 13, 74, 525, 272, 191, 734, 119, 237, 333, 182, 0, 710, 277, 708, 235, 338, 261, 684, 262, 336, 281, 77, 9, 732, 105, 625, 211, 563, 245, 323, 297, 305, 195, 713, 173, 723,
  139, 243, 185, 246, 197, 30, 186, 32, 198, 161, 61, 290, 175, 28, 170, 291, 201, 294, 231, 38, 232, 189, 77, 224, 101, 733, 318, 310, 205, 382, 20, 571, 44, 98, 735, 319, 200, 36, 333, 182,
  0, 710, 277, 730, 236, 732, 105, 338, 261, 684, 262, 336, 281, 321, 221, 77, 9, 723, 139, 310, 205, 382, 20, 33, 202, 98, 45, 145, 47, 615, 736, 233, 60, 184, 318, 200, 244, 210, 296, 194,
  8, 0, 189, 77, 224, 101, 733, 737, 170, 36, 333, 182, 0, 730, 236, 734, 119, 713, 173, 28, 174, 727, 198, 290, 738, 36, 333, 182, 0, 710, 277, 708, 235, 338, 261, 684, 262, 336, 281, 156,
  51, 77, 9, 730, 236, 305, 195, 323, 297, 732, 105, 625, 211, 563, 245, 734, 119, 737, 170, 291, 201, 294, 231, 735, 319, 38, 232, 550, 246, 73, 13, 2, 10, 69, 185, 30, 186, 736, 60, 161,
  739, 318, 200, 233, 333, 182, 0, 710, 277, 338, 261, 684, 262, 336, 281, 77, 9, 724, 82, 206, 239, 738, 36, 130, 241, 39, 236, 732, 105, 625, 211, 563, 245, 734, 119, 323, 297, 305, 195, 156,
  51, 550, 246, 73, 13, 2, 10, 69, 185, 30, 186, 736, 60, 161, 740, 200, 233, 333, 182, 0, 710, 277, 338, 261, 684, 262, 336, 281, 77, 9, 724, 82, 206, 239, 738, 36, 130, 241, 39, 236,
  732, 105, 625, 211, 563, 245, 321, 221, 713, 173, 723, 139, 739, 318, 310, 205, 382, 20, 33, 202, 98, 45, 104, 135, 145, 47, 571, 199, 22, 136, 8, 48, 105, 23, 140, 187, 567, 109, 30, 184,
  18, 106, 69, 11, 234, 275, 2, 12, 473, 741, 201, 333, 182, 0, 710, 277, 338, 261, 684, 262, 336, 281, 77, 9, 724, 82, 206, 239, 738, 36, 130, 241, 39, 236, 732, 105, 625, 211, 563, 245,
  734, 119, 713, 173, 723, 139, 144, 45, 291, 171, 28, 174, 290, 199, 381, 47, 726, 187, 30, 184, 572, 109, 69, 11, 18, 106, 2, 12, 234, 275, 473, 742, 333, 182, 0, 710, 277, 708, 235, 723,
  139, 77, 9, 338, 261, 713, 173, 684, 262, 336, 281, 724, 82, 206, 239, 738, 36, 130, 241, 39, 236, 732, 105, 734, 119, 625, 211, 563, 245, 741, 201, 740, 233, 38, 230, 294, 171, 28, 174, 290,
  199, 293, 205, 381, 47, 726, 187, 384, 315, 33, 202, 30, 184, 309, 317, 69, 11, 52, 318, 2, 12, 382, 20, 473, 274, 98, 45, 234, 107, 572, 109, 18, 743, 13, 210, 244, 104, 332, 0, 709,
  265, 76, 283, 79, 337, 473, 274, 55, 334, 342, 281, 339, 263, 46, 278, 43, 260, 335, 744, 175, 187, 244, 200, 8, 170, 182, 0, 723, 139, 290, 199, 293, 205, 33, 202, 145, 47, 389, 119, 726,
  745, 116, 218, 173, 54, 120, 60, 184, 12, 210, 244, 104, 138, 0, 712, 85, 197, 83, 14, 80, 20, 118, 252, 299, 706, 53, 9, 50, 153, 267, 429, 228, 127, 37, 241, 115, 665, 112, 131, 41,
  376, 301, 555, 131, 379, 242, 557, 109, 311, 207, 18, 106, 34, 208, 231, 746, 232, 240, 296, 194, 82, 262, 174, 60, 12, 200, 8, 332, 0, 2, 10, 69, 185, 412, 319, 524, 27, 480, 747, 210,
  244, 200, 8, 170, 182, 0, 707, 18, 709, 265, 610, 105, 742, 333, 723, 139, 743, 13, 2, 10, 69, 185, 78, 335, 30, 186, 55, 336, 161, 61, 244, 121, 158, 55, 744, 175, 28, 172, 691, 263,
  197, 83, 289, 197, 43, 260, 320, 219, 745, 116, 245, 195, 251, 297, 32, 198, 307, 241, 746, 232, 295, 748, 202, 198, 46, 200, 170, 0, 33, 204, 380, 45, 146, 49, 8, 749, 20, 198, 46, 74,
  200, 170, 138, 0, 748, 202, 221, 101, 382, 319, 538, 103, 423, 232, 17, 98, 189, 77, 228, 309, 13, 78, 668, 312, 195, 750, 193, 128, 30, 0, 256, 133, 304, 355, 21, 130, 669, 350, 111, 29,
  117, 27, 5, 751, 244, 200, 8, 170, 182, 0, 707, 18, 709, 265, 710, 277, 712, 85, 610, 105, 742, 333, 723, 139, 747, 210, 114, 31, 313, 247, 625, 280, 40, 242, 75, 11, 336, 263, 342, 275,
  248, 117, 257, 129, 2, 12, 43, 260, 45, 272, 70, 187, 79, 337, 320, 219, 191, 75, 30, 184, 55, 334, 139, 47, 160, 59, 243, 119, 157, 53, 20, 120, 247, 199, 253, 301, 749, 20, 101, 57,
  104, 135, 10, 60, 22, 136, 164, 271, 266, 269, 44, 266, 153, 51, 9, 54, 152, 229, 721, 220, 750, 193, 667, 190, 133, 41, 675, 36, 682, 239, 130, 241, 39, 236, 203, 83, 205, 81, 14, 752,
  55, 300, 40, 335, 332, 0, 709, 265, 712, 85, 339, 263, 43, 260, 320, 219, 157, 53, 152, 229, 721, 220, 437, 36, 682, 239, 203, 83, 130, 241, 39, 236, 14, 80, 205, 753, 199, 274, 262, 245,
  170, 0, 290, 175, 307, 241, 28, 172, 197, 83, 295, 233, 513, 754, 40, 55, 198, 335, 118, 170, 332, 0, 709, 265, 721, 220, 203, 83, 339, 263, 43, 260, 320, 219, 157, 53, 437, 36, 752, 300,
  130, 241, 253, 121, 390, 197, 20, 116, 32, 194, 245, 755, 200, 8, 170, 182, 0, 709, 265, 710, 277, 742, 333, 723, 139, 751, 244, 72, 11, 249, 119, 258, 131, 2, 12, 70, 187, 76, 283, 79,
  337, 30, 184, 55, 334, 139, 47, 160, 59, 157, 53, 339, 263, 43, 260, 335, 279, 46, 280, 342, 275, 45, 272, 191, 75, 753, 199, 749, 20, 101, 57, 104, 135, 10, 60, 22, 136, 164, 271, 266,
  269, 44, 266, 153, 51, 9, 54, 721, 220, 203, 83, 754, 40, 133, 191, 136, 299, 667, 192, 631, 117, 256, 133, 20, 120, 632, 242, 21, 128, 257, 756, 298, 242, 132, 198, 118, 82, 170, 0, 631,
  117, 632, 121, 20, 757, 20, 24, 314, 138, 0, 382, 319, 4, 22, 52, 316, 108, 758, 335, 82, 8, 170, 182, 0, 712, 85, 707, 18, 710, 277, 709, 265, 610, 105, 14, 80, 202, 219, 205, 237,
  629, 263, 43, 260, 335, 279, 755, 200, 308, 315, 144, 45, 742, 333, 723, 139, 78, 11, 157, 53, 166, 59, 2, 12, 70, 187, 76, 283, 30, 184, 46, 280, 139, 47, 243, 119, 315, 209, 8, 48,
  100, 25, 143, 199, 757, 20, 101, 57, 104, 135, 10, 60, 22, 136, 164, 271, 266, 269, 44, 266, 153, 51, 9, 54, 754, 40, 133, 191, 136, 299, 667, 192, 256, 133, 756, 242, 257, 129, 311, 207,
  750, 30, 34, 210, 114, 759, 198, 130, 300, 11, 44, 8, 104, 182, 0, 710, 277, 69, 185, 30, 186, 140, 49, 8, 46, 75, 281, 625, 211, 72, 245, 381, 118, 564, 109, 379, 242, 18, 106, 311,
  207, 231, 209, 34, 760, 53, 82, 8, 170, 182, 0, 707, 18, 712, 85, 742, 333, 758, 335, 55, 336, 79, 13, 2, 10, 72, 245, 69, 185, 167, 61, 14, 80, 205, 237, 202, 219, 755, 200, 144,
  45, 610, 105, 148, 221, 36, 222, 124, 37, 628, 41, 376, 301, 555, 131, 759, 198, 290, 175, 307, 241, 28, 172, 39, 238, 706, 298, 324, 761, 82, 8, 170, 182, 0, 707, 18, 712, 85, 710, 277,
  755, 200, 144, 45, 610, 105, 742, 333, 723, 139, 14, 80, 202, 219, 205, 237, 758, 335, 55, 336, 79, 13, 158, 55, 167, 61, 2, 10, 69, 185, 72, 245, 75, 281, 30, 186, 625, 211, 244, 121,
  760, 53, 9, 50, 153, 267, 429, 228, 127, 37, 241, 115, 665, 112, 131, 41, 376, 301, 555, 131, 759, 198, 290, 175, 307, 241, 28, 172, 39, 238, 745, 116, 324, 299, 251, 297, 49, 762, 11, 40,
  198, 238, 44, 8, 104, 182, 0, 69, 185, 30, 186, 140, 49, 8, 46, 142, 197, 32, 194, 305, 237, 39, 240, 325, 301, 555, 131, 759, 763, 13, 54, 314, 44, 182, 0, 742, 333, 723, 139, 70,
  187, 79, 337, 30, 184, 55, 334, 139, 47, 160, 59, 157, 53, 8, 48, 9, 50, 100, 25, 153, 267, 757, 20, 420, 180, 429, 228, 299, 764, 8, 170, 182, 0, 707, 18, 610, 105, 742, 333, 723,
  139, 755, 200, 144, 45, 308, 315, 761, 82, 197, 173, 203, 221, 206, 239, 28, 174, 721, 55, 290, 199, 763, 13, 2, 10, 69, 185, 762, 40, 30, 186, 120, 35, 131, 113, 140, 49, 665, 114, 8,
  46, 241, 229, 142, 197, 611, 33, 32, 194, 6, 36, 305, 237, 130, 241, 39, 765, 51, 228, 138, 0, 150, 225, 153, 267, 37, 226, 429, 52, 151, 766, 83, 50, 47, 44, 12, 170, 182, 0, 197,
  173, 28, 174, 290, 199, 381, 118, 719, 767, 82, 40, 36, 47, 48, 9, 182, 0, 712, 85, 71, 243, 14, 80, 202, 219, 205, 237, 376, 301, 555, 131, 379, 119, 378, 239, 381, 198, 39, 240, 307,
  768, 198, 45, 280, 9, 170, 138, 0, 144, 201, 98, 21, 382, 319, 538, 103, 141, 195, 32, 196, 380, 202, 142, 47, 383, 232, 749, 74, 189, 77, 194, 309, 697, 78, 668, 312, 195, 769, 229, 239,
  82, 48, 9, 0, 712, 85, 14, 80, 202, 219, 127, 37, 241, 115, 665, 112, 131, 41, 376, 301, 555, 131, 378, 770, 220, 34, 218, 228, 138, 0, 611, 33, 36, 222, 6, 36, 124, 771, 52, 48,
  228, 182, 0, 723, 139, 765, 51, 742, 333, 9, 54, 155, 271, 449, 136, 105, 23, 472, 60, 103, 25, 161, 187, 4, 20, 30, 184, 98, 45, 139, 47, 8, 772, 48, 82, 228, 170, 182, 0, 712,
  85, 710, 277, 14, 80, 205, 237, 202, 219, 764, 8, 723, 139, 771, 52, 148, 221, 36, 222, 770, 34, 124, 37, 120, 41, 129, 239, 767, 47, 39, 240, 8, 44, 307, 199, 98, 21, 144, 201, 768,
  280, 749, 74, 342, 275, 191, 273, 45, 773, 75, 104, 0, 710, 277, 186, 87, 191, 273, 664, 90, 45, 274, 187, 79, 511, 774, 20, 46, 198, 24, 170, 138, 0, 707, 18, 610, 105, 773, 75, 757,
  314, 749, 200, 308, 775, 82, 228, 170, 182, 0, 723, 139, 765, 51, 764, 8, 71, 243, 742, 333, 772, 48, 100, 25, 140, 187, 143, 199, 30, 184, 139, 47, 160, 59, 243, 119, 774, 20, 101, 57,
  10, 60, 167, 337, 55, 334, 157, 53, 9, 54, 754, 40, 133, 191, 136, 299, 667, 192, 756, 132, 256, 776, 21, 46, 60, 182, 0, 98, 45, 101, 57, 8, 48, 10, 58, 566, 22, 102, 777, 20,
  46, 74, 198, 138, 170, 0, 749, 200, 774, 24, 144, 45, 100, 49, 8, 778, 46, 228, 170, 182, 0, 707, 18, 742, 333, 723, 139, 765, 51, 775, 82, 203, 221, 721, 55, 9, 52, 157, 335, 55,
  336, 167, 61, 197, 173, 28, 174, 290, 199, 610, 105, 773, 75, 776, 21, 777, 779, 228, 170, 182, 0, 742, 333, 723, 139, 765, 51, 775, 82, 197, 173, 203, 221, 28, 174, 721, 55, 290, 199, 9,
  52, 157, 335, 55, 336, 79, 13, 778, 46, 145, 203, 766, 44, 380, 780, 47, 170, 182, 0, 779, 228, 241, 115, 665, 112, 131, 41, 127, 37, 764, 8, 71, 243, 139, 185, 142, 197, 30, 186, 140,
  49, 767, 82, 197, 173, 206, 239, 28, 174, 290, 199, 381, 118, 32, 194, 305, 237, 39, 240, 325, 301, 555, 131, 379, 781, 21, 170, 182, 0, 780, 47, 779, 228, 152, 55, 742, 333, 723, 139, 104,
  135, 776, 60, 22, 136, 164, 271, 167, 337, 266, 269, 55, 334, 44, 266, 157, 53, 153, 51, 9, 782, 170, 182, 0, 707, 18, 712, 85, 723, 139, 610, 105, 764, 8, 773, 75, 779, 228, 780, 47,
  781, 21, 777, 198, 143, 49, 290, 175, 307, 241, 28, 172, 197, 83, 14, 80, 769, 239, 205, 237, 39, 783, 335, 105, 0, 710, 277, 709, 265, 78, 11, 339, 263, 674, 278, 43, 260, 335, 784, 199,
  46, 182, 0, 712, 85, 708, 235, 710, 277, 782, 170, 294, 231, 38, 232, 224, 101, 189, 77, 196, 81, 14, 82, 206, 239, 291, 201, 742, 333, 723, 139, 143, 49, 307, 241, 8, 44, 39, 236, 98,
  21, 128, 33, 382, 319, 538, 103, 17, 98, 228, 309, 668, 312, 195, 79, 13, 74, 191, 273, 773, 104, 45, 274, 342, 281, 694, 9, 783, 335, 55, 336, 79, 13, 529, 186, 2, 10, 72, 245, 548,
  193, 546, 247, 667, 190, 442, 118, 547, 785, 75, 46, 182, 0, 710, 277, 784, 199, 389, 119, 782, 170, 291, 201, 742, 333, 186, 87, 191, 273, 194, 309, 773, 104, 664, 90, 45, 274, 668, 312, 783,
  335, 187, 79, 342, 281, 229, 103, 55, 336, 694, 9, 395, 319, 79, 13, 529, 186, 2, 10, 442, 246, 72, 245, 546, 786, 46, 182, 0, 708, 235, 712, 85, 742, 333, 782, 170, 196, 81, 14, 82,
  203, 221, 721, 55, 294, 231, 38, 232, 224, 101, 189, 77, 291, 201, 723, 139, 785, 75, 13, 78, 195, 313, 668, 308, 228, 99, 17, 102, 538, 318, 382, 20, 104, 135, 776, 60, 22, 136, 164, 271,
  167, 337, 266, 269, 55, 334, 44, 266, 157, 53, 153, 51, 9, 787, 182, 0, 712, 85, 708, 235, 710, 277, 782, 170, 196, 81, 288, 195, 291, 201, 294, 231, 14, 82, 38, 232, 206, 239, 189, 77,
  224, 101, 786, 46, 139, 185, 142, 197, 145, 203, 30, 186, 32, 198, 33, 204, 70, 13, 307, 241, 222, 103, 39, 236, 17, 98, 128, 33, 228, 309, 668, 312, 195, 79, 13, 74, 191, 273, 773, 104,
  45, 274, 342, 281, 694, 9, 2, 10, 72, 245, 548, 193, 546, 247, 667, 190, 442, 118, 547, 788, 9, 0, 787, 182, 68, 789, 45, 0, 787, 182, 138, 790, 57, 0, 787, 182, 159, 791, 117, 0,
  787, 182, 242, 792, 46, 75, 0, 710, 277, 707, 18, 712, 85, 788, 9, 787, 182, 789, 45, 773, 104, 610, 170, 196, 81, 14, 82, 203, 221, 291, 201, 194, 309, 668, 312, 229, 103, 395, 319, 191,
  273, 45, 274, 342, 281, 186, 87, 664, 90, 187, 79, 608, 260, 8, 48, 607, 198, 143, 793, 75, 0, 707, 18, 712, 85, 791, 117, 788, 9, 186, 87, 191, 273, 773, 104, 664, 90, 610, 170, 187,
  79, 196, 81, 288, 195, 14, 82, 206, 239, 792, 46, 142, 197, 32, 198, 247, 121, 307, 241, 20, 118, 39, 236, 249, 245, 128, 33, 548, 193, 546, 247, 667, 190, 547, 794, 199, 77, 0, 708, 235,
  710, 277, 791, 117, 788, 9, 192, 275, 45, 272, 233, 105, 189, 233, 38, 230, 294, 171, 247, 121, 290, 175, 307, 241, 20, 118, 28, 172, 691, 263, 249, 245, 197, 83, 713, 333, 462, 355, 669, 350,
  117, 27, 500, 211, 743, 13, 2, 10, 480, 795, 240, 244, 236, 274, 232, 0, 708, 235, 712, 85, 710, 277, 788, 9, 45, 272, 233, 105, 38, 230, 294, 171, 39, 238, 206, 83, 14, 80, 724, 333,
  202, 219, 629, 263, 462, 355, 669, 350, 117, 27, 500, 211, 743, 13, 2, 10, 480, 796, 210, 332, 300, 36, 206, 244, 77, 0, 710, 277, 788, 9, 789, 45, 787, 182, 794, 199, 192, 275, 45, 272,
  233, 105, 743, 13, 34, 208, 231, 107, 18, 108, 564, 130, 555, 40, 120, 35, 131, 113, 6, 32, 665, 114, 125, 225, 241, 229, 37, 226, 151, 53, 386, 180, 475, 270, 301, 797, 332, 300, 36, 206,
  128, 244, 78, 0, 708, 235, 793, 75, 710, 277, 788, 9, 709, 265, 13, 76, 794, 199, 192, 275, 45, 272, 233, 105, 189, 233, 38, 230, 294, 171, 796, 210, 114, 31, 316, 283, 625, 280, 750, 193,
  501, 209, 75, 11, 336, 263, 667, 190, 2, 12, 43, 260, 133, 41, 459, 82, 70, 187, 79, 337, 320, 219, 203, 221, 55, 334, 721, 55, 157, 53, 166, 59, 675, 228, 9, 50, 299, 181, 153, 267,
  424, 798, 119, 246, 236, 78, 0, 793, 75, 789, 45, 710, 277, 13, 76, 794, 199, 192, 275, 45, 272, 233, 105, 189, 233, 249, 245, 40, 242, 257, 129, 311, 207, 795, 240, 130, 37, 325, 301, 797,
  332, 156, 51, 338, 261, 724, 82, 684, 262, 719, 12, 336, 281, 473, 210, 625, 799, 244, 246, 236, 78, 22, 0, 793, 75, 791, 117, 789, 45, 710, 277, 798, 119, 20, 120, 253, 301, 13, 76, 794,
  199, 192, 275, 45, 272, 233, 105, 189, 233, 40, 242, 795, 240, 257, 129, 311, 207, 130, 37, 797, 332, 338, 261, 724, 82, 684, 262, 203, 221, 206, 239, 336, 281, 567, 109, 625, 211, 18, 106, 34,
  208, 231, 800, 41, 242, 121, 0, 133, 191, 136, 299, 667, 192, 632, 132, 256, 801, 40, 36, 335, 332, 218, 186, 118, 77, 0, 708, 235, 166, 59, 157, 53, 794, 199, 189, 233, 38, 230, 294, 171,
  754, 55, 675, 228, 9, 50, 299, 181, 153, 267, 424, 802, 41, 130, 121, 0, 133, 191, 800, 242, 667, 192, 257, 129, 256, 133, 21, 803, 246, 236, 78, 22, 0, 793, 75, 710, 277, 791, 117, 788,
  9, 709, 265, 13, 76, 192, 275, 45, 272, 341, 279, 798, 119, 442, 187, 20, 120, 253, 301, 799, 244, 72, 11, 258, 131, 2, 12, 76, 283, 79, 337, 46, 280, 336, 263, 43, 260, 320, 219, 338,
  333, 55, 334, 157, 53, 802, 41, 801, 36, 127, 229, 130, 241, 682, 239, 39, 804, 78, 47, 0, 793, 75, 788, 9, 791, 117, 787, 182, 789, 45, 142, 197, 99, 23, 13, 76, 189, 233, 192, 275,
  794, 199, 32, 194, 305, 237, 803, 246, 73, 13, 250, 121, 259, 133, 2, 10, 20, 118, 72, 245, 252, 299, 795, 240, 130, 37, 325, 301, 49, 296, 260, 129, 21, 130, 555, 40, 120, 35, 131, 113,
  6, 32, 665, 114, 125, 225, 241, 229, 37, 226, 151, 53, 386, 180, 301, 271, 475, 332, 156, 51, 724, 82, 719, 805, 333, 228, 33, 0, 156, 51, 724, 82, 559, 220, 203, 806, 41, 244, 36, 104,
  0, 787, 182, 120, 35, 131, 113, 133, 191, 6, 32, 665, 114, 667, 192, 125, 225, 241, 229, 37, 226, 151, 53, 386, 180, 301, 271, 805, 333, 475, 12, 73, 247, 743, 210, 40, 242, 114, 31, 257,
  129, 750, 807, 33, 228, 40, 36, 0, 122, 219, 125, 225, 675, 52, 37, 226, 151, 808, 131, 218, 210, 60, 50, 32, 40, 244, 36, 184, 0, 789, 45, 788, 9, 708, 235, 6, 34, 129, 239, 123,
  221, 555, 300, 561, 198, 325, 241, 376, 82, 290, 175, 39, 236, 454, 297, 197, 173, 28, 170, 305, 195, 571, 204, 291, 201, 294, 231, 310, 319, 736, 233, 38, 809, 133, 130, 210, 244, 104, 0, 791,
  117, 259, 247, 262, 301, 40, 242, 557, 109, 311, 207, 18, 106, 34, 208, 231, 810, 83, 12, 50, 119, 98, 0, 789, 45, 708, 235, 197, 173, 719, 198, 571, 204, 290, 175, 222, 103, 28, 170, 17,
  100, 294, 231, 224, 233, 38, 811, 228, 332, 119, 36, 47, 0, 788, 9, 710, 277, 712, 85, 804, 78, 187, 91, 664, 86, 208, 105, 249, 245, 806, 41, 252, 299, 195, 313, 668, 308, 228, 99, 139,
  185, 807, 33, 6, 34, 123, 221, 126, 227, 721, 55, 37, 224, 150, 51, 9, 52, 157, 335, 55, 336, 79, 13, 167, 61, 2, 10, 75, 281, 625, 211, 810, 83, 14, 80, 202, 219, 808, 131, 376,
  301, 809, 133, 49, 296, 21, 128, 260, 812, 50, 218, 54, 332, 119, 36, 79, 0, 788, 9, 710, 277, 187, 91, 664, 86, 208, 105, 249, 245, 806, 41, 252, 299, 195, 313, 668, 308, 228, 99, 9,
  52, 157, 335, 55, 336, 79, 13, 2, 10, 810, 83, 75, 281, 376, 301, 625, 211, 49, 296, 555, 131, 260, 129, 809, 133, 21, 813, 58, 266, 180, 22, 0, 790, 57, 10, 60, 420, 21, 103, 25,
  4, 814, 300, 210, 40, 298, 244, 104, 0, 49, 296, 555, 131, 260, 129, 809, 133, 21, 815, 218, 332, 119, 36, 47, 0, 710, 277, 791, 117, 789, 45, 708, 235, 788, 9, 811, 228, 299, 181, 152,
  55, 804, 78, 187, 91, 664, 86, 208, 105, 249, 245, 806, 41, 252, 299, 142, 197, 139, 185, 99, 23, 812, 50, 153, 267, 422, 139, 813, 58, 163, 269, 166, 335, 44, 270, 55, 336, 164, 61, 79,
  13, 2, 10, 75, 281, 625, 211, 814, 300, 137, 43, 253, 121, 325, 241, 376, 82, 7, 38, 745, 173, 206, 239, 135, 297, 39, 236, 305, 195, 32, 198, 290, 175, 571, 204, 28, 170, 291, 201, 294,
  231, 38, 232, 310, 319, 736, 816, 332, 119, 36, 47, 0, 712, 85, 804, 78, 195, 313, 668, 308, 228, 99, 811, 228, 152, 55, 815, 218, 147, 51, 202, 81, 9, 52, 14, 82, 157, 335, 810, 12,
  55, 336, 79, 817, 119, 36, 47, 0, 710, 277, 788, 9, 789, 45, 708, 235, 804, 78, 195, 313, 668, 308, 228, 99, 187, 91, 664, 86, 208, 105, 249, 245, 252, 299, 806, 41, 816, 332, 156, 51,
  338, 261, 713, 173, 724, 82, 684, 262, 203, 221, 206, 239, 810, 12, 336, 281, 73, 247, 625, 211, 40, 242, 814, 300, 257, 129, 262, 133, 21, 130, 561, 198, 290, 175, 571, 204, 28, 170, 222, 103,
  294, 231, 17, 100, 38, 232, 224, 818, 260, 13, 83, 198, 47, 0, 710, 277, 788, 9, 789, 45, 206, 239, 203, 221, 804, 78, 187, 91, 664, 86, 208, 105, 99, 23, 684, 262, 336, 281, 625, 211,
  563, 245, 567, 109, 473, 274, 18, 106, 234, 819, 13, 83, 50, 198, 47, 0, 203, 221, 79, 337, 818, 260, 338, 333, 721, 55, 55, 334, 9, 52, 157, 820, 83, 50, 121, 47, 0, 789, 45, 788,
  9, 710, 277, 250, 247, 247, 199, 804, 78, 187, 91, 664, 86, 208, 105, 203, 221, 206, 239, 561, 131, 819, 13, 2, 10, 72, 245, 75, 281, 40, 242, 625, 211, 257, 129, 809, 133, 21, 821, 11,
  300, 246, 36, 104, 0, 710, 277, 72, 245, 75, 281, 806, 41, 40, 242, 625, 211, 555, 131, 257, 129, 809, 133, 21, 822, 41, 121, 36, 104, 0, 806, 244, 802, 130, 258, 823, 332, 40, 336, 170,
  118, 36, 22, 0, 791, 117, 709, 265, 20, 120, 247, 199, 55, 334, 157, 53, 166, 59, 339, 263, 754, 55, 43, 260, 9, 50, 320, 219, 153, 267, 675, 228, 813, 180, 299, 824, 36, 47, 0, 791,
  117, 788, 9, 804, 78, 187, 91, 664, 86, 208, 105, 142, 197, 99, 23, 817, 119, 20, 120, 247, 199, 250, 247, 253, 301, 32, 194, 288, 171, 821, 11, 2, 12, 79, 337, 822, 41, 823, 332, 156,
  51, 724, 82, 820, 825, 12, 52, 228, 332, 0, 787, 182, 475, 270, 155, 55, 267, 139, 9, 50, 765, 826, 121, 47, 0, 712, 85, 824, 36, 130, 241, 127, 229, 124, 223, 121, 43, 804, 78, 187,
  91, 664, 86, 208, 105, 142, 197, 247, 199, 253, 301, 32, 194, 305, 237, 39, 238, 206, 83, 324, 299, 14, 80, 724, 333, 49, 296, 202, 219, 135, 39, 260, 129, 36, 220, 7, 40, 148, 53, 133,
  191, 802, 130, 667, 192, 258, 245, 750, 30, 114, 211, 743, 13, 825, 827, 12, 332, 47, 0, 791, 117, 712, 85, 826, 121, 20, 118, 824, 36, 127, 229, 124, 223, 804, 78, 195, 313, 668, 308, 228,
  99, 825, 52, 148, 221, 36, 218, 147, 51, 202, 81, 810, 83, 14, 828, 332, 47, 0, 791, 117, 826, 121, 20, 118, 249, 245, 824, 36, 130, 241, 121, 43, 804, 78, 187, 91, 664, 86, 208, 105,
  827, 12, 73, 247, 743, 210, 40, 242, 114, 31, 257, 129, 750, 193, 667, 190, 133, 41, 547, 32, 7, 38, 119, 829, 47, 0, 791, 117, 789, 45, 708, 235, 804, 78, 195, 313, 668, 308, 228, 99,
  826, 121, 20, 118, 828, 332, 156, 51, 713, 173, 724, 82, 810, 12, 819, 198, 290, 175, 571, 204, 28, 170, 222, 103, 294, 231, 17, 100, 38, 232, 224, 830, 48, 0, 829, 47, 789, 45, 8, 831,
  25, 0, 830, 48, 100, 832, 187, 0, 830, 48, 140, 833, 199, 0, 830, 48, 143, 834, 205, 0, 830, 48, 146, 835, 13, 333, 0, 833, 199, 789, 45, 793, 75, 710, 277, 788, 9, 156, 51, 724,
  82, 203, 221, 206, 239, 561, 131, 338, 261, 684, 262, 336, 281, 73, 247, 76, 283, 46, 278, 341, 273, 45, 274, 192, 77, 13, 78, 187, 91, 664, 86, 208, 105, 625, 211, 563, 245, 809, 133, 40,
  242, 21, 128, 257, 836, 104, 333, 0, 791, 117, 833, 199, 788, 9, 789, 45, 710, 277, 156, 51, 724, 82, 203, 221, 206, 239, 561, 131, 835, 13, 2, 10, 72, 245, 719, 119, 20, 120, 250, 247,
  40, 242, 257, 129, 21, 132, 338, 261, 684, 262, 336, 281, 625, 211, 809, 837, 105, 0, 710, 277, 793, 75, 208, 87, 233, 273, 664, 90, 45, 274, 187, 79, 192, 77, 13, 838, 333, 0, 837, 105,
  836, 839, 37, 218, 12, 0, 838, 333, 124, 223, 127, 229, 36, 220, 825, 52, 148, 840, 130, 210, 244, 0, 838, 333, 791, 117, 833, 199, 712, 85, 837, 105, 743, 13, 809, 133, 21, 128, 257, 243,
  40, 246, 556, 300, 250, 121, 325, 241, 20, 118, 246, 197, 32, 194, 305, 237, 39, 238, 206, 83, 14, 80, 202, 219, 839, 37, 806, 41, 376, 841, 40, 131, 12, 0, 788, 9, 789, 45, 833, 199,
  712, 85, 255, 191, 667, 192, 134, 43, 560, 237, 555, 300, 7, 38, 325, 241, 119, 33, 39, 238, 129, 35, 206, 83, 6, 36, 14, 80, 839, 218, 202, 842, 210, 244, 0, 712, 85, 837, 105, 788,
  9, 789, 45, 833, 199, 838, 333, 743, 13, 840, 130, 560, 237, 841, 40, 806, 36, 130, 241, 839, 218, 39, 238, 202, 81, 206, 83, 14, 843, 37, 236, 244, 0, 837, 105, 710, 277, 788, 9, 838,
  333, 842, 210, 313, 247, 40, 242, 257, 129, 114, 31, 750, 193, 667, 190, 255, 131, 21, 132, 262, 301, 625, 280, 75, 11, 2, 12, 79, 337, 55, 334, 157, 53, 133, 41, 127, 229, 130, 241, 682,
  239, 39, 844, 81, 244, 0, 709, 265, 837, 105, 710, 277, 788, 9, 838, 333, 831, 25, 829, 47, 833, 199, 842, 210, 625, 280, 75, 11, 2, 12, 79, 337, 55, 334, 157, 53, 114, 31, 313, 247,
  40, 242, 257, 129, 750, 193, 667, 190, 133, 41, 255, 131, 21, 132, 262, 301, 752, 55, 9, 50, 153, 267, 166, 59, 336, 263, 43, 260, 320, 219, 196, 171, 205, 237, 843, 37, 675, 228, 299, 181,
  422, 139, 420, 21, 774, 845, 244, 0, 710, 277, 837, 105, 788, 9, 709, 265, 712, 85, 838, 333, 833, 199, 829, 47, 793, 75, 834, 205, 842, 210, 114, 31, 313, 247, 625, 280, 40, 242, 75, 11,
  336, 263, 257, 129, 311, 207, 2, 12, 43, 260, 750, 193, 79, 337, 320, 219, 667, 190, 55, 334, 133, 41, 255, 131, 157, 53, 166, 59, 21, 132, 262, 301, 752, 55, 9, 50, 153, 267, 844, 81,
  14, 82, 203, 221, 36, 222, 124, 37, 675, 228, 797, 78, 299, 181, 195, 313, 422, 139, 420, 21, 668, 308, 382, 319, 777, 170, 228, 99, 291, 201, 33, 202, 538, 103, 221, 101, 17, 846, 11, 0,
  845, 244, 72, 847, 119, 0, 845, 244, 249, 848, 131, 0, 845, 244, 258, 849, 12, 0, 846, 11, 788, 9, 2, 850, 120, 0, 847, 119, 791, 117, 20, 851, 337, 0, 849, 12, 79, 852, 301, 0,
  850, 120, 253, 853, 41, 0, 850, 120, 848, 131, 802, 854, 334, 0, 851, 337, 838, 333, 55, 855, 55, 0, 852, 301, 853, 41, 854, 334, 838, 333, 752, 856, 53, 0, 854, 334, 157, 857, 59, 0,
  854, 334, 166, 858, 50, 0, 855, 55, 856, 53, 9, 859, 219, 0, 858, 50, 147, 860, 267, 0, 858, 50, 153, 861, 36, 0, 856, 53, 832, 187, 847, 119, 854, 334, 838, 333, 853, 41, 859, 219,
  857, 59, 860, 267, 833, 199, 829, 47, 793, 75, 834, 205, 675, 228, 801, 77, 299, 181, 13, 78, 422, 139, 420, 21, 195, 313, 382, 319, 777, 170, 668, 308, 291, 201, 228, 99, 33, 202, 538, 103,
  221, 101, 17, 862, 229, 0, 861, 36, 127, 863, 241, 0, 861, 36, 130, 864, 239, 0, 862, 229, 853, 41, 856, 53, 852, 301, 682, 865, 138, 0, 862, 229, 858, 50, 765, 866, 236, 0, 863, 241,
  864, 239, 39, 867, 194, 0, 865, 138, 859, 219, 829, 47, 864, 239, 861, 36, 678, 868, 0, 867, 194, 866, 236, 305]

set_option maxRecDepth 200000 in
theorem unsat : ¬ FormulaSat Fm := check_sound Fm fk toks (by decide +kernel)

def asg (col : ℕ → Fin 3) : ℕ → Bool := fun y => decide ((col ((y - 1) / 3)).val = (y - 1) % 3)

theorem asg_x (col : ℕ → Fin 3) (v c : ℕ) (hc : c < 3) : asg col (xv v c) = decide ((col v).val = c) := by
  unfold asg xv
  have h1 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h2 : (3 * v + c + 1 - 1) % 3 = c := by omega
  rw [h1, h2]

theorem lv_pos (a : ℕ → Bool) (y : ℕ) : litVal a (2 * y) = a y := by
  unfold litVal
  have h1 : 2 * y / 2 = y := by omega
  have h2 : 2 * y % 2 = 0 := by omega
  rw [h1, h2]; cases a y <;> rfl

theorem lv_neg (a : ℕ → Bool) (y : ℕ) : litVal a (2 * y + 1) = !a y := by
  unfold litVal
  have h1 : (2 * y + 1) / 2 = y := by omega
  have h2 : (2 * y + 1) % 2 = 1 := by omega
  rw [h1, h2]; cases a y <;> rfl

theorem fin3v (x : Fin 3) : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega

theorem sat_all (col : ℕ → Fin 3) (hp : ∀ e ∈ Ed, col e.1 ≠ col e.2) (ha : (col 20).val = 0)
    (hb : (col 56).val = 1) : FormulaSat Fm := by
  refine ⟨asg col, ?_⟩
  intro c hc
  unfold Fm at hc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with (⟨v, _, rfl⟩ | ⟨e, he, hce⟩) | rfl | rfl
  · unfold vc
    rcases fin3v (col v) with h | h | h
    · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by
        rw [lv_pos, asg_x _ _ _ (by omega)]; simp [h]⟩
  · have hne := hp e he
    have hv : (col e.1).val ≠ (col e.2).val := fun h => hne (Fin.ext h)
    unfold ec at hce
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hce
    rcases hce with rfl | rfl | rfl
    · by_cases h1 : (col e.1).val = 0
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
    · by_cases h1 : (col e.1).val = 1
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
    · by_cases h1 : (col e.1).val = 2
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega
      · exact ⟨_, List.mem_cons_self .., by rw [lv_neg, asg_x _ _ _ (by omega)]; simp; omega⟩
  · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [ha]⟩
  · exact ⟨_, List.mem_cons_self .., by rw [lv_pos, asg_x _ _ _ (by omega)]; simp [hb]⟩

theorem perm3 : ∀ x y : Fin 3, x ≠ y → ∃ σ : Equiv.Perm (Fin 3), σ x = 0 ∧ σ y = 1 := by decide

theorem nocol : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ Ed, col e.1 ≠ col e.2 := by
  rintro ⟨col, hcol⟩
  have hab : col 20 ≠ col 56 := hcol (20, 56) (by decide)
  obtain ⟨σ, h0, h1⟩ := perm3 _ _ hab
  apply unsat
  apply sat_all (fun v => σ (col v))
  · intro e he h; exact hcol e he (σ.injective h)
  · simp [h0]
  · simp [h1]

end PEqualNP.Outside.L_lib_27704_aux

theorem PEqualNP.Outside.L_lib_27704 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 15), (0, 42), (0, 53), (1, 30), (1, 40), (1, 46), (1, 55), (2, 10), (2, 11), (2, 38), (2, 43), (2, 45), (2, 59), (3, 7), (3, 9), (3, 22), (3, 52), (4, 21), (4, 34), (4, 50), (4, 58), (5, 6), (5, 36), (5, 37), (5, 39), (6, 18), (6, 31), (6, 49), (7, 30), (7, 32), (7, 33), (8, 36), (8, 37), (8, 44), (8, 55), (9, 30), (9, 44), (9, 55), (10, 24), (10, 42), (10, 48), (11, 23), (11, 24), (11, 25), (12, 14), (12, 38), (12, 45), (12, 51), (13, 28), (13, 35), (13, 36), (13, 39), (14, 17), (14, 56), (15, 23), (15, 25), (15, 47), (16, 33), (16, 38), (16, 41), (16, 51), (17, 34), (17, 45), (17, 50), (18, 20), (18, 27), (18, 37), (19, 30), (19, 32), (19, 40), (19, 49), (20, 31), (20, 56), (21, 31), (21, 40), (21, 49), (22, 26), (22, 44), (22, 54), (23, 35), (23, 57), (24, 53), (25, 53), (26, 52), (26, 56), (27, 29), (27, 56), (28, 32), (28, 33), (28, 38), (29, 37), (29, 44), (29, 54), (31, 58), (32, 39), (33, 52), (34, 40), (34, 46), (35, 53), (36, 43), (39, 49), (41, 52), (41, 56), (42, 47), (42, 59), (43, 46), (43, 55), (45, 46), (47, 48), (47, 57), (48, 53), (50, 56), (51, 56), (53, 57), (53, 59), (54, 56), (56, 58)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27704_aux.nocol
