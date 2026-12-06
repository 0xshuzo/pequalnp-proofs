import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27698_aux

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

end PEqualNP.Outside.L_lib_27698_aux

namespace PEqualNP.Outside.L_lib_27698_aux

def Ed : List (ℕ × ℕ) := [(0, 1), (0, 29), (0, 46), (0, 51), (1, 49), (1, 54), (1, 55), (2, 19), (2, 22), (2, 33), (2, 58), (3, 18), (3, 23), (3, 24), (3, 48), (4, 35), (4, 37), (4, 50), (4, 56), (5, 7), (5, 9), (5, 34), (5, 36), (6, 43), (6, 44), (6, 46), (6, 51), (7, 10), (7, 20), (8, 10), (8, 11), (8, 39), (9, 12), (9, 26), (9, 52), (10, 12), (10, 13), (10, 14), (10, 16), (10, 17), (10, 18), (10, 23), (10, 27), (10, 32), (10, 34), (10, 38), (10, 45), (10, 52), (11, 20), (11, 30), (11, 38), (12, 36), (13, 18), (13, 39), (13, 53), (14, 24), (14, 26), (15, 21), (15, 35), (15, 37), (16, 31), (16, 42), (17, 20), (17, 33), (18, 57), (19, 41), (19, 47), (19, 50), (20, 33), (20, 36), (21, 25), (21, 28), (21, 29), (21, 30), (21, 44), (21, 51), (22, 40), (22, 41), (22, 55), (23, 41), (23, 42), (24, 32), (24, 57), (25, 33), (25, 58), (26, 34), (26, 57), (27, 48), (27, 53), (28, 54), (28, 58), (29, 54), (30, 35), (31, 39), (31, 45), (31, 53), (32, 48), (33, 39), (33, 40), (33, 45), (35, 40), (36, 38), (37, 43), (37, 44), (40, 56), (41, 43), (41, 46), (42, 48), (42, 53), (43, 50), (46, 55), (47, 49), (47, 54), (47, 58), (49, 50), (49, 56), (52, 57), (55, 56)]

def xv (v c : ℕ) : ℕ := 3 * v + c + 1

def vc (v : ℕ) : List ℕ := [2 * xv v 0, 2 * xv v 1, 2 * xv v 2]

def ec (e : ℕ × ℕ) : List (List ℕ) :=
  [[2 * xv e.1 0 + 1, 2 * xv e.2 0 + 1], [2 * xv e.1 1 + 1, 2 * xv e.2 1 + 1],
   [2 * xv e.1 2 + 1, 2 * xv e.2 2 + 1]]

def Fm : List (List ℕ) := (List.range 59).map vc ++ Ed.flatMap ec ++ [[2 * xv 10 0], [2 * xv 17 1]]

set_option maxRecDepth 200000 in
def fk : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16, 17, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
  40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 0, 87, 88, 89, 90, 0, 0, 91, 0, 92, 0, 93, 0, 94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 0, 108, 0, 109,
  0, 110, 0, 0, 111, 112, 113, 0, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 0, 0, 0, 0, 127, 128, 0, 0, 0, 129, 0, 0, 0, 130, 0, 0, 131, 132, 133,
  0, 0, 134, 0, 135, 0, 0, 136, 0, 0, 137, 0, 0, 138, 0, 0, 0, 0, 0, 139, 0, 0, 140, 0, 0, 141, 0, 0, 142, 0, 0, 143, 0, 0, 144, 0, 0, 145, 0, 0,
  146, 0, 0, 147, 0, 148, 149, 0, 150, 0, 151, 0, 0, 152, 0, 0, 0, 153, 0, 154, 0, 0, 155, 156, 0, 157, 0, 0, 0, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 0,
  0, 168, 0, 169, 0, 0, 170, 0, 0, 171, 0, 0, 172, 0, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 0, 183, 184, 0, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196,
  197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 0, 213, 214, 0, 0, 215, 0, 0, 216, 217, 218, 0, 219, 0, 220, 221, 222, 223, 0, 224, 0, 225, 0, 226,
  0, 0, 227, 0, 228, 0, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 0, 0, 243, 0, 244, 0, 245, 0, 246, 0, 247, 0, 248, 249, 0, 250, 0, 0, 251, 252,
  253, 254, 0, 0, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 0, 272, 273, 274, 0, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
  289, 290, 291, 292, 293, 294, 295, 0, 0, 296, 297, 298, 299, 300, 301]

set_option maxRecDepth 200000 in
def toks : List ℕ := [301, 45, 0, 299, 62, 125, 302, 51, 0, 299, 62, 127, 303, 75, 0, 299, 62, 134, 304, 81, 0, 299, 62, 135, 305, 87, 0, 299, 62, 136, 306, 99, 0, 299, 62, 137, 307, 111, 0, 299,
  62, 138, 308, 141, 0, 299, 62, 139, 309, 165, 0, 299, 62, 140, 310, 195, 0, 299, 62, 141, 311, 207, 0, 299, 62, 142, 312, 231, 0, 299, 62, 143, 313, 273, 0, 299, 62, 144, 314, 315,
  0, 299, 62, 145, 315, 125, 0, 300, 106, 169, 316, 203, 0, 300, 106, 170, 317, 221, 36, 58, 0, 303, 75, 112, 35, 151, 77, 6, 32, 12, 78, 108, 57, 130, 61, 10, 318, 131, 42, 260,
  29, 186, 0, 99, 227, 96, 215, 159, 95, 195, 185, 198, 269, 29, 182, 237, 213, 34, 216, 163, 97, 15, 92, 164, 225, 36, 228, 257, 265, 260, 271, 42, 262, 43, 266, 114, 41, 116, 39, 7,
  319, 249, 2, 280, 29, 186, 128, 0, 99, 227, 264, 261, 267, 279, 45, 282, 66, 7, 121, 43, 1, 4, 68, 311, 318, 131, 20, 132, 199, 271, 202, 313, 50, 308, 122, 39, 7, 40, 114, 263,
  117, 269, 42, 264, 43, 266, 257, 229, 258, 225, 36, 320, 2, 252, 280, 29, 304, 186, 128, 116, 0, 99, 227, 319, 249, 40, 250, 173, 119, 265, 263, 18, 120, 180, 307, 49, 302, 274, 261, 42,
  264, 115, 43, 257, 229, 318, 131, 36, 224, 20, 132, 258, 267, 199, 271, 202, 313, 43, 268, 117, 41, 7, 38, 119, 279, 122, 309, 45, 282, 50, 310, 66, 7, 68, 5, 1, 321, 339, 304, 10,
  336, 30, 186, 246, 326, 128, 134, 116, 0, 104, 27, 261, 243, 296, 333, 5, 28, 39, 244, 54, 334, 204, 137, 278, 281, 21, 138, 208, 253, 320, 2, 58, 9, 61, 177, 64, 279, 2, 12, 45,
  282, 75, 331, 121, 43, 53, 328, 235, 179, 28, 180, 193, 133, 20, 130, 318, 260, 264, 249, 274, 303, 40, 250, 49, 306, 173, 119, 180, 121, 18, 322, 261, 252, 304, 116, 0, 264, 249, 274, 303,
  40, 250, 49, 306, 173, 119, 180, 121, 18, 323, 251, 283, 304, 10, 30, 186, 326, 128, 116, 0, 269, 253, 322, 261, 121, 43, 173, 119, 268, 281, 18, 120, 180, 307, 49, 302, 101, 27, 5, 28,
  320, 2, 318, 131, 58, 9, 61, 177, 20, 132, 2, 12, 193, 181, 75, 331, 28, 178, 53, 328, 235, 324, 3, 180, 10, 326, 0, 58, 9, 61, 177, 2, 12, 28, 178, 75, 331, 235, 329, 53,
  325, 29, 249, 260, 42, 6, 10, 186, 326, 128, 0, 318, 131, 20, 132, 193, 181, 324, 3, 319, 280, 1, 4, 65, 326, 283, 304, 10, 30, 186, 326, 128, 116, 0, 66, 7, 121, 43, 269, 253,
  322, 261, 323, 251, 40, 248, 325, 29, 5, 26, 98, 225, 101, 303, 49, 306, 276, 265, 42, 262, 114, 41, 256, 227, 7, 38, 36, 228, 116, 267, 122, 309, 260, 271, 43, 268, 198, 131, 20, 132,
  193, 181, 202, 313, 324, 3, 50, 310, 1, 4, 68, 327, 249, 282, 304, 10, 336, 30, 186, 326, 128, 0, 264, 261, 267, 279, 45, 280, 65, 5, 120, 41, 278, 335, 54, 332, 76, 9, 2, 12,
  60, 7, 1, 2, 67, 309, 324, 180, 193, 133, 20, 130, 198, 269, 201, 311, 50, 312, 124, 43, 325, 29, 7, 38, 5, 26, 116, 267, 98, 225, 101, 303, 43, 270, 49, 306, 260, 229, 276, 265,
  36, 226, 42, 262, 256, 328, 27, 131, 248, 282, 304, 10, 336, 15, 0, 201, 311, 198, 269, 82, 135, 79, 117, 98, 225, 101, 303, 49, 306, 180, 121, 276, 265, 18, 118, 173, 251, 40, 252, 208,
  139, 21, 136, 210, 335, 54, 332, 76, 9, 277, 279, 2, 12, 45, 280, 60, 7, 65, 5, 120, 41, 1, 2, 67, 309, 50, 312, 124, 43, 7, 38, 113, 261, 116, 267, 42, 262, 43, 270, 256,
  227, 260, 229, 36, 329, 3, 38, 310, 282, 0, 64, 279, 67, 309, 45, 280, 50, 312, 120, 41, 124, 43, 7, 330, 280, 2, 29, 282, 304, 336, 186, 128, 134, 116, 0, 320, 252, 45, 278, 208,
  139, 277, 333, 21, 136, 54, 334, 210, 331, 131, 248, 282, 304, 10, 336, 30, 186, 128, 15, 0, 82, 135, 79, 117, 159, 95, 195, 185, 198, 269, 201, 311, 29, 182, 237, 213, 328, 27, 5, 28,
  96, 215, 99, 227, 34, 216, 163, 97, 15, 92, 164, 225, 36, 228, 260, 271, 43, 266, 116, 39, 329, 3, 330, 280, 65, 5, 278, 335, 1, 6, 54, 332, 60, 13, 76, 9, 2, 332, 281, 2,
  10, 336, 0, 65, 5, 278, 335, 1, 6, 54, 332, 60, 13, 76, 9, 2, 333, 343, 186, 296, 326, 128, 15, 0, 82, 135, 79, 117, 106, 31, 294, 301, 298, 337, 48, 298, 71, 11, 290, 305,
  326, 283, 327, 249, 331, 131, 20, 132, 193, 181, 324, 3, 332, 281, 45, 278, 330, 29, 277, 333, 5, 26, 54, 334, 101, 303, 210, 137, 49, 306, 21, 138, 180, 121, 208, 253, 18, 118, 40, 250,
  173, 334, 279, 40, 260, 252, 0, 119, 39, 267, 249, 7, 42, 40, 250, 115, 265, 265, 263, 42, 335, 299, 280, 10, 342, 186, 246, 326, 128, 134, 116, 0, 290, 305, 293, 341, 55, 338, 261, 243,
  39, 244, 204, 137, 252, 215, 21, 138, 208, 253, 211, 337, 322, 261, 321, 30, 97, 217, 100, 229, 34, 212, 161, 93, 237, 183, 29, 184, 195, 131, 20, 132, 160, 97, 193, 181, 199, 271, 202, 313,
  15, 94, 324, 3, 165, 227, 36, 224, 258, 267, 43, 268, 117, 41, 334, 279, 45, 282, 66, 7, 121, 43, 1, 4, 7, 38, 68, 311, 122, 309, 50, 336, 31, 214, 310, 42, 186, 128, 0, 97,
  217, 100, 229, 34, 212, 161, 93, 237, 183, 29, 184, 195, 131, 20, 132, 160, 97, 199, 271, 202, 313, 15, 94, 50, 308, 165, 227, 122, 39, 36, 224, 7, 40, 258, 267, 117, 269, 43, 337, 283,
  9, 10, 342, 186, 246, 326, 128, 116, 0, 76, 333, 58, 3, 66, 7, 121, 43, 279, 337, 1, 4, 54, 334, 68, 311, 297, 341, 55, 338, 104, 27, 261, 243, 39, 244, 252, 215, 336, 31, 326,
  304, 5, 28, 102, 338, 305, 279, 332, 342, 186, 246, 128, 134, 116, 0, 267, 249, 102, 29, 179, 119, 18, 120, 174, 253, 40, 250, 207, 137, 21, 138, 211, 337, 54, 334, 297, 341, 55, 338, 104,
  27, 261, 243, 5, 30, 39, 244, 97, 217, 100, 229, 252, 215, 34, 212, 161, 93, 237, 183, 29, 184, 195, 131, 20, 132, 160, 97, 199, 271, 15, 94, 165, 227, 36, 224, 255, 261, 258, 267, 334,
  40, 43, 268, 117, 339, 213, 228, 260, 279, 186, 246, 128, 134, 0, 161, 93, 237, 183, 251, 243, 29, 184, 39, 244, 195, 131, 204, 137, 20, 132, 21, 138, 160, 97, 199, 271, 208, 253, 15, 94,
  334, 40, 165, 227, 117, 269, 36, 224, 43, 266, 258, 340, 31, 260, 279, 332, 342, 186, 246, 128, 134, 0, 267, 249, 119, 39, 97, 217, 100, 229, 339, 213, 34, 214, 162, 95, 252, 245, 39, 242,
  261, 339, 55, 340, 297, 335, 54, 336, 211, 139, 21, 136, 207, 251, 40, 252, 266, 265, 42, 262, 114, 41, 256, 227, 7, 42, 36, 224, 118, 271, 164, 93, 258, 267, 15, 96, 43, 268, 160, 133,
  198, 131, 20, 341, 280, 10, 342, 186, 246, 296, 326, 128, 134, 116, 0, 335, 299, 48, 300, 72, 13, 291, 307, 2, 8, 58, 3, 76, 333, 337, 283, 45, 278, 338, 305, 49, 302, 101, 27, 274,
  261, 340, 31, 5, 28, 105, 341, 330, 336, 55, 338, 211, 139, 261, 243, 21, 136, 39, 244, 204, 342, 245, 334, 342, 134, 0, 204, 137, 262, 341, 21, 138, 55, 338, 211, 337, 296, 333, 54, 343,
  27, 312, 306, 250, 40, 128, 116, 0, 98, 225, 101, 303, 49, 304, 179, 119, 275, 263, 18, 120, 174, 253, 40, 248, 264, 261, 42, 264, 115, 43, 257, 229, 7, 38, 36, 226, 116, 267, 122, 309,
  259, 269, 50, 310, 43, 270, 201, 131, 199, 133, 20, 344, 39, 94, 228, 312, 128, 0, 116, 267, 122, 309, 50, 310, 201, 131, 20, 132, 160, 97, 199, 271, 15, 92, 43, 268, 164, 225, 259, 227,
  36, 345, 269, 94, 228, 128, 0, 198, 131, 259, 227, 20, 132, 36, 224, 160, 97, 164, 93, 15, 346, 10, 342, 116, 186, 246, 296, 326, 128, 134, 0, 341, 280, 65, 5, 120, 41, 268, 251, 278,
  335, 342, 245, 39, 242, 251, 213, 261, 339, 55, 340, 105, 29, 293, 299, 48, 300, 72, 13, 291, 307, 2, 8, 58, 3, 1, 6, 69, 313, 343, 27, 5, 30, 97, 217, 100, 229, 34, 214, 162,
  95, 344, 39, 7, 42, 115, 265, 118, 271, 345, 269, 43, 266, 258, 225, 36, 226, 256, 263, 42, 260, 264, 249, 274, 303, 40, 252, 49, 304, 174, 121, 179, 119, 18, 347, 43, 262, 306, 342, 186,
  246, 128, 134, 116, 0, 115, 265, 121, 283, 42, 260, 264, 249, 274, 303, 49, 304, 179, 119, 18, 120, 174, 253, 40, 250, 268, 281, 45, 278, 277, 333, 338, 348, 313, 180, 4, 128, 0, 69, 7,
  202, 133, 1, 2, 20, 130, 61, 177, 192, 179, 28, 349, 279, 31, 306, 342, 186, 246, 128, 134, 116, 0, 277, 333, 340, 260, 338, 305, 274, 303, 49, 350, 283, 38, 312, 4, 0, 66, 7, 121,
  43, 1, 2, 7, 40, 67, 309, 123, 311, 50, 351, 31, 312, 212, 306, 4, 342, 186, 246, 128, 134, 116, 0, 97, 217, 100, 229, 34, 214, 162, 95, 345, 269, 344, 39, 349, 279, 350, 283, 45,
  280, 120, 41, 7, 42, 118, 271, 347, 262, 43, 266, 256, 227, 258, 225, 36, 352, 281, 27, 312, 306, 128, 116, 0, 120, 41, 268, 251, 343, 353, 39, 262, 224, 312, 128, 0, 113, 261, 42, 264,
  257, 229, 36, 226, 344, 94, 165, 354, 342, 186, 116, 134, 246, 296, 326, 128, 0, 346, 10, 59, 5, 71, 299, 74, 329, 77, 335, 48, 300, 53, 330, 342, 245, 291, 307, 236, 181, 39, 242, 251,
  213, 261, 339, 55, 340, 105, 29, 348, 313, 351, 31, 5, 26, 98, 225, 101, 303, 49, 304, 275, 263, 352, 281, 353, 39, 350, 283, 45, 278, 277, 333, 338, 355, 186, 296, 326, 128, 15, 0, 316,
  203, 85, 201, 32, 204, 249, 247, 82, 135, 79, 117, 333, 343, 354, 356, 349, 221, 0, 314, 315, 311, 207, 225, 163, 295, 319, 51, 316, 133, 59, 317, 36, 109, 61, 110, 211, 10, 56, 33, 208,
  131, 159, 223, 161, 25, 357, 27, 282, 312, 342, 296, 128, 134, 116, 0, 101, 303, 104, 339, 55, 340, 293, 299, 297, 335, 48, 300, 291, 307, 352, 281, 49, 304, 45, 278, 179, 119, 267, 249, 277,
  333, 18, 120, 54, 336, 174, 253, 211, 139, 40, 250, 21, 136, 207, 358, 323, 258, 292, 0, 309, 165, 227, 167, 273, 257, 26, 168, 41, 254, 226, 295, 270, 291, 47, 359, 321, 258, 190, 0, 306,
  99, 243, 189, 272, 255, 30, 192, 41, 256, 167, 103, 168, 101, 16, 360, 325, 205, 0, 313, 273, 304, 81, 250, 277, 44, 274, 242, 191, 247, 241, 155, 85, 244, 193, 13, 82, 30, 188, 153, 239,
  240, 237, 38, 361, 259, 151, 0, 310, 195, 308, 141, 215, 199, 31, 196, 245, 293, 93, 25, 214, 145, 271, 295, 22, 142, 47, 290, 91, 23, 94, 21, 4, 362, 151, 205, 0, 313, 273, 310, 195,
  360, 325, 250, 277, 44, 274, 242, 191, 215, 199, 31, 196, 245, 293, 361, 259, 358, 323, 359, 321, 52, 363, 161, 221, 0, 311, 207, 132, 59, 223, 209, 317, 36, 33, 210, 110, 364, 347, 205, 0,
  313, 273, 307, 111, 304, 81, 308, 141, 362, 151, 360, 325, 250, 277, 44, 274, 242, 191, 171, 113, 217, 149, 17, 114, 23, 146, 90, 25, 152, 85, 92, 21, 13, 82, 4, 22, 154, 323, 91, 143,
  52, 320, 22, 144, 359, 258, 214, 365, 296, 15, 128, 186, 246, 355, 0, 82, 135, 79, 117, 288, 289, 233, 175, 355, 326, 73, 9, 228, 171, 234, 177, 283, 285, 27, 172, 46, 286, 189, 131, 176,
  119, 281, 299, 20, 132, 18, 120, 48, 300, 193, 181, 202, 313, 180, 307, 72, 13, 294, 343, 28, 178, 2, 10, 62, 5, 77, 335, 342, 245, 39, 242, 251, 213, 261, 339, 351, 31, 55, 340, 105,
  29, 5, 26, 98, 225, 101, 303, 357, 282, 49, 304, 350, 38, 275, 263, 353, 366, 342, 4, 312, 305, 306, 338, 134, 116, 128, 186, 246, 0, 275, 263, 102, 29, 55, 340, 262, 245, 39, 242, 251,
  213, 351, 31, 5, 26, 98, 225, 352, 281, 353, 39, 350, 283, 45, 278, 277, 333, 338, 367, 327, 305, 306, 338, 8, 134, 116, 128, 186, 246, 174, 0, 275, 263, 102, 29, 228, 171, 234, 177, 27,
  172, 189, 131, 20, 132, 193, 181, 202, 313, 28, 178, 62, 5, 366, 342, 106, 31, 298, 337, 5, 26, 98, 225, 352, 281, 353, 39, 350, 283, 45, 278, 64, 3, 277, 333, 1, 6, 54, 334, 60,
  13, 77, 11, 2, 368, 15, 128, 186, 246, 355, 0, 288, 289, 233, 175, 79, 117, 82, 135, 365, 296, 70, 9, 280, 285, 289, 303, 292, 339, 46, 286, 176, 119, 284, 329, 18, 120, 180, 307, 49,
  304, 102, 29, 275, 263, 367, 327, 53, 330, 75, 13, 236, 181, 2, 10, 59, 5, 77, 335, 348, 313, 366, 342, 106, 31, 298, 337, 5, 26, 54, 332, 98, 225, 352, 281, 277, 279, 353, 39, 45,
  282, 350, 369, 134, 305, 306, 116, 328, 338, 8, 136, 128, 186, 246, 174, 0, 275, 263, 102, 29, 21, 138, 367, 327, 211, 337, 53, 330, 75, 13, 236, 181, 2, 10, 59, 5, 77, 335, 348, 313,
  54, 332, 366, 342, 277, 279, 106, 31, 5, 26, 98, 225, 352, 281, 353, 39, 45, 282, 350, 370, 116, 328, 338, 302, 8, 136, 118, 128, 186, 246, 174, 0, 18, 120, 174, 253, 180, 307, 49, 304,
  102, 29, 275, 263, 369, 134, 203, 243, 206, 249, 209, 333, 39, 244, 40, 250, 262, 341, 268, 281, 55, 342, 106, 31, 298, 337, 5, 26, 54, 334, 98, 225, 77, 11, 2, 12, 60, 7, 75, 331,
  53, 326, 228, 171, 234, 177, 27, 172, 189, 131, 20, 132, 193, 181, 202, 313, 28, 178, 353, 39, 62, 5, 350, 283, 1, 2, 45, 278, 64, 371, 135, 248, 328, 338, 302, 8, 128, 246, 174, 0,
  203, 243, 209, 333, 39, 244, 262, 341, 55, 342, 106, 31, 298, 337, 54, 334, 77, 11, 278, 281, 2, 12, 60, 7, 75, 331, 53, 326, 228, 171, 234, 177, 27, 172, 189, 131, 20, 132, 193, 181,
  202, 313, 28, 178, 62, 5, 1, 2, 64, 279, 45, 282, 269, 253, 350, 38, 40, 250, 113, 261, 265, 263, 42, 264, 353, 224, 276, 307, 98, 27, 49, 304, 5, 28, 102, 372, 279, 4, 336, 8,
  0, 64, 3, 277, 333, 1, 6, 54, 334, 60, 13, 77, 11, 2, 373, 39, 312, 30, 262, 302, 128, 0, 113, 261, 353, 224, 42, 264, 98, 27, 276, 307, 5, 28, 49, 304, 102, 374, 4, 38,
  312, 280, 336, 8, 0, 372, 279, 350, 283, 45, 375, 5, 328, 8, 128, 174, 0, 59, 11, 62, 179, 2, 12, 75, 331, 53, 326, 228, 171, 234, 177, 27, 172, 28, 180, 189, 131, 193, 133, 20,
  376, 312, 30, 4, 280, 262, 336, 302, 8, 128, 0, 373, 39, 374, 377, 313, 4, 328, 128, 174, 0, 202, 133, 348, 180, 20, 130, 236, 331, 189, 173, 53, 326, 27, 170, 228, 378, 328, 338, 174,
  302, 8, 136, 118, 128, 186, 246, 0, 370, 116, 172, 249, 371, 135, 21, 138, 208, 253, 211, 337, 40, 250, 265, 263, 268, 281, 375, 5, 377, 313, 374, 38, 376, 30, 97, 217, 100, 229, 106, 343,
  344, 94, 55, 340, 162, 215, 262, 245, 34, 212, 39, 242, 251, 379, 297, 128, 186, 246, 355, 0, 89, 19, 368, 15, 3, 16, 83, 137, 80, 119, 288, 289, 233, 175, 70, 9, 280, 285, 289, 303,
  292, 339, 46, 286, 284, 329, 378, 380, 301, 245, 332, 26, 302, 8, 128, 186, 0, 252, 215, 72, 13, 291, 307, 294, 343, 2, 10, 49, 304, 77, 335, 102, 29, 275, 263, 54, 336, 342, 134, 5,
  30, 279, 283, 206, 249, 97, 217, 100, 229, 34, 212, 161, 93, 237, 183, 29, 184, 195, 131, 20, 132, 160, 97, 199, 271, 15, 94, 165, 227, 36, 224, 255, 261, 258, 267, 42, 264, 43, 268, 266,
  253, 117, 41, 40, 250, 334, 279, 268, 281, 45, 381, 299, 328, 8, 288, 0, 71, 11, 281, 287, 2, 12, 46, 284, 75, 331, 283, 327, 53, 382, 303, 326, 334, 342, 296, 118, 128, 186, 246, 0,
  101, 27, 178, 117, 274, 261, 18, 120, 354, 134, 174, 253, 203, 243, 206, 249, 209, 333, 40, 250, 39, 244, 54, 336, 265, 263, 268, 281, 252, 215, 279, 283, 42, 264, 45, 278, 115, 43, 64, 3,
  334, 40, 123, 311, 336, 31, 5, 28, 102, 305, 320, 383, 302, 301, 328, 8, 136, 118, 128, 186, 246, 174, 0, 378, 338, 104, 27, 261, 243, 296, 333, 380, 245, 39, 384, 245, 270, 252, 260, 26,
  334, 342, 128, 186, 0, 252, 215, 342, 134, 206, 249, 209, 333, 40, 250, 54, 336, 265, 263, 268, 281, 279, 283, 42, 264, 45, 278, 115, 43, 257, 229, 334, 40, 117, 269, 123, 311, 43, 266, 336,
  31, 258, 225, 5, 28, 36, 226, 99, 385, 328, 8, 128, 186, 246, 355, 0, 379, 297, 89, 19, 368, 15, 3, 16, 83, 137, 80, 119, 288, 289, 233, 175, 375, 5, 377, 313, 381, 299, 48, 300,
  72, 13, 291, 307, 294, 343, 2, 10, 77, 335, 383, 302, 101, 27, 178, 117, 274, 261, 382, 326, 18, 120, 228, 171, 174, 253, 27, 172, 189, 131, 20, 132, 199, 271, 384, 245, 39, 242, 203, 135,
  251, 213, 261, 339, 351, 31, 55, 340, 5, 28, 105, 386, 30, 280, 26, 252, 304, 116, 326, 10, 128, 186, 0, 5, 28, 326, 283, 320, 2, 45, 278, 64, 387, 311, 326, 6, 10, 128, 0, 68,
  5, 201, 131, 1, 2, 20, 132, 324, 180, 193, 388, 31, 310, 260, 252, 116, 326, 296, 128, 186, 246, 0, 106, 343, 354, 134, 203, 243, 206, 249, 39, 244, 40, 250, 252, 215, 265, 263, 336, 42,
  42, 264, 115, 389, 8, 128, 186, 246, 355, 0, 379, 297, 89, 19, 368, 15, 3, 16, 80, 119, 288, 289, 233, 175, 385, 328, 74, 11, 229, 173, 284, 287, 2, 12, 27, 170, 46, 284, 60, 7,
  72, 301, 78, 337, 228, 327, 175, 117, 48, 298, 18, 120, 290, 305, 174, 253, 180, 307, 49, 302, 322, 261, 101, 27, 387, 311, 388, 31, 326, 283, 386, 280, 327, 249, 268, 251, 40, 390, 304, 116,
  306, 252, 280, 10, 30, 326, 128, 186, 0, 49, 302, 386, 26, 101, 391, 116, 306, 252, 280, 10, 30, 326, 296, 128, 186, 246, 0, 390, 304, 102, 29, 290, 299, 5, 26, 48, 300, 104, 339, 294,
  343, 354, 134, 55, 340, 203, 243, 262, 245, 39, 392, 341, 332, 136, 246, 0, 262, 245, 297, 335, 39, 242, 54, 336, 203, 135, 211, 139, 21, 393, 221, 205, 0, 305, 87, 364, 347, 362, 151, 356,
  349, 363, 161, 56, 344, 216, 147, 224, 159, 23, 148, 25, 162, 156, 89, 157, 91, 14, 394, 243, 342, 205, 246, 9, 0, 312, 231, 315, 125, 182, 127, 19, 122, 146, 69, 183, 219, 393, 221, 35,
  222, 254, 235, 37, 232, 150, 71, 11, 72, 149, 187, 86, 19, 76, 333, 73, 327, 70, 297, 251, 213, 261, 339, 55, 340, 105, 29, 293, 299, 392, 136, 48, 300, 83, 17, 207, 251, 291, 307, 3,
  14, 79, 117, 355, 128, 158, 93, 194, 183, 29, 184, 238, 215, 34, 216, 97, 31, 163, 97, 5, 26, 15, 94, 98, 225, 101, 303, 165, 227, 49, 304, 36, 228, 179, 119, 275, 263, 257, 265, 18,
  120, 42, 260, 174, 253, 264, 249, 40, 395, 15, 245, 342, 205, 9, 0, 312, 231, 315, 125, 262, 341, 55, 338, 104, 27, 204, 137, 182, 127, 19, 122, 146, 69, 183, 219, 393, 221, 35, 222, 254,
  235, 37, 232, 150, 71, 11, 72, 149, 187, 219, 157, 73, 327, 70, 297, 58, 3, 79, 117, 82, 135, 87, 351, 355, 128, 342, 334, 21, 138, 185, 153, 188, 171, 191, 177, 197, 267, 200, 309, 278,
  281, 208, 253, 24, 154, 221, 353, 57, 354, 233, 175, 27, 172, 229, 329, 53, 330, 236, 181, 28, 178, 62, 5, 1, 6, 66, 283, 69, 313, 45, 278, 50, 310, 119, 39, 123, 41, 7, 42, 334,
  260, 118, 271, 255, 225, 322, 304, 43, 268, 102, 29, 259, 227, 5, 30, 36, 228, 100, 396, 329, 288, 170, 352, 0, 229, 173, 284, 287, 27, 174, 46, 284, 233, 355, 286, 351, 57, 397, 261, 40,
  228, 266, 0, 113, 39, 255, 225, 7, 42, 36, 226, 118, 271, 259, 269, 43, 398, 281, 252, 245, 342, 0, 268, 251, 278, 335, 40, 248, 342, 134, 206, 399, 289, 306, 118, 296, 0, 177, 121, 282,
  301, 18, 116, 48, 298, 178, 303, 290, 305, 49, 400, 252, 282, 260, 40, 245, 342, 0, 398, 281, 334, 279, 45, 401, 31, 129, 352, 118, 245, 342, 9, 0, 200, 309, 197, 267, 191, 177, 188, 171,
  73, 327, 70, 297, 58, 3, 100, 229, 103, 307, 399, 289, 396, 329, 53, 330, 236, 181, 28, 178, 62, 5, 1, 6, 69, 313, 50, 310, 123, 41, 397, 261, 66, 283, 400, 252, 174, 121, 266, 265,
  18, 116, 42, 262, 178, 303, 275, 305, 49, 402, 253, 304, 226, 308, 266, 176, 118, 9, 0, 73, 327, 70, 297, 58, 3, 174, 121, 266, 265, 269, 283, 18, 116, 175, 285, 178, 303, 49, 306, 291,
  301, 48, 298, 281, 287, 46, 288, 285, 331, 53, 328, 235, 179, 28, 180, 63, 7, 1, 4, 65, 281, 68, 311, 45, 278, 50, 312, 119, 39, 124, 43, 7, 40, 114, 263, 117, 269, 42, 260, 43,
  270, 255, 225, 260, 229, 36, 403, 261, 38, 252, 304, 226, 308, 266, 176, 9, 0, 73, 327, 70, 297, 58, 3, 255, 225, 274, 303, 322, 116, 36, 228, 49, 306, 175, 285, 260, 271, 291, 301, 43,
  268, 48, 298, 117, 41, 281, 287, 7, 42, 46, 288, 124, 313, 285, 331, 50, 310, 53, 328, 68, 5, 235, 179, 1, 6, 28, 180, 63, 404, 279, 304, 226, 308, 266, 176, 170, 17, 9, 0, 80,
  119, 402, 253, 88, 353, 73, 327, 70, 297, 58, 3, 119, 39, 267, 249, 40, 250, 265, 263, 403, 261, 42, 264, 334, 40, 276, 307, 123, 311, 399, 289, 50, 312, 396, 329, 69, 7, 53, 330, 1,
  4, 236, 181, 62, 179, 28, 405, 129, 17, 245, 342, 9, 0, 88, 353, 80, 119, 262, 341, 55, 338, 104, 27, 73, 327, 70, 297, 58, 3, 188, 171, 191, 177, 197, 267, 200, 309, 401, 31, 5,
  28, 99, 227, 102, 305, 402, 253, 398, 281, 404, 279, 45, 282, 66, 7, 1, 4, 62, 179, 28, 180, 236, 331, 53, 328, 396, 288, 177, 121, 399, 306, 18, 116, 276, 265, 172, 249, 40, 250, 265,
  263, 42, 260, 113, 39, 403, 406, 351, 172, 128, 156, 0, 220, 153, 231, 171, 24, 154, 27, 174, 186, 131, 190, 133, 20, 407, 289, 128, 352, 156, 326, 0, 285, 331, 288, 355, 53, 328, 57, 350,
  229, 173, 406, 408, 304, 261, 252, 288, 296, 0, 274, 303, 322, 116, 49, 306, 175, 285, 291, 301, 46, 286, 48, 298, 281, 409, 261, 252, 288, 128, 26, 214, 186, 296, 0, 255, 225, 408, 304, 102,
  29, 5, 30, 97, 217, 100, 229, 34, 212, 36, 226, 161, 93, 237, 183, 165, 95, 29, 184, 15, 96, 195, 131, 160, 133, 20, 410, 311, 260, 252, 245, 342, 2, 0, 68, 5, 123, 41, 1, 6,
  400, 282, 66, 411, 31, 310, 260, 252, 128, 214, 186, 246, 9, 0, 73, 327, 70, 297, 103, 307, 336, 42, 388, 116, 115, 265, 178, 303, 42, 262, 49, 304, 275, 412, 252, 288, 128, 245, 342, 186,
  246, 9, 0, 262, 341, 55, 338, 104, 27, 252, 215, 70, 297, 58, 3, 398, 281, 409, 261, 410, 311, 411, 31, 5, 28, 102, 305, 319, 249, 320, 116, 40, 250, 178, 303, 265, 263, 49, 306, 42,
  264, 276, 413, 342, 205, 246, 9, 0, 312, 231, 315, 125, 182, 127, 19, 122, 146, 69, 183, 219, 393, 221, 35, 222, 254, 235, 37, 232, 150, 71, 11, 72, 149, 187, 219, 157, 86, 19, 73, 327,
  70, 297, 394, 243, 39, 244, 252, 215, 262, 341, 55, 338, 104, 27, 395, 15, 3, 16, 80, 119, 88, 353, 405, 129, 407, 289, 412, 252, 174, 121, 266, 265, 18, 116, 175, 285, 178, 303, 46, 286,
  281, 299, 48, 300, 291, 307, 49, 304, 102, 29, 275, 263, 5, 30, 42, 260, 97, 217, 100, 229, 255, 225, 34, 212, 36, 226, 161, 93, 237, 183, 165, 95, 29, 184, 15, 96, 195, 131, 160, 133,
  20, 414, 128, 205, 246, 9, 0, 312, 231, 315, 125, 76, 333, 413, 342, 298, 337, 54, 334, 278, 281, 70, 297, 294, 301, 48, 298, 281, 287, 71, 11, 106, 31, 182, 127, 19, 122, 146, 69, 183,
  219, 393, 221, 35, 222, 254, 235, 37, 232, 150, 71, 11, 72, 149, 187, 219, 157, 86, 19, 73, 327, 355, 15, 3, 16, 80, 119, 88, 353, 407, 289, 46, 284, 175, 117, 18, 120, 174, 253, 180,
  307, 391, 415, 288, 252, 352, 308, 176, 170, 280, 304, 9, 0, 73, 327, 70, 297, 58, 3, 396, 329, 408, 261, 53, 330, 236, 181, 28, 178, 62, 5, 1, 6, 66, 283, 69, 313, 45, 278, 50,
  310, 334, 40, 123, 416, 227, 214, 92, 30, 0, 99, 29, 165, 95, 5, 26, 15, 96, 95, 213, 163, 217, 34, 417, 252, 226, 352, 308, 266, 176, 170, 280, 304, 18, 9, 0, 70, 297, 415, 288,
  177, 121, 288, 355, 57, 350, 87, 15, 3, 16, 80, 119, 18, 116, 399, 306, 172, 249, 276, 265, 40, 250, 265, 263, 42, 260, 113, 39, 403, 418, 205, 246, 9, 0, 315, 125, 312, 231, 76, 333,
  70, 297, 86, 19, 182, 127, 219, 157, 19, 122, 146, 69, 183, 219, 393, 221, 35, 222, 254, 235, 37, 232, 150, 71, 11, 72, 149, 187, 413, 342, 106, 31, 294, 301, 298, 337, 48, 298, 54, 334,
  290, 305, 210, 137, 278, 281, 414, 128, 158, 93, 185, 153, 188, 171, 191, 177, 194, 183, 197, 267, 200, 309, 24, 154, 29, 184, 221, 353, 238, 215, 416, 227, 417, 252, 208, 139, 402, 118, 21, 134,
  80, 17, 82, 15, 3, 419, 41, 226, 264, 266, 0, 114, 263, 117, 269, 42, 260, 43, 270, 255, 225, 260, 229, 36, 420, 331, 354, 286, 170, 0, 230, 175, 285, 289, 27, 172, 46, 284, 232, 353,
  286, 351, 57, 421, 226, 304, 253, 129, 14, 9, 0, 269, 283, 266, 265, 200, 309, 197, 267, 191, 177, 188, 171, 73, 327, 58, 3, 402, 118, 80, 17, 176, 287, 3, 18, 89, 355, 419, 41, 420,
  331, 53, 328, 235, 179, 28, 180, 63, 7, 1, 4, 65, 281, 68, 311, 45, 278, 50, 312, 119, 39, 124, 43, 7, 422, 304, 253, 129, 246, 9, 0, 316, 203, 266, 265, 158, 93, 418, 205, 32,
  200, 248, 243, 39, 244, 252, 215, 85, 15, 421, 226, 256, 263, 416, 30, 42, 260, 103, 307, 274, 303, 49, 423, 253, 129, 246, 9, 0, 316, 203, 418, 205, 32, 200, 248, 243, 39, 244, 262, 341,
  70, 297, 174, 121, 422, 304, 102, 29, 179, 119, 290, 299, 18, 116, 48, 300, 175, 285, 282, 289, 294, 343, 46, 286, 55, 338, 287, 353, 104, 27, 401, 31, 5, 424, 305, 30, 340, 296, 0, 102,
  29, 290, 299, 5, 26, 48, 300, 104, 339, 294, 343, 55, 425, 301, 304, 129, 246, 9, 0, 316, 203, 423, 253, 418, 205, 32, 200, 248, 243, 39, 244, 204, 137, 85, 15, 291, 307, 294, 343, 49,
  302, 405, 17, 178, 117, 3, 18, 81, 121, 84, 139, 18, 118, 21, 134, 173, 251, 206, 249, 40, 426, 19, 286, 304, 226, 252, 308, 266, 176, 170, 136, 9, 0, 73, 327, 58, 3, 81, 121, 84,
  139, 89, 355, 21, 134, 420, 331, 206, 249, 53, 328, 40, 250, 235, 179, 173, 119, 265, 263, 28, 180, 18, 116, 63, 7, 178, 303, 1, 4, 49, 306, 68, 311, 276, 265, 50, 312, 419, 41, 42,
  260, 124, 43, 7, 38, 113, 427, 30, 129, 246, 9, 0, 316, 203, 423, 253, 200, 309, 197, 267, 191, 177, 188, 171, 158, 93, 418, 205, 32, 200, 248, 243, 39, 244, 262, 341, 252, 215, 204, 137,
  85, 15, 70, 297, 58, 3, 416, 227, 424, 305, 425, 301, 48, 298, 71, 11, 281, 287, 426, 19, 3, 16, 88, 353, 405, 342, 417, 280, 298, 337, 332, 428, 129, 246, 9, 0, 316, 203, 418, 205,
  32, 200, 248, 243, 39, 244, 204, 137, 85, 15, 70, 297, 423, 253, 427, 30, 103, 307, 106, 343, 405, 17, 3, 18, 81, 121, 84, 139, 21, 134, 206, 249, 40, 250, 173, 119, 401, 352, 399, 289,
  18, 116, 287, 287, 46, 284, 175, 429, 19, 252, 31, 246, 9, 0, 316, 203, 106, 343, 103, 307, 428, 129, 418, 205, 32, 200, 248, 243, 39, 244, 204, 137, 73, 327, 70, 297, 81, 121, 84, 139,
  89, 355, 21, 134, 206, 249, 40, 250, 173, 119, 399, 289, 18, 116, 412, 186, 175, 285, 196, 133, 46, 286, 20, 130, 284, 329, 287, 353, 189, 173, 53, 330, 57, 350, 230, 175, 231, 171, 27, 430,
  252, 31, 246, 9, 0, 316, 203, 106, 343, 103, 307, 428, 129, 418, 205, 32, 200, 248, 243, 39, 244, 218, 153, 85, 15, 73, 327, 70, 297, 429, 19, 3, 16, 80, 119, 88, 353, 399, 289, 412,
  186, 196, 133, 20, 130, 186, 155, 189, 173, 24, 156, 222, 355, 57, 350, 231, 171, 27, 174, 396, 329, 230, 331, 53, 431, 17, 31, 246, 9, 0, 316, 203, 430, 252, 266, 265, 174, 121, 418, 205,
  32, 200, 248, 243, 39, 244, 252, 215, 97, 217, 34, 212, 161, 93, 103, 307, 100, 229, 428, 129, 218, 153, 73, 327, 70, 297, 80, 119, 88, 353, 399, 289, 18, 116, 175, 285, 178, 303, 46, 286,
  49, 304, 284, 329, 275, 263, 53, 330, 42, 260, 230, 175, 255, 225, 36, 226, 165, 95, 15, 96, 160, 133, 20, 130, 186, 155, 189, 173, 24, 156, 27, 170, 222, 355, 231, 351, 57, 432, 118, 170,
  352, 264, 120, 92, 306, 228, 128, 9, 0, 73, 327, 70, 297, 399, 289, 18, 116, 396, 329, 178, 303, 53, 330, 49, 304, 230, 175, 275, 263, 27, 172, 42, 260, 189, 131, 255, 225, 20, 132, 36,
  226, 160, 97, 165, 95, 15, 433, 352, 354, 282, 264, 120, 92, 306, 228, 128, 9, 0, 73, 327, 58, 3, 57, 350, 231, 171, 286, 285, 432, 118, 176, 287, 179, 305, 46, 288, 49, 302, 407, 156,
  274, 261, 187, 133, 42, 262, 20, 130, 114, 41, 256, 227, 159, 95, 198, 269, 36, 224, 258, 267, 43, 270, 118, 43, 7, 38, 119, 279, 344, 312, 45, 280, 69, 7, 65, 5, 1, 434, 39, 94,
  282, 228, 128, 2, 0, 119, 279, 344, 312, 45, 280, 69, 7, 65, 5, 1, 435, 118, 286, 120, 306, 296, 0, 399, 289, 18, 116, 46, 284, 175, 436, 31, 246, 9, 0, 316, 203, 428, 129, 418,
  205, 32, 200, 248, 243, 39, 244, 252, 215, 218, 153, 85, 15, 70, 297, 58, 3, 97, 217, 100, 229, 103, 307, 34, 212, 161, 93, 430, 252, 174, 121, 266, 265, 269, 283, 431, 17, 3, 18, 89,
  355, 433, 352, 221, 155, 287, 287, 24, 156, 187, 133, 20, 130, 159, 95, 198, 269, 434, 39, 435, 118, 179, 305, 49, 302, 274, 261, 42, 262, 114, 41, 256, 227, 7, 42, 36, 224, 118, 271, 258,
  267, 43, 437, 228, 40, 226, 131, 282, 128, 2, 0, 198, 269, 159, 95, 434, 39, 36, 224, 7, 42, 258, 267, 118, 271, 43, 438, 159, 60, 346, 0, 314, 315, 131, 57, 224, 345, 10, 58, 56,
  348, 133, 317, 295, 319, 51, 439, 151, 239, 0, 304, 81, 310, 195, 153, 83, 13, 84, 155, 325, 241, 191, 215, 199, 361, 259, 31, 196, 359, 321, 245, 293, 52, 322, 358, 440, 349, 346, 127, 0,
  301, 45, 311, 207, 126, 49, 8, 46, 107, 35, 184, 223, 225, 163, 356, 221, 35, 218, 111, 33, 6, 36, 109, 61, 110, 211, 438, 159, 33, 208, 25, 160, 223, 441, 161, 127, 0, 301, 45, 311,
  207, 126, 49, 8, 46, 107, 35, 184, 223, 223, 209, 363, 221, 33, 210, 35, 218, 110, 37, 111, 33, 6, 442, 92, 131, 253, 30, 128, 214, 2, 0, 159, 95, 269, 283, 266, 265, 416, 227, 15,
  96, 166, 229, 36, 224, 437, 40, 258, 267, 419, 443, 239, 127, 0, 304, 81, 307, 111, 305, 87, 441, 161, 153, 83, 439, 151, 13, 84, 152, 115, 17, 112, 171, 347, 440, 349, 56, 344, 216, 147,
  224, 159, 23, 148, 25, 162, 156, 89, 157, 91, 14, 444, 131, 253, 182, 30, 128, 214, 2, 0, 195, 185, 442, 92, 29, 186, 161, 213, 239, 217, 34, 445, 285, 352, 120, 14, 0, 175, 117, 286,
  351, 18, 118, 57, 354, 80, 17, 89, 19, 3, 446, 253, 246, 9, 0, 302, 51, 316, 203, 315, 125, 418, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9,
  52, 128, 71, 11, 68, 148, 183, 70, 297, 248, 243, 39, 244, 262, 341, 436, 31, 424, 305, 428, 129, 252, 215, 218, 153, 85, 15, 73, 327, 58, 3, 174, 121, 444, 131, 20, 132, 187, 157, 24,
  154, 221, 353, 407, 289, 445, 285, 46, 286, 176, 119, 281, 299, 18, 116, 48, 300, 178, 303, 291, 307, 49, 447, 261, 352, 246, 9, 0, 302, 51, 316, 203, 315, 125, 446, 253, 418, 205, 32, 200,
  181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 70, 297, 248, 243, 39, 244, 262, 341, 436, 31, 424, 305, 428, 129, 252, 215, 73, 327,
  255, 225, 408, 288, 407, 156, 187, 133, 20, 130, 159, 95, 195, 185, 29, 186, 239, 217, 34, 212, 161, 93, 416, 227, 15, 96, 36, 228, 166, 448, 289, 118, 260, 252, 296, 0, 177, 121, 399, 306,
  18, 116, 276, 265, 172, 249, 42, 262, 40, 250, 265, 449, 131, 288, 352, 152, 326, 0, 186, 155, 189, 173, 24, 156, 222, 355, 57, 350, 231, 171, 27, 174, 396, 329, 230, 331, 53, 450, 288, 352,
  246, 9, 0, 316, 203, 446, 253, 436, 31, 428, 129, 418, 205, 32, 200, 248, 243, 39, 244, 218, 153, 85, 15, 76, 333, 73, 327, 70, 297, 449, 131, 20, 132, 196, 187, 412, 342, 294, 301, 298,
  337, 48, 298, 54, 334, 71, 11, 281, 287, 278, 281, 46, 284, 175, 117, 445, 120, 391, 306, 180, 451, 119, 252, 136, 14, 0, 80, 17, 173, 251, 3, 18, 40, 248, 84, 139, 206, 135, 21, 452,
  261, 246, 9, 0, 302, 51, 316, 203, 315, 125, 418, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 436, 31, 428, 129,
  248, 243, 39, 244, 252, 215, 218, 153, 255, 225, 447, 352, 221, 155, 24, 156, 187, 133, 20, 130, 159, 95, 195, 185, 29, 186, 239, 217, 34, 212, 161, 93, 416, 227, 15, 96, 36, 228, 166, 453,
  246, 9, 0, 316, 203, 70, 297, 418, 205, 32, 200, 85, 15, 248, 243, 39, 244, 204, 137, 446, 253, 451, 119, 452, 261, 448, 289, 450, 352, 88, 17, 287, 287, 3, 18, 46, 284, 81, 121, 175,
  117, 18, 454, 353, 118, 288, 14, 0, 88, 17, 287, 287, 3, 18, 46, 284, 81, 121, 175, 117, 18, 455, 311, 280, 260, 252, 2, 0, 68, 5, 123, 41, 1, 6, 334, 279, 66, 283, 45, 456,
  128, 310, 28, 42, 130, 247, 0, 302, 51, 316, 203, 315, 125, 249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 253,
  217, 20, 132, 196, 187, 29, 184, 238, 215, 34, 212, 336, 31, 95, 27, 5, 457, 120, 118, 260, 288, 252, 9, 0, 316, 203, 73, 327, 453, 246, 249, 205, 32, 200, 218, 153, 85, 15, 454, 353,
  449, 131, 70, 297, 58, 3, 18, 116, 445, 285, 172, 249, 178, 303, 46, 286, 40, 250, 281, 299, 284, 329, 265, 263, 268, 281, 48, 300, 53, 330, 42, 264, 291, 307, 236, 181, 115, 43, 49, 304,
  102, 29, 455, 311, 456, 128, 191, 177, 200, 309, 28, 178, 50, 312, 62, 5, 69, 7, 1, 458, 129, 310, 352, 288, 9, 0, 73, 327, 58, 3, 188, 171, 191, 177, 200, 309, 396, 329, 50, 312,
  53, 330, 69, 7, 236, 181, 1, 4, 28, 178, 62, 459, 118, 260, 288, 252, 9, 0, 316, 203, 453, 246, 249, 205, 32, 200, 218, 153, 85, 15, 205, 139, 73, 327, 58, 3, 454, 353, 449, 131,
  457, 120, 81, 19, 180, 307, 3, 16, 83, 137, 21, 134, 206, 249, 40, 250, 265, 263, 268, 281, 42, 264, 455, 311, 115, 43, 458, 129, 20, 132, 456, 28, 196, 187, 102, 305, 320, 116, 49, 302,
  178, 460, 128, 312, 132, 40, 282, 134, 116, 260, 9, 0, 453, 246, 263, 343, 253, 217, 70, 297, 58, 3, 20, 130, 357, 27, 159, 95, 201, 311, 50, 308, 122, 39, 7, 42, 115, 265, 42, 262,
  256, 227, 437, 228, 100, 31, 166, 97, 5, 28, 15, 92, 96, 215, 161, 213, 34, 461, 260, 288, 252, 9, 0, 316, 203, 453, 246, 249, 205, 32, 200, 218, 153, 85, 15, 76, 333, 73, 327, 58,
  3, 459, 118, 80, 17, 173, 251, 176, 287, 451, 136, 3, 18, 40, 248, 46, 284, 210, 335, 81, 121, 89, 355, 172, 117, 206, 135, 267, 279, 54, 336, 445, 352, 279, 283, 221, 155, 45, 280, 24,
  156, 65, 5, 120, 41, 187, 133, 1, 6, 63, 181, 69, 313, 460, 128, 188, 171, 191, 177, 420, 331, 28, 178, 53, 328, 235, 462, 129, 352, 28, 261, 288, 9, 0, 453, 246, 253, 217, 158, 93,
  197, 267, 458, 310, 123, 41, 397, 228, 100, 31, 166, 97, 5, 26, 15, 94, 95, 213, 162, 215, 34, 463, 288, 252, 9, 0, 302, 51, 316, 203, 315, 125, 453, 246, 249, 205, 32, 200, 181, 123,
  19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 218, 153, 85, 15, 253, 217, 73, 327, 70, 297, 461, 260, 408, 304, 102, 29, 179, 119, 454, 353,
  449, 131, 462, 129, 20, 132, 196, 187, 29, 184, 238, 215, 34, 212, 409, 26, 95, 464, 128, 130, 289, 9, 0, 316, 203, 453, 246, 249, 205, 32, 200, 218, 153, 73, 327, 20, 132, 187, 157, 24,
  154, 407, 352, 221, 465, 261, 252, 9, 0, 453, 246, 263, 343, 70, 297, 463, 288, 282, 301, 48, 298, 293, 341, 55, 338, 104, 27, 290, 305, 253, 217, 113, 39, 255, 225, 274, 303, 49, 306, 103,
  31, 5, 28, 96, 215, 99, 227, 34, 212, 36, 228, 161, 93, 166, 97, 15, 94, 159, 131, 464, 128, 191, 177, 197, 267, 200, 309, 403, 466, 252, 9, 0, 316, 203, 453, 246, 249, 205, 32, 200,
  218, 153, 85, 15, 76, 333, 73, 327, 70, 297, 58, 3, 463, 288, 285, 331, 53, 328, 235, 179, 465, 261, 448, 118, 173, 251, 451, 136, 40, 248, 210, 335, 172, 117, 206, 135, 267, 279, 54, 336,
  279, 283, 45, 280, 65, 5, 120, 41, 1, 6, 63, 181, 69, 313, 28, 176, 191, 129, 460, 132, 464, 130, 187, 157, 186, 155, 24, 467, 30, 289, 128, 9, 0, 302, 51, 316, 203, 315, 125, 453,
  246, 263, 343, 70, 297, 282, 301, 48, 298, 293, 341, 55, 338, 104, 27, 464, 130, 466, 252, 249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128,
  71, 11, 68, 148, 183, 58, 3, 5, 28, 444, 214, 96, 468, 289, 128, 9, 0, 466, 252, 269, 283, 266, 265, 70, 297, 58, 3, 282, 301, 464, 130, 48, 298, 290, 305, 467, 30, 100, 229, 103,
  307, 49, 302, 274, 261, 42, 262, 114, 41, 256, 227, 437, 469, 31, 131, 128, 9, 0, 316, 203, 453, 246, 249, 205, 32, 200, 85, 15, 468, 289, 73, 327, 218, 153, 449, 352, 454, 118, 179, 305,
  466, 252, 269, 283, 266, 265, 58, 3, 100, 229, 103, 307, 49, 302, 274, 261, 42, 262, 114, 41, 256, 227, 437, 470, 131, 128, 9, 0, 302, 51, 316, 203, 315, 125, 468, 289, 466, 252, 453, 246,
  249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 218, 153, 85, 15, 263, 343, 73, 327, 70, 297, 58, 3, 449, 352,
  454, 118, 179, 305, 469, 31, 444, 214, 96, 29, 5, 26, 101, 303, 104, 339, 49, 306, 55, 340, 291, 301, 293, 299, 48, 471, 128, 9, 0, 302, 51, 316, 203, 315, 125, 466, 252, 266, 265, 174,
  121, 453, 246, 249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 218, 153, 85, 15, 253, 217, 70, 297, 468, 289, 470,
  131, 20, 132, 160, 97, 187, 157, 196, 187, 24, 154, 29, 184, 221, 353, 238, 215, 445, 285, 34, 212, 46, 286, 95, 27, 161, 93, 176, 119, 281, 299, 15, 94, 18, 116, 48, 300, 165, 227, 178,
  303, 291, 307, 49, 304, 102, 29, 275, 263, 5, 30, 42, 260, 100, 229, 255, 225, 36, 472, 305, 306, 9, 0, 316, 203, 471, 128, 466, 252, 266, 265, 453, 246, 249, 205, 32, 200, 85, 15, 70,
  297, 102, 29, 179, 119, 275, 263, 399, 289, 42, 260, 454, 353, 462, 473, 306, 9, 0, 316, 203, 471, 128, 466, 252, 266, 265, 453, 246, 249, 205, 32, 200, 85, 15, 472, 305, 49, 302, 421, 226,
  274, 261, 256, 263, 42, 474, 9, 0, 316, 203, 70, 297, 453, 246, 249, 205, 263, 343, 32, 200, 85, 15, 466, 252, 471, 128, 473, 306, 103, 31, 291, 301, 48, 298, 290, 305, 293, 341, 421, 226,
  55, 338, 99, 29, 104, 27, 5, 475, 2, 282, 10, 40, 308, 0, 474, 9, 2, 12, 78, 337, 60, 7, 1, 4, 332, 281, 68, 311, 45, 278, 50, 312, 119, 39, 124, 43, 7, 476, 333, 242,
  138, 340, 0, 209, 135, 296, 339, 21, 136, 55, 342, 204, 245, 263, 247, 39, 477, 282, 335, 40, 308, 0, 278, 281, 77, 11, 475, 2, 45, 278, 64, 478, 252, 136, 250, 14, 120, 0, 40, 248,
  451, 119, 172, 117, 18, 479, 136, 336, 263, 14, 120, 308, 0, 265, 251, 114, 41, 478, 252, 208, 139, 269, 283, 21, 134, 477, 335, 209, 333, 54, 480, 336, 263, 14, 120, 30, 129, 0, 316, 203,
  256, 227, 200, 309, 158, 93, 479, 136, 83, 17, 204, 245, 210, 335, 3, 18, 54, 332, 84, 139, 86, 205, 32, 200, 248, 243, 476, 340, 39, 246, 105, 29, 253, 217, 5, 26, 95, 213, 98, 225,
  34, 214, 36, 228, 162, 95, 166, 97, 15, 481, 263, 14, 307, 30, 129, 0, 474, 9, 316, 203, 291, 301, 180, 121, 158, 93, 256, 227, 480, 336, 78, 13, 211, 139, 298, 343, 2, 10, 71, 299,
  48, 296, 292, 339, 55, 340, 105, 29, 262, 245, 5, 26, 95, 213, 98, 225, 36, 228, 166, 97, 15, 94, 162, 215, 34, 216, 253, 247, 39, 242, 203, 135, 248, 201, 21, 136, 32, 204, 83, 17,
  86, 19, 3, 482, 11, 342, 216, 282, 261, 300, 30, 129, 0, 113, 39, 200, 309, 197, 267, 158, 93, 59, 5, 71, 299, 48, 296, 292, 339, 55, 340, 105, 29, 5, 26, 95, 213, 34, 214, 162,
  95, 15, 96, 166, 229, 397, 40, 123, 311, 50, 312, 329, 3, 69, 7, 1, 483, 137, 261, 14, 300, 30, 129, 0, 316, 203, 474, 9, 264, 249, 197, 267, 158, 93, 83, 17, 204, 245, 207, 251,
  210, 335, 3, 18, 40, 252, 84, 139, 86, 205, 269, 283, 32, 200, 248, 243, 39, 246, 253, 217, 263, 343, 482, 11, 2, 12, 78, 337, 54, 332, 277, 279, 476, 340, 45, 280, 105, 29, 120, 41,
  5, 26, 397, 228, 95, 213, 166, 97, 34, 214, 15, 94, 162, 484, 247, 334, 136, 261, 300, 30, 129, 0, 474, 9, 205, 139, 253, 217, 263, 343, 21, 134, 209, 333, 54, 336, 78, 13, 279, 283,
  2, 10, 482, 485, 341, 14, 307, 30, 129, 0, 316, 203, 315, 125, 312, 231, 291, 301, 276, 265, 481, 263, 42, 260, 483, 137, 264, 249, 113, 39, 197, 267, 194, 183, 158, 93, 262, 245, 297, 335,
  484, 247, 39, 242, 392, 332, 203, 135, 248, 201, 277, 279, 21, 138, 32, 204, 208, 253, 182, 127, 393, 221, 40, 250, 19, 122, 268, 281, 146, 69, 183, 219, 45, 282, 35, 222, 121, 43, 254, 235,
  7, 40, 37, 232, 419, 226, 150, 71, 416, 214, 11, 72, 238, 185, 149, 187, 29, 486, 215, 246, 182, 0, 316, 203, 315, 125, 312, 231, 238, 185, 252, 245, 29, 186, 39, 242, 149, 73, 248, 201,
  32, 204, 182, 127, 393, 221, 19, 122, 146, 69, 183, 219, 11, 70, 35, 222, 150, 233, 254, 235, 37, 487, 343, 136, 248, 38, 264, 30, 129, 0, 474, 9, 200, 309, 197, 267, 194, 183, 158, 93,
  263, 247, 298, 337, 486, 215, 416, 227, 419, 41, 7, 42, 121, 283, 124, 313, 477, 335, 50, 310, 54, 332, 68, 5, 209, 135, 374, 280, 21, 138, 268, 251, 208, 253, 40, 488, 14, 307, 30, 129,
  0, 474, 9, 291, 301, 276, 265, 200, 309, 197, 267, 481, 263, 42, 260, 113, 39, 264, 249, 483, 137, 485, 341, 487, 343, 55, 338, 104, 27, 292, 297, 296, 333, 5, 28, 48, 298, 99, 227, 71,
  11, 419, 41, 2, 12, 7, 42, 78, 337, 121, 283, 54, 334, 477, 489, 307, 30, 129, 0, 316, 203, 474, 9, 188, 171, 185, 153, 180, 121, 291, 301, 488, 14, 79, 117, 85, 201, 87, 351, 18,
  118, 32, 204, 176, 287, 219, 157, 24, 154, 221, 353, 57, 354, 288, 289, 46, 284, 396, 329, 280, 297, 381, 299, 48, 490, 15, 299, 129, 0, 316, 203, 474, 9, 188, 171, 185, 153, 85, 201, 87,
  351, 32, 204, 219, 157, 24, 154, 221, 353, 57, 354, 288, 289, 396, 329, 381, 491, 17, 299, 296, 306, 170, 0, 474, 9, 80, 119, 88, 353, 399, 289, 396, 329, 381, 492, 299, 303, 30, 129, 0,
  474, 9, 316, 203, 101, 27, 5, 28, 105, 341, 289, 297, 274, 261, 178, 117, 489, 307, 188, 171, 71, 11, 2, 12, 78, 337, 490, 15, 491, 17, 3, 18, 81, 121, 84, 139, 86, 205, 18, 118,
  480, 263, 32, 200, 42, 264, 248, 243, 266, 253, 476, 333, 451, 136, 54, 334, 210, 493, 119, 14, 301, 170, 0, 474, 9, 72, 13, 2, 10, 74, 329, 282, 289, 80, 17, 176, 287, 3, 18, 46,
  284, 89, 355, 283, 327, 420, 331, 53, 494, 14, 282, 138, 301, 260, 116, 129, 0, 474, 9, 72, 13, 2, 10, 59, 5, 200, 309, 188, 171, 493, 119, 18, 120, 81, 19, 174, 253, 3, 16, 83,
  137, 21, 134, 206, 249, 40, 250, 268, 281, 45, 278, 64, 3, 1, 6, 455, 311, 69, 313, 50, 495, 303, 30, 129, 0, 474, 9, 316, 203, 101, 27, 178, 117, 274, 261, 289, 297, 5, 28, 105,
  341, 492, 299, 48, 300, 72, 13, 294, 343, 2, 10, 55, 338, 77, 335, 261, 243, 296, 333, 54, 336, 211, 139, 279, 283, 494, 14, 82, 135, 85, 201, 342, 245, 32, 204, 39, 246, 249, 496, 15,
  4, 30, 129, 0, 316, 203, 474, 9, 489, 307, 495, 303, 49, 304, 102, 29, 5, 26, 98, 225, 275, 263, 179, 119, 197, 267, 194, 183, 158, 93, 79, 117, 82, 135, 85, 201, 18, 120, 32, 204,
  174, 253, 249, 247, 486, 215, 416, 227, 36, 228, 257, 265, 42, 260, 419, 41, 113, 39, 264, 249, 7, 42, 40, 250, 124, 313, 207, 137, 268, 281, 21, 138, 374, 336, 211, 497, 337, 280, 261, 136,
  244, 4, 212, 129, 0, 200, 309, 197, 267, 158, 93, 211, 139, 279, 283, 21, 134, 45, 278, 203, 243, 64, 3, 39, 246, 1, 6, 253, 217, 69, 313, 34, 214, 50, 310, 162, 95, 123, 41, 15,
  96, 397, 228, 166, 498, 261, 121, 301, 30, 129, 0, 474, 9, 72, 13, 2, 10, 59, 5, 496, 15, 81, 19, 3, 16, 83, 137, 174, 253, 489, 307, 495, 303, 49, 304, 102, 29, 5, 26, 104,
  339, 294, 343, 55, 340, 262, 245, 77, 335, 98, 225, 95, 213, 197, 267, 194, 183, 158, 93, 113, 39, 264, 249, 40, 250, 268, 281, 497, 337, 54, 332, 374, 312, 209, 135, 124, 43, 21, 138, 7,
  40, 205, 247, 117, 269, 486, 215, 43, 270, 416, 227, 260, 229, 36, 499, 116, 301, 30, 129, 0, 474, 9, 72, 13, 2, 10, 59, 5, 496, 15, 77, 335, 489, 307, 495, 303, 49, 304, 102, 29,
  5, 26, 98, 225, 275, 263, 179, 119, 194, 183, 158, 93, 18, 120, 81, 19, 3, 16, 83, 137, 498, 261, 42, 264, 257, 229, 36, 226, 416, 214, 486, 246, 205, 139, 21, 134, 494, 282, 209, 333,
  279, 337, 54, 500, 260, 301, 30, 129, 0, 474, 9, 499, 116, 172, 249, 72, 13, 2, 10, 77, 335, 59, 5, 489, 307, 495, 303, 49, 304, 102, 29, 5, 26, 98, 225, 275, 263, 200, 309, 194,
  183, 158, 93, 42, 264, 257, 229, 266, 253, 36, 226, 40, 250, 416, 214, 207, 137, 268, 281, 486, 246, 205, 139, 21, 134, 209, 333, 54, 336, 279, 283, 45, 278, 64, 3, 1, 6, 455, 311, 69,
  313, 50, 501, 310, 282, 38, 4, 308, 0, 50, 312, 329, 3, 69, 7, 1, 502, 337, 261, 14, 244, 4, 212, 129, 0, 316, 203, 113, 39, 200, 309, 197, 267, 158, 93, 211, 139, 279, 283, 501,
  310, 123, 41, 397, 228, 166, 97, 15, 94, 162, 215, 34, 216, 253, 247, 39, 242, 203, 135, 248, 201, 21, 136, 32, 204, 83, 17, 86, 19, 3, 503, 282, 134, 261, 248, 14, 244, 4, 212, 129,
  0, 474, 9, 316, 203, 502, 337, 372, 279, 113, 39, 200, 309, 197, 267, 158, 93, 501, 310, 45, 280, 123, 41, 268, 251, 397, 228, 40, 252, 166, 97, 208, 139, 15, 94, 21, 136, 162, 215, 83,
  17, 34, 216, 3, 18, 253, 247, 86, 205, 39, 242, 32, 200, 248, 504, 301, 30, 129, 0, 474, 9, 489, 307, 495, 303, 49, 304, 102, 29, 5, 26, 104, 339, 98, 225, 95, 213, 197, 267, 194,
  183, 158, 93, 72, 13, 294, 343, 2, 10, 55, 340, 59, 5, 77, 335, 262, 245, 496, 15, 499, 116, 172, 249, 500, 260, 113, 39, 502, 337, 54, 332, 209, 135, 503, 282, 121, 43, 269, 253, 7,
  40, 40, 250, 117, 269, 207, 137, 43, 270, 21, 138, 260, 229, 205, 247, 36, 226, 486, 215, 416, 505, 283, 261, 30, 129, 0, 264, 249, 113, 39, 504, 301, 489, 307, 495, 303, 49, 304, 102, 29,
  5, 26, 104, 339, 98, 225, 197, 267, 194, 183, 158, 93, 121, 43, 269, 253, 7, 40, 40, 250, 117, 269, 207, 137, 43, 270, 260, 229, 36, 226, 416, 214, 486, 246, 263, 343, 484, 334, 55, 340,
  297, 506, 41, 261, 30, 129, 0, 474, 9, 505, 283, 113, 39, 489, 307, 495, 303, 49, 304, 102, 29, 5, 26, 104, 339, 98, 225, 200, 309, 197, 267, 194, 183, 158, 93, 117, 269, 120, 281, 123,
  311, 43, 270, 45, 278, 501, 4, 260, 229, 277, 333, 59, 11, 36, 226, 2, 12, 416, 214, 78, 337, 486, 246, 54, 334, 263, 343, 297, 341, 55, 507, 261, 30, 129, 0, 504, 301, 489, 307, 495,
  303, 49, 304, 102, 29, 5, 26, 104, 339, 95, 213, 200, 309, 197, 267, 158, 93, 113, 39, 264, 249, 505, 283, 506, 41, 397, 228, 7, 42, 166, 97, 257, 265, 124, 313, 15, 94, 50, 310, 162,
  215, 68, 5, 34, 216, 496, 15, 253, 247, 483, 137, 487, 343, 55, 340, 262, 245, 392, 332, 503, 134, 209, 508, 249, 14, 138, 118, 0, 172, 117, 206, 135, 18, 120, 21, 136, 81, 19, 83, 17,
  3, 509, 30, 129, 0, 316, 203, 474, 9, 200, 309, 194, 183, 158, 93, 489, 307, 495, 303, 49, 304, 102, 29, 179, 119, 275, 263, 5, 26, 98, 225, 104, 339, 507, 261, 42, 264, 257, 229, 266,
  253, 36, 226, 416, 214, 486, 246, 205, 139, 249, 205, 263, 343, 32, 200, 55, 340, 85, 15, 297, 335, 508, 249, 40, 250, 207, 137, 268, 281, 21, 134, 209, 333, 54, 336, 78, 13, 2, 10, 59,
  5, 279, 283, 45, 278, 64, 3, 119, 39, 455, 311, 501, 510, 13, 298, 332, 342, 0, 72, 301, 78, 337, 48, 296, 54, 334, 292, 339, 297, 341, 55, 511, 11, 251, 332, 129, 0, 308, 141, 212,
  143, 22, 144, 213, 253, 268, 281, 509, 30, 100, 229, 200, 309, 197, 267, 59, 5, 77, 335, 54, 336, 279, 283, 45, 278, 64, 3, 119, 39, 501, 310, 123, 41, 455, 260, 397, 512, 251, 332, 14,
  129, 0, 474, 9, 509, 30, 106, 343, 103, 307, 188, 171, 173, 119, 511, 11, 2, 12, 510, 298, 290, 305, 49, 302, 178, 117, 289, 297, 18, 120, 491, 17, 81, 19, 3, 513, 13, 264, 120, 332,
  136, 14, 129, 0, 509, 30, 106, 343, 103, 307, 200, 309, 78, 337, 510, 298, 479, 263, 290, 305, 42, 260, 49, 302, 274, 514, 303, 136, 247, 129, 0, 316, 203, 474, 9, 249, 205, 32, 200, 85,
  15, 205, 139, 21, 134, 209, 333, 206, 249, 512, 251, 40, 252, 174, 121, 266, 265, 513, 13, 2, 10, 71, 299, 269, 283, 178, 117, 274, 261, 289, 297, 494, 301, 48, 515, 136, 247, 129, 0, 316,
  203, 474, 9, 249, 205, 32, 200, 85, 15, 205, 139, 509, 30, 103, 307, 100, 229, 200, 309, 197, 267, 21, 134, 206, 249, 209, 333, 512, 251, 40, 252, 174, 121, 266, 265, 269, 283, 513, 13, 2,
  10, 59, 5, 514, 303, 49, 304, 275, 263, 42, 260, 113, 39, 397, 40, 501, 310, 123, 516, 305, 247, 129, 0, 316, 203, 474, 9, 515, 136, 207, 251, 249, 205, 32, 200, 85, 15, 205, 139, 509,
  30, 106, 343, 100, 229, 200, 309, 197, 267, 179, 119, 275, 263, 290, 299, 508, 249, 40, 252, 266, 265, 269, 283, 42, 260, 113, 39, 397, 40, 120, 281, 123, 311, 45, 278, 501, 4, 277, 333, 59,
  11, 510, 13, 2, 517, 247, 129, 0, 316, 203, 474, 9, 509, 30, 103, 307, 188, 171, 205, 139, 249, 205, 32, 200, 85, 15, 248, 243, 515, 136, 83, 17, 210, 335, 3, 18, 81, 121, 516, 305,
  49, 302, 178, 117, 289, 297, 18, 118, 493, 301, 48, 298, 71, 11, 293, 341, 2, 12, 476, 333, 78, 337, 54, 518, 138, 14, 303, 129, 0, 474, 9, 509, 30, 106, 343, 517, 247, 97, 217, 194,
  183, 486, 215, 34, 212, 251, 243, 39, 244, 262, 341, 55, 338, 296, 333, 512, 251, 274, 261, 178, 117, 292, 297, 204, 137, 21, 134, 206, 249, 40, 252, 174, 121, 266, 265, 269, 283, 513, 13, 494,
  301, 2, 10, 48, 298, 71, 519, 14, 303, 129, 0, 474, 9, 509, 30, 106, 343, 517, 247, 97, 217, 194, 183, 486, 215, 34, 212, 251, 243, 39, 244, 262, 341, 55, 338, 296, 333, 292, 297, 103,
  307, 188, 171, 518, 138, 84, 19, 211, 337, 3, 16, 54, 334, 491, 299, 77, 11, 510, 13, 2, 520, 15, 129, 0, 474, 9, 509, 30, 106, 343, 517, 247, 97, 217, 194, 183, 486, 215, 34, 212,
  251, 243, 39, 244, 262, 341, 55, 338, 296, 333, 82, 135, 490, 299, 342, 334, 510, 13, 77, 11, 2, 521, 129, 0, 474, 9, 194, 183, 197, 267, 200, 309, 509, 30, 97, 217, 100, 229, 103, 307,
  106, 343, 517, 247, 486, 215, 34, 212, 251, 243, 39, 244, 262, 341, 55, 338, 296, 333, 520, 15, 512, 251, 519, 303, 49, 304, 275, 263, 290, 299, 510, 13, 2, 10, 59, 5, 77, 335, 342, 134,
  54, 336, 206, 249, 279, 283, 40, 252, 266, 265, 42, 260, 113, 39, 397, 40, 501, 310, 123, 522, 3, 310, 262, 245, 337, 0, 298, 343, 279, 283, 64, 279, 329, 38, 45, 280, 113, 261, 398, 252,
  42, 264, 266, 523, 245, 302, 11, 332, 14, 0, 474, 9, 521, 129, 316, 203, 315, 125, 312, 231, 77, 335, 54, 336, 298, 343, 71, 299, 59, 5, 262, 341, 55, 338, 104, 27, 292, 297, 48, 300,
  282, 289, 291, 307, 380, 186, 49, 304, 149, 73, 196, 133, 179, 119, 275, 263, 20, 130, 454, 353, 192, 179, 201, 311, 522, 3, 1, 6, 63, 181, 28, 176, 234, 327, 449, 152, 218, 201, 32, 204,
  182, 127, 393, 221, 19, 122, 146, 69, 183, 219, 11, 70, 35, 222, 150, 233, 254, 235, 37, 524, 131, 180, 118, 152, 328, 14, 0, 192, 179, 28, 176, 234, 327, 53, 330, 285, 289, 454, 353, 449,
  525, 130, 310, 305, 247, 0, 302, 51, 316, 203, 315, 125, 521, 129, 275, 263, 102, 29, 249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71,
  11, 68, 148, 183, 253, 217, 20, 132, 456, 42, 160, 97, 196, 187, 115, 265, 29, 184, 42, 260, 238, 215, 255, 225, 34, 212, 95, 27, 161, 93, 5, 30, 15, 94, 100, 229, 165, 227, 36, 526,
  310, 305, 247, 248, 282, 328, 4, 14, 0, 316, 203, 275, 263, 179, 119, 249, 205, 32, 200, 218, 153, 525, 130, 524, 180, 63, 7, 1, 2, 64, 279, 329, 38, 45, 280, 113, 261, 268, 251, 42,
  264, 40, 252, 266, 527, 305, 247, 248, 282, 328, 4, 14, 0, 302, 51, 316, 203, 315, 125, 521, 129, 249, 205, 32, 200, 181, 123, 19, 126, 147, 73, 246, 237, 443, 239, 38, 240, 129, 55, 9,
  52, 128, 71, 11, 68, 148, 183, 253, 217, 102, 29, 275, 263, 526, 310, 123, 41, 201, 131, 20, 132, 160, 97, 196, 187, 29, 184, 238, 215, 34, 212, 95, 27, 161, 93, 5, 30, 15, 94, 100,
  229, 165, 227, 36, 224, 255, 261, 42, 264, 266, 253, 40, 250, 334, 279, 268, 281, 45, 528, 180, 131, 284, 152, 328, 14, 0, 192, 179, 524, 118, 28, 176, 176, 287, 234, 327, 46, 288, 53, 330,
  285, 529, 135, 244, 302, 342, 282, 328, 298, 4, 14, 0, 316, 203, 315, 125, 302, 51, 521, 129, 203, 243, 206, 249, 39, 246, 249, 205, 253, 217, 32, 200, 181, 123, 218, 153, 246, 237, 19, 126,
  147, 73, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 527, 305, 49, 306, 103, 31, 276, 265, 291, 301, 48, 296, 280, 285, 292, 339, 55, 340, 105, 29, 5, 26, 95, 213,
  98, 225, 34, 214, 238, 185, 29, 186, 196, 133, 20, 130, 198, 269, 201, 311, 528, 180, 63, 7, 1, 2, 329, 38, 113, 261, 116, 267, 42, 262, 43, 270, 256, 227, 260, 229, 36, 530, 307, 28,
  228, 260, 0, 103, 31, 276, 265, 5, 26, 42, 262, 98, 225, 256, 227, 36, 531, 305, 247, 282, 138, 328, 4, 14, 0, 179, 119, 527, 248, 508, 532, 131, 28, 284, 307, 152, 282, 328, 4, 14,
  0, 198, 269, 201, 311, 528, 180, 63, 7, 1, 2, 329, 38, 113, 261, 116, 267, 530, 228, 43, 270, 260, 533, 302, 11, 332, 14, 0, 316, 203, 315, 125, 302, 51, 521, 129, 77, 335, 54, 336,
  298, 343, 279, 283, 211, 139, 74, 329, 71, 299, 59, 5, 523, 245, 529, 135, 21, 136, 83, 17, 3, 18, 86, 205, 32, 200, 181, 123, 218, 153, 246, 237, 248, 243, 19, 126, 39, 246, 147, 73,
  443, 239, 253, 217, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 531, 305, 49, 306, 103, 31, 291, 301, 48, 296, 292, 339, 55, 340, 280, 285, 105, 29, 5, 26, 95, 213, 34, 214,
  532, 131, 238, 185, 20, 132, 29, 186, 196, 534, 118, 40, 260, 116, 282, 138, 14, 0, 508, 249, 18, 120, 174, 253, 40, 250, 334, 279, 268, 281, 45, 535, 119, 352, 288, 14, 0, 80, 17, 176,
  287, 3, 18, 46, 284, 81, 121, 445, 536, 118, 130, 341, 28, 11, 332, 14, 0, 521, 129, 533, 302, 274, 261, 178, 117, 77, 335, 54, 336, 279, 283, 211, 139, 18, 120, 534, 40, 81, 19, 114,
  263, 123, 311, 3, 16, 42, 264, 83, 137, 115, 43, 392, 246, 456, 537, 130, 341, 28, 11, 332, 14, 0, 521, 129, 316, 203, 71, 299, 533, 302, 289, 297, 48, 300, 282, 289, 20, 132, 187, 157,
  536, 118, 80, 17, 535, 352, 3, 18, 221, 155, 86, 205, 24, 152, 32, 200, 218, 538, 41, 250, 260, 282, 0, 114, 263, 120, 281, 42, 264, 45, 278, 266, 253, 267, 249, 40, 539, 119, 131, 228,
  301, 260, 282, 328, 4, 14, 0, 521, 129, 192, 179, 159, 95, 173, 251, 493, 170, 228, 327, 53, 330, 230, 175, 236, 181, 377, 313, 28, 176, 344, 39, 61, 3, 538, 41, 437, 226, 7, 42, 256,
  263, 115, 265, 42, 540, 341, 28, 11, 332, 14, 0, 316, 203, 533, 302, 101, 27, 5, 30, 100, 229, 71, 299, 289, 297, 48, 300, 274, 261, 178, 117, 77, 335, 54, 336, 279, 283, 211, 139, 74,
  329, 59, 5, 537, 130, 539, 119, 534, 40, 120, 281, 538, 250, 45, 278, 207, 137, 64, 3, 392, 246, 1, 6, 249, 205, 63, 181, 32, 200, 524, 152, 218, 541, 153, 352, 0, 316, 203, 315, 125,
  521, 129, 474, 9, 312, 231, 218, 201, 220, 351, 32, 204, 57, 354, 182, 127, 249, 247, 393, 221, 19, 122, 389, 186, 146, 69, 183, 219, 149, 73, 11, 70, 35, 222, 150, 233, 254, 235, 37, 542,
  118, 242, 28, 288, 260, 116, 26, 342, 282, 138, 334, 328, 4, 14, 0, 521, 129, 18, 120, 454, 353, 534, 40, 174, 253, 114, 263, 120, 281, 123, 311, 42, 264, 45, 278, 115, 43, 64, 3, 1,
  6, 63, 181, 541, 153, 524, 131, 20, 132, 456, 247, 196, 187, 199, 271, 39, 244, 384, 543, 28, 11, 332, 14, 0, 521, 129, 316, 203, 71, 299, 533, 302, 289, 297, 48, 300, 282, 289, 274, 261,
  178, 117, 101, 27, 77, 335, 54, 336, 298, 343, 279, 283, 211, 139, 74, 329, 59, 5, 5, 30, 100, 229, 540, 341, 55, 338, 261, 243, 542, 118, 80, 17, 535, 352, 539, 131, 3, 18, 221, 155,
  20, 132, 86, 205, 187, 157, 32, 200, 24, 152, 218, 544, 119, 214, 301, 260, 282, 328, 4, 14, 0, 316, 203, 315, 125, 521, 129, 302, 51, 282, 289, 80, 17, 535, 352, 3, 18, 221, 155, 86,
  205, 32, 200, 181, 123, 218, 153, 246, 237, 19, 126, 24, 156, 147, 73, 443, 239, 187, 133, 38, 240, 20, 130, 129, 55, 159, 95, 195, 185, 539, 228, 9, 52, 166, 97, 128, 71, 15, 92, 11,
  68, 161, 213, 148, 183, 34, 216, 29, 186, 239, 545, 11, 332, 14, 0, 521, 129, 59, 5, 71, 299, 74, 329, 77, 335, 54, 336, 211, 139, 279, 283, 533, 302, 178, 117, 274, 261, 289, 297, 48,
  300, 282, 289, 543, 28, 96, 215, 99, 227, 544, 119, 454, 353, 534, 40, 541, 153, 114, 263, 117, 269, 120, 281, 42, 264, 45, 278, 257, 229, 64, 3, 36, 224, 1, 6, 258, 267, 63, 181, 43,
  270, 524, 131, 20, 132, 199, 546, 298, 328, 133, 118, 13, 332, 0, 521, 129, 474, 9, 196, 187, 190, 175, 78, 337, 54, 334, 210, 137, 72, 301, 510, 342, 48, 296, 263, 247, 289, 303, 292, 339,
  378, 547, 328, 133, 118, 332, 14, 0, 521, 129, 474, 9, 202, 313, 190, 175, 545, 11, 2, 12, 78, 337, 54, 334, 278, 281, 210, 137, 60, 7, 375, 5, 1, 2, 374, 38, 372, 279, 67, 309,
  113, 261, 45, 282, 269, 253, 546, 298, 290, 305, 381, 288, 177, 121, 448, 296, 479, 263, 289, 303, 42, 264, 49, 306, 276, 548, 353, 156, 14, 0, 316, 203, 88, 17, 221, 155, 3, 18, 24, 152,
  86, 205, 218, 201, 32, 549, 130, 118, 332, 14, 0, 474, 9, 521, 129, 545, 11, 2, 12, 78, 337, 54, 334, 278, 281, 60, 7, 20, 132, 187, 157, 190, 175, 193, 181, 196, 187, 547, 328, 229,
  173, 235, 179, 284, 287, 406, 351, 27, 170, 28, 176, 228, 327, 61, 3, 387, 311, 548, 353, 407, 289, 57, 354, 46, 284, 389, 246, 175, 117, 445, 120, 205, 139, 525, 305, 174, 253, 508, 249, 322,
  261, 320, 29, 40, 250, 456, 42, 265, 263, 115, 265, 42, 550, 288, 118, 332, 14, 0, 316, 203, 474, 9, 315, 125, 302, 51, 549, 130, 198, 269, 195, 185, 186, 155, 159, 95, 545, 11, 2, 12,
  78, 337, 54, 334, 210, 137, 72, 301, 454, 353, 541, 153, 24, 156, 449, 326, 219, 205, 228, 171, 32, 200, 396, 329, 181, 123, 246, 237, 248, 243, 381, 299, 19, 126, 510, 342, 48, 296, 147, 73,
  443, 239, 106, 31, 263, 247, 289, 303, 38, 240, 39, 244, 129, 55, 252, 215, 9, 52, 128, 71, 11, 68, 148, 183, 29, 186, 239, 217, 34, 212, 95, 27, 161, 93, 5, 28, 15, 96, 416, 227,
  102, 305, 166, 229, 36, 224, 49, 306, 255, 261, 258, 267, 180, 121, 276, 265, 43, 270, 42, 262, 419, 41, 118, 43, 479, 308, 7, 38, 122, 551, 263, 182, 118, 332, 14, 0, 474, 9, 521, 129,
  550, 288, 177, 121, 18, 116, 178, 303, 172, 249, 549, 130, 545, 11, 2, 12, 78, 337, 54, 334, 297, 341, 210, 137, 265, 251, 275, 305, 479, 308, 40, 252, 49, 306, 67, 3, 103, 31, 444, 214,
  96, 29, 486, 246, 5, 26, 263, 343, 104, 339, 55, 552, 260, 262, 216, 182, 289, 118, 340, 0, 177, 121, 18, 116, 178, 303, 42, 264, 266, 253, 276, 307, 448, 296, 49, 304, 292, 339, 102, 29,
  55, 342, 106, 31, 263, 247, 5, 26, 486, 215, 95, 213, 34, 553, 305, 216, 182, 13, 332, 0, 102, 29, 290, 299, 510, 342, 106, 31, 263, 247, 5, 26, 486, 215, 95, 213, 34, 554, 214, 30,
  224, 216, 94, 0, 34, 212, 161, 93, 15, 96, 416, 227, 166, 229, 36, 555, 182, 118, 332, 14, 0, 474, 9, 550, 288, 177, 121, 18, 116, 178, 303, 549, 130, 195, 185, 159, 95, 545, 11, 2,
  12, 78, 337, 54, 334, 297, 341, 29, 186, 239, 217, 551, 263, 552, 260, 255, 225, 553, 305, 49, 306, 103, 31, 554, 214, 96, 29, 486, 246, 5, 26, 263, 343, 104, 339, 55, 556, 156, 154, 14,
  0, 548, 353, 24, 152, 541, 557, 118, 332, 14, 0, 302, 51, 315, 125, 316, 203, 549, 130, 186, 155, 555, 182, 148, 69, 556, 156, 219, 205, 32, 200, 181, 123, 246, 237, 19, 126, 147, 73, 443,
  239, 11, 70, 38, 240, 128, 53, 129, 55, 9, 558, 31, 131, 2, 282, 264, 304, 250, 0, 521, 129, 100, 229, 103, 307, 49, 302, 274, 261, 538, 41, 42, 262, 437, 226, 256, 559, 131, 182, 2,
  253, 304, 250, 340, 0, 521, 129, 269, 283, 266, 265, 558, 31, 444, 214, 96, 29, 486, 246, 5, 26, 263, 343, 104, 339, 55, 560, 332, 14, 0, 521, 129, 302, 51, 315, 125, 474, 9, 316, 203,
  545, 11, 2, 12, 78, 337, 54, 334, 210, 137, 278, 281, 297, 341, 557, 118, 80, 17, 173, 251, 179, 305, 451, 252, 3, 18, 269, 283, 86, 205, 45, 278, 32, 200, 64, 3, 372, 4, 181, 123,
  246, 237, 62, 179, 19, 126, 147, 73, 443, 239, 38, 240, 129, 55, 9, 52, 128, 71, 11, 68, 148, 183, 559, 131, 20, 132, 187, 157, 193, 181, 548, 353, 28, 176, 535, 288, 234, 327, 407, 561,
  119, 214, 352, 14, 0, 316, 203, 560, 332, 209, 135, 80, 17, 179, 305, 535, 288, 3, 18, 282, 301, 84, 139, 86, 205, 21, 136, 32, 200, 204, 245, 248, 243, 39, 246, 476, 340, 253, 217, 105,
  29, 293, 299, 34, 212, 48, 296, 95, 27, 289, 303, 5, 30, 49, 306, 103, 562, 19, 341, 304, 118, 214, 0, 316, 203, 262, 245, 105, 29, 81, 121, 86, 205, 18, 116, 32, 200, 178, 303, 248,
  243, 49, 306, 39, 246, 103, 31, 253, 217, 5, 26, 34, 212, 95, 563, 341, 304, 214, 133, 14, 0, 521, 129, 474, 9, 187, 157, 548, 353, 561, 119, 196, 187, 190, 175, 560, 332, 296, 339, 209,
  135, 105, 29, 262, 245, 562, 19, 3, 16, 83, 137, 21, 138, 205, 247, 389, 355, 39, 242, 57, 350, 251, 213, 406, 172, 34, 216, 229, 329, 97, 31, 378, 302, 5, 26, 101, 564, 136, 328, 300,
  246, 118, 133, 333, 0, 521, 129, 474, 9, 196, 187, 190, 175, 296, 339, 209, 135, 21, 138, 378, 302, 208, 253, 274, 261, 289, 297, 48, 298, 448, 289, 381, 565, 343, 118, 133, 14, 0, 474, 9,
  521, 129, 316, 203, 187, 157, 548, 353, 196, 187, 560, 332, 263, 247, 294, 301, 389, 355, 57, 350, 406, 172, 229, 329, 564, 136, 83, 17, 204, 245, 3, 18, 39, 242, 86, 205, 248, 201, 32, 566,
  19, 214, 133, 14, 0, 316, 203, 521, 129, 474, 9, 560, 332, 296, 339, 187, 157, 548, 353, 561, 119, 565, 343, 55, 340, 563, 304, 262, 245, 190, 175, 209, 135, 84, 139, 86, 205, 89, 355, 21,
  136, 508, 249, 32, 200, 57, 350, 207, 251, 40, 252, 248, 243, 406, 172, 269, 283, 39, 246, 229, 329, 527, 4, 375, 567, 214, 133, 14, 0, 521, 129, 474, 9, 187, 157, 548, 353, 196, 187, 190,
  175, 560, 332, 296, 339, 209, 135, 561, 119, 565, 343, 55, 340, 105, 29, 262, 245, 566, 19, 3, 16, 83, 137, 21, 138, 205, 247, 389, 355, 39, 242, 57, 350, 251, 213, 406, 172, 34, 216, 229,
  329, 97, 31, 378, 302, 5, 26, 101, 568, 136, 342, 118, 212, 28, 352, 133, 333, 0, 474, 9, 521, 129, 202, 313, 196, 187, 190, 175, 187, 157, 296, 339, 209, 135, 21, 138, 205, 247, 389, 355,
  57, 350, 406, 172, 229, 329, 375, 5, 564, 300, 378, 302, 291, 307, 101, 27, 178, 117, 5, 30, 351, 569, 201, 68, 0, 315, 125, 302, 51, 181, 123, 246, 237, 19, 126, 147, 73, 443, 239, 11,
  70, 38, 240, 128, 53, 129, 55, 9, 570, 133, 14, 0, 316, 203, 560, 332, 160, 97, 187, 157, 196, 187, 548, 353, 567, 214, 96, 29, 162, 95, 238, 185, 15, 92, 29, 182, 161, 213, 148, 69,
  569, 201, 32, 204, 86, 19, 3, 16, 80, 119, 83, 137, 565, 343, 568, 571, 307, 136, 14, 0, 316, 203, 521, 129, 570, 133, 20, 130, 159, 95, 195, 185, 186, 155, 556, 156, 219, 205, 32, 200,
  569, 68, 148, 183, 29, 186, 239, 217, 560, 332, 209, 135, 21, 138, 205, 247, 486, 215, 296, 339, 248, 243, 39, 244, 262, 341, 55, 342, 106, 31, 554, 224, 255, 261, 208, 253, 180, 121, 276, 265,
  478, 250, 42, 262, 265, 572, 17, 170, 14, 0, 316, 203, 521, 129, 570, 133, 20, 130, 195, 185, 186, 155, 556, 156, 219, 205, 32, 200, 569, 68, 148, 183, 29, 186, 239, 217, 248, 243, 560, 332,
  296, 339, 209, 135, 83, 137, 21, 138, 205, 247, 486, 215, 39, 244, 34, 212, 262, 341, 95, 27, 55, 342, 106, 31, 294, 301, 5, 28, 102, 305, 571, 307, 49, 302, 289, 297, 48, 298, 491, 573,
  305, 282, 264, 247, 248, 14, 0, 521, 129, 474, 9, 560, 332, 277, 279, 45, 280, 65, 5, 570, 133, 20, 130, 201, 311, 275, 263, 527, 328, 42, 260, 74, 11, 113, 39, 2, 12, 329, 3, 78,
  337, 332, 574, 351, 118, 14, 0, 521, 129, 316, 203, 474, 9, 570, 133, 20, 130, 186, 155, 556, 156, 219, 205, 32, 200, 248, 243, 218, 153, 201, 311, 198, 269, 560, 332, 277, 279, 209, 135, 231,
  171, 286, 285, 572, 17, 3, 18, 81, 121, 84, 139, 18, 116, 21, 136, 508, 249, 476, 340, 178, 303, 204, 245, 207, 251, 105, 29, 39, 246, 40, 252, 266, 265, 269, 283, 45, 280, 65, 5, 573,
  305, 49, 306, 532, 328, 74, 11, 2, 12, 60, 7, 1, 2, 329, 38, 113, 261, 116, 267, 530, 228, 43, 270, 260, 575, 118, 14, 0, 521, 129, 316, 203, 474, 9, 570, 133, 20, 130, 186, 155,
  556, 156, 219, 205, 32, 200, 248, 243, 218, 153, 222, 355, 201, 311, 198, 269, 560, 332, 277, 279, 209, 135, 574, 351, 57, 352, 88, 17, 454, 288, 3, 18, 177, 121, 84, 139, 18, 116, 21, 136,
  508, 249, 476, 340, 175, 285, 178, 303, 204, 245, 207, 251, 105, 29, 39, 246, 40, 252, 266, 265, 269, 283, 45, 280, 573, 305, 65, 5, 49, 306, 532, 328, 74, 11, 2, 12, 60, 7, 1, 2,
  329, 38, 113, 261, 116, 267, 530, 228, 43, 270, 260, 576, 39, 307, 14, 0, 521, 129, 316, 203, 560, 332, 570, 133, 20, 130, 186, 155, 556, 156, 219, 205, 32, 200, 248, 243, 575, 118, 80, 17,
  3, 18, 84, 139, 476, 340, 105, 29, 198, 269, 113, 261, 116, 267, 530, 228, 43, 270, 260, 577, 282, 307, 14, 0, 521, 129, 316, 203, 474, 9, 576, 39, 560, 332, 570, 133, 20, 130, 186, 155,
  556, 156, 219, 205, 32, 200, 248, 243, 575, 118, 80, 17, 3, 18, 84, 139, 476, 340, 293, 299, 291, 301, 48, 296, 280, 285, 105, 29, 218, 153, 201, 311, 277, 279, 45, 280, 329, 3, 65, 5,
  1, 6, 532, 328, 60, 13, 74, 11, 2, 578, 307, 14, 0, 575, 118, 173, 251, 276, 265, 576, 39, 577, 282, 121, 43, 269, 253, 7, 40, 40, 248, 114, 263, 264, 261, 42, 579, 14, 0, 316,
  203, 474, 9, 521, 129, 560, 332, 570, 133, 20, 130, 159, 95, 186, 155, 556, 156, 219, 205, 32, 200, 248, 243, 575, 118, 80, 17, 179, 305, 3, 18, 84, 139, 476, 340, 105, 29, 293, 299, 578,
  307, 49, 302, 101, 27, 274, 261, 289, 297, 5, 30, 48, 300, 100, 229, 72, 13, 493, 170, 2, 10, 228, 327, 59, 5, 74, 329, 53, 330, 539, 282, 230, 175, 377, 313, 344, 39, 350, 580, 117,
  0, 579, 14, 79, 581, 135, 0, 579, 14, 82, 582, 201, 0, 579, 14, 85, 583, 351, 0, 579, 14, 87, 584, 204, 0, 582, 201, 316, 203, 32, 585, 127, 0, 584, 204, 182, 586, 247, 0, 584,
  204, 249, 587, 221, 0, 584, 204, 393, 588, 122, 0, 585, 127, 315, 125, 19, 589, 69, 0, 588, 122, 146, 590, 219, 0, 588, 122, 183, 591, 222, 0, 590, 219, 587, 221, 35, 592, 235, 0, 591,
  222, 254, 593, 232, 0, 592, 235, 312, 231, 37, 594, 71, 0, 593, 232, 150, 595, 72, 0, 594, 71, 589, 69, 11, 596, 187, 0, 595, 72, 149, 597, 355, 0, 596, 187, 474, 9, 521, 129, 586,
  247, 389, 598, 352, 0, 597, 355, 583, 351, 57, 599, 173, 0, 598, 352, 232, 600, 287, 0, 598, 352, 287, 601, 42, 303, 0, 599, 173, 579, 14, 600, 287, 521, 129, 596, 187, 586, 247, 289, 297,
  355, 326, 283, 285, 46, 288, 282, 301, 48, 298, 293, 341, 228, 171, 27, 174, 190, 133, 20, 130, 201, 311, 274, 261, 101, 27, 318, 29, 5, 30, 106, 343, 336, 214, 55, 338, 252, 245, 261, 243,
  39, 602, 303, 0, 579, 14, 599, 173, 600, 287, 474, 9, 580, 117, 521, 129, 581, 135, 596, 187, 101, 27, 289, 297, 355, 326, 228, 171, 283, 285, 27, 174, 46, 288, 190, 133, 177, 121, 282, 301,
  20, 130, 18, 118, 48, 298, 201, 311, 173, 251, 179, 305, 71, 11, 2, 12, 78, 337, 601, 42, 115, 265, 121, 283, 124, 313, 50, 308, 67, 3, 558, 31, 332, 281, 5, 28, 330, 603, 179, 2,
  300, 0, 521, 129, 474, 9, 599, 173, 600, 287, 62, 5, 192, 131, 235, 329, 1, 6, 20, 132, 60, 13, 190, 175, 2, 10, 27, 170, 71, 299, 228, 327, 48, 296, 53, 330, 280, 285, 285, 289,
  46, 604, 326, 2, 263, 282, 0, 602, 303, 579, 14, 600, 287, 474, 9, 521, 129, 596, 187, 581, 135, 275, 305, 49, 306, 103, 31, 265, 251, 355, 296, 280, 285, 46, 288, 285, 331, 53, 328, 74,
  11, 2, 12, 78, 337, 332, 281, 327, 249, 45, 278, 40, 252, 277, 333, 208, 139, 54, 334, 21, 136, 210, 605, 2, 263, 282, 0, 602, 303, 599, 173, 474, 9, 521, 129, 596, 187, 579, 14, 275,
  305, 49, 306, 291, 301, 103, 31, 603, 179, 604, 326, 228, 171, 234, 177, 27, 174, 28, 180, 190, 133, 63, 7, 20, 130, 1, 4, 59, 11, 65, 281, 2, 12, 45, 278, 78, 337, 267, 249, 331,
  606, 3, 312, 0, 599, 173, 579, 14, 521, 129, 596, 187, 600, 287, 61, 177, 67, 309, 50, 310, 201, 131, 20, 132, 190, 175, 193, 181, 27, 170, 28, 178, 228, 327, 235, 329, 355, 296, 53, 330,
  280, 285, 285, 289, 46, 607, 327, 2, 282, 0, 599, 173, 600, 287, 580, 117, 602, 303, 474, 9, 521, 129, 596, 187, 579, 14, 605, 263, 228, 171, 234, 177, 283, 285, 27, 174, 46, 288, 190, 133,
  177, 121, 282, 301, 20, 130, 18, 118, 603, 179, 179, 305, 28, 180, 49, 306, 63, 7, 103, 31, 276, 265, 1, 4, 42, 260, 59, 11, 264, 249, 2, 12, 331, 336, 78, 608, 2, 282, 0, 581,
  135, 580, 117, 474, 9, 602, 303, 600, 287, 596, 187, 521, 129, 579, 14, 605, 263, 607, 327, 355, 296, 280, 285, 46, 288, 177, 121, 285, 331, 18, 118, 53, 328, 179, 305, 74, 11, 49, 306, 2,
  12, 276, 265, 78, 337, 42, 260, 332, 281, 322, 252, 45, 278, 208, 139, 277, 333, 21, 136, 54, 334, 210, 609, 285, 0, 579, 14, 521, 129, 596, 187, 280, 297, 283, 327, 355, 610, 288, 0, 609,
  285, 600, 287, 46, 611, 121, 0, 610, 288, 177, 612, 118, 0, 611, 121, 580, 117, 18, 613, 305, 0, 612, 118, 179, 614, 306, 0, 613, 305, 602, 303, 49, 615, 265, 0, 614, 306, 276, 616, 39,
  313, 0, 521, 129, 596, 187, 614, 306, 202, 133, 20, 130, 198, 269, 124, 43, 113, 261, 116, 267, 318, 29, 530, 228, 43, 270, 260, 617, 3, 0, 521, 129, 615, 265, 580, 117, 613, 305, 606, 312,
  124, 43, 202, 133, 20, 130, 201, 311, 616, 39, 7, 40, 329, 282, 114, 263, 269, 253, 42, 260, 322, 618, 282, 0, 617, 3, 608, 619, 7, 0, 618, 282, 66, 620, 43, 0, 618, 282, 121, 621,
  253, 0, 618, 282, 269, 622, 4, 0, 619, 7, 617, 3, 1, 623, 261, 0, 621, 253, 613, 305, 580, 117, 322, 624, 311, 0, 622, 4, 68, 625, 262, 0, 623, 261, 615, 265, 42, 626, 41, 0,
  625, 262, 114, 627, 38, 0, 626, 41, 620, 43, 7, 628, 309, 0, 627, 38, 122, 629, 313, 0, 627, 38, 616, 630, 0, 628, 309, 629, 313, 624, 311, 50]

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

theorem sat_all (col : ℕ → Fin 3) (hp : ∀ e ∈ Ed, col e.1 ≠ col e.2) (ha : (col 10).val = 0)
    (hb : (col 17).val = 1) : FormulaSat Fm := by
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
  have hab : col 10 ≠ col 17 := hcol (10, 17) (by decide)
  obtain ⟨σ, h0, h1⟩ := perm3 _ _ hab
  apply unsat
  apply sat_all (fun v => σ (col v))
  · intro e he h; exact hcol e he (σ.injective h)
  · simp [h0]
  · simp [h1]

end PEqualNP.Outside.L_lib_27698_aux

theorem PEqualNP.Outside.L_lib_27698 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 29), (0, 46), (0, 51), (1, 49), (1, 54), (1, 55), (2, 19), (2, 22), (2, 33), (2, 58), (3, 18), (3, 23), (3, 24), (3, 48), (4, 35), (4, 37), (4, 50), (4, 56), (5, 7), (5, 9), (5, 34), (5, 36), (6, 43), (6, 44), (6, 46), (6, 51), (7, 10), (7, 20), (8, 10), (8, 11), (8, 39), (9, 12), (9, 26), (9, 52), (10, 12), (10, 13), (10, 14), (10, 16), (10, 17), (10, 18), (10, 23), (10, 27), (10, 32), (10, 34), (10, 38), (10, 45), (10, 52), (11, 20), (11, 30), (11, 38), (12, 36), (13, 18), (13, 39), (13, 53), (14, 24), (14, 26), (15, 21), (15, 35), (15, 37), (16, 31), (16, 42), (17, 20), (17, 33), (18, 57), (19, 41), (19, 47), (19, 50), (20, 33), (20, 36), (21, 25), (21, 28), (21, 29), (21, 30), (21, 44), (21, 51), (22, 40), (22, 41), (22, 55), (23, 41), (23, 42), (24, 32), (24, 57), (25, 33), (25, 58), (26, 34), (26, 57), (27, 48), (27, 53), (28, 54), (28, 58), (29, 54), (30, 35), (31, 39), (31, 45), (31, 53), (32, 48), (33, 39), (33, 40), (33, 45), (35, 40), (36, 38), (37, 43), (37, 44), (40, 56), (41, 43), (41, 46), (42, 48), (42, 53), (43, 50), (46, 55), (47, 49), (47, 54), (47, 58), (49, 50), (49, 56), (52, 57), (55, 56)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27698_aux.nocol
