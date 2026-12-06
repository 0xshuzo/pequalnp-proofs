import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27833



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

end PEqualNP.Outside.L_lib_27833

namespace PEqualNP.Outside.L_lib_27833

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

end PEqualNP.Outside.L_lib_27833

namespace PEqualNP.Outside.L_lib_27833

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
  [(0, 11), (0, 41), (0, 46), (0, 48), (1, 27), (1, 35), (1, 36), (1, 60), (2, 27), (2, 35),
   (2, 44), (2, 50), (3, 6), (3, 7), (3, 53), (4, 27), (4, 33), (4, 36), (4, 59), (5, 13),
   (5, 16), (5, 21), (5, 38), (6, 18), (6, 25), (6, 39), (7, 14), (7, 28), (7, 39), (8, 10),
   (8, 34), (8, 57), (8, 58), (9, 15), (9, 20), (9, 23), (9, 31), (9, 33), (9, 36), (9, 40),
   (9, 43), (9, 48), (9, 54), (9, 60), (10, 11), (10, 28), (10, 42), (11, 24), (11, 30), (12, 17),
   (12, 29), (12, 49), (12, 51), (13, 19), (13, 29), (13, 49), (14, 24), (14, 53), (15, 21), (15, 38),
   (16, 19), (16, 35), (16, 44), (17, 18), (17, 30), (17, 33), (17, 47), (17, 59), (18, 26), (18, 55),
   (19, 20), (19, 23), (20, 29), (21, 43), (21, 49), (22, 26), (22, 42), (22, 53), (23, 44), (24, 28),
   (24, 41), (25, 26), (25, 53), (26, 30), (27, 52), (28, 58), (29, 48), (30, 42), (31, 44), (31, 50),
   (32, 40), (32, 43), (32, 49), (32, 51), (34, 42), (34, 53), (35, 38), (37, 47), (37, 53), (37, 56),
   (38, 60), (39, 55), (39, 58), (40, 45), (41, 53), (45, 51), (45, 52), (45, 54), (46, 47), (46, 53),
   (47, 55), (50, 52), (50, 54), (51, 59), (52, 59), (53, 57), (55, 56), (56, 57), (56, 58)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]

def cert : List ℕ := [
  0x115a197420390516f3837c2d3c5d7cddcaeea0a9a40004382e07c2c4909a8272340600a300485cc82f470a01058080ad125b74a7036960d26e66959828038fa15a8e74fd222e84006012dd9e031f910ba153495dd4999abe6ee00022e07c2c4909a829e2e99c2c0517024326518a3c54082d04052882cba1341b4a0693b344bb39441c24035432123b11101820031172521b2e042c7fd116c205d9ca025d0a9a4aeea43c993335002e07c2c4909a829e22174d018028c01217320bd1c2804160202b4496dd29c0da58349b99a559aa00e1181aa39d125a2153495dd4999a8005892135053c445d9c8d018028c01217320bd1c2804160202b4496dd29c0da58349b99a559aa00e1181aa3911258a8a0c10818899210594153495dd487932666a001f0b12426a0a7889012e87d62e15ab5ca00f27038a6e526b66543394c75001742a00aa7a59804004a962084a400203cba112dc285cd612c3df6d97c04cc50da42f842c1a62f480006a4ccce2119ca63b2d732002e5407945bc833f94cf2740a8880e797a894fa660ca16390816caea907a8b1044c7a7bd854f5bacc0691217ccf2315c11dcbd05253cc90006a08185109752cde256bbddb25c32048240431be41e5d850ba1a16089861f49600857f4b5e90000d49899832153cc58eaf348064c41247ca8cafa3b9791a160019a1a168c1f0020059806247c00800ee5e600e00000b58017a38000028e545d0e00000919456e38000020a4a5a0e0000079921623800001b646570e000006490d5638000017a40540e0000046859443800000ba0b,
  0x115a195f4078dceafa3a2aa07e9667a640004382e23d63199cd0c9117025581e189a1572c0c01524720a9a40004382e15c3e13058594155069272f4acb52ee97c0ad581e2d041fa4455a40ae8d0300858090191462688b0c030058ce1df7782cbac2e6aa10de83657009dc7698de15cb64aa0ea4031a9e6e3b89a60e69f6f17a51dc2976a282a63000123cae7855a895013aa477594e56f3e320555074354d54f36d01253072cfacd3edefe163b85303a34064951883b514ba1022030720a0990ab79c21e406f85a79515dcd34ebc9d9ba2e503750bc6e757d180008705c47ac745544cd401c4d06d470d4ca1ce41413294df0ea629ea83aa9e7ab03bada74680a19a986ea157d01e373abe8d3b3772d9ebb9a00010e0b88f58e8a9e5429882a47fd108acf5b08176a380d69a02467a65172869d79fb790001170aea2a7866a618c87171db154072e013d3f38e3b48023ce4a65554e2c80d6a06cb68090840c67a647e9600349fc4019a981029458ad0cee149c828edb71be1c00383c04d4d52cb124a255078900d56b1c8ec4000115cfc22105481843c8d13217f0b1401c81d19473a0022a009e5da8c56fb983e484940d00804976701c820002249f84951020528815a19341b39051333237c2c0070132713e85163fe8901652d84040062eda243629201a4766a50349798bf056f9211147e020101c8f1a1845f071c18c86c903adb904ed2124670efbbc38eccd1ae80008b88f0f99c927050d000203910063f7e0ac880d7dcc08ecd4a0692ee92d040b28e1702462680c0142e641402092d1,
  0x17dde1c7662cbac2e6a000123cae785588026a650c840917a44628f56078b41055cb0aee7002b8b02c49a3ed1521d3804f55538023d56a6389c8ad0d25e629566bf0564606be484451f801f4484900d580c1fb1886c555078900d56cb48ecd4a0692f317e0adf242228fc04020391e34308be0d26e78e0c4ac1090e2cb68fa80e46009a7dbc5e94000123cae20530b0fa8c0b1deab040a5162b32bb8521802bb5261533001e0260b0b5540814a2c5665770a4300576a4c2a66160245e9118a3d581e2d041572c2bb9d24802cbac2e6aa10de825d70d8a383190e2ea039a7aae9b0e4fc2c4e8437050e68667a647e9657d01e373a2aa00004382e23d6319a1858ffa240648b61022030bb9d22e44a20e286669a0da751303658a81042060a5164163bb852ac0f3b526ab480b0ba999aa1e4cafa03c6e600021c171631f0993d412eb1c800c5607886cb55cb204aa491740004382e15c3e1327a822c2e8de8680a09c9272c550795aab70da05a93a90e9d829aae71df6f57d01e373abe8e8aa81fa599e9913a10dc1439a180004382e23d6319d3d56e72b04124802cbae8437a0aaa06cb2da3c840c1802482c717a455f40a2aa07e9667a644e844fc2cdc1439a185a93760a5df6f78dcdc368a90eaab9cabe8c0004382e23d6319d3d5aab163fe8901922d840880c2ee748b9128838a199a68369d448a810293205954999aa1e4c00021c170ae1f0993c2c81505540917a44628f56078b41055cb0aee749200b2eba10de82aa70da05a93a90e9d829aae71de8b0b9929c39140229aa513aa6a310,
  0x1431088900568286e9b19a59a4241f031a35a20b2800ce210d202ac18c771321b253072e413d3f38e3b48023d507055542205db456ea92403602ca23b108086aee82ac3a228feab697109df37770d950f26a00de86a84bcb886c857286378572d92403155cf8669fa9e6e3b89af0f29839b0dca9f6f770a5da8a00011711eb109d4550a23c10c2b7dcc1fa444a0680c0249b30063f000112cf8228fc308b92a2643021628038ffa227e70005121a00b7548919f5969a6dfc2c1b02a074680b286a975d080800c5bb3c7ec3220348ecd4a069272f7c0adfa44249040c02019162c308ce1df77868d7400045c0ca34424b50d501a49cbd2ee97c0acb4107e910ae8d0300858090191462688b0c030058ce1df7782cbac2e6aa10de82864acb482c7aee81581eab2a42a6317a523785900c63b89a60e69f6f770a5da8a00011711e13a8aa144780c954ae508713f3850c856c2044061774645c96042c80d69fec9680907c0c69a6c86981b0286a9dad0eeb39867d710f26002e14432ae1028286881c82950549bd08262ed155157d1bc6e6afa000008705c47ac65d340c01218028b55417320a0102b44a70ba2f48ab03cab47c0eb6d21233eb81534d006f43215354aafa03c6e757d1d1550414bb453434050cd0c375080008705c47ac6262e861132445c8a002c51071fec950ccc7c5d4d06d3e8543c99333500010e0b8b189a83024e174e493960fd8c2d4800008705c09a82ab47b187c0c5507886c556cb490ac4a069268f4bcc5f82b7c90804020391e34308be0e383190d91c8ad16aaa3387,
  0x115905950059d6f32e3b3165d7421bd0560314abc10ca386d462000022e23d62139ce88864c8c814ce400d541601e57e7c3f632a83cad15abd90374c165d6e3b33eef119c380008b88f58aa030a190c563caf8aec33f4acb400048f58aa0302c389f518572b4572d56079282b55cfabc3cb0a019f591fb25fc2c81b2d5ec81ba6084b3a8c40b2eb71d99f7788ce1c00045c47ac4731850e00b31d54ed157d0381015c1da4e59594e2a83c320555744ad9f8d5415bcc80008b88f50c6cae1f33ac280b555874e413d5542e1b14706321c2c686117228080407223f056f997a483497749682057468b0122f48ab03d53d0aae7c000247aa0302c389f51857252be2b050dd3c35575707759cf5487557b53904f5550b86c51c18c870b1a5425d644567ad840bba340858ffac8cd32ce58a8e1b5188165d6e3b356f3200022e23d62398c28700212cc3cad48aad8c2e048f8182d469054856083f662af9716dd200020c0b0422225d643aaae8aafa0b00f2b83ba9da2be9faca71c0801902926cc1aa5c88ad200310f231fb25fc2c81d6c6e9b69091a35dade6400045c47ac4a2a1c0084ce588245a9017a39541e2c0415ac757cb8b6e9200312c3f1fb0c88ad80ab086af1aabaaaa1ace61f37770d959f5c43c98aeea51c36a31000011711eb11cc6141583348c0d4a0688a3f4bba4b4102ca385c0949cb05a90550795b3fb00f2be9f190295ec824b146e9800012c4302b3e06843578eaa7a1abe82bc3cae0eec2a0ada740162ac5506aae060fd9241623f8584606c0e8c4968ae840b75480170a2,
  0x1ad81c8302161201affa21159e1733bbd28354b91d890165000091eb109a882f20adc822976dc5e370af0f2a0a1b0e8aa83aabdaaa79e7209eb03b70d8aba9e8e0c46c0a90e1466998d0c19c24ade66338771d99a35d0047ac4ee1a34a2d4318020528815995341b0c01533350a9a400260b272826551c0594ba1010018b7678fd86440691d9a940d1254493739582059470b8122d3325e5c43642b908ad4327d0afdbca766e8b9416dd9632e89cc600021c1711e18514343aa9e86af9daf0f2a039aaa9ec372a7dbe9aa5770a5e28c1502052640b015da930a998326b72d9c00708f5884d451699840b767aed464406c0594476212544400624e583f6300008b8453f13c4255a1c1435500dd31601e108195f9f0fd8caa0f10508335322e50fdbc80008b8b15153cac572133b561d540735553d3edf4d52bb852f1460a81029320580b53d0bb5261533578782c04d867e2f48864d6e5b3800e11eb1098614556a1840b767aed4644524059400022e114fc4f2b88284048c52a2d483c052aa0f3bee4ad9fd80795f4f8c814af640dd3042598d534d01233eb23f64bf85903a340648ba1022030b79c21e409e0e286662f33a68361602b4ebc9d9ba2e505b76064d7444328e1a720a3b51499439bd081531d8cba00021c1711e1398c7961b957e7cee14aa83cf14aabd2430048b56493662b58e445690018005c589d8a22d0b90d001f109661a4bcb92ae857078b01055a40ae8d00169589216ac814374f0d55d5c1dd673d521d55ed4e413d5542e1b14706321c2c6950975911586334b0f81843,
  0x149be6ee00022e23d62130b6829ea61084ead51cd202ac4e1946aae0b992aaa114022a37015a31e0297789c7c0c208410f264ccd59f5c70d96b398002e23d62133b2829ea61088810adb484902163453501920d014880c0dd3c8b9157076a20e56f3ea199d50749a0dd4f4357cea75135e1e540722a04586e54fb78a516334b3fd9200b10990c98675613d4c1fbbc4e3bade7eba9eaa0e86c0aa9e84669fabe76bc3ca80e6c372a7dbddc2978a305408149902c654ecd144ad80b286a9743c9ab398002e2c42676506984222104201843c8d17227f0b144b181d6e02ca69090800c67a647e9619035de8b218ac50084bba6a37015a30b410782a9a35d44c9cb2eb0b9a8ae8d00011711eb1098602da18353c36055707635505673d601e548755f3355ed4e413d5542e1b14706321c2c6950e3b356f3200022e23d62a1d412c42770c81a99190299c801aa806e98a10dec03c21036828fafcf87ec6550795e4156a445c09b19744e63a28680004382e23c301602536d2180d8143550580795f3355ed4e413b86c51722c706202014870a0723c6950e3b35086f412091586334b0f81a979710d91632e89cc6ef4a00008705c47a882c17abc82a1a8dc2a83a780a6a7a176dc4011e77382ad5f330a5e37076dc6a0a1af0f2a8aeb0a8068ac802b547344e196b39870d959f5c43c982e6777a5000b88f5884c2f2111282411bd0d63413933eb293663f8584406c0e8ca39d125a2ba102dc83016511d88400658cba273180008705c47a882c179087c0d9a289529c32a1e4d401bd0c61172280804d3,
  0x1a0842a83a4fa16af9d4ea248ac3a80e454081f0329f6f14a2c82c7770a5581ea9e85db7155cfa9aa5001c1711eb10995cf02150abe080f2ae7cad63d78784055d86e4ee010b55519c3beef0597585cd400022e23d62132b9e14c2150c05204f21d0c187e91117250300a042c01915ff598b0c19c2469a6c6c0a80b28800c1fb19541e56cfc6aa0b00f2bf71760a5132768d7400045c47ac4ae7810a86ee012659c80190286aa01fb19541e56cfc00045c4795d43b08d8148067a647e96b00f0640aafdc46a97760a4801477a2e8437140228b3715a2538854f036820581b2c6e98b1974326857a4a9aa578a5460091398c0004382e23c43028e69f6fa8e75dc29ab0e9db71a9e7abc3cac2b8680ab0cfeaaa719a99588472d9e8837a185082ca8003400b88f5884cae785306d02025013c0d500d015601e0cd395fb8d6076ec14d7740ef558b555562156f3319c3beef0597585cd4000247ac426573c298362050c28ab20a5ddc291a029db7119a7ebc3c16aaac2808ce1df7782cbac2e6aa10de8b284528d742067d656f441fb25fc2c00011711eb10995cf0a60da05404f4001a2c7fd1203245b08110185dce917225107143334d06d3e854ea245408149902c054ccd50f260a9a400705c0983102a081458ffa240648b61022030bb9d22e44a20e286669a0da75122a040a516ee3355f415e1e57077615056d3a3457c0d964213d361c9f859b828735856730f9bbb86ca999aa1e4d401bd0c1a57468b013450d58cba273180008705c4786009592b58e5b7490018961fa4d983f6191020ed,
  0x12530a791508032681089dfa78369fcf5501d5396020049de301e60970d26614098266219339f400a46a5a04a0c1acdf2739be5987b1417d972b11bece86d3d084d41913c0d20714bc8cff1d472a001496812ccc2957620366c3595b9672dd2903c9c0e28b8496d55807d6a0226b4cd41336c119823659c0380634c2036750f9bac83d54076cf9653cf0aa7a59805924300292d0259a4f4202a7bdd9eb4e8a0bd880c88de9e64800096253506048c6f932bde142e6b0961e5f6c9721a1600350cc13049be5f8ca50e27436a4e067b7e890be237a61d5a2b769a0d5ec2a9bd5deb4e6203656e52903caa7a1201c460a28824ce089fe5e739436c2a8e547992000a46a082d208a9318450816b0ea7078dca06682204b5b44e0712daab00fad4044d6e4d86b350641494b300800d93812ca9880d8da08810616cb6ab09a931844c3ab12db705250004ac49a8302a75799e5c062091501e653e14cf2772f000cc5011828df2fc6528713a1b527033dbf4485f15bb3d854f5a73104511bd30eacc7aacd06b2c19cddb92b6c93004b40fca5c8b1709b61539ca4ff2f472a3cc90b300801a820b494412359ad5a6f7b611be242f8ae0a237da50e27436a4e427b8d980d25e050896dac2599885b2f89ce527f97a395000a46a082d267040754f3c54966783609012778c0798000a49f0425e050147e0cb9801c5fa6a09814926969490644a0749e864f6bc8ca200361316a0242a79089d9bd106f4147aa83cad9fd80795f0450c044302d354af14aabd24300489cc7632e800e0045c4780567a20ddc8a7,
  0x10d9d56a1cb20f6d39427b743e6e6490d6601004eacca99c860714bc8d2703321a448412fc651ca800984d2d13b08160201853076678e54cf400d45219a7e0c11b2e06cd389a8261e031a6101b3ad907b67c9cd86b396e9b5a84e13874daa60eaa67b3e12044b6d612ccc42d97c1501e66051443d3b1044c37350820cfe533c8880e25065a410c92180148d4100206b39ac4ddb8c60b1301d280d12daab00fad5c6b30080105342a9384e3498e365e059e0d800a49d4c8213e120d66f939cdf2cc3d8a0becb9588df401689a44a7620c74f86d320c4f678112c2983aa90e2d03eb17099dea780a9d5bc772f2cc020052352d0519d079a64c011a8266d8233046cb380700c698406ceb641ed9f2d3c1b4fe7a1f373248600b42d674a90e4f67c3654076778c539625c3408062621933bd4f0153ab78a00f2a86a521699e449edd63d3e94389c0d5ec2aa4e067b7e9bdedeb753b97a8e547992000a46a14905348986c1c4d6c92dab2a19ac03f2d732d5c6b3008009d282a868c00e024b8681304cc432006a4c820660c0b60f5184c7188224205d875340c760a4a002098d290b378e8152803cf2f52ab98cc09960cc240494c7422584005d4c1d42c71533d840b67c3695d520f519de301e606208a5c6f63d3e94387b0aa93817add6242f8a8427b96b30f6cb9288de9875625b6ca679419fc440712832d2083b97a0a4aa3951e64800291a8209a8401c4d6c93daf2a19ad03f29722c5c2500519c432daacc868c6114c7212fc63169d481c4e86cf41552f053fbfbdeecb300d1ca8f324001a823,
  0x19fe5e5754b40f58822b2e4987569a0d67b7e9bdec1e5a53930140304939a80a06958016f9c5998d13148f6d397b2e4a7c369a0d67b7e9bdee241c6382a721b36c119823b39d996700e0183e7433be1bc266c095ba526b93c14039dcec366c0492d480c06959d76d6490db646005bda80a6c930052a19ad03f29722c5c250050880e25100843c838dc185b2daac26a46d8233046cb382cc0305253248600751983ac70507d6a0258b549ad925102540d36c119823659c2721b96d558b4e7a0a9ef4f41c6e0c2d84d49660182929e6486490c001d6389440112fbc4c2ef740a1081773a05027e2e82c00ea410843c112fbc4c2ef740a1081773a05027e1001c4a4041c78460a950cca2e196b689c0e25b5653535807d84225a8098b5726b726c359a864ba0b5980400ea331b2711263071aab00f9281cb501135a66a099a611641eda7284f6ed9cec6d8233046cb382cc02c9218003b390d8a9ef767ad3a282f6208a237a61d59e648004498d350c8627e0c63d4a102d95c7a0f1b98865041733be10aef6c094c0116bd80bef1740a1ce81409f8400882928ba0b003a9a8a4060d2679197e3294389d0da93819edfa242f8add9ec2a7ad39882288de987569a061e648a39500130952918d3e0c3689c0e960cc96d594d4d601f610896a0262d5c9adc9b0d6739436c2ad0109d061660100292612a634fa6818851b005680e2d03eb16a9281c4f6d4b06729a9b0844c5ab935b9361ace430a80ed9f2ca79e4f06cb300801492a634fa693a0c04cdb0435b4d982326039967025b5438065807cd308,
  0x1004e4141a94858a80f419fca67927b758f58288080139118342e858fa04fd2c198800f2b7288cf2520795435290b20ddc5e08985e4254193dbac7ac144045d0580272eb05095b2506b96c1803080101e570492c260952021aa0233bd4f0153ab78427805804ee5e00144040712a0c467c750a0c81273d7cc6f6109e0cef53c054eade74800ee5e00145aa02b65b0000074800ab6c0000016011f5ac016f00802d80007135b24b6dca83134084c4c33a1b040093dcb4fe7a132cd987aa80ed94eaa5360680c1d0dda728c7ac13dbb380087ce8de13374a4a726028060f2d0249cd405034acdb23002de018dc185a820f426a42003b1830250a4adb3321a1301d2fc612db73130ce86d341a840093dcb4df273f9e84cb3661eaa03b653aa94d81a03074e0ca11da614cd8213da86c0083cb4a72608d04e81439ebeebb687ce8de13374a40a018249cd405034ad052532486db23002df3800d5984229a0d58b549be4e5418b30658e019898420049fcf42659540754a6c0d0183a1c079694e4c0f9d1bc266e948140304939a80a06959b646005be706c0087d6a0258b549ad925102540d1201c421e41c6d8b4e830b5e82a96d5613527bd3c4682740a1cf5f6a029d76d598060a4a79920016f9c1b18e010f20e362003c185a2510426a4c60cd9cec23413a050e7afb5014ebb6c149400b7ce0d81d0e3689c0e960cc96d594d4d601f95c7984225a809041e62d5c9adc1001e6c35129f66a1933072262911a09d02873d7da80a75db56601005be706cb3318320408984265998061501d52cee7436,
  0x174801ce07003a800811001c00e7039f8400700204127b1001c00630401c4a09000800e08528304407000804807c852071301a52f052fc64505f3a06c4eeaf4153de9ec60a446f5341acdf276609cccc41202044b0a60eaa49a0c0183cb40927350100b00ce414f32451ca800102901154950cd882294859067f96b98a80f299e444071282587569a0d66f93b304e720a28808002063052a92a19b1045290b31e9ef6153d6eb1217c57054a1c52721301a4bc0b3fcbda07b65c9446f4c3ab4d026833fcb5cc540794cf3333104808112c2983aa92683006092703cb4d40429418220389412f32451ca80b009440400105982638a5e0a93908a0be603488df65e059d0927f97b40f6ca1036b52277b2709e6c35419fca80f299e43a6d999882404089614c1d549341803049381e5a6a0214a0c1101c4a09a3952720a05804a20200082cd340988d9703669c4d4130f018d3080d9d5924300070d965083509c273604e6b9234c22c83db383627757a0a9ef4f63030d7036508ed277669c43c060e9cdb8266f94c18039dcec366c0492d067f2a03ca6797992192436d9181601288080023528305f15bfc46f53e1b4d06b3dcb4df2739050027512b383727361ad987b35ab59610c2111a026c5aa1b5a92a1993835290b20cff2d731501e533cda4ee6b81b2846cd38ce414c92194404001187d8c0c12b64a0d72d83006100203cae092584c12a404356bee6143ad06673e82c02e90000040250496dac2508011b250098241803339f41e570492c480752030460d6ad7c4281730a1d60a05805d200,
  0x119cb4132b00ca4000000394a401004ac02d82500001290003ca2022a80c0052008389a0127800004a0009e6a034181c9e000015406dc9b004004d00b50d8000013c00359c82a6a03004d802100e806c800001b00192b20000135018f6ce00b480c0164001dc3c03005a406060d8143a010007806736e004001d00899b6466f80400dc0094c18010037c020d8982e76000059c000305804120400030033b52000013b001b148000006c0a4b5200000090201266000883000a400036cc049ddf6202f8adfe7c058982c00a4990101c4b6c13da928199b0212b729481f641e9542769cb874daa60eaa67a4d6e4d86b35bd4405f15bfcf80b3300044192d0494405390544c16005259808256bbddaa5a320481c043384426626c800c60800042660036a983a1c09aa67b130580149662acfc262261d598f4f9a0d5ec2a9bdedeb756282e720a79920011305e0a94388a0be939088df660349d0925e05088328e540029265129f015a84e139b02135bd5907b1017da72f15bfa0c0e002ac4acc1c9f84cb40e023504213310002067998440609270349ad412aa03ad72da9cb00b00b6400005204419518302c00c5058b60a4a8482c010605c7d0809004b4131c4202401090585d02094181c008404bb8bc070020c0e112e82cc207001780f617500000d9003c9d400001840e28
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 9 20) ((List.range 420).map (fun i => i + 1)) 9 cert = true := by
  decide +kernel

theorem edge_ok : (9, 20) ∈ E0 ∨ (20, 9) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_27833

theorem PEqualNP.Outside.L_lib_27833 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 41), (0, 46), (0, 48), (1, 27), (1, 35), (1, 36), (1, 60), (2, 27), (2, 35), (2, 44), (2, 50), (3, 6), (3, 7), (3, 53), (4, 27), (4, 33), (4, 36), (4, 59), (5, 13), (5, 16), (5, 21), (5, 38), (6, 18), (6, 25), (6, 39), (7, 14), (7, 28), (7, 39), (8, 10), (8, 34), (8, 57), (8, 58), (9, 15), (9, 20), (9, 23), (9, 31), (9, 33), (9, 36), (9, 40), (9, 43), (9, 48), (9, 54), (9, 60), (10, 11), (10, 28), (10, 42), (11, 24), (11, 30), (12, 17), (12, 29), (12, 49), (12, 51), (13, 19), (13, 29), (13, 49), (14, 24), (14, 53), (15, 21), (15, 38), (16, 19), (16, 35), (16, 44), (17, 18), (17, 30), (17, 33), (17, 47), (17, 59), (18, 26), (18, 55), (19, 20), (19, 23), (20, 29), (21, 43), (21, 49), (22, 26), (22, 42), (22, 53), (23, 44), (24, 28), (24, 41), (25, 26), (25, 53), (26, 30), (27, 52), (28, 58), (29, 48), (30, 42), (31, 44), (31, 50), (32, 40), (32, 43), (32, 49), (32, 51), (34, 42), (34, 53), (35, 38), (37, 47), (37, 53), (37, 56), (38, 60), (39, 55), (39, 58), (40, 45), (41, 53), (45, 51), (45, 52), (45, 54), (46, 47), (46, 53), (47, 55), (50, 52), (50, 54), (51, 59), (52, 59), (53, 57), (55, 56), (56, 57), (56, 58)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27833.main PEqualNP.Outside.L_lib_27833.E0 PEqualNP.Outside.L_lib_27833.V0 9 20 PEqualNP.Outside.L_lib_27833.edge_ok _ 9 PEqualNP.Outside.L_lib_27833.cert PEqualNP.Outside.L_lib_27833.cert_ok
