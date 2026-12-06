import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28036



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

end PEqualNP.Outside.L_lib_28036

namespace PEqualNP.Outside.L_lib_28036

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

end PEqualNP.Outside.L_lib_28036

namespace PEqualNP.Outside.L_lib_28036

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
  [(0, 6), (0, 13), (0, 36), (0, 50), (1, 23), (1, 62), (1, 79), (2, 11), (2, 52), (2, 79),
   (3, 25), (3, 26), (3, 51), (3, 95), (4, 17), (4, 30), (4, 54), (4, 92), (5, 8), (5, 16),
   (5, 41), (5, 65), (6, 62), (6, 79), (7, 27), (7, 36), (7, 50), (7, 94), (8, 10), (8, 30),
   (8, 40), (9, 37), (9, 64), (9, 68), (9, 84), (10, 31), (10, 65), (10, 86), (11, 28), (11, 43),
   (11, 89), (12, 22), (12, 44), (12, 56), (13, 19), (13, 79), (14, 22), (14, 42), (14, 56), (15, 21),
   (15, 55), (15, 61), (15, 70), (16, 38), (16, 81), (16, 83), (17, 22), (17, 44), (18, 45), (18, 53),
   (18, 64), (18, 84), (19, 28), (19, 36), (19, 43), (20, 78), (20, 79), (20, 90), (21, 23), (21, 62),
   (21, 80), (22, 33), (22, 58), (22, 67), (22, 72), (22, 74), (22, 77), (22, 91), (22, 92), (23, 54),
   (23, 70), (24, 32), (24, 82), (24, 89), (24, 90), (25, 31), (25, 69), (25, 76), (26, 48), (26, 49),
   (26, 59), (27, 75), (27, 80), (27, 87), (28, 60), (28, 88), (29, 32), (29, 45), (29, 84), (29, 93),
   (30, 41), (30, 57), (31, 40), (31, 95), (32, 34), (32, 52), (33, 57), (33, 76), (34, 68), (34, 82),
   (34, 84), (35, 38), (35, 59), (35, 71), (35, 81), (36, 88), (37, 54), (37, 63), (37, 70), (38, 67),
   (38, 77), (39, 78), (39, 79), (39, 94), (40, 57), (40, 76), (41, 54), (41, 81), (42, 49), (42, 72),
   (42, 86), (43, 79), (44, 48), (44, 79), (45, 79), (46, 55), (46, 61), (46, 79), (47, 65), (47, 72),
   (47, 86), (47, 91), (48, 56), (48, 73), (49, 56), (49, 95), (50, 62), (50, 80), (51, 59), (51, 69),
   (51, 71), (52, 89), (52, 93), (53, 55), (53, 79), (54, 73), (55, 64), (57, 92), (58, 69), (58, 76),
   (59, 73), (60, 78), (60, 89), (60, 90), (61, 80), (61, 87), (63, 68), (63, 79), (64, 70), (65, 83),
   (66, 68), (66, 79), (66, 82), (67, 71), (69, 74), (71, 74), (73, 81), (75, 79), (75, 94), (77, 83),
   (78, 88), (79, 85), (79, 87), (79, 93), (82, 85), (83, 91), (85, 90), (86, 95), (88, 94)]

def V0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def cert : List ℕ := [
  0x111180105939a17d705f2150e009df16a99d318e3300d00903a02ccf6b039321911e97f1e400391ee3483c7ec9f080b963cbb2ecfa234362582528c232718c10c64049899746341df4155f71fdaf294d96e867419ec14de927deb250fd7794a0e149241675c4a0071bd844a35b1260c9237b90a0b90f3884e039258344d391540e9573d05a040593c1000b10379db6129b58118b8051e0c5f9a3d2182c4b374573b1b35010d1d400279340f8fe5491c21cb651a292503d5a620595b24e035350254de2535db600134598d86bca50486542067275f61542401df5974212858810d8d258372ecba080b963c2327cfa0acf977c63410000f8b67e18a3f1e927c0a0d4b70cc981000c0800710cd0094a30003e08836634960486341c6740df4154ea1f9f71fdaf895360d4d409539880d96d1680f565909e977db812cf80adbb9ccfb780d76e465415954f4004d0877e1bc598fc7ac941f8eb40cd409466048d76e465415ea14ded2342528d8c10d899746341df4155f71fdaf895360d539880d96d1680f5e99c965909b812dbb8d0fb775954f4004d0877e18a6f1665249001c2127823270f80ac64048fd78467418003e862091ed2341219d0618d017b053398287adb93a5b0358253547e3adcc7504f74e7c195086553d74546000877a0d86b9f71fc456666b65dc86c0493a0286b5b539daf001946b8ea3547ea21de004008cc01a15de0040083c7da09de0040080c7c9d9de0040071c7b991de004006447a961de004005fc798c5de0040050c787f9de00400464777d5de0040044c767c9de00400434757b1de0040041c74745de004003bc724a5de004001f46f3a9de0040014c662a1de004000a4631e80e000004ec001dc0e00000114511d5de0040002c04,
  0x10dd838d9418b54c0e5517e51a0c1177e9700fd733f14f3e45e0458797061401911e9431e1191dc00311fc88892171746acea1118f99993989ee1519e119f16a99d69cd0090cf668c2089f3568c755d911e800310d2668973645b8755d866482581a5a83e2555f5b64c8805c87cea001d686a222496e1d02d41522424d91d0151200d1dd1d11cd541c7411451000782b42d15e01a4205a321e171f21522157df1566031f000889ee254eb141d9919db49d6c0f87e0596b92c7b4ac7d1bc007596e87cea0e54d7dd4f3e5160c05e0451b7f0613f5740fd7339c5d3f9191dc004b890540065c1a739c5b86648874dc5a83e1200d5b57d11cd5114510021a5b8ad3a4a8200d77964f17cfc0012e2400669d7339c141c5171bd13610425003761e385162f50c78000726095139a2f510375403950513535f71b814458301c51746dfc610425d03f61e5c5ccfc53cf96a848178da1cd1b60cc26a5c538827384bf0e00b0f4ca50c7846477000e40e9ff5c1a63845278e4e79d365c03f210175ccfc20cf6001747908017cc71199d69d9f31cd00903c27ccf6b19b36000391ee349fb27ca90e00b1cd1b0f4ca000e40e85e699ff368547ce687c5aa648443402463e6033da66447a001ee3499b3601720d2f214f7238191801123552174fe000902005e69cd7105819597d7059e118e009d9d318e33017f1e4003919a0ecd4121a9715ab29ce209d83308e12fc003905e1c9a60e4a90202b298271897a1000200979864051b1300d133875e6149e34d1774c42918c004b806790812a0151dd201d4e6370261400f37c6a1546714c66000da1e00719c375162f50513540391b81453e371c517534f8610421701161e5c1850050c780005e1c9826aca71199b9819f9598e,
  0x1405ec14ce60a1eb6e4e96c0007a0643a8d74a28e7d90e636024803147e0a8985d8a49489549745466553d218182252227c834d486000150f8fe5491c228fa6e8682d94649926155f9425f5444664906547ded43935219694509f20c000543e3e9ba2d926651d0631f64391d355236be6a65845665c93a8283a5cb7484f7567d6365f7e0557d50739d0118812001340f8fa2d968651d07d9ec19864492264e0356c0494de1f5983d6b5b5595b2001345a1ae355230e95583557395240c84e039237b84b3810a0b90f43c6c04c6b42c4d3790d1d40054868498894880c10cb8104cf0d80a628430d4ba624a10cc982e020080072ed90094a03f02b3e5df7a0537ad0508c9c0003e2d98c3e9ec1951f6c4ea0a0d8094e972cd76e5d213dea14dd59f5e9410e7405f815462049f5444000f8b6741f6630fa7b0d4198644743248e0f4956b6e04b2801c6f64428d720009e499ba5a514080bb640b92e8fc0ac34028372e0f927833260420302001c4133c23288252758a10c66049899746341c000f8b6630fa191f5444557e67d7d5077504f1881274dcb195023a0283adc96604565e6a6b8496c6266b5b539daf4e035350254de1f35db35983d5a5722881c2856b490325964248e0f6e04b6f674365ba19d0627c834d48600015651d07d9266e9ed438d92581a66cd8254eb7bcc534dae000c4888920e9ff430426151761cc41c0140f00b1bd190e4c8001820e8727ed0a0fd717e9733f1160c05e0451b7e4613e9191dc0017174544fa1199d69d9b314d00903802cd36b83d328cf6a59f989921118f999911e8000e9ef7fcc51199f9899d69d92110d00918f998cf6a5ee3ac94068973659b3143802cd36b83d329fe159fb4646e0507145c3b30c734558410944,
  0x100c854c00d1c0900648f54c5f3fda8121a74c57b18a0f1f40b010002912e231846a8064c459836518457b5c03f2a01d5ce4f29d77790a82001720d325e0405dca6214f71801117d865d57d546386184260e5a174fe5ec6283c7d000a44b984019a74c470240d703003205310247102c04001a717977298020146c00c624c034098084ce1a0aca60a4630012e0197b188c7204a8795772981d2a57b84059836515c03f5ccfc83c7d000a44b8065d05f61839535f753cf9458301781146dfc184fd464770005c541755f59c3489f318227bd5830d55000c47ece424d7a155f9a3df5976281758810e278298b80400891f66311f5d03b56dd7565913d02a2d8203dcbe2ecbb000f2570b80dd5f129b7815b5799200c5000b11f829033c6261745a0422925225525b3500573b08606089569f74ada3889360d5af29539880d96d1680f5e99c965908593cd675c5b812d540e8a0071bd84557838a35b12649947248b723c692301a019bb8d0fb7741d24c992009f20d352181f25c8b5395d8ec000543e3c8fe5491c8bd49248314860b47e018a05d628438968d6265d7d0557e67d634a37504f0908d745ca18d01398287b0533adc97ad053a502660451912a656696b0496c6717084c6fe6c680476952c73d2989d4a74d477054465d3e5853b32d38000983c91c570fa7a0d86b9a27d8895684e72e3f735685783c2681b58e3e2756600098581ce6952c139cb8fdcd5a15e0f09a06d638f89d599a411da19b1be131c39c5b0125ad4a9cf4a5c1511974f9614eccb4e088060871fc654208b5395d8ec00260f28bde8361ae689f74adc93a928660453582565669355b5001e836064659ad4a83b56dd7565a03d02a320233dddb335a5000f2570ca73d290486741863,
  0x18a0c567a1d92a23935911e97f1e400608723816f4f58f159fb429ff621fd55c9356e1816e1b8a21d928c567a2393400608725bd3d0e9886a5ee3acce09094068d36709755cc6088c3608b007cb561d140bd114406e050d16b4b362471469131d8001ca22310927f5572992f2c0a52a8006a950230060b58c0a0eb6c4e9408d809464048d56e06341000358e6199e95e80c104cc10cb82f8210d80a2f5940ccbc0d4ba3c82a2e0203ddd82ed930003e2d8f43015d5600606c9507c918a85e2e8208b63a2e5920022e2d81c56d210384d3904b381540e90a0b9578390f7c10d1d4005484e49ce82fcd7198fb775bb8d0004d03e5258c7d9982d8667a1ae5a0bf11da19b1a588dbe131380d5c19c137894004d1c2689af328283a5c839dca6584574124656691951f6b0497b5ba6c5b73adb13602535523001340f8fa631f6660b619968359ae2fc4e72e3f73d695783c2701b5863d26d6500098589cc68c7c12dbd9d1b9909ec14d640f5eb6e5676cc006e9e85a0d7198bf0e07c38027001d64f5fc3896e39065008051a403194dc0985003cdf484553a05319800368061e40f3519b3603a02def15cd36b83d329fe159fb5ea1b8a0007593d7f0e40e16e1f29281057888748068a24d5880c7c001d68696e7bc576acd227df2151efa29f15660015c9406a05a4897582221d0935e8c567a1b8a2031f0007593d3916e7ed7a1660d946115ed700fca80757393ca75dde42a08005c834c8853dd7810060045772985f619755f45d3e1a61214c0e5a996d4f8dd844c57b18a0f1f4002912e23150019aa2995b2490c8605b88e4d8764a3159e86e280013d0e9ff5bd881660d946115ed700fca8075753f57393ca75dc60045e42a05d3d48005c834c978101771c408,
  0x167a1c16cc408a1956cc35549206895565f0151f36acc76713b00000869ee258d31501a24d5b255598605b7c054876297cdab4f836348d84f465668d47f4c938cc07bc574ec000016e75a1a258e40ec1547074054aa07877480ad0b4dc0987903cdb2b42c0242f2d2381823ba60df6f4af604071b4312c8004ce3685c0f47074054aa07877480ad0b4dc0987903cdb2b42c0242f2d2381823ba60df6f61616a1574213739db91caf5f8071b4312c8004ce365bdd10a4f1754ed7363a181d614239a5dd99fcef1c8008d9da855d00b47903cac078db6ecab5fc00018ae84dce074a95d4a72adc81342e025c59e02d2cdc71ec000c0a48ddc205c854d8834c9e614978101e386d77860814b97b1cc0c00c091b80b01000235e44bd32470aa07874054ad0b4774807903cdc098db1a002008071902a020272917610179864051b02918c002b97a379317040a0dcbe0ccb63d82a0f80c3d595104cc2f821305aa73d293cda9000b6268ca570422f0346b1da7304e3d02a72d672601b3dd96275630009a3c9ce305aa080b9648bb2ed5a0ec3602959758332f0002d95c0d0f36a44e735da72d673d02a2601b73d293dd96275633ccbc300210c80a2fccc0d4b71000c0fcce62043634a30dc9a0009a628ca570422f02569c3147e0748605820586d84a82e9581de86cde5900613f82c8fe16405e340cf14a833168104a61215cf2549224b56f49d6c2881c8f48927c83164ed6d541000891a11c280156981a24d5525cd9308223159b66cd831d9f2c58b8c05f8d62c8cc010013f7f1ee250d2674567edac7fd8a338242d01f3459b2cd83000b07f0d23159b3adef998940698e1109736593988d36a19e1199b9517c1058170ce409d9d318e33003a6209356e1816e1b,
  0x14f8364f6282555c8699c4ec000005c769ab1ca125d0c4670507655d75d252b4e91e8165be4d1fd2d8899c1f46f00212171da6ac725d0c48699c141d7915d95756a0f8ad3a56d9316f92a201721c16e1f57a1956c923a8005d212171da6ac723121a8899c17e358b23162d3e0d8b007d3d678b360e330053b000002d0c560d577f0ea00174171ab1ca22248c43a81e2bd812ad7c8585a5a83e8567f5b646002125b8ac7655d3103c02d86108392a5858dc5f3e54e0e551399834586e05073449140bd11614b007cb5610c6088c56794d7dd3c0d9160c13f1951b7f0c3669740fcce0917393cd16b4b362471469e44c9fc1592e351ff38571559fb27c3b054d3150971d1ef15e1b49dd74821703d6f74637709a7548071b4312c9e7875131d93b001191dc003908d4cca45641d2a57b29d7784059790528365178e4e83c7d001e6291715585b8655b8755d2487488d600016e75a1a25c7460214168ac07a13738ab5f0af3596a0f8480356d9244736c45144000196e85a1b49dd076d278505a1f81684e7e1ed251f46f00236859d74805e8b63a8bc975683b078065659106c8f0022a0715c2dd1c1620ba560934a40184400323d65c3f32c432e0bc08436028bf654352f4008f8c0818323d4e40b90b7b90f389220c84e039258344d3910d1d40012926554d83fc5e2a5a81203802dab9703d3118610985351834586e05073449140bd11614b007cb5610c6088c56793c0d93f194c3668ce090d16b4b362471469fc159fb27dff3843b054d3151ef15d131d93b000004b806291705b9a675a1a258e4351865d57d178a7174f86a848530396a65b53e37544e60012e018a469872609853501a24d5b255568605b310228762931d9f0021a258c24fc650d93f8a53d,
  0x10d1313f05f3fda8121ab354814b9a754933564003908d1c8c45d0d54586e051821087146987311fc1583c02dff369fb27c3b054d3150971d1ef15dd72ccdb1a21b49c02008071902a0202729176102173a96f371798642f2c4051b17b1cc0c00c091b98596c392a45f3fda75482918c0b010003908d1c9a94c4fc159ff385fb27c3b054d3150971d1ef15e1b49dd72ce173a96f370db1a002008071902a0202729176101fd469798642f2c4051b070051300d06f4592f4c98229de593c5f3f1720fd713ec5c354814b9a75497b1cc0c00c091b9335642918c0b010003908d1c8c45d1ab354af0c009378260b4b3375bc8d9208505a84e7e0002e36a1675cb3704df6f4af604005e93185cea742372ce141682c026176f4312bcde70613739db91caf5f82f2c4071902a0202729176101798642918c005e9315bcdc3a89356e239361816d6e3a61b5561d3704803447354ac078af4787819c06008051a4dc098df2bc300242f2d23818237a58db6ecab5fe126ae3b9e9c8134031adc55cc2d2a92e0d0a4559e74d931871700fc8405de431d733f0833d85e0446140045145c71ec00201321c8c45d1ab170d55809606a223a893554c2088c767d3e0d93d8a0955713b000001c8c45d1ab1721b554608e6978ddd38505a3b02985e803c5cf7699c3bc7200072311746ac5c8ea126ad9c315832d5874502f445101b8141c5171cd15610425103761e5c60e365062d6a848530396a4ff53cf976dcf544fa178113c029174fb184f784e963b5d35c03f210178d8605d6535ce4f20d358ee7a8e4b484059790527204d0b8098357978d76715730b4aa2915979e1d0c4b22052e69d5244c7650c783bc7283c7d71c7b000e423533565602581a888ea24d553082231d9f,
  0x125c747bc5775c6886d2701c640a80809ca45d84085cea5bcdc5e6195ec73030030246e7fd1b2c5854402f455121c8a94ec000a46344c7602c04000e4235311b8ea858b35c4fb01c64170115bcdc0a8081850009ca46a8485d8406a4fc5e6194c03417cc74bd327946c7f51a615171c0141bd104402f455872d183310d55d4a92052e69d525ec73030030246e4cd590a46344c7602c04000e4234722a41575c6886d27000e4699fc4c56e01970858b310987971838d9aa1214c0e5a93fd4f3e5513e85e0445d3ec613dd700fc8405d7393c834d4814b9a75480023574611e51b068368b3008020bcb10146c0021675c064c4682cdd6054db1a1fd46a1b49c0200870050071906f4582a0218236827291aa12176101a93f2173a96f371798642f2c4051b1300d12f2a5717e94d7dd160c11b7f1a75497b1cc0c00c091b9335642918d191dc0b010003908d1c9752a45a8558084dbb2b01e368262ad7c2bcd637c6a5a83e1200d019275b64911cdb868157f51a1c0141bd16608da6a8486a4a95bcc475d2085e988e8608e4b4374ae8ddc20b8090c4ac2a01d29d77791320b4b069d52535f75c5fa4583046dfc2957983059846531145183c7d46477000e4234725d52f2a4567fce17ec9f0ec1534c5425c747bc57000e4699707596e7f21a054f953839178a7544e600072531ab608da1a8de09806738db6ee1216a15741db91caf5f8008d8dc8596f3105a8558084dbb2b01e368262ad7c2bcd637c6a5a83e1200d019275b64911cdb868a911451000e46987237216759a95b8a94586e051821087146987311fc1583c02dff369fb27c3b054d3150971d1ef15d8596c392a45f3fc00391a61c9d66a56e868a90445d3ec613dd700fc8405d7393c834d5e44c92e,
  0x1395c0245510014b86c2e4bcc51cdfb4283b300e209ce1711a6121ab971861098545c700506f315fd2cc73455440dd838d9418b54c0e54f2a5513e9a954c8e0648d1b0e570091544b162e3017e358b13e0d93d8a1431e2330053b0000052e1b5d05c2a44869dc46ad55380273158338cc02d5870e8734502f7ed19445106a553238192346c395c0245517f4b31cd15510375062d5303953ca9544fa2c58b8c05f8d62c4f8364f62844c768cc014ec0050c780014b86d741706f3142f45587445102d01f1b8142cd891c51a44c76000b01c9fd2cc2f45587445102d01f1b8142cd891c51a7f0737ed0a1cd180ecc0618423882760e5a385c4698486ad00180116163717cf96a553238192346c395c0245512c58b8c05f8d62c4f8364f62844c768cc014ec000014b86c5c53ca9675ef314d36b9fe158955713e0d93d8a13b0000086c3a7e9fc1cc1d2957929d7783059790528465379e5083c7d001e22a1751b85a8558084dbb2b01e368262ad7c2bcd637c6a5a83e1200d019275b64911cdb868735bcc485e988e8608e4b4374ae8ddc20b8090c4ac2a01d2957983059846535d06c29d77791320b4b04b8344c46e5362d50037515151c8a94cd5950c7883c7d11451000e42346c0d93d6793f194c4088c7610c3668b407cce090d16b4b3624d3151fc054971d1ef15da7548b1615100bd15449717e9160c11b7f1d74816f31217a623a182392d237708dd2b82e024312b0a8074a55e60c1661194d741b14d8b5400dd45454722a4a75dde44c82d2c12e0d1311b9335653b0020f1f5431e1191dd131d8003908d868733e9500e45d3ed4f8dd700fd841b17393c002354c795741b0364f59e4fc653102230d9a31d84338242d01f345ad2cd897f0567ec9f34c54,
  0x16a55378c0820d2f238192346c395c02455144c764ec0083c7d0014b858075b8c53f073369833e5d6141db73cf00a4ed74e361823b2aca9191513e97518da954c8e0648d1b0e570091544ef1c80052e167896e8682c7623817100044614005f3e5aa1214e0e5a79694d8d8006a05c541833e4e17ed0a0ecf70014b5b9d71c9823f0486ae5c69dc46184238027614c338cc06a553238192346c395c0245510014b6083b3dc1d2957329cab7104d0b8097267a0c4b571c7b0002c2a23b2ac567f4c77fcd524d5e8785c8864c88d2d5b03e1f8165ae451ed251f46f0016e1c83a7e9d73843953e375362d610425003761d185151550c780015060873369833110c2d58a0003a888927fcd56363417cb460e3162cc455cb02ce3300400888921c9fd31d7f8485a2a81e855bc2bd1e370261e06737c6a0021601cac368a40fd719457393e0c165e414a115ede75e20f1f400789742a464481d627e37708a55e5717e8312b20c165160c0a81b9505f61194d1b7f20f1f5191dc00392167896e8685c5d463101798657b4cd300d08405d2f86c814d1331b577290260202b1902918c002080778c080d93d6793f194c4088c3668c7610ce090b407cd16b4b3624b1615fc159100bdff46d154487231dfb27cd3150971d1ef15d3b001131d8003916e869515c1d627c157f51a69e5a1c014608e61bd13500375162f50c78000e45ba1a545707587231e50798525d0a978d34174f520017215335e9c17961c4c0344bcc50bcae3702636dbb8485a855802b01e2ad7c2bcd65a83e1200d5b64911cdb20d2f238192346c395c02455137c6a4cc6d114510014b858075ba1b314527964f79d365c83f210175c4fb204f5170a95d46e2a4ac0c00978e1b0b4b020d2f238192346c,
  0x14583046dfc2957983059846535d0d783c7d464770014b8592e3709f86d2775d205bdd18ddc20c4b2000e4858065c0a4545333f0d469cd717d865c64e4be1b2957620534788fc24551395c001cc50014b8597435cd425c7486d2775d205bdd18ddc20c4b24c8344c50c00216018a44b8e45c1a6350d425c7486d2775c685bcdc5ec62000e4858062912e5c1a64c50c871300d1332c9e42a12f1ac02008051a4dc098db6ecdf2be121683002615a5c2f2d2381823b2ac2d432373edd73f0ad3a56f355fb42873369513ea1b2a43b3dc5d0fd833e4a9190834bc8e0648d1b0e570091544073140052e165d1e23f1362101779852204a800082019e24b9e42a0a717d866a98c4bcb0294aa1ccda0008c01974609500b50c141db73dd9574f00a613a58ed74cef1c8005b8ac75a373ec567fcd57f4c724d5b8605b88e4d8764a0003a868727e96f354567fcd57f4c77ed0a24d5b1ccda8605b544fa86ca91743f0ecf760cf95d50088e4d8764a5b8c578c084cc6d20d2f238192346c395c0245510014b85807314527964f79d365c83f210175c4fb204f500082789741743f70a36310a55e4dd2b8312b20c1642e3e0a81ba1194e0f1f400859327896f5d500149e593de74d9720fc8405d713ec813d45c3e4834bda954c0023de260d743e4fa540f9001a860d74170f92c12e0d02c02531870312b1e4148a81b9e7940004c9e20b9753e01f2d5842c585318224402f3159e455124f0361c8144fc651bd1630d9a608423382461637345ad2cd891c51a5383934c547f0155449f25c747bc5775d208ddc2295790c4ac830592a06e846535d03f5ce4f7905261e5c79d366a8482101769cfe5c4fb534f8204f5171008e6977655d8505a84dbb0b4ad368a42b4e986cc5,
  0x11863d65c3f32c573b1b3502255240021cfa550b65a1ec1923e690bd3703a54e1255cf44a033168104ade3164f0000565512c404d7424662a5f8155f72b9f54458d340420311f81c4134a255240021cfa2d9687b0646903e824c50c52182d1d802281758810e27a398b978008911e631f72ba6a658456b849665c96c6713a8287084c3a5cb7066d7484f688477567d6b624686217e0554d1246553d6fd437454639d0118812000873e8b65a1ec191a40f9f4199f62a4ae0b8f8370264cc6d37c6a001e25d4da01c6a70a36180a55e6392d0312b20c1642e3e0a81ba1194d742a5e3021331b40635e3ba621618c834bc8e0648d1b0e5700915460f1f40052c633556e3a5fb428ac07873368ab5fd513ea1b2a43b3de123145d0fd833e4af6061618de30200635c834bc8e0648d1b0e5700915440052d742a46e5d0c52a57578d767204d291c2716788d80f0c4b24c8344c4ea5ec624bcd784dce2bd818586371c7b0014b018d7310a55e4312b20c164a81ba1194d74315e386c2d2c23ba621618e0f1f40052e124bcd7575d8140ad3a5d73856f355fb4287336a1b2a5513e83b3dc5d0fd833e4834bc8e0648d1b0e570091545dba021618c0052e1278974314b48e0600b8098ddc20023a0b0a40c0c4610b407cc6088b1614c5679100bd3c0d9154493f19472050c36686f458ce09182108d16b4b36247146987971858ddfc055aa120d31514e0e5a73f8971d1ef15d5127c5c18e1b49d6f311d748237708312b0dd1a4a81b804009e386c031ad2e370a55e5717e94d7de0c165160c21194d1b7f17435c07315a954c8e0648d1b0e570091545131d93b0020f1f5191dc0052e1618c9f86d2775c685bcdc4c0344ccfc540e7698d45ec6224551395c001cc55c5fa,
  0x12184b374573b15f4e9954f5b3501bf50de977c4334121809f997c652702201c2528c212780021cf93598d4d5345b49e071280cca35b1263612b84c001292c281555440c0fcfc104cc0dcbe2f8213d934305aa2701b3cdd9265677284e735a43295132537745462dd8e10cd00d4991949c08807094a30849e000873e58d3a89a738bc4d1a2571ac33023000c82d8420d09a2f0ca545b76c04936132000d621de8191f86b1ae4d82332da4335a27304e571a972dd93c82a3d5952f82173d6930563000bc320b60d0f6275340e957851538312c0cd220c92b5b9255ac00499544a0a14cc1218d0719d037d0553a87e7dc7f350256553d000877e1e8190d66b8d84c9a47304e3282373d69335a22701b571a972dd926d623c82a2f8213d4e430599900618f489264803dcbe0d80a000c881a3e0c8bc2d8340552e1620781a093491c0c44003121808433418c4551f4310135c140160ba552d85c1922c573b1b3501553604b3740021c160f8f949a41464ae7d90e6553d74546895492dd8e3eddd6ee345203851ddc52c63000870f8f9498154798c4542c3fde840de7818586d84a826076d604001b28290047d0c13dd59f5d372df8154e80a1f7979f541ce74058a10c620498d28c672742401c232643402989338332d80074036080643a83f3f1e74082c6d84a3fde86d60481858478a9824c56cd40000873e8b65a1ec191a41020a4003e3de6d688477004c6862170e714d1236c0496be6a6b5b56584535025665c9365b16553d6fd43000875a0d6690eb39d09198a97e0557dcae7d511634d01080c89549000873e8b65a1ec191a41011e0f8a9424662a5f8155f72b9f54458d809200c51f811b4129b779d020b10135d1d818ff7a206162093160ba552d85e40,
  0x1184fd4ec0044c76464770008c7897584c3905c854c0813d4900645c0448f54c5f3fc0023060209a905d84318222d01f3159e2c5854f0364402f4fc654551230d9a1c814338241bd16345ad2cd891c51a608427f01561e5c395c66a8486a5532381924530210176163769cfe204f5538391717d535f75c5fa4583046dfc34c5425c747bc574ec0044c76464770008c5d4827596e869500551f190c5000878243e631a42d9683e9ec314537b5067ade0198123e91118d077d0557e67d7504f74dcb195023a0283adc97a5b839daf660453502565e6a35db66b8496c6717084c7066d688476b624686214d0354e620365b46553d6fd4374546000874d83e631f6690b65a5060c51d8192181606161b612a097a5b5798006ca0a479015803a54e12554f34a033160104b5e416cf14082c405e66d04a6de0548031476063fde881858826944ae1615cec6cd40000878291e55a3f56410164f316cf15503a4082c54e123fde24a0334ad6e55e0e2801c4990e27c83050054b6170648b15cec6553d74546000870f98c7d8b6288163e9ba4024155c0505c87054834d8352781c4e62028d725a0bf4d6216804768d576be6a65845665c93a8283a5cb39d017484f188127567d19d097e0557d5113eddd520387a5df51ddc2dd8e6553d6fd437454652c63000870f864690a00618c7d8f92fe204e0355a0bf4d6246b0496c6717084c7066d4de22001be0f98c7d8b67a149199986b9a355c5881e06824d2470311000c4860210cd00003e8291e6355235d5554500430a12111e0c51d81a061620934a0ba552d85e401863f22816014192089c06c400323d65c995843f32cbc4d1cf905620f1618f49b595a211da59b8eb725c213198115c19c1979a9ae4d9ad891a188415,
  0x140dea14cea1f9e96e0d4094d96dcd76cdb0125660f5ad89165879340d5375e1af9c1c0131c39b93988da411da38f5a159015201600f09806d639049d5a5ce1386326dcb765cd6902001cf20a8ca08ded7842528023264f7760cd688fc0ac340295c470f9638332e44b374c94dd5f4e9954f5bf50e2b5301d24cfb775bb8d00021d685249a3d23e0d8b75ed33554d849e114a6156f04b2801c8f0616e64227d709048b28c855903d0600559e1f05c870004a5a1ba8f8144dd784509f5b527839280cd565652b8592d7923e185020b23da4cff7a24166606160c008609348bf33101581b3500006e91e21e0a2f16910575399833087346c3802dfe3d4005c1d62bd510f0b00e8f53a92f4c13303e3ba60a55e60c1661194e0f1f4005d40685d532b0a81b830311e386c2d2c0a55e60c1661194e0f1f4005d63a4bd303a9300d17b1880001a174c92e3a9c28d80f0c4b2000a485d3303e1b4b8347886e4ccb22a4ac0c1c24c4688d92029579830598465383c7d0017575c06858681a1300d0070212f86de21b9332c8a92b03070a36481d63d617605717e9160c11b7f0a55e60c1661194dff46c3b30d84109878e0b1615100bd154487239983969505f45d3f9131da0f1f5191dc005d48269caf3fc364f59e4fc653102230d9a31d84338242d01f345ad2cd897f0567ecc80e00b0f4c134c543909f25c747bc575bd7e86cdb1180d124d64ec001145100170545fe0e8b02bdd63d4364f59e4fc653102230d9a31d84338242d01f345ad2cd897f0562c5857ecc84402f0e00b7fd1b455120ecc31c8e66104260e5a698486adc60f4c13909f61e385401534c5425c747bc5786d2785d815bd7e2b9ce01c6a75e7e36dbb5c5fa4583046dfc6a41720d357905279e50,
  0x15c4fb775d151a255263f661a56b9cf630f5654c94dc9b5895f4e98d3420b34c00524872fd682d83610d6718c25365ba355af7b053398287ad053a502190fc7a5df0849e3e02b3f5902e8202e4ba0d00a0ccb6000fa740b60d8d63a83f17ca64be1b6ad5478852240197953523d2f2081586d275be47768507667f8505a84dce2bc5179e5029579830448465375c6885d530017501950230592992f86dab551e214890065e54d48f4bc82055511461b49d6f5f9e7940a55e60c1121194dd71a21754c0023175018af1442e45512445851c8142c0f51c5170ecc36104d1bd136adc60f4c1500303909f61e385162f5c5fa4582f46dfc75c6886d275bd7e85d530008c5d4062bd511441720d356a0487905269e5a78e1b608424b931184fd79e502957983044846530008c5d406619aa6104d17e33004008d2300045983c7d0021083044135c71ec00721c4104446447a00192638381057f1e4006017c0dc3852c6300146520360dd431e000511400c0364ec000013e4f0000c1191dc00469160bc2f44c76001144402e0b90d1d4004390a0a4293bc72000f03b0160587d1bc001f87a0340d11451000481180400c0b010000300800c25355af365ba398287b11f3a502190a93ace7695ae73d8c2dd7b3eddd3253757d3a104cc26d623d5950dcb8634d035db347d8d2857182cd38fd98000872fc4359c180f968524a9784fc0adec2a4f92fdf72ba255240021c40630a0478180f9683e8b6690642a44e7364072d675803c2601b58e3e275660015e269ce695ae35d555452d85e401863da4e06161004320981c4b374573b1b35000021e3e2820a47d8d080bb64cb92e95c0ec3402959758332f15b684f20a8ca08cf776ccd69400320f40d8b673d8c0486541467,
  0x11aa130e4a81b9e3020833d85e0445d3f9a6121a909215600ac078ab5f16a0f96d9261a07ce16f8613f4060c08d53ca55e60c1121194d878e00051d75545aa758ae5b81f9998e0e1ee67593988d36a19e119fd3259d3199b9503a02d7c0dc393098170c3d30582108e409d8596ce3714955713e0013d8a0003818686da9090004f59e4fc653102230d9a31d84338242d01f345ad2cd897f0567ecc82c5850e00b4402e0ecc37fd1b45512610421c8e660e5a698486a41720d357905278e1b4b8344c4b10b8090c4b58e8608e6970b4ad8505a368a485e80768507655d84d7f34c540f4c18dcfb2a81e25c747bc573909f2b4e9184fd79e505c5fa4582f46dfc4cc6d0183061e380008c5d5516a9d62b96e8681f0013d6793f194c4088c3668c7610ce090b407cd16b4b3624b1615fc159100b9ff46d15449fb320720503802c7145c3b30d84135ab7183d304d3150e427c971d1ef15e1b49d6f91dda1406f44dd99fd400c214169878e1458be13739d71a150164af1461754d717e9160bd1b7f00023175018302e834028b8080332d8bb6403e47cfc0ac372e18d340002d8433e0657b0fa1c8202ed902e4ba3f02b0d00a3e5df0ccb67a0530f91f7ad051906f554d87b67449e116f04b6ee343eddd12cdd634d0000872fd682d83610db85246f39cd7198ea3f1e977c21278f80acfd640ba080b92e834028332d83e1bdd1519a56b9cf630f5654c94dc9b5895f4e80021cbf5a0b60d8433e9ba7b1541906f1864185e3da4d2c35e06161003de09314573b0413323f6618d3420b34c0021cbf5a0b6690433e9ec550640f86f9f5f8155d413df5445d372c65408e80a0e76bcd4094d96e9ec3160816207a4e3c1864122c182a43f17df72b8eb39d1f634d76cca1,
  0x12d42f2c63a181300d239a5d2f86e14169e214a136ec2d2b5e54d4da291331b482010060c1e7940002b08c542368597505a66638387b99d64e6234da867846674c60e8157f4b32c58b8c0018d62c1cd184f800618244f6282555c0f4c166e545f037605c33902738dc5000e06a61b054c87e8730e00b0003c86dfc0e815078ab5f0af3596a0f8480116d9244736cad6021a05614169d748217a623a312377082d2b4312b16f134da1aa130e4a81b9e3020060c0a55e60c1121194c0023175540820101e2ad7c2bcd65a83e120045b64911cdb2b5808689f8505a75d2085e988e8c48ddc20b4ad0c4ac5bc4d3686a84c392a06e78c0820d2f23819395c6245546a811018302354f5c5fa4582f46dfc295798304484653001475d5510459e4f000310d94fd9d2581a254eb7be666383864e6234da8678467f4c9674c666e540e80b5f0370e4c2605c30f4c160842390276165b38dc56a04869cfe1701117cf620808788f80bcb124d5e4c0348785c4bd308864c8edd588d2d5b03e3c0161f80d5ae453b5cd1ed25758175bc51385be184fd4cc6d018302354f61e38001475d5516a811121a905da73fc834d5e4149e386d2e0d1312c42e024312d63a18239a5e1416a136ec2d2b6373ecda19cad0b61760479478ae07c613f5e7941331b56f145878e0060c08d53ce16f80051d75545aa758176793c000c43653f67496068953adef9998e0e193988d36a19e119fd3259d3199b9503a02d7c0dc9356c393098170c3d3061816d82108e409e1b0918596ce3715a8121a73f85c0445f3d882021e2136239361d928613f4003817501d866a96f144c40b4ad8ee980c4ac3686a859002a06e4cc6d2957983044846530017501d6f7884da623a3102d2b616168312b0da,
  0x18d81d8ee7a1743f60cf94c8032a4647204178d76715732900f61e5c20d2f23819245540008c391a66ad744b80600c4e72dd9735a43c82a328233ddd8335a2000c8738f45743406c995909d209a011c18015a38881721c00269a4051370bc3d59c630dcb8001492d843590bf21d680b5df3e0727a0537ad05000fa2d843195ec09a1d4c8037995678e4e5c00f2346c000e46992e018a403c0f01c085c64e4be1b29576788f95d4045183620d2f525bf23819388272346c395c6245546a8486a40d7f51a1c01469e5a1bd160e4c260809001d71c8e0024ea4cc0f858d4001a6291703912e0180f01151044002308251d750103e5b64c5be4a8805c8705b87d5e8655b2481a25cd93159e4f0004fd9d254eb7be666383864e6234da86784666e54674c65f0370e80b605c30f4c13902786c1538dc55ae4588d2d1f80d1ed25001d7380387f1a903409385be1ccda5183660cf952550001e25d1d75408f0918b8c0012c0b38d62c7f0734f800868d54f5885b8e17ed0a0ec090018275c72380091721f57a21930920696c0f8973656f63cc56793c0013f674953adef9998e0e193988d36a19e1199b9517c0dd8170ce409dfd3259d318e33016b916234b47e0347b4940075d821c8e00ec09098db6ecdf2be121683002615a5c2f2d238180dd1a63b2ac040082d2c0031ad2e00d3307400019e22a08c85a36008344c403000067888c4c92e00cb48e0600b8098ecab0b4aa2901d29d777905279e1d0c4b2001e22a2364cc1d1c0900640c00c8f4bc091c4822a176101e5871798657b18800019e22312e4c4034c52f86ca55d8006108c6a80678c1f0d12f86d312c5e21902e024a82ac312d63a18239a5e1416a136ec2d2b4da291331b4002b2368597401c1702431,
  0x184d7f760502a81e76e802bd8185817018048dcfb2b4e900147759505d21a5b804141dba01d95761600a13010a9191e30508d53e373ec0051dd6541745b8ac018040013f6753d8a095570007f0d27ba1b03c2230d8231d9f2c0b34f8007f0734f6288680f78c14315832d40801c197ed0a2354f75c09385be544e6001471c9821703a020a64be1b295762354f6adc639003001475400678c1429daa2985f6192f86ca55d9e205007065755f47336951075839685d3f83b301a600ce209c8d53ce16f80051ce400c115d0fa00147171510745076e8076646858175b03e8dcfb5ae482b4e98605b5bcd586c737f4b32c582308228762931d9f4f8004f419315832d4085d57d7ed0a544e675c09000e00e85c608071c819576135fdd8140aa079dba00af6061605e373ecad3a56f6221b8a0000e98201c72759744f419088c3608c767cb02cd3e001fc1cd3d8a21a03cc560cb5021fb429d702473369513e9750c08d53c3b300e209ce16f85d3f983969a600c0051ce4788060528076850858027655d8dcfb2b4e95bcd52a4645d43084c040008c0e9e201872759fa8680f2ccb1615fc159100b9ff6291561c001c9fa2d40860616008ae73a37a58a9191750c000231e201a1301181858022b9ce8de96849ab315832d5874502e445101b8141ccda1c517544fa610428ecab1743f60cf92a46478e1b0b4b04b80301c085d40420d2f2381961e5c245546a8482354f0ecc06a5c538827385be00147391a600d7f8499c2a81e76e802bd81858178dcfb2b4e95bcd586d55315832d5874502e445107ed0a1b8141ccda75c241c517544fa610421743f60cf978c0861e5c20d2f0003a6ac8f5d0070202e45587445102d1831b814311ab1ccda1c51784e96544fa61042,
  0x1390030014786801190a8009e307c0705c8d53d8530e373ee17020ad3a56f005d7035fd3243a02c3d30439308e16f9a8121a796982001ab718e400c0051e1a5d00256c920061816e239361d9283a02c39309820003d304e400c0051e1a5bc01121a73f9a996c5c0758410950369ab718e400d87460720000051d82000eb2501a7be6625cd9638383159b64e6234da8678467f4c9674c666e545f037605c3390032c5854402e455121c80000147888920ec01678c43653c000960693f6749356c953ae1816e239361d9296e011ef9998e0e193988d36a19e11a1b055fd3259d319a81203a02da79683930982004e16f83d305ab7199b9517c0dd8170ce400c0051c72000642a00278c1f01c175d4115400485c088dcfb2b4e92354f75c09614c30e80b0e4c20f4c186c156a04869e5a608016adc639003385be001471c96e010165d0042354f8dcfb85c082b4e986c156a04869e5a608016adc63900375c09385be001471c96e54004576135fdd8140aa079dba00af604007596e2b2170215d84d7f760502a81e76e802bd81858168dcfb2b4e95bc0186c156a04869cfe1717d5d008544e62354f6adc63900375c09385be001471c982004eb2501a7be6625cd9638383159b64e6234da867846674c60e80f2c58b8c0017f4c78d62c24d5b4f8008605b4f58f88e4d8764a66e545f037605c386c156a04869cfe1717d5d008544e66adc639003385be001471c9825bc01355fb428001c9828696f0e80f3556e0121b055a8121a73f85c021fb4283b03dab718e400dd7024e16f9513980051c72609740219d4f800254eb4f58f88e4d5b80486c0f7be666383864e6234da8678467f4c9674c666e545f037605c33900375c09385be544e6001471c9825d03b03d5d,
  0x11858810e3f5658b28a0b7a82201d02034432e0252683605a4105529849520e9550451f5d1b3502255241721ca35c9f71fde99c9b812dbd911af894d96d1bb0100021cb64dd69081566301103e0b0511f5d225525f71fde99c9b812dbd911af894d96d1bb0100021cb64dd695598c900360581c2856e27c834a833050054b6170648b000162892890415139cb765cd5a0f20a89a06cf76589d58cc0084bf6623e185cf6323d22499200f52f41402434028bd32c332d83e0304133d8a10d898011c0c641a55218204334cc94dc0021cb64dd8c4783682c14139cb765cd5a0f20a89a06cf76589d58cc0084bf6623e185cf6323d22499200f52f41402434028bd32c332d83e0304133d8a10d898011c0c5218204334e0a03c3703641021033c45a0412b84c593cc573b0c94ddb35011f5d225525f71fde99c9b812dbd911af894d96d1bb0100021cb64dd69081566315504409105752f597054898f0618fd596ec04000872d9375a55647a400da0a03c2c3fde8405608185882e08824d2480311000c476000fcce6204362ca20880710cb80949a001b20818c479020dc0d4c8d74a1f9424eb40cd96d1e99c9b812dbd911bb0100021dae5a46419c0b6b9a40bc9b5a1cc139cb764f20a9cf630f52f434028332d83e030f765843334c0084bf024c94dd5f4e80021cb64dc142f0400d8096b9cf631a40bcf56549b588c94dd5f4e80021cb64dc140d8bf0242c3fde2405604a03382e954b617001b24792a40a410223452001001bb011dd52001000fb00c93520010001d0083651c000014800415868016a04869e5a608006adc639003385be0014700016544115d00285c088dcfb2b4e95bc012354f75c0d7f4c90e80b0f4c10e4c2385be6a04869e5a608006adc6,
  0x1594bb641a211cfc0ada59b8eb724f94d1a188415219c213198115340d5c19c1979a937894d76d9ae02c2528cc94dd5f4e9954f5bf50dd151a2b531398804334e41a541d008fb00c0021d6982df80d98d068ba2e0200d1ac2dd1c574343d5da32da4325378ad4c0740200087108ba269ce2f1cd0580505c8a064828f8612701b8f59726561002400509a2f40f0486702c65415ea14ded2346341df4155f71fcd96d1e99c9b812dbd910fb00dbb0100021d697e0246b80b4d8d76e465271ad891ea14c2225934241ed2343f345f997c2528e061618c5d20981d8b8051e026255256787df71fde99c9b812dbd911af894d96d06306548004fb00dbb0100021cb64dd690da0a024090548310575279142f4cb49e0e0f9525580f63016904154a41d4056015cec6cd4005c8728d726ec04000872d9375a4368291e024092f597054898f0161041a904154a41d405606cd4015cec28d7205c87000872d9375a4368291e630163cc58041540e85b3c557839020b12645153848ff7889f5b5bb0100015969401290756d4a033279144ae164b61449e0e8f861558166ec04000872d9375a4366323c900165b49e451280cd2d851278392b859560463e1864155c212623d65c3f32c32028bc5d4352dc1721ca35c9f71fde99c9b812dbd911af894d96d101581b3501bb010fb00c0021cb64dd690da0a4798c1041a5d4400260b0503705cbd65e3c1863f8592a0ce41055295b41520c9e4512d85127839560451f8298d97e2617629a3df8155f541c2126e255241721ca35c9f71fde99c9b812dbd911af894d96d1bb0100021cb64dd6918c193383e0318810c415d58b28a0b7a82201d02034432e025269b3501bb0100021d690818c478bc0dc175d440030bd65c3f33a3c,
  0x10cd2b0915338c4a039277c04f3884d378593b400225024a0a043c270405b3d0573bd560e8fe0b15584d0178c00161025492b091d93c9aa7284e30021735da2fd950009a2f1ce3d42205a3f228160156988019221380d535891ac125af079b19c5cf905a58f9c2131620f1bf50d5f4e937889618f5c19b400108bc0509a68c87079952f8213d02a305aa3cdd97284e734163dcbe2ecbb0d8220009a21da4738bc109688f8166a8f32f0c008432028bf654352f4f4088002f09a21da47396810a3e0d8226a8c0084f36a4bf330352dc400303f07cb75ed5d0d0c94dd4800400108bc26887691ce5a23e0d8f40885f3ace735c667a5df3e02b3f5902e8202e4ba0d00a0ccb6745463ec036ec0400087691680d8b60fc1f17c372f8b7470f60a95d0d03e030f565441330be084c16a8f3765ca139cd078eb72598115979a8d76d8c94dd954f5d151a2b530fb00c1d00800108bc26887739af0780c104b70fc5f0d1ac2dd1c0dcbb574342e8163d5da32da432537745468ad4c35db63adc96604565e6a6553d3ec0307402000422f09a21dce6bdcd078212fd95305aa3d02a3cdd97284e7341673e415883c2f40f5863d26d65688476966e68621054867084c4d035706704de256b80b3dcbe2ecbb0949a0d81a7e68f8a05d89e0a57d3a6fd43895494e62010cd390695000875a60b47c1a6a9cf904c0085620f0bd03d618f49b594f32f1a211c32029a59b9a188415218bf330352ddc2131340d440031c19c1378943f339ae1fd8810df65d18d0695f4e9bf50cd96d139881e99c9b812dbd9104334e41a558b805f9a3e281762782a25525bb0100021d6982d1f0d81a470b617d5d0d03e030f565441330be084c16a8f3765ca139cd058bd03dcf905620f1618f49b,
  0x164cb723c1a0181f24421278f80acfd640cb4e0fb00c1d00800268bc0d8bb2253682c36845260c9bc12db9909640f569881675c5255ad380d4a069935218140141922e401863f660be084c1334420e63da4d1d8183f344cb4e1237b90a0a50f43c6c04c6b42c692301a0181f245bb0101d00800268bc2ec890593681c392dc40030346b15d64cb723c1a0181f2441d00800268bc2ecca0f8420e4334b6174ade3900614002c8f6933fde881858824378fc8a4dc870009a2f0362ee0a4a102224170e2244d0356b0494e6206c66b5a0666bdb66604535825655c7355af365ba398283adcc7b0263a5027504f1901219c9d7467b18d07090077d05508ca27dcae62843634d0108367e68f8a05d896096260047031486056d84a6cde53f82c47e07405e9104d22dc8f0680607c910849e7a5df3e02b3f59065d3e6d54174d4789d4a6ec043ec03074020009a2f0362ed022253682437891ac125340d5b19ad398819811568199af6d99571cd617ce60a0eb730e9409d413c64049d19ec6341df4155f72b98d28c672742401c232643e030346b15d64cb723c1a0181f24421279e977cf80acfd640cb4e1974f9d351df9a3e2817627529bb010fb00c1d00800268bc0d8bb225361011e890420d9cc3a85f7504f7467b7d0557e68f8a05d89609470317de5e47e01629a735c66090077a5df0849e3e02b3f5902e8200f80c2e4ba104b708c990d1ac0dc2e5763b8b85e8ac952dc8f0680607c8e1b0131a50d4282943c2728484058054a615054898f061906954860840dea1ad0b32d3874d4789d4a8b54d3ec036ec04074020009a109688f8bc3d0890620b0c03b56d922e020565d63c82a3dcbe2ecbb000f42d95c0dc2e0c925835235a9540e89e07157850a35bd2c,
  0x18a05d6863c896095783c4703158e414860847e017384e82858628437356881cd1624ce2681b0f80c2756310ccd300217dc42826942fd98104b77a5df19c9d634a3090070849e3e02b3f5902e8202e4ba08c9968e226be253ec03000982d8354dcd88bd60659c074a262f1ca8fc460304334c3f32e0a160bc08609a50bf6623e186410210379d1f5d1b612a2582607819b380cc16591c568f60a9f74ac992023d225a3889af894d96d12b5b8a0070a35c89f20db5504fb00c000555c100f47a18c4dd698bc893c84401c212782528cf80ad8c10cfd64189338ba0803e03043334b92e8412dc23264c0084346a4bd650f24ad8b9795d8ecfb00c00261e8361ae688b68bcbe7dc42889a24ad360d5af29539880d96d1680f565909675c5b812ca0071bd844a35b1261012b859352189f20e3e1841403e3d65c99584bc6b0f36a4cb4e1bb010007dc42570682d9e80d2402262f268415bca20712c0cca15ad29849240c952489237b90a0a50f43c6c04c6b42c001a0892792a49840264346b02201c433402528d5d64cb723c1a0181f24421278f80acfd640fb00c1d00800268bc2ecca6343f17625a362982df4155200c5f99f51d80dd413db2129d1729b779ce60a1020b1f7420e9408ff788644a928054d96d0a35c9b5505d351e27529017a51f81ceb72598115959a5974f8007a08905a09905ad5a43e21814015340d41922d3988240185680f63d85565909675c5280cdb812ca05452b84dbd845540e926489533c8560412d7905b3c5020de3fa52081620b0da070e4593b5573944e0384b3810a0a50f43c6c04c6b42c692301a0181f2444d379bb0101d00800268bc0d8bb224164d837826240d91c0c51f8058a69c2401c412dc23264346b1218204334d5d,
  0x13a0286566939d016b049188126c5b73adb11950536025634a319c9d7a85335c66090077a5df0849e3e02b068063f59007c912e8202dc46264808f48908c99104b72e4ba05c8768e22355236be254d48649e117b6746f04b6e6425903d59e1f0dcbe6ec043ec0307402000150d5375a0f7220448f1a011d5e0f1a54b161901cc139cb68cc808d634f0cd4e48a060cb684875315a0ee2a471596455d761cf76c1d00800261a23dc882dc46070a35bca14cd2c0cd55361298484b37552498860608b4fd9811597721959a4e80a1ac124e7405b16dceb6c462048d809467274d71982401de977c21278f80acfd6406547cba080b723c692309f20c23264b92e8d548d3521947001bb010fb00c00054356b968499ec2212a0f98c3f91c06c440304334c3f32e0a160bc086077a209a50bf660fe0b23e18503791013c2410552c0cc5804129848573c9523a0c16585b3b84f37cf60a88a060f375889535580ee2c1795b4862f0f8870452b5b957838a007126450a35c89f20e3d2262b254412dcf52f58d28c2401c21278f80acfd640ba080b92e8b723c232641721c1d009bb010fb00c000541b570354dd69044314860b47d748a05d8968d7d0557e67d7504f745ca39828476063adc97dd083a50281858660451912a8243e656696b0496c6717084c6fe6c68047695662701b26d622f82182e9530599900618fc4672dd92f5943c84489d4a74d477054465d3e5853b2201822d4e264808f489104b73d4bd7a5df05c8768e226be25365b421c1155e0e4991427c83634a30900708c990849e3e02b3f5902e8202e4ba3ec036ec04000152d95c0d5375a62f0f9c765045398286666b3adcc3a5026c0497504f190126b66f7467b18d076f84c7d05570e6e7e68f69047,
  0x11620ba552d85cc16641922c593b40019042820899045a40c66048ea0a063410e771de8198e96c194114d6095999acd96ddb0125ad9bcd548dbe131af32969451c39b9352189f20da411c14015a18f1a3594172055e0f09a06d639049d5a5ce15d277c10e0a50b4346804c6d2381e0181b2562a1786b42d614ed974f9c15122d535bb0101d0080019089060c00f834260f28b85908cc968ccd689ca1395c0edcd7695b75cf40a8f72f836028332e4b6158cb4e1598e62a17a2d53400224c00f8343ca2e73857139cb68dcd768c808cf4560cd6895c148cb4e22d53400224c00fa2e738b61595112ce05503a4282955e0e43df049922284841a48c05805068060549207c970740252001000890612c0f8fe470f254a2f1503b5663956d218a85e074020022c570b68b85281e081611e0220ba56401863f660be08607344bd32c3e259218098c10d8b979f6141f9120eb72598115959a5ac125b19c5c2131bf9b1a011da54b1cf76cc1658372f8992023d225a3889af895614ed974f9c1511d351c6326d892842001c25280fc0acf9638232655338c4a0384f3890e0a50b4346804c6d2381e0181b23c6b42c4d3781d008fb00c00054354dc892dcf7144d10f8968185863174826074780882e95900618fc4d4860b8a05d8968d7d05508c9989d4a0dcbe0023c0d489548f77e1f6140244a80840de76d84a6ce0347031164ed6d54100089549209051e02206818584703182cd347d741080c634960fccb2f021826942fd9808c99104b70dcbe30596000353ddf6891208fc4d0a0e7728e9409d013c64049d59f46742400748623a9f9120443fde8476004ae168185862043826078f86182cd362e5e47915905191080c7d90e0fcfc745462181822d3f6604565dc8,
  0x1221ca13818015cd5a1a3594172049a6b0bd65e3c1841569a3f858a15b8352dd2a1084003241a544334e0a4311e0c521815b6129b3794fe0b10116d614edb5505033c45a040573c8593b4b723dcf4a55d8ee2e17a2b2541a0181f2386c04c694350a0a50f3884e0384b38c4d3786b42e2d534cb4e0fb00dbb0101d00800225533c83e4705b1889a06d392209d2081816c99584bc084bf6623e1863da4e061620b34cc13344210a4185d2c0ce097a52b78d29848694350a0a50f3884e0384b38c4d37800225533c83e4710116d612601b2f1ac26c624e48827482060422fccc0d4b71000c32d382dc8f5763b8b85e8ac950680607c8e1b0131ad0b8b54d07402000891a0f20f91c4aa40108426d0d8569680f5f7171e99c965909b812dbd181af8956787d360d535885a011da54b09959dca139cd5a1a3595614edcf4a55d8ee2e17a2b2541a0181f2386c04c6b42e2d534cb4e0fb00dbb0101d00800224683c91c4a93826c625c1640f49e101699112784400224684a9666f4606d0d84ad680f5e99c965908008bcf268898599ae7ddb9170427d95a6bca5365b45a03d7a672596426e04b6f61159d7149840281a64d48627c83264800500568d6505c81269ac2f45b32d382dc8f5763b8b85e8ac950680607c8e1b0131ad0b8b54d3ec036ec0407402000891a0f24712a900420d0be06042569f7109a3889360d5af29539880d96d1680f5e99c965909b812dbd845675c526100a0699352189f20c140141722a3e1863d65c99584b723d5d8ee2e17a2b2541a0181f2386c04c6b42e2d534fb00dbb0101d00800224683c91c4aa402f8182f45b0b10178d033c52a0cc5a04129848573c9521522e164f365099584bc084bf330352dc400311d818ff7a03f34606,
  0x12798a10cf80adaf8958d0fcfd641360dc370b8ba080170d8f52f4b92e823264340e121815b6129b3794fe0b1033c45a040573c9520e9573955d8ec4e03a2e1784b3822b254b723d0a0a41a0190f43c1f2384d378593b4cb4e1974f9b5505c1511d351e2752a2d5350178d5584cbd32d89339bb010fb00c1d008002252b2683f1b4362e0426b036028332d8bd32c003289a0fcb6570340e02e0d8363d4bd2e4ba2dc8f1380e12ce04282943d0f134de5763b8b85e8ac950680607c8e8b54d4dc8707402000895509a2f06d05c350d836828382e8202dc8f0680640cf107c8e168101b0134a61215cf21a50d5483a4282955ce543ce2164ed1ad0b07402000895509a2f0362e0174d84f0d85c06005624ce055a60f85b474636c6717084c6fe6c4d6216804768d652fd6205c8165d3e705442856e5483a55ce51380e12ce04282943d0f1b0131ad0b134de55613000894ac683c9a426c5c0a0e771ceb730e940994439d413c64445d19edf4155f72b98d5483f32d1f430bc0860ba54c1665275b240184a20723d2249f20c1401419171f9a3e281762582589801974f9d351e27528a15ba3f858b723c1a0181f239b3794fe0b1033c45a040573c9520e9573944e0384b3810a0a50f43c4d3795584c593b50178dbb010fb00c1d008002252b1b4f2058be4d1b0474630304133c3f2d98a10c320298d28c372682423463404352f5ec14ce60a0eb724f40a9e99c9eb6e4e96c198114f765843335b812cd6095959a4d56d4c0085bd910d96d1ac124bd65d685e1af8941520e3c185360d49e0724122d39220a3214a15ba3f858fb00dbb010006592b128f22f9346c1880645c569f7171e99c9b812dbd910d96d1685e1af8956787d360d535885a011da54b09959d39,
  0x1489271a9691a5e977cb7639614ee2d5352d791533c8560405b3c4593b63fa50372e0c13344203041348fb00c1d008002258c40c3e824f91ac3d59d71596422815112ce06e04b5503a428296f61155e0e43df06ec040012c5496849c6a0f9360d4346a5352195d8ecf2150140162e1781922e2b256401841a01a3d8541f23817211280cc6c04ca05452b84c694344b381540e90a0a5578390f7c1261a5398806b42e2d5352d790ff3bd533c8560405b3c4593b51d80db2129b779db55063fa501d00800225030fa092d9691a41505c81900612681b8f597265612f0212fd95275693d15873856570528bc970780606c8c4a56d1a122279148b54d8fe94304cd1080c104d228d72074026ec04000895483e824b65a5261a43147e01484376284381cd1624ce001b46311c4083f1a0557d67b7dd087404f19012755cc19d033a8283a5b03582518d04355b27a0645903d001d27e166360e65a0675aca009d240c9295b5235a9277c0002250243c9f19425355b235c665903d6ec0400166361e85a064155f59edf7421d013c64049d57306740cea0a0e771ce96c194114d6095999acd96ddb0125ad9bdbe131c39b9a40bdaf895360d535878d56c9640f5675c4a007139220a321418014152009806c9d58cc0084bf6623e18641a55694520a1623d8549f5b6097a5280cd000b12b091f9a3d0379e28175b612a25825b380c593b5974f9b5505c1511d351e27528bd32e07345bb010002249a0fc16189265492c3f91d18c2c405e93fde5820586c84a82e086de05001b48190248437131bf9bdc39b9ac125a40bdb19ac150f998115681999571cd617ce60a0eb730e9409d413c64049d19ec6341df4155f9a3e2817625824672751c0c42401df79791f805e977c21,
  0x15a2090d8c0630b71c02740de74a6156d84a8f0616ce0390408470316d54147e078fe9454ce31280e13ce2134de000898250f281201b82740de74a6156d84a8f0616ce0390408470314860b8a05d8968d7d0557e4483ac6d6c6264e0354dc87284844d61e058375903d65d3e6d54174d4789d4a18c9b08007094a03f02b3e58e08c9954ce31280e13ce24382942d0d1a0131b48e0780606c8f1ad0b134de074023ec03000895a11e8f8c02dc357d9660de696b049650456bca5665c9365b100196599346c0eb1b4677e68f39dc78a05d65045896096666b365b7470316c049484376b66f40de46f84c4b03370e6e6be254ad6e6902f4d8352801c26d624e48828c852f8210600581e934a6152f597054898f0619045165d3e6d5417054474d4789d4a27d704d61e5903d000895a15247a3e300b70d5f6598160dd622f8212681b2f594275663c82a690476866c3dc5168e226f84c4d83570e714e6266c0496b669650456bca5665c9365b13a8487e0557d68d8905d264808a60b05005480080648b65d3e7054474d4789d4a3d4bd18c9b08007094a03f02b3e58e08c993ec03000895491e300b70d5f65993405a41145df7a0643e02b59e1f3f5e1365ba4d8357b11f4d48619059050054e6230648b6904705c819006168c7c2681b8f597265616863c2f0213ccbc5783c735da2fd950c80a58e41275693d1580d4ba73856570522e0205853b8b54d2ec918bc978fe940dcb8304cd634d01080c104d23ec03000890f96807e092d86c1916787cd96e9360d5ec47d3521864164140153988c1922da411c1720640185a31f09a06e3d65c99585a18f0bc084f32f15e0f1cd768bf65432029639049d5a4f4560352e9ce1595c148b80822f25cbb2441e0181b23068,
  0x1484201a40708c99094a00d00a0ccb93f02b0dcb82d8693e46b1080c104d2636024082c3fde56c84a6de056d541405e95a0733ec0300089825210803e1a4ce620430f80c62ca210ccd088073007408475094a03f02b3e4730780606c8c1a12249c6a104d2636024b5e454cf21581016cf14082c3fde56c84a6de056d541405e9164ed3ec030740200089825215a0731d4d65e9ad9a5e814d94114e7729eb41599725d013c64048ea121d59f467425f8155f79798a10d892846326d974f9d351df5a36241762982e27529ed784fc0acf91cc1e0181b23068489271a92d791533c8560405b3c5020b0ff795b2129b7815b5505017a4593b58d808fb00c1d008002260948568084751ccb76382127800226096316807cf91cccb0f8752f021305992fd62900612681b8f48926480050050647627566690476866c68e2205c876f84c4d83570e714e6264d61e27d706c0495903d6bdb659db3705448fe94636020780606c8c1a12249c6a4b5e454cf21581016cf14082c3fde56c84a6de056d541405e9164ed0740200089825215a1ac35c750cd298552b5ba3c184a00724122ca3214008f92c278191d8700dcb82d86c1080c104d2000898258c5a01f3003e1d443624ce62ca20f80c0880710cb80949a0d8702d873104d2000898258c07d68300201d0070949a08ca20d80a628430d4ba624ce0ccb62e0200f86c2ec91000898258c07d68080b61cc3a55ce5555511380e0004c2812c5484a1c57a7a05339dca7ad057404f190127567d19d097e0557d68d8905d8a60b4806e35db328571598377de5e6284343829624a118c9b42d0d080071a0137b5e1094a008c991b48e3f02b0d00a078063e58e0ccb906c8f1ad0b74d4789d4a47e078fe943ec030740200089,
  0x17b0535a0660ccb62f4cb7adb93ec036ec040003f5701b35c6269137739e80440a0d4bd0ccb63d02a0f80c3cdd93dd9610ccd7284e30021735682fd6273e412682f5883c2f5970548957e3c8f06168047904156966e68e2205c877084c4d8356fe6f4d6246b0496c66b6bdb66604535825655c7355af398283a5021901219c9d090070dc0d0849e3e02b3f4753adcc7504f7467b18d077d05508ca27dcae628435853b65d3e7054474d47104d28fe94626007e68f8a05d8960989d4a4a5e23f82c405e928d72365b44e6207a6726e04b6f6445763b8b85e8ac958b54d2dc8f0680607c8e1b0131a50d4282943c7440de76d84a6ce03470314846947e076d5411ad0b3ec03074026ec040008982569630751d43e445a11adad4a8d76e465415ea14ded784bb641974f9c1511d19ecfb00c00224d84e1e8570b6631f53f4754b1a411c9959dcf4a5a3595ca1ccf36a49a6b0432e0352e83617cb8080cb4e1614eceb731d413dd351cbd32cfb00c002255c740ba359a00fcb61d51427c6549df06ec04000894096943c74139cf4a5cd768f36a4f40b800328b60dc347295c1cc496c6716be257084c4d8356fe6c4d621001c04e1ac6846b0486742465415f8155ea14df7979ed7858a10cfc0ad89284f92786326c201a5e99c9b812dbd911681cdf5a36241762982d8d80a27528fb00dbb0100022609484690d5370f93521814014191d89f5b417211280cca05452b84c4b381540e90a0a5578390f43d264886c04c692322e1481a0195d64c1f244ba080b7638b92e8f80ac34028fd280372682401c232898a10d89338332d83e1a46b42e2d5363fa518d8092d791533c8560405b3c5020b0ff795b2129b7815b5505017a4593b539881681cc1d008fb00c0022609,
  0x14a8393fde8164ed55ce51380e12ce04282943d0f1b0131a48c0680607c978b8528b54d1ad0b134de074020015c224b60f8f481c390f9360e41401417211681a8a01c526101538489f5b5280cd2d85c1922e401863f6609b588be084c1334ba08042030b92e8412dc346a4bd650f21e84d3784b3810a0a50f43c6c04c692301a0181f25e2e14a2d5346b42e3da4c1d00800570892d83e3d2074a8391889a03d39220bc08418014bf6601722a3e1864115015248c16595316cf60a8692301a0181f25cff7a11d81a3da4d480041d008002262f0f8f481d2a3c87a1512d85c1922cff7a15316d1d818002262f0fa073ca411502454c5b4a84247600620433cda962ccf0d4b71000c9069540dea10cd3164ed1a48c0680607c978b8528b54d074020015c224b60f98c82c24162091a60b821200c51d8262417629a3df8155f59edd01e4d71e1f79791f8058a10e0734589339d351e2752800570892d8367a18c0fc78730ea17dd413cfb00c00748b60d83f359d01e45d8a68f896097e055470687d67b40dea7404f82858755cc824753a8285a06639c113a5b06d54174d4789d4a81cd17de5e62843624ce6ec040015c224b67a18c0fcd71e1218bd4e5683b22818565a021d37074020015c2d888324770f15f8f163905a011dce045a3889360d53988168199e91dda59b9c2131bf9bd35891ac125b19ad981159571c63405614ed974f9c15101a0181f25e2e14a2d535676cdaf6d9bb0101d008002243f2d95c35ce7045a90d4ba3c85c268362e0204a8602ed906f04b3f02b6e6723e5df1b0131a48c0680607c978b8528b54d1ad0b6ec043ec0307402000890fcb657166691e91dc2a3cdd93dd967284e30021735682fd622682f054113d4bd0d00a0dc9a0908d,
  0x16c0496b66f6f84c70e6e6902f6be254d8354d61e5903d4e4885a514060057e68f27d6a054898a05d488328f0618960959d714956b05c8490408470312806e484698fe9447e0765d3e7054474d4789d4a49df054ce31280e13ce2134de6ec040009a2250f824084a9ac1ac651cda011ded235a38886341d360d5f415539880d96d1f7105680f5e99c965909675c5b812ca0071bd844a35b126101352189f20c1403cbc6b0352ddf997c2528c400318c090cb4e1974f9c15104334e41a54692301a0181f25e2e14a2d5352b0d8fb00dbb0101d00800269a42255c82cb60f8366b0352dcbd65c400323c1843f0da3f858cb4e04334e41a546c04c692301a0181f25e2e14a2d5346b42c1d00800268895720b2d92b0d9aa300e426c5c8fe164a8716952c6f04b265676e6720cc98728733d02e7a053080070d8967ad0508c9c5853b1a48c0680607c978b8528b54d81c3990695094a36302473d293cda90d4b71000c10cd332d386ec04074020015c224b60fa0b7b0651cc0f2f02226c810580506462054834de1f27840598606952c5853b49e11000891a240738f5261bd4a87111da1885a3595340d49a06d392209d20800261a44d819189af3502539828365ba3adcc7b0263a5027504f191117467b1080c7d03e104d28205882c2474d4781c393ec030015c224b60f8d66305b1889a06d392209d20818014172292b84c9959e3e18415249540e9ca13a411515316dcf4a4f36a5cd768352f4f40e63da4d1d818ff7a0cb4e1573944e0384b3810a0a50f43c6c04c692301a0181f25e2e14a2d5346b42c4d379480041d00800570892d83e81c39155f9a3df72ba28176258251c0c5211a51f81e27528002258c7d2090f81015cf216cf15483a4082c55613405e3,
  0x19c9892850b435e814c2001c6804ded784252806d238fc0ac340281e018f9638332e41b23cb61ed1d81a061604d3786b42e27528c16660ba54372e18d34023271eb415f742064151bb010fb00c1d008002264110e081446459e1f5a51449df04d8354d48627c83438294e6230500542d0d6904705c811a01368c7c2681b6863c1b48e265615783c078062f02158e412756906c957a5df735da2fd95738568a85e3e02b3d1588be3b3f5e1365ba570397b0261ad0b5853b8b54d0648b30599190540fcd16ec04074023ec03000899044381cb61ec59265613ccbc2f0210c80a2fd950d4bd3d1588be3b570390fcd1818588247b7a5df2dd8e3e02b3f4540648b3059982e950dcb83ec030008990443190541e43e445d19ecd7199f40f9691d5d351c372e18d340fb00dbb0100022443190b67a2091ec0a0d4ba0ccb62e0200f9112dc707d03e5a475820542ed90305990dcb8634d03ec030008990443190fd150212fd952f5613d158260598bc54570393ccbc2dcb90c80a0d49908807084a16204362c5a7e5091981218d047a0537adb93587b476060fcd18185889d4a0648b3059982e950dcb8634d0094a07b5e10008990443190fd820541698a10df910589284332602001c23264341ee275298d34025281ed7851d81a061620ba54002264110c643f6083587b084bf654bd584f4560981662f1515c16cf32f0b72e4320281922cc1664372e18d3403f344002264110c6481cd60d07b5e86740de814cea0a1eb414e940800358e67b0651e85d8968d8a60b7d055480317de5e47e01002267e11c62c5a264340282201c372e02126c421686204865415ea14de95e8e7729d013dd59f467425d351c0022432091ec82241359f9105c765045398676666b365b7,
  0x143c631ad0b32d388b54d2ed903f02b3e5df074023ec03000890fde926863084bf660c158e3e1849c06e3d224992001418e41a560a16209020bd32e07344002243f7a49a43c63228160163e184192163d854a20712809ca11f5f997d8c1a11d18db550569911bc12db99ca41a549f195037aa0a1620902207345bb010002243f7a49a43c1418dc765045398676666b365b76c0496b66f6f84c70e6e6902f6be254d8354d61e4e4885903d0600559d7105c8465d3e7054474d47000895a09a051f82847d71d94114e619d999acd96ddb0125ad9bdbe131c39b9a40bdaf895360d53587939221640f418015675c417210a018df9a3e2817625825974f9c1511d351e2752969911bc12db99c9bb010002243f7a49a43c144746322a3e1841618d2d5be3d854ff788a20712809c6341127845bc12db99c95338c4a0384f3884d37a41a549f195037aa0a1620902207345bb010002243f7a49a43d1d280631e18d0fc370b8ba080f52f4b92e8346b15d8ee2e17a2b2541a0181f2386c04c694350a0a50f1c06b42ccb4e22d534bd32e073441d00800224420fe40268142d9e81ee158f0614a0278fc8a2848405805064545a47427c6540dea8285882408705440008981a40268147a10f1c04c6fe6f70e6e6b0496902f6be254d8356c5b74d61e360645903d59d712801c4e48828c85001c0268147a09e5a0191507857593634a32e820090072e4ba08c990d00a0ccb6000890fcb67a0200d851094d7198d56bde977ce60a0f80aceb730fd784d96e9d413dec099d19ecb71c1f40f9691d608144e9408641518d340372e1d351cc1665bb010fb00c002264110c261453587817229640f63e0dd676cd5338cd61044a03969911f81691f8044f389bc12d8a10d0e0a5b9,
  0x177cfb00dbb01000225e92d89a1b1612612c2f1ac6903610cd35853b73d293cda932d38000892d8342683e5720b291ea828584082781e934a6158f0618fc8a05805064852881c27c6590599300212fd953d0a62847d2f561054802601b27569738a44382942d0d1a0138246c1b48e0780606c958a85e8be3b1ad0b8b54d49e115a64407402000896f4b67e09a0f95d1b05881e9382c308f0618fc8a05805064852881c27c659059910ccd3015849e118246c5a6444382942d0d1a0131b48e0780606c958a85e8be3b8b54d1ad0b07402000896f4b62683e574142f0a03d0a616207a4e0b0c23c1863f2281601419214a2070a11f4152009f1949806cbd652416649d58c43334f5768f26a8c0159cc13927845cb68cc808ccd688cb4e2091b1699110e0a50b4346804c6d2381e0181b2562a17a2f8ee2d5346b42c1d00800225bd2d9f82683e575ce29023325a3335a27284e5705273e418bc975883c0780657e3c06c8c680471a0917356868d6532d385853b8b54d07402000897a4b66909b27dc765045398676666b365b765d3e74d47000895a1f8599b124dea82858408688243e81cd1476097d67b0f91f8905d7404f190128a68f7567d6365f19d096d54174d4789d4a18d047b5e13f02b3e5df3ec03000897a4b67e46e1b9211a60816207a4e3c1863f8592a0cca15ae0b7a92d791240c902195295b5235a8002252643e4027c65188180153787c1520d661809e1012b171a54b09959dca139cf4a4f36a55d8ec352ea2e178b80822b254b723c1a0181f2386c04c6b42ccb4e1614ee2d53417205cd5a0bb640fc0acf977d27845bc12db99c81d009bb010fb00c002249b7a468244385763b0d4ba8b85e2e0208ac952dc8f0680607c8e1b0131a50d42829,
  0x159834029a411cc1334372e1a388842031360d5a11ad1f8044133d39899358798a10db0125640f589285ad9a5af6d9676cc2001d94114d6095f74202327199724d96c464048ea1218d97c67425974f9c1511d351c63410d56e025280fc0acf977d69911bc12db99c8332e4b61b03f18c9b039bb010fb00c00225e97e4370a8f3650f52f4bc08434028f776cc1334372e1ce13842031cb8fc3f3455e0f206161638fa0b821a411d200c5a11ad1f8044133d398998a10db012589285ad9a5af6da090f82001d94114d60951d825f59ec2327199724d96c624175d013c64048ea12229a3dd59f58d97c67425f8039cd5a1a3594bf589614ed974f9c1511d351e2752863410d56e025280fc0acf977c332e4b61b0fb00c00225e926c0e9798a10df61418d259892863d65c3f32c2001cbc08423264c165834028f60a83757cf575cb96495a0ed5d688cc08cf3764c968dca139cf905620f15f8f1a011da51b8cb4e1614ec25280fc0acf977c332e5596455338c4a0384f3890e0a50b4346804c6d2381e0181b23cb61b06b42c4d378bf589a3595cd5a01d008fb00c00225e926df8038652781c9048b28c8506005054864d0354de1f285715987270e6e4e62349e115a6446f04b6e6724382942d0d1a0131b48e0780606c8f2d86c1ad0b05c8168d65074026ec04000897a49b7e1a51b8652781c9048b28c8506005054864d0354de1f28571598724382970e6e4e62342d0d6909f1a09168d6505c812686c7e46e49e115a6446f04b6e6726ec04000897a4b61b0ca6b8494d61e6c4935903d6b66f6f84c70544000895a1f8689c259872445f40f8651c98d548420311f81c4134a081620b292070e55d1b03f18dbc12db99c9ed785f91b8352e8b8080bb640fc0acf9,
  0x10f83669566305632701b264399069510cd38285881c305763b8b85e8ac952dc8f0680607c8e1b0131a50d4282943c271ad0b8b54d7a40e0740200089269f882027030412dc3f1ec346b0bd58415200cb4e1e9038002249a2d95c10a40264390e43f344b723d5d8ee2e17a2b2562d534002241b81c301863f22a3da4c16016061201915169450152009f1949806e416649d58cc009d277c1c1511e9039bb010002249a7e20843c2709a40184420323da4c3f34606120152009806c9d0c23f66041330be084bd09e2f25c1e0181b2306804c6d43c6b42c1d008002249a7e20843cc009e9590070828587a40e0008926a0843c14818481d1680c1037a84334e0a162073443e0ddcf5a41920841330f56563f660be084bd09e2f25c1e0181b2306804c6d43c6b42c1d008002249a7e20843cc0274300f82528034028fc0ac372e0f9638332e442030b615a27528fb00c00225f88222e300407383e0dca03f02b0903e3e58e0d0572d85673d69305632701b3cd94265610fccb89d4a3ec0300089269f88222e2f427650f215cbc085cf5a4c158c9c06c9909cbf33040030432e036028350f9f90de090203f18c9b0390e0a50b4346804e2f25c6d2381e018332e41b23cb61b025280fc0acf977c6b42e275281d008fb00c00225e9039ea828584082781e934a6158f0618fc8a05805064852881c27c6590599300212847d2f5610548049e115a6446f04b6e6722fccc1000c10cb80d80a0d43e7e437824084382942d0d1a0131b48e0780606c8f1ad0b094a03f02b3e5df89d4a0ccb92d86c0fc6326c0e3ec03074026ec04000897a49909e064705a818586284382cd3634d0624a11080c08007104b708c99002260903e821f80d43e084bd584bf6609806e3e0dc9d,
  0x14a89859c50214a207018014a15c415219661c9340d9691d09f195277c017205a35949a021c39b80022640409f86950f104852881c060052857105486598724d03670e6e690476863c5783c58e417384e72c385a47427c6549df04382942d0d1a0131b48e078065659106c8f1ad0b32d385853b05c8168d6573568268083dd96905990740200089305027e0b70e43b56dd7575a23d02a330233cdd9325a3000ca3d95872c3887d661c9360d5c39b93988da35949a02000225f85a13469436826241751c1a229a3d8d97db550627528002243f409f909dea828584086881cd10f836476098905d8a68f6365f7e027824086d54189d4a0008926808650bc084f2164bf660c158c1920a3e1849c06e3d22499200140e435265694502201c9f1942126d277c241104620490e0a4d76e4654150b435ea14c6804ded784252822f25c6d238fc0ac1e018f9638332e41b23cb60d86b42de903867425f809e09021bb010fb00c1d008002249a0f836451680e49f19641664c0120bd584152009806c9d0e1277c10e0a50b4355c1486804e2f25c6d2381e0181b0d86b42e2d535bb0101d008002249a0f8b60d9952f8213d1580003e2d95d2f0c01200505c8a064548f86127c65705447a40e49df08f6938184882408000892690f0516890039159cf5a4c158c002243e2da2e274380915d8ee0a1622e17a070c22b2562d5358d97df809e09020002249a0f8b606c36199691d4d616d8d340420303f0d95d8ee2e17a2b254b723c1a0181f2386c04c694350a0a50f020413486b42e2d535e9039bb0101d008002249a824081e18d0fc370b8ba080f52f4b92e8340e0bd32ccb4e1e9038b723d5d8ee2e17a2b2562d534002249a06c3f0d8618fd988f4892f8210507b2f4cb,
  0x1215660f4180156587815219340dc172049a021277c0002250f695680ddb7360646c04959e1f6bcca4d8357a40e68d65268084e6236b66f6f84c70e6e7054400089695684d0370d969451352189f20c14014190ddc39b9a411da18f15e0f163905ce09d614ec17205a35949a021277c1bb01000226088b90f7e0365c5661c8a0071694509f1964122ca3215a35949a021277c1bb010002250f7e1c2064372dc3415c400dcc1658f60e0f3765ca138cb4e1cd5a09a0203f045598e62a17a2d53400226088b9f8738270c5211a51f81d1d80e08161b212a0b7a9b779d0204607345b5504002243f04411575a239828330233a50235825325a31912a355b53ac6d7284e6b06b6c67173e414e620365b47084c5883c5a0526fe6c57e3c4d62159c4068047694512dc397e42732d385853b65d3e705447a40e68d6573568300212f4cb2fd6226808000890fd020449e3e02b080513f5900dc2e2e8203d5d72e5925683b5763b8b85e8ac95565a0068063202307c8e335a51b0137384e1a50d72e3f428295783c43c4158e3e1ad0b32d385853b8b54d7a40e73568905992dc397e427300212f4cb2fd62268083ec0307402000890fd02694510181f25c1b2322e178681022b8e52b859275b1580e23e184a2071ca13a3d2249f20dcf90414015620f0191895f8f099591a011ccb4e1614ee2d53417205a3595cd5a09a020f765a41664a15c53787c1d00800224c159da4100714ac5c1a48c0680607c978b85e8ae393d02a560383cdd97284e73e415883c57e3c26564680476f04b6966e6e642708725903d32d385853b8b54d68d6573568268083dd9690599074026ec0400089305f85a1661496c2881c4984027c8305005064624de1f2857105c81268080008969068,
  0x15763b8b85e8ac952dc8f0680607c8e1b0131a436300270d4b71000c10cd382830824260fc117356868d65268087a40e8b54d7054465d3e5853b32d381ad0b3ec030740200089022415883c7384e57e3c72c386804756639694378a85e5a4748bc97438290780642d0d06c8c32d385853b8b54d68d65735682680840c363dd963002707402000891a4368f15e0f1a011d63905a50ddce15d691d22f25d0e0a41e0190b4341b230681091d8018810d8d09d2b85a3e1863d65cf3650bc085614ecbf589a35949a021030da41a54352dd8b33c400304334e0a0c2090983f0441d00800224c009c0606c9507c8e8a85e1b0138be3b1a50d57129428297392c43c41690277e65f1ad0b32d385853b8b54d40c36906958283082426265613cd9407402000892f58d09c8d18d077b0737d0551912a7dd2b6b06b6bca54e620365b45a03d596426e04b6f46059c502dc8f1a48c068065763b07c978b82773e415883c57e3c4d621680475853b65d3e705447a40e68d65268080fc11265613cd944ae168f8618f597906958283082426094a37e65f3ec036ec0407402000892f58d6902765e3c184bc08641098c1334420323fa5041348bf5889a0203f0440022609098314846947e0782030476036c84a82dea6dde76d5410008940c360486326c651e82001ded78425280fc0ac23264f96383415cb6158c1658f60e0f3765ca139cf905620f15f8f1a011da50dcd7199690e4e7729d013dd59f467425f80d90e0a5598e50b4362a1786804e2f25c6d2381e0181b0c2061606b42ccb4e1614edd351e2d535e9039a3595cd5a09a0203f044fb00dbb0101d008002260a8203005640195295b49e450a35c8172049a021277c1bb010002250f5a4391949e070a15c64122ca3,
  0x102c63065bd910860608b538b723c1a0181f25daf894fb00dbb0101d00889020008bc244dd690d9c9660453a85f65e6a35db66b8496c6717084c7066d688476b624686214d0354dc2f4e620054895a01f8f0610dc2e8fd983d59526d625763b2dc8f0680607c976553d6fd43745462181822d4e3ec032240807402001a48be400fcbf0c0112f40f305aa26c274de1f5983d59570054832781c28c26284245a40d001a48bdce3ca40409220f80d59098189a011c18015a35941720400690144d89b09d622f82126811001ce0f9688bcbc30011044c16a89b20416014bd65c152263c1863f8592a04c19214860608b53889020008bdce3ca404083e5a0a30984b6e6426f6115903d4983259d714956b6ec04001225a0a10902c3fde2404d74a033554d84b56f49d6c12cdd15cec000874092a28c1303842030370b841330f5088be0855d8ec860608b538b723c1a0181f25c1d00889020008bdce0f968268c02f011909640b5b81bd480040021c432d9680d8bf03a0782058478ae81e937d9068f06182cd3634d08fd981081e2f8212f40f054864d035305aa4de2226d656880d4e6202dc8f0680607c97895492181822d4e2240807402001a48bdce3ca404083e5a40d0260b34c372e0420304133d8a035f74adaf895360d53588499591a011c860608b538b723c1a0181f25cd96d139881e99c9b812dbd911bb0101d00889020006922f3c9020f9696880d0260b05037034212851f5d18810d8d97df8240b723c1a0181f25db350225524860608b539bd9116787d360d53988148004890201d008008bd025a5347d98a0348d18d077b0737d0551912a7dd2b6b06b6bca54e620365b45a0524d62159c40680476952c265677284e73d297e65f094a33cda963024,
  0x10f9682f5f663134598300e1f72b98d5483f3460616209a523e5e1690e5af8956787d3609c150dd35885a011da35949a0c11f811b412a0b7a9b779d2d791020344b375b350225524860608b539bb01089020006922f738f29000d26836024240d8860608b538b723c1a0181f25c1d00889020008be0a4dd690e5097e0551991d7d5111951f7b6746f04b6e642355235903d2dc8f0680607c97745462181822d4e3ec036ec0422408074020022f4d1666b83e631f65a0384991d8183f34553848ff7892783a06161280cd5656609a512b85a3e1863d224860608b53869230b723c1a0181f25d47001bb010fb00c1d00889020008be404b20a478150dd264760654e123fde20fccb49e0e818584a0332f02155959826944ae162fd988f8618f48905026305aa1a48c2dc8f0680607c974b5e482dea47e046d04a6dde74080d6cd402181822d4e51c006ec043ec032240807402001a48bdce3ca40268302b9f64198d549680443f0c0be085370bcbd03cb723c1a0181f25e25524860608b538890201d008006922f73a408291e268c0050266a89b204c008416014bf0c0bd65c152243e098191da3c184a20723f858a14cd2a0cd29788fe0b10135d2d851560e95536169911277c1bc12d0e0a5b983d538310b7b89f5a9220344b374573b0860608b539bb01089020006922f738f290102034354dc364e6205a0242801c28c134ae168f92e27c83050370949a4d6210d80a680470d4bd68d653d02a269aa3dd96300212fc3081cd12f4cb0ccb60f80d2dc8f0680607c97325372181822d4e2240807402001a48bdce3ca4040922035702781c5903d284245a43628c8559e1f060054d82705c81001a48bd2226c240503741464049ea14de99c867425ed235b812df8,
  0x168c1e68621054864d0354dc1447c1a10cd3828264e6202181822d4e0dc2e3d4bd6343f32da15683b565d62f59426d687304e72dd92e8202e4ba0d1a93c80d904425763b2dc8f0680607c970740222408001a48bdce5a426a4e061623c1860981e3f6611e098be084c133442079a211da188415219340d5370e4860608b538bd6509b5a1cc139cb764f2036411093988089020006922f739698282672598114ea17d979a8d76d9ae125b19c5c2131c19b5a211dad891a1885340d539881370256807c370b8f5654be084bd32c3e10a0ba54c16655d8ecb723c1a0181f25d954f5bf50dd1518860608b538fb00c890201d008006922f73a41109067dcae6355247d8d8fc8a2848405805054864d0354dc394e6205a0422dc8f0680607c97895492181822d4e0648b82e952240807402001a48bdce9043e108307dcae6355247d0c404402f0116cd40895492181822d4e305994b61782e9522408001a48bdce9043e5a0421a95384926361280cd5435d2b78c4b374573b00021d2c5a101100413ace77b0405555135db38fc8a284845983d058055961e054864d03012cdd2181822d4e0648b4b61722408001a48be410f9682f5f663030425f815466491f54446547ded104eb39cd76cca15c5660c0b723c1a0181f25d954f5d1518860608b538fb00c890201d008006922f0603e5a0bd7d98c4d030408e80a0642fce76bcf80acd4094fd784d96e8fb00c00690870603e7d98c280d63a9ed104dc1951f2181822d4e2dc8f0680607c973ec030740222408001a48bc3e5a0bd631548f9ec1008a058058f8dc0550e554d81951f49e117b5ba6f04b360a56e6426b8385903d2dc8f0680607c9712cdd6553d745462181822d4e3ec036ec042240807402001a48bc18,
  0x1638b6019af895e99c9b812dbd910232898a10d898011c0c51f06921820fb00dbb010005a60b21d8c4dc060486541467425ea14df802ded234252686306436051e99c9b812dbd9111f069af894fb00dbb010005a60b21d8c4dcb601814634a30dc9a47c1a09036828394d8354e6205a0004d6216804768e3d5803c58e417380d57d3a2dc8f218180680622d4e07c972240807402001a48bc000c1f72b98d5491f4303f32d01100bc0860ba552d85cc166640001b350225524bf654f40a8f3759580ed5b684ca08ccd694c94dc860608b5395d8ecf776dce03489020006922f5a00000209a523e5e13609c150dd1f431011020b7a92d791020444b375b3500172049f07c9a06c99591a011da38f5600f1639055f4e8860608b5389d5a5ce035bb01089020006922f5a240000d1818580f8000022f5a2406920a820000a50f7c10b7b92604522090a0070a304c0021c165a09e901020461f5983d4d8275957005483001a426d6827c1f1863d2263f858140152a04c192140021c169010228c131012d851000b1560e8ff78953831284cd22091553604b3740021d6840926284110e18d549f7a391f82a26176292515383122090a00709f5c1640f4a3215af8956787c180153609c150452b85a3e1863da4d1d818ff7a206160b723c1a0181f25e25524f3759580ed5b684ca08ccd694c94dd5d8ed35884172049a06c99591a011da38f5600f1639055f4e8860608b5389d5a5ce03547000890201d008006922f5a2400fa08828005bca20712c0cca10912984923831522489f20d48004008bcf25a03e3f91c4a815044cd300111080c0fc1f5a4260dc2e3d4bd104b70d1a92f5943c80d904425763b2181822d4e2dc8f0680607c970740222408001a48bdce03447,
  0x10ccb60f80c3dd9610ccd0dc9a00025330403042e1dd5d560c808cf5768cb691cc1f099584bc098c1334420303f2d83202835019cb8fd5e0f1618f437268b7638f80acfd280cd4e5634f089020fb00c000948b101a30a44e735a473d8c32823324773d595574482f8212dd8e3e02b3f4a00fcb60c80a0d4060dc9a224083ec0300025331ca300bc0984e735a473d8c3282332477575932e8203d4bd2e4ba0dc9a2dd8e3e02b3f4a0224083ec0300025331ca0d406885340d5a011d370bda31f0152249b5889959e3c184be085ca13a3f134c1659cd690f60a9cf630ca08cf3758c91dd580ed5d64cba0815b484b7638f52f4b92e8f80ac34028fd2803726824068bd32c332d83e0304133c232898a10d8d05189801f7a3a26176258251c0c51f811b4129b3794fe0b1010362952dd5521b7509634f0cd4e48a0608701a41a5521821037a84334e2f00139880890201d008fb00c006916982c009edd013df4155d372df9424e804c66048d76e465415ea14ded2346326c2001cd96d1e99c9b812dbd910fb00dbb010005a5d47d8220901a6e4d604dea14ded234e972dd213dd19ec6341df4155f997c2528cd96d1e99c9b812dbd910fb00dbb010005a5d47d98d050121947a19d033a82839daf35025000d8188e87b0d604e145583a4b0335560d4a56d490322791449ce854cf2158104ade3164f048e0f6e04b6f64413cdf16cee6ec040016922d010341e2f40f6884726c2768621054864d0354de256b80b7e65f094a3630064e62010cd390695001a45a60b21c0611da30789b09da188415219340d537018bd32c3e0304133d8a10d398804334d898011c0c51f06921820006916982c8763006048654146326c67425ea14c2001df802ded78425280fc0acf9,
  0x12e63c184b60642126e410546204929074652703526501580220691f5d1d59f58d97c67425f802df71fdaf894a35c8d96d1e99c9b812dbd910573b1b350225525bb010005a60a0908705a3e4dc170cd2d8512907556565015811f5d18d97df802df71fdaf895360dd2b858bf660d96d139881e99c9b812dbd9120b00025024573b1b350225525bb010006916921c168fc3f334c008442078bd03e4122da211c180149b09da188415219340d4006913821c162f9360dccd300211081e2fd982f40f8f8619048b0600505c3b8f6938185882607478ae7d9060fc5f3adc96604565e6a35db66b8496c6717084c7066d6884726c276b62468621054864d0354dc0989549745466fd436553d2181822c372dd8e3e02b634a33f4a00dc9a4e62082c003ec0322408001a45a4250258d8fc8a284840020a21d1f05c3b584bc098c1664980e5cb8fd5e0f1618f5a211da188640185340d63f2293721c9b204160e12d791020b23da4cff7a03f2da061603202a09348352dc400dd01035634f0cd4e5398820b00037268b7638f80acfd280fb00c00691690948b0dc7757558320233d5da32da47307c305632701b22408000b6331620f89a68c980e6168f8614a833904154a56d2783628d72001698288b8f12c058380b0ff7a103792061612c0ce09a512b85a3e18641055295b49e0da3d65cbc084bf0c0c10b81721d360d535885a011da30a4a35c9398820b0004f37ccd4e50103400691690948b10037162077a209a50fe0b23e18503792410552c0cd298492b5b9523a0a007126450a35c84f37d01035bb010005a60a22c168f09e0da124a015548e890061499148f48927c830502f8fd9826d6228d7205c876ec04001a45a44e4dcbf0c1d93c82a728063d4bd0d00a,
  0x12fc3005c874d8354d6216804768c3f0fcce6204362ca20d4990881a634144e62082c000940913cdf755482281821c1722408001a45a5f6121e44b0384082c8f6933fde84040d001698288b05a07109e44082c4b0388f6933fde805c8a818588f837824d21000c10c392f41972e3f5783c5863d3353958d3c4040d001698288b0d03e68c3f691cc138ca08dcf76cc91dcf60a95d120f5654f32f0b72e4be08432028c1334372e08902000330340f9ca2f0430e4618f693905998185830021824d22fccc0020a2f23e104372f8f60a836028f5768332e5cc1f0b60e4f365099584cd4e5634f09b5940022c340f9a32f419065f72b98d0dda211da18841520d340d49e0711f0ed3721ca12109b2041605e25524a35c9398820b000006916921c1732cbc0783e5484334000828872691e051a3634372f434028f40d0372e15c47042030b64183f32cbc064332602001c4133c232898a10c25024c94de2b5309b2041520c9e070a1210a35c9cf905620f1618f55f4e86540989975f4155f99f5d413dd372ce80a0eb72598115979a9954f4e76bcd4094d76d9ae125b19c5c2131c19b5a211da1885bf50dad891340d53721c1605d39880d96d1d15181d008006916921df6630191e43e444b74715d0d0372e0f508842078c94ddd151a2b531cf905620f1618f55f4e8fb00c1d0080021c9a051a335864749f5630bc0645f3adc90f906660457dcae65e6a35db62dd1c47e076b84957434634d00dcb8820586c67173e411081e81e937084c5883c2f40f8f0617066d5863d9048b68847060053d59526d626b62468621054862f8374d0354dc178fc3f4e62082c00094093253757d3a6553d6fd4374546895498ad4c3ec0307402001a45a4870581705c36028bd65c33,
  0x105dad9bdbe131c19b5c351537888005a08b829a30f846979f60258a10ded0e18d341892846326c420302001c25018412dc23264cd4e40022dca6b0d60f8351104422408001680d537054f7020462240800098688f72dc2d0b54800400590435a0872d8bf0045f3ec03000d6740363a8b60fc035ed48004003d168268870da3e2dc565e1bb010008f9684dc4a050045d5bb01000478875a60a104bc150dc3ec03000645a23e2d887691ec550bd1491c07402000b78a95c008666ec04001687a0d71450e3ec036ec04000b6741940f9f66301549850490fb00c00199f67b1680f9d0650b64d0641351f3ec030003e631ec2d86512d1d3ec03001ec7d864199d06303e2d8d4121146ec0400169279260fd113ec030018c0f8647d4b60f88d3ec0300024189ed0e04b6ec04001b86f0300acfb00c003e0fc0ac182240800086228180d53989935879b0125640f5af6d9676cc005a1366b0d705e6a658456b849655c76c5b739828360133a5cb7484f7467b7d0557e5093ad0319812194096653f755480008b6b0627b1f6358099a9ae12596115b16dd9571cd804ce61e8e940800661ac189ec358650243e0d03f0fcd18185882607478317e65f48602630436243868847686214d0354dc8705830476098905d89e8e62e5e7d8488a54b2281821c170940982c004e62022408001a45a400264340fc2201c3f33821284005a60a0908b68d890e2174b038900618f5972f0212fc304d8354d6216804768c3f304cd0d4991080c088070fcce084a16204363602480318fe9447e07104d28205881c424e62082c000940913cdf62e5e476098905d89e8e7d8488a54b2281821c1722408001a45a4160c2174b038900618f5972f021304cd1080c8fe94104d28205881c42,
  0x101df597421284005a1d4350e809189178557de7c7e5097484f19812745ca18d01001d47d06439c5c411e819062048d96c46740c005a064598eb16c4f74e7c745ca7d855398287e5093ad03198121949c088077d65d084a16205a0fc0849e11094a06f0303f02b27d706e6723e5df18d045903d7a05159db33a5b04d835358254e626365b716cee75548355236bcca70d4568c380016822e0a26134731b1169ca398677404f74e7c7d8557d68d7e65f8905d6304389e0a62e0147859755488a54b68c380016822e0a261cc361663f43e6205a33d8a10c401658d54800829a2261cc3f43e6211e164080ccb60016816a0a261cc4dc9e4983f0201b2756926d627384e2f82172dd92f5943c82a3dc2d2d8203d4bd2e4ba0d00a0cc980800708ca2304cd0dcb8628431080c63552094a02ed900020a68898730fd6211e1003e1640a0d4080dcbe3d82a3cdd97284e73d692701b26d622f8213d4e405005305990648b900618f4468fe948205881cd12f4cb05c870016816a0a261cc4dc9e498320fc08040573bc593ccfe0b1544cd03790a00712c1d8a3214180152985415225017a63fa500016816279268263d118436365f62ca27e055088077d5070849b188097dc570942947e07104d28205881cd1624ce0f84635c176b66f6f84c7066d4de2270d458a54b0016822e0a68c38025ed0e00022dac358247d8620243147609486028905d6304389e8e62e5e002286211e7dc57835240c9540e9273a1533c856040593c1000b157851037912c0cd295b5235a89e070a15c5660f565879340d539220a321418014152009806cff7a09d58d2b8581722a06160c00863e0de09348bf33040030430e4bd064351104f37c5b3b8cd4e49b595cb8fd5e0f1618f5634f0d7,
  0x122d8a6b8d47d0d90c8436365f62ca27e055088077d5070849b188097dc5747e046d04a6cde53f82c4042d35c176b66f6f84c7066d094266884772e3f6863c5783c2848458403058054dc2f4a615054898f0618fd983d4222f821624ce2f4cb5a4003353958d3c6dd4270d458a54b40dea9069582838064823056373d692701b001a422c982683f00c324960d48d6a5503a2781c49ce855e1428d6f54cf24b033158104ade3164f013cdf16cee0008b4a0a04042d729d000ce60a0eb6c4d8094d7145e977cf80acfd640e9720ba08196114b92e9959a434029ac124b70b4372f9b1898f60a9380d4d548daf328f376535885ca139a011dcd901a38f569001994fdc3514332d8006908b261ce0fcf44d96100dca74003398283adb13602535c517a5df3e02b3f5902e8202e4ba0d00a2dc2d0dcbe3d82a3cdd97284e3d4e473d69305632701b26c5f8fe948205881cd10ccb60f85b3a5c865845656696b0496c45a736405803c355236bcca57e3c4d621265646804768c385a40058d3c6653f70d45001a422e0a0e02448e0c2801c548e828d6c4985f27c1f13cdf16cee2f4cb8205881cd10f85b3a5c865845656696b0496c45a6653f736405803c57e3c58d3c355236bcca4d62170d45265646804768c385a400001a422e0a26c5f66640184c00863d118bf588172063fa5000168bc8249e4989b17e0a479528985d6303e8968d7d05c195057a853398287b5ba3adb13602535c517a5df2dd8e3e02b3f45b755488a54b0016822e0a260d4730e80f85b6ccd60956616cd96c4ea0a0e717065421f6155f5a35f997e241758c10e278298b8051e1658917825281d55222952da30e0005a08b82898351cc3a03e3f45b6ccd60956616cd96c4ea0a0e71706527022,
  0x15883c1081e5863d57d3a0016821c1426a3e2f1a3078562d80e8fd983d4222f82173e41304cd0dcb85883c1081e5863d68847685642f40f260629048b57d3a2181822c2926c270016869136050190e03a27c2d0600505c534002c3fde56c84a6d6044782935c176b66f6f84c7066d68847685640548026003906954860840dea26c1f8283870d456dd42001686913622c290b4a1091295b5235a8005a08b4049f0b6154a02d8f061284848fc8a0008b9010105c5341df415462025f997c2528d8c10d8b0a5f715d898011c0c62952dad9bdbe131c19b5c35140022d2068cd64782926c2001c62024250a44133c23289ad9bdbe131c19b5c35140022da3359f662c290f565879675c5340d4a007139220a3214005a136278190ea8d8905d7d03289e0a62e0147831476036c84a6d5e64002c3fc10355236bcca4d6216804727c1f68d6505c815a40016cee6dd4270d458a54b40dea486089069582838001a422c9b07c0505489064768f0618fe164a8334b419554f3160104a5e215cef0016816a400589e3fc1083122091520e8a007157850a35bc005a09e5512d0660c488245483a2801c55e1428d6f554f34b033160104a5e215cef3f82c405e66d04a6ce034703147e0a8985d8968d7d032355236bcca4ae164d48627c838f8610500f68c198f5972f02162ccf2fccc0d4b71000c0fc03305632701b5a40016cee6dd4270d458a54b10cd340dea486089069582838001a422c982680319ce7171d39f065421f6155f997d8c10d8917825280fc0acf977de8145676cce96c0d6094d90c9d5520005a08b629ae351f40c85e094a0620433f02b6365f3e5df7e0557a0537dd087ad051905c398283a5c865845656696b0497b5ba6c5b73adb16653f7554800168,
  0x111da388936078005a1a421d1e829f60f9cc3f412691cc164ca08d89048cd688252815c008fc0acb6140f945499591a011da3889270709f5c1640f56787d36079954f5d1518c94de2b531f72ba25524005a1a421d1e8298c0f81508020635520fc2447d0c82c22404404b419554d849c1c8f48927c830501e12cdd6cd402181822c2900168691360780e2dc020dcb8574341081673d692701b26d623d4e42f82130599900618fe94820582f4cb0ccb681cd1325378ad4c2648082c228f48927c830501e2181822c2900168691360fc2422a3e1841604641a55037a8005a08727a3c82c2233c400318a10c4334d8904a0a08025280fc0acf9455f72ba25524860608b0a5270709f20c14078005a1a44d98c0f91e0802448e0f2801c6e03028d6c6f61100168279270705968c7c735a458e413282373834335a2570022d8203d4bd2e4ba0d00a0dcb80cc981080c08007104cf08ca262843624122ed90094a0325378ad4c264800501e7dcae895492181822c2900168691366303e8291e3f42010d890498b33c40030432e02528036148fc0acf9638b6105ed089f72b98d5491f0ed555460ba552d85e4003c3f32cbc078a12123f22816014190e09b09e255244b374860608b0a4005a1a44d814078e73a82835c513a5cb7a5047484f1881239c5c7567d19d091949c7e055088077d65d084a17454600168690877d824624122f434028f4158332e4005a08726a3e2dc361484b190520fccb00168690878f8bd5518c7b0b6104413ace735c517a5df3e02b3f5e10016869087060a00f98c7d9ed0880e2dc020dcb857434108163d4222f82173d69305632701b265646804768c1e325378ad4c00168690870509a8f8bc078562d80e3d4222f82173e41304cd0dcb8,
  0x17dc57626004703147e046d04a6cde572d673f82c2f40f2601b4045326c81335396dd428a54b40dea48608906950009c22c146b0d682c1703c263042e09007104cf08ca2628436365f7e0557d5070849b000cc2f1ca621f618c08040fe00e41a560a0211f07c9f5c1640f41721d6787c5b3b9b7508005a08b4dc03115959a597721ac124e816db11683f0205b3b9994fdaf89535878d56c9270709f5c1640f56787dcd5a09a06c990589d599a4008005a08b4de0a0205881c1682c038241e3fc109048b060050548016cee6dd4205c8749c1c27d705903d59e1f47c1f0016822d3726416a3624175f40ca278298b8062952daf894d56c9640f56787c005a08b4dd1f07c618f4468fe940005a0589e49a408241e975f40c98810d8b33c4003043334c0084bf6623e1858d54a3da4c3f345af894d56c8bd5860b00cff0424122c18014152001721c9f5c1640f56787c5b3b9b7508005a08b4dc9947a070584a6ce036d5e6470314002c4860840dea001b63f91e82c0300c9b07c8a0608700899591a011da388936078005a1a40080247d0c82c12404404b419554d812cdd6cd4049c1c27d705903d59e1f4d81e0016869087008119069540dea05c8727d705903d59e1f001684dc8782c120123fa5015226081623c00a073443e049360784b374005a1a421d1e828020498d548005a1a421d1e8283e0480e2dc020dcb8574341081673d692701b26d623d4e42f82130599900618fe94820582f4cb0ccb681cd1265646804768e224d81e325378ad4c001686908782a3c0fc02425f815466121f50f86512cb7638f80acfd049cd5a09a0bc15080d56c9ed9d1bc0c1b9909640f56787d36079d1519f72ba25524005a1a421d1e8298c0f812049881642528099591a0,
  0x112cdd2181822c03001682f2064dc0426c6204c2001ded78425280fc0acf9024232898a10d8d020332d989338d96dce972196115999ad954f4860608b00c005a0bc0fdb135809658f60a8c0084f3764bf589ca1389a6b9cf630f52f434028372682401cb763821278c94ddcd901600f15f4e8860608b00d638f9a4008005a0bc0c8223e409785ec1e8fc0ac644c8f94d1f997ce76bde96e13448cd4095af9c1c0131bf50c860608b00dc39b9a4008005a0d83598d022074780882058624ce2f4cb81cd10f81e82c0f35c176b6244d0354dc03275664e623690020016822c03334c008442040bf5889a06c990218a025f715e2952c002708b6b0d62f188478080e442030351104107dcb59cbd5849806c9b0789d598cd4e4d705dad891340d53988da40093700c005a08b0f81e059010b5295b49e0e818016416641722a06160c00863e0de09348bf33015219340d53700d3988da400a0b03c005a08b2f04107c21304cd2f5971080c8f061104d28fe948205881c164042d4a56d2783a9048b060052fd6205c81054864d0354dc034e6236900282c0f0016822c3e26c1e0cd2b8592d7923e185020b23da4cff7a0009012840207059077d055188097e65f094a3630437dc578a54b0008b6b0d64798a6200941df415462025f997c2528d8c10d8b040bf5889a06c99021f715d898011c0c51f811b4129b3794fe0b1010b49e0e8180141703d21821037a84334c9d599b750a2952c15218d705dad891340d53988da40093700c005a08b82c0f26c620242001c250b8c0084bd32c3e0304133c23288cd4e40022dac358427d8be62c1033c400b98a10cc00998d28c2402463021cb59cbd584cd4e40022dac359887d899020cf1002e6284330026634a30900918c08,
  0x16fd4370e6e736405803c57d3a2181822c0358e3e69002265610fccb2f00100168828d903a7d7e0557505e7d65d7dcae620596355247d0c404404b419554d8094a082c2249c1c3f02b27d703e5df355b85903d7a0513a5b059db36cd408954912cdd68e6d7004c6fd4370e6e736405803c57d3a2181822c0358e3e69002265610fccb8f5972f0010016835c04280fc0ac24178f977ce96c1d59f5e8190d6095f8154d903df59758810df72b98d5491f431011012d79102044d56c89f5c1640f60b0481721d6787d3600641664c0084bf3318b33c40030430383f011b350225524860608b00c005a0bc00401365b735c176c0496b6244d0354e6236be707004c6fd432181822c0370e6e69002001682f136004522d80e26d628fd982f821304cd0dcb82181822c03001682f0430398e2d84b3e02b1905c3f4a0398280905e3a5cb7484f7567d7e0557d65d745467b5ba3547e3adb16553d7dcae635528954947d0c404404b419554d849c1c12cdd27d705903d59e1f82c124d8354d6246b0496c5b76be707004c6fd4370e6e4e623690026cd402181822c03001680f8d96240f5b49e0e92805818015015801722a0b8223e185200c6416663da4d1d818c008606024bf33040030430051f5d13787c15219f71fd660f53448de96e1656c98d020d4095b350225525af9c1c0131bf50c860608b00dc39b9a40083f010005a0bc358d8004522d80126d628fd982f821304cd0dcb82181822c03001682f16410c010c5218211d8020a1618810e093498b33c006311e818410240935c176c0496b6244d0354dc0481cd14e6236be707004c6fd432181822c0370e6e69002001682f03f01021305992fd62900612681b8f48926480050048fe948205882c122756669002,
  0x1104098205857d3a4a41d4056082c0f6cd4047d74634147dc7f6be707004c6fd438954915cec0fc105a00169000274057a4023640470c0e000877520604c1505c81900612681b8f5972656128c0327405001288f8bd0498c739ae3d59526d6257d3a3253769000000870d8b62fc11658f60a8c0084f3764bf589ca1389a6b9cf630f52f4b763834028f80ac37268fd28024068232898a10d89338bd32c332d8c94ddcd901600f15f4e98d051f71fdaf9c1c0131bf50da400168005e9008d9011c3039630200021dd40fc10658f60a8c0084f3764bf589ca1389a6b9cf630f52f4b763834028f80ac37268fd28024068bd32c332d8232883e0318a10c4102589802078191c0c5218204334cc94ddcd901600f15f4e91f5d18d051f71fdaf9c1c0131bf50e25525a400168005e9008d9011c3039630200021dd482c0f9c9b8008007a4020c1bd008006e0029b9a40000070c0e8f9a40000058c08599a400000274056d16800400364045c9680040028c0391168004006f4020016800400690000c51f5d11d801f71fd8810de96e18d020d4094d96ddb0125ad8918b33d340d44003137049218204334e0a014d70103f32cbc005af9c1c013225525bf50c860608b00dc39b93988da4008005a0011620705a09a51295b63e1849e0ea4122d01580180151f5d13787c15219f71fd660f53448de96e1656c98d020d4094d9039b350225525af9c1c0131bf50c860608b00dc39ba3d65c172049a06c99584bc0049d599a4008d7010005a20a0144d19c9d1944b090072dd8e0849e08ca23e02b628437dcae3f4596355247d0c404404b419554d849c1c27d705903d59e1f4d8354d6246b0496240f7b5ba6c5b74e6236cd406553d745468954912cdd6be7068e6d7004c,
  0x1906954860840dea754065a0018a4086dc044040a4a4020020b0080d3042e33403000400940d06c9b5889959cbe085ca098cd00cbd0009d01400300250340b4a4020023f02ce84983f54e1227d6d13c025a001001290081a0942e08ca21040962843634147dc57626004703147e046d04a6cde53f82c4860840de4828584b03381c164ae168269490599300212fd98754065a001334038a4086dc044040a2f4000023f4a00b15d89801f60511c0c58c0251f811b4129b3796077a0fe0b04003121821037a84334e0a0003f32e29021d501968005b701101028002f40004a3fa51295b6081609e0da0710a3d65c172049a06c995848a001680049d014002f60a0000d5a00122800001010294b22800002290214822800001d50194222800001b70113922800000cd00cdf228000004f0081821c000008a0005881c1682694904158f8124a41d4056082cd305c811080c2681b0fccb265612f021304062fc11104cf2dd8e6284347d743e02b6265d0dc9a634a33f4a07d0550900b7e67d750007dc7f6be707004c895496fd436cd4015cec28c035a00127405364047a40270c0e000870002a3d4bd3cdd90d00a7284e0ccb673da50f80c3302e3dd9610ccd736405803c57d3a0dc9a104cf628436265d7d0557dc7f634a30900b7e67d750006be707004c6fd435a00170c0e7a4023640458c0800087304060682326425018340e442030cd695cb59c41151ce6b89806cbd0489b2063f228160564005a0604c3f04129075015820b03d1f5d18d050573b1b3502255255f4e9f71fdaf9c1c0131bf50d68005a40009d014a300de9008d9011c30380021dd40001a08c99094060d00a335a572d670ccb9739ae2601b2d81126d622f8212f412304cd0dcb81080c8fe94,
  0x4436340a6240062c0100000284200000062400979f60040062c0101c2502423000000800006968005d50182502423000007d801264340000008c000e4cd00cbd0003f00842011cb014000d00059c980140072c0506c9d0149b0200026005588be0200026c08084bd000c1020002f80834042010006340a334420100030408030410103f00800108040211f81e081618933a073460b008000fc022898a10c220698d051f715e2902168005d501825024006211e0200d1040400025024378fc0b2f40082c02000410100d0901a08ca21040962843634147dc57626004703147e046d04a6cde581c163f82c
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkW (cnf V0 E0 2 79) ((List.range 665).map (fun i => i + 1)) 10 cert = true := by
  decide +kernel

theorem edge_ok : (2, 79) ∈ E0 ∨ (79, 2) ∈ E0 := by decide

end PEqualNP.Outside.L_lib_28036

open PEqualNP.Outside.L_lib_28036

theorem PEqualNP.Outside.L_lib_28036 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 13), (0, 36), (0, 50), (1, 23), (1, 62), (1, 79), (2, 11), (2, 52), (2, 79), (3, 25), (3, 26), (3, 51), (3, 95), (4, 17), (4, 30), (4, 54), (4, 92), (5, 8), (5, 16), (5, 41), (5, 65), (6, 62), (6, 79), (7, 27), (7, 36), (7, 50), (7, 94), (8, 10), (8, 30), (8, 40), (9, 37), (9, 64), (9, 68), (9, 84), (10, 31), (10, 65), (10, 86), (11, 28), (11, 43), (11, 89), (12, 22), (12, 44), (12, 56), (13, 19), (13, 79), (14, 22), (14, 42), (14, 56), (15, 21), (15, 55), (15, 61), (15, 70), (16, 38), (16, 81), (16, 83), (17, 22), (17, 44), (18, 45), (18, 53), (18, 64), (18, 84), (19, 28), (19, 36), (19, 43), (20, 78), (20, 79), (20, 90), (21, 23), (21, 62), (21, 80), (22, 33), (22, 58), (22, 67), (22, 72), (22, 74), (22, 77), (22, 91), (22, 92), (23, 54), (23, 70), (24, 32), (24, 82), (24, 89), (24, 90), (25, 31), (25, 69), (25, 76), (26, 48), (26, 49), (26, 59), (27, 75), (27, 80), (27, 87), (28, 60), (28, 88), (29, 32), (29, 45), (29, 84), (29, 93), (30, 41), (30, 57), (31, 40), (31, 95), (32, 34), (32, 52), (33, 57), (33, 76), (34, 68), (34, 82), (34, 84), (35, 38), (35, 59), (35, 71), (35, 81), (36, 88), (37, 54), (37, 63), (37, 70), (38, 67), (38, 77), (39, 78), (39, 79), (39, 94), (40, 57), (40, 76), (41, 54), (41, 81), (42, 49), (42, 72), (42, 86), (43, 79), (44, 48), (44, 79), (45, 79), (46, 55), (46, 61), (46, 79), (47, 65), (47, 72), (47, 86), (47, 91), (48, 56), (48, 73), (49, 56), (49, 95), (50, 62), (50, 80), (51, 59), (51, 69), (51, 71), (52, 89), (52, 93), (53, 55), (53, 79), (54, 73), (55, 64), (57, 92), (58, 69), (58, 76), (59, 73), (60, 78), (60, 89), (60, 90), (61, 80), (61, 87), (63, 68), (63, 79), (64, 70), (65, 83), (66, 68), (66, 79), (66, 82), (67, 71), (69, 74), (71, 74), (73, 81), (75, 79), (75, 94), (77, 83), (78, 88), (79, 85), (79, 87), (79, 93), (82, 85), (83, 91), (85, 90), (86, 95), (88, 94)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact main E0 V0 2 79 edge_ok _ 10 cert cert_ok
