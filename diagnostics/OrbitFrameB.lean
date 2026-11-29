import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9806.CoreEmbedding
set_option maxRecDepth 65536
abbrev Atom := Fin 23
abbrev Code := Fin 32
def bitsLe (a b : Nat) := (a &&& b) == a
def bits (i : Atom) : Nat := (![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] : Fin 23 → Nat) i
def fixed : Fin 4 → Atom := ![3,7,18,21]
def target : Fin 4 → Code := ![1,2,27,23]
def consistent (i j : Atom) (a b : Code) : Prop :=
  (i = j → a = b) ∧ (i ≠ j → a ≠ b) ∧
  (bitsLe (bits i) (bits j) = true → bitsLe a.val b.val = true) ∧
  (bitsLe (bits j) (bits i) = true → bitsLe b.val a.val = true)
instance (i j : Atom) (a b : Code) : Decidable (consistent i j a b) := by
  unfold consistent
  infer_instance

def unit : Fin 5 → Code := ![1,2,4,8,16]
def negUnit : Fin 5 → Code := ![30,29,27,23,15]
def within (up : Bool) (a b : Code) := if up then bitsLe a.val b.val else bitsLe b.val a.val
def block (up : Bool) (a : Code) : Finset Code := Finset.univ.filter fun b => within up a b
private theorem highBand : ∀ x : Code, 9 ≤ (block true x).card → x ≠ 0 → ∃ i, x = unit i := by decide +kernel
private theorem lowBand : ∀ x : Code, 9 ≤ (block false x).card → x ≠ 31 → ∃ i, x = negUnit i := by decide +kernel
private theorem belowZero : ∀ a : Code, bitsLe a.val 0 = true → a = 0 := by decide +kernel
private theorem aboveFull : ∀ a : Code, bitsLe 31 a.val = true → a = 31 := by decide +kernel
def witnesses : Fin 4 → Fin 9 → Atom := ![![3,4,5,6,16,17,18,19,20],![7,8,10,11,13,14,15,17,18],![0,1,3,4,7,8,12,13,16],![0,2,3,5,7,9,10,14,17]]
def upper (h : Fin 4) := h.val < 2
instance (h : Fin 4) : Decidable (upper h) := by unfold upper; infer_instance
private theorem witnessOrder : ∀ h j, (if upper h then
    bitsLe (bits (fixed h)) (bits (witnesses h j)) else bitsLe (bits (witnesses h j)) (bits (fixed h))) = true := by decide +kernel
private theorem witnessDistinct : ∀ h a b, a ≠ b → witnesses h a ≠ witnesses h b := by decide +kernel
def switchBit (i : Fin 4) (a : Code) : Code :=
  if a.val.testBit i.val = a.val.testBit (i.val+1) then a else
    ⟨(a.val ^^^ (3 <<< i.val))%32, Nat.mod_lt _ (by decide)⟩
private theorem swapTwice : ∀ i a, switchBit i (switchBit i a) = a := by decide +kernel
private theorem swapOrder (i : Fin 4) : ∀ a b : Code,
    bitsLe a.val b.val = true → bitsLe (switchBit i a).val (switchBit i b).val = true := by
  fin_cases i <;> decide +kernel
def rearrange : List (Fin 4) → Code → Code
  | [], x => x
  | i :: is, x => rearrange is (switchBit i x)
private theorem reInj (w : List (Fin 4)) : Function.Injective (rearrange w) := by
  induction w with
  | nil => intro a b e; exact e
  | cons i is ih =>
    intro a b e
    have h := congrArg (switchBit i) (ih e)
    simpa only [swapTwice] using h
private theorem reOrder (w : List (Fin 4)) (a b : Code) (ab : bitsLe a.val b.val = true) :
    bitsLe (rearrange w a).val (rearrange w b).val = true := by
  induction w generalizing a b with
  | nil => exact ab
  | cons i is ih => exact ih _ _ (swapOrder i a b ab)
def script (a b c d : Fin 5) : List (Fin 4) :=
  ([[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[3],[],[],[2],[],[2,3],[],[],[3,2],
[3,2,3],[],[],[],[],[],[],[],[],[],[1],[1,3],
[],[],[],[],[],[],[1,2],[],[],[1,2,3],[],[1,3,2],
[],[1,3,2,3],[],[],[],[],[],[],[],[],[2,1],[],
[2,1,3],[],[2,1,2],[],[],[2,1,2,3],[],[],[],[],[],[],
[2,1,3,2],[2,1,3,2,3],[],[],[],[],[],[],[],[],[],[3,2,1],
[3,2,1,3],[],[],[3,2,1,2],[],[3,2,1,2,3],[],[],[3,2,1,3,2],[3,2,1,3,2,3],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[0],[0,3],[],[],[0,2],[],
[0,2,3],[],[],[0,3,2],[0,3,2,3],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[0,1],[0,1,3],
[],[],[],[],[],[],[],[],[],[],[0,1,2],[],
[],[],[0,1,2,3],[0,1,3,2],[],[],[0,1,3,2,3],[],[],[],[0,2,1],[],
[0,2,1,3],[],[],[],[],[],[0,2,1,2],[],[],[],[0,2,1,2,3],[],
[],[],[],[],[0,2,1,3,2],[],[0,2,1,3,2,3],[],[],[],[],[0,3,2,1],
[0,3,2,1,3],[],[],[],[],[],[],[0,3,2,1,2],[],[],[0,3,2,1,2,3],[],
[0,3,2,1,3,2],[],[0,3,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[1,0],[1,0,3],[],[],[],[],
[],[],[1,0,2],[],[],[1,0,2,3],[],[1,0,3,2],[],[1,0,3,2,3],[],[],
[],[],[1,0,1],[1,0,1,3],[],[],[],[],[],[],[],[],
[],[],[1,0,1,2],[],[],[],[1,0,1,2,3],[1,0,1,3,2],[],[],[1,0,1,3,2,3],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[1,0,2,1],[],[],[1,0,2,1,3],[1,0,2,1,2],[],[],[],[1,0,2,1,2,3],[],
[],[],[],[],[],[],[],[],[],[1,0,2,1,3,2],[1,0,2,1,3,2,3],[],
[],[],[],[1,0,3,2,1],[],[1,0,3,2,1,3],[],[1,0,3,2,1,2],[],[],[1,0,3,2,1,2,3],[],
[],[],[],[],[],[1,0,3,2,1,3,2],[1,0,3,2,1,3,2,3],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[2,1,0],[],
[2,1,0,3],[],[2,1,0,2],[],[],[2,1,0,2,3],[],[],[],[],[],[],
[2,1,0,3,2],[2,1,0,3,2,3],[],[],[],[],[2,1,0,1],[],[2,1,0,1,3],[],[],[],
[],[],[2,1,0,1,2],[],[],[],[2,1,0,1,2,3],[],[],[],[],[],
[2,1,0,1,3,2],[],[2,1,0,1,3,2,3],[],[],[],[2,1,0,2,1],[],[],[2,1,0,2,1,3],[2,1,0,2,1,2],[],
[],[],[2,1,0,2,1,2,3],[],[],[],[],[],[],[],[],[],
[],[2,1,0,2,1,3,2],[2,1,0,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[2,1,0,3,2,1],[2,1,0,3,2,1,3],[],[],
[2,1,0,3,2,1,2],[],[2,1,0,3,2,1,2,3],[],[],[2,1,0,3,2,1,3,2],[2,1,0,3,2,1,3,2,3],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[3,2,1,0],[3,2,1,0,3],[],[],[3,2,1,0,2],[],[3,2,1,0,2,3],[],[],
[3,2,1,0,3,2],[3,2,1,0,3,2,3],[],[],[],[],[],[],[],[],[],[3,2,1,0,1],
[3,2,1,0,1,3],[],[],[],[],[],[],[3,2,1,0,1,2],[],[],[3,2,1,0,1,2,3],[],
[3,2,1,0,1,3,2],[],[3,2,1,0,1,3,2,3],[],[],[],[],[],[],[],[],[3,2,1,0,2,1],
[],[3,2,1,0,2,1,3],[],[3,2,1,0,2,1,2],[],[],[3,2,1,0,2,1,2,3],[],[],[],[],[],
[],[3,2,1,0,2,1,3,2],[3,2,1,0,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[3,2,1,0,3,2,1],[3,2,1,0,3,2,1,3],[],[],[3,2,1,0,3,2,1,2],[],[3,2,1,0,3,2,1,2,3],[],[],[3,2,1,0,3,2,1,3,2],[3,2,1,0,3,2,1,3,2,3],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[]] : List (List (Fin 4))).getD (125*a.val+25*b.val+5*c.val+d.val) []
def does (a b c d : Fin 5) : Prop :=
  let w := script a b c d
  rearrange w (unit a)=1 ∧ rearrange w (unit b)=2 ∧ rearrange w (negUnit c)=27 ∧ rearrange w (negUnit d)=23
instance (a b c d : Fin 5) : Decidable (does a b c d) := by unfold does; infer_instance
def usable (a b c d : Fin 5) : Prop := unit a ≠ unit b ∧ negUnit c ≠ negUnit d ∧
    bitsLe (unit a).val (negUnit c).val = true ∧ bitsLe (unit a).val (negUnit d).val = true ∧
    bitsLe (unit b).val (negUnit c).val = true ∧ bitsLe (unit b).val (negUnit d).val = true
instance (a b c d : Fin 5) : Decidable (usable a b c d) := by unfold usable; infer_instance
set_option maxHeartbeats 1200000 in
private theorem tab0 : ∀ b c d, usable 0 b c d → does 0 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab1 : ∀ b c d, usable 1 b c d → does 1 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab2 : ∀ b c d, usable 2 b c d → does 2 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab3 : ∀ b c d, usable 3 b c d → does 3 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab4 : ∀ b c d, usable 4 b c d → does 4 b c d := by decide +kernel
private theorem table (a : Fin 5) : ∀ b c d, usable a b c d → does a b c d := by
  fin_cases a <;> first | exact tab0 | exact tab1 | exact tab2 | exact tab3 | exact tab4

theorem normalize (F : Atom → Code) (law : ∀ i j, consistent i j (F i) (F j)) :
    ∃ G : Atom → Code, (∀ i j, consistent i j (G i) (G j)) ∧ ∀ h, G (fixed h)=target h := by
  have nz (i : Atom) (ne : i ≠ 0) (u : bitsLe (bits 0) (bits i) = true) : F i ≠ 0 := by
    intro z
    have h := (law 0 i).2.2.1 u
    rw [z] at h
    exact (law i 0).2.1 ne (z.trans (belowZero _ h).symm)
  have nf (i : Atom) (ne : i ≠ 22) (u : bitsLe (bits i) (bits 22) = true) : F i ≠ 31 := by
    intro z
    have h := (law i 22).2.2.1 u
    rw [z] at h
    exact (law i 22).2.1 ne (z.trans (aboveFull _ h).symm)
  have big (t : Fin 4) : 9 ≤ (block (decide (upper t)) (F (fixed t))).card := by
    let w (i : Fin 9) : ↥(block (decide (upper t)) (F (fixed t))) := ⟨F (witnesses t i),by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      have h := witnessOrder t i
      by_cases up : upper t
      · simpa [within,up] using ((law (fixed t) (witnesses t i)).2.2.1 (by simpa [up] using h))
      · simpa [within,up] using ((law (witnesses t i) (fixed t)).2.2.1 (by simpa [up] using h))⟩
    have inj : Function.Injective w := by
      intro a b e
      by_contra n
      exact (law _ _).2.1 (witnessDistinct t a b n) (congrArg Subtype.val e)
    simpa using Fintype.card_le_of_injective w inj
  obtain ⟨a,ha⟩ := highBand (F 3) (big 0) (nz 3 (by decide) (by decide))
  obtain ⟨b,hb⟩ := highBand (F 7) (big 1) (nz 7 (by decide) (by decide))
  obtain ⟨c,hc⟩ := lowBand (F 18) (big 2) (nf 18 (by decide) (by decide))
  obtain ⟨d,hd⟩ := lowBand (F 21) (big 3) (nf 21 (by decide) (by decide))
  have avail : usable a b c d := by
    unfold usable
    rw [←ha,←hb,←hc,←hd]
    exact ⟨(law 3 7).2.1 (by decide),(law 18 21).2.1 (by decide),(law 3 18).2.2.1 (by decide),
      (law 3 21).2.2.1 (by decide),(law 7 18).2.2.1 (by decide),(law 7 21).2.2.1 (by decide)⟩
  have done := table a b c d avail
  let w := script a b c d
  refine ⟨fun i => rearrange w (F i),?_,?_⟩
  · intro i j
    obtain ⟨eq,ne,up,down⟩ := law i j
    exact ⟨fun h => congrArg _ (eq h),fun h k => ne h (reInj w k),fun h => reOrder w _ _ (up h),fun h => reOrder w _ _ (down h)⟩
  · intro h
    obtain ⟨wa,wb,wc,wd⟩ := done
    fin_cases h
    · change rearrange w (F 3) = 1
      rwa [ha]
    · change rearrange w (F 7) = 2
      rwa [hb]
    · change rearrange w (F 18) = 27
      rwa [hc]
    · change rearrange w (F 21) = 23
      rwa [hd]

end PEqualNP.Outside.L_meta_9806.CoreEmbedding
