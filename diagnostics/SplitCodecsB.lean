import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755_codec
def lclass (j : Fin 8) (x : Fin 32) : Fin 8 :=
  let data : Array (Array (Fin 8)) := #[
    #[0, 0, 2, 2, 3, 7, 7, 7, 1, 7, 2, 7, 5, 7, 7, 7, 4, 4, 6, 6, 4, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    #[0, 0, 2, 2, 0, 7, 7, 7, 3, 7, 4, 7, 3, 7, 7, 7, 1, 1, 6, 6, 7, 7, 7, 7, 5, 7, 6, 7, 7, 7, 7, 7],
    #[0, 0, 3, 7, 0, 7, 3, 7, 2, 2, 4, 7, 7, 7, 7, 7, 1, 1, 5, 7, 7, 7, 7, 7, 6, 6, 6, 7, 7, 7, 7, 7],
    #[0, 0, 1, 7, 3, 7, 4, 7, 2, 2, 2, 7, 7, 7, 7, 7, 5, 5, 7, 7, 5, 7, 7, 7, 6, 6, 7, 7, 7, 7, 7, 7],
    #[0, 0, 0, 7, 1, 1, 7, 7, 3, 7, 3, 7, 4, 7, 7, 7, 2, 2, 7, 7, 6, 6, 7, 7, 5, 7, 7, 7, 6, 7, 7, 7],
    #[0, 0, 1, 7, 4, 4, 7, 7, 3, 7, 5, 7, 4, 7, 7, 7, 2, 2, 2, 7, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    #[0, 0, 1, 7, 3, 7, 4, 7, 5, 5, 7, 7, 5, 7, 7, 7, 2, 2, 2, 7, 7, 7, 7, 7, 6, 6, 7, 7, 7, 7, 7, 7],
    #[0, 0, 2, 7, 0, 7, 2, 7, 1, 1, 5, 7, 7, 7, 7, 7, 3, 3, 4, 7, 7, 7, 7, 7, 6, 6, 6, 7, 7, 7, 7, 7]]
  (data[j.val]!)[x.val]!

def rclass (j : Fin 8) (x : Fin 32) : Fin 8 :=
  let data : Array (Array (Fin 8)) := #[
    #[0, 0, 2, 7, 0, 7, 2, 7, 4, 4, 5, 7, 7, 7, 7, 7, 1, 1, 3, 7, 7, 7, 7, 7, 6, 6, 6, 7, 7, 7, 7, 7],
    #[0, 0, 1, 7, 3, 7, 5, 7, 4, 4, 7, 7, 4, 7, 7, 7, 2, 2, 2, 7, 7, 7, 7, 7, 6, 6, 7, 7, 7, 7, 7, 7],
    #[0, 0, 1, 7, 4, 4, 7, 7, 3, 7, 5, 7, 4, 7, 7, 7, 2, 2, 2, 7, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
    #[0, 0, 0, 7, 4, 4, 7, 7, 2, 7, 2, 7, 5, 7, 7, 7, 1, 1, 7, 7, 6, 6, 7, 7, 3, 7, 7, 7, 6, 7, 7, 7],
    #[0, 0, 3, 7, 1, 7, 5, 7, 4, 4, 4, 7, 7, 7, 7, 7, 2, 2, 7, 7, 2, 7, 7, 7, 6, 6, 7, 7, 7, 7, 7, 7],
    #[0, 0, 2, 7, 0, 7, 2, 7, 4, 4, 5, 7, 7, 7, 7, 7, 1, 1, 3, 7, 7, 7, 7, 7, 6, 6, 6, 7, 7, 7, 7, 7],
    #[0, 0, 4, 4, 0, 7, 7, 7, 2, 7, 5, 7, 2, 7, 7, 7, 1, 1, 6, 6, 7, 7, 7, 7, 3, 7, 6, 7, 7, 7, 7, 7],
    #[0, 0, 5, 5, 1, 7, 7, 7, 3, 7, 5, 7, 4, 7, 7, 7, 2, 2, 6, 6, 2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]]
  (data[j.val]!)[x.val]!

def rows (j : Fin 8) (x : Fin 8) : Nat :=
  let data : Array (Array (Nat)) := #[
    #[128, 240, 252, 202, 238, 250, 254, 255],
    #[128, 248, 230, 212, 246, 252, 254, 255],
    #[128, 248, 230, 212, 246, 252, 254, 255],
    #[128, 240, 252, 202, 250, 238, 254, 255],
    #[128, 248, 230, 212, 252, 246, 254, 255],
    #[128, 240, 252, 202, 238, 250, 254, 255],
    #[128, 240, 252, 202, 250, 238, 254, 255],
    #[128, 248, 228, 214, 246, 252, 254, 255]]
  (data[j.val]!)[x.val]!

def location (j : Fin 8) (x : Fin 10) : Nat :=
  let data : Array (Array (Nat)) := #[
    #[0, 5, 6, 1, 2, 3, 7, 4, 8, 9],
    #[0, 5, 6, 1, 2, 3, 7, 8, 9, 4],
    #[0, 5, 6, 7, 1, 2, 8, 3, 4, 9],
    #[0, 5, 6, 7, 1, 2, 8, 9, 3, 4],
    #[5, 0, 1, 2, 6, 7, 3, 4, 8, 9],
    #[5, 0, 1, 2, 6, 7, 3, 8, 9, 4],
    #[5, 0, 1, 6, 7, 8, 2, 3, 4, 9],
    #[5, 0, 1, 6, 7, 8, 2, 9, 3, 4]]
  (data[j.val]!)[x.val]!


def matrix (s i j : Fin 8) := (rows s i).testBit j.val
def joined (s : Fin 8) (x y : Fin 32) (v : Fin 10) : Bool :=
  let p := location s v
  if p < 5 then x.val.testBit p else y.val.testBit (p-5)
def graph (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) ||
  (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) ||
  (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) ||
  (x 6 && x 9) || (x 7 && x 9)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem cube (s:Fin 8) : ∀ x y:Fin 32, graph (joined s x y) = matrix s (lclass s x) (rclass s y) := by
  fin_cases s <;> decide +kernel

theorem represented (s:Fin 8) : (∀ i:Fin 8, ∃ x:Fin 32, lclass s x=i) ∧
    (∀ i:Fin 8, ∃ x:Fin 32, rclass s x=i) := by
  fin_cases s <;> decide +kernel

theorem separated (s:Fin 8) :
    (∀ i j:Fin 8, (∀ b:Fin 8, matrix s i b=matrix s j b) → i=j) ∧
    (∀ i j:Fin 8, (∀ b:Fin 8, matrix s b i=matrix s b j) → i=j) := by
  fin_cases s <;> decide +kernel

theorem relabel {X : Type} (a b : X → Fin 8) (ha : Function.Surjective a)
    (cong : ∀ x y, b x=b y → a x=a y) :
    ∃ e : Equiv.Perm (Fin 8), ∀ x, e (a x)=b x := by
  classical
  let rep (i:Fin 8) := Classical.choose (ha i)
  have rep_id (i:Fin 8) : a (rep i)=i := Classical.choose_spec (ha i)
  let f (i:Fin 8) := b (rep i)
  have inj : Function.Injective f := by
    intro i j eq
    simpa only [rep_id] using cong (rep i) (rep j) eq
  have sur : Function.Surjective f := Finite.surjective_of_injective inj
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,?_⟩
  intro x
  obtain ⟨i,hi⟩ := sur (b x)
  have eq := cong (rep i) x hi
  rw [rep_id] at eq
  change f (a x)=b x
  rw [←eq]; exact hi

/-- Two arbitrary three-bit local encoders can compute the posted graph only by permuting
the eight actual residual classes on both five-variable shores. -/
theorem mandatory_encodings (s:Fin 8) (L R:Fin 32→Fin 8) (dec:Fin 8→Fin 8→Bool)
    (h:∀ x y,dec (L x) (R y)=graph (joined s x y)) :
    ∃ e f : Equiv.Perm (Fin 8), (∀x,e (lclass s x)=L x) ∧
      (∀y,f (rclass s y)=R y) ∧ (∀i j,dec (e i) (f j)=matrix s i j) := by
  let correct x y := (h x y).trans (cube s x y)
  have lc (x y : Fin 32) (eq : L x=L y) : lclass s x=lclass s y := by
    apply (separated s).1
    intro j
    obtain ⟨v,rfl⟩ := (represented s).2 j
    rw [←correct x v,←correct y v,eq]
  have rc (x y : Fin 32) (eq : R x=R y) : rclass s x=rclass s y := by
    apply (separated s).2
    intro i
    obtain ⟨v,rfl⟩ := (represented s).1 i
    rw [←correct v x,←correct v y,eq]
  obtain ⟨e,he⟩ := relabel _ L (represented s).1 lc
  obtain ⟨f,hf⟩ := relabel _ R (represented s).2 rc
  refine ⟨e,f,he,hf,?_⟩
  intro i j
  obtain ⟨x,rfl⟩ := (represented s).1 i
  obtain ⟨y,rfl⟩ := (represented s).2 j
  rw [he,hf]; exact correct x y

end PEqualNP.Outside.L_meta_9755_codec
