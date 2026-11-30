import PEqualNP.Defs
namespace Grant1796047130.Spill
variable {P L : Type}
def edge (E : P → L → Prop) (S : Set P) (T : Set L) :=
  ∃ p ∈ S, ∃ l ∈ T, E p l

theorem one_row {E : P → L → Prop} {X U : Set P} {Y V : Set L} {p : P} {y : L}
    (safe : ∀ S T, (∃ x ∈ S, x ∈ X) → (∃ l ∈ T, l ∈ Y) →
      (∃ x ∈ S, x ∈ U) → (∃ l ∈ T, l ∈ V) → edge E S T)
    (px : p ∈ X) (pu : p ∈ U) (yy : y ∈ Y) (miss : ¬ E p y) :
    ∀ v ∈ V, E p v := by
  intro v hv
  let S : Set P := {p}
  let T : Set L := {y,v}
  have ps : p ∈ S := by simp [S]
  have ys : y ∈ T := by simp [T]
  have vs : v ∈ T := by simp [T]
  obtain ⟨a,ha,b,hb,inc⟩ := safe S T ⟨p,ps,px⟩ ⟨y,ys,yy⟩
    ⟨p,ps,pu⟩ ⟨v,vs,hv⟩
  simp only [S,Set.mem_singleton_iff] at ha
  simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
  subst a
  rcases hb with rfl|rfl
  · exact (miss inc).elim
  · exact inc

theorem buyers_agree {E : P → L → Prop} {U : Set P} {V : Set L}
    (sq : ∀ p q a b, E p a → E p b → E q a → E q b → p=q ∨ a=b)
    (many : ∃ a ∈ V, ∃ b ∈ V, a≠b)
    (can : ∀ p ∈ U, ∃ (X : Set P) (Y : Set L) (y : L),
      p ∈ X ∧ y ∈ Y ∧ ¬ E p y ∧
      (∀ S T, (∃ x ∈ S, x ∈ X) → (∃ l ∈ T, l ∈ Y) →
         (∃ x ∈ S, x ∈ U) → (∃ l ∈ T, l ∈ V) → edge E S T)) :
    ∀ p ∈ U, ∀ q ∈ U, p=q := by
  intro p hp q hq
  obtain ⟨X,Y,y,px,yy,miss,safe⟩ := can p hp
  obtain ⟨X',Y',y',qx,yy',miss',safe'⟩ := can q hq
  obtain ⟨a,ha,b,hb,ne⟩ := many
  have pc := one_row safe px hp yy miss
  have qc := one_row safe' qx hq yy' miss'
  exact (sq p q a b (pc a ha) (pc b hb) (qc a ha) (qc b hb)).resolve_right ne
end Grant1796047130.Spill

namespace Grant1796047130.Spill
variable {P L : Type}

theorem spill_price {E : P → L → Prop} {X U : Set P} {Y V : Set L} {p a : P}
    (sq : ∀ p q l k, E p l → E p k → E q l → E q k → p=q ∨ l=k)
    (base : ∀ l ∈ Y, E a l) (different : a ≠ p)
    (width : ∃ l ∈ Y, ∃ k ∈ Y, l ≠ k)
    (reader : p ∈ X) (supplier : p ∈ U)
    (safe : ∀ S T, (∃ x ∈ S, x ∈ X) → (∃ l ∈ T, l ∈ Y) →
       (∃ x ∈ S, x ∈ U) → (∃ l ∈ T, l ∈ V) → edge E S T) :
    ∀ v ∈ V, E p v := by
  classical
  obtain ⟨l,hl,k,hk,ne⟩ := width
  by_cases el : E p l
  · have ek : ¬ E p k := fun h => ne ((sq _ _ _ _ (base _ hl) (base _ hk) el h).resolve_left different)
    exact one_row safe reader supplier hk ek
  · exact one_row safe reader supplier hl el

theorem common_owner {E : P → L → Prop} {V : Set L} {p q : P}
    (sq : ∀ p q l k, E p l → E p k → E q l → E q k → p=q ∨ l=k)
    (wide : ∃ l ∈ V, ∃ k ∈ V, l ≠ k)
    (pp : ∀ l ∈ V, E p l) (qq : ∀ l ∈ V, E q l) : p=q := by
  obtain ⟨l,hl,k,hk,ne⟩ := wide
  exact (sq _ _ _ _ (pp _ hl) (pp _ hk) (qq _ hl) (qq _ hk)).resolve_right ne

theorem replacement_price {m groups newStars pure exterior : Nat} (used : newStars ≤ groups) :
    pure+exterior+2*m+2*newStars+1 ≤ pure+exterior+2*m+2*groups+1 := by omega

end Grant1796047130.Spill
