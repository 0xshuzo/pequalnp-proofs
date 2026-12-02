import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750_aux.ConnectedRepair

variable {A B : Type} [Preorder A] [Preorder B] [OrderTop A] [OrderBot B]
def Sensitive (read : A → B → Bool → Bool) (x : A) (y : B) :=
  read x y false=false ∧ read x y true=true

/-- On a product of an increasing guard and a decreasing guard on disjoint coordinates,
a monotone target driven by a complemented monotone rail admits a fixed Boolean replacement. -/
theorem constant_repair (read : A → B → Bool → Bool) (target rail : A → B → Bool)
    (pos : A → Prop) (neg : B → Prop)
    (up : ∀ a b, a≤b → pos a → pos b) (down : ∀ a b, a≤b → neg b → neg a)
    (domain : ∀ x y, Sensitive read x y ↔ pos x ∧ neg y)
    (switch : ∀ x y, read x y false=true → read x y true=true)
    (fit : ∀ x y, read x y (!(rail x y))=target x y)
    (tmono : ∀ a c b d,a≤c → b≤d → target a b=true → target c d=true)
    (hmono : ∀ a c b d,a≤c → b≤d → rail a b=true → rail c d=true) :
    ∃ choice : Bool, ∀ x y, read x y choice=target x y := by
  classical
  have passthrough (x : A) (y : B) (active : Sensitive read x y) (v : Bool) :
      read x y v=v := by cases v with
                          | false => exact active.1
                          | true => exact active.2
  have opposite (x : A) (y : B) (s : Sensitive read x y) : (!(rail x y))=target x y :=
    (passthrough x y s _).symm.trans (fit x y)
  have same (a c : A) (b d : B) (ac : a≤c) (bd : b≤d)
      (sa : Sensitive read a b) (sc : Sensitive read c d) : target a b=target c d := by
    have old := opposite a b sa
    have new := opposite c d sc
    have t := tmono a c b d ac bd
    have h := hmono a c b d ac bd
    cases ea : rail a b <;> cases ec : rail c d <;> simp_all
  refine ⟨target ⊤ ⊥,?_⟩
  intro x y
  by_cases s : Sensitive read x y
  · obtain ⟨px,ny⟩ := (domain x y).mp s
    have pt := up x ⊤ le_top px
    have nb := down ⊥ y bot_le ny
    have st := (domain ⊤ y).mpr ⟨pt,ny⟩
    have sb := (domain ⊤ ⊥).mpr ⟨pt,nb⟩
    rw [passthrough x y s]
    exact (same ⊤ ⊤ ⊥ y le_rfl bot_le sb st).trans (same x ⊤ y y le_top le_rfl s st).symm
  · have eq : read x y false=read x y true := by
      have m := switch x y
      unfold Sensitive at s
      cases a : read x y false <;> cases b : read x y true <;> simp_all
    have all (v : Bool) : read x y v=read x y false := by cases v <;> simp [eq]
    exact (all _).trans ((all _).symm.trans (fit x y))
end PEqualNP.Outside.L_meta_9750_aux.ConnectedRepair
