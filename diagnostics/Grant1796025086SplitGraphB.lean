import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.DegreeThree

def load : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + load bs

-- At a port, s, b and c are the left edge, outside edge, right edge.
-- The intervening degree-two vertex forces the next left edge to be !c.
def cover : List Bool → List Bool → Bool → Bool → Prop
  | [], [], s, t => s=t
  | b::bs, c::cs, s, t => s.toNat+b.toNat+c.toNat=1 ∧ cover bs cs (!c) t
  | _, _, _, _ => False

theorem exists_cover (bs : List Bool) (s t : Bool) :
    (∃ cs, cover bs cs s t) ↔ s.toNat+load bs=t.toNat := by
  induction bs generalizing s with
  | nil =>
    constructor
    · rintro ⟨cs,h⟩
      cases cs with
      | nil => change s=t at h; simp [load,h]
      | cons a rest => exact False.elim h
    · intro h
      refine ⟨[],?_⟩
      change s=t
      cases s <;> cases t <;> simp_all [load,Bool.toNat]
  | cons b bs ih =>
    constructor
    · rintro ⟨cs,h⟩
      cases cs with
      | nil => exact False.elim h
      | cons c cs =>
        obtain ⟨atPort,inside⟩ := h
        have tail := (ih (!c)).mp ⟨cs,inside⟩
        cases s <;> cases b <;> cases c <;> simp_all [load,Bool.toNat] <;> omega
    · intro h
      cases s <;> cases b
      · obtain ⟨cs,hcs⟩ := (ih false).mpr (by simpa [load,Bool.toNat] using h)
        exact ⟨true::cs,rfl,hcs⟩
      · obtain ⟨cs,hcs⟩ := (ih true).mpr (by simpa [load,Bool.toNat] using h)
        exact ⟨false::cs,rfl,hcs⟩
      · obtain ⟨cs,hcs⟩ := (ih true).mpr (by simpa [load,Bool.toNat] using h)
        exact ⟨false::cs,rfl,hcs⟩
      · cases t <;> simp [load,Bool.toNat] at h <;> omega

theorem unique_cover (bs cs ds : List Bool) (s t : Bool)
    (hc : cover bs cs s t) (hd : cover bs ds s t) : cs=ds := by
  induction bs generalizing cs ds s with
  | nil => cases cs <;> cases ds <;> simp_all [cover]
  | cons b bs ih =>
    cases cs with
    | nil => exact False.elim hc
    | cons c cs =>
      cases ds with
      | nil => exact False.elim hd
      | cons d ds =>
        obtain ⟨ec,tc⟩ := hc
        obtain ⟨ed,td⟩ := hd
        have eq : c=d := by cases c <;> cases d <;> simp_all [Bool.toNat] <;> omega
        subst d
        exact congrArg (List.cons c) (ih cs ds (!c) tc td)

theorem port_path (marks : List Bool) : (∃! edges, cover marks edges false true) ↔ load marks=1 := by
  constructor
  · rintro ⟨cs,p,_⟩
    simpa [Bool.toNat] using (exists_cover marks false true).mp ⟨cs,p⟩
  · intro h
    obtain ⟨cs,p⟩ := (exists_cover marks false true).mpr (by simpa [Bool.toNat] using h)
    exact ⟨cs,p,fun ds q => unique_cover marks ds cs false true q p⟩

end PEqualNP.Outside.L_meta_33669.DegreeThree

namespace PEqualNP.Outside.L_meta_33669.DegreeThree

def incident {n d : Nat} (u v : Fin d → Fin n) (j : Fin n) :=
  (List.finRange d).filter (fun i => decide (u i=j ∨ v i=j))

abbrev Selected {n d : Nat} (u v : Fin d → Fin n) (m : Fin d→Bool) (j : Fin n) :=
  ((incident u v j).map m : List Bool)

abbrev Original {n d : Nat} (u v : Fin d → Fin n) :=
  {m : Fin d → Bool // ∀ j, load (Selected u v m j)=1}

abbrev Split {n d : Nat} (u v : Fin d → Fin n) :=
  (m : Fin d→Bool) × ((j : Fin n) → {edges : List Bool // cover (Selected u v m j) edges false true})

theorem same_bits (b : List Bool) (x y : {e : List Bool // cover b e false true}) : x=y :=
  Subtype.ext (unique_cover b x.val y.val false true x.property y.property)

noncomputable def preserve {n d : Nat} (u v : Fin d→Fin n) : Split u v ≃ Original u v where
  toFun p := ⟨p.1,fun j => by
    have h := (exists_cover _ false true).mp ⟨(p.2 j).val,(p.2 j).property⟩
    simpa [Bool.toNat] using h⟩
  invFun m := ⟨m.val,fun j =>
    let h := (port_path (Selected u v m.val j)).mpr (m.property j)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩⟩
  left_inv p := by
    rcases p with ⟨m,bits⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    funext j
    apply same_bits
  right_inv m := by rfl

theorem preserveCount {n d : Nat} (u v : Fin d → Fin n) :
    Nat.card (Split u v) = Nat.card (Original u v) :=
  Nat.card_congr (preserve u v)

end PEqualNP.Outside.L_meta_33669.DegreeThree
