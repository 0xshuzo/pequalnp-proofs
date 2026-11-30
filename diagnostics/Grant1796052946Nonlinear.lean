import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18855.CodeFibres
abbrev Raw := BitVec 10
abbrev Word := BitVec 5

def coeff (a : Raw) : Word := (if (a &&& 528) = 528 ∨ (a &&& 288) = 288 ∨ (a &&& 192) = 192 then 1 else 0) ||| (if (a &&& 514) = 514 ∨ (a &&& 260) = 260 ∨ (a &&& 136) = 136 then 2 else 0) ||| (if (a &&& 513) = 513 ∨ (a &&& 68) = 68 ∨ (a &&& 40) = 40 then 4 else 0) ||| (if (a &&& 257) = 257 ∨ (a &&& 66) = 66 ∨ (a &&& 24) = 24 then 8 else 0) ||| (if (a &&& 129) = 129 ∨ (a &&& 34) = 34 ∨ (a &&& 20) = 20 then 16 else 0)
def flip (a : Raw) (i : Fin 10) : Raw := a ^^^ (1 <<< i.val)
def ends : Array Word := #[3,5,9,17,6,10,18,12,20,24]
def path : Array Nat := #[1024,1216,1160,1224,513,529,515,531,257,289,261,293,769,785,771,787,129,193,137,201,641,657,643,659,385,417,389,421,897,913,899,915,1024,1216,514,530,1064,1220,515,531,66,194,578,594,70,198,579,595,34,290,546,562,42,298,547,563,98,226,610,626,102,230,611,627,1024,1216,260,292,68,196,324,356,1048,1218,261,293,70,198,325,357,20,532,276,308,84,212,340,372,28,540,277,309,86,214,341,373,1024,1216,136,200,40,296,168,232,24,536,152,216,56,312,184,248,1044,1217,137,201,42,298,169,233,28,540,153,217,58,314,185,249,1024,528,1160,530,1064,529,1192,531,24,536,152,538,56,537,184,539,20,532,276,534,84,533,340,535,28,540,156,542,60,541,188,543,1024,288,1160,292,40,296,168,300,1048,289,1176,293,56,297,184,301,34,290,546,294,42,298,170,302,98,291,610,295,58,299,186,303,1024,192,1160,200,68,196,324,204,66,194,578,202,70,198,326,206,1044,193,1161,201,84,197,340,205,98,195,610,203,86,199,342,207,1024,192,136,200,1064,196,168,204,1048,194,152,202,1080,198,184,206,129,193,137,201,641,197,169,205,385,195,153,203,897,199,185,207,1024,288,260,292,1064,296,324,300,257,289,261,293,769,297,325,301,1044,290,276,294,1066,298,340,302,385,291,277,295,897,299,341,303,1024,528,514,530,513,529,515,531,1048,536,578,538,769,537,579,539,1044,532,546,534,641,533,547,535,1052,540,610,542,897,541,611,543]
def entry (i : Fin 10) (x : Word) : Nat := path[32*i.val+x.toNat]!
def row (i : Fin 10) (x : Word) : Raw := BitVec.ofNat 10 (entry i x)
def nxt (i : Fin 10) (x : Word) : Raw :=
  if entry i x < 1024 then flip (row i x) i else row i x
def project (i : Fin 10) (x : Word) := x &&& ends[i.val]!
def cert (i : Fin 10) (x : Word) : Prop :=
  coeff (row i x) = x ∧ coeff (nxt i x) = project i x
instance (i : Fin 10) (x : Word) : Decidable (cert i x) := by unfold cert; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem paths : ∀ (i : Fin 10) (x : Fin 32), cert i (BitVec.ofFin x) := by decide +kernel

theorem factor_omitted {α : Type} (g : Word → α) (i : Fin 10)
    (h : ∀ a, g (coeff a) = g (coeff (flip a i))) (x : Word) :
    g x = g (project i x) := by
  have step : g (coeff (row i x)) = g (coeff (nxt i x)) := by
    unfold nxt
    split
    · exact h _
    · rfl
  obtain ⟨l,r⟩ := paths i x.toFin
  exact (congrArg g l.symm).trans (step.trans (congrArg g r))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem endpoint_table : ∀ (i : Fin 10) (a : Fin 1024),
    project i (coeff (BitVec.ofFin a)) = project i (coeff (flip (BitVec.ofFin a) i)) := by decide +kernel

theorem endpoint_fixed (i : Fin 10) (a : Raw) : project i (coeff a) = project i (coeff (flip a i)) := endpoint_table i a.toFin

theorem omitted_iff {α : Type} (g : Word → α) (i : Fin 10) :
    (∀ a, g (coeff a) = g (coeff (flip a i))) ↔ ∀ x, g x = g (project i x) := by
  refine ⟨factor_omitted g i, ?_⟩
  intro h a
  exact (h _).trans ((congrArg g (endpoint_fixed i a)).trans (h _).symm)


def common (i j : Fin 10) : Nat := (#[0,0,0,0,1,1,1,0,0,0,0,0,0,0,2,0,0,2,2,0,0,0,0,0,0,3,0,3,0,3,0,0,0,0,0,0,4,0,4,4,1,2,0,0,1,1,1,2,2,0,1,0,3,0,1,1,1,3,0,3,1,0,0,4,1,1,1,0,4,4,0,2,3,0,2,3,0,2,2,3,0,2,0,4,2,0,4,2,2,4,0,0,3,4,0,3,4,3,4,3] : Array Nat)[10*i.val+j.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem intersections : ∀ (i j : Fin 10), i ≠ j → ∀ x : Fin 32,
    project j (project i (BitVec.ofFin x)) =
      if x.val.testBit (common i j) then project j (project i 31) else 0 := by decide +kernel

theorem two_omitted {α : Type} (g : Word → α) (i j : Fin 10) (ne : i ≠ j)
    (hi : ∀ a, g (coeff a) = g (coeff (flip a i)))
    (hj : ∀ a, g (coeff a) = g (coeff (flip a j))) (x : Word) :
    g x = if x.toNat.testBit (common i j) then g (project j (project i 31)) else g 0 := by
  calc
    g x = g (project i x) := factor_omitted g i hi x
    _ = g (project j (project i x)) := factor_omitted g j hj _
    _ = _ := by
      have h : project j (project i x) =
        (if x.toNat.testBit (common i j) then project j (project i 31) else 0) :=
          intersections i j ne x.toFin
      rw [h]
      split <;> rfl

theorem nonlinear_requires_nine (g : Word → Bool)
    (nonlinear : ¬∃ (k : Nat) (l r : Bool), ∀ x : Word,
      g x = if x.toNat.testBit k then r else l) :
    9 ≤ (Finset.univ.filter (fun i : Fin 10 =>
      ∃ a : Fin 1024, g (coeff (BitVec.ofFin a)) ≠ g (coeff (flip (BitVec.ofFin a) i)))).card := by
  classical
  let present : Finset (Fin 10) := Finset.univ.filter (fun i => ∃ a : Fin 1024,
    g (coeff (BitVec.ofFin a)) ≠ g (coeff (flip (BitVec.ofFin a) i)))
  change 9 ≤ present.card
  have unique (i j : Fin 10) (hi : i ∉ present) (hj : j ∉ present) : i = j := by
    by_contra ne
    have inv (k : Fin 10) (hk : k ∉ present) (a : Raw) :
        g (coeff a) = g (coeff (flip a k)) := by
      by_contra e
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.toFin, e⟩)
    exact nonlinear ⟨common i j,g 0,g (project j (project i 31)),two_omitted g i j ne (inv i hi) (inv j hj)⟩
  have h : (Finset.univ \ present).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact unique i j (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

end PEqualNP.Outside.L_meta_18855.CodeFibres
