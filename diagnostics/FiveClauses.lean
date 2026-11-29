import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9737_aux.FiveClauses

def masks : List Nat := [273, 275, 277, 279, 281, 285, 305, 307, 309, 313, 337, 339, 345, 369, 371, 401, 403, 405, 409, 413, 465]
def panel (g : Nat) : Fin 5 → Nat :=
  match g with
  | 273 => ![7,14,21,28,35]
  | 275 => ![7,14,28,35,42]
  | 277 => ![7,14,21,28,42]
  | 279 => ![7,14,28,42,56]
  | 281 => ![7,21,28,35,49]
  | 285 => ![7,21,28,34,56]
  | 305 => ![7,14,21,28,49]
  | 307 => ![7,14,28,33,56]
  | 309 => ![7,14,21,28,56]
  | 313 => ![7,21,28,49,56]
  | 337 => ![7,21,35,42,49]
  | 339 => ![7,20,35,42,56]
  | 345 => ![7,21,35,49,56]
  | 369 => ![7,10,21,49,56]
  | 371 => ![7,10,20,33,56]
  | 401 => ![7,14,35,42,49]
  | 403 => ![7,14,35,42,56]
  | 405 => ![7,14,17,42,56]
  | 409 => ![7,12,35,49,56]
  | 413 => ![7,12,17,34,56]
  | 465 => ![7,35,42,49,56]
  | _ => fun _ => 0

def has (a b : Nat) := a &&& b != 0
def covers (u : Nat) := has u 9 && has u 18 && has u 36
def edge (g x : Nat) := (List.finRange 3).any fun i => (List.finRange 3).any fun j =>
  g.testBit (3*i.val+j.val) && x.testBit i.val && x.testBit (3+j.val)
def admissible (g : Nat) : Bool := [0,4,8].all g.testBit &&
  (List.finRange 3).all (fun i => (List.finRange 3).all fun j =>
    i == j || ((List.finRange 3).filter (fun k => g.testBit (3*i.val+k.val) && g.testBit (3*j.val+k.val))).length ≤ 1)

set_option maxHeartbeats 1800000 in
theorem roster : ∀ g : Fin 512, admissible g.val = true → g.val ∈ masks := by
  decide +kernel
def probe (g : Nat) : Bool :=
  (List.finRange 5).all fun a =>
    !edge g (panel g a) &&
    (List.finRange 5).all fun b =>
      a == b || (List.finRange 64).all fun k =>
        !covers k.val || has k.val (panel g a) || has k.val (panel g b)
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row273 : probe 273 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row275 : probe 275 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row277 : probe 277 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row279 : probe 279 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row281 : probe 281 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row285 : probe 285 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row305 : probe 305 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row307 : probe 307 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row309 : probe 309 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row313 : probe 313 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row337 : probe 337 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row339 : probe 339 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row345 : probe 345 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row369 : probe 369 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row371 : probe 371 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row401 : probe 401 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row403 : probe 403 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row405 : probe 405 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row409 : probe 409 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row413 : probe 413 = true := by decide +kernel
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
private theorem row465 : probe 465 = true := by decide +kernel
theorem allPanels {g : Nat} (hg : g ∈ masks) : probe g = true := by
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row273
  · exact row275
  · exact row277
  · exact row279
  · exact row281
  · exact row285
  · exact row305
  · exact row307
  · exact row309
  · exact row313
  · exact row337
  · exact row339
  · exact row345
  · exact row369
  · exact row371
  · exact row401
  · exact row403
  · exact row405
  · exact row409
  · exact row413
  · exact row465

theorem atLeastFive (g : Fin 512) (hg : admissible g.val = true) {n : Nat}
    (cs : Fin n → Fin 64) (positive : ∀ j, covers (cs j).val = true)
    (good : ∀ x : Nat, (∀ j, has (cs j).val x = true) → edge g.val x = true) : 5 ≤ n := by
  classical
  have data := allPanels (roster g hg)
  unfold probe at data
  have pick (a : Fin 5) : ∃ j, has (cs j).val (panel g.val a) = false := by
    by_contra h
    have on : ∀ j, has (cs j).val (panel g.val a) = true := by
      intro j
      cases e : has (cs j).val (panel g.val a) with
      | false => exact False.elim (h ⟨j,e⟩)
      | true => rfl
    have yes := good _ on
    have x := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp data a (by simp))).1
    simp [yes] at x
  choose owner howner using pick
  have inj : Function.Injective owner := by
    intro a b same
    by_contra ne
    have x := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp data a (by simp))).2
    have y := List.all_eq_true.mp x b (by simp)
    have z : (List.finRange 64).all (fun k =>
      !covers k.val || has k.val (panel g.val a) || has k.val (panel g.val b)) = true := by
      simpa [ne] using y
    have zz := List.all_eq_true.mp z (cs (owner a)) (by simp)
    have hb := howner b
    rw [←same] at hb
    simp [positive,howner a,hb] at zz
  have bound := Fintype.card_le_of_injective owner inj
  simpa using bound
end PEqualNP.Outside.L_meta_9737_aux.FiveClauses
