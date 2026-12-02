import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.ThreePrimitive
abbrev K := ZMod 23
def data : Array (Array (Array Nat)) := #[#[#[10, 12, 17, 7, 22, 19, 9, 10], #[19, 5, 10, 2, 22, 12, 19, 19], #[21, 2, 3, 8, 3, 3, 5], #[5, 19, 2, 4, 7, 8, 10], #[3, 9, 4, 6, 9, 1], #[0, 18, 21, 20, 13, 15], #[5, 7, 21, 21, 7], #[6, 15, 6, 11, 3], #[6, 16, 13, 5], #[5, 9, 11, 7], #[0, 0, 7], #[3, 0, 7], #[5, 18], #[21, 7], #[19], #[10]], #[#[7, 12, 4, 1, 1, 15, 5, 8, 4, 8, 7], #[16, 7, 17, 12, 11, 14, 10, 21, 4, 10], #[5, 0, 15, 12, 18, 8, 16, 6, 0, 4], #[20, 2, 8, 9, 10, 13, 22, 15, 19], #[0, 8, 4, 18, 20, 0, 16, 9, 1], #[1, 6, 1, 1, 7, 22, 3, 14], #[18, 12, 19, 6, 0, 0, 6], #[11, 19, 4, 7, 15, 2, 22], #[9, 11, 10, 18, 4, 1, 5], #[6, 16, 3, 4, 6, 20], #[14, 11, 5, 22, 8, 4], #[6, 10, 1, 2, 11], #[9, 15, 12, 6], #[11, 9, 21, 12], #[18, 7, 21, 19], #[1, 5, 9], #[0, 0, 10], #[20, 17], #[5, 14], #[16], #[7]]]
def poly (t : Fin 2) (s p : K) : K :=
  (data[t.val]!).foldr (fun r v => v*s + r.foldr (fun (c : Nat) (z : K) => z*p+(c : K)) 0) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primitive (u : Fin 23) : ∀ v : Fin 23,
    poly 0 (u.val+v.val : K) (u.val*v.val : K) ≠ 0 ∨
    poly 1 (u.val+v.val : K) (u.val*v.val : K) ≠ 0 := by
  fin_cases u <;> decide +kernel
end PEqualNP.Outside.L_gct_238.ThreePrimitive
