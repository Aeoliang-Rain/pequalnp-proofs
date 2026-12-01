import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_lib_5263

def bit (b : Bool) : ZMod 4 := if b then 1 else 0
def rel : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat))
def part (b : Bool) := rel.filter (fun x => (x (0 : Fin 6) == x (3 : Fin 6)) == b)
def weights (a : ℕ) (i : Fin 6) : ZMod 4 := ((a / (4 ^ i.val) % 4 : ℕ) : ZMod 4)
def dot (a : ℕ) (x : Fin 6 → Bool) : ZMod 4 := ∑ i, weights a i * bit (x i)
def constraints (b : Bool) : List (ℕ × ℕ) := if b then [(1917, 2), (577, 2)] else [(3581, 1), (3201, 1)]
def satisfies (b : Bool) (x : Fin 6 → Bool) : Bool :=
  (constraints b).all (fun ab => decide (dot ab.1 x = (ab.2 : ZMod 4)))

def affine (R : Finset (Fin 6 → Bool)) (x : Fin 6 → Bool) : Prop :=
  ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ R, c p) = 1 ∧
    ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i)

theorem contains {R : Finset (Fin 6 → Bool)} {x : Fin 6 → Bool} (hx : x ∈ R) : affine R x := by
  classical
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [hx]
  · intro i
    simp [ite_mul, hx]

theorem linear {R : Finset (Fin 6 → Bool)} {x : Fin 6 → Bool} (hx : affine R x)
    (a : ℕ) (b : ZMod 4) (he : ∀ p ∈ R, dot a p = b) : dot a x = b := by
  obtain ⟨c, hc, hi⟩ := hx
  calc
    dot a x = ∑ i, ∑ p ∈ R, c p * (weights a i * bit (p i)) := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [← hi i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ac_rfl
    _ = ∑ p ∈ R, c p * dot a p := by
      rw [Finset.sum_comm]
      simp only [dot, Finset.mul_sum]
    _ = ∑ p ∈ R, c p * b := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [he p hp]
    _ = b := by rw [← Finset.sum_mul, hc, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem characterize : ∀ flag x, x ∈ part flag ↔ satisfies flag x = true := by
  simp only [part, rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide +kernel

end PEqualNP.Outside.L_lib_5263

open PEqualNP.Outside.L_lib_5263

theorem PEqualNP.Outside.L_lib_5263 : let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k) := by
  refine ⟨0, 3, by decide, ?_⟩
  intro flag S x
  change x ∈ part flag ↔ affine (part flag) x
  refine ⟨contains, fun hx => ?_⟩
  apply (characterize flag x).2
  apply List.all_eq_true.mpr
  intro ab hab
  apply decide_eq_true
  apply linear hx
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp ((characterize flag p).1 hp) ab hab)
