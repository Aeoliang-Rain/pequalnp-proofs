import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_lib_4912

def pt (v : ℕ) (i : Fin 7) : Bool := v.testBit i.val

def relation : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 18, 25, 26, 27, 28, 29, 30, 33, 34, 35, 45, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 82, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 117, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (b : Bool) : ZMod 4 := if b then 1 else 0

theorem coordinates : ∀ i : Fin 7,
    bit (pt 1 i) + bit (pt 2 i) - bit (pt 3 i) = bit (pt 0 i) := by decide +kernel


def affine (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 4,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i)

noncomputable def hull (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter _ (affine R) (fun x => Classical.propDecidable (affine R x)) Finset.univ

theorem affine_mem {R : Finset (Fin 7 → Bool)} {x : Fin 7 → Bool}
    (h : affine R x) : x ∈ hull R := by
  classical
  exact (Finset.mem_filter (p := affine R) (s := Finset.univ) (a := x)).2 ⟨Finset.mem_univ x, h⟩

theorem zero_mem (R : Finset (Fin 7 → Bool)) (ha : pt 1 ∈ R) (hb : pt 2 ∈ R)
    (hc : pt 3 ∈ R) : pt 0 ∈ hull R := by
  classical
  apply affine_mem
  refine ⟨fun p => (if p = pt 1 then 1 else 0) + (if p = pt 2 then 1 else 0) -
    (if p = pt 3 then 1 else 0), ?_, ?_⟩
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ha, hb, hc]
  · intro i
    simpa [add_mul, sub_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ha, hb, hc] using coordinates i

theorem one_mem : pt 1 ∈ relation := by decide +kernel
theorem two_mem : pt 2 ∈ relation := by decide +kernel
theorem three_mem : pt 3 ∈ relation := by decide +kernel
theorem zero_out : pt 0 ∉ relation := by decide +kernel

end PEqualNP.Outside.L_lib_4912

open PEqualNP.Outside.L_lib_4912

theorem PEqualNP.Outside.L_lib_4912 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 18, 25, 26, 27, 28, 29, 30, 33, 34, 35, 45, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 82, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 117, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  change relation = hull relation at h
  have hx := zero_mem relation one_mem two_mem three_mem
  rw [← h] at hx
  exact zero_out hx
