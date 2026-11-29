import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71868

def circuit : PEqualNP.CircuitLowerBounds.Circuit := {
  gates := [
    ⟨.or, [5, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [17, 16]⟩,
    ⟨.or, [18, 15]⟩,
    ⟨.or, [20, 19]⟩]
  output := 21
}

end PEqualNP.Outside.L_meta_71868

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_71868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530735 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_71868.circuit, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_71868.circuit]
  · have h : ∀ j : Fin 12,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt
          PEqualNP.Outside.L_meta_71868.circuit j.val).inputs,
          i < 10 + j.val := by decide
    intro j hj
    exact h ⟨j, hj⟩
  · decide
