module

public import Statements
public import Solution
public import OeisA055246.Proof

/-!
# Verify

Proves the statements of `Statements.lean` from the proof modules and from `Solution.lean`, proves
that the definitions of `Statements.lean` agree with the copies used there, and prints the axioms.
The definitions `cantorKept` are recursive, so the copies are shown equal by induction.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof modules (namespace `C2`) -/

theorem cantorKept_eq : Statements.A055246.cantorKept = C2.cantorKept := by
  funext j
  induction j with
  | zero => rw [Statements.A055246.cantorKept, C2.cantorKept]
  | succ j ih => rw [Statements.A055246.cantorKept, C2.cantorKept, ih]

theorem a055246_eq : Statements.A055246.a055246 = C2.a055246 := by
  funext n
  unfold Statements.A055246.a055246 C2.a055246 Statements.A055246.cantorErased C2.cantorErased
  rw [cantorKept_eq]

/-! ## Bridges: `Statements` and `Solution` (namespace `OeisA055246`) -/

theorem solution_cantorKept_eq : Statements.A055246.cantorKept = OeisA055246.cantorKept := by
  funext j
  induction j with
  | zero => rw [Statements.A055246.cantorKept, OeisA055246.cantorKept]
  | succ j ih => rw [Statements.A055246.cantorKept, OeisA055246.cantorKept, ih]

theorem solution_a055246_eq : Statements.A055246.a055246 = OeisA055246.a055246 := by
  funext n
  unfold Statements.A055246.a055246 OeisA055246.a055246 Statements.A055246.cantorErased
    OeisA055246.cantorErased
  rw [solution_cantorKept_eq]

/-! ## The statements -/

theorem A055246_name : Statements.A055246.Name := by
  unfold Statements.A055246.Name
  rw [a055246_eq]
  exact C2.A055246_cantor

theorem A055246_pow : Statements.A055246.Pow := by
  unfold Statements.A055246.Pow
  rw [a055246_eq]
  exact C2.A055246_pow

/-- The theorem of `Solution.lean` has the type recorded in `Statements.lean`. -/
theorem solution_jeffery_pow : Statements.A055246.Pow := by
  unfold Statements.A055246.Pow
  rw [solution_a055246_eq]
  exact OeisA055246.jeffery_pow

end Verify

#print axioms Verify.A055246_name
#print axioms Verify.A055246_pow
#print axioms Verify.solution_jeffery_pow
#print axioms OeisA055246.jeffery_pow
