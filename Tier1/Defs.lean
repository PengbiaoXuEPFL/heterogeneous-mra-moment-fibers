import Tier1.Actions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic

/-! # Finite-group moment coordinates

Indices are zero-based. A list of indices selects a tensor entry with repetition.
Every tensor entry uses the uniform pushforward measure, including stabilizer
multiplicities. The tables for length five order the distinct entries by degree
and then by the lexicographically first sorted tuple in each orbit.
-/

namespace Tier1

open scoped BigOperators

variable {R : Type*} {L K : ℕ}

/-- The coordinate of the pure tensor indexed by a finite word. -/
def tensorMonomial [Monoid R] (x : Signal L R) : List (Fin L) → R
  | [] => 1
  | i :: tail => x i * tensorMonomial x tail

/-- The first folded coordinate pairs ±1 and the second pairs ±2. -/
def fold5 [Add R] (x : Signal 5 R) : Fin 2 → R :=
  ![x 1 + x 4, x 2 + x 3]

section Moments

variable [CommRing R] [Algebra ℚ R]

/-- Uniform average over the full set of shifts and reflections. -/
def dihedralEntry [NeZero L] (x : Signal L R) (I : List (Fin L)) : R :=
  algebraMap ℚ R (1 / (2 * L : ℚ)) *
    ∑ g : Pose L, tensorMonomial (view g x) I

/-- Uniform average over shifts alone. -/
def cyclicEntry [NeZero L] (x : Signal L R) (I : List (Fin L)) : R :=
  algebraMap ℚ R (1 / (L : ℚ)) *
    ∑ s : Fin L, tensorMonomial (shiftView s x) I

/-- In the audit's row (d,j), the two exponents are a=d−j and b=j. -/
def foldedEntry (x : Signal 5 R) (a b : ℕ) : R :=
  algebraMap ℚ R (1 / 5) *
    ∑ s : Fin 5, (fold5 (shiftView s x) 0) ^ a * (fold5 (shiftView s x) 1) ^ b

/-- Mixture expectation of a single-signal observable, with labelled components. -/
def mixture (w : Fin K → R) (x : Fin K → Signal L R) (f : Signal L R → R) : R :=
  ∑ k, w k * f (x k)

end Moments

/-- Fifteen signal coordinates, stored component by component. -/
def parameterSignal (θ : Fin 17 → R) (k : Fin 3) (i : Fin 5) : R :=
  θ ⟨5 * k.val + i.val, by omega⟩

/-- Coordinates 15 and 16 are the free weights. -/
def parameterWeight [Ring R] (θ : Fin 17 → R) : Fin 3 → R :=
  ![θ 15, θ 16, 1 - θ 15 - θ 16]

inductive Row5 where
  | dihedral (indices : List (Fin 5))
  | cyclic (indices : List (Fin 5))
  | folded (firstPower secondPower : ℕ)
  deriving DecidableEq, Repr

/-- Observable at the row of the indicated observation model. -/
def rowEntry [CommRing R] [Algebra ℚ R] : Row5 → Signal 5 R → R
  | .dihedral I, x => dihedralEntry x I
  | .cyclic I, x => cyclicEntry x I
  | .folded a b, x => foldedEntry x a b

/-- The measured moment on the entire normalized affine parameter space. -/
def modelMoment [CommRing R] [Algebra ℚ R] (row : Row5) (θ : Fin 17 → R) : R :=
  mixture (parameterWeight θ) (parameterSignal θ) (rowEntry row)

/-- Orbit representatives of degrees one through five, in the script's order. -/
def d5Indices : Fin 35 → List (Fin 5) :=
  ![[0], [0,0], [0,1], [0,2],
    [0,0,0], [0,0,1], [0,0,2], [0,1,2], [0,1,3],
    [0,0,0,0], [0,0,0,1], [0,0,0,2], [0,0,1,1], [0,0,1,2],
    [0,0,1,3], [0,0,1,4], [0,0,2,2], [0,0,2,3], [0,1,2,3],
    [0,0,0,0,0], [0,0,0,0,1], [0,0,0,0,2], [0,0,0,1,1], [0,0,0,1,2],
    [0,0,0,1,3], [0,0,0,1,4], [0,0,0,2,2], [0,0,0,2,3], [0,0,1,1,2],
    [0,0,1,1,3], [0,0,1,2,2], [0,0,1,2,3], [0,0,1,2,4], [0,0,1,3,3], [0,1,2,3,4]]

def d5Rows (j : Fin 35) : Row5 := .dihedral (d5Indices j)

def d4Rows (j : Fin 19) : Row5 := d5Rows (j.castLE (by decide))

def c4Indices : Fin 25 → List (Fin 5) :=
  ![[0], [0,0], [0,1], [0,2],
    [0,0,0], [0,0,1], [0,0,2], [0,0,3], [0,0,4], [0,1,2], [0,1,3],
    [0,0,0,0], [0,0,0,1], [0,0,0,2], [0,0,0,3], [0,0,0,4], [0,0,1,1],
    [0,0,1,2], [0,0,1,3], [0,0,1,4], [0,0,2,2], [0,0,2,3], [0,0,2,4],
    [0,0,3,4], [0,1,2,3]]

def c4Rows (j : Fin 25) : Row5 := .cyclic (c4Indices j)

def fold4Rows : Fin 14 → Row5 :=
  ![.folded 1 0, .folded 0 1, .folded 2 0, .folded 1 1, .folded 0 2,
    .folded 3 0, .folded 2 1, .folded 1 2, .folded 0 3,
    .folded 4 0, .folded 3 1, .folded 2 2, .folded 1 3, .folded 0 4]

abbrev ParameterPolynomial := MvPolynomial (Fin 17) ℚ

/-- The same finite-group formulas evaluated in the free rational algebra. -/
noncomputable def momentPolynomial (row : Row5) : ParameterPolynomial :=
  modelMoment row MvPolynomial.X

/-- Formal partial derivatives of the actual moment coordinates. -/
noncomputable def formalJacobian {m : ℕ} (rows : Fin m → Row5) :
    Matrix (Fin m) (Fin 17) ParameterPolynomial :=
  fun i j => MvPolynomial.pderiv j (momentPolynomial (rows i))

/-- Jacobian at a point, over the rationals or any rational algebra. -/
noncomputable def jacobianAt {m : ℕ} [CommRing R] [Algebra ℚ R]
    (rows : Fin m → Row5) (θ : Fin 17 → R) : Matrix (Fin m) (Fin 17) R :=
  (formalJacobian rows).map (MvPolynomial.aeval θ)

end Tier1
