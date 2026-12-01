import Tier1.Defs
/-! # Coordinates adapted to the Gram border
The first ten base coordinates read out the Hankel and border entries. Six
measured cubic and quartic entries complete the base, and the last three
coordinates read out the products P², PQ, Q². All change-of-coordinate
coefficients below use the same denominator 20.
-/

namespace Tier1

variable {R : Type*} [CommRing R]

def signalS (x : Signal 5 R) : R := ∑ j, x j

def signalP (x : Signal 5 R) : R := ∑ j, x j ^ 2

def signalQ (x : Signal 5 R) : R := ∑ j, x j * x (j+1)

variable [Algebra ℚ R]

def baseFeature (x : Signal 5 R) : Fin 16 → R :=
  let s := signalS x
  let p := signalP x
  let q := signalQ x
  let entry := fun i => rowEntry (d4Rows i) x
  ![s, s^2, s^3, s^4, p, s*p, s^2*p, q, s*q, s^2*q,
    entry 7, entry 8, entry 14, entry 15, entry 17, entry 18]

def extraFeature (x : Signal 5 R) : Fin 3 → R :=
  ![(signalP x)^2, signalP x * signalQ x, (signalQ x)^2]

def baseMom (θ : Fin 17 → R) (i : Fin 16) : R :=
  mixture (parameterWeight θ) (parameterSignal θ) (fun x => baseFeature x i)

def extraMom (θ : Fin 17 → R) (i : Fin 3) : R :=
  mixture (parameterWeight θ) (parameterSignal θ) (fun x => extraFeature x i)

end Tier1
