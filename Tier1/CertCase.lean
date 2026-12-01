import Tier1.Defs

/-! # The five selected minors
Indices are zero-based and match the selections in the independent rank audit. -/

namespace Tier1

inductive CertCase where
  | d4 | d5 | known | c4 | fold
  deriving DecidableEq, Repr

namespace CertCase

def size : CertCase → ℕ
  | .d4 => 16
  | .d5 => 17
  | .known => 15
  | .c4 => 17
  | .fold => 13

def rowCount : CertCase → ℕ
  | .d4 | .known => 19
  | .d5 => 35
  | .c4 => 25
  | .fold => 14

def rows : (c : CertCase) → Fin c.rowCount → Row5
  | .d4 | .known => d4Rows
  | .d5 => d5Rows
  | .c4 => c4Rows
  | .fold => fold4Rows

def pickRow : (c : CertCase) → Fin c.size → Fin c.rowCount
  | .d4 => Fin.castLE (by decide)
  | .d5 => fun i => if i.val < 16 then i.castLE (by decide) else (19 : Fin 35)
  | .known => Fin.castLE (by decide)
  | .c4 => Fin.castLE (by decide)
  | .fold => fun i => if i.val = 0 then (0 : Fin 14) else ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩

def pickCol (c : CertCase) : Fin c.size → Fin 17 :=
  Fin.castLE (by cases c <;> decide)

end CertCase
end Tier1
