import Mathlib

/-- Round k in the quotient presentation of the binary field. -/
noncomputable def GravelPanarioThomson.roundMap
    (Q : Polynomial (ZMod 2)) (n : ℕ) (β : AdjoinRoot Q) (k : ℕ)
    (x : AdjoinRoot Q) : AdjoinRoot Q :=
  (x + β) ^ ((2 : ℕ) ^ n - (2 : ℕ) ^ k - 1)

/-- Compose the first m rounds, with round zero applied first. -/
noncomputable def GravelPanarioThomson.composeRounds
    (Q : Polynomial (ZMod 2)) (n : ℕ) (β : AdjoinRoot Q) (m : ℕ) :
    AdjoinRoot Q → AdjoinRoot Q :=
  Nat.rec (motive := fun _ => AdjoinRoot Q → AdjoinRoot Q)
    (fun x => x)
    (fun k previous x => GravelPanarioThomson.roundMap Q n β k (previous x))
    m

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n → Even n →
    ∀ (Q : Polynomial (ZMod 2)), Irreducible Q → Q.natDegree = n →
      ∀ (β : AdjoinRoot Q),
        let s := GravelPanarioThomson.composeRounds Q n β n
        ¬ ∃ x : AdjoinRoot Q, ∀ y : AdjoinRoot Q,
          ∃ j : ℕ, j < (2 : ℕ) ^ n ∧
            Nat.rec (motive := fun _ => AdjoinRoot Q) x (fun _ previous => s previous) j = y
