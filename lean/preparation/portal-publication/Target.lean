import Mathlib

open scoped BigOperators Matrix

abbrev SokolovsDamping.Fock (N : ℕ) := Fin N → Fin 2

abbrev SokolovsDamping.Operator (N : ℕ) :=
  Matrix (SokolovsDamping.Fock N) (SokolovsDamping.Fock N) ℂ

open SokolovsDamping

def SokolovsDamping.prefixCount {N : ℕ} (t : Fin N → Bool) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => i < j ∧ t i = true).card

/-- A Jordan–Wigner annihilation matrix in the ordered occupation basis. -/
noncomputable def SokolovsDamping.annihilator {N : ℕ} (j : Fin N) : Operator N :=
  fun s t =>
    let occupied : Fin N → Bool := fun i => finTwoEquiv (t i)
    if occupied j = true ∧
        (fun i => finTwoEquiv (s i)) = Function.update occupied j false
    then (-1 : ℂ) ^ prefixCount occupied j else 0

noncomputable def SokolovsDamping.hamiltonian {N : ℕ}
    (h : Matrix (Fin N) (Fin N) ℂ) : Operator N :=
  ∑ j, ∑ k, h j k • ((annihilator j)ᴴ * annihilator k)

def SokolovsDamping.normalized {N : ℕ} (ψ : Fock N → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

noncomputable def SokolovsDamping.energy {N : ℕ} (H : Operator N)
    (ψ : Fock N → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

def SokolovsDamping.IsGroundState {N : ℕ} (H : Operator N) (ψ : Fock N → ℂ) : Prop :=
  normalized ψ ∧ ∀ φ, normalized φ → energy H ψ ≤ energy H φ

/-- The blocks occur in the order left complement, A, B, D, right complement. -/
structure SokolovsDamping.AdjacentPartition (N : ℕ) where
  left : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  right : ℕ
  size : N = left + (a + (b + (d + right)))

def SokolovsDamping.concatenate {N : ℕ} (p : AdjacentPartition N)
    (l : Fock p.left) (a : Fock p.a) (b : Fock p.b)
    (d : Fock p.d) (r : Fock p.right) : Fock N :=
  fun i => Fin.append l (Fin.append a (Fin.append b (Fin.append d r)))
    (Fin.cast p.size i)

def SokolovsDamping.occupation {N : ℕ} (s : Fock N) : ℕ :=
  ∑ i : Fin N, (finTwoEquiv (s i)).toNat

/-- The entry of the state on ABD at a common B configuration, after tracing out the complement. -/
noncomputable def SokolovsDamping.reducedEntry {N : ℕ} (p : AdjacentPartition N)
    (ψ : Fock N → ℂ) (x y : Fock p.a × Fock p.d) (b : Fock p.b) : ℂ :=
  ∑ l : Fock p.left, ∑ r : Fock p.right,
    ψ (concatenate p l x.1 b x.2 r) * star (ψ (concatenate p l y.1 b y.2 r))

noncomputable def SokolovsDamping.spinTrace {N : ℕ} (p : AdjacentPartition N)
    (ψ : Fock N → ℂ) (x y : Fock p.a × Fock p.d) : ℂ :=
  ∑ b : Fock p.b, reducedEntry p ψ x y b

noncomputable def SokolovsDamping.twistedTrace {N : ℕ} (p : AdjacentPartition N)
    (ψ : Fock N → ℂ) (x y : Fock p.a × Fock p.d) : ℂ :=
  ∑ b : Fock p.b, (-1 : ℂ) ^ occupation b * reducedEntry p ψ x y b

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (h : Matrix (Fin N) (Fin N) ℂ), h.IsHermitian →
    ∀ ψ, IsGroundState (hamiltonian h) ψ → ∀ (p : AdjacentPartition N)
      (x y : Fock p.a × Fock p.d),
      occupation x.2 % 2 ≠ occupation y.2 % 2 →
      ‖twistedTrace p ψ x y‖ ≤ ‖spinTrace p ψ x y‖
