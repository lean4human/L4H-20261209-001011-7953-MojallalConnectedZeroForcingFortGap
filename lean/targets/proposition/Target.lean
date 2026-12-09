import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

/-- A nonempty vertex set in which each neighbor of an outside vertex
has a second, distinct neighbor of that vertex. -/
def mojallal62Fort {V : Type} (G : SimpleGraph V) (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v, v ∉ F → ∀ u ∈ F, G.Adj v u →
    ∃ w ∈ F, G.Adj v w ∧ w ≠ u

/-- The fort transversal characterization of the zero forcing number. -/
noncomputable def mojallal62ZeroForcing {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ B : Finset V, B.card = k ∧
    ∀ F, mojallal62Fort G F → ∃ v ∈ F, v ∈ B}

/-- The largest size of a pairwise disjoint family of forts. -/
noncomputable def mojallal62FortNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ F : Fin k → Finset V, (∀ i, mojallal62Fort G (F i)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j))}

/-- The fractional transversal value using all forts, as in equation (2.1). -/
noncomputable def mojallal62Fractional {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {t | ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧
    (∀ F, mojallal62Fort G F → 1 ≤ ∑ v ∈ F, w v) ∧ t = ∑ v, w v}

/-- Mojallal, Question 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ L : ℝ, ∃ (V : Type) (finiteV : Fintype V) (G : SimpleGraph V),
    G.Connected ∧
    @mojallal62Fractional V finiteV G = (mojallal62ZeroForcing G : ℝ) ∧
    L < (mojallal62ZeroForcing G : ℝ) - (mojallal62FortNumber G : ℝ)
