import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators
open Filter Topology

/-- The H-chromatic labeling sum in one variable for each vertex of H. -/
noncomputable def linPiersonHChromatic {n : ℕ} (H G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin (Fintype.card (Fin n))) ℚ := by
  classical
  let _ := Fintype.ofFinite (G →g H)
  exact ∑ f : G →g H, ∑ e : Fin n ≃ Fin (Fintype.card (Fin n)),
    ∏ v : Fin n, MvPolynomial.X (e (f v))

/-- A representative exponent vector for p, padded by zeros for the unused variables. -/
noncomputable def linPiersonPartitionExponent {n : ℕ} (p : n.Partition) :
    Fin (Fintype.card (Fin n)) → ℕ := by
  let m := Fintype.card (Fin n)
  let padded := Multiset.replicate (m - p.parts.card) 0 + p.parts
  have hparts : p.parts.card ≤ n := by
    obtain ⟨c, rfl⟩ := Nat.Partition.ofComposition_surj p
    exact c.length_le
  have hlength : padded.toList.length = m := by
    rw [Multiset.length_toList]
    change (Multiset.replicate (m - p.parts.card) 0 + p.parts).card = m
    rw [Multiset.card_add, Multiset.card_replicate, Nat.sub_add_cancel]
    simpa [m] using hparts
  exact fun i => padded.toList.get (i.cast hlength.symm)

/-- The rational coefficient rows span the space indexed by the partitions of n. -/
def linPiersonSpans {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  Submodule.span ℚ (Set.range (fun (G : SimpleGraph (Fin n)) (p : n.Partition) =>
    (linPiersonHChromatic H G).coeff
      (Finsupp.equivFunOnFinite.symm (linPiersonPartitionExponent p)))) = ⊤

def linPiersonGraphIso (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev LinPiersonGraphClass (n : ℕ) := Quotient (linPiersonGraphIso n)

/-- A class is counted once if it has a spanning representative. -/
def linPiersonClassSpans (n : ℕ) (c : LinPiersonGraphClass n) : Prop :=
  ∃ H : SimpleGraph (Fin n), Quotient.mk (linPiersonGraphIso n) H = c ∧ linPiersonSpans H

noncomputable def linPiersonSpanningProportion (n : ℕ) : ℝ :=
  (Nat.card {c : LinPiersonGraphClass n // linPiersonClassSpans n c} : ℝ) /
    (Nat.card (LinPiersonGraphClass n) : ℝ)

/-- The limit asserted by Lin and Pierson in Question 4.2.10. -/
def wishpool_target_prop : Prop :=
  Tendsto linPiersonSpanningProportion atTop (𝓝 1)
