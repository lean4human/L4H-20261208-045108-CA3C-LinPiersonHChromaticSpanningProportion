-- trureturing-ref: 3ce4a1dcbf904044db85d3f5f13d9a0ae92f5871
import Target
import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning

open D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning

private theorem linPiersonUniv_eq {A : Type*} (s t : Fintype A) :
    @Finset.univ A s = @Finset.univ A t :=
  congrArg (@Finset.univ A) (Subsingleton.elim s t)

private theorem linPiersonHChromatic_eq {n : ℕ} (H G : SimpleGraph (Fin n)) :
    linPiersonHChromatic H G = hChromatic H G := by
  unfold linPiersonHChromatic hChromatic
  apply Finset.sum_congr
  · exact linPiersonUniv_eq _ _
  · intro f _
    apply Finset.sum_congr
    · exact linPiersonUniv_eq _ _
    · intro e _
      rfl

private theorem linPiersonPartitionExponent_eq {n : ℕ} (p : n.Partition) :
    linPiersonPartitionExponent p = partitionExponent _ (Fintype.card_fin n).ge p := by
  unfold linPiersonPartitionExponent partitionExponent
  rfl

private theorem linPiersonSpans_iff_coefficientSpans {n : ℕ} (H : SimpleGraph (Fin n)) :
    linPiersonSpans H ↔ CoefficientSpans H (Fintype.card_fin n).ge := by
  unfold linPiersonSpans CoefficientSpans
  simp only [linPiersonHChromatic_eq, linPiersonPartitionExponent_eq]

private theorem linPiersonClassSpans_iff {n : ℕ} (c : LinPiersonGraphClass n) :
    linPiersonClassSpans n c ↔ ClassSpans n c := by
  constructor
  · rintro ⟨H, rfl, h⟩
    exact (classSpans_mk_iff_coefficientSpans H).mpr
      ((linPiersonSpans_iff_coefficientSpans H).mp h)
  · induction c using Quotient.inductionOn with
    | _ H =>
      intro h
      exact ⟨H, rfl, (linPiersonSpans_iff_coefficientSpans H).mpr
        ((classSpans_mk_iff_coefficientSpans H).mp h)⟩

private theorem linPiersonSpanningProportion_eq (n : ℕ) :
    linPiersonSpanningProportion n = LinPiersonClone.classProportion (ClassSpans n) := by
  unfold linPiersonSpanningProportion LinPiersonClone.classProportion LinPiersonClone.graphCount
  have h : linPiersonClassSpans n = ClassSpans n :=
    funext fun c => propext (linPiersonClassSpans_iff c)
  rw [h]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [funext linPiersonSpanningProportion_eq]
  exact spanningProportion_tendsto_one
