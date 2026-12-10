-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.SpinChains.ComplexHoppingCoherenceDampingRefutation

open D5.S3.Quantum.SpinChains
open D5.S3.Quantum.SpinChains.SupersymmetricFermion

private theorem sokolovs_annihilator_eq {N : ℕ} (j : Fin N) :
    SokolovsDamping.annihilator j = ComplexHoppingCoherenceDampingRefutation.annihilator j := by
  ext s t
  simp only [SokolovsDamping.annihilator,
    ComplexHoppingCoherenceDampingRefutation.annihilator, Matrix.submatrix_apply,
    HardCoreCompression.fullC_entry, SokolovsDamping.prefixCount, JordanWigner.prefixCount]
    <;> split_ifs <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply ComplexHoppingCoherenceDampingRefutation.result
  intro N hopping hh ψ hψ p x y hparity
  let q : SokolovsDamping.AdjacentPartition N := ⟨p.left, p.a, p.b, p.d, p.right, p.size⟩
  have hH : SokolovsDamping.hamiltonian hopping =
      ComplexHoppingCoherenceDampingRefutation.hamiltonian hopping := by
    simp only [SokolovsDamping.hamiltonian, ComplexHoppingCoherenceDampingRefutation.hamiltonian,
      sokolovs_annihilator_eq]
  have hGround : SokolovsDamping.IsGroundState (SokolovsDamping.hamiltonian hopping) ψ := by
    rw [hH]
    exact hψ
  exact h N hopping hh ψ hGround q x y hparity
