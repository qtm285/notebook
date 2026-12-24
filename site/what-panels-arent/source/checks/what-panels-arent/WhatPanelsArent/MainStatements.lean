module

public import SomeBounds.Analysis.BlockAverageKernel

public section

open Set Filter BlockAverageKernel
open scoped Topology

namespace WhatPanelsArent

-- ---- \ref{prop:grid-invariance} ----
/-- Proposition 1. For a pair of continuous paths on a fixed positive horizon,
the length-weighted products of their block averages converge entrywise. -/
theorem grid_invariance {T : ℝ} (hT : 0 < T) {Yᵢ Yⱼ : ℝ → ℝ}
    (hi : ContinuousOn Yᵢ (Icc 0 T)) (hj : ContinuousOn Yⱼ (Icc 0 T))
    (P : ℕ → Partition T) (hmesh : Tendsto (fun m => (P m).mesh) atTop (𝓝 0)) :
    Tendsto (fun m =>
      (∑ k ∈ Finset.range (P m).blocks,
        let a := (P m).point k
        let b := (P m).point (k + 1)
        (b - a) * ((∫ s in a..b, Yᵢ s) / (b - a)) * ((∫ s in a..b, Yⱼ s) / (b - a))) / T)
      atTop (𝓝 ((∫ s in (0 : ℝ)..T, Yᵢ s * Yⱼ s) / T)) :=
  tendsto_kernelEntry hT hi hj P hmesh

end WhatPanelsArent
