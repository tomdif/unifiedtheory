import CommonTagCoupling

/- The actual fallback distribution is supported on frames with controlled
internal link cost. This uses the eligibility test, not a maximum over tags.
The bound is a finite-patch estimate, not a uniform exponential moment. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalEligibleFrameEnergy
open YM YM.Lattice YM.Wilson YM.RG

variable (G : Gauge) (P : Patch)

def frameCost (U : CoverConfig G) (h : P.Frame G) : ℝ :=
  ∑ x : P.Points, ∑ i : Axis,
    if hx : x.val+step i ∈ P.sites then
      G.chord (h x*U (x.val,i)*(h ⟨x.val+step i,hx⟩)⁻¹) else 0

def frameSquare (U : CoverConfig G) (h : P.Frame G) : ℝ :=
  ∑ x : P.Points, ∑ i : Axis,
    if hx : x.val+step i ∈ P.sites then
      G.chord (h x*U (x.val,i)*(h ⟨x.val+step i,hx⟩)⁻¹)^2 else 0

theorem frameCost_nonneg (U : CoverConfig G) (h : P.Frame G) :
    0 ≤ frameCost G P U h := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact G.chord_nonneg _
  · exact le_rfl

theorem frameSquare_le_twice (U : CoverConfig G) (h : P.Frame G) :
    frameSquare G P U h ≤ 2*frameCost G P U h := by
  unfold frameSquare frameCost
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · have hn := G.chord_nonneg (h x*U (x.val,i)*(h ⟨x.val+step i,by assumption⟩)⁻¹)
    have hh := G.chord_le_two (h x*U (x.val,i)*(h ⟨x.val+step i,by assumption⟩)⁻¹)
    nlinarith
  · simp

theorem frameCost_left (U : CoverConfig G) (h : P.Frame G) (a : G.El) :
    frameCost G P U (fun x => a*h x)=frameCost G P U h := by
  unfold frameCost
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hx
  · rw [show a*h x*U (x.val,i)*(a*h ⟨x.val+step i,hx⟩)⁻¹ =
      a*(h x*U (x.val,i)*(h ⟨x.val+step i,hx⟩)⁻¹)*a⁻¹ by group,G.chord_conj]
  · rfl

theorem frameCost_fallback (C : KernelChoices) (U : CoverConfig G)
    (hb : ¬ P.usesMin C U) (t : P.FrameTag) :
    frameCost G P U (P.frame C U t)=P.axialCost U t := by
  classical
  simp only [Patch.frame,if_neg hb,frameCost_left]
  rfl

theorem frameMass_nonneg (C : KernelChoices) (U : CoverConfig G) (t : P.FrameTag) :
    0 ≤ P.frameMass C U t := by
  unfold Patch.frameMass
  split_ifs <;> positivity

theorem fallback_supported (C : KernelChoices) (U : CoverConfig G)
    (hb : ¬ P.usesMin C U) (t : P.FrameTag) (ht : P.frameMass C U t ≠ 0) :
    P.axialCost U t ≤ C.axial_factor*(2*P.radius+1)*P.facesum U := by
  classical
  have he : t ∈ P.eligible C U := by
    by_contra he
    exact ht (by simp [Patch.frameMass,hb,he])
  simpa only [Patch.eligible,Finset.mem_filter,Finset.mem_univ,true_and] using he

theorem supported_frameSquare (C : KernelChoices) (U : CoverConfig G)
    (hb : ¬ P.usesMin C U) (t : P.FrameTag) (ht : P.frameMass C U t ≠ 0) :
    frameSquare G P U (P.frame C U t) ≤ 2*(C.axial_factor*(2*P.radius+1)*P.facesum U) := by
  have hh := frameSquare_le_twice G P U (P.frame C U t)
  rw [frameCost_fallback G P C U hb t] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (fallback_supported G P C U hb t ht) (by norm_num))

theorem fallback_weighted_square (C : KernelChoices) (U : CoverConfig G)
    (h : P.Branches C G) (hb : ¬ P.usesMin C U) :
    (∑ t, P.frameMass C U t*frameSquare G P U (P.frame C U t)) ≤
      2*(C.axial_factor*(2*P.radius+1)*P.facesum U) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : P.FrameTag) _ =>
    show P.frameMass C U t*frameSquare G P U (P.frame C U t) ≤
      P.frameMass C U t*(2*(C.axial_factor*(2*P.radius+1)*P.facesum U)) from by
        by_cases ht : P.frameMass C U t=0
        · simp [ht]
        · exact mul_le_mul_of_nonneg_left (supported_frameSquare G P C U hb t ht)
            (frameMass_nonneg G P C U t))
  rwa [← Finset.sum_mul,P.frameMass_sum h,one_mul] at hh

variable {c f : Side} (S : StepData c f)

omit P in
theorem likelihood_frame_supported (U : Config G f) (t : S.Choices)
    (ht : S.likelihood U t ≠ 0) (x : Site c) :
    S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (t.1 x) ≠ 0 := by
  have hh := (mul_ne_zero_iff.mp ht).1
  exact (Finset.prod_ne_zero_iff.mp hh) x (Finset.mem_univ x)

omit P in
theorem likelihood_fallback_square (U : Config G f) (t : S.Choices)
    (ht : S.likelihood U t ≠ 0) (x : Site c)
    (hb : ¬ S.patch.usesMin S.kernel (expandAt (S.ratio.embed x) U)) :
    frameSquare G S.patch (expandAt (S.ratio.embed x) U) (S.frames U t.1 x) ≤
      2*(S.kernel.axial_factor*(2*S.patch.radius+1)*
        S.patch.facesum (expandAt (S.ratio.embed x) U)) :=
  supported_frameSquare G S.patch S.kernel _ hb _ (likelihood_frame_supported G S U t ht x)

end UnifiedTheory.Clay.YangMills.ExternalEligibleFrameEnergy
