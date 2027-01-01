import WilsonPaceFace

/-! A finite list of rational certificates suffices. Rounding the new
clock up to a whole number of blocks never requires a divisible mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

def PaceLink (H J : ℝ) : Prop :=
  ∀ (X : Boxes) (n k : ℕ), PaceMove n k → defect X n ≤ H → defect X (n+k) ≤ J

theorem pace_cert {H J : ℝ} (u c v d w e x r : ℝ)
    (ok : PaceCap H u c ∧ PaceCap (paceBound H u c) v d ∧
      PaceCap (paceBound (paceBound H u c) v d) w e ∧
      Safe (paceBound (paceBound (paceBound H u c) v d) w e) x ∧
      0 < x ∧ 0 < r ∧ x ≤ r^9 ∧ 10*x*r ≤ 2 ∧ 0 ≤ J ∧ 2*r*x ≤ J + J^2/2) :
    PaceLink H J := by
  intro X n k hm h
  obtain ⟨h₁,h₂,h₃,h₄,hx,hr,hp,hs,hJ,he⟩ := ok
  have hn := hm.1
  have hu : 0 < 2*n := by omega
  have hv : 0 < 2*(n+k) := by omega
  have ha := pace_face X hm hu hu h₁ h
  have hb := pace_face X hm hu hv h₂ ha
  have hc := pace_face X hm hv hv h₃ hb
  exact pace_clock _ hm.2.2.1 hx (pace_tail _ _ h₄ hc) hr hp hs hJ he

def PacePath (j : ℕ) (H J : ℝ) : Prop :=
  ∀ n : ℕ, 6400 ≤ n →
    ∃ m : ℕ, n ≤ m ∧ 800^j*m ≤ 889^j*n ∧ ∀ X : Boxes, defect X n ≤ H → defect X m ≤ J

theorem pace_end {J H : ℝ} (h : H ≤ J) : PacePath 0 H J := by
  intro n _
  exact ⟨n,le_rfl,by simp,fun _ hn => hn.trans h⟩

theorem pace_ceil {n : ℕ} (hn : 6400 ≤ n) : PaceMove n ((n+8)/9) := by
  unfold PaceMove
  omega

theorem pace_prepend {H I J : ℝ} {j : ℕ} (h : PaceLink H I) (g : PacePath j I J) :
    PacePath (j+1) H J := by
  intro n hn
  let k := (n+8)/9
  have hm : PaceMove n k := pace_ceil hn
  obtain ⟨m,hl,hu,he⟩ := g (n+k) (by omega)
  refine ⟨m,by omega,?_,fun X hh => he X (h X n k hm hh)⟩
  have hd : 800*(n+k) ≤ 889*n := by have := hm.2.2.2; omega
  calc
    _ = 800*(800^j*m) := by ring
    _ ≤ 800*(889^j*(n+k)) := Nat.mul_le_mul_left _ hu
    _ = 889^j*(800*(n+k)) := by ring
    _ ≤ 889^j*(889*n) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

theorem pace_finish {H J : ℝ} {j R : ℕ} (h : PacePath j H J)
    (hR : 889^j ≤ 800^j*R) {n : ℕ} (hn : 6400 ≤ n) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ R*n ∧ ∀ X : Boxes, defect X n ≤ H → defect X m ≤ J := by
  obtain ⟨m,hl,hu,he⟩ := h n hn
  refine ⟨m,hl,?_,he⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (800:ℕ)^j)
  exact hu.trans ((Nat.mul_le_mul_right n hR).trans_eq (mul_assoc _ _ _))

end UnifiedTheory.Clay.YangMills.WilsonBox
end
