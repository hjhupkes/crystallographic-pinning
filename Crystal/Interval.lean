import Crystal.Continuum

/-! Sliding a supersolution above a subsolution at an intermediate detuning. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {p q d a b r : ℝ} {u v : ℝ → ℝ}

theorem Wave.translated (h : Wave p q a d u) (s : ℝ) :
    Wave p q a d (fun t => u (s+t)) := by
  refine ⟨fun _ => h.range _,fun _ _ hle => h.mono (by linarith),
    h.left.comp (tendsto_atBot_add_const_left atBot s tendsto_id),
    h.right.comp (tendsto_atTop_add_const_left atTop s tendsto_id),?_⟩
  intro t
  simpa only [← add_assoc,← add_sub_assoc] using h.eq (s+t)

namespace Continuum

theorem residual (h : Wave p q a d u) (b t : ℝ) :
    normal p q b d u t = u t*(1-u t)*(a-b) := by
  unfold normal f
  have he := h.eq t
  unfold f at he
  linear_combination he

theorem compare (hd : 0 < d) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hu : Wave p q a d u) (hv : Wave p q r d v) (ha : a ≤ b) (hr : b ≤ r) :
    ∃ w, Wave p q a d w ∧ (∀ t, normal p q b d w t ≤ 0) ∧ v ∈ subFamily p q b d w := by
  let c := min b (1-b) / 2
  have hc : 0 < c := half_pos (lt_min hb.1 (sub_pos.mpr hb.2))
  have hc₁ : 2*c ≤ b := by unfold c; linarith [min_le_left b (1-b)]
  have hc₂ : 2*c ≤ 1-b := by unfold c; linarith [min_le_right b (1-b)]
  obtain ⟨l,hl⟩ := (hv.left.eventually (gt_mem_nhds (show 0 < c/4 by positivity))).exists
  obtain ⟨s,hs⟩ := (hu.right.eventually (lt_mem_nhds (show 1-c/4 < 1 by linarith))).exists
  let w := fun t => u (s-l+t)
  have hw : Wave p q a d w := hu.translated _
  have hsup (t : ℝ) : normal p q b d w t ≤ 0 := by
    rw [residual hw]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw.range t).1 (sub_nonneg.mpr (hw.range t).2)) (sub_nonpos.mpr ha)
  have hsub (t : ℝ) : 0 ≤ normal p q b d v t := by
    rw [residual hv]
    exact mul_nonneg (mul_nonneg (hv.range t).1 (sub_nonneg.mpr (hv.range t).2)) (sub_nonneg.mpr hr)
  refine ⟨w,hw,hsup,?_,hsub⟩
  have hsec (t : ℝ) (h : w t < v t) : f b (v t) - f b (w t) ≤ -c*(v t-w t) := by
    rcases le_total t l with htl|hlt
    · exact left_secant ⟨hb.1.le,hb.2.le⟩ hc hc₁ h ((hv.mono htl).trans hl.le)
    · exact right_secant ⟨hb.1.le,hb.2.le⟩ hc hc₂ h
        (hs.le.trans (hu.mono (show s ≤ s-l+t by linarith)))
  let z (t : ℝ) := v t - w t
  let m := ⨆ t, z t
  have hbd : BddAbove (Set.range z) := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (sub_le_self _ (hw.range t).1).trans (hv.range t).2
  have hz (t : ℝ) : z t ≤ m := le_ciSup hbd _
  intro t
  by_contra! h
  have hm := (sub_pos.mpr h).trans_le (hz t)
  have hγ : 0 < 4*d+c := by positivity
  have hmax : m ≤ 4*d*m/(4*d+c) := by
    apply ciSup_le
    intro k
    by_cases hk : w k < v k
    · have h₀ := hsub k
      have h₁ := hsup k
      unfold normal at h₀ h₁
      have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (hz (k+p)) (hz (k-p))) (add_le_add (hz (k+q)) (hz (k-q)))) hd.le
      apply (le_div_iff₀ hγ).mpr
      unfold z at hh ⊢
      linarith only [hsec k hk,hh,h₀,h₁]
    · exact le_trans (sub_nonpos.mpr (le_of_not_gt hk)) (by positivity)
  linarith only [(le_div_iff₀ hγ).mp hmax,mul_pos hc hm]

theorem between (hd : 0 < d) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hu : Wave p q a d u) (hv : Wave p q r d v) (ha : a ≤ b) (hr : b ≤ r) :
    ∃ W, Wave p q b d W := by
  obtain ⟨w,hw,hs,hsub⟩ := compare hd hb hu hv ha hr
  obtain ⟨W,⟨hW,hm,he⟩,hle,hge⟩ := greatest_subsolution p q hd b hw.mono hw.range hs
  exact ⟨W,hW,hm,tendsto_of_tendsto_of_tendsto_of_le_of_le hv.left hw.left (hge v hsub) hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hv.right hw.right (hge v hsub) hle,he⟩

end Continuum

theorem pinSet_interval (hd : 0 < d) (hn : 0 < p^2+q^2) :
    pinSet p q d = Set.Icc (lower p q d) (upper p q d) := by
  ext b
  constructor
  · intro hb
    exact ⟨csInf_le (s := pinSet p q d) ⟨0,fun _ ha => ha.1.1⟩ hb,
      le_csSup (pinSet_bounded _ _ _) hb⟩
  rintro ⟨ha,hr⟩
  have hL := lower_mem hd hn
  have hR := upper_mem hd hn
  rw [pinSet_open_range hd hn] at hL hR ⊢
  obtain ⟨hl,u,hu⟩ := hL
  obtain ⟨hr',v,hv⟩ := hR
  have hb : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hl.1.trans_le ha,hr.trans_lt hr'.2⟩
  exact ⟨hb,Continuum.between hd hb hu hv ha hr⟩

end Crystal
