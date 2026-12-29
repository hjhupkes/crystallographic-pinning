import Crystal.Tails
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter BoundedContinuousFunction Complex
open scoped Topology
variable {M : Frame} {a d : ℝ} {v w : CS}

variable {c δ : ℝ} {F : Finset ℤ}

structure Control (a c δ : ℝ) (U : CS) (F : Finset ℤ) : Prop where
  pos : 0 < c
  rad : 0 < δ
  real : ∀ i, (U i).im = 0
  sec : ∀ i ∉ F, ∀ z w : ℂ, ‖z-U i‖ ≤ δ → ‖w-U i‖ ≤ δ →
    ‖slopeC a z w + 1‖ ≤ 1-c

def WithinTail (δ : ℝ) (U : CS) (F : Finset ℤ) (v : CS) :=
  ∀ i ∉ F, ‖v i-U i‖ ≤ δ

variable {U : CS}

theorem Control.mono (h : Control a c δ U F) {G : Finset ℤ} (hg : F ⊆ G) :
    Control a c δ U G :=
  ⟨h.pos,h.rad,h.real,fun i hi => h.sec i (fun hh => hi (hg hh))⟩

theorem Front.control {u : ℤ → ℝ} (h : Front M a d u) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c δ : ℝ, ∃ F : Finset ℤ, Control a c δ (embed h.bundle) F := by
  let c := min a (1-a)/2
  have hc : 0 < c := div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  let f := fun p : ℂ × ℂ => ‖slopeC a p.1 p.2 + 1‖
  have hf : Continuous f := by unfold f slopeC; fun_prop
  have hl : f (0,0) < 1-c := by
    simp only [f,slopeC,neg_zero,mul_zero,sub_zero,add_zero,zero_sub]
    rw [← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ha.2])]
    unfold c
    linarith [min_le_left a (1-a),ha.1]
  have hr : f (1,1) < 1-c := by
    have hh : f (1,1) = ‖(a:ℂ)‖ := by unfold f slopeC; congr 1; ring
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.1]
    unfold c
    linarith [min_le_right a (1-a),ha.2]
  obtain ⟨l,hl',hl''⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (0,0)))
    (1-c-f (0,0)) (by linarith)
  obtain ⟨r,hr',hr''⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (1,1)))
    (1-c-f (1,1)) (by linarith)
  let δ := min l r / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hu : ∀ᶠ i in cofinite, dist (embed h.bundle i) 0 < δ ∨ dist (embed h.bundle i) 1 < δ := by
    rw [Int.cofinite_eq,eventually_sup]
    have h₀ := (Complex.continuous_ofReal.tendsto 0).comp h.left
    have h₁ := (Complex.continuous_ofReal.tendsto 1).comp h.right
    rw [Complex.ofReal_zero] at h₀
    rw [Complex.ofReal_one] at h₁
    exact ⟨(Metric.tendsto_nhds.mp h₀ δ hd).mono fun _ e => Or.inl e,
      (Metric.tendsto_nhds.mp h₁ δ hd).mono fun _ e => Or.inr e⟩
  let F := (eventually_cofinite.mp hu).toFinset
  refine ⟨c,δ,F,hc,hd,fun i => Complex.ofReal_im _,?_⟩
  intro i hi z w hz hw
  change f (z,w) ≤ _
  have aux (b : ℂ) (hb : dist (embed h.bundle i) b < δ) :
      dist (z,w) (b,b) < 2*δ := by
    rw [Prod.dist_eq,max_lt_iff]
    rw [← dist_eq_norm] at hz hw
    constructor <;> linarith [dist_triangle z (embed h.bundle i) b,dist_triangle w (embed h.bundle i) b]
  have hhi : dist (embed h.bundle i) 0 < δ ∨ dist (embed h.bundle i) 1 < δ := by
    by_contra hn
    exact hi ((eventually_cofinite.mp hu).mem_toFinset.mpr hn)
  rcases hhi with e|e
  · have hh := hl'' ((aux 0 e).trans_le (show 2*δ ≤ l by unfold δ; linarith [min_le_left l r]))
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  · have hh := hr'' ((aux 1 e).trans_le (show 2*δ ≤ r by unfold δ; linarith [min_le_right l r]))
    rw [Real.dist_eq,abs_lt] at hh
    linarith


theorem Control.contract (h : Control a c δ U F) (hd : 0 < d)
    (hv : Zeros M a d v) (hw : Zeros M a d w) (tv : WithinTail δ U F v)
    (tw : WithinTail δ U F w) {i : ℤ} (hi : i ∉ F) {b : ℝ}
    (hp : ‖(v-w) (i+M.p)‖ ≤ b) (hn : ‖(v-w) (i-M.p)‖ ≤ b)
    (hq : ‖(v-w) (i+M.q)‖ ≤ b) (hm : ‖(v-w) (i-M.q)‖ ≤ b) :
    (4*d+c)*‖(v-w) i‖ ≤ 4*d*b := by
  have hh := h.sec i hi _ _ (tv i hi) (tw i hi)
  have he : 4*d+c ≤ ‖4*(d:ℂ)-slopeC a (v i) (w i)‖ := by
    have hr := (Complex.re_le_norm _).trans hh
    simp only [Complex.add_re,Complex.one_re] at hr
    apply le_trans _ (Complex.re_le_norm _)
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [← norm_mul,hv.diff hw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  rw [show 4*d*b = d*(b+b+b+b) by ring]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add hp hn)) hq)) hm)

theorem Control.compare (h : Control a c δ U F) (hd : 0 < d)
    (hv : Zeros M a d v) (hw : Zeros M a d w) (tv : WithinTail δ U F v)
    (tw : WithinTail δ U F w) {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ i ∈ F, dist (v i) (w i) ≤ b) : dist v w ≤ b := by
  rw [dist_eq_norm]
  by_contra! he
  have hc := h.pos
  have hh : 0 < 4*d+c := by positivity
  let m := 4*d*‖v-w‖/(4*d+c)
  have hm : m < ‖v-w‖ := (div_lt_iff₀ hh).mpr (by nlinarith [mul_pos (hb.trans_lt he) hc])
  apply (max_lt he hm).not_ge
  apply (BoundedContinuousFunction.norm_le (hb.trans (le_max_left ..))).mpr
  intro i
  by_cases hi : i ∈ F
  · have hh' := hF i hi
    rw [dist_eq_norm] at hh'
    exact le_trans hh' (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  unfold m
  rw [le_div_iff₀ hh,mul_comm]
  exact h.contract hd hv hw tv tw hi ((v-w).norm_coe_le_norm _) ((v-w).norm_coe_le_norm _)
    ((v-w).norm_coe_le_norm _) ((v-w).norm_coe_le_norm _)

theorem Control.sign (h : Control a c δ U F) (hd : 0 < d)
    (hv : Zeros M a d v) (tv : WithinTail δ U F v)
    (hp : ∀ i ∈ F, 0 ≤ (v i).im) : ∀ i, 0 ≤ (v i).im := by
  let V := (realPart v)
  let W := (imagPart v)
  let A : Space ℝ := -(3:ℝ) • (V*V) + W*W + (2*(1+a)) • V - constSeq ℝ a
  have he (i : ℤ) : A i = imPotential a (v i) := by
    change -(3:ℝ)*((v i).re*(v i).re)+(v i).im*(v i).im + 2*(1+a)*(v i).re - constSeq ℝ a i = _
    simp [imPotential,slopeC,mul_re]
    ring
  have hl : lin M d A W = 0 := by
    apply BoundedContinuousFunction.ext
    intro i
    rw [lin_apply,he]
    exact hv.imag i
  have hh (i : ℤ) (hi : 0 < (-W) i) : A i ≤ -c := by
    have hn : i ∉ F := fun e => (hp i e).not_gt (neg_pos.mp hi)
    have hu : star (U i) = U i := by apply Complex.ext <;> simp [h.real]
    have hm : ‖star (v i) - U i‖ ≤ δ := by
      rw [← hu,← star_sub,norm_star]
      exact tv i hn
    have hb := (Complex.re_le_norm _).trans (h.sec i hn _ _ (tv i hn) hm)
    rw [Complex.add_re,Complex.one_re] at hb
    rw [he,imPotential]
    linarith
  have hk := kernel_comparison hd h.pos (v := -W) (M := M) (by rw [map_neg,hl,neg_zero]) hh
  exact fun i => neg_nonpos.mp (hk i)

end Crystal
