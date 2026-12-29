import Crystal.Isolation
import Crystal.Balance

/-! The two endpoint jumps at every primitive normal. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {x y a d : ℝ} {φ : ℝ → ℝ}

def lower (x y d : ℝ) := sInf (pinSet x y d)

theorem Wave.reflect (h : Wave x y a d φ) :
    Wave x y (1-a) d (fun t => 1-φ (-t)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t
    constructor <;> linarith [(h.range (-t)).1,(h.range (-t)).2]
  · intro s t hst
    exact sub_le_sub_left (h.mono (neg_le_neg hst)) _
  · simpa only [sub_self,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (h.right.comp tendsto_neg_atBot_atTop)
  · simpa only [sub_zero,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (h.left.comp tendsto_neg_atTop_atBot)
  · intro t
    rw [reflection,sub_sub_cancel,show -(t+x) = -t-x by ring,show -(t+y) = -t-y by ring,
      show -(t-x) = -t+x by ring,show -(t-y) = -t+y by ring]
    linarith only [h.eq (-t)]

theorem reflected {a : ℝ} (h : a ∈ pinSet x y d) : 1-a ∈ pinSet x y d := by
  obtain ⟨ha,φ,hφ⟩ := h
  exact ⟨⟨by linarith [ha.2],by linarith [ha.1]⟩,_,hφ.reflect⟩

theorem lower_eq (x y : ℝ) (hd : 0 < d) : lower x y d = 1 - upper x y d := by
  have hn : (pinSet x y d).Nonempty :=
    ⟨1/2,by constructor <;> norm_num,balanced_wave x y hd⟩
  have hb : BddBelow (pinSet x y d) := ⟨0,fun _ ha => ha.1.1⟩
  unfold lower upper
  apply le_antisymm
  · rw [le_sub_comm]
    apply csSup_le hn
    intro b hb'
    linarith [csInf_le hb (reflected hb')]
  apply le_csInf hn
  intro b hb'
  linarith [le_csSup (pinSet_bounded _ _ _) (reflected hb')]

def unitNormal (p q : ℤ) : ℝ × ℝ :=
  let c := (Real.sqrt ((p:ℝ)^2 + (q:ℝ)^2))⁻¹
  (c*p,c*q)

def UnitDirection (z : ℝ × ℝ) : Prop := z.1^2 + z.2^2 = 1

theorem nearby_parallel {w : ℝ × ℝ} (hw : UnitDirection w) :
    ∀ᶠ z in 𝓝 w, UnitDirection z → w.1*z.2 = w.2*z.1 → z = w := by
  have hc : Continuous (fun z : ℝ × ℝ => w.1*z.1+w.2*z.2) := by fun_prop
  unfold UnitDirection at hw
  filter_upwards [(hc.tendsto w).eventually (lt_mem_nhds
    (by nlinarith : 0 < w.1*w.1+w.2*w.2))] with z hp hz he
  unfold UnitDirection at hz
  have heq : (w.1*z.1+w.2*z.2)^2 = 1 := by
    calc
      _ = (w.1^2+w.2^2)*(z.1^2+z.2^2) - (w.1*z.2-w.2*z.1)^2 := by ring
      _ = 1 := by rw [he,hw,hz]; ring
  have hh : w.1*z.1+w.2*z.2 = 1 := by nlinarith
  apply Prod.ext
  · linear_combination w.1 * hh - w.2 * he - z.1 * hw
  · linear_combination w.2 * hh + w.1 * he - z.2 * hw

/-- The uniform punctured-neighbourhood form of Theorem 1.3. -/
theorem main_theorem (p q : ℤ) (hp : IsCoprime p q) (hd : 0 < d) :
    let w := unitNormal p q
    UnitDirection w ∧ 1/2 < upper w.1 w.2 d ∧ lower w.1 w.2 d < 1/2 ∧
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z in 𝓝 w, UnitDirection z → z ≠ w →
      upper z.1 z.2 d ≤ upper w.1 w.2 d - η ∧ lower w.1 w.2 d + η ≤ lower z.1 z.2 d := by
  obtain ⟨s,r,h⟩ := hp
  let M : Frame := ⟨p,q,-r,s⟩
  have hm : M.unimodular := Or.inl (show p*s-q*(-r)=1 by linarith)
  have hn : 0 < (p:ℝ)^2+(q:ℝ)^2 := by
    have hh : (s:ℝ)*p+(r:ℝ)*q = 1 := by exact_mod_cast h
    by_cases h₁ : (p:ℝ) = 0
    · have h₂ : (q:ℝ) ≠ 0 := by intro e; rw [h₁,e] at hh; norm_num at hh
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  let c := (Real.sqrt ((p:ℝ)^2+(q:ℝ)^2))⁻¹
  have hc : 0 < c := by unfold c; positivity
  let w := unitNormal p q
  have hw : UnitDirection w := by
    change (c*p)^2 + (c*q)^2 = 1
    rw [mul_pow,mul_pow,← mul_add]
    unfold c
    rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  obtain ⟨⟨η,hη,hjump⟩,hpos⟩ := crystallographic_pinning hm hd
  have he : upper w.1 w.2 d = edge M d := upper_scale p q d hc
  have hu : 1/2 < upper w.1 w.2 d := by rw [he]; exact hpos
  refine ⟨hw,hu,by rw [lower_eq _ _ hd]; linarith,η,hη,?_⟩
  filter_upwards [nearby_parallel hw,hjump c hc] with z hz hj hz' hn'
  have hn₁ : M.p*z.2 ≠ M.q*z.1 := by
    intro e
    apply hn' (hz hz' _)
    change c*M.p*z.2 = c*M.q*z.1
    rw [mul_assoc,mul_assoc,e]
  have hb : upper z.1 z.2 d ≤ upper w.1 w.2 d - η := by rw [he]; exact hj hn₁
  exact ⟨hb,by rw [lower_eq _ _ hd,lower_eq _ _ hd]; linarith⟩


def approaches (w : ℝ × ℝ) := 𝓝[{z | UnitDirection z ∧ z ≠ w}] w

theorem approaches_neBot {w : ℝ × ℝ} (hw : UnitDirection w) : (approaches w).NeBot := by
  let z := fun t : ℝ => (((1-t^2)*w.1-2*t*w.2)/(1+t^2),(2*t*w.1+(1-t^2)*w.2)/(1+t^2))
  have hz : Continuous z := by
    unfold z
    fun_prop (disch := intros; positivity)
  have he : z 0 = w := by simp [z]
  unfold UnitDirection at hw
  have ht : Tendsto z (𝓝[>] (0:ℝ)) (approaches w) := by
    unfold approaches
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by rw [← he]; exact (hz.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have hn : (1+t^2) ≠ 0 := by positivity
    constructor
    · unfold UnitDirection z
      dsimp only
      rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 hn)]
      linear_combination (1+t^2)^2 * hw
    · intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [z,div_eq_iff hn] at h₁ h₂
      have he' : 2*t*(w.1^2+w.2^2) = 0 := by linear_combination w.1 * h₂ - w.2 * h₁
      rw [hw] at he'
      linarith
  exact ht.neBot

/-- The strict limsup and liminf inequalities on the punctured unit circle. -/
theorem crystallographic_limits (p q : ℤ) (hp : IsCoprime p q) (hd : 0 < d) :
    let w := unitNormal p q
    limsup (fun z : ℝ × ℝ => upper z.1 z.2 d) (approaches w) < upper w.1 w.2 d ∧
    lower w.1 w.2 d < liminf (fun z : ℝ × ℝ => lower z.1 z.2 d) (approaches w) := by
  let w := unitNormal p q
  obtain ⟨hw,_,_,η,hη,hh⟩ := main_theorem p q hp hd
  have : (approaches w).NeBot := approaches_neBot hw
  have hg : ∀ᶠ z in approaches w, upper z.1 z.2 d ≤ upper w.1 w.2 d - η ∧
      lower w.1 w.2 d + η ≤ lower z.1 z.2 d := by
    unfold approaches
    rw [eventually_nhdsWithin_iff]
    exact hh.mono fun _ h hz => h hz.1 hz.2
  have hb (z : ℝ × ℝ) : 1/2 ∈ pinSet z.1 z.2 d :=
    ⟨by constructor <;> norm_num,balanced_wave _ _ hd⟩
  have hu : (approaches w).IsBoundedUnder (· ≥ ·) (fun z => upper z.1 z.2 d) :=
    ⟨1/2,eventually_map.mpr <| Eventually.of_forall fun z => le_csSup (pinSet_bounded _ _ _) (hb z)⟩
  have hl : (approaches w).IsBoundedUnder (· ≤ ·) (fun z => lower z.1 z.2 d) :=
    ⟨1/2,eventually_map.mpr <| Eventually.of_forall fun z => csInf_le (s := pinSet z.1 z.2 d)
      ⟨0,fun _ ha => ha.1.1⟩ (hb z)⟩
  exact ⟨(limsup_le_of_le hu.isCoboundedUnder_le (hg.mono fun _ h => h.1)).trans_lt
    (sub_lt_self _ hη), (lt_add_of_pos_right _ hη).trans_le
      (le_liminf_of_le hl.isCoboundedUnder_ge (hg.mono fun _ h => h.2))⟩

end Crystal
