import Crystal.Direction
import Crystal.Sliding

/-! A uniform one-sided jump from isolation and a barrier at a limiting front. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

/-- A comparison family close to the high end of a limiting transition.
Only a single phase below U is needed. -/
structure Barrier (M : Frame) (a d : ℝ) (U : ℤ → ℝ) (core : Finset ℤ)
    (ρ : ℝ) where
  V : ℝ → ℤ → ℝ
  ε : ℝ
  κ : ℝ
  step : 0 < ε
  margin : 0 < κ
  close : ∀ x n, |V x n - U n| < ρ
  uniform : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ x y, |x-y| < η → ∀ n, |V x n - V y n| < δ
  strict : ∀ t z, residual M a d (fun i => V (ε*i.2+t) i.1) z ≤ -κ
  right : ∀ n ∈ core, ∀ x, 1 ≤ x → U n < V x n
  left : ∀ n ∈ core, V (-1) n < U n

def HasBarriers (M : Frame) (a d : ℝ) : Prop :=
  ∀ X Q U, Transition M a d X Q U → ∀ core : Finset ℤ, core.Nonempty →
    ∀ ρ : ℝ, 0 < ρ → Nonempty (Barrier M a d U core ρ)

def OneSidedJump (M : Frame) (d : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ < δ →
    upper (M.p+γ*M.r) (M.q+γ*M.s) d ≤ edge M d - δ

variable {M : Frame} {a d : ℝ}

/-- The cubic is decreasing on the whole left tail, including negative values. -/
theorem cubic_left (ha : a ∈ Set.Icc (0:ℝ) 1) {x y : ℝ} (h : x ≤ y) (hy : y ≤ a/4) :
    f a y ≤ f a x := by
  have hsum : (1+a)*(x+y) ≤ a := by
    calc
      _ ≤ (1+a)*(a/2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith [ha.1])
      _ ≤ a := by nlinarith [ha.1,ha.2]
  have hq : -y*y - x*y - x*x + (1+a)*(x+y) - a ≤ 0 := by
    nlinarith only [hsum,sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  apply sub_nonpos.mp
  unfold f
  convert mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr h) using 1
  ring

theorem cubic_right (ha : a ∈ Set.Icc (0:ℝ) 1) {x y : ℝ} (h : x ≤ y)
    (hx : 1 - (1-a)/4 ≤ x) : f a y ≤ f a x := by
  have hh := cubic_left (a := 1-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩
    (show 1-y ≤ 1-x by linarith) (by linarith)
  rw [reflection,reflection,sub_sub_cancel] at hh
  exact neg_le_neg_iff.mp hh

/-- The order conditions (7.2) and the residual bound (7.3). -/
structure SlideData (M : Frame) (a d : ℝ) (U : ℤ → ℝ) (J : Finset ℤ)
    (δ ε κ : ℝ) (H : ℝ → ℤ → ℝ) : Prop where
  step : 0 < ε
  margin : 0 < κ
  close : ∀ y i, |H y i - U i| < δ
  right : ∀ i ∈ J, ∀ y, 1 ≤ y → U i < H y i
  uniform : ∀ b : ℝ, 0 < b → ∃ η : ℝ, 0 < η ∧
    ∀ x y, |x-y| < η → ∀ i, |H x i - H y i| < b
  strict : ∀ t z, residual M a d (fun i => H (ε*i.2+t) i.1) z ≤ -κ

/-- Proposition 7.1. Choose the interval and the tolerance before H.
The first conclusion is the assertion of Lemma 7.4. -/
theorem Transition.sliding (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (1/2:ℝ) 1) {X : Field} {Q U : ℤ → ℝ}
    (ht : Transition M a d X Q U) :
    ∃ (l r : ℤ) (δ : ℝ), 0 ∈ Finset.Icc l r ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ε κ H, SlideData M a d U (Finset.Icc l r) δ ε κ H →
        (∀ᶠ t : ℝ in atTop, ∀ z, X z ≤ H (ε*z.2+t) z.1) ∧
        ∀ t : ℝ, ∀ z, X z ≤ H (ε*z.2+t) z.1 := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hi : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha0.le,ha.2⟩
  have ha1 : a < 1 := by
    obtain ⟨j,hj⟩ := (ht.high.toProfile.both_signs hm hd
      ⟨0,1,(ht.interlace 0).trans_lt (ht.gap 1)⟩).2
    exact hj.trans_le (ht.high.range j).2
  obtain ⟨l,hl⟩ := eventually_atBot.mp (ht.high.left.eventually
    (gt_mem_nhds (show 0 < a/4 by linarith)))
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.high.right.eventually
    (lt_mem_nhds (show 1-(1-a)/8 < 1 by linarith)))
  let core := Finset.Icc (min 0 l) (max 0 r)
  have hh : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ n ∈ core, δ < U n - Q n := by
    rw [eventually_all_finset]
    exact fun i _ => gt_mem_nhds (sub_pos.mpr (ht.gap i))
  obtain ⟨δ,hδ,hd₁,hgap⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    (((show ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t < (1-a)/8 from gt_mem_nhds (by linarith)).and hh).filter_mono
      nhdsWithin_le_nhds)).exists
  have hd₂ : δ < (1-a)/8 := hd₁
  refine ⟨min 0 l,max 0 r,δ,Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩,
    hδ,by linarith,?_⟩
  intro ε κ H B
  have habove : ∀ n ∈ core, ∃ b, Q n < b ∧ ∀ x, b ≤ H x n := by
    intro n hn
    exact ⟨U n - δ,by linarith [hgap n hn],fun x => by linarith [(abs_lt.mp (B.close x n)).1]⟩
  have hright : ∀ n ∈ core, ∀ x, 1 ≤ x → U n ≤ H x n :=
    fun n hn x hx => (B.right n hn x hx).le
  have hv : ∀ x n, H x n ∈ Set.Icc (-1:ℝ) 2 := by
    intro x n
    constructor <;> linarith [abs_lt.mp (B.close x n),(ht.high.range n).1,(ht.high.range n).2]
  have htail : ∀ n ∉ core, ∀ m x, H x n < X (n,m) →
      f a (X (n,m)) ≤ f a (H x n) := by
    intro n hn m x h
    rcases le_total n l with hnl|hln
    · exact cubic_left hi h.le ((ht.bounds n m).2.trans (hl n hnl).le)
    have hnr : r ≤ n := by
      simp only [core,Finset.mem_Icc] at hn
      omega
    exact cubic_right hi h.le (by linarith only [hd₂,hr n hnr,(abs_lt.mp (B.close x n)).1])
  exact ⟨slide_start hd B.margin B.step ht.eq (fun z => (ht.range z).2)
    (fun n m => (ht.bounds n m).2) ht.left (V := H) hv B.strict core habove hright htail,
    slide_family hd B.margin B.step hi ht.eq (fun z => (ht.range z).1)
      (fun z => (ht.range z).2) (fun n m => (ht.bounds n m).2) ht.left
      (V := H) hv B.uniform B.strict core habove hright htail⟩

theorem exclude_layer (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (1/2:ℝ) 1) (hb : HasBarriers M a d)
    {X : Field} {Q U : ℤ → ℝ} (ht : Transition M a d X Q U) : False := by
  obtain ⟨l,r,δ,h₀,hδ,_,hs⟩ := ht.sliding hm hd ha
  obtain ⟨B⟩ := hb X Q U ht _ ⟨0,h₀⟩ δ hδ
  have hall := (hs B.ε B.κ B.V ⟨B.step,B.margin,B.close,B.right,B.uniform,B.strict⟩).2
  apply (B.left 0 h₀).not_ge
  apply le_of_tendsto (ht.right 0)
  exact Eventually.of_forall fun m => by simpa using hall (-1 - B.ε*m) (0,m)

/-- Proposition 2.5. The failure of a one-sided gap produces a transition.
Lemma 6.1 selects one common subsequence of the centred profiles. -/
theorem extract_transition (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d) (hn : ¬ OneSidedJump M d) :
    ∃ X Q U, Transition M (edge M d) d X Q U := by
  unfold OneSidedJump at hn
  push Not at hn
  let δ (i : ℕ) : ℝ := (1/((i:ℝ)+1))/4
  have hp (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  choose G hG hG' hupper using fun i => hn (δ i) (hp i)
  have hex (i : ℕ) : ∃ t ∈ pinSet (M.p+G i*M.r) (M.q+G i*M.s) d, edge M d - δ i < t := by
    apply exists_lt_of_lt_csSup _ (hupper i)
    by_contra! h
    have hu := hupper i
    unfold upper at hu
    rw [h,Real.sSup_empty] at hu
    have he : δ i ≤ 1/4 := by
      unfold δ
      gcongr
      exact div_le_self (by norm_num) (by simp)
    linarith [edge_ge M hd]
  choose A ha hlo using hex
  choose φ hφ using fun i => (ha i).2
  obtain ⟨b,hb',k,hk,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := A) (fun i => (ha i).1)
  have heg : edge M d ≤ b := by
    have hh := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := edge M d)).sub (hδ.comp hk.tendsto_atTop)) hlim
      (Eventually.of_forall fun i => (hlo (k i)).le)
    simpa using hh
  have hA : b ∈ Set.Icc (1/2:ℝ) 1 := ⟨(edge_ge M hd).trans heg,hb'.2⟩
  have hg := squeeze_zero' (Eventually.of_forall fun i => (hG i).le)
    (Eventually.of_forall fun i => (hG' i).le) hδ
  let Z := fun i (z : Site) => φ i (z.1 + G i*z.2)
  have ht (i : ℕ) : Tilt M (A i) d (G i) (Z i) := (hφ i).tilt (hG i)
  obtain ⟨X,_,_,_,_,_,hx,hb₀,hmon⟩ := layers_of_tilts (Z := Z ∘ k)
    hlim (hg.comp hk.tendsto_atTop) (fun i => hG (k i)) (fun i => ht (k i))
  have heq : b = edge M d := by
    let l : Level := ⟨1/4,by constructor <;> norm_num⟩
    exact le_antisymm (layer_edge_bound hm hd hA (hx l) (hb₀ l).1 (hb₀ l).2) heg
  subst b
  obtain ⟨b,Q,U,h⟩ := persistent_variation hm hd hA hi hx hb₀ hmon
  exact ⟨X b,Q,U,h⟩

theorem edge_range (M : Frame) (hd : 0 < d) : edge M d ∈ Set.Icc (1/2:ℝ) 1 := by
  have h : 1/2 ∈ pinSet M.p M.q d := ⟨by constructor <;> norm_num,
    (integer_wave_iff M _ d).mpr (balanced_front M hd)⟩
  exact ⟨edge_ge M hd,csSup_le (show (pinSet M.p M.q d).Nonempty from ⟨_,h⟩)
    (fun _ ha => ha.1.2)⟩

theorem one_sided_jump (hm : M.unimodular) (hd : 0 < d)
    (hi : OrderedIsolation M (edge M d) d)
    (hb : HasBarriers M (edge M d) d) : OneSidedJump M d := by
  by_contra hn
  obtain ⟨X,Q,U,h⟩ := extract_transition hm hd hi hn
  exact exclude_layer hm hd (edge_range M hd) hb h

end Crystal
