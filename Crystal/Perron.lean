import Crystal.Kernel

/-! A greatest subsolution beneath an increasing supersolution is stationary and
increasing. No spectral assumption or attainment of a pointwise supremum is needed. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {M : Frame} {d a b : ℝ} {u v : ℤ → ℝ}

def subFamily (M : Frame) (b d : ℝ) (u : ℤ → ℝ) :=
  {v : ℤ → ℝ | (∀ n, v n ≤ u n) ∧ ∀ n, 0 ≤ normal M.p M.q b d v n}

def siteTest (M : Frame) (b d : ℝ) (u : ℤ → ℝ) (n : ℤ) (x : ℝ) :=
  d*(u (n+M.p) + u (n-M.p) + u (n+M.q) + u (n-M.q) - 4*x) + f b x

theorem siteTest_mono (M : Frame) (b : ℝ) (hd : 0 ≤ d)
    (huv : ∀ i, u i ≤ v i) (n : ℤ) (x : ℝ) :
    siteTest M b d u n x ≤ siteTest M b d v n x := by
  unfold siteTest
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (add_le_add (add_le_add (add_le_add (huv _) (huv _)) (huv _)) (huv _)) _) hd) _

theorem greatest_subsolution (M : Frame) (hd : 0 < d) (b : ℝ)
    (hm : Monotone u) (hr : ∀ n, u n ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ n, normal M.p M.q b d u n ≤ 0) :
    ∃ w, Profile M b d w ∧ (∀ n, w n ≤ u n) ∧
      ∀ v ∈ subFamily M b d u, ∀ n, v n ≤ w n := by
  let S := subFamily M b d u
  let w (n : ℤ) := ⨆ v : S, v.val n
  have hz : (fun _ => (0:ℝ)) ∈ S := by
    refine ⟨fun i => (hr i).1,fun i => ?_⟩
    simp [normal,f]
  have : Nonempty S := ⟨⟨_,hz⟩⟩
  have hle (n : ℤ) : w n ≤ u n := ciSup_le fun v => v.property.1 n
  have hall (v : ℤ → ℝ) (hv : v ∈ S) (n : ℤ) : v n ≤ w n := by
    have H : BddAbove (Set.range fun v : S => v.val n) := by
      refine ⟨u n,?_⟩
      rintro _ ⟨v,rfl⟩
      exact v.property.1 n
    exact le_ciSup H ⟨v,hv⟩
  have hcont (n : ℤ) : Continuous (siteTest M b d w n) := by unfold siteTest f; fun_prop
  have hsub : w ∈ S := by
    refine ⟨hle,fun n => ?_⟩
    by_contra! h
    change siteTest M b d w n (w n) < 0 at h
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
      (((hcont n).tendsto (w n)).eventually (gt_mem_nhds h))
    obtain ⟨v,hv⟩ := exists_lt_of_lt_ciSup (f := fun v : S => v.val n)
      (show w n - δ < w n from sub_lt_self _ hδ)
    have h₀ : siteTest M b d w n (v.val n) < 0 := by
      apply hh
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hv,hδ,hall _ v.property n]
    exact h₀.not_ge ((v.property.2 n).trans
      (siteTest_mono M b hd.le (hall _ v.property) _ _))
  have hmono : Monotone w := by
    apply monotone_int_of_le_succ
    intro n
    let y := fun i => w (i-1)
    have hy : y ∈ S := by
      refine ⟨fun i => (hle _).trans (hm (show i-1 ≤ i by omega)),fun i => ?_⟩
      simpa only [normal,y,show i-1+M.p=i+M.p-1 by omega,show i-1-M.p=i-M.p-1 by omega,
        show i-1+M.q=i+M.q-1 by omega,show i-1-M.q=i-M.q-1 by omega] using hsub.2 (i-1)
    simpa [y] using hall y hy (n+1)
  refine ⟨w,⟨fun n => ⟨hall _ hz n,(hle n).trans (hr n).2⟩,hmono,?_⟩,hle,hall⟩
  intro n
  apply le_antisymm _ (hsub.2 n)
  by_contra! hh
  have hs : w n < u n := by
    apply lt_of_le_of_ne (hle n)
    intro e
    have ht := siteTest_mono M b hd.le hle n (w n)
    exact hh.not_ge (ht.trans (by rw [e]; exact he n))
  change 0 < siteTest M b d w n (w n) at hh
  have hneigh := (((hcont n).tendsto (w n)).eventually (lt_mem_nhds hh)).and (gt_mem_nhds hs)
  obtain ⟨t,ht,ht',htu⟩ := ((eventually_mem_nhdsWithin (a := w n) (s := Set.Ioi (w n))).and
    (hneigh.filter_mono nhdsWithin_le_nhds)).exists
  have hlt : w n < t := ht
  let z := Function.update w n t
  have hwz (i : ℤ) : w i ≤ z i := by
    by_cases h : i = n
    · simpa [z,h] using hlt.le
    · simp [z,h]
  have hz' : z ∈ S := by
    constructor
    · intro i
      by_cases h : i = n
      · simpa [z,h] using htu.le
      · simpa [z,h] using hle i
    · intro i
      apply le_trans _ (siteTest_mono M b hd.le hwz i (z i))
      by_cases h : i = n
      · simpa [z,h] using ht'.le
      · rw [show z i = w i by simp [z,h]]
        exact hsub.2 i
  exact hlt.not_ge (by simpa [z] using hall z hz' n)

/-- A competitor need only be below the front outside a finite set. An
integer translate of the original front covers the remaining sites. -/
theorem Front.no_subsolution (h : Front M a d u) (hm : M.unimodular) (hd : 0 < d)
    (he : a = edge M d) (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : a < b)
    (hsub : ∀ i, 0 ≤ normal M.p M.q b d v i)
    (hbelow : ∀ᶠ i in cofinite, v i ≤ u i) (h1 : ∀ i, v i < 1)
    (h0 : 0 < v 0) : False := by
  let F := (eventually_cofinite.mp hbelow).toFinset
  have ht : ∀ᶠ k : ℤ in atTop, ∀ i ∈ F, v i < u (i+k) := by
    rw [eventually_all_finset]
    intro i _
    exact (h.right.comp (tendsto_atTop_add_const_left atTop i tendsto_id)).eventually
      (lt_mem_nhds (h1 i))
  obtain ⟨k,hk,hk₀⟩ := (ht.and (eventually_ge_atTop (0:ℤ))).exists
  let w := fun i => u (i+k)
  have hv : ∀ i, v i ≤ w i := by
    intro i
    by_cases hi : i ∈ F
    · exact (hk i hi).le
    · exact le_trans (by simpa [F] using hi : v i ≤ u i) (h.mono (by omega))
  have hw (i : ℤ) : normal M.p M.q b d w i ≤ 0 := by
    have hh := h.eq (i+k)
    simp only [normal, f, w, show i+k+M.p=i+M.p+k by omega,show i+k-M.p=i-M.p+k by omega,
      show i+k+M.q=i+M.q+k by omega,show i+k-M.q=i-M.q+k by omega] at hh ⊢
    have hh' := mul_pos (weight_pos (h.interior hm hd (i+k)).1
      (h.interior hm hd (i+k)).2) (sub_pos.mpr hab)
    unfold weight at hh'
    linarith only [hh,hh']
  obtain ⟨U,hU,hUw,hvU⟩ := greatest_subsolution M hd b
    (u := w) (fun _ _ hle => h.mono (add_le_add_left hle _)) (fun _ => h.range _) hw
  have hp := h0.trans_le (hvU v ⟨hv,hsub⟩ 0)
  obtain ⟨j,hj⟩ := ((h.left.comp (tendsto_atBot_add_const_right atBot k tendsto_id)).eventually
    (gt_mem_nhds hp)).exists
  have hf := hU.front hm hd hb ⟨j,0,(hUw j).trans_lt hj⟩
  exact hab.not_ge (he.symm ▸ hf.le_edge hb)

end Crystal
