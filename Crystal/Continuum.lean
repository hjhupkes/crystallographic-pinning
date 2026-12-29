import Crystal.Attainment

/-! Perron construction on the full real line. All positive real translations
are used in the monotonicity argument. No profile continuity is required. -/
set_option autoImplicit false
noncomputable section
namespace Crystal.Continuum
open Filter
open scoped Topology
variable {p q d a b : ℝ} {u v : ℝ → ℝ}

def normal (p q b d : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  d*(u (t+p) + u (t-p) + u (t+q) + u (t-q) - 4*u t) + f b (u t)

def subFamily (p q : ℝ) (b d : ℝ) (u : ℝ → ℝ) :=
  {v : ℝ → ℝ | (∀ n, v n ≤ u n) ∧ ∀ n, 0 ≤ normal p q b d v n}

def siteTest (p q : ℝ) (b d : ℝ) (u : ℝ → ℝ) (n : ℝ) (x : ℝ) :=
  d*(u (n+p) + u (n-p) + u (n+q) + u (n-q) - 4*x) + f b x

theorem siteTest_mono (p q : ℝ) (b : ℝ) (hd : 0 ≤ d)
    (huv : ∀ i, u i ≤ v i) (n : ℝ) (x : ℝ) :
    siteTest p q b d u n x ≤ siteTest p q b d v n x := by
  unfold siteTest
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (add_le_add (add_le_add (add_le_add (huv _) (huv _)) (huv _)) (huv _)) _) hd) _

theorem greatest_subsolution (p q : ℝ) (hd : 0 < d) (b : ℝ)
    (hm : Monotone u) (hr : ∀ n, u n ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ n, normal p q b d u n ≤ 0) :
    ∃ w, ((∀ t, w t ∈ Set.Icc (0:ℝ) 1) ∧ Monotone w ∧ ∀ t, normal p q b d w t = 0) ∧ (∀ n, w n ≤ u n) ∧
      ∀ v ∈ subFamily p q b d u, ∀ n, v n ≤ w n := by
  let S := subFamily p q b d u
  let w (n : ℝ) := ⨆ v : S, v.val n
  have hz : (fun _ => (0:ℝ)) ∈ S := by
    refine ⟨fun i => (hr i).1,fun i => ?_⟩
    simp [normal,f]
  have : Nonempty S := ⟨⟨_,hz⟩⟩
  have hle (n : ℝ) : w n ≤ u n := ciSup_le fun v => v.property.1 n
  have hall (v : ℝ → ℝ) (hv : v ∈ S) (n : ℝ) : v n ≤ w n := by
    have H : BddAbove (Set.range fun v : S => v.val n) := by
      refine ⟨u n,?_⟩
      rintro _ ⟨v,rfl⟩
      exact v.property.1 n
    exact le_ciSup H ⟨v,hv⟩
  have hcont (n : ℝ) : Continuous (siteTest p q b d w n) := by unfold siteTest f; fun_prop
  have hsub : w ∈ S := by
    refine ⟨hle,fun n => ?_⟩
    by_contra! h
    change siteTest p q b d w n (w n) < 0 at h
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
      (((hcont n).tendsto (w n)).eventually (gt_mem_nhds h))
    obtain ⟨v,hv⟩ := exists_lt_of_lt_ciSup (f := fun v : S => v.val n)
      (show w n - δ < w n from sub_lt_self _ hδ)
    have h₀ : siteTest p q b d w n (v.val n) < 0 := by
      apply hh
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [hv,hδ,hall _ v.property n]
    exact h₀.not_ge ((v.property.2 n).trans
      (siteTest_mono p q b hd.le (hall _ v.property) _ _))
  have hmono : Monotone w := by
    intro n m hnm
    let s := m-n
    let y := fun i => w (i-s)
    have hy : y ∈ S := by
      refine ⟨fun i => (hle _).trans (hm (show i-s ≤ i by unfold s; linarith)),fun i => ?_⟩
      simpa only [normal,y,show i-s+p=i+p-s by ring,show i-s-p=i-p-s by ring,
        show i-s+q=i+q-s by ring,show i-s-q=i-q-s by ring] using hsub.2 (i-s)
    simpa only [y,s,sub_sub_cancel] using hall y hy m
  refine ⟨w,⟨fun n => ⟨hall _ hz n,(hle n).trans (hr n).2⟩,hmono,?_⟩,hle,hall⟩
  intro n
  apply le_antisymm _ (hsub.2 n)
  by_contra! hh
  have hs : w n < u n := by
    apply lt_of_le_of_ne (hle n)
    intro e
    have ht := siteTest_mono p q b hd.le hle n (w n)
    exact hh.not_ge (ht.trans (by rw [e]; exact he n))
  change 0 < siteTest p q b d w n (w n) at hh
  have hneigh := (((hcont n).tendsto (w n)).eventually (lt_mem_nhds hh)).and (gt_mem_nhds hs)
  obtain ⟨t,ht,ht',htu⟩ := ((eventually_mem_nhdsWithin (a := w n) (s := Set.Ioi (w n))).and
    (hneigh.filter_mono nhdsWithin_le_nhds)).exists
  have hlt : w n < t := ht
  let z := Function.update w n t
  have hwz (i : ℝ) : w i ≤ z i := by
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
      apply le_trans _ (siteTest_mono p q b hd.le hwz i (z i))
      by_cases h : i = n
      · simpa [z,h] using ht'.le
      · rw [show z i = w i by simp [z,h]]
        exact hsub.2 i
  exact hlt.not_ge (by simpa [z] using hall z hz' n)

end Crystal.Continuum
