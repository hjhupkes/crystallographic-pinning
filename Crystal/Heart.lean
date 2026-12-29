import Crystal.Reduce
import Mathlib.Topology.Perfect

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Module
open scoped Topology
variable {K S : Set CS} {p : CS} {F : Finset ℤ}

def heart (K : Set CS) : Set CS :=
  {p | ∃ S : Set CS, S ⊆ K ∧ Preperfect S ∧ p ∈ S}

theorem heart_sub (K : Set CS) : heart K ⊆ K := by
  rintro p ⟨S,hS,_,hp⟩
  exact hS hp

theorem heart_acc (K : Set CS) : Preperfect (heart K) := by
  rw [preperfect_iff_nhds]
  rintro p ⟨S,hS,ha,hp⟩ U hU
  obtain ⟨q,⟨hq,hq'⟩,hne⟩ := preperfect_iff_nhds.mp ha p hp U hU
  exact ⟨q,⟨hq,S,hS,ha,hq'⟩,hne⟩

theorem heart_compact (hk : IsCompact K) : IsCompact (heart K) := by
  apply hk.of_isClosed_subset _ (heart_sub K)
  apply isClosed_of_closure_subset
  exact fun _ hp => ⟨closure (heart K),closure_minimal (heart_sub K) hk.isClosed,
    (heart_acc K).perfect_closure.acc,hp⟩

theorem disk_mem {g : ℂ → CS} {z : ℂ} (ha : AnalyticAt ℂ g z)
    (hk : ∀ᶠ t in 𝓝 z, g t ∈ K) {U : Set ℂ} (hu : U ∈ 𝓝 z) (hi : Set.InjOn g U) :
    ∀ᶠ t in 𝓝 z, g t ∈ heart K := by
  obtain ⟨V,hV,hopen,hz⟩ := mem_nhds_iff.mp
    (hk.and (ha.eventually_analyticAt.and (show ∀ᶠ t in 𝓝 z, t ∈ U from hu)))
  have he : Preperfect (g '' V) := by
    rw [preperfect_iff_nhds]
    rintro _ ⟨x,hx,rfl⟩ W hw
    have hc := (hV hx).2.1.continuousAt
    obtain ⟨y,⟨hy,hy'⟩,hne⟩ := preperfect_iff_nhds.mp hopen.preperfect x hx (g ⁻¹' W)
      (hc.preimage_mem_nhds hw)
    exact ⟨g y,⟨hy,y,hy',rfl⟩,fun e => hne (hi (hV hy').2.2 (hV hx).2.2 e)⟩
  have hs : g '' V ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hV hx).1
  filter_upwards [hopen.mem_nhds hz] with t ht
  exact ⟨_,hs,he,t,ht,rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : CS → E} {A : E → CS}

theorem ChartAt.stable (h : ChartAt S p D A) (hs : IsCompact S) (hf : Separates F S)
    (hp : Peak S p) (hmin : ∀ᶠ q in 𝓝 p, Peak S q →
      ∀ n < finrank ℂ E, ¬ ChartDim S q n) : Stable S p D := by
  intro g hg v
  by_contra hn
  have ha : AnalyticAt ℂ (fun z => fderiv ℂ g (D z) v) p :=
    ((hg.1.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt).comp h.read
  rw [not_eventually] at hn
  simp only [not_imp] at hn
  obtain ⟨q,⟨hq,hq'⟩,ht,hc,hg',he⟩ := ((hp.relocate hs hf ha hn).and_eventually
    (hmin.and (h.near.and ((h.read.continuousAt.eventually hg.1.eventually_analyticAt).and
      hg.2.eventually_nhds)))).exists
  obtain ⟨n,hlt,hd⟩ := hc.reduce hq.1 (g := g) ⟨hg',he⟩ hq'
  exact ht hq n hlt hd

/-- Lemma 5.8. The identity theorem extends the conclusion on each
complex line to a single neighbourhood of the parameter. -/
theorem constraint_zero {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [CompleteSpace T] (hs : IsCompact S) (hf : Separates F S) (hp : Peak S p)
    (hd : AnalyticAt ℂ D p) (hu : ∀ᶠ q in 𝓝 p, Peak S q → Stable S q D)
    {g : E → T} (hg : Vanishes S p D g) :
    ∀ᶠ y in 𝓝 (D p), g y = 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp hg.1.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (D p) (half_pos hr)] with y hy
  let L : ℂ → E := fun t => D p + t • (y - D p)
  have han : AnalyticOnNhd ℂ (g ∘ L) (Metric.ball 0 2) := by
    intro t ht
    have hl : AnalyticAt ℂ L t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    apply (ha (y := L t) ?_).comp hl
    rw [Metric.mem_ball,dist_zero_right] at ht
    rw [Metric.mem_ball,dist_eq_norm] at hy
    simp only [L,dist_eq_norm,add_sub_cancel_left,norm_smul]
    nlinarith [norm_nonneg t,norm_nonneg (y-D p)]
  have he : g ∘ L =ᶠ[𝓝 (0:ℂ)] 0 := line_flat hs hf hp hd hu hg (y-D p)
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) (2:ℝ)).isPreconnected (Metric.mem_ball_self (by norm_num)) he
    (show (1:ℂ) ∈ Metric.ball 0 2 by simp <;> norm_num)
  simpa [L] using h

/-- Lemma 5.9. The recovered point solves the equation and retains its parameters. -/
theorem ChartAt.recovery (h : ChartAt S p D A) (hs : IsCompact S)
    (hf : Separates F S) (hp : Peak S p)
    (hu : ∀ᶠ q in 𝓝 p, Peak S q → Stable S q D)
    {G : CS → CS} (ha : AnalyticAt ℂ G p) (hz : ∀ q ∈ S, G q = 0) :
    ∀ᶠ y in 𝓝 (D p), G (A y) = 0 ∧ D (A y) = y := by
  have he := h.eq.self_of_nhds hp.1
  have hg : Vanishes S p D (G ∘ A) := by
    refine ⟨(show AnalyticAt ℂ G (A (D p)) by rwa [he]).comp h.write,?_⟩
    filter_upwards [h.eq] with z h' hz'
    rw [Function.comp_apply,h' hz',hz z hz']
  have hg' : Vanishes S p D (fun z => D (A z) - z) := by
    refine ⟨((show AnalyticAt ℂ D (A (D p)) by rw [he]; exact h.read).comp h.write).sub
      analyticAt_id,?_⟩
    filter_upwards [h.eq] with z h' hz'
    rw [h' hz',sub_self]
  filter_upwards [constraint_zero hs hf hp h.read hu hg,
    constraint_zero hs hf hp h.read hu hg'] with y hy hy'
  exact ⟨hy,sub_eq_zero.mp hy'⟩

theorem ChartAt.no_peak (h : ChartAt (heart K) p D A) (hk : IsCompact K)
    (hf : Separates F (heart K)) (hp : Peak (heart K) p)
    (hmin : ∀ᶠ q in 𝓝 p, Peak (heart K) q → ∀ n < finrank ℂ E, ¬ ChartDim (heart K) q n)
    {G : CS → CS} (ha : AnalyticAt ℂ G p) (hz : ∀ q ∈ K, G q = 0)
    (hi : ∀ᶠ q in 𝓝 p, G q = 0 → q ∈ K) : False := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hs := heart_compact hk
  have hu : ∀ᶠ q in 𝓝 p, Peak (heart K) q → Stable (heart K) q D := by
    filter_upwards [h.near,hmin.eventually_nhds] with q hq hm hp'
    exact hq.stable hs hf hp' hm
  have he := h.eq.self_of_nhds hp.1
  obtain ⟨q,⟨hq,hq'⟩,hne⟩ := preperfect_iff_nhds.mp (heart_acc K) p hp.1 _ h.eq
  have hv : D q - D p ≠ 0 := sub_ne_zero.mpr fun e => hne (by rw [← hq hq',e,he])
  let v := D q - D p
  let L := fun t : ℂ => D p + t • v
  have hl : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have he₀ : L 0 = D p := by simp [L]
  have hl' : Function.Injective L := fun x y e => smul_left_injective ℂ hv (add_left_cancel e)
  have hA : AnalyticAt ℂ (A ∘ L) 0 :=
    (show AnalyticAt ℂ A (L 0) by rw [he₀]; exact h.write).comp hl
  have h0 : (A ∘ L) 0 = p := by rw [Function.comp_apply,he₀,he]
  have ht := hA.continuousAt.tendsto
  rw [h0] at ht
  have hl₀ := hl.continuousAt.tendsto
  rw [he₀] at hl₀
  have hrec := hl₀.eventually (h.recovery hs hf hp hu ha (fun z hz' => hz z (heart_sub K hz')))
  have hK : ∀ᶠ t in 𝓝 (0:ℂ), (A ∘ L) t ∈ K :=
    (hrec.mono fun _ hr => hr.1).mp (ht.eventually hi)
  have hL : ∀ᶠ t in 𝓝 (0:ℂ), D ((A ∘ L) t) = L t :=
    hrec.mono fun _ hr => hr.2
  have hin : Set.InjOn (A ∘ L) {t | D ((A ∘ L) t) = L t} :=
    fun t ht s hs' hts => hl' (ht.symm.trans ((congrArg D hts).trans hs'))
  have hh := disk_mem hA hK hL hin
  obtain ⟨f,hr,hm⟩ := hp.2
  have ha' := (show AnalyticAt ℂ f ((A ∘ L) 0) by rwa [h0]).comp hA
  have hm' : IsLocalMax (norm ∘ f ∘ A ∘ L) (0:ℂ) := by
    filter_upwards [hh,ht.eventually hm] with t ht' hmax
    change ‖f ((A ∘ L) t)‖ ≤ ‖f ((A ∘ L) 0)‖
    rw [h0]
    rcases eq_or_ne ((A ∘ L) t) p with e|e
    · rw [e]
    exact (hmax ht' e).le
  have hh' := Complex.eventually_eq_of_isLocalMax_norm
    (ha'.eventually_analyticAt.mono fun _ h' => h'.differentiableAt) hm'
  obtain ⟨t,ht',ht'',hx,hm₁,hf'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)).and
    ((hL.and (hh.and ((ht.eventually hm).and hh'))).filter_mono nhdsWithin_le_nhds)).exists
  have hneq : (A ∘ L) t ≠ p := fun e => ht' (hin ht'' hL.self_of_nhds (e.trans h0.symm))
  exact (hm₁ hx hneq).ne (congrArg norm (hf'.trans (congrArg f h0)))

end Crystal
