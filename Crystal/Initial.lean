import Crystal.Heart

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Module
open scoped Topology
variable {K : Set CS} {p : CS} {G : CS → CS}

theorem finite_chart (ha : AnalyticAt ℂ G p) (hp : p ∈ K) (hz : ∀ q ∈ K, G q = 0)
    {T : CS →L[ℂ] CS} (hi : T.IsInvertible)
    (hk : (fderiv ℂ G p - T).toLinearMap.HasFiniteRange) :
    ∃ n, ChartDim K p n := by
  let L := fderiv ℂ G p - T
  let E := L.toLinearMap.range
  let : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr hk.fg_range
  let D : CS →L[ℂ] E := L.codRestrict E (fun x => ⟨x,rfl⟩)
  let A := fun x => G x - L x
  have hh : AnalyticAt ℂ A p := ha.sub (L.analyticAt _)
  have he : fderiv ℂ A p = T := by
    refine (ha.differentiableAt.hasFDerivAt.sub L.hasFDerivAt).fderiv.trans ?_
    unfold L
    abel
  obtain ⟨J,hJ,_,_,hl⟩ := local_chart hh (by rwa [he])
  let N := -E.subtypeL
  have hN (q : CS) (hq : q ∈ K) : N (D q) = A q := by
    unfold A
    rw [hz q hq,zero_sub]
    rfl
  rw [← hN p hp] at hJ
  refine ⟨_,E,inferInstance,inferInstance,inferInstance,D,J ∘ N,
    ⟨D.analyticAt p,hJ.comp (N.analyticAt _),?_⟩,rfl⟩
  filter_upwards [hl] with q hq hq'
  rw [Function.comp_apply,hN q hq',hq]

theorem no_local_peak {F : Finset ℤ} (hk : IsCompact K) (hf : Separates F (heart K))
    (hp : Peak (heart K) p) (ha : AnalyticAt ℂ G p) (hz : ∀ q ∈ K, G q = 0)
    (hi : ∀ᶠ q in 𝓝 p, G q = 0 → q ∈ K)
    (hd : ∃ n, ChartDim (heart K) p n) : False := by
  classical
  let P := fun n : ℕ => ∃ x, Peak (heart K) x ∧ AnalyticAt ℂ G x ∧
    (∀ᶠ q in 𝓝 x, G q = 0 → q ∈ K) ∧ ChartDim (heart K) x n
  have hex : ∃ n, P n := by
    obtain ⟨n,hn⟩ := hd
    exact ⟨n,p,hp,ha,hi,hn⟩
  obtain ⟨x,hx,hg,hk',E,h₁,h₂,h₃,D,A,hc,he⟩ := Nat.find_spec hex
  apply hc.no_peak hk hf hx _ hg hz hk'
  filter_upwards [hg.eventually_analyticAt,hk'.eventually_nhds] with q hq hq' hp' n hn hh
  exact (Nat.find_min hex (he ▸ hn)) ⟨q,hp',hq,hq',hh⟩

/-- Definition 5.1. A disk in K, including the parametrization. -/
def DiskIn (K : Set CS) (Φ : ℂ → CS) (c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ AnalyticOnNhd ℂ Φ (Metric.ball c r) ∧ Set.InjOn Φ (Metric.ball c r) ∧
    Set.MapsTo Φ (Metric.ball c r) K

def relativeBoundary (G : CS → CS) (K : Set CS) : Set CS :=
  {u | u ∈ K ∧ ¬ ∀ᶠ z in 𝓝 u, G z = 0 → z ∈ K}

/-- Lemma 5.5. Perturb the real part before forming a strict peak. -/
theorem produce_peak {S : Set CS} {F : Finset ℤ} {P : CS → ℂ}
    (hk : IsCompact S) (hf : Separates F S) (ha : ∀ z, AnalyticAt ℂ P z)
    (hp : p ∈ S) (hpos : 0 < (P p).re) : ∃ q, Peak S q ∧ 0 < (P q).re := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  obtain ⟨b,hb,q,hq,hq',hmax⟩ := tilt_max hk (Complex.continuous_re.comp hc).continuousOn F hp hpos
  exact ⟨q,peak_of_linear hb hf hq (ha q) (Eventually.of_forall hmax),hq'⟩

/-- Proposition 5.2 on the perfect kernel. The local parameter charts
come from the finite-rank splitting via finite_chart. -/
theorem maximum_on_kernel {F : Finset ℤ} {P : CS → ℂ}
    (hk : IsCompact K) (hf : Separates F (heart K))
    (ha : ∀ z, AnalyticAt ℂ G z) (hz : ∀ q ∈ K, G q = 0)
    (hd : ∀ q ∈ heart K, ∃ n, ChartDim (heart K) q n)
    (hP : ∀ z, AnalyticAt ℂ P z) (hb : ∀ q ∈ relativeBoundary G K, (P q).re ≤ 0)
    (hp : p ∈ heart K) : (P p).re ≤ 0 := by
  by_contra! hpos
  obtain ⟨q,hq,hq'⟩ := produce_peak (heart_compact hk) hf hP hp hpos
  apply hq'.not_ge
  apply hb q
  exact ⟨heart_sub K hq.1,fun hi => no_local_peak hk hf hq (ha q) hz hi (hd q hq.1)⟩

theorem maximum_principle {F : Finset ℤ} {P : CS → ℂ}
    (hk : IsCompact K) (hf : Separates F K)
    (ha : ∀ z, AnalyticAt ℂ G z) (hz : ∀ q ∈ K, G q = 0)
    (hd : ∀ q ∈ K, ∃ T : CS →L[ℂ] CS, T.IsInvertible ∧
      (fderiv ℂ G q - T).toLinearMap.HasFiniteRange)
    (hP : ∀ z, AnalyticAt ℂ P z) (hb : ∀ q ∈ relativeBoundary G K, (P q).re ≤ 0)
    {Φ : ℂ → CS} {c t : ℂ} {r : ℝ} (h : DiskIn K Φ c r) (ht : t ∈ Metric.ball c r) :
    (P (Φ t)).re ≤ 0 := by
  have hs : Separates F (heart K) := fun x hx y hy => hf x (heart_sub K hx) y (heart_sub K hy)
  have hc (q) (hq : q ∈ heart K) : ∃ n, ChartDim (heart K) q n := by
    obtain ⟨T,hi,hr⟩ := hd q (heart_sub K hq)
    exact finite_chart (ha q) hq (fun z hz' => hz z (heart_sub K hz')) hi hr
  have hu := Metric.isOpen_ball.mem_nhds ht
  exact maximum_on_kernel hk hs ha hz hc hP hb
    (disk_mem (h.2.1 t ht) (mem_of_superset hu (fun _ hx => h.2.2.2 hx)) hu h.2.2.1).self_of_nhds

end Crystal
