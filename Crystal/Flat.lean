import Crystal.Peak
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A constraint whose successive directional derivatives vanish on the set
vanishes on each complex line through the point. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T]
    {S : Set CS} {p : CS} {D : CS → E}

def Vanishes (S : Set CS) (p : CS) (D : CS → E) (g : E → T) :=
  AnalyticAt ℂ g (D p) ∧ ∀ᶠ q in 𝓝 p, q ∈ S → g (D q) = 0

def Stable (S : Set CS) (p : CS) (D : CS → E) : Prop :=
  ∀ g : E → ℂ, Vanishes S p D g → ∀ v : E,
    ∀ᶠ q in 𝓝 p, q ∈ S → fderiv ℂ g (D q) v = 0

theorem vector_constraint (hd : AnalyticAt ℂ D p)
    {g : E → T} (hg : Vanishes S p D g) (v : E) (hs : IsCompact S)
    {F : Finset ℤ} (hf : Separates F S) (hp : Peak S p)
    (hu : ∀ᶠ q in 𝓝 p, Peak S q → Stable S q D) :
    Vanishes S p D (fun z => fderiv ℂ g z v) := by
  have ha : AnalyticAt ℂ (fun z => fderiv ℂ g z v) (D p) :=
    (hg.1.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
  refine ⟨ha,?_⟩
  by_contra hn
  have hne : ∃ᶠ q in 𝓝 p, q ∈ S ∧ fderiv ℂ g (D q) v ≠ 0 := by
    rw [not_eventually] at hn
    simpa only [not_imp] using hn
  have hh := hp.relocate hs hf (g := fun z => fderiv ℂ g (D z) v) (by exact ha.comp hd) hne
  obtain ⟨q,⟨hq,hq'⟩,hu',hv,ha'⟩ := (hh.and_eventually (hu.and
    (hg.2.eventually_nhds.and (hd.continuousAt.eventually hg.1.eventually_analyticAt)))).exists
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℂ (fderiv ℂ g (D q) v) (norm_ne_zero_iff.mpr hq')
  have hg' : Vanishes S q D (l ∘ g) := by
    refine ⟨(l.analyticAt _).comp ha',?_⟩
    filter_upwards [hv] with z hz hz'
    rw [Function.comp_apply,hz hz',map_zero]
  have hz := (hu' hq _ hg' v).self_of_nhds hq.1
  rw [((l.hasFDerivAt).comp (D q) ha'.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,hl] at hz
  exact hq' (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hz))


theorem line_flat (hs : IsCompact S) {F : Finset ℤ} (hf : Separates F S) (hp : Peak S p)
    (hd : AnalyticAt ℂ D p) (hu : ∀ᶠ q in 𝓝 p, Peak S q → Stable S q D)
    {g : E → T} (hg : Vanishes S p D g) (v : E) :
    ∀ᶠ t : ℂ in 𝓝 0, g (D p + t • v) = 0 := by
  let L : ℂ → E := fun t => D p + t • v
  have hl (t : ℂ) : HasDerivAt L v t := by
    have hh := ((hasDerivAt_id' t).smul_const v).const_add (D p)
    rw [one_smul] at hh
    exact hh
  have h0 : L 0 = D p := by simp [L]
  have ha : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ht := ha.continuousAt.tendsto
  rw [h0] at ht
  have hzero (n : ℕ) (f : E → T) (h : Vanishes S p D f) :
      iteratedDeriv n (f ∘ L) 0 = 0 := by
    induction n generalizing f with
    | zero =>
      rw [iteratedDeriv_zero,Function.comp_apply,h0]
      exact h.2.self_of_nhds hp.1
    | succ n ih =>
      let k := fun z => fderiv ℂ f z v
      have hh := vector_constraint hd h v hs hf hp hu
      have he : deriv (f ∘ L) =ᶠ[𝓝 0] k ∘ L := by
        filter_upwards [ht.eventually h.1.eventually_analyticAt] with t h'
        exact (h'.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
      rw [iteratedDeriv_succ',(he.iteratedDeriv n).eq_of_nhds]
      exact ih k hh
  have hh : AnalyticAt ℂ (g ∘ L) 0 :=
    (show AnalyticAt ℂ g (L 0) by rw [h0]; exact hg.1).comp ha
  change ∀ᶠ t in 𝓝 (0:ℂ), (g ∘ L) t = 0
  rw [← analyticOrderAt_eq_top]
  generalize he : analyticOrderAt (g ∘ L) 0 = k
  cases k with
  | top => rfl
  | coe n =>
    exact False.elim (((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hh).mp he).2
      (hzero n g hg))

end Crystal
