import Crystal.Flat

set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Module
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set CS} {p : CS} {D : CS → E} {A : E → CS}

structure ChartAt (S : Set CS) (p : CS) (D : CS → E) (A : E → CS) : Prop where
  read : AnalyticAt ℂ D p
  write : AnalyticAt ℂ A (D p)
  eq : ∀ᶠ q in 𝓝 p, q ∈ S → A (D q) = q

def ChartDim (S : Set CS) (p : CS) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
    (_ : FiniteDimensional ℂ E) (D : CS → E) (A : E → CS),
      ChartAt S p D A ∧ finrank ℂ E = n

theorem ChartAt.near (h : ChartAt S p D A) :
    ∀ᶠ q in 𝓝 p, ChartAt S q D A := by
  filter_upwards [h.read.eventually_analyticAt,h.read.continuousAt.eventually
    h.write.eventually_analyticAt,h.eq.eventually_nhds] with q hr hw he
  exact ⟨hr,hw,he⟩

theorem ChartAt.reduce (h : ChartAt S p D A) (hp : p ∈ S) {g : E → ℂ}
    (hg : Vanishes S p D g) {v : E} (hv : fderiv ℂ g (D p) v ≠ 0) :
    ∃ n < finrank ℂ E, ChartDim S p n := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L := fderiv ℂ g (D p)
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by unfold w; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  let K := L.ker
  have hK : K < ⊤ := lt_top_iff_ne_top.mpr fun he =>
    hv (show v ∈ K by rw [he]; exact Submodule.mem_top)
  have hk : finrank ℂ K < finrank ℂ E := by
    simpa using Submodule.finrank_lt_finrank_of_lt hK
  let P : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - L.smulRight w
  have hP (x : E) : P x ∈ K := by
    change L (x - L x • w) = 0
    rw [map_sub,map_smul,hw,smul_eq_mul,mul_one,sub_self]
  let B : E →L[ℂ] K := P.codRestrict K hP
  let H := fun x => x + (g x - L x) • w
  have ha : AnalyticAt ℂ H (D p) := analyticAt_id.add
    ((hg.1.sub (L.analyticAt _)).smul (analyticAt_const (v := w)))
  have hi : (fderiv ℂ H (D p)).IsInvertible := by
    have hh := (hasFDerivAt_id (𝕜 := ℂ) (D p)).add
      ((hg.1.differentiableAt.hasFDerivAt.sub L.hasFDerivAt).smul_const w)
    have he : fderiv ℂ H (D p) = ContinuousLinearMap.id ℂ E := by
      refine hh.fderiv.trans ?_
      ext x
      simp [L]
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℂ E,rfl⟩
  obtain ⟨J,hJ,hj,_,hl⟩ := local_chart ha hi
  have he (x : E) (hx : g x = 0) : (B x : E) = H x := by
    change x - L x • w = x + (g x-L x) • w
    rw [hx,zero_sub,neg_smul,sub_eq_add_neg]
  have hp' := he _ (hg.2.self_of_nhds hp)
  refine ⟨_,hk,K,inferInstance,inferInstance,inferInstance,B ∘ D,A ∘ J ∘ K.subtypeL,?_,rfl⟩
  refine ⟨(B.analyticAt _).comp h.read,?_,?_⟩
  · have hh : AnalyticAt ℂ (A ∘ J) (H (D p)) :=
      (show AnalyticAt ℂ A (J (H (D p))) by rw [hj]; exact h.write).comp hJ
    have ht : AnalyticAt ℂ (A ∘ J) (K.subtypeL (B (D p))) := by
      change AnalyticAt ℂ (A ∘ J) (B (D p) : E)
      rwa [hp']
    exact ht.comp (K.subtypeL.analyticAt _)
  filter_upwards [h.eq,hg.2,h.read.continuousAt.eventually hl] with q hq hg' hj' hq'
  change A (J (B (D q) : E)) = q
  rw [he _ (hg' hq'),hj',hq hq']

end Crystal
