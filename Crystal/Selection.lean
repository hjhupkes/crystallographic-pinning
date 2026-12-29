import Crystal.Transition
import Mathlib.Topology.Order.Monotone

/-! Lemma 3.11. Select a subsequence on a countable dense set and at
the discontinuities of the candidate limits. Monotonicity then gives
convergence everywhere, with one subsequence for all coordinates. -/
set_option autoImplicit false
namespace Crystal
open Filter TopologicalSpace
open scoped Topology

theorem common_subsequence {ι I : Type} [Countable ι] [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I]
    (f : ℕ → ι → I → ℝ) (hm : ∀ j i, Monotone (f j i))
    (hr : ∀ j i t, f j i t ∈ Set.Icc (0:ℝ) 1) :
    ∃ (k : ℕ → ℕ) (g : ι → I → ℝ), StrictMono k ∧
      ∀ i t, Tendsto (fun j => f (k j) i t) atTop (𝓝 (g i t)) := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  choose g _ hg using fun i t => unit_limit L (x := fun j => f j i t)
    (fun j => hr j i t)
  have hmono (i : ι) : Monotone (g i) := fun x y h =>
    le_of_tendsto_of_tendsto (hg i x) (hg i y) (Eventually.of_forall fun j => hm j i h)
  obtain ⟨D,hD,hd⟩ := exists_countable_dense I
  let S := D ∪ ⋃ i, {x | ¬ ContinuousAt (g i) x}
  have hc : S.Countable := hD.union (Set.countable_iUnion fun i =>
    (hmono i).countable_not_continuousAt)
  let : Countable S := hc.to_subtype
  have ht : Tendsto (fun j (z : ι × S) => f j z.1 z.2) (L : Filter ℕ)
      (𝓝 fun z : ι × S => g z.1 z.2) := tendsto_pi_nhds.mpr fun z => hg _ _
  obtain ⟨k,hk,h⟩ := (ht.mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  have hs (i : ι) (x : I) (hx : x ∈ S) :
      Tendsto (fun j => f (k j) i x) atTop (𝓝 (g i x)) :=
    tendsto_pi_nhds.mp h (i,⟨x,hx⟩)
  refine ⟨k,g,hk,?_⟩
  intro i x
  by_cases hx : x ∈ S
  · exact hs i x hx
  have hcont : ContinuousAt (g i) x := by
    by_contra hn
    exact hx (Or.inr (Set.mem_iUnion.mpr ⟨i,hn⟩))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u,v,huv,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hcont.preimage_mem_nhds (lt_mem_nhds ha))
    obtain ⟨y,hy,hxy⟩ := hd.exists_between huv.1
    have hay : a < g i y := hh ⟨hxy.1,hxy.2.trans huv.2⟩
    exact ((hs i y (.inl hy)).eventually (lt_mem_nhds hay)).mono fun j hj =>
      lt_of_lt_of_le hj (hm (k j) i hxy.2.le)
  · intro a ha
    obtain ⟨u,v,huv,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hcont.preimage_mem_nhds (gt_mem_nhds ha))
    obtain ⟨y,hy,hxy⟩ := hd.exists_between huv.2
    have hya : g i y < a := hh ⟨huv.1.trans hxy.1,hxy.2⟩
    exact ((hs i y (.inl hy)).eventually (gt_mem_nhds hya)).mono fun j hj =>
      lt_of_le_of_lt (hm (k j) i hxy.1.le) hj

end Crystal
