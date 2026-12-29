import Crystal.Selection

/-! Compactness at a rational normal. Work in the one-sided chart n + γm.
Changing the sign of the second row handles the other side. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

structure Tilt (M : Frame) (a d γ : ℝ) (Y : Field) : Prop where
  range : ∀ z, Y z ∈ Set.Icc (0:ℝ) 1
  eq : Stationary M a d Y
  order : ∀ i j k l : ℤ, (i:ℝ) + γ*j ≤ k + γ*l → Y (i,j) ≤ Y (k,l)
  left : Tendsto (fun m => Y (0,m)) atBot (𝓝 0)
  right : Tendsto (fun m => Y (0,m)) atTop (𝓝 1)

abbrev Level := Set.Ioo (0:ℝ) (1/2)

def First (Y : Field) (b : Level) (j : ℤ) : Prop :=
  b.val ≤ Y (0,j) ∧ ∀ l, b.val ≤ Y (0,l) → j ≤ l

variable {M : Frame} {Y : Field} {a d γ : ℝ}

theorem Tilt.first (h : Tilt M a d γ Y) (b : Level) : ∃ j, First Y b j := by
  obtain ⟨k,hk⟩ := eventually_atBot.mp (h.left.eventually (gt_mem_nhds b.property.1))
  have hb : b.val < 1 := b.property.2.trans (by norm_num)
  obtain ⟨l,hl⟩ := (h.right.eventually (lt_mem_nhds hb)).exists
  apply Int.exists_least_of_bdd (P := fun j => b.val ≤ Y (0,j))
  · refine ⟨k,fun j hj => ?_⟩
    exact le_of_not_ge (fun he => (hk j he).not_ge hj)
  · exact ⟨l,hl.le⟩

def rowShift (Y : Field) (j : ℤ) : Field := fun z => Y (z.1,z.2+j)

theorem rowShift_eq (h : Stationary M a d Y) (j : ℤ) :
    Stationary M a d (rowShift Y j) := by
  rintro ⟨n,m⟩
  have he := h (n,m+j)
  simp only [residual, rowShift, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at he ⊢
  rw [show m+M.e.2+j=m+j+M.e.2 by omega, show m-M.e.2+j=m+j-M.e.2 by omega,
    show m+M.f.2+j=m+j+M.f.2 by omega, show m-M.f.2+j=m+j-M.f.2 by omega]
  exact he

/-- Lemma 6.1. The same strictly increasing sequence works for every level
and every lattice site after translation to the first crossing. -/
theorem layers_of_tilts {A G : ℕ → ℝ} {Z : ℕ → Field}
    (ha : Tendsto A atTop (𝓝 a)) (hg : Tendsto G atTop (𝓝 0))
    (hpos : ∀ i, 0 < G i) (ht : ∀ i, Tilt M (A i) d (G i) (Z i)) :
    ∃ (X : Level → Field) (k : ℕ → ℕ) (j : ℕ → Level → ℤ),
      StrictMono k ∧ (∀ i b, First (Z i) b (j i b)) ∧
      (∀ b z, Tendsto (fun i => rowShift (Z (k i)) (j (k i) b) z) atTop (𝓝 (X b z))) ∧
      (∀ b, Layer M a d (X b)) ∧
      (∀ b, X b (0,-1) ≤ b.val ∧ b.val ≤ X b (0,0)) ∧ Monotone X := by
  choose j hj using fun i b => (ht i).first b
  let W := fun (i : ℕ) (z : Site) (b : Level) => rowShift (Z i) (j i b) z
  have hw (i : ℕ) (z : Site) : Monotone (W i z) := by
    intro b c hbc
    have hj' := (hj i b).2 (j i c) (le_trans hbc (hj i c).1)
    apply (ht i).order z.1 (z.2+j i b) z.1 (z.2+j i c)
    gcongr
    exact (hpos i).le
  obtain ⟨k,g,hk,hl⟩ := common_subsequence W hw (fun i _ _ => (ht i).range _)
  let X : Level → Field := fun b z => g z b
  have hlim (b : Level) (z : Site) :
      Tendsto (fun i => rowShift (Z (k i)) (j (k i) b) z) atTop (𝓝 (X b z)) := hl z b
  refine ⟨X,k,j,hk,hj,hlim,?_,?_,?_⟩
  · intro b
    refine ⟨fun z => isClosed_Icc.mem_of_tendsto (hlim b z)
      (Eventually.of_forall fun i => (ht (k i)).range _),
      stationary_limit (Y := fun i => rowShift (Z (k i)) (j (k i) b))
        (ha.comp hk.tendsto_atTop) (hlim b) (fun i => rowShift_eq (ht (k i)).eq _), ?_, ?_⟩
    · intro n m m' hmm
      apply le_of_tendsto_of_tendsto (hlim b (n,m)) (hlim b (n,m'))
      refine Eventually.of_forall fun i => (ht (k i)).order n (m+j (k i) b) n (m'+j (k i) b) ?_
      gcongr
      exact (hpos (k i)).le
    · intro n m m'
      have hsmall := ((hg.comp hk.tendsto_atTop).mul_const ((m:ℝ)-m')).eventually
        (gt_mem_nhds (show (0:ℝ) * (m-m') < 1 by simp))
      apply le_of_tendsto_of_tendsto (hlim b (n,m)) (hlim b (n+1,m'))
      filter_upwards [hsmall] with i hi
      apply (ht (k i)).order n (m+j (k i) b) (n+1) (m'+j (k i) b)
      push_cast
      change G (k i) * ((m:ℝ)-m') < 1 at hi
      linarith only [hi]
  · intro b
    constructor
    · apply le_of_tendsto (hlim b (0,-1))
      refine Eventually.of_forall fun i => le_of_not_ge ?_
      intro he
      have hh := (hj (k i) b).2 (-1+j (k i) b) he
      omega
    · apply ge_of_tendsto (hlim b (0,0))
      exact Eventually.of_forall fun i => by simpa [rowShift] using (hj (k i) b).1
  · intro b c hbc z
    exact le_of_tendsto_of_tendsto (hlim b z) (hlim c z)
      (Eventually.of_forall fun i => hw (k i) z hbc)

/-- Precise ordered-isolation property required from the complex analysis. -/
def OrderedIsolation (M : Frame) (a d : ℝ) : Prop :=
  ∀ u, Front M a d u → ∃ δ : ℝ, 0 < δ ∧ ∀ v, Front M a d v →
    (∀ n, v n ≤ u n) → (∀ n, |v n - u n| < δ) → v = u

/-- Pointwise convergence of monotone fronts to a front is uniform. -/
theorem uniform_of_pointwise {ι : Type} {F : Filter ι} {u : ℤ → ℝ}
    {v : ι → ℤ → ℝ} (hu : Front M a d u) (hv : ∀ i, Front M a d (v i))
    (h : ∀ n, Tendsto (fun i => v i n) F (𝓝 (u n))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in F, ∀ n, |v i n - u n| < δ := by
  obtain ⟨l,hl⟩ := (hu.left.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨r,hr⟩ := (hu.right.eventually (lt_mem_nhds
    (show 1-δ < 1 by linarith))).exists
  have he : ∀ᶠ i in F, ∀ n ∈ Finset.Icc l r, |v i n - u n| < δ := by
    rw [eventually_all_finset]
    intro n _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h n) δ hδ)
  filter_upwards [he,(h l).eventually (gt_mem_nhds hl),
    (h r).eventually (lt_mem_nhds hr)] with i hi h₁ h₂ n
  rcases le_total n l with hn|hn
  · apply abs_lt.mpr
    constructor <;> linarith only [hl,h₁,(hu.range n).1,((hv i).range n).1,
      hu.mono hn,(hv i).mono hn]
  rcases le_total n r with hn'|hn'
  · exact hi n (Finset.mem_Icc.mpr ⟨hn,hn'⟩)
  · apply abs_lt.mpr
    constructor <;> linarith only [hr,h₂,(hu.range n).2,((hv i).range n).2,
      hu.mono hn',(hv i).mono hn']

theorem front_of_level {u : ℤ → ℝ} (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (1/2:ℝ) 1) (h : Profile M a d u)
    (h0 : 0 < u 0) (h1 : u 0 < 1/2) : Front M a d u := by
  apply h.front hm hd ⟨by linarith [ha.1],ha.2⟩
  by_contra! hne
  have hc (i : ℤ) := le_antisymm (hne 0 i) (hne i 0)
  have he := h.eq 0
  simp only [normal, hc] at he
  have hneg : Crystal.f a (u 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos h0 (by linarith)) (by linarith [ha.1])
  linarith only [he,hneg]

/-- At every level in (0,1/2), simultaneous planar limits would give an
ordered accumulation, even if the detuning admits other unordered fronts. -/
theorem no_cover (hm : M.unimodular) (hd : 0 < d) (ha : a ∈ Set.Icc (1/2:ℝ) 1)
    (hi : OrderedIsolation M a d) (u : Level → ℤ → ℝ)
    (hu : ∀ b, Profile M a d (u b)) (hz : ∀ b, u b 0 = b.val) (ho : Monotone u) :
    False := by
  let c (k : ℕ) : Level := ⟨1/4 - 1/(8*((k:ℝ)+1)), by
    have hk : 0 ≤ (k:ℝ) := by positivity
    constructor
    · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · exact lt_trans (sub_lt_self _ (by positivity)) (by norm_num)⟩
  have hc : StrictMono c := by
    intro i j hij
    change 1/4 - 1/(8*((i:ℝ)+1)) < 1/4 - 1/(8*((j:ℝ)+1))
    gcongr
  let v (k : ℕ) := u (c k)
  have hv (k : ℕ) : Front M a d (v k) :=
    front_of_level hm hd ha (hu _) (by unfold v; rw [hz]; exact (c k).property.1)
      (by unfold v; rw [hz]; exact (c k).property.2)
  let U := fun n => ⨆ k, v k n
  have hb (n : ℤ) : BddAbove (Set.range fun k => v k n) :=
    ⟨1,by rintro _ ⟨k,rfl⟩; exact ((hv k).range n).2⟩
  have hlim (n : ℤ) : Tendsto (fun k => v k n) atTop (𝓝 (U n)) :=
    tendsto_atTop_ciSup (fun _ _ hle => ho (hc.monotone hle) n) (hb n)
  have hle (k : ℕ) (n : ℤ) : v k n ≤ U n := le_ciSup (hb n) k
  have hp : Profile M a d U := by
    refine ⟨fun n => isClosed_Icc.mem_of_tendsto (hlim n)
      (Eventually.of_forall fun k => (hv k).range n), ?_, ?_⟩
    · intro n m hnm
      exact le_of_tendsto_of_tendsto (hlim _) (hlim _)
        (Eventually.of_forall fun k => (hv k).mono hnm)
    · intro n
      exact pass_residual tendsto_const_nhds (hlim _) (hlim _) (hlim _) (hlim _)
        (hlim _) (fun k => (hv k).eq n)
  have h0 : 0 < U 0 := lt_of_lt_of_le (by unfold v; rw [hz]; exact (c 0).property.1) (hle 0 0)
  have h1 : U 0 ≤ 1/4 := ciSup_le fun k => by
    unfold v
    rw [hz]
    exact sub_le_self _ (by positivity)
  have hU := front_of_level hm hd ha hp h0 (by linarith)
  obtain ⟨δ,hδ,his⟩ := hi U hU
  obtain ⟨k,hk⟩ := (uniform_of_pointwise hU hv hlim hδ).exists
  have hEq := his _ (hv k) (hle k) hk
  have hlt : v k 0 < v (k+1) 0 := by
    unfold v
    rw [hz,hz]
    exact hc (Nat.lt_succ_self k)
  exact hlt.not_ge (by rw [hEq]; exact hle _ _)

/-- Lemma 6.2. The two alternatives exclude each other by the distinct limits. -/
theorem Layer.alternatives {X : Field} (h : Layer M a d X) (hm : M.unimodular)
    (hd : 0 < d) (ha : a ∈ Set.Icc (1/2:ℝ) 1) (b : Level)
    (hb : X (0,-1) ≤ b.val ∧ b.val ≤ X (0,0)) :
    Xor (∃ u, Front M a d u ∧ u 0 = b.val ∧ ∀ n m, X (n,m) = u n)
        (∃ Q U, Transition M a d X Q U) := by
  have disjoint : (∃ u, Front M a d u ∧ u 0 = b.val ∧ ∀ n m, X (n,m) = u n) →
      (∃ Q U, Transition M a d X Q U) → False := by
    rintro ⟨u,_,_,he⟩ ⟨Q,U,ht⟩
    have hc : ∀ m, X (0,m) = u 0 := he 0
    have hl := ht.left 0
    have hr := ht.right 0
    simp only [hc] at hl hr
    exact (ht.gap 0).ne ((tendsto_nhds_unique hl tendsto_const_nhds).trans
      (tendsto_nhds_unique hr tendsto_const_nhds).symm)
  rcases h.dichotomy hm hd ⟨by linarith [ha.1],ha.2⟩ with ⟨u,hu,he⟩|ht
  · rw [he,he] at hb
    have hz := le_antisymm hb.1 hb.2
    have hf := front_of_level hm hd ha hu (hz.symm ▸ b.property.1) (hz.symm ▸ b.property.2)
    exact Or.inl ⟨⟨u,hf,hz,he⟩,disjoint ⟨u,hf,hz,he⟩⟩
  · exact Or.inr ⟨ht,fun h => disjoint h ht⟩

/-- Lemma 6.3. Some level carries transverse variation. -/
theorem persistent_variation {X : Level → Field}
    (hm : M.unimodular) (hd : 0 < d) (hA : a ∈ Set.Icc (1/2:ℝ) 1)
    (hi : OrderedIsolation M a d) (hx : ∀ b, Layer M a d (X b))
    (hb : ∀ b, X b (0,-1) ≤ b.val ∧ b.val ≤ X b (0,0)) (hmon : Monotone X) :
    ∃ b Q U, Transition M a d (X b) Q U := by
  by_contra hn
  have hp (b : Level) := ((hx b).alternatives hm hd hA b (hb b)).resolve_right
    (fun h => hn ⟨b,h.1⟩)
  choose u hu hz he using fun b => (hp b).1
  apply no_cover hm hd hA hi u (fun b => (hu b).toProfile) hz
  intro b c hbc n
  simpa only [he] using hmon hbc (n,0)

end Crystal
