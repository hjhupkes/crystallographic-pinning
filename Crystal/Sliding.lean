import Crystal.Grid

/-! Section 7. Comparison on the infinite transformed grid, with no assumption that
a positive supremum is attained. The supersolution family itself is an input. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

variable {M : Frame} {X Y : Field} {a d κ : ℝ}

/-- It suffices to start the slide on a core. Outside it we need only the
reaction comparison at positive violations of the desired order. -/
theorem compare_core (hd : 0 < d) (hk : 0 < κ) (hx : Stationary M a d X)
    (hy : ∀ z, residual M a d Y z ≤ -κ)
    (hb : BddAbove (Set.range fun z => X z - Y z))
    (core : Set Site) (hc : ∀ z ∈ core, X z ≤ Y z)
    (ht : ∀ z ∉ core, Y z < X z → f a (X z) ≤ f a (Y z)) :
    ∀ z, X z ≤ Y z := by
  let w : Site → ℝ := fun z => X z - Y z
  let b := ⨆ z, w z
  have hw (z : Site) : w z ≤ b := le_ciSup hb z
  intro z
  by_contra! hz
  have hp : 0 < b := lt_of_lt_of_le (sub_pos.mpr hz) (hw z)
  have he : max 0 (b - κ / (4*d)) < b :=
    max_lt hp (sub_lt_self _ (by positivity))
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (f := w) he
  have hi' : Y i < X i := sub_pos.mp (lt_of_le_of_lt (le_max_left _ _) hi)
  have hf := ht i (fun h => hi'.not_ge (hc i h)) hi'
  have hg : (b - w i) * (4*d) < κ := by
    apply (lt_div_iff₀ (by positivity : 0 < 4*d)).mp
    linarith only [lt_of_le_of_lt (le_max_right _ _) hi]
  have hsum : w (i + M.e) + w (i - M.e) + w (i + M.f) + w (i - M.f) ≤ 4*b := by
    linarith only [hw (i+M.e), hw (i-M.e), hw (i+M.f), hw (i-M.f)]
  have hs := mul_le_mul_of_nonneg_left hsum hd.le
  have hxi := hx i
  have hyi := hy i
  unfold residual at hxi hyi
  dsimp only [w] at hs hg
  linarith only [hxi, hyi, hf, hs, hg]

/-- A one-sided Lipschitz bound on the cubic for the range needed by the slide. -/
theorem cubic_lower {x y : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    -13 * (y - x) ≤ f a y - f a x := by
  have hy0 := hx.trans hxy
  have hx2 := hxy.trans hy
  have hs : -13 ≤ -y*y - x*y - x*x + (1+a)*(x+y) - a := by
    nlinarith only [ha.2, mul_nonneg (show 0 ≤ 1+a by linarith [ha.1]) (add_nonneg hx hy0),
      mul_le_mul hx2 hx2 hx (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul hx2 hy hy0 (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul hy hy hy0 (by norm_num : (0:ℝ) ≤ 2)]
  apply (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy)).trans
  unfold f
  exact le_of_eq (by ring)

/-- Global order and a uniform residual imply a uniform separation at every site. -/
theorem order_gap (hd : 0 < d) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : Stationary M a d X) (hy : ∀ z, residual M a d Y z ≤ -κ)
    (hx0 : ∀ z, 0 ≤ X z) (hy2 : ∀ z, Y z ≤ 2)
    (ho : ∀ z, X z ≤ Y z) (z : Site) :
    κ / (4*d + 13) ≤ Y z - X z := by
  apply (div_le_iff₀ (by positivity : 0 < 4*d + 13)).mpr
  have hf := cubic_lower ha (hx0 z) (ho z) (hy2 z)
  have hs := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (ho (z+M.e)) (ho (z-M.e)))
      (ho (z+M.f))) (ho (z-M.f))) hd.le
  have h1 := hx z
  have h2 := hy z
  unfold residual at h1 h2
  linarith only [hf, hs, h1, h2]

/-- Lemma 7.6. A uniform gap persists for nearby translates. -/
theorem slide_open {Z : ℝ → Field} (hd : 0 < d) (hk : 0 < κ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : Stationary M a d X)
    (hx0 : ∀ z, 0 ≤ X z) (hz2 : ∀ t z, Z t z ≤ 2)
    (hz : ∀ t z, residual M a d (Z t) z ≤ -κ)
    (hcont : ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∀ z, |Z s z - Z t z| < ε)
    : IsOpen {t | ∀ z, X z ≤ Z t z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    apply (hcont t (κ / (4*d+13)) (by positivity)).mono
    intro s hs z
    have hg := order_gap hd ha hx (hz t) hx0 (hz2 t) ht z
    linarith only [hg, (abs_lt.mp (hs z)).1]

/-- The order set is clopen in the real shift parameter. -/
theorem slide_all {Z : ℝ → Field} (hd : 0 < d) (hk : 0 < κ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : Stationary M a d X)
    (hx0 : ∀ z, 0 ≤ X z) (hz2 : ∀ t z, Z t z ≤ 2)
    (hz : ∀ t z, residual M a d (Z t) z ≤ -κ)
    (hcont : ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∀ z, |Z s z - Z t z| < ε)
    (hstart : ∃ t, ∀ z, X z ≤ Z t z) :
    ∀ t z, X z ≤ Z t z := by
  let S : Set ℝ := {t | ∀ z, X z ≤ Z t z}
  have hclosed : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ¬ ∀ z, X z ≤ Z t z at ht
    push Not at ht
    obtain ⟨z, h⟩ := ht
    apply (hcont t (X z - Z t z) (sub_pos.mpr h)).mono
    intro s hs ho
    exact (show Z s z < X z by linarith only [(abs_lt.mp (hs z)).2]).not_ge (ho z)
  have hopen : IsOpen S := slide_open hd hk ha hx hx0 hz2 hz hcont
  have hu : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hstart
  intro t
  change t ∈ S
  rw [hu]
  exact Set.mem_univ _

/-- Lemma 7.4. Every sufficiently large translate dominates the transition. -/
theorem slide_start {Q U : ℤ → ℝ} {ε R : ℝ} {V : ℝ → ℤ → ℝ}
    (hd : 0 < d) (hk : 0 < κ) (he : 0 < ε)
    (hx : Stationary M a d X) (hx1 : ∀ z, X z ≤ 1)
    (hle : ∀ n m, X (n,m) ≤ U n)
    (hleft : ∀ n, Tendsto (fun m => X (n,m)) atBot (𝓝 (Q n)))
    (hvb : ∀ x n, V x n ∈ Set.Icc (-1:ℝ) 2)
    (hs : ∀ t z, residual M a d (fun i => V (ε*i.2+t) i.1) z ≤ -κ)
    (core : Finset ℤ)
    (hlo : ∀ n ∈ core, ∃ b, Q n < b ∧ ∀ x, b ≤ V x n)
    (hup : ∀ n ∈ core, ∀ x, R ≤ x → U n ≤ V x n)
    (ht : ∀ n ∉ core, ∀ m x, V x n < X (n,m) → f a (X (n,m)) ≤ f a (V x n)) :
    ∀ᶠ t : ℝ in atTop, ∀ z, X z ≤ V (ε*z.2+t) z.1 := by
  have hlo' : ∀ᶠ m : ℤ in atBot, ∀ n ∈ core, ∀ x, X (n,m) ≤ V x n := by
    rw [Filter.eventually_all_finset]
    intro n hn
    obtain ⟨b, hb, hv⟩ := hlo n hn
    filter_upwards [(hleft n).eventually (gt_mem_nhds hb)] with m hm x
    exact (le_of_lt hm).trans (hv x)
  obtain ⟨m₀, hm₀⟩ := eventually_atBot.mp hlo'
  filter_upwards [eventually_ge_atTop (R - ε*m₀)] with t₀ ht₀
  apply compare_core hd hk hx (hs t₀) _ {z | z.1 ∈ core}
  · rintro ⟨n,m⟩ hn
    change n ∈ core at hn
    by_cases hm : m ≤ m₀
    · exact hm₀ m hm n hn _
    · apply (hle n m).trans
      apply hup n hn
      have hcast : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_not_ge hm)
      linarith only [ht₀,mul_le_mul_of_nonneg_left hcast he.le]
  · rintro ⟨n,m⟩ hn
    exact ht n hn m _
  · refine ⟨2, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (sub_le_sub (hx1 z) (hvb _ _).1).trans (by norm_num)

/-- Proposition 7.1 with the finite interval and the tail inequalities supplied. -/
theorem slide_family {Q U : ℤ → ℝ} {ε R : ℝ} {V : ℝ → ℤ → ℝ}
    (hd : 0 < d) (hk : 0 < κ) (he : 0 < ε) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : Stationary M a d X) (hx0 : ∀ z, 0 ≤ X z) (hx1 : ∀ z, X z ≤ 1)
    (hle : ∀ n m, X (n,m) ≤ U n)
    (hleft : ∀ n, Tendsto (fun m => X (n,m)) atBot (𝓝 (Q n)))
    (hvb : ∀ x n, V x n ∈ Set.Icc (-1:ℝ) 2)
    (hvc : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ x y, |x-y| < η → ∀ n, |V x n - V y n| < δ)
    (hs : ∀ t z, residual M a d (fun i => V (ε*i.2+t) i.1) z ≤ -κ)
    (core : Finset ℤ)
    (hlo : ∀ n ∈ core, ∃ b, Q n < b ∧ ∀ x, b ≤ V x n)
    (hup : ∀ n ∈ core, ∀ x, R ≤ x → U n ≤ V x n)
    (ht : ∀ n ∉ core, ∀ m x, V x n < X (n,m) → f a (X (n,m)) ≤ f a (V x n)) :
    ∀ t : ℝ, ∀ z, X z ≤ V (ε*z.2+t) z.1 := by
  let Z : ℝ → Field := fun t i => V (ε*i.2+t) i.1
  have hcont (t : ℝ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ s in 𝓝 t, ∀ z, |Z s z - Z t z| < δ := by
    obtain ⟨η, hη, hv⟩ := hvc δ hδ
    filter_upwards [Metric.ball_mem_nhds t hη] with s hst z
    apply hv
    rw [add_sub_add_left_eq_sub]
    exact (Real.dist_eq s t) ▸ (Metric.mem_ball.mp hst)
  have hstart := slide_start hd hk he hx hx1 hle hleft hvb hs core hlo hup ht
  exact slide_all (Z := Z) hd hk ha hx hx0
    (fun _ _ => (hvb _ _).2) hs hcont hstart.exists

end Crystal
