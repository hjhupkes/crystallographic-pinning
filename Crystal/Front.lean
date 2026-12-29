import Crystal.Grid

/-! Classification of bounded, nondecreasing solutions of the two-shift recurrence. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter
open scoped Topology

structure Profile (M : Frame) (a d : ℝ) (u : ℤ → ℝ) : Prop where
  range : ∀ n, u n ∈ Set.Icc (0:ℝ) 1
  mono : Monotone u
  eq : ∀ n, normal M.p M.q a d u n = 0

structure Front (M : Frame) (a d : ℝ) (u : ℤ → ℝ) : Prop extends Profile M a d u where
  left : Tendsto u atBot (𝓝 0)
  right : Tendsto u atTop (𝓝 1)

variable {M : Frame} {a d : ℝ} {u v : ℤ → ℝ}

theorem propagate {P : ℤ → Prop} (hm : M.unimodular)
    (step : ∀ n, P n → P (n+M.p) ∧ P (n-M.p) ∧ P (n+M.q) ∧ P (n-M.q))
    {n : ℤ} (h : P n) (k : ℤ) : P k := by
  obtain ⟨⟨i,j⟩, hij⟩ := M.surjective hm (k-n,0)
  have he : M.p*i + M.q*j = k-n := congrArg Prod.fst hij
  have aux (b t x : ℤ) (hb : P b)
      (hs : ∀ y, P y → P (y+t) ∧ P (y-t)) : P (b+t*x) := by
    refine Int.inductionOn' (motive := fun z => P (b+t*z)) x 0 ?_ ?_ ?_
    · simpa using hb
    · intro z _ hz
      rw [mul_add, mul_one, ← add_assoc]
      exact (hs _ hz).1
    · intro z _ hz
      rw [mul_sub, mul_one, ← add_sub_assoc]
      exact (hs _ hz).2
  have hh := aux n M.p i h (fun y hy => ⟨(step y hy).1, (step y hy).2.1⟩)
  have hl := aux _ M.q j hh (fun y hy => (step y hy).2.2)
  rwa [add_assoc, he, add_sub_cancel] at hl

theorem ordered_touch (hm : M.unimodular) (hd : 0 < d)
    (hu : ∀ n, normal M.p M.q a d u n = 0)
    (hv : ∀ n, normal M.p M.q a d v n = 0)
    (hle : ∀ n, u n ≤ v n) {n : ℤ} (ht : u n = v n) : u = v := by
  funext k
  refine propagate (P := fun i => u i = v i) hm ?_ ht k
  intro i hi
  have h1 := hu i
  have h2 := hv i
  unfold normal at h1 h2
  rw [hi] at h1
  have he := mul_left_cancel₀ hd.ne' (show d * (u (i+M.p) + u (i-M.p) +
      u (i+M.q) + u (i-M.q) - 4*v i) = d * (v (i+M.p) + v (i-M.p) +
      v (i+M.q) + v (i-M.q) - 4*v i) by linarith only [h1,h2])
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [he, hle (i+M.p), hle (i-M.p),
    hle (i+M.q), hle (i-M.q)]

theorem Profile.strict (h : Profile M a d u) (hm : M.unimodular) (hd : 0 < d)
    (hne : ∃ i j, u i < u j) : StrictMono u := by
  have hshift (n : ℤ) : normal M.p M.q a d (fun i => u (i+1)) n = 0 := by
    have e := h.eq (n+1)
    unfold normal at e ⊢
    simpa only [show n+1+M.p = n+M.p+1 by omega, show n+1-M.p = n-M.p+1 by omega,
      show n+1+M.q = n+M.q+1 by omega, show n+1-M.q = n-M.q+1 by omega] using e
  intro i j hij
  by_contra! hji
  have ht := le_antisymm (h.mono (show i ≤ i+1 by omega))
    ((h.mono (show i+1 ≤ j by omega)).trans hji)
  have hc := ordered_touch hm hd h.eq hshift (fun n => h.mono (by omega)) ht
  obtain ⟨x,y,hxy⟩ := hne
  have he (k : ℤ) : u k = u x := by
    refine Int.inductionOn' (motive := fun z => u z = u x) k x rfl ?_ ?_
    · intro z _ hz
      exact (congrFun hc z).symm.trans hz
    · intro z _ hz
      exact (congrFun hc (z-1)).trans (by simpa using hz)
  exact hxy.ne (he y).symm

theorem Profile.limits (h : Profile M a d u) :
    ∃ l r, Tendsto u atBot (𝓝 l) ∧ Tendsto u atTop (𝓝 r) ∧
      (∀ i, l ≤ u i ∧ u i ≤ r) ∧ l ∈ Set.Icc (0:ℝ) 1 ∧ r ∈ Set.Icc (0:ℝ) 1 := by
  have hb : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨i,rfl⟩; exact (h.range i).1⟩
  have ht : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨i,rfl⟩; exact (h.range i).2⟩
  have hl := tendsto_atBot_ciInf h.mono hb
  have hr := tendsto_atTop_ciSup h.mono ht
  exact ⟨_,_,hl,hr,fun i => ⟨ciInf_le hb i, le_ciSup ht i⟩,
    isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall h.range),
    isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall h.range)⟩

/-- A flux for one symmetric pair of jumps. Increasing the jump length by one
adds two boundary terms with the same limit at either end. -/
theorem flux_exists {l r : ℝ} (hl : Tendsto u atBot (𝓝 l)) (hr : Tendsto u atTop (𝓝 r))
    (p : ℤ) : ∃ g : ℤ → ℝ, Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ n, g (n+1) - g n = u (n+p) + u (n-p) - 2*u n := by
  have aux (k : ℕ) : ∃ g : ℤ → ℝ, Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ n, g (n+1) - g n = u (n+k) + u (n-k) - 2*u n := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, tendsto_const_nhds, tendsto_const_nhds, fun n => ?_⟩
      simp only [Nat.cast_zero, add_zero, sub_zero]
      ring
    | succ k ih =>
      obtain ⟨g,gl,gr,ge⟩ := ih
      refine ⟨fun n => g n + (u (n+k) - u (n+(-(k:ℤ)-1))), ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, id_eq, sub_self, add_zero] using gl.add
          ((hl.comp (tendsto_atBot_add_const_right atBot (k:ℤ) tendsto_id)).sub
          (hl.comp (tendsto_atBot_add_const_right atBot (-(k:ℤ)-1) tendsto_id)))
      · simpa only [Function.comp_def, id_eq, sub_self, add_zero] using gr.add
          ((hr.comp (tendsto_atTop_add_const_right atTop (k:ℤ) tendsto_id)).sub
          (hr.comp (tendsto_atTop_add_const_right atTop (-(k:ℤ)-1) tendsto_id)))
      · intro n
        dsimp only
        rw [show n+1+↑k = n+↑(k+1:ℕ) by omega, show n+1+(-↑k-1) = n-↑k by omega,
          show n+(-↑k-1) = n-↑(k+1:ℕ) by omega]
        linarith only [ge n]
  obtain ⟨g,hg,hg',he⟩ := aux p.natAbs
  refine ⟨g,hg,hg',fun n => ?_⟩
  rw [he]
  rcases le_total 0 p with hp|hp
  · rw [Int.natCast_natAbs, abs_of_nonneg hp]
  · rw [Int.natCast_natAbs, abs_of_nonpos hp, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (u _)]

theorem pass_residual {ι : Type} {F : Filter ι} [F.NeBot]
    {A X Y Z W U : ι → ℝ} {x y z w t : ℝ} (ha : Tendsto A F (𝓝 a))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y))
    (hz : Tendsto Z F (𝓝 z)) (hw : Tendsto W F (𝓝 w)) (hu : Tendsto U F (𝓝 t))
    (he : ∀ i, d * (X i + Y i + Z i + W i - 4*U i) + f (A i) (U i) = 0) :
    d * (x+y+z+w - 4*t) + f a t = 0 := by
  have ht := ((((hx.add hy).add hz).add hw).sub (hu.const_mul 4)).const_mul d
  exact tendsto_nhds_unique_of_eventuallyEq
    (ht.add ((hu.mul (tendsto_const_nhds.sub hu)).mul (hu.sub ha)))
    tendsto_const_nhds (Eventually.of_forall he)

theorem Profile.root (h : Profile M a d u) {b : ℝ} {F : Filter ℤ} [F.NeBot]
    (ht : ∀ p : ℤ, Tendsto (fun n => u (n+p)) F (𝓝 b)) : f a b = 0 := by
  have hs : Tendsto u F (𝓝 b) := by simpa using ht 0
  have ht' (p : ℤ) : Tendsto (fun n => u (n-p)) F (𝓝 b) := by
    simpa only [sub_eq_add_neg] using ht (-p)
  have he := pass_residual (d := d) (a := a) tendsto_const_nhds
    (ht M.p) (ht' M.p) (ht M.q) (ht' M.q) hs h.eq
  linarith only [he]

theorem Profile.both_signs (h : Profile M a d u) (hm : M.unimodular) (hd : 0 < d)
    (hne : ∃ i j, u i < u j) :
    (∃ i, u i < a) ∧ (∃ i, a < u i) := by
  obtain ⟨l,r,hl,hr,_⟩ := h.limits
  obtain ⟨g,gl,gr,ge⟩ := flux_exists hl hr M.p
  obtain ⟨k,kl,kr,ke⟩ := flux_exists hl hr M.q
  let G := fun n => g n + k n
  have hL : Tendsto G atBot (𝓝 0) := by simpa only [zero_add] using gl.add kl
  have hR : Tendsto G atTop (𝓝 0) := by simpa only [zero_add] using gr.add kr
  have hG (n : ℤ) : d * (G (n+1) - G n) + f a (u n) = 0 := by
    have e := h.eq n
    unfold normal at e
    unfold G
    linear_combination e + d * ge n + d * ke n
  have hnc (hh : ∀ n, G n = 0) : False := by
    have hu := h.strict hm hd hne
    have he (n : ℤ) : u n = a := by
      have hp := (h.range (n-1)).1.trans_lt (hu (show n-1 < n by omega))
      have hq := (hu (show n < n+1 by omega)).trans_le (h.range (n+1)).2
      have h2 := hG n
      simp only [hh, sub_zero, mul_zero, zero_add, f] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
        (mul_pos hp (sub_pos.mpr hq)).ne')
    exact (hu (show (0:ℤ) < 1 by decide)).ne ((he 0).trans (he 1).symm)
  have hw (i : ℤ) : 0 ≤ u i * (1-u i) :=
    mul_nonneg (h.range i).1 (sub_nonneg.mpr (h.range i).2)
  constructor
  · by_contra! hge
    have hanti : Antitone G := by
      apply antitone_int_of_succ_le
      intro i
      have hf : 0 ≤ f a (u i) := mul_nonneg (hw i) (sub_nonneg.mpr (hge i))
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [hG i,hf] :
        d * (G (i+1)-G i) ≤ 0) hd)
    exact hnc fun i => le_antisymm
      (ge_of_tendsto hL ((eventually_le_atBot i).mono fun _ he => hanti he))
      (le_of_tendsto hR ((eventually_ge_atTop i).mono fun _ he => hanti he))
  · by_contra! hle
    have hmono : Monotone G := by
      apply monotone_int_of_le_succ
      intro i
      have hf : f a (u i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (hle i))
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [hG i,hf] :
        0 ≤ d * (G (i+1)-G i)) hd)
    exact hnc fun i => le_antisymm
      (ge_of_tendsto hR ((eventually_ge_atTop i).mono fun _ he => hmono he))
      (le_of_tendsto hL ((eventually_le_atBot i).mono fun _ he => hmono he))

theorem Profile.front (h : Profile M a d u) (hm : M.unimodular) (hd : 0 < d)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hne : ∃ i j, u i < u j) : Front M a d u := by
  obtain ⟨l,r,hl,hr,hb,_⟩ := h.limits
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h.both_signs hm hd hne
  have el : f a l = 0 := h.root (F := atBot) fun p =>
    hl.comp (tendsto_atBot_add_const_right atBot p tendsto_id)
  have er : f a r = 0 := h.root (F := atTop) fun p =>
    hr.comp (tendsto_atTop_add_const_right atTop p tendsto_id)
  have h₁ := (hb i).1.trans_lt hi
  have h₂ := hj.trans_le (hb j).2
  simp only [f, mul_eq_zero] at el er
  have hl' : l = 0 := by rcases el with (he|he)|he <;> linarith [ha.2]
  have hr' : r = 1 := by rcases er with (he|he)|he <;> linarith [ha.1]
  exact ⟨h,hl' ▸ hl,hr' ▸ hr⟩

end Crystal
