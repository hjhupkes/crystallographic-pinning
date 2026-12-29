import Crystal.WidthBound
import Mathlib.Topology.Order.LeftRightLim

/-! Compactness of balanced waves under changes of direction. -/
set_option autoImplicit false
noncomputable section
namespace Crystal
open Filter Function
open scoped Topology
variable {x y d : ℝ} {u : ℝ → ℝ}

theorem waves_of_crossing {l r : ℝ}
    (hr : ∀ t, u t ∈ Set.Icc (0:ℝ) 1) (hm : Monotone u)
    (he : ∀ t, d*(u (t+x)+u (t-x)+u (t+y)+u (t-y)-4*u t) + f (1/2) (u t) = 0)
    (hl : u l < 1/2) (hh : 1/2 < u r) : Wave x y (1/2) d u := by
  have hb : BddBelow (Set.range u) := ⟨0,by rintro _ ⟨t,rfl⟩; exact (hr t).1⟩
  have ht : BddAbove (Set.range u) := ⟨1,by rintro _ ⟨t,rfl⟩; exact (hr t).2⟩
  have h₀ := tendsto_atBot_ciInf hm hb
  have h₁ := tendsto_atTop_ciSup hm ht
  have hleft := pass_residual (A := fun _ => 1/2) tendsto_const_nhds
    (h₀.comp (tendsto_atBot_add_const_right atBot x tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot (-x) tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot y tendsto_id))
    (h₀.comp (tendsto_atBot_add_const_right atBot (-y) tendsto_id)) h₀
    (d := d) (by simpa only [Function.comp_def,id_eq,← sub_eq_add_neg] using he)
  have hright := pass_residual (A := fun _ => 1/2) tendsto_const_nhds
    (h₁.comp (tendsto_atTop_add_const_right atTop x tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop y tendsto_id))
    (h₁.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)) h₁
    (d := d) (by simpa only [Function.comp_def,id_eq,← sub_eq_add_neg] using he)
  have hlo : (⨅ t, u t) < 1/2 := (ciInf_le hb l).trans_lt hl
  have hhi : 1/2 < ⨆ t, u t := hh.trans_le (le_ciSup ht r)
  have hL : f (1/2) (⨅ t, u t) = 0 := by linarith only [hleft]
  have hR : f (1/2) (⨆ t, u t) = 0 := by linarith only [hright]
  simp only [f,mul_eq_zero] at hL hR
  have h₀' : (⨅ t, u t) = 0 := by rcases hL with (h|h)|h <;> linarith
  have h₁' : (⨆ t, u t) = 1 := by rcases hR with (h|h)|h <;> linarith
  exact ⟨hr,hm,h₀' ▸ h₀,h₁' ▸ h₁,he⟩

/-- Lemma A.5. Select the five translates simultaneously, then take
left limits to identify their shifts at discontinuities. -/
theorem varying_shifts {X Y : ℕ → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (hy : Tendsto Y atTop (𝓝 y)) {φ : ℕ → ℝ → ℝ} {T : ℝ}
    (hm : ∀ n, Monotone (φ n)) (hr : ∀ n t, φ n t ∈ Set.Icc (0:ℝ) 1)
    (heq : ∀ n t, d*(φ n (t+X n)+φ n (t-X n)+φ n (t+Y n)+φ n (t-Y n)-4*φ n t)
      + f (1/2) (φ n t) = 0)
    (ha : ∀ n, φ n (-T) ≤ 1/4) (hb : ∀ n, 3/4 ≤ φ n T) :
    ∃ ψ, Wave x y (1/2) d ψ := by
  let S : Set (ℕ → ℝ) := {0,X,-X,Y,-Y}
  have hS : S.Finite := by simp [S]
  let : Countable S := hS.countable.to_subtype
  let z : S := ⟨0,by simp [S]⟩
  let xp : S := ⟨X,by simp [S]⟩
  let xm : S := ⟨-X,by simp [S]⟩
  let yp : S := ⟨Y,by simp [S]⟩
  let ym : S := ⟨-Y,by simp [S]⟩
  obtain ⟨k,V,hk,hv⟩ := common_subsequence (fun n (s : S) (t : ℝ) => φ n (t+s.val n))
    (fun n _ _ _ h => hm n (add_le_add_left h _)) (fun n _ _ => hr n _)
  have hV (s : S) (t : ℝ) := isClosed_Icc.mem_of_tendsto (hv s t)
    (Eventually.of_forall fun j => hr (k j) _)
  have monoV (s : S) : Monotone (V s) := by
    intro t r h
    exact le_of_tendsto_of_tendsto (hv s t) (hv s r) (Eventually.of_forall fun n =>
      hm (k n) (add_le_add_left h _))
  have hs (s s' : S) (a b : ℝ) {t r : ℝ} (h : Tendsto s.val atTop (𝓝 a))
      (h' : Tendsto s'.val atTop (𝓝 b)) (hlt : t+a < r+b) : V s t ≤ V s' r := by
    apply le_of_tendsto_of_tendsto (hv s t) (hv s' r)
    exact (hk.tendsto_atTop.eventually ((h.const_add t).eventually_lt (h'.const_add r) hlt)).mono
      fun n hn => hm (k n) hn.le
  let W := leftLim (V z)
  have hlim (s : S) {a : ℝ} (h : Tendsto s.val atTop (𝓝 a)) (t : ℝ) :
      Tendsto (V s) (𝓝[<] t) (𝓝 (W (t+a))) := by
    have hl := (monoV s).tendsto_leftLim t
    have hr := (monoV z).tendsto_leftLim (t+a)
    have h₀ : Tendsto (0 : ℕ → ℝ) atTop (𝓝 0) := tendsto_const_nhds
    have he : leftLim (V s) t = W (t+a) := by
      apply le_antisymm
      · apply le_of_tendsto hl
        filter_upwards [eventually_mem_nhdsWithin] with b hb
        obtain ⟨w,hw,hw'⟩ := exists_between (add_lt_add_left (show b < t from hb) a)
        exact (hs s z a 0 h h₀ (t := b) (r  := w) (by linarith)).trans ((monoV z).le_leftLim hw')
      · apply le_of_tendsto hr
        filter_upwards [eventually_mem_nhdsWithin] with b hb
        obtain ⟨w,hw,hw'⟩ := exists_between (show b-a < t by linarith [show b < t+a from hb])
        exact (hs z s 0 a h₀ h (t := b) (r  := w) (by linarith)).trans ((monoV s).le_leftLim hw')
    rwa [← he]
  have he (t : ℝ) : d*(V xp t + V xm t + V yp t +
      V ym t - 4*V z t) + f (1/2) (V z t) = 0 := by
    apply pass_residual (A := fun _ => 1/2) tendsto_const_nhds
      (hv xp t) (hv xm t) (hv yp t) (hv ym t) (hv z t)
    intro n
    simpa only [xp,xm,yp,ym,z,Pi.neg_apply,Pi.zero_apply,add_zero,← sub_eq_add_neg] using heq (k n) t
  refine ⟨W,waves_of_crossing (l := -T) (r := T+1) ?_ (monoV z).leftLim ?_ ?_ ?_⟩
  · intro t
    exact isClosed_Icc.mem_of_tendsto ((monoV z).tendsto_leftLim t) (Eventually.of_forall (hV z))
  · intro t
    simpa only [← sub_eq_add_neg] using pass_residual (A := fun _ => 1/2) tendsto_const_nhds
      (hlim xp hx t) (hlim xm hx.neg t)
      (hlim yp hy t) (hlim ym hy.neg t) ((monoV z).tendsto_leftLim t) he
  · have hh : V z (-T) ≤ 1/4 :=
      le_of_tendsto (hv z _) (Eventually.of_forall fun n => by simpa [z] using ha (k n))
    exact ((monoV z).leftLim_le le_rfl).trans_lt (hh.trans_lt (by norm_num))
  · have hh : 3/4 ≤ V z T :=
      ge_of_tendsto (hv z _) (Eventually.of_forall fun n => by simpa [z] using hb (k n))
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 3/4)
      (hh.trans ((monoV z).le_leftLim (by linarith)))

theorem balanced_wave (x y : ℝ) (hd : 0 < d) : ∃ φ, Wave x y (1/2) d φ := by
  obtain ⟨T,ht⟩ := approximants x y hd
  choose φ hφ ha hb using ht
  exact varying_shifts (φ := φ) (approx_lim x) (approx_lim y)
    (fun i => (hφ i).mono) (fun i => (hφ i).range) (fun i => (hφ i).eq) ha hb

end Crystal
