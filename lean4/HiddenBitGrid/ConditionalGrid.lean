import HiddenBitGrid.Counting

namespace HiddenBitGrid

/-!
# Conditional-Transcript Grid Bound, Rational Root Extraction, and Binomial Thinning

Provides:
1. Exact `finProd` over `Fin n` and product-word summation identities.
2. Bernoulli's inequality in `Rat` and exact rational root extraction (`rat_root_bound`).
3. General conditional-transcript column factorization (Pass 3B, Theorem 1).
4. Exact measure-thinning inequality (`thinning_bound`) for arbitrary positive rational laws.
-/

def finProd : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 1
  | n + 1, f => f 0 * finProd n (fun i => f i.succ)

@[simp] theorem finProd_zero (f : Fin 0 → Rat) : finProd 0 f = 1 := rfl
@[simp] theorem finProd_succ (f : Fin (n + 1) → Rat) :
    finProd (n + 1) f = f 0 * finProd n (fun i => f i.succ) := rfl

theorem finProd_const (n : Nat) (c : Rat) : finProd n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [finProd_succ, ih, Rat.pow_succ, Rat.mul_comm]

theorem finProd_nonneg (n : Nat) {f : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) : 0 ≤ finProd n f := by
  induction n with
  | zero => simp; grind
  | succ n ih => exact Rat.mul_nonneg (hf 0) (ih fun i => hf i.succ)

theorem finProd_mono (n : Nat) {f g : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    finProd n f ≤ finProd n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (fun i => hf i.succ) (fun i => h i.succ)
    have hg0 : 0 ≤ g 0 := Rat.le_trans (hf 0) h0
    have hf1 : 0 ≤ finProd n (fun i => f i.succ) := finProd_nonneg n (fun i => hf i.succ)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h0 hf1) (Rat.mul_le_mul_of_nonneg_left h1 hg0)

theorem finProd_mul (n : Nat) (f g : Fin n → Rat) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [finProd_succ, ih]; grind

theorem finProd_ind (n : Nat) (P : Fin n → Prop) :
    finProd n (fun i => ind (P i)) = ind (∀ i, P i) := by
  induction n with
  | zero =>
    have : ∀ i : Fin 0, P i := fun i => i.elim0
    simp [this]
  | succ n ih =>
    rw [finProd_succ, ih, ← ind_and]
    have hiff : (P 0 ∧ ∀ i : Fin n, P i.succ) ↔ ∀ i : Fin (n + 1), P i :=
      ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩
    by_cases h : ∀ i : Fin (n + 1), P i
    · have h' : P 0 ∧ ∀ i : Fin n, P i.succ := hiff.mpr h
      rw [show ind (∀ i : Fin (n + 1), P i) = 1 by simp [ind, h],
        show ind (P 0 ∧ ∀ i : Fin n, P i.succ) = 1 by simp [ind, h']]
    · have h' : ¬ (P 0 ∧ ∀ i : Fin n, P i.succ) := fun hc => h (hiff.mp hc)
      rw [show ind (∀ i : Fin (n + 1), P i) = 0 by simp [ind, h],
        show ind (P 0 ∧ ∀ i : Fin n, P i.succ) = 0 by simp [ind, h']]

theorem total_words_succ (s : Enum α) (n : Nat) (f : Word α (n + 1) → Rat) :
    (s.words (n + 1)).total f = s.total (fun x => (s.words n).total (fun w => f (cons x w))) := by
  rw [Enum.words, ← Enum.total_prod s (s.words n) (fun p => f (cons p.1 p.2))]
  simp [Enum.total, Enum.transport, sum_map]

theorem total_words_finProd (s : Enum α) (n : Nat) (g : Fin n → α → Rat) :
    (s.words n).total (fun w => finProd n (fun i => g i (w i))) =
    finProd n (fun i => s.total (g i)) := by
  induction n with
  | zero =>
    simp [Enum.words, Enum.single, Enum.total, sum]
  | succ n ih =>
    rw [total_words_succ, finProd_succ]
    have hstep : ∀ x : α,
        (s.words n).total (fun w => finProd (n + 1) (fun i => g i (cons x w i))) =
        g 0 x * finProd n (fun i => s.total (g i.succ)) := by
      intro x
      simp only [finProd_succ, cons_zero, cons_succ]
      rw [Enum.total, sum_scale, ← Enum.total, ih (fun i => g i.succ)]
    simp only [hstep]
    rw [Enum.total, Enum.sum_scale_right, ← Enum.total]

theorem avg_words_finProd (s : Enum α) (n : Nat) (g : Fin n → α → Rat) :
    (s.words n).avg (fun w => finProd n (fun i => g i (w i))) =
    finProd n (fun i => s.avg (g i)) := by
  induction n with
  | zero =>
    simp [Enum.words, Enum.single, Enum.avg, Enum.total, Enum.card, sum]; grind
  | succ n ih =>
    rw [Enum.avg_words_succ, finProd_succ]
    have hstep : ∀ x : α,
        (s.words n).avg (fun w => finProd (n + 1) (fun i => g i (cons x w i))) =
        g 0 x * finProd n (fun i => s.avg (g i.succ)) := by
      intro x
      simp only [finProd_succ, cons_zero, cons_succ]
      rw [Enum.avg_scale, ih (fun i => g i.succ)]
    simp only [hstep]
    rw [show (fun x => g 0 x * finProd n (fun i => s.avg (g i.succ))) =
      (fun x => finProd n (fun i => s.avg (g i.succ)) * g 0 x) from funext fun x => Rat.mul_comm _ _]
    rw [Enum.avg_scale, Rat.mul_comm]

theorem sum_indicator_eq (l : List β) (hnodup : l.Nodup) (y : β) (hmem : y ∈ l) (f : β → Rat) :
    sum l (fun b => ind (y = b) * f b) = f y := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hnodup
    simp only [sum]
    by_cases hya : y = a
    · subst hya
      have hzero : sum t (fun b => ind (y = b) * f b) = 0 := by
        have hne : ∀ b ∈ t, ind (y = b) * f b = 0 := by
          intro b hb
          have : y ≠ b := fun h => hnd.1 (h ▸ hb)
          simp [ind, this]
        clear ih hmem hnodup hnd
        induction t with
        | nil => rfl
        | cons c ls ihs =>
          simp only [sum, hne c (by simp), ihs (fun b hb => hne b (by simp [hb])), Rat.zero_add]
      rw [show ind (y = y) = 1 by simp [ind], Rat.one_mul, hzero, Rat.add_zero]
    · have hyl : y ∈ t := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h hya
        | inr h => exact h
      rw [show ind (y = a) = 0 by simp [ind, hya], Rat.zero_mul, Rat.zero_add, ih hnd.2 hyl]

theorem total_indicator_eq (s : Enum β) (y : β) (f : β → Rat) :
    s.total (fun b => ind (y = b) * f b) = f y :=
  sum_indicator_eq s.xs s.unique y (s.mem y) f

theorem total_nonneg (s : Enum α) {f : α → Rat} (hf : ∀ x, 0 ≤ f x) : 0 ≤ s.total f := by
  have h := sum_mono s.xs (f := fun _ => (0 : Rat)) (g := f) (fun x _ => hf x)
  simpa [Enum.total, sum_const] using h

theorem total_mono (s : Enum α) {f g : α → Rat} (h : ∀ x, f x ≤ g x) : s.total f ≤ s.total g :=
  sum_mono s.xs (fun x _ => h x)

theorem total_swap (s : Enum α) (t : Enum β) (f : α → β → Rat) :
    s.total (fun a => t.total (f a)) = t.total (fun b => s.total (fun a => f a b)) :=
  sum_comm s.xs t.xs f

theorem total_scale (s : Enum α) (c : Rat) (f : α → Rat) :
    s.total (fun x => c * f x) = c * s.total f :=
  sum_scale s.xs c f

theorem total_add (s : Enum α) (f g : α → Rat) :
    s.total (fun x => f x + g x) = s.total f + s.total g :=
  sum_add s.xs f g

/-! ### Bernoulli inequality and exact rational root extraction -/

theorem bernoulli_rat {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : Nat) :
    1 - (M : Rat) * x ≤ (1 - x) ^ M := by
  induction M with
  | zero => simp; grind
  | succ m ih =>
    rw [Rat.pow_succ, Rat.natCast_add]
    have h1x : 0 ≤ 1 - x := by grind
    have hstep := Rat.mul_le_mul_of_nonneg_right ih h1x
    have hm0 : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
    have hmx2 : 0 ≤ (m : Rat) * (x * x) :=
      Rat.mul_nonneg hm0 (Rat.mul_nonneg hx0 hx0)
    grind

theorem pow_strict_mono {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ∀ M : Nat, 0 < M → a ^ M < b ^ M
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hab
  | m + 2, _ => by
    have ih := pow_strict_mono ha hab (m + 1) (Nat.succ_pos m)
    have hb : 0 < b := by grind
    have ham : 0 ≤ a ^ (m + 1) := Rat.pow_nonneg ha
    have hbm : 0 < b ^ (m + 1) := by grind
    have h1 : a ^ (m + 1) * a ≤ b ^ (m + 1) * a := Rat.mul_le_mul_of_nonneg_right (by grind) ha
    have h2 : b ^ (m + 1) * a < b ^ (m + 1) * b := by
      have : 0 < b ^ (m + 1) * (b - a) := Rat.mul_pos hbm (by grind)
      grind
    have ha2 : a ^ (m + 2) = a ^ (m + 1) * a := Rat.pow_succ a (m + 1)
    have hb2 : b ^ (m + 2) = b ^ (m + 1) * b := Rat.pow_succ b (m + 1)
    rw [ha2, hb2]
    have hlt : a ^ (m + 1) * a < b ^ (m + 1) * b := by grind
    exact hlt

theorem rat_root_base_nonneg {ρ : Rat} {M : Nat} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hM : 0 < M) :
    0 ≤ 1 - (1 - ρ) / (M : Rat) := by
  have hMpos : (0 : Rat) < (M : Rat) := Rat.natCast_pos.mpr hM
  have hMne : (M : Rat) ≠ 0 := by grind
  have h1M : (1 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr hM
  have hle : 1 - ρ ≤ (M : Rat) := by grind
  have hinv : 0 ≤ (M : Rat)⁻¹ := by have := Rat.inv_pos.mpr hMpos; grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hinv
  rw [Rat.mul_inv_cancel (M : Rat) hMne, ← Rat.div_def] at hmul
  grind

theorem rat_root_base_lt_one {ρ : Rat} {M : Nat} (hρ1 : ρ < 1) (hM : 0 < M) :
    1 - (1 - ρ) / (M : Rat) < 1 := by
  have hMpos : (0 : Rat) < (M : Rat) := Rat.natCast_pos.mpr hM
  have hdiv : 0 < (1 - ρ) / (M : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hMpos)
  grind

/-- Exact rational root extraction: if `δ^M ≤ ρ^n` with `M ≥ 1` and `0 ≤ ρ ≤ 1`,
then `δ ≤ (1 - (1 - ρ) / M)^n` for every `n : Nat`. -/
theorem rat_root_bound {δ ρ : Rat} {M n : Nat}
    (_hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hM : 0 < M)
    (h : δ ^ M ≤ ρ ^ n) :
    δ ≤ (1 - (1 - ρ) / (M : Rat)) ^ n := by
  let r : Rat := 1 - (1 - ρ) / (M : Rat)
  have hMpos : (0 : Rat) < (M : Rat) := Rat.natCast_pos.mpr hM
  have hMne : (M : Rat) ≠ 0 := by grind
  have hx0 : 0 ≤ (1 - ρ) / (M : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by have := Rat.inv_pos.mpr hMpos; grind)
  have hr0 : 0 ≤ r := rat_root_base_nonneg hρ0 hρ1 hM
  have hx1 : (1 - ρ) / (M : Rat) ≤ 1 := by dsimp [r] at hr0; grind
  have hbern := bernoulli_rat hx0 hx1 M
  have hMmul : (M : Rat) * ((1 - ρ) / (M : Rat)) = 1 - ρ := by
    rw [Rat.div_def, Rat.mul_comm (1 - ρ), ← Rat.mul_assoc, Rat.mul_inv_cancel (M : Rat) hMne,
      Rat.one_mul]
  rw [hMmul] at hbern
  have hρr : ρ ≤ r ^ M := by dsimp [r]; grind
  have hrn0 : 0 ≤ r ^ n := Rat.pow_nonneg hr0
  have hchain : δ ^ M ≤ (r ^ n) ^ M := by
    have h1 : ρ ^ n ≤ (r ^ M) ^ n := pow_mono hρ0 hρr n
    have h2 : (r ^ M) ^ n = (r ^ n) ^ M := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact Rat.le_trans h (h2 ▸ h1)
  by_cases hle : δ ≤ r ^ n
  · exact hle
  · have hlt : r ^ n < δ := by grind
    have hpow := pow_strict_mono hrn0 hlt M hM
    grind

/-! ### Pass 3B Theorem 1: General Conditional-Transcript Column Factorization -/

/-- If `W : Word Ω n → Prop` is a grid-winning event on `n` independent columns drawn from
`col : Enum Ω`, `B : Ω → β` is a finite column statistic (with `bsEnum : Enum β`), and for
every length-`n` transcript word `bs : Word β n`, winning on `w` with transcript `bs` implies
coordinatewise feasibility `F bs i (w i)` whose conditional probability in column `i` is at
most `q (bs i)`, then the unconditional probability of `W` is at most `(col.avg (q ∘ B))^n`. -/
theorem conditional_transcript_word_bound
    {Ω β : Type} (col : Enum Ω) (bsEnum : Enum β) (n : Nat)
    (B : Ω → β) (q : β → Rat)
    (W : Word Ω n → Prop) (F : Word β n → Fin n → Ω → Prop)
    (himp : ∀ (bs : Word β n) (w : Word Ω n),
      (∀ i, B (w i) = bs i) → W w → ∀ i, F bs i (w i))
    (hcol : ∀ (bs : Word β n) (i : Fin n),
      col.avg (fun ω => ind (B ω = bs i ∧ F bs i ω)) ≤
      q (bs i) * col.avg (fun ω => ind (B ω = bs i))) :
    (col.words n).avg (fun w => ind (W w)) ≤ (col.avg (fun ω => q (B ω))) ^ n := by
  have hdecomp : ∀ w : Word Ω n,
      ind (W w) = (bsEnum.words n).total (fun bs => ind ((∀ i, B (w i) = bs i) ∧ W w)) := by
    intro w
    have h1 := total_indicator_eq (bsEnum.words n) (fun i => B (w i)) (fun _ => ind (W w))
    rw [← h1]
    congr 1; funext bs
    have heq : ((fun i => B (w i)) = bs) ↔ (∀ i, B (w i) = bs i) :=
      ⟨fun h i => congrFun h i, fun h => funext h⟩
    by_cases hB : ∀ i, B (w i) = bs i
    · have hBeq : (fun i => B (w i)) = bs := heq.mpr hB
      by_cases hW : W w
      · rw [show ind ((fun i => B (w i)) = bs) = 1 by simp [ind, hBeq],
          show ind ((∀ i, B (w i) = bs i) ∧ W w) = 1 by simp [ind, hB, hW],
          show ind (W w) = 1 by simp [ind, hW], Rat.one_mul]
      · rw [show ind ((fun i => B (w i)) = bs) = 1 by simp [ind, hBeq],
          show ind ((∀ i, B (w i) = bs i) ∧ W w) = 0 by simp [ind, hB, hW],
          show ind (W w) = 0 by simp [ind, hW], Rat.one_mul]
    · have hne : (fun i => B (w i)) ≠ bs := fun h => hB (heq.mp h)
      rw [show ind ((fun i => B (w i)) = bs) = 0 by simp [ind, hne],
        show ind ((∀ i, B (w i) = bs i) ∧ W w) = 0 by simp [ind, hB], Rat.zero_mul]
  have hlhs : (col.words n).avg (fun w => ind (W w)) =
      (bsEnum.words n).total (fun bs => (col.words n).avg (fun w => ind ((∀ i, B (w i) = bs i) ∧ W w))) := by
    simp only [hdecomp]
    rw [Enum.avg, total_swap (col.words n) (bsEnum.words n), Rat.div_def]
    unfold Enum.total
    rw [← Enum.sum_scale_right]
    rfl
  rw [hlhs]
  have hterm : ∀ bs : Word β n,
      (col.words n).avg (fun w => ind ((∀ i, B (w i) = bs i) ∧ W w)) ≤
      finProd n (fun i => q (bs i)) *
        (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i)) := by
    intro bs
    have h1 : (col.words n).avg (fun w => ind ((∀ i, B (w i) = bs i) ∧ W w)) ≤
        (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i ∧ F bs i (w i))) :=
      (col.words n).avg_mono fun w => ind_mono fun hw i => ⟨hw.1 i, himp bs w hw.1 hw.2 i⟩
    have h2 : (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i ∧ F bs i (w i))) =
        finProd n (fun i => col.avg (fun ω => ind (B ω = bs i ∧ F bs i ω))) := by
      simp only [← finProd_ind]
      exact avg_words_finProd col n (fun i ω => ind (B ω = bs i ∧ F bs i ω))
    have h3 : finProd n (fun i => col.avg (fun ω => ind (B ω = bs i ∧ F bs i ω))) ≤
        finProd n (fun i => q (bs i) * col.avg (fun ω => ind (B ω = bs i))) :=
      finProd_mono n (fun i => col.avg_nonneg fun _ => ind_nonneg _) (fun i => hcol bs i)
    have h4 : finProd n (fun i => q (bs i) * col.avg (fun ω => ind (B ω = bs i))) =
        finProd n (fun i => q (bs i)) *
          (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i)) := by
      rw [finProd_mul]
      congr 1
      simp only [← finProd_ind]
      exact (avg_words_finProd col n (fun i ω => ind (B ω = bs i))).symm
    exact Rat.le_trans h1 (h2 ▸ Rat.le_trans h3 (h4 ▸ Rat.le_refl))
  have hsum := total_mono (bsEnum.words n) hterm
  have hrhs : (bsEnum.words n).total (fun bs =>
        finProd n (fun i => q (bs i)) *
          (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i))) =
      (col.avg (fun ω => q (B ω))) ^ n := by
    have hpull : (bsEnum.words n).total (fun bs =>
          finProd n (fun i => q (bs i)) *
            (col.words n).avg (fun w => ind (∀ i, B (w i) = bs i))) =
        (col.words n).avg (fun w =>
          (bsEnum.words n).total (fun bs => ind (∀ i, B (w i) = bs i) * finProd n (fun i => q (bs i)))) := by
      rw [Enum.avg, total_swap (col.words n) (bsEnum.words n), Rat.div_def]
      unfold Enum.total
      rw [← Enum.sum_scale_right]
      congr 1; funext bs
      rw [Enum.avg, Enum.total, Rat.div_def, ← Rat.mul_assoc, ← sum_scale]
      congr 1
      congr 1; funext w; grind
    rw [hpull]
    have hcollapse : ∀ w : Word Ω n,
        (bsEnum.words n).total (fun bs => ind (∀ i, B (w i) = bs i) * finProd n (fun i => q (bs i))) =
        finProd n (fun i => q (B (w i))) := by
      intro w
      have h1 := total_indicator_eq (bsEnum.words n) (fun i => B (w i)) (fun bs => finProd n (fun i => q (bs i)))
      rw [← h1]
      congr 1; funext bs
      have heq : ((fun i => B (w i)) = bs) ↔ (∀ i, B (w i) = bs i) :=
        ⟨fun h i => congrFun h i, fun h => funext h⟩
      by_cases hB : ∀ i, B (w i) = bs i
      · have hBeq : (fun i => B (w i)) = bs := heq.mpr hB
        rw [show ind ((fun i => B (w i)) = bs) = 1 by simp [ind, hBeq],
          show ind (∀ i, B (w i) = bs i) = 1 by simp [ind, hB]]
      · have hne : (fun i => B (w i)) ≠ bs := fun h => hB (heq.mp h)
        rw [show ind ((fun i => B (w i)) = bs) = 0 by simp [ind, hne],
          show ind (∀ i, B (w i) = bs i) = 0 by simp [ind, hB]]
    simp only [hcollapse]
    rw [avg_words_finProd col n (fun _ ω => q (B ω)), finProd_const]
  exact Rat.le_trans hsum (hrhs ▸ Rat.le_refl)

/-! ### Exact Positive-Law Thinning (Mixture Transfer) -/

def boolEnum : Enum Bool where
  xs := [true, false]
  unique := by decide
  mem b := by cases b <;> simp

/-- Weighted expectation of a function on length-`n` words under product law `μ^⊗n`. -/
def wordExpect (S : Enum α) (μ : α → Rat) (n : Nat) (f : Word α n → Rat) : Rat :=
  (S.words n).total (fun w => finProd n (fun i => μ (w i)) * f w)

theorem wordExpect_succ (S : Enum α) (μ : α → Rat) (n : Nat) (f : Word α (n + 1) → Rat) :
    wordExpect S μ (n + 1) f =
    S.total (fun x => μ x * wordExpect S μ n (fun w => f (cons x w))) := by
  unfold wordExpect
  rw [total_words_succ]
  congr 1; funext x
  rw [← total_scale]
  congr 1; funext w
  simp only [finProd_succ, cons_zero, cons_succ]
  grind

@[reducible] def condNat : Bool → Nat → Nat → Nat
  | true, a, _ => a
  | false, _, b => b

@[reducible] def countTrue : {n : Nat} → Word Bool n → Nat
  | 0, _ => 0
  | _ + 1, mask => condNat (mask 0) (countTrue (tail mask) + 1) (countTrue (tail mask))

def insertAtStep {n : Nat} :
    (b : Bool) → (m : Word Bool n) → α → Word α n →
    (Word α n → Word α (countTrue m) → Word α n) →
    Word α (condNat b (countTrue m + 1) (countTrue m)) → Word α (n + 1)
  | true, _, _, fill, recFn, live => cons (live 0) (recFn fill (tail live))
  | false, _, x0, fill, recFn, live => cons x0 (recFn fill live)

/-- Interleave a `countTrue mask`-letter live word into the `true` positions of `mask`,
using `fill` on the `false` positions. -/
def insertAt : {n : Nat} → (mask : Word Bool n) → Word α n → Word α (countTrue mask) → Word α n
  | 0, _, _, _ => Fin.elim0
  | _ + 1, mask, fill, live =>
    insertAtStep (mask 0) (tail mask) (fill 0) (tail fill) (insertAt (tail mask)) live

@[simp] theorem insertAt_cons_true (mask : Word Bool n) (x0 : α) (fill : Word α n)
    (live : Word α (countTrue mask + 1)) :
    insertAt (cons true mask) (cons x0 fill) live =
    cons (live 0) (insertAt mask fill (tail live)) := rfl

@[simp] theorem insertAt_cons_false (mask : Word Bool n) (x0 : α) (fill : Word α n)
    (live : Word α (countTrue mask)) :
    insertAt (cons false mask) (cons x0 fill) live =
    cons x0 (insertAt mask fill live) := rfl

/-- Coordinatewise projection commutes with `insertAt`: each player can form its own
length-`n` input word locally from its `countTrue mask` live letters and its fixed `fill` letters. -/
theorem map_insertAt_step (g : α → β) {n : Nat} (b : Bool) (m : Word Bool n)
    (x0 : α) (fill : Word α n) (live : Word α (condNat b (countTrue m + 1) (countTrue m)))
    (ih : ∀ (l : Word α (countTrue m)) (j : Fin n),
      g (insertAt m fill l j) = insertAt m (fun k => g (fill k)) (fun k => g (l k)) j)
    (i : Fin (n + 1)) :
    g (insertAtStep b m x0 fill (insertAt m) live i) =
    insertAtStep b m (g x0) (fun k => g (fill k)) (insertAt m) (fun k => g (live k)) i := by
  cases b with
  | true =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (tail live) j
  | false =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih live j

theorem map_insertAt (g : α → β) :
    ∀ {n : Nat} (mask : Word Bool n) (fill : Word α n) (live : Word α (countTrue mask)) (i : Fin n),
      g (insertAt mask fill live i) =
      insertAt mask (fun j => g (fill j)) (fun j => g (live j)) i
  | 0, _, _, _, i => i.elim0
  | _ + 1, mask, fill, live, i =>
    map_insertAt_step g (mask 0) (tail mask) (fill 0) (tail fill) live
      (fun l j => map_insertAt g (tail mask) (tail fill) l j) i

theorem wordExpect_const (S : Enum α) (η : α → Rat) (hηsum : S.total η = 1) (n : Nat) (c : Rat) :
    wordExpect S η n (fun _ => c) = c := by
  induction n with
  | zero => simp [wordExpect, Enum.words, Enum.single, Enum.total, sum]
  | succ n ih =>
    rw [wordExpect_succ]
    simp only [ih]
    rw [Enum.total, Enum.sum_scale_right, ← Enum.total, hηsum, Rat.one_mul]

theorem wordExpect_nonneg (S : Enum α) (μ : α → Rat) (hμ : ∀ x, 0 ≤ μ x) (n : Nat)
    {f : Word α n → Rat} (hf : ∀ w, 0 ≤ f w) : 0 ≤ wordExpect S μ n f :=
  total_nonneg _ fun w => Rat.mul_nonneg (finProd_nonneg n fun i => hμ (w i)) (hf w)

theorem wordExpect_mono (S : Enum α) (μ : α → Rat) (hμ : ∀ x, 0 ≤ μ x) (n : Nat)
    {f g : Word α n → Rat} (h : ∀ w, f w ≤ g w) :
    wordExpect S μ n f ≤ wordExpect S μ n g :=
  total_mono _ fun w => Rat.mul_le_mul_of_nonneg_left (h w) (finProd_nonneg n fun i => hμ (w i))

theorem wordExpect_eq_cast (S : Enum α) (ν : α → Rat) {m₁ m₂ : Nat} (h : m₁ = m₂)
    (f : Word α m₂ → Rat) :
    wordExpect S ν m₁ (fun w => f (h ▸ w)) = wordExpect S ν m₂ f := by
  cases h; rfl

/-- Exact mixture-decomposition identity for `μ = λ ν + (1 - λ) η`. -/
theorem wordExpect_mixture
    (S : Enum α) (μ ν η : α → Rat) (lam : Rat)
    (hηsum : S.total η = 1) (hmix : ∀ x, μ x = lam * ν x + (1 - lam) * η x) :
    ∀ (n : Nat) (f : Word α n → Rat),
      wordExpect S μ n f =
      (boolEnum.words n).total (fun mask =>
        finProd n (fun i => cond (mask i) lam (1 - lam)) *
        wordExpect S η n (fun fill =>
          wordExpect S ν (countTrue mask) (fun live => f (insertAt mask fill live))))
  | 0, f => by
    simp only [wordExpect, Enum.words, Enum.single, Enum.total, sum, finProd_zero,
      Rat.one_mul, Rat.add_zero, countTrue, insertAt]
  | n + 1, f => by
    rw [wordExpect_succ]
    have hsplit : S.total (fun x => μ x * wordExpect S μ n (fun w => f (cons x w))) =
        lam * S.total (fun x => ν x * wordExpect S μ n (fun w => f (cons x w))) +
        (1 - lam) * S.total (fun x => η x * wordExpect S μ n (fun w => f (cons x w))) := by
      rw [← total_scale, ← total_scale, ← total_add]
      congr 1; funext x; rw [hmix x]; grind
    rw [hsplit]
    rw [total_words_succ]
    change _ = sum [true, false] (fun b => (boolEnum.words n).total (fun mask => _))
    simp only [sum, Rat.add_zero]
    congr 1
    · -- `b = true` branch
      have h1 : ∀ x : α,
          wordExpect S μ n (fun w => f (cons x w)) =
          (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            wordExpect S η n (fun fill =>
              wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live))))) :=
        fun x => wordExpect_mixture S μ ν η lam hηsum hmix n (fun w => f (cons x w))
      simp only [h1]
      have hcomm : S.total (fun x => ν x * (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            wordExpect S η n (fun fill =>
              wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) =
          (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            wordExpect S η n (fun fill =>
              S.total (fun x => ν x *
                wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) := by
        have hstep1 : S.total (fun x => ν x * (boolEnum.words n).total (fun mask =>
              finProd n (fun i => cond (mask i) lam (1 - lam)) *
              wordExpect S η n (fun fill =>
                wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) =
            (boolEnum.words n).total (fun mask =>
              finProd n (fun i => cond (mask i) lam (1 - lam)) *
              S.total (fun x => ν x *
                wordExpect S η n (fun fill =>
                  wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) := by
          have : ∀ x : α, ν x * (boolEnum.words n).total (fun mask =>
                finProd n (fun i => cond (mask i) lam (1 - lam)) *
                wordExpect S η n (fun fill =>
                  wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live))))) =
              (boolEnum.words n).total (fun mask =>
                finProd n (fun i => cond (mask i) lam (1 - lam)) *
                (ν x * wordExpect S η n (fun fill =>
                  wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) := by
            intro x; rw [← total_scale]; congr 1; funext mask; grind
          simp only [this]
          rw [total_swap]
          congr 1; funext mask; rw [total_scale]
        rw [hstep1]
        congr 1; funext mask; congr 1
        unfold wordExpect
        have : ∀ x : α, ν x * (S.words n).total (fun fill =>
              finProd n (fun i => η (fill i)) *
              (S.words (countTrue mask)).total (fun live =>
                finProd (countTrue mask) (fun i => ν (live i)) * f (cons x (insertAt mask fill live)))) =
            (S.words n).total (fun fill =>
              finProd n (fun i => η (fill i)) *
              (ν x * (S.words (countTrue mask)).total (fun live =>
                finProd (countTrue mask) (fun i => ν (live i)) * f (cons x (insertAt mask fill live))))) := by
          intro x; rw [← total_scale]; congr 1; funext fill; grind
        simp only [this]
        rw [total_swap]
        congr 1; funext fill; rw [total_scale]
      rw [hcomm, ← total_scale]
      congr 1; funext mask
      simp only [finProd_succ, cons_zero, cons_succ, Bool.cond_true]
      rw [← Rat.mul_assoc]
      congr 1
      rw [wordExpect_succ]
      have hfill : ∀ x0 : α,
          wordExpect S η n (fun fill =>
            wordExpect S ν (countTrue (cons true mask)) (fun live =>
              f (insertAt (cons true mask) (cons x0 fill) live))) =
          wordExpect S η n (fun fill =>
            S.total (fun x => ν x *
              wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live))))) := by
        intro x0
        congr 1; funext fill
        change wordExpect S ν (countTrue mask + 1) (fun live =>
            f (cons (live 0) (insertAt mask fill (tail live)))) = _
        rw [wordExpect_succ]
        rfl
      simp only [hfill]
      rw [Enum.total, Enum.sum_scale_right, ← Enum.total, hηsum, Rat.one_mul]
    · -- `b = false` branch
      have h1 : ∀ x : α,
          wordExpect S μ n (fun w => f (cons x w)) =
          (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            wordExpect S η n (fun fill =>
              wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live))))) :=
        fun x => wordExpect_mixture S μ ν η lam hηsum hmix n (fun w => f (cons x w))
      simp only [h1]
      have hcomm : S.total (fun x => η x * (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            wordExpect S η n (fun fill =>
              wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) =
          (boolEnum.words n).total (fun mask =>
            finProd n (fun i => cond (mask i) lam (1 - lam)) *
            S.total (fun x => η x *
              wordExpect S η n (fun fill =>
                wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) := by
        have : ∀ x : α, η x * (boolEnum.words n).total (fun mask =>
              finProd n (fun i => cond (mask i) lam (1 - lam)) *
              wordExpect S η n (fun fill =>
                wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live))))) =
            (boolEnum.words n).total (fun mask =>
              finProd n (fun i => cond (mask i) lam (1 - lam)) *
              (η x * wordExpect S η n (fun fill =>
                wordExpect S ν (countTrue mask) (fun live => f (cons x (insertAt mask fill live)))))) := by
          intro x; rw [← total_scale]; congr 1; funext mask; grind
        simp only [this]
        rw [total_swap]
        congr 1; funext mask; rw [total_scale]
      rw [hcomm, ← total_scale]
      congr 1; funext mask
      simp only [finProd_succ, cons_zero, cons_succ, Bool.cond_false]
      rw [← Rat.mul_assoc]
      congr 1
      rw [wordExpect_succ]
      rfl

theorem finProd_mask_pow (lam r : Rat) :
    ∀ (n : Nat) (mask : Word Bool n),
      finProd n (fun i => cond (mask i) lam (1 - lam)) * r ^ (countTrue mask) =
      finProd n (fun i => cond (mask i) (lam * r) (1 - lam))
  | 0, _ => by simp [countTrue]
  | n + 1, mask => by
    rw [finProd_succ, finProd_succ]
    cases hm : mask 0 with
    | true =>
      have hct : countTrue mask = countTrue (tail mask) + 1 := by simp [countTrue, condNat, hm]
      rw [hct, Rat.pow_succ]
      have ih := finProd_mask_pow lam r n (tail mask)
      simp only [Bool.cond_true]
      change lam * finProd n (fun i => cond (tail mask i) lam (1 - lam)) *
          (r ^ countTrue (tail mask) * r) =
        lam * r * finProd n (fun i => cond (tail mask i) (lam * r) (1 - lam))
      rw [show lam * finProd n (fun i => cond (tail mask i) lam (1 - lam)) *
            (r ^ countTrue (tail mask) * r) =
          lam * r * (finProd n (fun i => cond (tail mask i) lam (1 - lam)) *
            r ^ countTrue (tail mask)) by grind, ih]
    | false =>
      have hct : countTrue mask = countTrue (tail mask) := by simp [countTrue, condNat, hm]
      rw [hct]
      have ih := finProd_mask_pow lam r n (tail mask)
      simp only [Bool.cond_false]
      change (1 - lam) * finProd n (fun i => cond (tail mask i) lam (1 - lam)) *
          r ^ countTrue (tail mask) =
        (1 - lam) * finProd n (fun i => cond (tail mask i) (lam * r) (1 - lam))
      rw [Rat.mul_assoc, ih]

/-- Exact thinning inequality: if `μ = λ ν + (1 - λ) η` (`0 ≤ λ ≤ 1`, `η` a probability law),
and every coordinate-subset slice `live ↦ f (insertAt mask fill live)` has `ν`-expectation at
most `r^(countTrue mask)`, then `wordExpect S μ n f ≤ (1 - λ + λ * r)^n`. -/
theorem thinning_bound
    (S : Enum α) (μ ν η : α → Rat) (lam r : Rat)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hη : ∀ x, 0 ≤ η x) (hηsum : S.total η = 1)
    (hmix : ∀ x, μ x = lam * ν x + (1 - lam) * η x)
    (n : Nat) (f : Word α n → Rat)
    (hslice : ∀ (mask : Word Bool n) (fill : Word α n),
      wordExpect S ν (countTrue mask) (fun live => f (insertAt mask fill live)) ≤
      r ^ (countTrue mask)) :
    wordExpect S μ n f ≤ (1 - lam + lam * r) ^ n := by
  rw [wordExpect_mixture S μ ν η lam hηsum hmix n f]
  have h1 : (boolEnum.words n).total (fun mask =>
        finProd n (fun i => cond (mask i) lam (1 - lam)) *
        wordExpect S η n (fun fill =>
          wordExpect S ν (countTrue mask) (fun live => f (insertAt mask fill live)))) ≤
      (boolEnum.words n).total (fun mask =>
        finProd n (fun i => cond (mask i) (lam * r) (1 - lam))) := by
    apply total_mono
    intro mask
    have hcoeff : 0 ≤ finProd n (fun i => cond (mask i) lam (1 - lam)) :=
      finProd_nonneg n fun i => by cases mask i <;> grind
    have hfill : wordExpect S η n (fun fill =>
          wordExpect S ν (countTrue mask) (fun live => f (insertAt mask fill live))) ≤
        r ^ (countTrue mask) := by
      have hm := wordExpect_mono S η hη n (fun fill => hslice mask fill)
      rwa [wordExpect_const S η hηsum n (r ^ countTrue mask)] at hm
    have := Rat.mul_le_mul_of_nonneg_left hfill hcoeff
    rwa [finProd_mask_pow] at this
  have h2 : (boolEnum.words n).total (fun mask =>
        finProd n (fun i => cond (mask i) (lam * r) (1 - lam))) =
      (1 - lam + lam * r) ^ n := by
    rw [total_words_finProd boolEnum n (fun _ b => cond b (lam * r) (1 - lam))]
    rw [finProd_const]
    have hbool : boolEnum.total (fun b => cond b (lam * r) (1 - lam)) = 1 - lam + lam * r := by
      simp [boolEnum, Enum.total, sum]; grind
    rw [hbool]
  exact Rat.le_trans h1 (h2 ▸ Rat.le_refl)

end HiddenBitGrid
