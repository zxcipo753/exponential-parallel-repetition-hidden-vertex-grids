import HiddenBitGrid.ConditionalGrid

namespace HiddenBitGrid

/-!
# Multi-Fiber Collision-Class Bound (Pass 3B Theorem 3)

Proves the exact collision-class probability bound on `L` independent diagonal rows drawn
uniformly from a finite latent space `H : Enum α` with coarse map `Φ : α → β`:
if at coordinate `i` every winning grid avoids covering a target fiber subset `D_t ⊆ Φ⁻¹(t)`
within any single projected answer tag class (of size at most `K_t`), for at least one type
`t` in a finite family `types`, then the probability of winning all `n` coordinates of an
`L^m` complete grid is at most `(∑_{t ∈ types} |D_t|^{K_t} * (1 - 1 / |H|)^L)^n`.
-/

open Classical in
theorem ind_of_true {p : Prop} (h : p) : ind p = 1 := by
  unfold ind; exact ite_eq_left_iff.mpr fun hn => absurd h hn

open Classical in
theorem ind_of_false {p : Prop} (h : ¬ p) : ind p = 0 := by
  unfold ind; exact ite_eq_right_iff.mpr fun hp => absurd hp h

/-- Indicator union bound: `ind (∃ x ∈ s, P x) ≤ s.total (fun x => ind (P x))`. -/
theorem ind_exists_le_total (s : Enum γ) (P : γ → Prop) :
    ind (∃ x : γ, P x) ≤ s.total (fun x => ind (P x)) := by
  by_cases h : ∃ x : γ, P x
  · obtain ⟨x0, hx0⟩ := h
    have h1 : ind (∃ x : γ, P x) = 1 := by simp [ind, show ∃ x : γ, P x from ⟨x0, hx0⟩]
    rw [h1]
    have h2 : s.total (fun x => ind (x0 = x)) = 1 := by
      have := total_indicator_eq s x0 (fun _ => (1 : Rat))
      simpa [Rat.mul_one] using this
    rw [← h2]
    apply total_mono
    intro x
    apply ind_mono
    intro hxeq
    exact hxeq ▸ hx0
  · rw [show ind (∃ x : γ, P x) = 0 by simp [ind, h]]
    exact total_nonneg s fun _ => ind_nonneg _

/-- Removing one element `a` from a fiber `Φ⁻¹(t)` reduces its probability mass by `1 / |H|`. -/
theorem avg_fiber_remove_one {α β : Type} (H : Enum α) (Φ : α → β) (t : β)
    (a : α) (ha : Φ a = t) :
    H.avg (fun x => ind (Φ x = t ∧ x ≠ a)) =
    H.avg (fun x => ind (Φ x = t)) - (1 : Rat) / (H.card : Rat) := by
  have hpoint : ∀ x : α,
      ind (Φ x = t) = ind (Φ x = t ∧ x ≠ a) + ind (a = x) := by
    intro x
    by_cases hxa : a = x
    · subst hxa
      rw [show ind (Φ a = t) = 1 by simp [ind, ha],
        show ind (Φ a = t ∧ a ≠ a) = 0 by simp [ind],
        show ind (a = a) = 1 by simp [ind], Rat.zero_add]
    · have hxne : x ≠ a := fun h => hxa h.symm
      by_cases hΦ : Φ x = t
      · rw [show ind (Φ x = t) = 1 by simp [ind, hΦ],
          show ind (Φ x = t ∧ x ≠ a) = 1 by simp [ind, hΦ, hxne],
          show ind (a = x) = 0 by simp [ind, hxa], Rat.add_zero]
      · rw [show ind (Φ x = t) = 0 by simp [ind, hΦ],
          show ind (Φ x = t ∧ x ≠ a) = 0 by simp [ind, hΦ],
          show ind (a = x) = 0 by simp [ind, hxa], Rat.add_zero]
  have havg : H.avg (fun x => ind (Φ x = t)) =
      H.avg (fun x => ind (Φ x = t ∧ x ≠ a)) + H.avg (fun x => ind (a = x)) := by
    rw [← Enum.avg_add]
    congr 1; funext x; exact hpoint x
  have hone : H.avg (fun x => ind (a = x)) = (1 : Rat) / (H.card : Rat) := by
    rw [Enum.avg]
    have ht : H.total (fun x => ind (a = x)) = 1 := by
      have := total_indicator_eq H a (fun _ => (1 : Rat))
      simpa [Rat.mul_one] using this
    rw [ht]
  rw [havg, hone]; grind

/-- Fiber probability `ν(t) = H.avg (ind (Φ · = t))`. -/
noncomputable def fiberMass {α β : Type} (H : Enum α) (Φ : α → β) (t : β) : Rat :=
  H.avg (fun x => ind (Φ x = t))

theorem fiberMass_pos {α β : Type} (H : Enum α) (Φ : α → β) (t : β)
    (a : α) (ha : Φ a = t) : 0 < fiberMass H Φ t := by
  have hcard : 0 < H.card := H.card_pos a
  have hge : (1 : Rat) / (H.card : Rat) ≤ fiberMass H Φ t := by
    have hone : H.avg (fun x => ind (a = x)) = (1 : Rat) / (H.card : Rat) := by
      rw [Enum.avg]
      have ht : H.total (fun x => ind (a = x)) = 1 := by
        have := total_indicator_eq H a (fun _ => (1 : Rat))
        simpa [Rat.mul_one] using this
      rw [ht]
    rw [← hone]
    exact H.avg_mono fun x => ind_mono fun h => h ▸ ha
  have hpos : (0 : Rat) < (1 : Rat) / (H.card : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr hcard)
  grind

open Classical in
/-- The single-type survival factor for coarse column `q : Word β L` at type `t`:
each occurrence of `t` multiplies by `(1 - 1 / (|H| * ν(t)))`. -/
noncomputable def typeColumnFactor {α β : Type} (H : Enum α) (Φ : α → β) (t : β)
    (L : Nat) (q : Word β L) : Rat :=
  finProd L (fun a => if q a = t then 1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t else 1)

open Classical in
/-- In a single coarse column `q`, if `h : Word α L` lies in the fiber `∀ a, Φ (h a) = q a`
and NO tag class among `{a | q a = t}` hits every element of `D` (via `embed : δ → α` into `Φ⁻¹(t)`),
then the joint probability of `(∀ a, Φ (h a) = q a) ∧ Avoids` is at most
`|D|^{|Tag|} * typeColumnFactor H Φ t L q * Pr[∀ a, Φ (h a) = q a]`. -/
theorem single_type_column_bound
    {α β δ τ : Type} (H : Enum α) (Φ : α → β) (t : β)
    (D : Enum δ) (embed : δ → α) (hembed : ∀ d : δ, Φ (embed d) = t) (hd0 : 0 < D.card)
    (tagEnum : Enum τ) (L : Nat) (q : Word β L) (tag : Fin L → τ) :
    (H.words L).avg (fun h =>
      ind ((∀ a, Φ (h a) = q a) ∧
        (∀ c : τ, ∃ d : δ, ∀ a : Fin L, q a = t → tag a = c → h a ≠ embed d))) ≤
    ((D.card : Rat) ^ tagEnum.card * typeColumnFactor H Φ t L q) *
      (H.words L).avg (fun h => ind (∀ a, Φ (h a) = q a)) := by
  have hex : ∃ d0 : δ, True := by
    cases e : D.xs with
    | nil => simp [Enum.card, e] at hd0
    | cons d0 _ => exact ⟨d0, trivial⟩
  obtain ⟨d0, _⟩ := hex
  have hνpos : 0 < fiberMass H Φ t := fiberMass_pos H Φ t (embed d0) (hembed d0)
  have hνne : fiberMass H Φ t ≠ 0 := by grind
  -- Choice of one missing element per tag class gives a function `miss : τ → δ`
  have hstep1 : ∀ h : Word α L,
      ind ((∀ a, Φ (h a) = q a) ∧
        (∀ c : τ, ∃ d : δ, ∀ a : Fin L, q a = t → tag a = c → h a ≠ embed d)) ≤
      (tagEnum.maps D).total (fun miss =>
        ind (∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a))))) := by
    intro h
    have h1 : ind ((∀ a, Φ (h a) = q a) ∧
          (∀ c : τ, ∃ d : δ, ∀ a : Fin L, q a = t → tag a = c → h a ≠ embed d)) ≤
        ind (∃ miss : τ → δ, ∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a)))) := by
      apply ind_mono
      intro ⟨hΦ, havoid⟩
      exact ⟨fun c => Classical.choose (havoid c),
        fun a => ⟨hΦ a, fun hqt => Classical.choose_spec (havoid (tag a)) a hqt rfl⟩⟩
    exact Rat.le_trans h1 (ind_exists_le_total (tagEnum.maps D) _)
  have havg1 : (H.words L).avg (fun h =>
        ind ((∀ a, Φ (h a) = q a) ∧
          (∀ c : τ, ∃ d : δ, ∀ a : Fin L, q a = t → tag a = c → h a ≠ embed d))) ≤
      (tagEnum.maps D).total (fun miss =>
        (H.words L).avg (fun h =>
          ind (∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a)))))) := by
    have hle := (H.words L).avg_mono hstep1
    have hswap : (H.words L).avg (fun h =>
          (tagEnum.maps D).total (fun miss =>
            ind (∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a)))))) =
        (tagEnum.maps D).total (fun miss =>
          (H.words L).avg (fun h =>
            ind (∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a)))))) := by
      rw [Enum.avg, total_swap (H.words L) (tagEnum.maps D), Rat.div_def]
      unfold Enum.total
      rw [← Enum.sum_scale_right]
      rfl
    exact Rat.le_trans hle (hswap ▸ Rat.le_refl)
  -- Evaluate each `miss` term exactly!
  have hmissEq : ∀ miss : τ → δ,
      (H.words L).avg (fun h =>
        ind (∀ a : Fin L, Φ (h a) = q a ∧ (q a = t → h a ≠ embed (miss (tag a))))) =
      typeColumnFactor H Φ t L q *
        (H.words L).avg (fun h => ind (∀ a, Φ (h a) = q a)) := by
    intro miss
    simp only [← finProd_ind]
    rw [avg_words_finProd H L (fun i x => ind (Φ x = q i ∧ (q i = t → x ≠ embed (miss (tag i))))),
      avg_words_finProd H L (fun i x => ind (Φ x = q i))]
    unfold typeColumnFactor
    rw [← finProd_mul]
    congr 1; funext a
    by_cases hqt : q a = t
    · subst hqt
      have havg_eq : (H.avg fun x => ind (Φ x = q a ∧ (q a = q a → x ≠ embed (miss (tag a))))) =
          H.avg fun x => ind (Φ x = q a ∧ x ≠ embed (miss (tag a))) := by
        congr 1; funext x
        by_cases h1 : Φ x = q a <;> by_cases h2 : x ≠ embed (miss (tag a)) <;> simp [ind, h1, h2]
      rw [havg_eq]
      have hite : @ite Rat (q a = q a) (Classical.propDecidable _)
          (1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ (q a)) 1 =
          1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ (q a) :=
        ite_eq_left_iff.mpr fun hn => absurd rfl hn
      rw [hite, avg_fiber_remove_one H Φ (q a) (embed (miss (tag a))) (hembed _)]
      change fiberMass H Φ (q a) - (1 : Rat) / (H.card : Rat) =
        (1 - (1 : Rat) / (H.card : Rat) / fiberMass H Φ (q a)) * fiberMass H Φ (q a)
      have hdiv : ((1 : Rat) / (H.card : Rat) / fiberMass H Φ (q a)) * fiberMass H Φ (q a) =
          (1 : Rat) / (H.card : Rat) := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (fiberMass H Φ (q a)) hνne, Rat.mul_one]
      grind
    · have havg_eq : (H.avg fun x => ind (Φ x = q a ∧ (q a = t → x ≠ embed (miss (tag a))))) =
          H.avg fun x => ind (Φ x = q a) := by
        congr 1; funext x
        by_cases h1 : Φ x = q a <;> simp [ind, h1, hqt]
      have hite : @ite Rat (q a = t) (Classical.propDecidable _)
          (1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t) 1 = 1 :=
        ite_eq_right_iff.mpr fun hp => absurd hp hqt
      rw [havg_eq, hite, Rat.one_mul]
  simp only [hmissEq] at havg1
  have hconst : (tagEnum.maps D).total (fun _ =>
        typeColumnFactor H Φ t L q *
          (H.words L).avg (fun h => ind (∀ a, Φ (h a) = q a))) =
      ((D.card : Rat) ^ tagEnum.card * typeColumnFactor H Φ t L q) *
        (H.words L).avg (fun h => ind (∀ a, Φ (h a) = q a)) := by
    rw [Enum.total, sum_const, ← Enum.card, Enum.card_maps, Rat.natCast_pow, Rat.mul_assoc]
  rwa [hconst] at havg1

open Classical in
/-- Exact unconditional average of `typeColumnFactor H Φ t L (Φ ∘ h)` over `h ∈ H^L` is
`(1 - 1 / |H|)^L`. -/
theorem avg_typeColumnFactor
    {α β : Type} (H : Enum α) (Φ : α → β) (t : β) (a0 : α) (ha0 : Φ a0 = t) (L : Nat) :
    (H.words L).avg (fun h => typeColumnFactor H Φ t L (fun i => Φ (h i))) =
    (1 - (1 : Rat) / (H.card : Rat)) ^ L := by
  have hνpos : 0 < fiberMass H Φ t := fiberMass_pos H Φ t a0 ha0
  have hνne : fiberMass H Φ t ≠ 0 := by grind
  unfold typeColumnFactor
  rw [avg_words_finProd H L (fun _ x =>
    if Φ x = t then 1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t else 1), finProd_const]
  congr 1
  have hpt : ∀ x : α,
      (if Φ x = t then 1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t else 1) =
      1 + (-(((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t)) * ind (Φ x = t) := by
    intro x
    by_cases h : Φ x = t
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ind_of_true h]; grind
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ind_of_false h]; grind
  have hHpos : 0 < H.card := H.card_pos a0
  have hrew : H.avg (fun x =>
        if Φ x = t then 1 - ((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t else 1) =
      H.avg (fun _ => (1 : Rat)) +
      (-(((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t)) * H.avg (fun x => ind (Φ x = t)) := by
    rw [← Enum.avg_scale, ← Enum.avg_add]
    congr 1; funext x; exact hpt x
  rw [hrew, H.avg_const hHpos]
  change 1 + (-(((1 : Rat) / (H.card : Rat)) / fiberMass H Φ t)) * fiberMass H Φ t =
    1 - (1 : Rat) / (H.card : Rat)
  rw [Rat.neg_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (fiberMass H Φ t) hνne,
    Rat.mul_one]
  grind

/-- Specification of one target diagonal type in a multi-fiber collision witness
(Pass 3B Theorem 3). The `tag` function is bundled per witness so no global function
over outside/empty-tag witnesses is ever required. -/
structure FiberWitness (α β : Type) (L n : Nat) where
  t : β
  δ : Type
  D : Enum δ
  embed : δ → α
  hinj : Function.Injective embed
  hd0 : 0 < D.card
  τ : Type
  tagEnum : Enum τ
  tag : Word (Word β L) n → Fin n → Fin L → τ

/-- **Pass 3B Theorem 3 (General Multi-Fiber Collision-Class Exponential Bound — Non-Vacuous)**:
Let `H : Enum α` be any finite latent space with coarse map `Φ : α → β` (with `S : Enum β`),
and let `witnesses : List (FiberWitness α β L n)` be any finite list of target diagonal types
whose embedded fiber subsets `w.D` map injectively into `Φ⁻¹(w.t)` and carry their own
transcript-determined tag maps `w.tag`.
Suppose an all-win event `W` on `Word (Word α L) n` satisfies: for every coarse diagonal
transcript `qs` and coordinate `i`, winning prevents EVERY witness `w ∈ witnesses` from
simultaneously having a tag class covering all of `w.D`.
Then the probability of `W` is at most
`(∑_{w ∈ witnesses} |w.D|^{|w.tagEnum|} * (1 - 1 / |H|)^L)^n`. -/
theorem multifiber_diagonal_bound
    {α β : Type} (H : Enum α) (S : Enum β) (Φ : α → β)
    (L n : Nat)
    (witnesses : List (FiberWitness α β L n))
    (hvalid : ∀ w ∈ witnesses, ∀ d : w.δ, Φ (w.embed d) = w.t)
    (W : Word (Word α L) n → Prop)
    (havoid : ∀ (qs : Word (Word β L) n) (ws : Word (Word α L) n),
      (∀ i a, Φ (ws i a) = qs i a) → W ws →
      ∀ i : Fin n, ∃ w ∈ witnesses,
        ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L, qs i a = w.t → w.tag qs i a = c → ws i a ≠ w.embed d) :
    ((H.words L).words n).avg (fun ws => ind (W ws)) ≤
    (sum witnesses (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * (1 - (1 : Rat) / (H.card : Rat)) ^ L)) ^ n := by
  let B : Word α L → Word β L := fun h a => Φ (h a)
  let qFn : Word β L → Rat := fun q =>
    sum witnesses (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * typeColumnFactor H Φ w.t L q)
  let F : Word (Word β L) n → Fin n → Word α L → Prop := fun qs i h =>
    ∃ w ∈ witnesses,
      ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L, qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d
  have himp : ∀ (qs : Word (Word β L) n) (ws : Word (Word α L) n),
      (∀ i, B (ws i) = qs i) → W ws → ∀ i, F qs i (ws i) := by
    intro qs ws hB hW i
    exact havoid qs ws (fun j a => congrFun (hB j) a) hW i
  have hcol : ∀ (qs : Word (Word β L) n) (i : Fin n),
      (H.words L).avg (fun h => ind (B h = qs i ∧ F qs i h)) ≤
      qFn (qs i) * (H.words L).avg (fun h => ind (B h = qs i)) := by
    intro qs i
    have hBeq : ∀ h : Word α L, (B h = qs i) ↔ (∀ a, Φ (h a) = qs i a) :=
      fun h => ⟨fun e a => congrFun e a, fun e => funext e⟩
    have hlhs : (H.words L).avg (fun h => ind (B h = qs i ∧ F qs i h)) =
        (H.words L).avg (fun h => ind ((∀ a, Φ (h a) = qs i a) ∧ F qs i h)) := by
      congr 1; funext h
      by_cases h1 : B h = qs i <;> by_cases h2 : F qs i h
      · simp [ind, h1, h2, (hBeq h).mp h1]
      · simp [ind, h1, h2]
      · have h1' : ¬ ∀ a, Φ (h a) = qs i a := fun hc => h1 ((hBeq h).mpr hc)
        simp [ind, h1, h1']
      · simp [ind, h1, h2]
    have hrhs_eq : (H.words L).avg (fun h => ind (B h = qs i)) =
        (H.words L).avg (fun h => ind (∀ a, Φ (h a) = qs i a)) := by
      congr 1; funext h
      by_cases h1 : B h = qs i
      · simp [ind, h1, (hBeq h).mp h1]
      · have h1' : ¬ ∀ a, Φ (h a) = qs i a := fun hc => h1 ((hBeq h).mpr hc)
        simp [ind, h1, h1']
    rw [hlhs, hrhs_eq]
    -- Induction on `witnesses` for the union bound over types `w ∈ witnesses`
    have hunion : ∀ (wsList : List (FiberWitness α β L n)),
        (∀ w ∈ wsList, ∀ d : w.δ, Φ (w.embed d) = w.t) →
        (H.words L).avg (fun h =>
          ind ((∀ a, Φ (h a) = qs i a) ∧
            ∃ w ∈ wsList, ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
              qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d)) ≤
        sum wsList (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * typeColumnFactor H Φ w.t L (qs i)) *
          (H.words L).avg (fun h => ind (∀ a, Φ (h a) = qs i a)) := by
      intro wsList hval
      induction wsList with
      | nil =>
        have hfalse : ∀ h : Word α L,
            ind ((∀ a, Φ (h a) = qs i a) ∧
              ∃ w ∈ ([] : List (FiberWitness α β L n)), ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
                qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d) = 0 := by
          intro h; simp [ind]
        simp only [hfalse, sum, Rat.zero_mul]
        have hz : (H.words L).avg (fun _ => (0 : Rat)) = 0 := by
          simp [Enum.avg, Enum.total, sum_const, Rat.div_def]
        rw [hz]; exact Rat.le_refl
      | cons w rest ih =>
        have hstep : ∀ h : Word α L,
            ind ((∀ a, Φ (h a) = qs i a) ∧
              ∃ w' ∈ w :: rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) ≤
            ind ((∀ a, Φ (h a) = qs i a) ∧
              ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
                qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d) +
            ind ((∀ a, Φ (h a) = qs i a) ∧
              ∃ w' ∈ rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) := by
          intro h
          by_cases hP : (∀ a, Φ (h a) = qs i a) ∧
              ∃ w' ∈ w :: rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d
          · obtain ⟨hΦ, w', hw'mem, hw'⟩ := hP
            cases List.mem_cons.mp hw'mem with
            | inl heq =>
              cases heq
              have h1 : ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
                    qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d) = 1 :=
                ind_of_true ⟨hΦ, hw'⟩
              have h2 : 0 ≤ ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∃ w' ∈ rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                    qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) := ind_nonneg _
              have h0 : ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∃ w' ∈ w :: rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                    qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) = 1 :=
                ind_of_true ⟨hΦ, w, by simp, hw'⟩
              rw [h0, h1]; grind
            | inr hrest =>
              have h1 : 0 ≤ ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
                    qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d) := ind_nonneg _
              have h2 : ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∃ w' ∈ rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                    qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) = 1 :=
                ind_of_true ⟨hΦ, w', hrest, hw'⟩
              have h0 : ind ((∀ a, Φ (h a) = qs i a) ∧
                  ∃ w' ∈ w :: rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                    qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) = 1 :=
                ind_of_true ⟨hΦ, w', List.mem_cons_of_mem _ hrest, hw'⟩
              rw [h0, h2]; grind
          · have h0 : ind ((∀ a, Φ (h a) = qs i a) ∧
                ∃ w' ∈ w :: rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                  qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d) = 0 :=
              ind_of_false hP
            rw [h0]
            have h1 := ind_nonneg ((∀ a, Φ (h a) = qs i a) ∧
                ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L,
                  qs i a = w.t → w.tag qs i a = c → h a ≠ w.embed d)
            have h2 := ind_nonneg ((∀ a, Φ (h a) = qs i a) ∧
                ∃ w' ∈ rest, ∀ c : w'.τ, ∃ d : w'.δ, ∀ a : Fin L,
                  qs i a = w'.t → w'.tag qs i a = c → h a ≠ w'.embed d)
            grind
        have hle := (H.words L).avg_mono hstep
        rw [Enum.avg_add] at hle
        have hhead := single_type_column_bound H Φ w.t w.D w.embed (hval w (by simp)) w.hd0
          w.tagEnum L (qs i) (w.tag qs i)
        have htail := ih (fun w' hw' => hval w' (by simp [hw']))
        simp only [sum, Rat.add_mul]
        grind
    exact hunion witnesses hvalid
  have hmain := conditional_transcript_word_bound (H.words L) (S.words L) n B qFn W F himp hcol
  -- Now evaluate `(H.words L).avg (fun h => qFn (B h))`
  have havgQ : ∀ (wsList : List (FiberWitness α β L n)),
      (∀ w ∈ wsList, ∀ d : w.δ, Φ (w.embed d) = w.t) →
      (H.words L).avg (fun h =>
        sum wsList (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * typeColumnFactor H Φ w.t L (B h))) =
      sum wsList (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * (1 - (1 : Rat) / (H.card : Rat)) ^ L) := by
    intro wsList hval
    induction wsList with
    | nil =>
      simp only [sum]
      simp [Enum.avg, Enum.total, sum_const, Rat.div_def]
    | cons w rest ih =>
      simp only [sum]
      rw [Enum.avg_add, Enum.avg_scale, ih (fun w' hw' => hval w' (by simp [hw']))]
      congr 1; congr 1
      have hex : ∃ d0 : w.δ, True := by
        cases e : w.D.xs with
        | nil => have := w.hd0; simp [Enum.card, e] at this
        | cons d0 _ => exact ⟨d0, trivial⟩
      obtain ⟨d0, _⟩ := hex
      exact avg_typeColumnFactor H Φ w.t (w.embed d0) (hval w (by simp) d0) L
  have hqEq := havgQ witnesses hvalid
  dsimp [qFn] at hmain
  rw [hqEq] at hmain
  exact hmain

/-- Clean single-fiber specialization of `multifiber_diagonal_bound` (for `S7`, Sidon, and any
single collapsed-diagonal witness): avoids dependent casts across witness lists. -/
theorem single_fiber_diagonal_bound
    {α β δ τ : Type} (H : Enum α) (S : Enum β) (Φ : α → β)
    (t : β) (D : Enum δ) (embed : δ → α)
    (hembed : ∀ d : δ, Φ (embed d) = t) (hd0 : 0 < D.card)
    (tagEnum : Enum τ) (L n : Nat)
    (W : Word (Word α L) n → Prop)
    (tag : Word (Word β L) n → Fin n → Fin L → τ)
    (havoid : ∀ (qs : Word (Word β L) n) (ws : Word (Word α L) n),
      (∀ i a, Φ (ws i a) = qs i a) → W ws →
      ∀ i : Fin n, ∀ c : τ, ∃ d : δ, ∀ a : Fin L,
        qs i a = t → tag qs i a = c → ws i a ≠ embed d) :
    ((H.words L).words n).avg (fun ws => ind (W ws)) ≤
    (((D.card : Rat) ^ tagEnum.card) * (1 - (1 : Rat) / (H.card : Rat)) ^ L) ^ n := by
  let B : Word α L → Word β L := fun h a => Φ (h a)
  let qFn : Word β L → Rat := fun q =>
    ((D.card : Rat) ^ tagEnum.card) * typeColumnFactor H Φ t L q
  let F : Word (Word β L) n → Fin n → Word α L → Prop := fun qs i h =>
    ∀ c : τ, ∃ d : δ, ∀ a : Fin L, qs i a = t → tag qs i a = c → h a ≠ embed d
  have himp : ∀ (qs : Word (Word β L) n) (ws : Word (Word α L) n),
      (∀ i, B (ws i) = qs i) → W ws → ∀ i, F qs i (ws i) :=
    fun qs ws hB hW i => havoid qs ws (fun j a => congrFun (hB j) a) hW i
  have hcol : ∀ (qs : Word (Word β L) n) (i : Fin n),
      (H.words L).avg (fun h => ind (B h = qs i ∧ F qs i h)) ≤
      qFn (qs i) * (H.words L).avg (fun h => ind (B h = qs i)) := by
    intro qs i
    have hBeq : ∀ h : Word α L, (B h = qs i) ↔ (∀ a, Φ (h a) = qs i a) :=
      fun h => ⟨fun e a => congrFun e a, fun e => funext e⟩
    have hlhs : (H.words L).avg (fun h => ind (B h = qs i ∧ F qs i h)) =
        (H.words L).avg (fun h => ind ((∀ a, Φ (h a) = qs i a) ∧ F qs i h)) := by
      congr 1; funext h
      by_cases h1 : B h = qs i <;> by_cases h2 : F qs i h
      · simp [ind, h1, h2, (hBeq h).mp h1]
      · simp [ind, h1, h2]
      · have h1' : ¬ ∀ a, Φ (h a) = qs i a := fun hc => h1 ((hBeq h).mpr hc)
        simp [ind, h1, h1']
      · simp [ind, h1, h2]
    have hrhs_eq : (H.words L).avg (fun h => ind (B h = qs i)) =
        (H.words L).avg (fun h => ind (∀ a, Φ (h a) = qs i a)) := by
      congr 1; funext h
      by_cases h1 : B h = qs i
      · simp [ind, h1, (hBeq h).mp h1]
      · have h1' : ¬ ∀ a, Φ (h a) = qs i a := fun hc => h1 ((hBeq h).mpr hc)
        simp [ind, h1, h1']
    rw [hlhs, hrhs_eq]
    exact single_type_column_bound H Φ t D embed hembed hd0 tagEnum L (qs i) (tag qs i)
  have hmain := conditional_transcript_word_bound (H.words L) (S.words L) n B qFn W F himp hcol
  have hex : ∃ d0 : δ, True := by
    cases e : D.xs with
    | nil => simp [Enum.card, e] at hd0
    | cons d0 _ => exact ⟨d0, trivial⟩
  obtain ⟨d0, _⟩ := hex
  have havgQ : (H.words L).avg (fun h => qFn (B h)) =
      ((D.card : Rat) ^ tagEnum.card) * (1 - (1 : Rat) / (H.card : Rat)) ^ L := by
    dsimp [qFn, B]
    rw [Enum.avg_scale, avg_typeColumnFactor H Φ t (embed d0) (hembed d0) L]
  rw [havgQ] at hmain
  exact hmain

end HiddenBitGrid
