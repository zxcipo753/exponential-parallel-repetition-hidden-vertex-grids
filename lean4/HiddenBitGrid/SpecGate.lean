import HiddenBitGrid.SidonTheorem

namespace HiddenBitGrid.SpecGate

/-!
# Independent `rfl` SpecGate and Non-Vacuity Witnesses for `HiddenBitGrid`

1. Checks exact type ascription for every headline Lean 4 theorem:
   - `jensen_grid_general` (uniform common-side heterogeneous complete-grid inequality)
   - `conditional_transcript_word_bound` (uniform conditional-transcript column counting)
   - `multifiber_diagonal_bound` (non-vacuous multi-fiber collision-class bound)
   - `s7_exponential_parallel_repetition` & `s7_uniform_exponential_parallel_repetition`
     (end-to-end rational exponential parallel repetition on `S7 = {x + y + z = 3}` with
     sharp `Ω(λ n / K^2)` rate where `K = k1 * k2 * k3`)
   - `sidon_exponential_parallel_repetition` (end-to-end rational exponential parallel
     repetition for every collapsed-diagonal triangle model of size `d ≥ 2`)
2. Exhibits explicit `rfl` rate-formula equalities for `s7NuRate` and `sidonNuRate`.
3. Exhibits concrete positive-length non-vacuity instantiations of `multifiber_diagonal_bound`,
   `s7_uniform_exponential_parallel_repetition` (with genuine `S7WinProb = 6/7 > 0`), and
   `sidon_exponential_parallel_repetition`.
-/

def Spec_jensen_grid_general : Prop :=
  ∀ (a : Axes) (_ha : 0 < a.space.card) (P : a.Point → Prop) (L : Nat),
    (a.space.avg (fun x => ind (P x))) ^ (L ^ a.dim) ≤
    (a.repeatAxes L).space.avg (fun z => ind (a.full L P z))

def Spec_conditional_transcript_word_bound : Prop :=
  ∀ {Ω β : Type} (col : Enum Ω) (_bsEnum : Enum β) (n : Nat)
    (B : Ω → β) (q : β → Rat)
    (W : Word Ω n → Prop) (F : Word β n → Fin n → Ω → Prop),
    (∀ (bs : Word β n) (w : Word Ω n), (∀ i, B (w i) = bs i) → W w → ∀ i, F bs i (w i)) →
    (∀ (bs : Word β n) (i : Fin n),
      col.avg (fun ω => ind (B ω = bs i ∧ F bs i ω)) ≤
      q (bs i) * col.avg (fun ω => ind (B ω = bs i))) →
    (col.words n).avg (fun w => ind (W w)) ≤ (col.avg (fun ω => q (B ω))) ^ n

def Spec_multifiber_diagonal_bound : Prop :=
  ∀ {α β : Type} (H : Enum α) (_S : Enum β) (Φ : α → β)
    (L n : Nat) (witnesses : List (FiberWitness α β L n)),
    (∀ w ∈ witnesses, ∀ d : w.δ, Φ (w.embed d) = w.t) →
    ∀ (W : Word (Word α L) n → Prop),
    (∀ (qs : Word (Word β L) n) (ws : Word (Word α L) n),
      (∀ i a, Φ (ws i a) = qs i a) → W ws →
      ∀ i : Fin n, ∃ w ∈ witnesses,
        ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin L, qs i a = w.t → w.tag qs i a = c → ws i a ≠ w.embed d) →
    ((H.words L).words n).avg (fun ws => ind (W ws)) ≤
    (sum witnesses (fun w => ((w.D.card : Rat) ^ w.tagEnum.card) * (1 - (1 : Rat) / (H.card : Rat)) ^ L)) ^ n

def Spec_s7_exponential_parallel_repetition : Prop :=
  ∀ (G : S7Game), G.IsImperfect →
    ∀ (μ : S7 → Rat), s7Enum.total μ = 1 →
    ∀ (lam : Rat), 0 < lam → lam ≤ 1 → (∀ t : S7, lam * s7Nu t ≤ μ t) →
    ∀ (n : Nat) (S : S7Strategy G n),
      S7WinProb G μ n S ≤ (1 - lam + lam * s7NuRate G.K) ^ n

def Spec_s7_exp_base_lt_one : Prop :=
  ∀ (G : S7Game) (lam : Rat), 0 < lam → 1 - lam + lam * s7NuRate G.K < 1

def Spec_s7_uniform_exponential_parallel_repetition : Prop :=
  ∀ (G : S7Game), G.IsImperfect → ∀ (n : Nat) (S : S7Strategy G n),
    S7WinProb G (fun _ => 1 / 7) n S ≤ (3 / 7 + (4 / 7) * s7NuRate G.K) ^ n

def Spec_sidon_exponential_parallel_repetition : Prop :=
  ∀ (M : CollapsedTriangle) (G : SidonGame M), G.IsImperfect →
    ∀ (μ : M.X1 × M.X2 × M.X3 → Rat), M.prodEnum.total μ = 1 →
    ∀ (lam : Rat), 0 < lam → lam ≤ 1 → (∀ q, lam * M.nu q ≤ μ q) →
    ∀ (n : Nat) (S : SidonStrategy G n),
      SidonWinProb G μ n S ≤ (1 - lam + lam * sidonNuRate M.d G.K) ^ n

def Spec_sidon_exp_base_lt_one : Prop :=
  ∀ (M : CollapsedTriangle) (G : SidonGame M) (lam : Rat),
    0 < lam → 1 - lam + lam * sidonNuRate M.d G.K < 1

theorem gate_jensen_grid_general : Spec_jensen_grid_general :=
  @HiddenBitGrid.jensen_grid_general

theorem gate_conditional_transcript_word_bound : Spec_conditional_transcript_word_bound :=
  @HiddenBitGrid.conditional_transcript_word_bound

theorem gate_multifiber_diagonal_bound : Spec_multifiber_diagonal_bound :=
  @HiddenBitGrid.multifiber_diagonal_bound

theorem gate_s7_exponential_parallel_repetition : Spec_s7_exponential_parallel_repetition :=
  @HiddenBitGrid.s7_exponential_parallel_repetition

theorem gate_s7_exp_base_lt_one : Spec_s7_exp_base_lt_one :=
  @HiddenBitGrid.s7_exp_base_lt_one

theorem gate_s7_uniform_exponential_parallel_repetition : Spec_s7_uniform_exponential_parallel_repetition :=
  @HiddenBitGrid.s7_uniform_exponential_parallel_repetition

theorem gate_sidon_exponential_parallel_repetition : Spec_sidon_exponential_parallel_repetition :=
  @HiddenBitGrid.sidon_exponential_parallel_repetition

theorem gate_sidon_exp_base_lt_one : Spec_sidon_exp_base_lt_one :=
  @HiddenBitGrid.sidon_exp_base_lt_one

/-! ### Explicit `rfl` rate-formula definitions -/

theorem rfl_s7NuRate (K : Nat) :
    s7NuRate K = 1 - ((13423 : Rat) / 131072) / ((216 * K * K : Nat) : Rat) := rfl

theorem rfl_sidonNuRate (d K : Nat) :
    sidonNuRate d K =
      1 - (1 - ((d : Rat) ^ K) * (1 - (1 : Rat) / ((d * (d * d) : Nat) : Rat)) ^
          (d ^ K * (d * (d * d) - 1))) / (((d ^ K * (d * (d * d) - 1)) ^ 3 : Nat) : Rat) := rfl

/-! ### Concrete positive-length non-vacuity instantiations -/

/-- Non-vacuity witness #1: concrete positive-length (`L = 6, n = 1`) application of the
repaired `gate_multifiber_diagonal_bound` on `triEnum`/`s7Enum`/`triMap`, bounding a genuine
event (avoiding seeing both `000` and `111` at coordinate `0`) strictly below `1`. -/
theorem nonvacuity_multifiber_positive_length :
    ((triEnum.words 6).words 1).avg
      (fun ws => ind (∃ b : Bool, ∀ a : Fin 6, ws 0 a ≠ (b, b, b))) ≤
    (117649 : Rat) / 131072 := by
  let w0 : FiberWitness (Bool × Bool × Bool) S7 6 1 :=
    { t := s7Center
      δ := Bool
      D := boolEnum
      embed := fun b => (b, b, b)
      hinj := fun _ _ h => congrArg Prod.fst h
      hd0 := by decide
      τ := Fin 1
      tagEnum := Enum.fin 1
      tag := fun _ _ _ => ⟨0, Nat.zero_lt_one⟩ }
  have hvalid : ∀ w ∈ [w0], ∀ d : w.δ, triMap (w.embed d) = w.t := by
    intro w hw d
    have hw' : w = w0 := by simpa using hw
    subst hw'
    cases d <;> rfl
  have havoid : ∀ (qs : Word (Word S7 6) 1) (ws : Word (Word (Bool × Bool × Bool) 6) 1),
      (∀ i a, triMap (ws i a) = qs i a) →
      (∃ b : Bool, ∀ a : Fin 6, ws 0 a ≠ (b, b, b)) →
      ∀ i : Fin 1, ∃ w ∈ [w0],
        ∀ c : w.τ, ∃ d : w.δ, ∀ a : Fin 6, qs i a = w.t → w.tag qs i a = c → ws i a ≠ w.embed d := by
    intro qs ws _ ⟨b, hb⟩ i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    exact ⟨w0, by simp, fun _ => ⟨b, fun a _ _ => hb a⟩⟩
  have h := gate_multifiber_diagonal_bound triEnum s7Enum triMap 6 1 [w0] hvalid
    (fun ws => ∃ b : Bool, ∀ a : Fin 6, ws 0 a ≠ (b, b, b)) havoid
  have hrhs : (sum [w0] fun w =>
      ((w.D.card : Rat) ^ w.tagEnum.card) * (1 - (1 : Rat) / (triEnum.card : Rat)) ^ 6) ^ 1 =
      (117649 : Rat) / 131072 := by
    simp only [sum, Rat.add_zero, Rat.pow_one, w0, card_triEnum]
    have hbc : (boolEnum.card : Rat) = 2 := rfl
    have hfc : ((Enum.fin 1).card : Nat) = 1 := rfl
    rw [hbc, hfc, Rat.pow_one]
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; grind
  rwa [hrhs] at h

/-- Concrete imperfect `S7Game`: singleton answer alphabets (`K = 1`), rejects `(1,1,1)`,
accepts all 6 non-central triples (true one-round uniform value `6/7`). -/
def rejectCenterS7Game : S7Game where
  k1 := 1
  k2 := 1
  k3 := 1
  hk1 := Nat.zero_lt_one
  hk2 := Nat.zero_lt_one
  hk3 := Nat.zero_lt_one
  pred q _ _ _ := decide (q ≠ s7Center)

theorem rejectCenterS7Game_imperfect : rejectCenterS7Game.IsImperfect := by
  rintro ⟨t1, t2, t3, hall⟩
  have hc := hall s7Center
  simp [rejectCenterS7Game] at hc

def constS7Strat (n : Nat) : S7Strategy rejectCenterS7Game n where
  f1 _ _ := ⟨0, Nat.zero_lt_one⟩
  f2 _ _ := ⟨0, Nat.zero_lt_one⟩
  f3 _ _ := ⟨0, Nat.zero_lt_one⟩

/-- Non-vacuity witness #2: at `n = 1`, `constS7Strat 1` achieves exact uniform win probability
`6/7 > 0`, and `gate_s7_uniform_exponential_parallel_repetition` applies directly to it. -/
theorem nonvacuity_s7_positive_prob :
    S7WinProb rejectCenterS7Game (fun _ => 1 / 7) 1 (constS7Strat 1) = 6 / 7 ∧
    ∀ n : Nat, S7WinProb rejectCenterS7Game (fun _ => 1 / 7) n (constS7Strat n) ≤
      (3 / 7 + (4 / 7) * s7NuRate 1) ^ n := by
  constructor
  · unfold S7WinProb
    rw [wordExpect_succ]
    have hstep : ∀ x : S7,
        wordExpect s7Enum (fun _ => 1 / 7) 0 (fun w => ind (S7AllWin rejectCenterS7Game 1 (constS7Strat 1) (cons x w))) =
        ind (x ≠ s7Center) := by
      intro x
      simp only [wordExpect, Enum.words, Enum.single, Enum.total, sum, finProd_zero,
        Rat.one_mul, Rat.add_zero]
      by_cases hx : x = s7Center
      · rw [ind_of_false (show ¬ (x ≠ s7Center) by simp [hx])]
        apply ind_of_false
        intro hall
        have h0 := hall 0
        simp [cons, rejectCenterS7Game, hx] at h0
      · rw [ind_of_true hx]
        apply ind_of_true
        intro i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        simp [cons, rejectCenterS7Game, hx]
    simp only [hstep]
    have hsum : s7Enum.total (fun x => (1 / 7 : Rat) * ind (x ≠ s7Center)) = 6 / 7 := by
      rw [total_scale]
      have hcnt : s7Enum.total (fun x => ind (x ≠ s7Center)) = 6 := by
        have hind := Enum.avg_ind s7Enum (fun x => x ≠ s7Center)
        rw [Enum.count_except, card_s7Enum] at hind
        unfold Enum.avg at hind
        rw [card_s7Enum] at hind
        have h7 : ((7 : Nat) : Rat) ≠ 0 := by grind
        have := congrArg (fun r : Rat => r * ((7 : Nat) : Rat)) hind
        rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ h7, Rat.mul_one,
          Rat.mul_assoc, Rat.inv_mul_cancel _ h7, Rat.mul_one] at this
        simpa using this
      rw [hcnt]; grind
    exact hsum
  · intro n
    exact gate_s7_uniform_exponential_parallel_repetition rejectCenterS7Game
      rejectCenterS7Game_imperfect n (constS7Strat n)

/-- Concrete `CollapsedTriangle` (`d = 2`, realizing `S7` on `Fin 3`). -/
def fin3Enum : Enum (Fin 3) := Enum.fin 3

def s7AsCollapsedTriangle : CollapsedTriangle where
  d := 2
  hd := Nat.le_refl 2
  X1 := Fin 3
  X2 := Fin 3
  X3 := Fin 3
  e1 := fin3Enum
  e2 := fin3Enum
  e3 := fin3Enum
  c1 := 1
  c2 := 1
  c3 := 1
  φ1 u v := bitDiff (u.val == 1) (v.val == 1)
  φ2 u v := bitDiff (u.val == 1) (v.val == 1)
  φ3 u v := bitDiff (u.val == 1) (v.val == 1)
  diag1 := by decide
  diag2 := by decide
  diag3 := by decide
  off1_ne := by decide
  off2_ne := by decide
  off3_ne := by decide
  off1_inj := by decide
  off2_inj := by decide
  off3_inj := by decide

def rejectCenterSidonGame : SidonGame s7AsCollapsedTriangle where
  k1 := 1
  k2 := 1
  k3 := 1
  hk1 := Nat.zero_lt_one
  hk2 := Nat.zero_lt_one
  hk3 := Nat.zero_lt_one
  pred q _ _ _ :=
    let c : Fin 3 × Fin 3 × Fin 3 := (1, 1, 1)
    let q' : Fin 3 × Fin 3 × Fin 3 := q
    decide (q' ≠ c)

theorem rejectCenterSidonGame_imperfect : rejectCenterSidonGame.IsImperfect := by
  rintro ⟨t1, t2, t3, hall⟩
  have h0 := hall ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  simp [rejectCenterSidonGame, s7AsCollapsedTriangle, CollapsedTriangle.map, bitDiff] at h0

/-- Non-vacuity witness #3: concrete positive-length instantiation of
`gate_sidon_exponential_parallel_repetition` + strict contractivity `< 1`. -/
theorem nonvacuity_sidon_positive_length (n : Nat)
    (S : SidonStrategy rejectCenterSidonGame n) :
    SidonWinProb rejectCenterSidonGame s7AsCollapsedTriangle.nu n S ≤
      (sidonNuRate 2 1) ^ n ∧ sidonNuRate 2 1 < 1 := by
  have h := gate_sidon_exponential_parallel_repetition s7AsCollapsedTriangle rejectCenterSidonGame
    rejectCenterSidonGame_imperfect s7AsCollapsedTriangle.nu s7AsCollapsedTriangle.nu_total_one
    1 (by grind) (by grind) (fun q => by rw [Rat.one_mul]; exact Rat.le_refl) n S
  change SidonWinProb rejectCenterSidonGame s7AsCollapsedTriangle.nu n S ≤
    ((1 : Rat) - 1 + 1 * sidonNuRate 2 1) ^ n at h
  have hbase : (1 : Rat) - 1 + 1 * sidonNuRate 2 1 = sidonNuRate 2 1 := by grind
  rw [hbase] at h
  exact ⟨h, sidonNuRate_lt_one (Nat.le_refl 2)⟩

end HiddenBitGrid.SpecGate
