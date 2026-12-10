import HiddenBitGrid.MultiFiber

namespace HiddenBitGrid

/-!
# Track 3 Theorem 1: True Exponential Parallel Repetition on `S7 = {x + y + z = 3}`

Proves 100% end-to-end in Zero-Mathlib Lean 4 (pure `{propext, Classical.choice, Quot.sound}`):
For every imperfect classical three-player game `G` on the seven-triple support
`S7 = {(x, y, z) ∈ (Fin 3)^3 : x + y + z = 3}` with finite answer alphabets of sizes
`k1, k2, k3 ≥ 1` (`K = k1 * k2 * k3`), every
strictly positive rational law `μ` on `S7` (`∑ μ = 1`, `∀ t, 0 < μ t`), and every `n : Nat`,
every `n`-round deterministic strategy `S` satisfies
  `winProb G μ n S ≤ θ(μ, K)^n`
with explicit rational base `θ(μ, K) = 1 - λ + λ * (1 - (13423 / 131072) / (216 * K^2)) < 1`,
where `λ = min_{t ∈ S7} μ(t) / ν(t) > 0` (yielding the sharp `Ω(λ n / K^2)` exponent).
-/

/-- The seven-triple support `S7 = {(x, y, z) ∈ (Fin 3)^3 : x + y + z = 3}`. -/
abbrev S7 := { t : Fin 3 × Fin 3 × Fin 3 // t.1.val + t.2.1.val + t.2.2.val = 3 }

def s7q (x y z : Fin 3) (h : x.val + y.val + z.val = 3) : S7 := ⟨(x, y, z), h⟩

def s7Center : S7 := s7q 1 1 1 rfl

def s7List : List S7 :=
  [ s7q 1 1 1 rfl
  , s7q 0 1 2 rfl
  , s7q 0 2 1 rfl
  , s7q 1 0 2 rfl
  , s7q 1 2 0 rfl
  , s7q 2 0 1 rfl
  , s7q 2 1 0 rfl ]

def s7Enum : Enum S7 where
  xs := s7List
  unique := by decide
  mem := by
    rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, hsum⟩
    dsimp only at hsum
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    have : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases ‹x = 0 ∨ x = 1 ∨ x = 2› with rfl | rfl | rfl <;>
    rcases ‹y = 0 ∨ y = 1 ∨ y = 2› with rfl | rfl | rfl <;>
    rcases ‹z = 0 ∨ z = 1 ∨ z = 2› with rfl | rfl | rfl <;>
    (try omega) <;>
    simp [s7List, s7q]

@[simp] theorem card_s7Enum : s7Enum.card = 7 := rfl

/-- The triangle-vertex difference map `(u, v, w) ↦ (1 + u - v, 1 + v - w, 1 + w - u)`. -/
def bitDiff (a b : Bool) : Fin 3 :=
  match a, b with
  | false, false => 1
  | true,  true  => 1
  | false, true  => 0
  | true,  false => 2

def triMap (t : Bool × Bool × Bool) : S7 :=
  ⟨(bitDiff t.1 t.2.1, bitDiff t.2.1 t.2.2, bitDiff t.2.2 t.1), by
    cases t with
    | mk u p => cases p with
      | mk v w => cases u <;> cases v <;> cases w <;> decide⟩

/-- The latent 3-bit space `{0, 1}^3` (8 elements). -/
def triEnum : Enum (Bool × Bool × Bool) := boolEnum.prod (boolEnum.prod boolEnum)

@[simp] theorem card_triEnum : triEnum.card = 8 := rfl

/-- The auxiliary fair-vertex law `ν` on `S7`: `1/4` at `(1, 1, 1)` and `1/8` at each permutation. -/
def s7Nu (t : S7) : Rat := if t = s7Center then 1 / 4 else 1 / 8

theorem s7Nu_pos (t : S7) : 0 < s7Nu t := by
  unfold s7Nu; split <;> grind

theorem s7Nu_eq_fiberMass (t : S7) : s7Nu t = fiberMass triEnum triMap t := by
  rw [fiberMass, Enum.avg_ind, Enum.count_eq_filter, card_triEnum]
  have hcongr : ∀ q : S7,
      (triEnum.xs.filter (fun x => @decide (triMap x = q) (Classical.propDecidable _))).length =
      (triEnum.xs.filter (fun x => decide (triMap x = q))).length := by
    intro q
    congr 1
    apply List.filter_congr
    intro x _
    by_cases h : triMap x = q <;> simp [h]
  rw [hcongr t]
  have hmem := s7Enum.mem t
  simp only [s7Enum, s7List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 1 1 1 rfl))).length = 2 := by decide
    have hnu : s7Nu (s7q 1 1 1 rfl) = 1 / 4 := by simp [s7Nu, s7Center]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 0 1 2 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 0 1 2 rfl) = 1 / 8 := by
      have : s7q 0 1 2 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 0 2 1 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 0 2 1 rfl) = 1 / 8 := by
      have : s7q 0 2 1 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 1 0 2 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 1 0 2 rfl) = 1 / 8 := by
      have : s7q 1 0 2 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 1 2 0 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 1 2 0 rfl) = 1 / 8 := by
      have : s7q 1 2 0 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 2 0 1 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 2 0 1 rfl) = 1 / 8 := by
      have : s7q 2 0 1 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind
  · have hc : (triEnum.xs.filter (fun x => decide (triMap x = s7q 2 1 0 rfl))).length = 1 := by decide
    have hnu : s7Nu (s7q 2 1 0 rfl) = 1 / 8 := by
      have : s7q 2 1 0 rfl ≠ s7Center := by decide
      simp [s7Nu, this]
    rw [hc, hnu]; grind

/-- A classical three-player game on `S7` with finite nonempty answer alphabets `Fin k1, Fin k2, Fin k3`. -/
structure S7Game where
  k1 : Nat
  k2 : Nat
  k3 : Nat
  hk1 : 0 < k1
  hk2 : 0 < k2
  hk3 : 0 < k3
  pred : S7 → Fin k1 → Fin k2 → Fin k3 → Bool

def S7Game.K (G : S7Game) : Nat := G.k1 * G.k2 * G.k3

theorem S7Game.K_pos (G : S7Game) : 0 < G.K :=
  Nat.mul_pos (Nat.mul_pos G.hk1 G.hk2) G.hk3

/-- A deterministic one-round table wins every triple of `S7`. -/
def S7Game.HasPerfectTable (G : S7Game) : Prop :=
  ∃ (t1 : Fin 3 → Fin G.k1) (t2 : Fin 3 → Fin G.k2) (t3 : Fin 3 → Fin G.k3),
    ∀ q : S7, G.pred q (t1 q.1.1) (t2 q.1.2.1) (t3 q.1.2.2) = true

/-- Imperfection: no deterministic one-round table wins all seven triples of `S7`. -/
def S7Game.IsImperfect (G : S7Game) : Prop := ¬ G.HasPerfectTable

/-- A deterministic `n`-round repeated strategy: each player maps its entire length-`n`
question word to a length-`n` answer word. -/
structure S7Strategy (G : S7Game) (n : Nat) where
  f1 : Word (Fin 3) n → Word (Fin G.k1) n
  f2 : Word (Fin 3) n → Word (Fin G.k2) n
  f3 : Word (Fin 3) n → Word (Fin G.k3) n

/-- All-coordinate winning event on a length-`n` sequence of `S7` questions. -/
def S7AllWin (G : S7Game) (n : Nat) (S : S7Strategy G n) (qs : Word S7 n) : Prop :=
  ∀ i : Fin n,
    G.pred (qs i)
      (S.f1 (fun j => (qs j).1.1) i)
      (S.f2 (fun j => (qs j).1.2.1) i)
      (S.f3 (fun j => (qs j).1.2.2) i) = true

/-- Exact winning probability of strategy `S` under product law `μ^⊗n`. -/
noncomputable def S7WinProb (G : S7Game) (μ : S7 → Rat) (n : Nat) (S : S7Strategy G n) : Rat :=
  wordExpect s7Enum μ n (fun qs => ind (S7AllWin G n S qs))

/-- Restricting an `n`-round strategy by fixing the `false` coordinates of `mask` to `fill`
produces a valid `(countTrue mask)`-round strategy whose all-win event is implied by
winning on `insertAt mask fill live`. -/
def S7Strategy.restrict {G : S7Game} {n : Nat} (S : S7Strategy G n)
    (mask : Word Bool n) (fill : Word S7 n) : S7Strategy G (countTrue mask) where
  f1 w := fun j => S.f1 (insertAt mask (fun i => (fill i).1.1) w) (livePos mask j)
  f2 w := fun j => S.f2 (insertAt mask (fun i => (fill i).1.2.1) w) (livePos mask j)
  f3 w := fun j => S.f3 (insertAt mask (fun i => (fill i).1.2.2) w) (livePos mask j)
where
  livePos : {m : Nat} → (mask : Word Bool m) → Fin (countTrue mask) → Fin m
  | 0, _, j => j.elim0
  | _ + 1, mask, j => livePosStep (mask 0) (tail mask) (livePos (tail mask)) j
  livePosStep {m : Nat} :
      (b : Bool) → (ms : Word Bool m) → (Fin (countTrue ms) → Fin m) →
      Fin (condNat b (countTrue ms + 1) (countTrue ms)) → Fin (m + 1)
  | true, _, recFn, j => Fin.cases 0 (fun k => (recFn k).succ) j
  | false, _, recFn, j => (recFn j).succ

theorem insertAt_livePos_step {m : Nat} (b : Bool) (ms : Word Bool m)
    (x0 : α) (fill : Word α m)
    (live : Word α (condNat b (countTrue ms + 1) (countTrue ms)))
    (ih : ∀ (l : Word α (countTrue ms)) (k : Fin (countTrue ms)),
      insertAt ms fill l (S7Strategy.restrict.livePos ms k) = l k)
    (j : Fin (condNat b (countTrue ms + 1) (countTrue ms))) :
    insertAtStep b ms x0 fill (insertAt ms) live
      (S7Strategy.restrict.livePosStep b ms (S7Strategy.restrict.livePos ms) j) = live j := by
  cases b with
  | true =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact ih (tail live) k
  | false =>
    exact ih live j

theorem insertAt_livePos : ∀ {m : Nat} (mask : Word Bool m) (fill : Word α m)
    (live : Word α (countTrue mask)) (j : Fin (countTrue mask)),
    insertAt mask fill live (S7Strategy.restrict.livePos mask j) = live j
  | 0, _, _, _, j => j.elim0
  | _ + 1, mask, fill, live, j =>
    insertAt_livePos_step (mask 0) (tail mask) (fill 0) (tail fill) live
      (fun l k => insertAt_livePos (tail mask) (tail fill) l k) j

theorem S7AllWin_restrict {G : S7Game} {n : Nat} (S : S7Strategy G n)
    (mask : Word Bool n) (fill : Word S7 n) (live : Word S7 (countTrue mask))
    (h : S7AllWin G n S (insertAt mask fill live)) :
    S7AllWin G (countTrue mask) (S.restrict mask fill) live := by
  intro j
  have hi := h (S7Strategy.restrict.livePos mask j)
  rw [insertAt_livePos mask fill live j] at hi
  have h1 : (fun i => (insertAt mask fill live i).1.1) =
      insertAt mask (fun i => (fill i).1.1) (fun k => (live k).1.1) :=
    funext fun i => map_insertAt (fun q : S7 => q.1.1) mask fill live i
  have h2 : (fun i => (insertAt mask fill live i).1.2.1) =
      insertAt mask (fun i => (fill i).1.2.1) (fun k => (live k).1.2.1) :=
    funext fun i => map_insertAt (fun q : S7 => q.1.2.1) mask fill live i
  have h3 : (fun i => (insertAt mask fill live i).1.2.2) =
      insertAt mask (fun i => (fill i).1.2.2) (fun k => (live k).1.2.2) :=
    funext fun i => map_insertAt (fun q : S7 => q.1.2.2) mask fill live i
  rw [h1, h2, h3] at hi
  exact hi

/-- Pushing forward uniform `triEnum` along `triMap` equals `s7Nu`-expectation. -/
theorem triEnum_avg_eq_s7Nu_total (f : S7 → Rat) :
    triEnum.avg (fun t => f (triMap t)) = s7Enum.total (fun q => s7Nu q * f q) := by
  have h1 : ∀ t : Bool × Bool × Bool,
      f (triMap t) = s7Enum.total (fun q => ind (triMap t = q) * f q) :=
    fun t => (total_indicator_eq s7Enum (triMap t) f).symm
  simp only [h1]
  rw [Enum.avg, total_swap triEnum s7Enum, Rat.div_def]
  unfold Enum.total
  rw [← Enum.sum_scale_right]
  congr 1; funext q
  rw [Enum.sum_scale_right]
  have h2 : (sum triEnum.xs fun a => ind (triMap a = q)) * f q * (triEnum.card : Rat)⁻¹ =
      fiberMass triEnum triMap q * f q := by
    change (triEnum.total (fun a => ind (triMap a = q)) * f q) * (triEnum.card : Rat)⁻¹ =
      (triEnum.total (fun a => ind (triMap a = q)) / (triEnum.card : Rat)) * f q
    rw [Rat.div_def]; grind
  rw [h2, ← s7Nu_eq_fiberMass]

theorem avg_triWords_eq_wordExpect_s7Nu :
    ∀ (n : Nat) (f : Word S7 n → Rat),
      (triEnum.words n).avg (fun w => f (fun i => triMap (w i))) =
      wordExpect s7Enum s7Nu n f
  | 0, f => by
    simp only [wordExpect, Enum.words, Enum.single, Enum.avg, Enum.total, Enum.card, sum,
      finProd_zero, Rat.one_mul, Rat.add_zero, List.length_cons, List.length_nil]
    have h0 : (fun i : Fin 0 => triMap (Fin.elim0 i)) = Fin.elim0 := funext fun i => i.elim0
    rw [h0]; grind
  | n + 1, f => by
    rw [Enum.avg_words_succ, wordExpect_succ]
    have hstep : ∀ t : Bool × Bool × Bool,
        (triEnum.words n).avg (fun w => f (fun i => triMap (cons t w i))) =
        wordExpect s7Enum s7Nu n (fun qs => f (cons (triMap t) qs)) := by
      intro t
      have harg : ∀ w : Word (Bool × Bool × Bool) n,
          (fun i : Fin (n + 1) => triMap (cons t w i)) = cons (triMap t) (fun i => triMap (w i)) := by
        intro w; funext i; cases i using Fin.cases <;> rfl
      simp only [harg]
      exact avg_triWords_eq_wordExpect_s7Nu n (fun qs => f (cons (triMap t) qs))
    simp only [hstep]
    exact triEnum_avg_eq_s7Nu_total (fun q => wordExpect s7Enum s7Nu n (fun qs => f (cons q qs)))

/-- Re-index `Word (Bool × Bool × Bool) n` as `(Word Bool n) × (Word Bool n) × (Word Bool n)`. -/
theorem avg_tri3_eq_avg_triWords (n : Nat) (f : Word Bool n → Word Bool n → Word Bool n → Rat) :
    (boolEnum.words n).avg (fun u =>
      (boolEnum.words n).avg (fun v =>
        (boolEnum.words n).avg (fun w => f u v w))) =
    (triEnum.words n).avg (fun z => f (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2)) := by
  let e : Word Bool n × Word Bool n × Word Bool n → Word (Bool × Bool × Bool) n :=
    fun p i => (p.1 i, p.2.1 i, p.2.2 i)
  let d : Word (Bool × Bool × Bool) n → Word Bool n × Word Bool n × Word Bool n :=
    fun z => (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2)
  have h := Enum.avg_bij ((boolEnum.words n).prod ((boolEnum.words n).prod (boolEnum.words n)))
    (triEnum.words n) e d (fun _ => rfl) (fun _ => rfl)
    (fun z => f (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2))
  simpa only [Enum.avg_prod, e] using h

/-- **Core Recombination Lemma (§1.2 of Track 3)**:
Suppose an `L × L × L` tripartite grid `(U, V, W)` wins at coordinate `i` on every play
`(a, b, c) ∈ (Fin L)^3`. If two diagonal indices `a, b : Fin L` have the SAME deterministic
answer triple at coordinate `i`, with `a` having hidden bit `000` and `b` having hidden bit
`111` at coordinate `i`, then the 8 plays in `{a, b}^3` recombine into a valid one-round
deterministic table winning ALL SEVEN triples of `S7` — contradicting `G.IsImperfect`! -/
theorem s7_recombination_contradiction
    (G : S7Game) (n L : Nat) (S : S7Strategy G n)
    (U V W : Word (Word Bool n) L)
    (hgrid : ∀ a b c : Fin L,
      S7AllWin G n S (fun j => triMap (U a j, V b j, W c j)))
    (i : Fin n) (a b : Fin L)
    (ha : (U a i, V a i, W a i) = (false, false, false))
    (hb : (U b i, V b i, W b i) = (true, true, true))
    (htag1 : S.f1 (fun j => bitDiff (U a j) (V a j)) i =
             S.f1 (fun j => bitDiff (U b j) (V b j)) i)
    (htag2 : S.f2 (fun j => bitDiff (V a j) (W a j)) i =
             S.f2 (fun j => bitDiff (V b j) (W b j)) i)
    (htag3 : S.f3 (fun j => bitDiff (W a j) (U a j)) i =
             S.f3 (fun j => bitDiff (W b j) (U b j)) i) :
    G.HasPerfectTable := by
  have hua : U a i = false := congrArg Prod.fst ha
  have hva : V a i = false := congrArg (fun p => p.2.1) ha
  have hwa : W a i = false := congrArg (fun p => p.2.2) ha
  have hub : U b i = true := congrArg Prod.fst hb
  have hvb : V b i = true := congrArg (fun p => p.2.1) hb
  have hwb : W b i = true := congrArg (fun p => p.2.2) hb
  -- Define the one-round deterministic table `(t1, t2, t3)` from the ordered pairs `(a,b),(a,a),(b,a)`
  let t1 : Fin 3 → Fin G.k1 := fun x =>
    match x with
    | ⟨0, _⟩ => S.f1 (fun j => bitDiff (U a j) (V b j)) i
    | ⟨1, _⟩ => S.f1 (fun j => bitDiff (U a j) (V a j)) i
    | ⟨2, _⟩ => S.f1 (fun j => bitDiff (U b j) (V a j)) i
  let t2 : Fin 3 → Fin G.k2 := fun y =>
    match y with
    | ⟨0, _⟩ => S.f2 (fun j => bitDiff (V a j) (W b j)) i
    | ⟨1, _⟩ => S.f2 (fun j => bitDiff (V a j) (W a j)) i
    | ⟨2, _⟩ => S.f2 (fun j => bitDiff (V b j) (W a j)) i
  let t3 : Fin 3 → Fin G.k3 := fun z =>
    match z with
    | ⟨0, _⟩ => S.f3 (fun j => bitDiff (W a j) (U b j)) i
    | ⟨1, _⟩ => S.f3 (fun j => bitDiff (W a j) (U a j)) i
    | ⟨2, _⟩ => S.f3 (fun j => bitDiff (W b j) (U a j)) i
  refine ⟨t1, t2, t3, ?_⟩
  intro q
  have hmem := s7Enum.mem q
  simp only [s7Enum, s7List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- (1, 1, 1) from play (a, a, a)
    have hw := hgrid a a a i; dsimp only [triMap] at hw
    have hq : triMap (U a i, V a i, W a i) = s7q 1 1 1 rfl := by
      simp [triMap, hua, hva, hwa, bitDiff, s7q]
    have hw' := hgrid a a a i; dsimp only at hw'; rw [hq] at hw'; exact hw'
  · -- (0, 1, 2) from play (a, b, b)
    have hq : triMap (U a i, V b i, W b i) = s7q 0 1 2 rfl := by
      simp [triMap, hua, hvb, hwb, bitDiff, s7q]
    have hw := hgrid a b b i; dsimp only at hw; rw [hq] at hw
    change G.pred (s7q 0 1 2 rfl)
      (S.f1 (fun j => bitDiff (U a j) (V b j)) i)
      (S.f2 (fun j => bitDiff (V a j) (W a j)) i)
      (S.f3 (fun j => bitDiff (W b j) (U a j)) i) = true
    rw [htag2]; exact hw
  · -- (0, 2, 1) from play (a, b, a)
    have hq : triMap (U a i, V b i, W a i) = s7q 0 2 1 rfl := by
      simp [triMap, hua, hvb, hwa, bitDiff, s7q]
    have hw := hgrid a b a i; dsimp only at hw; rw [hq] at hw; exact hw
  · -- (1, 0, 2) from play (a, a, b)
    have hq : triMap (U a i, V a i, W b i) = s7q 1 0 2 rfl := by
      simp [triMap, hua, hva, hwb, bitDiff, s7q]
    have hw := hgrid a a b i; dsimp only at hw; rw [hq] at hw; exact hw
  · -- (1, 2, 0) from play (b, b, a)
    have hq : triMap (U b i, V b i, W a i) = s7q 1 2 0 rfl := by
      simp [triMap, hub, hvb, hwa, bitDiff, s7q]
    have hw := hgrid b b a i; dsimp only at hw; rw [hq] at hw
    change G.pred (s7q 1 2 0 rfl)
      (S.f1 (fun j => bitDiff (U a j) (V a j)) i)
      (S.f2 (fun j => bitDiff (V b j) (W a j)) i)
      (S.f3 (fun j => bitDiff (W a j) (U b j)) i) = true
    rw [htag1]; exact hw
  · -- (2, 0, 1) from play (b, a, b)
    have hq : triMap (U b i, V a i, W b i) = s7q 2 0 1 rfl := by
      simp [triMap, hub, hva, hwb, bitDiff, s7q]
    have hw := hgrid b a b i; dsimp only at hw; rw [hq] at hw
    change G.pred (s7q 2 0 1 rfl)
      (S.f1 (fun j => bitDiff (U b j) (V a j)) i)
      (S.f2 (fun j => bitDiff (V a j) (W b j)) i)
      (S.f3 (fun j => bitDiff (W a j) (U a j)) i) = true
    rw [htag3]; exact hw
  · -- (2, 1, 0) from play (b, a, a)
    have hq : triMap (U b i, V a i, W a i) = s7q 2 1 0 rfl := by
      simp [triMap, hub, hva, hwa, bitDiff, s7q]
    have hw := hgrid b a a i; dsimp only at hw; rw [hq] at hw; exact hw

/-- Exact power bound on the auxiliary triangle law `s7Nu`:
for EVERY `L : Nat`, EVERY `n : Nat`, and EVERY `n`-round strategy `S` for an imperfect game `G`,
  `(S7WinProb G s7Nu n S)^(L^3) ≤ (2^G.K * (7/8)^L)^n`. -/
theorem s7_nu_grid_power_bound (G : S7Game) (himp : G.IsImperfect) (n L : Nat)
    (S : S7Strategy G n) :
    (S7WinProb G s7Nu n S) ^ (L ^ 3) ≤
    (((2 : Rat) ^ G.K) * ((7 : Rat) / 8) ^ L) ^ n := by
  -- Step 1: express `S7WinProb G s7Nu n S` as tripartite average over `(U, V, W)` and apply `jensen_three`
  have hprob : S7WinProb G s7Nu n S =
      (boolEnum.words n).avg (fun u =>
        (boolEnum.words n).avg (fun v =>
          (boolEnum.words n).avg (fun w =>
            ind (S7AllWin G n S (fun i => triMap (u i, v i, w i)))))) := by
    unfold S7WinProb
    rw [avg_tri3_eq_avg_triWords]
    dsimp only
    exact (avg_triWords_eq_wordExpect_s7Nu n (fun qs => ind (S7AllWin G n S qs))).symm
  rw [hprob]
  have hcard : 0 < (boolEnum.words n).card := by
    rw [Enum.card_words]; exact Nat.pow_pos (by decide)
  have hj := jensen_three (boolEnum.words n) (boolEnum.words n) (boolEnum.words n)
    hcard hcard hcard (fun u v w => S7AllWin G n S (fun i => triMap (u i, v i, w i))) L
  -- Step 2: transpose `((Bool^n)^L)^3` into `((Bool^3)^L)^n` via `Enum.avg_bij`
  let Wgrid : Word (Word (Bool × Bool × Bool) L) n → Prop := fun ws =>
    ∀ a b c : Fin L, S7AllWin G n S (fun j => triMap ((ws j a).1, (ws j b).2.1, (ws j c).2.2))
  have hbij :
      ((boolEnum.words n).words L).avg (fun U =>
        ((boolEnum.words n).words L).avg (fun V =>
          ((boolEnum.words n).words L).avg (fun W =>
            ind (∀ a b c : Fin L, S7AllWin G n S (fun j => triMap (U a j, V b j, W c j)))))) =
      ((triEnum.words L).words n).avg (fun ws => ind (Wgrid ws)) := by
    let e : Word (Word Bool n) L × Word (Word Bool n) L × Word (Word Bool n) L →
        Word (Word (Bool × Bool × Bool) L) n :=
      fun p j a => (p.1 a j, p.2.1 a j, p.2.2 a j)
    let d : Word (Word (Bool × Bool × Bool) L) n →
        Word (Word Bool n) L × Word (Word Bool n) L × Word (Word Bool n) L :=
      fun ws => (fun a j => (ws j a).1, fun a j => (ws j a).2.1, fun a j => (ws j a).2.2)
    have h := Enum.avg_bij
      (((boolEnum.words n).words L).prod (((boolEnum.words n).words L).prod ((boolEnum.words n).words L)))
      ((triEnum.words L).words n) e d (fun _ => rfl) (fun _ => rfl)
      (fun ws => ind (Wgrid ws))
    simpa only [Enum.avg_prod, e, Wgrid] using h
  rw [hbij] at hj
  -- Step 3: apply `single_fiber_diagonal_bound` with the central fiber witness `(000, 111)`
  let tagEnum : Enum (Fin G.k1 × Fin G.k2 × Fin G.k3) :=
    (Enum.fin G.k1).prod ((Enum.fin G.k2).prod (Enum.fin G.k3))
  have htagCard : tagEnum.card = G.K := by
    simp [tagEnum, S7Game.K, Nat.mul_assoc]
  let tagFn : Word (Word S7 L) n → Fin n → Fin L → Fin G.k1 × Fin G.k2 × Fin G.k3 :=
    fun qs i a =>
      (S.f1 (fun j => (qs j a).1.1) i,
       S.f2 (fun j => (qs j a).1.2.1) i,
       S.f3 (fun j => (qs j a).1.2.2) i)
  have havoid : ∀ (qs : Word (Word S7 L) n) (ws : Word (Word (Bool × Bool × Bool) L) n),
      (∀ i a, triMap (ws i a) = qs i a) → Wgrid ws →
      ∀ i : Fin n, ∀ c : Fin G.k1 × Fin G.k2 × Fin G.k3,
        ∃ d : Bool, ∀ a : Fin L, qs i a = s7Center → tagFn qs i a = c → ws i a ≠ (d, d, d) := by
    intro qs ws hΦ hW i c
    by_cases h0 : ∃ a : Fin L, qs i a = s7Center ∧ tagFn qs i a = c ∧ ws i a = (false, false, false)
    · by_cases h1 : ∃ b : Fin L, qs i b = s7Center ∧ tagFn qs i b = c ∧ ws i b = (true, true, true)
      · obtain ⟨a, _, hta, hwa⟩ := h0
        obtain ⟨b, _, htb, hwb⟩ := h1
        have htab : tagFn qs i a = tagFn qs i b := hta.trans htb.symm
        have hq1 : ∀ x : Fin L, (fun j => (qs j x).1.1) = (fun j => bitDiff (ws j x).1 (ws j x).2.1) := by
          intro x; funext j; rw [← hΦ j x]; rfl
        have hq2 : ∀ x : Fin L, (fun j => (qs j x).1.2.1) = (fun j => bitDiff (ws j x).2.1 (ws j x).2.2) := by
          intro x; funext j; rw [← hΦ j x]; rfl
        have hq3 : ∀ x : Fin L, (fun j => (qs j x).1.2.2) = (fun j => bitDiff (ws j x).2.2 (ws j x).1) := by
          intro x; funext j; rw [← hΦ j x]; rfl
        have htag1 : S.f1 (fun j => bitDiff (ws j a).1 (ws j a).2.1) i =
            S.f1 (fun j => bitDiff (ws j b).1 (ws j b).2.1) i := by
          rw [← hq1 a, ← hq1 b]; exact congrArg Prod.fst htab
        have htag2 : S.f2 (fun j => bitDiff (ws j a).2.1 (ws j a).2.2) i =
            S.f2 (fun j => bitDiff (ws j b).2.1 (ws j b).2.2) i := by
          rw [← hq2 a, ← hq2 b]; exact congrArg (fun p => p.2.1) htab
        have htag3 : S.f3 (fun j => bitDiff (ws j a).2.2 (ws j a).1) i =
            S.f3 (fun j => bitDiff (ws j b).2.2 (ws j b).1) i := by
          rw [← hq3 a, ← hq3 b]; exact congrArg (fun p => p.2.2) htab
        have hperf := s7_recombination_contradiction G n L S
          (fun x j => (ws j x).1) (fun x j => (ws j x).2.1) (fun x j => (ws j x).2.2)
          hW i a b hwa hwb htag1 htag2 htag3
        exact absurd hperf himp
      · refine ⟨true, fun b hqb htb hwb => h1 ⟨b, hqb, htb, hwb⟩⟩
    · refine ⟨false, fun a hqa hta hwa => h0 ⟨a, hqa, hta, hwa⟩⟩
  have hdiag := single_fiber_diagonal_bound triEnum s7Enum triMap s7Center boolEnum
    (fun b => (b, b, b)) (fun b => by cases b <;> rfl) (by decide) tagEnum L n Wgrid tagFn havoid
  have hbase : (((boolEnum.card : Rat) ^ tagEnum.card) * (1 - (1 : Rat) / (triEnum.card : Rat)) ^ L) =
      ((2 : Rat) ^ G.K) * ((7 : Rat) / 8) ^ L := by
    rw [htagCard, card_triEnum]
    have hbc : (boolEnum.card : Rat) = 2 := rfl
    have h78 : (1 : Rat) - (1 : Rat) / ((8 : Nat) : Rat) = (7 : Rat) / 8 := by grind
    rw [hbc, h78]
  rw [hbase] at hdiag
  exact Rat.le_trans hj hdiag

/-- Explicit sharp rational decay base under `s7Nu` at `L = 6 * K`:
`r_K = 1 - (13423 / 131072) / (216 * K^2) < 1`, giving the sharp `Ω(n / K^2)` exponent! -/
def s7NuRate (K : Nat) : Rat :=
  1 - ((13423 : Rat) / 131072) / ((216 * K * K : Nat) : Rat)

theorem s7NuRate_nonneg {K : Nat} (hK : 0 < K) : 0 ≤ s7NuRate K := by
  unfold s7NuRate
  have hM : 0 < 216 * K * K := Nat.mul_pos (Nat.mul_pos (by decide) hK) hK
  have h1 : (1 - ((117649 : Rat) / 131072)) = (13423 : Rat) / 131072 := by grind
  rw [← h1]
  exact rat_root_base_nonneg (by grind) (by grind) hM

theorem s7NuRate_lt_one {K : Nat} (hK : 0 < K) : s7NuRate K < 1 := by
  unfold s7NuRate
  have hM : 0 < 216 * K * K := Nat.mul_pos (Nat.mul_pos (by decide) hK) hK
  have h1 : (1 - ((117649 : Rat) / 131072)) = (13423 : Rat) / 131072 := by grind
  rw [← h1]
  exact rat_root_base_lt_one (by grind) hM

theorem s7_nu_sharp_exp_bound (G : S7Game) (himp : G.IsImperfect) (n : Nat)
    (S : S7Strategy G n) :
    S7WinProb G s7Nu n S ≤ (s7NuRate G.K) ^ n := by
  have hK : 0 < G.K := G.K_pos
  have hM : 0 < 216 * G.K * G.K := Nat.mul_pos (Nat.mul_pos (by decide) hK) hK
  have hpow := s7_nu_grid_power_bound G himp n (6 * G.K) S
  have hnum : ((2 : Rat) ^ G.K) * ((7 : Rat) / 8) ^ (6 * G.K) =
      ((117649 : Rat) / 131072) ^ G.K := by
    rw [pow_mul, ← mul_pow]
    have h6 : (2 : Rat) * ((7 : Rat) / 8) ^ 6 = (117649 : Rat) / 131072 := by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; grind
    rw [h6]
  rw [hnum] at hpow
  have hexp : (6 * G.K) ^ 3 = (216 * G.K * G.K) * G.K := by
    have : ∀ k : Nat, (6 * k) ^ 3 = (216 * k * k) * k := by
      intro k; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
    exact this G.K
  rw [hexp, pow_mul] at hpow
  have hrhs_eq : (((117649 : Rat) / 131072) ^ G.K) ^ n = (((117649 : Rat) / 131072) ^ n) ^ G.K := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hrhs_eq] at hpow
  -- Cancel the outer `K`-th power (`K ≥ 1`)
  have hδ0 : 0 ≤ S7WinProb G s7Nu n S :=
    wordExpect_nonneg s7Enum s7Nu (fun t => by have := s7Nu_pos t; grind) n (fun _ => ind_nonneg _)
  have hreduced : (S7WinProb G s7Nu n S) ^ (216 * G.K * G.K) ≤ ((117649 : Rat) / 131072) ^ n := by
    by_cases hle : (S7WinProb G s7Nu n S) ^ (216 * G.K * G.K) ≤ ((117649 : Rat) / 131072) ^ n
    · exact hle
    · have hlt : ((117649 : Rat) / 131072) ^ n < (S7WinProb G s7Nu n S) ^ (216 * G.K * G.K) := by grind
      have hnonneg : 0 ≤ ((117649 : Rat) / 131072) ^ n := Rat.pow_nonneg (by grind)
      have hst := pow_strict_mono hnonneg hlt G.K hK
      grind
  have hroot := rat_root_bound hδ0 (by grind) (by grind) hM hreduced
  have h1 : (1 - ((117649 : Rat) / 131072)) = (13423 : Rat) / 131072 := by grind
  rw [h1] at hroot
  exact hroot

theorem s7Nu_total_one : s7Enum.total s7Nu = 1 := by
  simp only [s7Nu, s7Enum, s7List, Enum.total, sum, s7Center, s7q,
    Subtype.mk.injEq, Prod.mk.injEq, and_true, true_and, ↓reduceIte]
  grind

/-- **Track 3 Theorem 1 (Full End-to-End Exponential Parallel Repetition on `S7`)**:
For EVERY imperfect classical three-player game `G` on `S7 = {x + y + z = 3}` with finite
answer alphabets `Fin k1, Fin k2, Fin k3`, EVERY rational probability distribution `μ` on `S7`
(`∑ μ = 1`) dominating `lam * s7Nu` with `0 < lam ≤ 1`, and EVERY `n : Nat`, EVERY `n`-round
deterministic strategy `S` satisfies
  `S7WinProb G μ n S ≤ (1 - lam + lam * s7NuRate G.K)^n`,
with explicit rational base strictly less than `1` (decay rate `Ω(lam * n / K^2)`). -/
theorem s7_exponential_parallel_repetition
    (G : S7Game) (himp : G.IsImperfect)
    (μ : S7 → Rat) (hμsum : s7Enum.total μ = 1)
    (lam : Rat) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hdom : ∀ t : S7, lam * s7Nu t ≤ μ t)
    (n : Nat) (S : S7Strategy G n) :
    S7WinProb G μ n S ≤ (1 - lam + lam * s7NuRate G.K) ^ n := by
  by_cases hl1 : lam = 1
  · subst hl1
    have hμeq : ∀ t : S7, μ t = s7Nu t := by
      have hnuSum : s7Enum.total s7Nu = 1 := s7Nu_total_one
      have hdiff0 : s7Enum.total (fun t => μ t - s7Nu t) = 0 := by
        have hadd : s7Enum.total μ = s7Enum.total (fun t => μ t - s7Nu t) + s7Enum.total s7Nu := by
          rw [← total_add]; congr 1; funext t; grind
        rw [hμsum, hnuSum] at hadd; grind
      have hnn : ∀ t : S7, 0 ≤ μ t - s7Nu t := fun t => by have := hdom t; grind
      intro t
      have hle : μ t - s7Nu t ≤ s7Enum.total (fun q => μ q - s7Nu q) := by
        have h1 : s7Enum.total (fun q => ind (t = q) * (μ q - s7Nu q)) = μ t - s7Nu t :=
          total_indicator_eq s7Enum t (fun q => μ q - s7Nu q)
        rw [← h1]
        apply total_mono
        intro q
        by_cases htq : t = q
        · rw [ind_of_true htq, Rat.one_mul]; exact Rat.le_refl
        · rw [ind_of_false htq, Rat.zero_mul]; exact hnn q
      have h0 := hnn t
      rw [hdiff0] at hle
      grind
    have heq : S7WinProb G μ n S = S7WinProb G s7Nu n S := by
      unfold S7WinProb wordExpect
      congr 1; funext qs; congr 1; congr 1; funext i; exact hμeq (qs i)
    rw [heq]
    have hbase : 1 - (1 : Rat) + (1 : Rat) * s7NuRate G.K = s7NuRate G.K := by grind
    rw [hbase]
    exact s7_nu_sharp_exp_bound G himp n S
  · have h1m_pos : 0 < 1 - lam := by grind
    have h1m_ne : 1 - lam ≠ 0 := by grind
    let η : S7 → Rat := fun t => (μ t - lam * s7Nu t) / (1 - lam)
    have hη_nn : ∀ t : S7, 0 ≤ η t := fun t => by
      dsimp [η]; rw [Rat.div_def]
      exact Rat.mul_nonneg (by have := hdom t; grind) (by have := Rat.inv_pos.mpr h1m_pos; grind)
    have hnuSum : s7Enum.total s7Nu = 1 := s7Nu_total_one
    have hη_sum : s7Enum.total η = 1 := by
      dsimp [η]
      have h1 : s7Enum.total (fun t => (μ t - lam * s7Nu t) / (1 - lam)) =
          (s7Enum.total μ - lam * s7Enum.total s7Nu) / (1 - lam) := by
        rw [Rat.div_def]
        have hrew : (fun t => (μ t - lam * s7Nu t) / (1 - lam)) =
            fun t => (1 - lam)⁻¹ * (μ t + (-lam) * s7Nu t) := by
          funext t; rw [Rat.div_def]; grind
        rw [hrew, total_scale, total_add, total_scale]; grind
      rw [h1, hμsum, hnuSum, Rat.mul_one, Rat.div_def, Rat.mul_inv_cancel (1 - lam) h1m_ne]
    have hmix : ∀ t : S7, μ t = lam * s7Nu t + (1 - lam) * η t := fun t => by
      dsimp [η]
      rw [Rat.div_def, Rat.mul_comm (μ t - lam * s7Nu t), ← Rat.mul_assoc,
        Rat.mul_inv_cancel (1 - lam) h1m_ne, Rat.one_mul]; grind
    apply thinning_bound s7Enum μ s7Nu η lam (s7NuRate G.K) (by grind) hlam1 hη_nn hη_sum hmix n
    intro mask fill
    have hmono : wordExpect s7Enum s7Nu (countTrue mask)
          (fun live => ind (S7AllWin G n S (insertAt mask fill live))) ≤
        S7WinProb G s7Nu (countTrue mask) (S.restrict mask fill) := by
      unfold S7WinProb
      exact wordExpect_mono s7Enum s7Nu (fun t => by have := s7Nu_pos t; grind) (countTrue mask)
        (fun live => ind_mono fun hw => S7AllWin_restrict S mask fill live hw)
    exact Rat.le_trans hmono (s7_nu_sharp_exp_bound G himp (countTrue mask) (S.restrict mask fill))

/-- Strict contractivity of the explicit base `1 - lam + lam * s7NuRate G.K` for every `0 < lam ≤ 1`. -/
theorem s7_exp_base_lt_one (G : S7Game) (lam : Rat) (hlam0 : 0 < lam) :
    1 - lam + lam * s7NuRate G.K < 1 := by
  have hr : s7NuRate G.K < 1 := s7NuRate_lt_one G.K_pos
  have hpos : 0 < lam * (1 - s7NuRate G.K) := Rat.mul_pos hlam0 (by grind)
  grind

/-- Explicit corollary for the uniform distribution `μ(t) = 1/7` on `S7` (`lam = 4/7`). -/
theorem s7_uniform_exponential_parallel_repetition
    (G : S7Game) (himp : G.IsImperfect) (n : Nat) (S : S7Strategy G n) :
    S7WinProb G (fun _ => 1 / 7) n S ≤ (3 / 7 + (4 / 7) * s7NuRate G.K) ^ n := by
  have hsum : s7Enum.total (fun _ => (1 : Rat) / 7) = 1 := by
    simp only [s7Enum, s7List, Enum.total, sum]; grind
  have hdom : ∀ t : S7, (4 / 7 : Rat) * s7Nu t ≤ 1 / 7 := by
    intro t; unfold s7Nu; split <;> grind
  have h := s7_exponential_parallel_repetition G himp (fun _ => 1 / 7) hsum (4 / 7)
    (by grind) (by grind) hdom n S
  have hbase : (1 : Rat) - 4 / 7 + (4 / 7) * s7NuRate G.K = 3 / 7 + (4 / 7) * s7NuRate G.K := by
    grind
  rwa [hbase] at h

end HiddenBitGrid
