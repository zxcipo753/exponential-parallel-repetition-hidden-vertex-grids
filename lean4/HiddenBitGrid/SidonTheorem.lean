import HiddenBitGrid.S7Theorem

namespace HiddenBitGrid

/-!
# Track 3 Theorem 2: Exponential Parallel Repetition for Collapsed-Diagonal & Sidon Triangle Supports

For every `d ≥ 2` and every collapsed-diagonal triangle map
  `Φ(u, v, w) = (φ₁(u, v), φ₂(v, w), φ₃(w, u))`
(constant on the diagonal `u = v`, distinct and injective off the diagonal `u ≠ v`, covering
every finite Sidon difference set and every non-abelian right-Sidon quotient set on a triangle),
every imperfect classical three-player game `G` with finite answer alphabets and every strictly
positive rational law `μ` on the image support satisfies
  `SidonWinProb M G μ n S ≤ θ^n`
for every `n : Nat` with an explicit rational base `0 ≤ θ < 1`.
-/

/-- A collapsed-diagonal triangle-difference model on `Fin d` (`d ≥ 2`). -/
structure CollapsedTriangle where
  d : Nat
  hd : 2 ≤ d
  X1 : Type
  X2 : Type
  X3 : Type
  e1 : Enum X1
  e2 : Enum X2
  e3 : Enum X3
  c1 : X1
  c2 : X2
  c3 : X3
  φ1 : Fin d → Fin d → X1
  φ2 : Fin d → Fin d → X2
  φ3 : Fin d → Fin d → X3
  diag1 : ∀ u, φ1 u u = c1
  diag2 : ∀ u, φ2 u u = c2
  diag3 : ∀ u, φ3 u u = c3
  off1_ne : ∀ u v, u ≠ v → φ1 u v ≠ c1
  off2_ne : ∀ u v, u ≠ v → φ2 u v ≠ c2
  off3_ne : ∀ u v, u ≠ v → φ3 u v ≠ c3
  off1_inj : ∀ u v u' v', u ≠ v → u' ≠ v' → φ1 u v = φ1 u' v' → u = u' ∧ v = v'
  off2_inj : ∀ u v u' v', u ≠ v → u' ≠ v' → φ2 u v = φ2 u' v' → u = u' ∧ v = v'
  off3_inj : ∀ u v u' v', u ≠ v → u' ≠ v' → φ3 u v = φ3 u' v' → u = u' ∧ v = v'

namespace CollapsedTriangle

def dEnum (M : CollapsedTriangle) : Enum (Fin M.d) := Enum.fin M.d

def latEnum (M : CollapsedTriangle) : Enum (Fin M.d × Fin M.d × Fin M.d) :=
  M.dEnum.prod (M.dEnum.prod M.dEnum)

@[simp] theorem card_dEnum (M : CollapsedTriangle) : M.dEnum.card = M.d := by
  simp [dEnum]

@[simp] theorem card_latEnum (M : CollapsedTriangle) : M.latEnum.card = M.d * (M.d * M.d) := by
  simp [latEnum, dEnum]

def map (M : CollapsedTriangle) (t : Fin M.d × Fin M.d × Fin M.d) : M.X1 × M.X2 × M.X3 :=
  (M.φ1 t.1 t.2.1, M.φ2 t.2.1 t.2.2, M.φ3 t.2.2 t.1)

def center (M : CollapsedTriangle) : M.X1 × M.X2 × M.X3 := (M.c1, M.c2, M.c3)

def prodEnum (M : CollapsedTriangle) : Enum (M.X1 × M.X2 × M.X3) :=
  M.e1.prod (M.e2.prod M.e3)

/-- Pushforward distribution `ν = Φ_*(Unif((Fin d)^3))` on `X1 × X2 × X3`. -/
noncomputable def nu (M : CollapsedTriangle) (q : M.X1 × M.X2 × M.X3) : Rat :=
  fiberMass M.latEnum M.map q

theorem nu_nonneg (M : CollapsedTriangle) (q : M.X1 × M.X2 × M.X3) : 0 ≤ M.nu q :=
  M.latEnum.avg_nonneg fun _ => ind_nonneg _

theorem latEnum_avg_eq_nu_total (M : CollapsedTriangle) (f : M.X1 × M.X2 × M.X3 → Rat) :
    M.latEnum.avg (fun t => f (M.map t)) = M.prodEnum.total (fun q => M.nu q * f q) := by
  have h1 : ∀ t : Fin M.d × Fin M.d × Fin M.d,
      f (M.map t) = M.prodEnum.total (fun q => ind (M.map t = q) * f q) :=
    fun t => (total_indicator_eq M.prodEnum (M.map t) f).symm
  simp only [h1]
  rw [Enum.avg, total_swap M.latEnum M.prodEnum, Rat.div_def]
  unfold Enum.total
  rw [← Enum.sum_scale_right]
  congr 1; funext q
  rw [Enum.sum_scale_right]
  change (M.latEnum.total (fun a => ind (M.map a = q)) * f q) * (M.latEnum.card : Rat)⁻¹ =
    (M.latEnum.total (fun a => ind (M.map a = q)) / (M.latEnum.card : Rat)) * f q
  rw [Rat.div_def]; grind

theorem nu_total_one (M : CollapsedTriangle) : M.prodEnum.total M.nu = 1 := by
  have h := M.latEnum_avg_eq_nu_total (fun _ => (1 : Rat))
  have hpos : 0 < M.latEnum.card := by
    rw [card_latEnum]; have : 0 < M.d := by have := M.hd; omega
    exact Nat.mul_pos this (Nat.mul_pos this this)
  rw [M.latEnum.avg_const hpos] at h
  simpa [Rat.mul_one] using h.symm

theorem avg_latWords_eq_wordExpect_nu (M : CollapsedTriangle) :
    ∀ (n : Nat) (f : Word (M.X1 × M.X2 × M.X3) n → Rat),
      (M.latEnum.words n).avg (fun w => f (fun i => M.map (w i))) =
      wordExpect M.prodEnum M.nu n f
  | 0, f => by
    simp only [wordExpect, Enum.words, Enum.single, Enum.avg, Enum.total, Enum.card, sum,
      finProd_zero, Rat.one_mul, Rat.add_zero, List.length_cons, List.length_nil]
    have h0 : (fun i : Fin 0 => M.map (Fin.elim0 i)) = Fin.elim0 := funext fun i => i.elim0
    rw [h0]; grind
  | n + 1, f => by
    rw [Enum.avg_words_succ, wordExpect_succ]
    have hstep : ∀ t : Fin M.d × Fin M.d × Fin M.d,
        (M.latEnum.words n).avg (fun w => f (fun i => M.map (cons t w i))) =
        wordExpect M.prodEnum M.nu n (fun qs => f (cons (M.map t) qs)) := by
      intro t
      have harg : ∀ w : Word (Fin M.d × Fin M.d × Fin M.d) n,
          (fun i : Fin (n + 1) => M.map (cons t w i)) = cons (M.map t) (fun i => M.map (w i)) := by
        intro w; funext i; cases i using Fin.cases <;> rfl
      simp only [harg]
      exact M.avg_latWords_eq_wordExpect_nu n (fun qs => f (cons (M.map t) qs))
    simp only [hstep]
    exact M.latEnum_avg_eq_nu_total (fun q => wordExpect M.prodEnum M.nu n (fun qs => f (cons q qs)))

theorem avg_lat3_eq_avg_latWords (M : CollapsedTriangle) (n : Nat)
    (f : Word (Fin M.d) n → Word (Fin M.d) n → Word (Fin M.d) n → Rat) :
    (M.dEnum.words n).avg (fun u =>
      (M.dEnum.words n).avg (fun v =>
        (M.dEnum.words n).avg (fun w => f u v w))) =
    (M.latEnum.words n).avg (fun z => f (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2)) := by
  let e : Word (Fin M.d) n × Word (Fin M.d) n × Word (Fin M.d) n →
      Word (Fin M.d × Fin M.d × Fin M.d) n :=
    fun p i => (p.1 i, p.2.1 i, p.2.2 i)
  let d' : Word (Fin M.d × Fin M.d × Fin M.d) n →
      Word (Fin M.d) n × Word (Fin M.d) n × Word (Fin M.d) n :=
    fun z => (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2)
  have h := Enum.avg_bij ((M.dEnum.words n).prod ((M.dEnum.words n).prod (M.dEnum.words n)))
    (M.latEnum.words n) e d' (fun _ => rfl) (fun _ => rfl)
    (fun z => f (fun i => (z i).1) (fun i => (z i).2.1) (fun i => (z i).2.2))
  simpa only [Enum.avg_prod, e] using h

end CollapsedTriangle

/-- A classical three-player game on a collapsed-diagonal triangle support. -/
structure SidonGame (M : CollapsedTriangle) where
  k1 : Nat
  k2 : Nat
  k3 : Nat
  hk1 : 0 < k1
  hk2 : 0 < k2
  hk3 : 0 < k3
  pred : M.X1 × M.X2 × M.X3 → Fin k1 → Fin k2 → Fin k3 → Bool

def SidonGame.K {M : CollapsedTriangle} (G : SidonGame M) : Nat := G.k1 * G.k2 * G.k3

theorem SidonGame.K_pos {M : CollapsedTriangle} (G : SidonGame M) : 0 < G.K :=
  Nat.mul_pos (Nat.mul_pos G.hk1 G.hk2) G.hk3

/-- A deterministic one-round table wins every question in the image of `M.map`. -/
def SidonGame.HasPerfectTable {M : CollapsedTriangle} (G : SidonGame M) : Prop :=
  ∃ (t1 : M.X1 → Fin G.k1) (t2 : M.X2 → Fin G.k2) (t3 : M.X3 → Fin G.k3),
    ∀ (u v w : Fin M.d),
      G.pred (M.map (u, v, w)) (t1 (M.φ1 u v)) (t2 (M.φ2 v w)) (t3 (M.φ3 w u)) = true

def SidonGame.IsImperfect {M : CollapsedTriangle} (G : SidonGame M) : Prop := ¬ G.HasPerfectTable

structure SidonStrategy {M : CollapsedTriangle} (G : SidonGame M) (n : Nat) where
  f1 : Word M.X1 n → Word (Fin G.k1) n
  f2 : Word M.X2 n → Word (Fin G.k2) n
  f3 : Word M.X3 n → Word (Fin G.k3) n

def SidonAllWin {M : CollapsedTriangle} (G : SidonGame M) (n : Nat)
    (S : SidonStrategy G n) (qs : Word (M.X1 × M.X2 × M.X3) n) : Prop :=
  ∀ i : Fin n,
    G.pred (qs i)
      (S.f1 (fun j => (qs j).1) i)
      (S.f2 (fun j => (qs j).2.1) i)
      (S.f3 (fun j => (qs j).2.2) i) = true

noncomputable def SidonWinProb {M : CollapsedTriangle} (G : SidonGame M)
    (μ : M.X1 × M.X2 × M.X3 → Rat) (n : Nat) (S : SidonStrategy G n) : Rat :=
  wordExpect M.prodEnum μ n (fun qs => ind (SidonAllWin G n S qs))

def SidonStrategy.restrict {M : CollapsedTriangle} {G : SidonGame M} {n : Nat}
    (S : SidonStrategy G n) (mask : Word Bool n) (fill : Word (M.X1 × M.X2 × M.X3) n) :
    SidonStrategy G (countTrue mask) where
  f1 w := fun j => S.f1 (insertAt mask (fun i => (fill i).1) w) (S7Strategy.restrict.livePos mask j)
  f2 w := fun j => S.f2 (insertAt mask (fun i => (fill i).2.1) w) (S7Strategy.restrict.livePos mask j)
  f3 w := fun j => S.f3 (insertAt mask (fun i => (fill i).2.2) w) (S7Strategy.restrict.livePos mask j)

theorem SidonAllWin_restrict {M : CollapsedTriangle} {G : SidonGame M} {n : Nat}
    (S : SidonStrategy G n) (mask : Word Bool n) (fill : Word (M.X1 × M.X2 × M.X3) n)
    (live : Word (M.X1 × M.X2 × M.X3) (countTrue mask))
    (h : SidonAllWin G n S (insertAt mask fill live)) :
    SidonAllWin G (countTrue mask) (S.restrict mask fill) live := by
  intro j
  have hi := h (S7Strategy.restrict.livePos mask j)
  rw [insertAt_livePos mask fill live j] at hi
  have h1 : (fun i => (insertAt mask fill live i).1) =
      insertAt mask (fun i => (fill i).1) (fun k => (live k).1) :=
    funext fun i => map_insertAt (fun q : M.X1 × M.X2 × M.X3 => q.1) mask fill live i
  have h2 : (fun i => (insertAt mask fill live i).2.1) =
      insertAt mask (fun i => (fill i).2.1) (fun k => (live k).2.1) :=
    funext fun i => map_insertAt (fun q : M.X1 × M.X2 × M.X3 => q.2.1) mask fill live i
  have h3 : (fun i => (insertAt mask fill live i).2.2) =
      insertAt mask (fun i => (fill i).2.2) (fun k => (live k).2.2) :=
    funext fun i => map_insertAt (fun q : M.X1 × M.X2 × M.X3 => q.2.2) mask fill live i
  rw [h1, h2, h3] at hi
  exact hi

open Classical in
/-- **Collapsed-Diagonal Recombination Lemma (Track 3 Theorem 2)**:
If a winning `L × L × L` grid contains `d` diagonal plays `idx u : Fin L` (`u : Fin d`)
realizing EVERY constant triple `(u, u, u)` at coordinate `i` with the SAME answer triple
`(a1, a2, a3)`, then recombining the `d^3` subgrid plays `(idx u, idx v, idx w)` produces
a valid one-round deterministic table winning every triple in the image of `M.map`. -/
theorem sidon_recombination_contradiction
    (M : CollapsedTriangle) (G : SidonGame M) (n L : Nat) (S : SidonStrategy G n)
    (U V W : Word (Word (Fin M.d) n) L)
    (hgrid : ∀ a b c : Fin L,
      SidonAllWin G n S (fun j => M.map (U a j, V b j, W c j)))
    (i : Fin n) (idx : Fin M.d → Fin L)
    (a1 : Fin G.k1) (a2 : Fin G.k2) (a3 : Fin G.k3)
    (hlat : ∀ u : Fin M.d, (U (idx u) i, V (idx u) i, W (idx u) i) = (u, u, u))
    (htag1 : ∀ u : Fin M.d, S.f1 (fun j => M.φ1 (U (idx u) j) (V (idx u) j)) i = a1)
    (htag2 : ∀ u : Fin M.d, S.f2 (fun j => M.φ2 (V (idx u) j) (W (idx u) j)) i = a2)
    (htag3 : ∀ u : Fin M.d, S.f3 (fun j => M.φ3 (W (idx u) j) (U (idx u) j)) i = a3) :
    G.HasPerfectTable := by
  let t1 : M.X1 → Fin G.k1 := fun x =>
    if h : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ1 p.1 p.2 = x then
      let p := Classical.choose h
      S.f1 (fun j => M.φ1 (U (idx p.1) j) (V (idx p.2) j)) i
    else a1
  let t2 : M.X2 → Fin G.k2 := fun y =>
    if h : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ2 p.1 p.2 = y then
      let p := Classical.choose h
      S.f2 (fun j => M.φ2 (V (idx p.1) j) (W (idx p.2) j)) i
    else a2
  let t3 : M.X3 → Fin G.k3 := fun z =>
    if h : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ3 p.1 p.2 = z then
      let p := Classical.choose h
      S.f3 (fun j => M.φ3 (W (idx p.1) j) (U (idx p.2) j)) i
    else a3
  have ht1 : ∀ u v : Fin M.d, t1 (M.φ1 u v) = S.f1 (fun j => M.φ1 (U (idx u) j) (V (idx v) j)) i := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hno : ¬ ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ1 p.1 p.2 = M.φ1 u u := by
        rintro ⟨p, hne, heq⟩
        rw [M.diag1 u] at heq
        exact M.off1_ne p.1 p.2 hne heq
      dsimp [t1]
      rw [dite_eq_right_iff.mpr (fun hp => absurd hp hno), htag1 u]
    · have hex : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ1 p.1 p.2 = M.φ1 u v :=
        ⟨(u, v), huv, rfl⟩
      dsimp [t1]
      split
      · rename_i hex'
        have hspec := Classical.choose_spec hex'
        have hp := M.off1_inj (Classical.choose hex').1 (Classical.choose hex').2 u v hspec.1 huv hspec.2
        rw [hp.1, hp.2]
      · exact absurd hex ‹_›
  have ht2 : ∀ v w : Fin M.d, t2 (M.φ2 v w) = S.f2 (fun j => M.φ2 (V (idx v) j) (W (idx w) j)) i := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      have hno : ¬ ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ2 p.1 p.2 = M.φ2 v v := by
        rintro ⟨p, hne, heq⟩
        rw [M.diag2 v] at heq
        exact M.off2_ne p.1 p.2 hne heq
      dsimp [t2]
      rw [dite_eq_right_iff.mpr (fun hp => absurd hp hno), htag2 v]
    · have hex : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ2 p.1 p.2 = M.φ2 v w :=
        ⟨(v, w), hvw, rfl⟩
      dsimp [t2]
      split
      · rename_i hex'
        have hspec := Classical.choose_spec hex'
        have hp := M.off2_inj (Classical.choose hex').1 (Classical.choose hex').2 v w hspec.1 hvw hspec.2
        rw [hp.1, hp.2]
      · exact absurd hex ‹_›
  have ht3 : ∀ w u : Fin M.d, t3 (M.φ3 w u) = S.f3 (fun j => M.φ3 (W (idx w) j) (U (idx u) j)) i := by
    intro w u
    by_cases hwu : w = u
    · subst hwu
      have hno : ¬ ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ3 p.1 p.2 = M.φ3 w w := by
        rintro ⟨p, hne, heq⟩
        rw [M.diag3 w] at heq
        exact M.off3_ne p.1 p.2 hne heq
      dsimp [t3]
      rw [dite_eq_right_iff.mpr (fun hp => absurd hp hno), htag3 w]
    · have hex : ∃ p : Fin M.d × Fin M.d, p.1 ≠ p.2 ∧ M.φ3 p.1 p.2 = M.φ3 w u :=
        ⟨(w, u), hwu, rfl⟩
      dsimp [t3]
      split
      · rename_i hex'
        have hspec := Classical.choose_spec hex'
        have hp := M.off3_inj (Classical.choose hex').1 (Classical.choose hex').2 w u hspec.1 hwu hspec.2
        rw [hp.1, hp.2]
      · exact absurd hex ‹_›
  refine ⟨t1, t2, t3, ?_⟩
  intro u v w
  rw [ht1 u v, ht2 v w, ht3 w u]
  have hw := hgrid (idx u) (idx v) (idx w) i
  dsimp only at hw
  have hu : U (idx u) i = u := congrArg Prod.fst (hlat u)
  have hv : V (idx v) i = v := congrArg (fun p => p.2.1) (hlat v)
  have hww : W (idx w) i = w := congrArg (fun p => p.2.2) (hlat w)
  have hq : M.map (U (idx u) i, V (idx v) i, W (idx w) i) = M.map (u, v, w) := by
    rw [hu, hv, hww]
  rw [hq] at hw
  exact hw

/-- Exact power bound for ANY collapsed-diagonal triangle model `M` under `M.nu`:
  `(SidonWinProb G M.nu n S)^(L^3) ≤ (d^G.K * (1 - 1 / d^3)^L)^n`. -/
theorem sidon_nu_grid_power_bound (M : CollapsedTriangle) (G : SidonGame M)
    (himp : G.IsImperfect) (n L : Nat) (S : SidonStrategy G n) :
    (SidonWinProb G M.nu n S) ^ (L ^ 3) ≤
    (((M.d : Rat) ^ G.K) * (1 - (1 : Rat) / ((M.d * (M.d * M.d) : Nat) : Rat)) ^ L) ^ n := by
  have hd_pos : 0 < M.d := by have := M.hd; omega
  have hprob : SidonWinProb G M.nu n S =
      (M.dEnum.words n).avg (fun u =>
        (M.dEnum.words n).avg (fun v =>
          (M.dEnum.words n).avg (fun w =>
            ind (SidonAllWin G n S (fun i => M.map (u i, v i, w i)))))) := by
    unfold SidonWinProb
    rw [M.avg_lat3_eq_avg_latWords]
    dsimp only
    exact (M.avg_latWords_eq_wordExpect_nu n (fun qs => ind (SidonAllWin G n S qs))).symm
  rw [hprob]
  have hcard : 0 < (M.dEnum.words n).card := by
    rw [Enum.card_words, M.card_dEnum]; exact Nat.pow_pos hd_pos
  have hj := jensen_three (M.dEnum.words n) (M.dEnum.words n) (M.dEnum.words n)
    hcard hcard hcard (fun u v w => SidonAllWin G n S (fun i => M.map (u i, v i, w i))) L
  let Wgrid : Word (Word (Fin M.d × Fin M.d × Fin M.d) L) n → Prop := fun ws =>
    ∀ a b c : Fin L, SidonAllWin G n S (fun j => M.map ((ws j a).1, (ws j b).2.1, (ws j c).2.2))
  have hbij :
      ((M.dEnum.words n).words L).avg (fun U =>
        ((M.dEnum.words n).words L).avg (fun V =>
          ((M.dEnum.words n).words L).avg (fun W =>
            ind (∀ a b c : Fin L, SidonAllWin G n S (fun j => M.map (U a j, V b j, W c j)))))) =
      ((M.latEnum.words L).words n).avg (fun ws => ind (Wgrid ws)) := by
    let e : Word (Word (Fin M.d) n) L × Word (Word (Fin M.d) n) L × Word (Word (Fin M.d) n) L →
        Word (Word (Fin M.d × Fin M.d × Fin M.d) L) n :=
      fun p j a => (p.1 a j, p.2.1 a j, p.2.2 a j)
    let d' : Word (Word (Fin M.d × Fin M.d × Fin M.d) L) n →
        Word (Word (Fin M.d) n) L × Word (Word (Fin M.d) n) L × Word (Word (Fin M.d) n) L :=
      fun ws => (fun a j => (ws j a).1, fun a j => (ws j a).2.1, fun a j => (ws j a).2.2)
    have h := Enum.avg_bij
      (((M.dEnum.words n).words L).prod (((M.dEnum.words n).words L).prod ((M.dEnum.words n).words L)))
      ((M.latEnum.words L).words n) e d' (fun _ => rfl) (fun _ => rfl)
      (fun ws => ind (Wgrid ws))
    simpa only [Enum.avg_prod, e, Wgrid] using h
  rw [hbij] at hj
  let tagEnum : Enum (Fin G.k1 × Fin G.k2 × Fin G.k3) :=
    (Enum.fin G.k1).prod ((Enum.fin G.k2).prod (Enum.fin G.k3))
  have htagCard : tagEnum.card = G.K := by
    simp [tagEnum, SidonGame.K, Nat.mul_assoc]
  let tagFn : Word (Word (M.X1 × M.X2 × M.X3) L) n → Fin n → Fin L → Fin G.k1 × Fin G.k2 × Fin G.k3 :=
    fun qs i a =>
      (S.f1 (fun j => (qs j a).1) i,
       S.f2 (fun j => (qs j a).2.1) i,
       S.f3 (fun j => (qs j a).2.2) i)
  have havoid : ∀ (qs : Word (Word (M.X1 × M.X2 × M.X3) L) n)
      (ws : Word (Word (Fin M.d × Fin M.d × Fin M.d) L) n),
      (∀ i a, M.map (ws i a) = qs i a) → Wgrid ws →
      ∀ i : Fin n, ∀ c : Fin G.k1 × Fin G.k2 × Fin G.k3,
        ∃ u : Fin M.d, ∀ a : Fin L, qs i a = M.center → tagFn qs i a = c → ws i a ≠ (u, u, u) := by
    intro qs ws hΦ hW i c
    by_cases hall : ∀ u : Fin M.d, ∃ a : Fin L, qs i a = M.center ∧ tagFn qs i a = c ∧ ws i a = (u, u, u)
    · let idx : Fin M.d → Fin L := fun u => Classical.choose (hall u)
      have hspec : ∀ u : Fin M.d, qs i (idx u) = M.center ∧ tagFn qs i (idx u) = c ∧
          ws i (idx u) = (u, u, u) := fun u => Classical.choose_spec (hall u)
      have hq1 : ∀ x : Fin L, (fun j => (qs j x).1) = (fun j => M.φ1 (ws j x).1 (ws j x).2.1) := by
        intro x; funext j; rw [← hΦ j x]; rfl
      have hq2 : ∀ x : Fin L, (fun j => (qs j x).2.1) = (fun j => M.φ2 (ws j x).2.1 (ws j x).2.2) := by
        intro x; funext j; rw [← hΦ j x]; rfl
      have hq3 : ∀ x : Fin L, (fun j => (qs j x).2.2) = (fun j => M.φ3 (ws j x).2.2 (ws j x).1) := by
        intro x; funext j; rw [← hΦ j x]; rfl
      have hperf := sidon_recombination_contradiction M G n L S
        (fun x j => (ws j x).1) (fun x j => (ws j x).2.1) (fun x j => (ws j x).2.2)
        hW i idx c.1 c.2.1 c.2.2
        (fun u => (hspec u).2.2)
        (fun u => by rw [← hq1 (idx u)]; exact congrArg Prod.fst (hspec u).2.1)
        (fun u => by rw [← hq2 (idx u)]; exact congrArg (fun p => p.2.1) (hspec u).2.1)
        (fun u => by rw [← hq3 (idx u)]; exact congrArg (fun p => p.2.2) (hspec u).2.1)
      exact absurd hperf himp
    · have hex : ∃ u : Fin M.d, ¬ ∃ a : Fin L, qs i a = M.center ∧ tagFn qs i a = c ∧ ws i a = (u, u, u) := by
        exact Classical.not_forall.mp hall
      obtain ⟨u, hu⟩ := hex
      exact ⟨u, fun a hqa hta hwa => hu ⟨a, hqa, hta, hwa⟩⟩
  have hdiag := single_fiber_diagonal_bound M.latEnum M.prodEnum M.map M.center M.dEnum
    (fun u => (u, u, u))
    (fun u => by simp [CollapsedTriangle.map, CollapsedTriangle.center, M.diag1, M.diag2, M.diag3])
    (by rw [M.card_dEnum]; exact hd_pos) tagEnum L n Wgrid tagFn havoid
  rw [M.card_dEnum, M.card_latEnum, htagCard] at hdiag
  exact Rat.le_trans hj hdiag

/-- Pure rational Bernoulli helper: `1 + L * x ≤ (1 + x)^L` for `0 ≤ x`. -/
theorem bernoulli_add_rat {x : Rat} (hx : 0 ≤ x) (L : Nat) :
    1 + (L : Rat) * x ≤ (1 + x) ^ L := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Rat.pow_succ, Rat.natCast_add]
    have h1x : 0 ≤ 1 + x := by grind
    have hstep := Rat.mul_le_mul_of_nonneg_right ih h1x
    have hm0 : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
    have hmx2 : 0 ≤ (m : Rat) * (x * x) := Rat.mul_nonneg hm0 (Rat.mul_nonneg hx hx)
    grind

/-- Explicit contractive side length `L = d^K * (d^3 - 1)` for collapsed-diagonal triangle models. -/
def sidonL (d K : Nat) : Nat := d ^ K * (d * (d * d) - 1)

noncomputable def sidonRho (d K : Nat) : Rat :=
  ((d : Rat) ^ K) * (1 - (1 : Rat) / ((d * (d * d) : Nat) : Rat)) ^ (sidonL d K)

theorem sidonL_pos {d K : Nat} (hd : 2 ≤ d) : 0 < sidonL d K := by
  unfold sidonL
  have hd0 : 0 < d := by omega
  have hd3 : 2 ≤ d * (d * d) := by
    have : 2 * 2 ≤ d * d := Nat.mul_le_mul hd hd
    have : 2 * (2 * 2) ≤ d * (d * d) := Nat.mul_le_mul hd this
    omega
  exact Nat.mul_pos (Nat.pow_pos hd0) (by omega)

theorem sidonRho_nonneg {d K : Nat} (hd : 2 ≤ d) : 0 ≤ sidonRho d K := by
  unfold sidonRho
  have hd3 : 1 ≤ d * (d * d) := by
    have : 2 * 2 ≤ d * d := Nat.mul_le_mul hd hd
    have : 2 * (2 * 2) ≤ d * (d * d) := Nat.mul_le_mul hd this
    omega
  have hpos : (0 : Rat) < ((d * (d * d) : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have h1le : (1 : Rat) ≤ ((d * (d * d) : Nat) : Rat) := Rat.natCast_le_natCast.mpr hd3
  have hinv0 : 0 ≤ (((d * (d * d) : Nat) : Rat))⁻¹ := by have := Rat.inv_pos.mpr hpos; grind
  have hle1 : (1 : Rat) / ((d * (d * d) : Nat) : Rat) ≤ 1 := by
    have hmul := Rat.mul_le_mul_of_nonneg_right h1le hinv0
    rw [Rat.mul_inv_cancel ((d * (d * d) : Nat) : Rat) (by grind), Rat.one_mul] at hmul
    rw [Rat.div_def, Rat.one_mul]
    exact hmul
  exact Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by grind))

theorem sidonRho_lt_one {d K : Nat} (hd : 2 ≤ d) : sidonRho d K < 1 := by
  unfold sidonRho
  let D3 : Nat := d * (d * d)
  change ((d : Rat) ^ K) * (1 - (1 : Rat) / (D3 : Rat)) ^ (sidonL d K) < 1
  have hD3_ge : 8 ≤ D3 := by
    have : 2 * 2 ≤ d * d := Nat.mul_le_mul hd hd
    have : 2 * (2 * 2) ≤ d * (d * d) := Nat.mul_le_mul hd this
    exact this
  have hD3m1_pos : 0 < D3 - 1 := by omega
  have hD3_pos : (0 : Rat) < (D3 : Rat) := Rat.natCast_pos.mpr (by omega)
  have hD3m1_rpos : (0 : Rat) < ((D3 - 1 : Nat) : Rat) := Rat.natCast_pos.mpr hD3m1_pos
  have hcast : ((D3 - 1 : Nat) : Rat) = (D3 : Rat) - 1 := by
    have : D3 - 1 + 1 = D3 := by omega
    have h := congrArg (fun k : Nat => (k : Rat)) this
    rw [Rat.natCast_add] at h
    grind
  let p : Rat := 1 - (1 : Rat) / (D3 : Rat)
  let x : Rat := (1 : Rat) / ((D3 - 1 : Nat) : Rat)
  have hx0 : 0 ≤ x := by
    dsimp [x]; rw [Rat.div_def, Rat.one_mul]; have := Rat.inv_pos.mpr hD3m1_rpos; grind
  have hp_pos : 0 < p := by
    dsimp [p]
    have hD3ne : (D3 : Rat) ≠ 0 := by grind
    have hpeq : 1 - (1 : Rat) / (D3 : Rat) = ((D3 - 1 : Nat) : Rat) / (D3 : Rat) := by
      rw [hcast, Rat.div_def, Rat.div_def, Rat.one_mul]
      have : ((D3 : Rat) - 1) * (D3 : Rat)⁻¹ = (D3 : Rat) * (D3 : Rat)⁻¹ - (D3 : Rat)⁻¹ := by grind
      rw [this, Rat.mul_inv_cancel (D3 : Rat) hD3ne]
    rw [hpeq, Rat.div_def]
    exact Rat.mul_pos hD3m1_rpos (Rat.inv_pos.mpr hD3_pos)
  have hp1x : p * (1 + x) = 1 := by
    dsimp [p, x]
    have hD3ne : (D3 : Rat) ≠ 0 := by grind
    have hD3m1ne : ((D3 - 1 : Nat) : Rat) ≠ 0 := by grind
    have h1 : 1 - (1 : Rat) / (D3 : Rat) = ((D3 - 1 : Nat) : Rat) / (D3 : Rat) := by
      rw [hcast, Rat.div_def, Rat.div_def, Rat.one_mul]
      have : ((D3 : Rat) - 1) * (D3 : Rat)⁻¹ = (D3 : Rat) * (D3 : Rat)⁻¹ - (D3 : Rat)⁻¹ := by grind
      rw [this, Rat.mul_inv_cancel (D3 : Rat) hD3ne]
    have h2 : 1 + (1 : Rat) / ((D3 - 1 : Nat) : Rat) = (D3 : Rat) / ((D3 - 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      have : (D3 : Rat) = ((D3 - 1 : Nat) : Rat) + 1 := by grind
      rw [this]
      have : (((D3 - 1 : Nat) : Rat) + 1) * ((D3 - 1 : Nat) : Rat)⁻¹ =
          ((D3 - 1 : Nat) : Rat) * ((D3 - 1 : Nat) : Rat)⁻¹ + ((D3 - 1 : Nat) : Rat)⁻¹ := by grind
      rw [this, Rat.mul_inv_cancel ((D3 - 1 : Nat) : Rat) hD3m1ne]
    rw [h1, h2, Rat.div_def, Rat.div_def]
    have : (((D3 - 1 : Nat) : Rat) * (D3 : Rat)⁻¹) * ((D3 : Rat) * ((D3 - 1 : Nat) : Rat)⁻¹) =
        (((D3 - 1 : Nat) : Rat) * ((D3 - 1 : Nat) : Rat)⁻¹) * ((D3 : Rat)⁻¹ * (D3 : Rat)) := by grind
    rw [this, Rat.mul_inv_cancel _ hD3m1ne, Rat.inv_mul_cancel _ hD3ne, Rat.one_mul]
  -- By Bernoulli: `(1 + x)^(sidonL d K) ≥ 1 + sidonL d K * x = 1 + d^K > d^K`
  have hbern := bernoulli_add_rat hx0 (sidonL d K)
  have hLx : ((sidonL d K : Nat) : Rat) * x = (d : Rat) ^ K := by
    unfold sidonL; dsimp [x]
    rw [Rat.natCast_mul, Rat.natCast_pow, Rat.div_def, Rat.one_mul, Rat.mul_assoc,
      Rat.mul_inv_cancel ((D3 - 1 : Nat) : Rat) (by grind), Rat.mul_one]
  rw [hLx] at hbern
  have hgt : (d : Rat) ^ K < (1 + x) ^ (sidonL d K) := by grind
  have hpL_pos : 0 < p ^ (sidonL d K) := by
    clear hbern hLx hgt
    induction sidonL d K with
    | zero => simp; decide
    | succ m ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hp_pos
  have hmul : (d : Rat) ^ K * p ^ (sidonL d K) < (1 + x) ^ (sidonL d K) * p ^ (sidonL d K) := by
    have : 0 < ((1 + x) ^ (sidonL d K) - (d : Rat) ^ K) * p ^ (sidonL d K) :=
      Rat.mul_pos (by grind) hpL_pos
    grind
  have honePow : ∀ k : Nat, (1 : Rat) ^ k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => rw [Rat.pow_succ, ih, Rat.one_mul]
  have hprod1 : (1 + x) ^ (sidonL d K) * p ^ (sidonL d K) = 1 := by
    rw [← mul_pow, Rat.mul_comm, hp1x, honePow]
  rwa [hprod1] at hmul

noncomputable def sidonNuRate (d K : Nat) : Rat :=
  1 - (1 - sidonRho d K) / ((sidonL d K ^ 3 : Nat) : Rat)

theorem sidonNuRate_lt_one {d K : Nat} (hd : 2 ≤ d) : sidonNuRate d K < 1 :=
  rat_root_base_lt_one (sidonRho_lt_one hd) (Nat.pow_pos (sidonL_pos hd))

theorem sidon_nu_exp_bound (M : CollapsedTriangle) (G : SidonGame M)
    (himp : G.IsImperfect) (n : Nat) (S : SidonStrategy G n) :
    SidonWinProb G M.nu n S ≤ (sidonNuRate M.d G.K) ^ n := by
  have hpow := sidon_nu_grid_power_bound M G himp n (sidonL M.d G.K) S
  have hδ0 : 0 ≤ SidonWinProb G M.nu n S :=
    wordExpect_nonneg M.prodEnum M.nu M.nu_nonneg n (fun _ => ind_nonneg _)
  have hρ0 : 0 ≤ sidonRho M.d G.K := sidonRho_nonneg M.hd
  have hρ1 : sidonRho M.d G.K ≤ 1 := by have := sidonRho_lt_one (K := G.K) M.hd; grind
  have hM : 0 < (sidonL M.d G.K) ^ 3 := Nat.pow_pos (sidonL_pos M.hd)
  exact rat_root_bound hδ0 hρ0 hρ1 hM hpow

/-- **Track 3 Theorem 2 (Full End-to-End Positive-Law Exponential Parallel Repetition for
ALL Collapsed-Diagonal Triangle / Sidon Supports)**:
For EVERY `d ≥ 2`, EVERY collapsed-diagonal triangle model `M`, EVERY imperfect game `G`,
EVERY rational probability distribution `μ` on `M.X1 × M.X2 × M.X3` (`∑ μ = 1`) dominating
`lam * M.nu` (`0 < lam ≤ 1`), and EVERY `n : Nat`, EVERY `n`-round deterministic strategy `S`
satisfies
  `SidonWinProb G μ n S ≤ (1 - lam + lam * sidonNuRate M.d G.K)^n`,
with explicit rational base strictly less than `1`. -/
theorem sidon_exponential_parallel_repetition
    (M : CollapsedTriangle) (G : SidonGame M) (himp : G.IsImperfect)
    (μ : M.X1 × M.X2 × M.X3 → Rat) (hμsum : M.prodEnum.total μ = 1)
    (lam : Rat) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hdom : ∀ q, lam * M.nu q ≤ μ q)
    (n : Nat) (S : SidonStrategy G n) :
    SidonWinProb G μ n S ≤ (1 - lam + lam * sidonNuRate M.d G.K) ^ n := by
  by_cases hl1 : lam = 1
  · subst hl1
    have hμeq : ∀ q, μ q = M.nu q := by
      have hnuSum : M.prodEnum.total M.nu = 1 := M.nu_total_one
      have hdiff0 : M.prodEnum.total (fun q => μ q - M.nu q) = 0 := by
        have hadd : M.prodEnum.total μ =
            M.prodEnum.total (fun q => μ q - M.nu q) + M.prodEnum.total M.nu := by
          rw [← total_add]; congr 1; funext q; grind
        rw [hμsum, hnuSum] at hadd; grind
      have hnn : ∀ q, 0 ≤ μ q - M.nu q := fun q => by have := hdom q; grind
      intro q
      have hle : μ q - M.nu q ≤ M.prodEnum.total (fun r => μ r - M.nu r) := by
        have h1 : M.prodEnum.total (fun r => ind (q = r) * (μ r - M.nu r)) = μ q - M.nu q :=
          total_indicator_eq M.prodEnum q (fun r => μ r - M.nu r)
        rw [← h1]
        apply total_mono
        intro r
        by_cases hqr : q = r
        · rw [ind_of_true hqr, Rat.one_mul]; exact Rat.le_refl
        · rw [ind_of_false hqr, Rat.zero_mul]; exact hnn r
      have h0 := hnn q
      rw [hdiff0] at hle
      grind
    have heq : SidonWinProb G μ n S = SidonWinProb G M.nu n S := by
      unfold SidonWinProb wordExpect
      congr 1; funext qs; congr 1; congr 1; funext i; exact hμeq (qs i)
    rw [heq]
    have hbase : 1 - (1 : Rat) + (1 : Rat) * sidonNuRate M.d G.K = sidonNuRate M.d G.K := by grind
    rw [hbase]
    exact sidon_nu_exp_bound M G himp n S
  · have h1m_pos : 0 < 1 - lam := by grind
    have h1m_ne : 1 - lam ≠ 0 := by grind
    let η : M.X1 × M.X2 × M.X3 → Rat := fun q => (μ q - lam * M.nu q) / (1 - lam)
    have hη_nn : ∀ q, 0 ≤ η q := fun q => by
      dsimp [η]; rw [Rat.div_def]
      exact Rat.mul_nonneg (by have := hdom q; grind) (by have := Rat.inv_pos.mpr h1m_pos; grind)
    have hη_sum : M.prodEnum.total η = 1 := by
      dsimp [η]
      have h1 : M.prodEnum.total (fun q => (μ q - lam * M.nu q) / (1 - lam)) =
          (M.prodEnum.total μ - lam * M.prodEnum.total M.nu) / (1 - lam) := by
        rw [Rat.div_def]
        have hrew : (fun q => (μ q - lam * M.nu q) / (1 - lam)) =
            fun q => (1 - lam)⁻¹ * (μ q + (-lam) * M.nu q) := by
          funext q; rw [Rat.div_def]; grind
        rw [hrew, total_scale, total_add, total_scale]; grind
      rw [h1, hμsum, M.nu_total_one, Rat.mul_one, Rat.div_def, Rat.mul_inv_cancel (1 - lam) h1m_ne]
    have hmix : ∀ q, μ q = lam * M.nu q + (1 - lam) * η q := fun q => by
      dsimp [η]
      rw [Rat.div_def, Rat.mul_comm (μ q - lam * M.nu q), ← Rat.mul_assoc,
        Rat.mul_inv_cancel (1 - lam) h1m_ne, Rat.one_mul]; grind
    apply thinning_bound M.prodEnum μ M.nu η lam (sidonNuRate M.d G.K) (by grind) hlam1 hη_nn hη_sum hmix n
    intro mask fill
    have hmono : wordExpect M.prodEnum M.nu (countTrue mask)
          (fun live => ind (SidonAllWin G n S (insertAt mask fill live))) ≤
        SidonWinProb G M.nu (countTrue mask) (S.restrict mask fill) := by
      unfold SidonWinProb
      exact wordExpect_mono M.prodEnum M.nu M.nu_nonneg (countTrue mask)
        (fun live => ind_mono fun hw => SidonAllWin_restrict S mask fill live hw)
    exact Rat.le_trans hmono (sidon_nu_exp_bound M G himp (countTrue mask) (S.restrict mask fill))

theorem sidon_exp_base_lt_one (M : CollapsedTriangle) (G : SidonGame M)
    (lam : Rat) (hlam0 : 0 < lam) :
    1 - lam + lam * sidonNuRate M.d G.K < 1 := by
  have hr : sidonNuRate M.d G.K < 1 := sidonNuRate_lt_one M.hd
  have hpos : 0 < lam * (1 - sidonNuRate M.d G.K) := Rat.mul_pos hlam0 (by grind)
  grind

end HiddenBitGrid
