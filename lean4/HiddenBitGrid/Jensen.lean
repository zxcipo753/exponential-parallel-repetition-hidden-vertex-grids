import HiddenBitGrid.Finite

namespace HiddenBitGrid

open Classical in
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_nonneg (p) : 0 ≤ ind p := by unfold ind; split <;> decide
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind] <;> decide
theorem ind_and (p q) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem pow_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

theorem pow_add (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem pow_mul (x : Rat) (a b : Nat) : x^(a*b) = (x^a)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, ih, Rat.pow_succ]

theorem mul_pow (x y : Rat) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Rat.pow_succ, ih]; grind

def slope (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => t * slope t n + t^n

/-- Supporting line for a power, proved by the monotonicity of the preceding power. -/
theorem tangent {x t : Rat} (hx : 0 ≤ x) (ht : 0 ≤ t) (n) :
    t^n + slope t n * (x-t) ≤ x^n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    have hprod : 0 ≤ (x-t)*(x^n-t^n) := by
      by_cases h : t ≤ x
      · have hp := pow_mono ht h n
        exact Rat.mul_nonneg (by grind) (by grind)
      · have hp := pow_mono hx (show x ≤ t by grind) n
        have := Rat.mul_nonneg (show 0 ≤ t-x by grind) (show 0 ≤ t^n-x^n by grind)
        grind
    have := Rat.mul_le_mul_of_nonneg_left ih ht
    simp only [Rat.pow_succ, slope]; grind

theorem Enum.avg_nonneg (s : Enum α) {f : α → Rat} (h : ∀ x, 0 ≤ f x) : 0 ≤ s.avg f := by
  have hv := s.avg_mono h
  simpa [Enum.avg, Enum.total, sum_const, Rat.div_def] using hv

/-- Exact finite power mean on an arbitrary nonempty enumerated set. -/
theorem jensen_power (s : Enum α) (hs : 0 < s.card) (f : α → Rat) (hf : ∀ a, 0 ≤ f a) (L : Nat) :
    (s.avg f)^L ≤ s.avg (fun a => (f a)^L) := by
  let t := s.avg f
  let c := slope t L
  have ht : 0 ≤ t := s.avg_nonneg hf
  have h := s.avg_mono (f := fun a => (t^L - c*t) + c*f a)
    (g := fun a => (f a)^L) (fun a => by have := tangent (hf a) ht L; dsimp [c]; grind)
  rw [s.avg_add (fun _ => t^L-c*t) (fun a => c*f a), s.avg_const hs, s.avg_scale] at h
  change t^L ≤ _
  change t^L - c*t + c*t ≤ _ at h
  grind

theorem all_cons_iff (x : α) (w : Word α n) (P : α → Prop) :
    (∀ i, P (cons x w i)) ↔ P x ∧ ∀ i, P (w i) :=
  ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h i => Fin.cases h.1 h.2 i⟩

theorem avg_all (s : Enum α) (P : α → Prop) (L : Nat) :
    (s.words L).avg (fun w => ind (∀ i, P (w i))) = (s.avg (fun a => ind (P a)))^L := by
  induction L with
  | zero =>
    have h : (fun w : Word α 0 => ind (∀ i, P (w i))) = fun _ => (1 : Rat) := by
      funext w; simp [ind, show ∀ i, P (w i) from fun i => i.elim0]
    rw [h, Enum.avg_const _ (by simp), Rat.pow_zero]
  | succ n ih =>
    rw [Enum.avg_words_succ, Rat.pow_succ]
    simp only [all_cons_iff, ind_and, Enum.avg_scale, ih]
    simpa only [Rat.mul_comm ((s.avg fun a => ind (P a))^n)] using
      s.avg_scale ((s.avg fun a => ind (P a))^n) (fun a => ind (P a))

/-- Heterogeneous axes allow unrelated finite alphabets at each vertex. -/
inductive Axes : Type 1 where
  | nil
  | axis {α : Type} (s : Enum α) (rest : Axes)

namespace Axes

@[reducible] def Point : Axes → Type
  | nil => Unit
  | @axis α _ b => α × b.Point

@[reducible] def space : (a : Axes) → Enum a.Point
  | nil => Enum.single () (fun _ => rfl)
  | axis s b => s.prod b.space

@[reducible] def repeatAxes (L : Nat) : Axes → Axes
  | nil => nil
  | axis s b => axis (s.words L) (b.repeatAxes L)

def dim : Axes → Nat
  | nil => 0
  | axis _ b => b.dim + 1

def full (L : Nat) : (a : Axes) → (a.Point → Prop) → (a.repeatAxes L).Point → Prop
  | nil, P, _ => P ()
  | axis _ b, P, z => b.full L (fun y => ∀ i, P (z.1 i, y)) z.2

theorem card_pos_parts (s : Enum α) (t : Enum β) (h : 0 < (s.prod t).card) :
    0 < s.card ∧ 0 < t.card := by
  rw [Enum.card_prod] at h
  constructor <;> apply Nat.pos_of_ne_zero <;> intro e <;> simp [e] at h

theorem repeat_pos (a : Axes) (ha : 0 < a.space.card) (L) : 0 < (a.repeatAxes L).space.card := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | axis s b ih =>
    have ha := card_pos_parts s b.space ha
    change 0 < ((s.words L).prod (b.repeatAxes L).space).card
    rw [Enum.card_prod, Enum.card_words]
    exact Nat.mul_pos (Nat.pow_pos ha.1) (ih ha.2)
end Axes

/-- Complete-grid inequality in every arity, including heterogeneous vertex sets. -/
theorem jensen_grid_general (a : Axes) (ha : 0 < a.space.card) (P : a.Point → Prop) (L : Nat) :
    (a.space.avg (fun x => ind (P x)))^(L^a.dim) ≤
    (a.repeatAxes L).space.avg (fun z => ind (a.full L P z)) := by
  induction a with
  | nil => simp [Axes.space, Axes.dim, Axes.repeatAxes, Axes.full, Enum.single, Enum.avg,
      Enum.card, Enum.total, sum, Rat.div_def]
  | axis s b ih =>
    have ha := Axes.card_pos_parts s b.space ha
    change _ × b.Point → Prop at P
    let f (w : Word _ L) := b.space.avg (fun y => ind (∀ i, P (w i,y)))
    let u (y : b.Point) := s.avg (fun x => ind (P (x,y)))
    have h₁ : ((Axes.axis s b).space.avg (fun x => ind (P x)))^L ≤ (s.words L).avg f := by
      change ((s.prod b.space).avg _)^L ≤ _
      rw [Enum.avg_prod, s.avg_swap b.space (fun x y => ind (P (x,y)))]
      unfold f
      rw [(s.words L).avg_swap b.space (fun w y => ind (∀ i, P (w i,y)))]
      have heq : (fun y => (s.words L).avg (fun w => ind (∀ i, P (w i, y)))) = fun y => (u y)^L :=
        funext fun y => avg_all s (fun x => P (x, y)) L
      change (b.space.avg u)^L ≤ b.space.avg (fun y => (s.words L).avg (fun w => ind (∀ i, P (w i, y))))
      rw [heq]
      exact jensen_power b.space ha.2 u (fun y => s.avg_nonneg fun x => ind_nonneg _) L
    have h₂ := pow_mono (Rat.pow_nonneg ((s.prod b.space).avg_nonneg fun _ => ind_nonneg _))
      h₁ (L^b.dim)
    have h₃ := jensen_power (s.words L) (by simp; exact Nat.pow_pos ha.1) f
      (fun w => b.space.avg_nonneg fun _ => ind_nonneg _) (L^b.dim)
    have h₄ := (s.words L).avg_mono (fun w => ih ha.2 (fun y => ∀ i, P (w i,y)))
    rw [Axes.dim, Nat.pow_succ, Nat.mul_comm (L^b.dim), pow_mul]
    exact Rat.le_trans h₂ (Rat.le_trans h₃ (Rat.le_trans h₄
      (by rw [Enum.avg_prod]; exact Rat.le_refl)))

end HiddenBitGrid
