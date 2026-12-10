import Std

namespace HiddenBitGrid

attribute [simp] Rat.zero_add Rat.add_zero Rat.one_mul

/-- A finite set, enumerated exactly once. -/
structure Enum (α : Type) where
  xs : List α
  unique : xs.Nodup
  mem : ∀ x, x ∈ xs

abbrev Word (α : Type) (n : Nat) := Fin n → α

def cons (a : α) (v : Word α n) : Word α (n+1) := Fin.cases a v
def tail (v : Word α (n+1)) : Word α n := fun i => v i.succ
@[simp] theorem cons_zero (a : α) (v : Word α n) : cons a v 0 = a := rfl
@[simp] theorem cons_succ (a : α) (v : Word α n) (i : Fin n) : cons a v i.succ = v i := rfl
@[simp] theorem tail_cons (a : α) (v : Word α n) : tail (cons a v) = v := rfl
@[simp] theorem cons_eta (v : Word α (n+1)) : cons (v 0) (tail v) = v := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

def sum (l : List α) (f : α → Rat) : Rat :=
  match l with
  | [] => 0
  | x :: xs => f x + sum xs f

theorem sum_add (l : List α) (f g : α → Rat) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum, ih]; grind

theorem sum_scale (l : List α) (c : Rat) (f : α → Rat) :
    sum l (fun x => c * f x) = c * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp [sum, ih, Rat.mul_add]

theorem sum_const (l : List α) (c : Rat) : sum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp [sum, ih]; grind

theorem sum_mono (l : List α) {f g : α → Rat} (h : ∀ x ∈ l, f x ≤ g x) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx => h x (by simp [hx])
    simp only [sum]; grind

theorem sum_comm (l : List α) (s : List β) (f : α → β → Rat) :
    sum l (fun a => sum s (f a)) = sum s (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil => simp [sum, sum_const]
  | cons a l ih => simp [sum, sum_add, ih]

theorem sum_map (l : List α) (e : α → β) (f : β → Rat) :
    sum (l.map e) f = sum l (fun x => f (e x)) := by induction l <;> simp [sum, *]

theorem sum_append (l s : List α) (f : α → Rat) :
    sum (l ++ s) f = sum l f + sum s f := by induction l <;> simp [sum, *, Rat.add_assoc]

theorem sum_flatMap (l : List α) (s : α → List β) (f : β → Rat) :
    sum (l.flatMap s) f = sum l (fun x => sum (s x) f) := by
  induction l <;> simp [sum, sum_append, *]

namespace Enum

def card (s : Enum α) := s.xs.length
def total (s : Enum α) := sum s.xs
def avg (s : Enum α) (f : α → Rat) := s.total f / s.card

def fin (n : Nat) : Enum (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
@[simp] theorem card_fin (n) : (fin n).card = n := by simp [card, fin]

def single (a : α) (h : ∀ b, b = a) : Enum α := ⟨[a], by simp, by simpa using h⟩

def transport (s : Enum α) (f : α → β) (g : β → α)
    (gf : ∀ a, g (f a) = a) (fg : ∀ b, f (g b) = b) : Enum β where
  xs := s.xs.map f
  unique := List.pairwise_map.mpr (s.unique.imp fun {a b} h eq => h (by
    simpa [gf] using congrArg g eq))
  mem b := List.mem_map.mpr ⟨g b, s.mem _, fg _⟩

def prod (s : Enum α) (t : Enum β) : Enum (α × β) where
  xs := s.xs.flatMap (fun x => t.xs.map (x, ·))
  unique := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _; apply List.pairwise_map.mpr
      exact t.unique.imp fun h eq => h (congrArg Prod.snd eq)
    · apply s.unique.imp
      intro a b h x hx y hy eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact h (congrArg Prod.fst eq)
  mem p := List.mem_flatMap.mpr ⟨p.1, s.mem _, List.mem_map.mpr ⟨p.2, t.mem _, rfl⟩⟩

theorem cons_pair (p : α × Word α n) : (cons p.1 p.2 0, tail (cons p.1 p.2)) = p := rfl

def words (s : Enum α) : (n : Nat) → Enum (Word α n)
  | 0 => single Fin.elim0 (fun _ => funext (fun i => i.elim0))
  | n+1 => ((s.prod (s.words n))).transport (fun p => cons p.1 p.2)
      (fun v => (v 0, tail v)) cons_pair cons_eta

@[simp] theorem card_transport (s : Enum α) (f : α → β) (g gf fg) :
    (s.transport f g gf fg).card = s.card := by simp [transport, card]
@[simp] theorem card_prod (s : Enum α) (t : Enum β) :
    (s.prod t).card = s.card * t.card := by simp [prod, card, List.length_flatMap, List.map_const', List.sum_replicate_nat]
@[simp] theorem card_words (s : Enum α) (n : Nat) : (s.words n).card = s.card ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_comm]

theorem total_prod (s : Enum α) (t : Enum β) (f : α × β → Rat) :
    (s.prod t).total f = s.total (fun x => t.total (fun y => f (x,y))) := by
  simp [total, prod, sum_flatMap, sum_map]

theorem card_pos (s : Enum α) (x : α) : 0 < s.card := by
  have := s.mem x
  cases e : s.xs <;> simp_all [card]

theorem avg_const (s : Enum α) (hs : 0 < s.card) (c : Rat) : s.avg (fun _ => c) = c := by
  rw [avg, total, sum_const]
  change (s.card : Rat) * c / s.card = _
  rw [Rat.mul_comm, Rat.mul_div_cancel (by simp; omega)]

theorem avg_mono (s : Enum α) {f g : α → Rat} (h : ∀ x, f x ≤ g x) : s.avg f ≤ s.avg g := by
  simp only [avg, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (sum_mono _ fun x _ => h x)
    (by by_cases hz : s.card = 0
        · simp [hz, Rat.inv_zero]
        · have := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)); grind)

theorem avg_scale (s : Enum α) (c : Rat) (f : α → Rat) :
    s.avg (fun x => c * f x) = c * s.avg f := by simp [avg, total, sum_scale, Rat.div_def, Rat.mul_assoc]

theorem avg_add (s : Enum α) (f g : α → Rat) :
    s.avg (fun x => f x + g x) = s.avg f + s.avg g := by
  simp [avg, total, sum_add, Rat.div_def, Rat.add_mul]

theorem sum_scale_right (l : List α) (c : Rat) (f : α → Rat) :
    sum l (fun x => f x * c) = sum l f * c := by
  simpa only [Rat.mul_comm c] using sum_scale l c f

theorem avg_prod (s : Enum α) (t : Enum β) (f : α × β → Rat) :
    (s.prod t).avg f = s.avg (fun a => t.avg (fun b => f (a,b))) := by
  simp only [avg, total_prod, card_prod, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  unfold total
  rw [sum_scale_right]
  grind

theorem avg_swap (s : Enum α) (t : Enum β) (f : α → β → Rat) :
    s.avg (fun a => t.avg (f a)) = t.avg (fun b => s.avg (fun a => f a b)) := by
  simp only [avg, total, Rat.div_def]
  rw [sum_scale_right, sum_scale_right, sum_comm]
  grind

theorem avg_words_succ (s : Enum α) (n) (f : Word α (n+1) → Rat) :
    (s.words (n+1)).avg f = s.avg (fun x => (s.words n).avg (fun w => f (cons x w))) := by
  rw [words, ← avg_prod s (s.words n) (fun p => f (cons p.1 p.2))]
  simp [avg, total, transport, sum_map, card]

end Enum
end HiddenBitGrid
