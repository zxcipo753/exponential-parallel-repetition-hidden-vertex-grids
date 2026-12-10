import HiddenBitGrid.Jensen

namespace HiddenBitGrid

namespace Enum

noncomputable def sub (s : Enum α) (P : α → Prop) : Enum {x // P x} := by
  classical
  let l := s.xs.filter (fun x => decide (P x))
  have hl : ∀ x ∈ l, P x := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨l.attachWith P hl, ?_, fun x => (List.mem_attachWith hl x).mpr
    (List.mem_filter.mpr ⟨s.mem _, by simp [x.property]⟩)⟩
  have h := s.unique.sublist (List.filter_sublist (p := fun x => decide (P x)))
  change l.Nodup at h
  rw [← List.attachWith_map_subtype_val (p := P) hl] at h
  exact (List.pairwise_map.mp h).imp fun hv e => hv (congrArg Subtype.val e)

noncomputable def count (s : Enum α) (P : α → Prop) := (s.sub P).card

theorem count_eq_filter (s : Enum α) (P : α → Prop) :
    s.count P = (s.xs.filter (fun x => @decide (P x) (Classical.propDecidable _))).length := by
  simp [count, sub, card, List.length_attachWith]

theorem card_le (s : Enum α) (t : Enum β) (e : α → β)
    (inj : ∀ a b, e a = e b → a = b) : s.card ≤ t.card := by
  have h : (s.xs.map e).Nodup := List.pairwise_map.mpr
    (s.unique.imp fun h eq => h (inj _ _ eq))
  simpa [card] using h.length_le_of_subset (l₂ := t.xs) (fun {_} _ => t.mem _)

theorem perm (s t : Enum α) : s.xs.Perm t.xs :=
  (List.perm_ext_iff_of_nodup s.unique t.unique).mpr fun x => ⟨fun _ => t.mem x, fun _ => s.mem x⟩

theorem sum_perm {l l' : List α} (h : l.Perm l') (f : α → Rat) : sum l f = sum l' f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [sum, ih]
  | swap => simp only [sum]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem avg_eq (s t : Enum α) (f : α → Rat) : s.avg f = t.avg f := by
  simp only [avg, total, card, (s.perm t).length_eq, sum_perm (s.perm t)]

theorem avg_bij (s : Enum α) (t : Enum β) (e : α → β) (d : β → α)
    (de : ∀ x, d (e x) = x) (ed : ∀ y, e (d y) = y) (f : β → Rat) :
    s.avg (fun x => f (e x)) = t.avg f := by
  rw [← (s.transport e d de ed).avg_eq t]
  simp [avg, total, transport, sum_map, card]

theorem sum_ind (l : List α) (P : α → Prop) :
    sum l (fun a => ind (P a)) =
    ((l.filter (fun a => @decide (P a) (Classical.propDecidable _))).length : Rat) := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simp only [sum, List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons,
        Rat.natCast_add]
      rw [show ind (P a) = 1 by simp [ind, h], ih]; grind
    · simp only [sum, List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rw [show ind (P a) = 0 by simp [ind, h], Rat.zero_add, ih]

theorem avg_ind (s : Enum α) (P : α → Prop) :
    s.avg (fun x => ind (P x)) = (s.count P : Rat) / s.card := by
  rw [avg, total, count_eq_filter, sum_ind]

theorem count_except (s : Enum α) (a : α) : s.count (fun x => x ≠ a) = s.card - 1 := by
  classical
  rw [count_eq_filter, card, ← List.length_erase_of_mem (s.mem a), s.unique.erase_eq_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases h : x = a <;> simp [h]

def atIndex (s : Enum α) (i : Fin s.card) : α := s.xs[i.val]'i.isLt
noncomputable def index (s : Enum α) (a : α) : Fin s.card := by
  classical
  exact ⟨s.xs.idxOf a, List.idxOf_lt_length_of_mem (s.mem _)⟩

@[simp] theorem at_index (s : Enum α) (a : α) : s.atIndex (s.index a) = a := by
  classical
  exact List.getElem_idxOf _
@[simp] theorem index_at (s : Enum α) (i : Fin s.card) : s.index (s.atIndex i) = i := by
  classical
  exact Fin.ext (s.unique.idxOf_getElem i.val i.isLt)

noncomputable def maps (s : Enum α) (t : Enum β) : Enum (α → β) :=
  (t.words s.card).transport (fun w a => w (s.index a)) (fun f i => f (s.atIndex i))
    (fun _ => funext fun _ => by simp) (fun _ => funext fun _ => by simp)

@[simp] theorem card_maps (s : Enum α) (t : Enum β) : (s.maps t).card = t.card^s.card := by
  simp [maps]

end Enum

theorem swap3 {α β γ : Type} (a : Enum α) (b : Enum β) (c : Enum γ) (f : α → β → γ → Rat) :
    a.avg (fun x => b.avg (fun y => c.avg (f x y))) =
    c.avg (fun z => b.avg (fun y => a.avg (fun x => f x y z))) := by
  rw [a.avg_swap b]
  simp only [a.avg_swap c]
  rw [b.avg_swap c]

/-- The tripartite version expressed directly on three independent arrays. -/
theorem jensen_three (s : Enum α) (t : Enum β) (v : Enum γ)
    (hs : 0 < s.card) (ht : 0 < t.card) (hv : 0 < v.card) (P : α → β → γ → Prop) (L : Nat) :
    (s.avg (fun x => t.avg (fun y => v.avg (fun z => ind (P x y z)))))^(L^3) ≤
    (s.words L).avg (fun x => (t.words L).avg (fun y => (v.words L).avg
      (fun z => ind (∀ i j k, P (x i) (y j) (z k))))) := by
  let a := Axes.axis v (.axis t (.axis s .nil))
  have hp : 0 < a.space.card := by
    change 0 < (v.prod (t.prod (s.prod (Enum.single () (fun _ => rfl))))).card
    simp only [Enum.card_prod]; exact Nat.mul_pos hv (Nat.mul_pos ht (Nat.mul_pos hs Nat.zero_lt_one))
  have h := jensen_grid_general a hp (fun p => P p.2.2.1 p.2.1 p.1) L
  change ((v.prod (t.prod (s.prod _))).avg _)^(L^3) ≤
    (((v.words L).prod ((t.words L).prod ((s.words L).prod _))).avg _) at h
  simp only [Enum.avg_prod] at h
  have unit_avg (f : Unit → Rat) : Axes.nil.space.avg f = f () := by
    simp [Axes.space, Enum.single, Enum.avg, Enum.total, Enum.card, sum]; grind
  simp only [unit_avg] at h
  dsimp [a, Axes.full] at h
  rw [swap3 s t v (fun x y z => ind (P x y z)),
    swap3 (s.words L) (t.words L) (v.words L) (fun x y z => ind (∀ i j k, P (x i) (y j) (z k)))]
  exact h

end HiddenBitGrid
