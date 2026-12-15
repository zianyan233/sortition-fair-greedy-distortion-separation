module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
A quantitative strict upper bound for every uniform lottery at n=6, k=3, m=9.
The formal proof uses a coarser sum of slacks than the averaging proof in the paper.
-/
@[expose] public section
namespace Sortition
open Finset

abbrev V := Fin 6
abbrev A := Fin 9
abbrev Panel := Finset V
abbrev Point := V ⊕ A
def panels : Finset Panel := (univ : Panel).powersetCard 3

theorem panelCount : panels.card = 20 := by decide +kernel
theorem balanced : ∀ i : V, (panels.filter (fun p => i ∈ p)).card = 10 := by
  decide +kernel

theorem totalCost (r : V → ℝ) : ∑ p ∈ panels, ∑ i ∈ p, r i = 10 * ∑ i, r i := by
  calc
    _ = ∑ p ∈ panels, ∑ i : V, if i ∈ p then r i else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, balanced]
      simp [nsmul_eq_mul]

/-- Only necessary inequalities are used. Here x is the agent-alternative
matrix and y measures distance from an alternative to the comparator. -/
structure Constraints (x : V → A → ℝ) (y : A → ℝ) (o : A) where
  nn : ∀ i, 0 ≤ x i o
  lower : ∀ i a, y a ≤ x i o + x i a
  upper : ∀ i a, x i a ≤ x i o + y a
  path : ∀ i j a b, x j b ≤ x i b + x i a + x j a

def cost (x : V → A → ℝ) (p : Panel) (a : A) := ∑ i ∈ p, x i a
def gap (x : V → A → ℝ) (o : A) (p : Panel) (a : A) :=
  cost x univ o + 2 * cost x p o - cost x univ a

/-- The panel bound, together with control of each summand in both
triangle inequalities. -/
theorem localBounds {x : V → A → ℝ} {y : A → ℝ} {o : A}
    (M : Constraints x y o) {p : Panel} (hp : p ∈ panels)
    {a : A} (hw : cost x p a ≤ cost x p o) :
    0 ≤ gap x o p a ∧ 3 * y a ≤ 2 * cost x p o ∧
    (∀ i ∈ p, x i o + x i a - y a ≤ gap x o p a) ∧
    (∀ i ∉ p, x i o + y a - x i a ≤ gap x o p a) := by
  have hc : p.card = 3 := mem_powersetCard_univ.mp hp
  have ho : (univ \ p).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), hc]
    decide
  let f := fun i => x i o + x i a - y a
  let g := fun i => x i o + y a - x i a
  have hf : ∀ i ∈ p, 0 ≤ f i := fun i _ => sub_nonneg.mpr (M.lower i a)
  have hg : ∀ i ∈ univ \ p, 0 ≤ g i := fun i _ => sub_nonneg.mpr (M.upper i a)
  have F : ∑ i ∈ p, f i = cost x p o + cost x p a - 3 * y a := by
    simp [f, cost, sum_sub_distrib, sum_add_distrib, hc, nsmul_eq_mul]
  have G : ∑ i ∈ univ \ p, g i =
      (cost x univ o - cost x p o) + 3 * y a - (cost x univ a - cost x p a) := by
    simp only [g, cost, sum_sub_distrib, sum_add_distrib, sum_const, ho, nsmul_eq_mul]
    rw [sum_sdiff_eq_sub (subset_univ _), sum_sdiff_eq_sub (subset_univ _)]
    norm_num
  have nf := sum_nonneg hf
  have ng := sum_nonneg hg
  unfold gap
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro i hi
    change f i ≤ _
    linarith [single_le_sum hf hi]
  · intro i hi
    change g i ≤ _
    linarith [single_le_sum hg (show i ∈ univ \ p from mem_sdiff.mpr ⟨mem_univ _, hi⟩)]

/-- A repeated winner gives a voter close to the comparator. -/
theorem smallRadius {x : V → A → ℝ} {y : A → ℝ} {o : A}
    {w : Panel → A} {L : ℝ}
    (inside : ∀ p ∈ panels, ∀ i ∈ p, x i o + x i (w p) - y (w p) ≤ L)
    (outside : ∀ p ∈ panels, ∀ i ∉ p, x i o + y (w p) - x i (w p) ≤ L) :
    ∃ h, x h o ≤ L := by
  have hc : (panels.image w).card < panels.card :=
    lt_of_le_of_lt (card_le_univ _) (by rw [panelCount]; decide)
  obtain ⟨p,hp,q,hq,hne,heq⟩ := exists_ne_map_eq_of_card_image_lt hc
  have hns : ¬p ⊆ q := fun hs => hne (eq_of_subset_of_card_le hs
    (by rw [show p.card = 3 from mem_powersetCard_univ.mp hp,
            show q.card = 3 from mem_powersetCard_univ.mp hq]))
  obtain ⟨i,hip,hiq⟩ := not_subset.mp hns
  have h := inside p hp i hip
  rw [heq] at h
  exact ⟨i, by linarith [outside q hq i hiq]⟩

private theorem extra : ∀ h i : V, h ≠ i →
    ∃ j : V, h ≠ j ∧ i ≠ j ∧ ∃ q ∈ panels, i ∈ q ∧ j ∉ q := by
  decide +kernel

/-- Compare a triple containing h with another triple separating the
other two members. This propagates the radius bound to every voter. -/
theorem propagate {x : V → A → ℝ} {y : A → ℝ} {o : A}
    (M : Constraints x y o) {w : Panel → A} {L : ℝ}
    (center : ∀ p ∈ panels, 3 * y (w p) ≤ 2 * cost x p o)
    (inside : ∀ p ∈ panels, ∀ i ∈ p, x i o + x i (w p) - y (w p) ≤ L)
    (outside : ∀ p ∈ panels, ∀ i ∉ p, x i o + y (w p) - x i (w p) ≤ L)
    (i : V) : x i o ≤ 8 * L := by
  obtain ⟨h,hr⟩ := smallRadius inside outside
  by_cases hi : h = i
  · subst i
    linarith [M.nn h]
  obtain ⟨j,hj,ij,q,hq,iq,jq⟩ := extra h i hi
  let p : Panel := {h,i,j}
  have hp : p ∈ panels := mem_powersetCard_univ.mpr (by simp [p,hi,hj,ij])
  have hsum : cost x p o = x h o + (x i o + x j o) := by simp [cost,p,hi,hj,ij]
  have hD := center p hp
  rw [hsum] at hD
  have hi' := inside p hp i (by simp [p])
  have hj' := inside p hp j (by simp [p])
  linarith only [hr, hD, hi', hj', inside q hq i iq, outside q hq j jq,
    M.path i j (w p) (w q), M.nn j]

theorem uniformBound {x : V → A → ℝ} {y : A → ℝ} {o : A}
    (M : Constraints x y o) (w : Panel → A)
    (hw : ∀ p ∈ panels, cost x p (w p) ≤ cost x p o) :
    960 * (∑ p ∈ panels, cost x univ (w p)) ≤ 1919 * 20 * cost x univ o := by
  let g := fun p => gap x o p (w p)
  let L := ∑ p ∈ panels, g p
  have b := fun p hp => localBounds M hp (hw p hp)
  have nonneg : ∀ p ∈ panels, 0 ≤ g p := fun p hp => (b p hp).1
  have dom : ∀ p ∈ panels, g p ≤ L := fun _ hp => single_le_sum nonneg hp
  have all : ∀ i : V, x i o ≤ 8 * L :=
    propagate M (w := w) (fun p hp => (b p hp).2.1)
      (fun p hp i hi => ((b p hp).2.2.1 i hi).trans (dom p hp))
      (fun p hp i hi => ((b p hp).2.2.2 i hi).trans (dom p hp))
  have bound : cost x univ o ≤ 48 * L := by
    have h := sum_le_sum (s := univ) (fun i _ => all i)
    rw [sum_const, nsmul_eq_mul, show (univ : Panel).card = 6 by decide] at h
    norm_num at h
    unfold cost
    linarith
  have total : ∑ p ∈ panels, cost x p o = 10 * cost x univ o :=
    totalCost (fun i => x i o)
  have eqn : L = 40 * cost x univ o - ∑ p ∈ panels, cost x univ (w p) := by
    unfold L g gap
    rw [sum_sub_distrib, sum_add_distrib, sum_const, panelCount, nsmul_eq_mul,
      ← mul_sum, total]
    norm_num
    ring
  linarith

/-- The uniform theorem for an arbitrary real pseudometric on the disjoint union. -/
theorem metricBound (d : Point → Point → ℝ)
    (nn : ∀ u v, 0 ≤ d u v) (sym : ∀ u v, d u v = d v u)
    (tri : ∀ u v z, d u z ≤ d u v + d v z)
    (o : A) (w : Panel → A)
    (hw : ∀ p ∈ panels, ∀ a, cost (fun i c => d (.inl i) (.inr c)) p (w p) ≤
                             cost (fun i c => d (.inl i) (.inr c)) p a) :
    960 * (∑ p ∈ panels, cost (fun i c => d (.inl i) (.inr c)) univ (w p)) ≤
    1919 * 20 * cost (fun i c => d (.inl i) (.inr c)) univ o := by
  apply uniformBound (y := fun a => d (.inr o) (.inr a)) _ w (fun p hp => hw p hp o)
  refine ⟨fun i => nn _ _, ?_, fun i a => tri _ _ _, ?_⟩
  · intro i a
    rw [sym (.inl i) (.inr o)]
    exact tri _ _ _
  · intro i j a b
    linarith only [tri (.inl j) (.inr a) (.inr b), tri (.inr a) (.inl i) (.inr b),
      sym (.inr a) (.inl i)]

end Sortition
