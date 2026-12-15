module

public import Sortition.Uniform

/-! Exact metric and exhaustive evaluation. Only kernel reduction is used
for the finite calculations. All distances are integers. -/
@[expose] public section
namespace Sortition.Witness
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def block (i : V) := i.val / 2

def agents (i j : V) : ℕ :=
  if i = j then 0 else if block i = block j then 4997 else 4998

def entry (i : V) (a : A) : ℕ :=
  if a.val = 0 then 2500
  else if (a.val - 1) / 2 ^ block i % 2 = i.val % 2 then 2499 else 7496

def dist : Point → Point → ℕ
  | .inl i, .inl j => agents i j
  | .inl i, .inr a => entry i a
  | .inr a, .inl i => entry i a
  | .inr a, .inr b => if a = b then 0 else 4998

theorem separated (i j : Point) : dist i j = 0 ↔ i = j := by
  rcases i with i|i <;> rcases j with j|j <;> revert i j <;> decide +kernel

theorem symmetric (i j : Point) : dist i j = dist j i := by
  rcases i with i|i <;> rcases j with j|j <;> revert i j <;> decide +kernel

theorem triangle (i j k : Point) : dist i k ≤ dist i j + dist j k := by
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;> revert i j k <;> decide +kernel

def score (p : Panel) (a : A) := ∑ i ∈ p, entry i a

def transversal (p : Panel) : Bool :=
  decide ((p.image block).card = 3)

def winner (p : Panel) : A :=
  if transversal p then
    ⟨(1 + ∑ i ∈ p, (i.val % 2) * 2 ^ block i) % 9, Nat.mod_lt _ (by decide)⟩
  else 0

theorem optimum : score univ 0 = 15000 ∧ ∀ a : A, a ≠ 0 → 15000 < score univ a := by
  decide +kernel

theorem choice : ∀ p ∈ panels, ∀ a : A, a ≠ winner p → score p (winner p) < score p a := by
  decide +kernel

/-- The first radius at which a remaining ball can contain two agents. -/
theorem firstRadius : ∀ i j : V, i ≠ j → 4997 ≤ agents i j := by
  decide +kernel

def ball (r : Panel) (i : V) := r.filter (fun j => agents i j ≤ 4997)
def centers (r : Panel) := r.filter (fun i => 2 ≤ (ball r i).card)

/-- Every reachable nonterminal state has an eligible center at this
radius, and every eligible ball contains exactly two agents. -/
def ready : ℕ → Panel → Bool
  | 0, r => decide (r = ∅)
  | t+1, r =>
    decide (centers r ≠ ∅) && decide (∀ i ∈ centers r,
      (ball r i).card = 2 ∧ ready t (r \ ball r i) = true)

def runs : ℕ → Panel → Finset Panel
  | 0, _ => {∅}
  | t+1, r => (centers r).biUnion fun i =>
      (ball r i).biUnion fun j => (runs t (r \ ball r i)).image (insert j)

theorem noStall : ready 3 univ = true := by decide +kernel

theorem support : runs 3 univ = panels.filter (fun p => transversal p = true) := by
  decide +kernel

theorem supportSize : (runs 3 univ).card = 8 := by decide +kernel

theorem allBad : ∀ p ∈ runs 3 univ, score univ (winner p) = 29985 := by
  decide +kernel

theorem uniformTotal : (∑ p ∈ panels, score univ (winner p)) = 419880 := by
  decide +kernel

/-- Any lottery over the runs has the same expected social cost. -/
theorem expected (μ : Panel → ℝ) (hm : ∑ p ∈ runs 3 univ, μ p = 1) :
    ∑ p ∈ runs 3 univ, μ p * (score univ (winner p) : ℝ) = 29985 := by
  calc
    _ = ∑ p ∈ runs 3 univ, μ p * 29985 := by
      apply sum_congr rfl
      intro p hp
      rw [allBad p hp]
      norm_num
    _ = _ := by rw [← sum_mul, hm, one_mul]

theorem instanceGap :
    (∑ p ∈ panels, score univ (winner p)) < panels.card * 29985 := by
  rw [uniformTotal, panelCount]
  decide

/-- At the same counts, every uniform metric instance has strictly smaller
expected cost relative to its positive optimum than the exhibited lottery.
The comparison is cross-multiplied, with the sum over 20 uniform panels. -/
theorem separation (d : Point → Point → ℝ)
    (nn : ∀ u v, 0 ≤ d u v) (sym : ∀ u v, d u v = d v u)
    (tri : ∀ u v z, d u z ≤ d u v + d v z)
    (o : A) (w : Panel → A)
    (hw : ∀ p ∈ panels, ∀ a, cost (fun i c => d (.inl i) (.inr c)) p (w p) ≤
                             cost (fun i c => d (.inl i) (.inr c)) p a)
    (pos : 0 < cost (fun i c => d (.inl i) (.inr c)) univ o)
    (μ : Panel → ℝ) (hm : ∑ p ∈ runs 3 univ, μ p = 1) :
    (score univ 0 : ℝ) * (∑ p ∈ panels, cost (fun i c => d (.inl i) (.inr c)) univ (w p)) <
    (∑ p ∈ runs 3 univ, μ p * (score univ (winner p) : ℝ)) *
      panels.card * cost (fun i c => d (.inl i) (.inr c)) univ o := by
  rw [expected μ hm, optimum.1, panelCount]
  norm_num
  linarith only [pos, metricBound d nn sym tri o w hw]

end Sortition.Witness
