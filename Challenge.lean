module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Std
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
section
namespace Penney
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem ratio_iff {a b c d : K} (h : 0 < a + b) (h' : 0 < c + d) : d / (c + d) < b / (a + b) ↔ 0 < b*c - d*a := by sorry
theorem comparison {a b c d s t u v e : K} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (ha' : a ≤ 1 - s - t + e) (hb' : 1 - b ≤ u) (hc' : 1 - c ≤ s + v) (hgap : u + v + e < t) : 0 < b*c - d*a := by sorry
theorem productLower {v w p q r s : K} (hw₀ : 0 ≤ w) (hw : w ≤ 1) (hp : p ≤ 1) (hp₀ : 0 ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s) (hpr : p - v ≤ r) (hqs : q - w ≤ s) : p*q - v*w ≤ r+s := by sorry
theorem productUpper {v w p q e : K} (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : p ≤ 1) (hq : q ≤ 1) (he : 0 ≤ e) (v' : v ≤ p+e) (w' : w ≤ q+e) : v*w - p*q ≤ 2*e + e^2 := by sorry
theorem endpoints : (3/10 + 40/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 1 ∧ (9/10 + 40/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 2 ∧ (6/10 + 20/110 + 105/1320 + 756/17160/(1-4/14) + 54/40320 : ℚ) < 1 ∧ (3/10 + 10/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 7/9 ∧ (6/10+20/110+105/1320/(1-4/13)+18/40320 : ℚ) < 1-28/40320 := by sorry
theorem truncation_wins {a b c d A B C D r s e : K} (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hA : A ≤ 1) (hB : 0 ≤ B) (hB' : B ≤ 1) (hD : D ≤ 1) (he : 0 ≤ e) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha' : a ≤ A+e) (hb' : B-b ≤ r) (hc'' : C-c ≤ s) (hd' : d ≤ D+e) (hm : r+s+2*e+e^2 < B*C-D*A) (p : 0 < a+b) (q : 0 < c+d) : d/(c+d) < b/(a+b) := by sorry
theorem third_order : (2 * 6864 / (12*13*14*15) / (1-4/16) + (2*12/40320+(12/40320)^2)*9*10*11 + 5/12 + 6/(12*13) + 931/(12*13*14) : ℚ) < 203/100 ∧ (2 * 6864 / (13*14*15*16) / (1-4/17) + (2*12/362880+(12/362880)^2)*10*11*12 + 1/13 + 40/(13*14) + 20/(13*14*15) : ℚ) < 803/1000 := by sorry
end Penney
end

section
namespace Penney.Finite
abbrev Word := List Nat
def arrange : Nat → Word → List Word
  | 0, _ => [[]]
  | n + 1, xs =>
    xs.flatMap fun a => (arrange n (xs.erase a)).map (a :: ·)
theorem mem_arrange {n : Nat} {xs ys : Word} (h : xs.length = n) : ys ∈ arrange n xs ↔ ys.Perm xs := by sorry
theorem nodup_arrange (n : Nat) {xs : Word} (h : xs.Nodup) : (arrange n xs).Nodup := by sorry
def orders (n : Nat) : List Word := arrange n (List.range' 1 n)
theorem mem_orders {n : Nat} {w : Word} : w ∈ orders n ↔ w.Perm (List.range' 1 n) := by sorry
theorem nodup_orders (n : Nat) : (orders n).Nodup := by sorry
def st (w : Word) : Word :=
  w.map fun x => (w.countP fun y => y < x) + 1
theorem st_lt_iff (w : Word) {i j : Nat} (hi : i < w.length) (hj : j < w.length) : (st w)[i]'(by simpa [st] using hi) < (st w)[j]'(by simpa [st] using hj) ↔ w[i] < w[j] := by sorry
def window (w : Word) (k i : Nat) : Word := st ((w.drop i).take k)
def ending (k d : Nat) (v : Word) : List Word :=
  (orders (k + d)).filter fun w => window w k d == v
def overlap (k : Nat) (u v : Word) : Nat :=
  (ending k 1 v).countP fun w => window w k 0 == u
theorem overlap_eq_count {k : Nat} {u v : Word} {table : List Word} (hn : table.Nodup) (ht : ∀ w, w ∈ table ↔ w.Perm (List.range' 1 (k + 1)) ∧ window w k 0 = u ∧ window w k 1 = v) : overlap k u v = table.length := by sorry
def load (k : Nat) (a b : Word) : Nat := overlap k a a + overlap k b a
def wins (k d : Nat) (a b : Word) : Nat :=
  (ending k d b).countP fun w => (List.range d).all fun i =>
    let p := window w k i
    p != a && p != b
def winnerOrders (k d : Nat) (a b : Word) : List Word :=
  (ending k d b).filter fun w => (List.range d).all fun i =>
    let p := window w k i
    p != a && p != b
theorem mem_winnerOrders {k d : Nat} {w a b : Word} : w ∈ winnerOrders k d a b ↔ w.Perm (List.range' 1 (k + d)) ∧ window w k d = b ∧ ∀ i < d, window w k i ≠ a ∧ window w k i ≠ b := by sorry
theorem nodup_winnerOrders (k d : Nat) (a b : Word) : (winnerOrders k d a b).Nodup := by sorry
theorem wins_eq_length (k d : Nat) (a b : Word) : wins k d a b = (winnerOrders k d a b).length := by sorry
theorem wins_eq_count {k d : Nat} {a b : Word} {table : List Word} (hn : table.Nodup) (ht : ∀ w, w ∈ table ↔ w.Perm (List.range' 1 (k + d)) ∧ window w k d = b ∧ ∀ i < d, window w k i ≠ a ∧ window w k i ≠ b) : wins k d a b = table.length := by sorry
def exceptional (a b : Word) : Bool :=
  (a == [1,2,3,4] && b == [3,4,2,1]) ||
  (a == [4,3,2,1] && b == [2,1,3,4]) ||
  (a == [2,4,3,1] && b == [3,1,4,2]) ||
  (a == [3,1,2,4] && b == [2,4,1,3])
def test (k : Nat) (a b : Word) : Bool :=
  wins k 1 a b + load k b a == wins k 1 b a + load k a b &&
    (if load k a b > load k b a then
      if exceptional a b then wins k (6-k) a b == wins k (6-k) b a
      else decide (wins k (6-k) a b > wins k (6-k) b a)
    else true)
def check (k : Nat) : Bool :=
  (orders k).all fun a => (orders k).all fun b => test k a b
theorem check_three : check 3 = true := by sorry
theorem check_four : check 4 = true := by sorry
theorem certified {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4) (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) : test k a b = true := by sorry
theorem one_step {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4) (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) : (wins k 1 a b : Int) - wins k 1 b a = (load k a b : Int) - load k b a := by sorry
theorem at_six {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4) (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) (h : load k b a < load k a b) : (if exceptional a b then wins k (6-k) a b = wins k (6-k) b a else wins k (6-k) b a < wins k (6-k) a b) := by sorry
theorem four_tie_counts {a b : Word} (he : exceptional a b = true) : wins 4 1 a b = 5 ∧ wins 4 1 b a = 4 ∧ wins 4 2 a b = 24 ∧ wins 4 2 b a = 24 := by sorry
def rotate (a : Word) : Word := a.drop (a.length - 1) ++ a.take (a.length - 1)
def checkRotation (k : Nat) : Bool :=
  (orders k).all fun a =>
    let b := rotate a
    decide (load k b a < load k a b) && !exceptional a b
theorem rotation_small {k : Nat} {a : Word} (hk : k = 3 ∨ k = 4) (ha : a.Perm (List.range' 1 k)) : load k (rotate a) a < load k a (rotate a) ∧ exceptional a (rotate a) = false := by sorry
end Penney.Finite
end

section
namespace Penney.FirstHit
open Penney.Finite
def liftRank (r x : Nat) := if x < r then x else x+1
def prepend (b : Word) (r : Nat) := r :: b.map (liftRank r)
theorem range_iff {x n : Nat} : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by sorry
theorem count_smaller {w : Word} {n x : Nat} (hp : w.Perm (List.range' 1 n)) (hx : x ∈ w) : (w.countP (fun t => t < x)) + 1 = x := by sorry
theorem lift_lt (r x y : Nat) : liftRank r x < liftRank r y ↔ x < y := by sorry
theorem st_lift {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) (r : Nat) : st (b.map (liftRank r)) = b := by sorry
theorem prepend_perm {b : Word} {k r : Nat} (hb : b.Perm (List.range' 1 k)) (hr : r ∈ List.range' 1 (k+1)) : (prepend b r).Perm (List.range' 1 (k+1)) := by sorry
theorem reconstruct {r k : Nat} {t : Word} (hp : (r :: t).Perm (List.range' 1 (k+1))) : prepend (st t) r = r :: t := by sorry
theorem ending_prepend {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) : (ending k 1 b).Perm ((List.range' 1 (k+1)).map (prepend b)) := by sorry
theorem ending_size {k : Nat} {b : Word} (hb : b.Perm (List.range' 1 k)) : (ending k 1 b).length = k+1 := by sorry
theorem partition (k : Nat) {a b : Word} (hne : a ≠ b) (u : List Word) : u.countP (fun w => window w k 0 != a && window w k 0 != b) + u.countP (fun w => window w k 0 == b) + u.countP (fun w => window w k 0 == a) = u.length := by sorry
theorem one_step_mass {a b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b) : wins k 1 a b + load k b a = k + 1 := by sorry
theorem one_step_all {a b : Word} {k : Nat} (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b) : (wins k 1 a b : Int) - wins k 1 b a = (load k a b : Int) - load k b a := by sorry
theorem st_order {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) : st b = b := by sorry
theorem initial_mass {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) (a : Word) : wins k 0 a b = 1 := by sorry
theorem necessary {a b : Word} {k : Nat} (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b) (h : ∀ d, 0 < d → wins k d b a < wins k d a b) : load k b a < load k a b ∧ exceptional a b = false := by sorry
end Penney.FirstHit
end

section
namespace Penney.Opening
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem ordinary_budget : (7/10 + 19/110 + 86/1320 + 277/17160 + 2772/240240/(1-4/15) + 18/40320 : ℚ) = 62155/64064 ∧ (62155/64064 : ℚ) < 1 := by sorry
theorem ordinary_beats_M {a b c d x w₂ w₃ w₄ w₅ t e : K} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (p : 0 < a+b) (q : 0 < c+d) (hx : 0 < x) (ha' : a ≤ 1-2*x+e) (hbc : (1-b)+(1-c) ≤ x + 7*w₂ + 19*w₃ + 86*w₄ + 277*w₅ + t) (h₂ : 10*w₂ ≤ x) (h₃ : 110*w₃ ≤ x) (h₄ : 1320*w₄ ≤ x) (h₅ : 17160*w₅ ≤ x) (ht : 240240*11*t ≤ 2772*15*x) (he : 40320*e ≤ 18*x) : d/(c+d) < b/(a+b) := by sorry
theorem reversed_order {a b c d x w₂ w₃ l u : K} (p : 0 < a+b) (q : 0 < c+d) (h₂ : 0 ≤ w₂) (h₃ : 0 < w₃) (hp : 1-x-2*w₂-3*w₃ - b*c ≤ l) (hn : d*a - (1-x-4*w₂-9*w₃) ≤ u) (herr : 1000*(l+u) ≤ 803*w₃) : d/(c+d) < b/(a+b) := by sorry
theorem rotation_order {a b c d x w₃ l u : K} (p : 0 < a+b) (q : 0 < c+d) (hx : 10*x ≤ 1) (h₃ : 0 < w₃) (hp : (1-x)*(1-2*x) - b*c ≤ l) (hn : d*a - (1-x)*(1-2*x-w₃) ≤ u) (herr : 1000*(l+u) ≤ 803*w₃) : d/(c+d) < b/(a+b) := by sorry
theorem cost_numerator (x c w : K) : (2-3*x) - (1-x)*(2-x-c*w) = c*(1-x)*w - x^2 := by sorry
variable {α : Type*}
theorem two_minima (R P : α → K) (M E : α → Prop) (m e : α) (hM : M m) (hE : E e) (hMR : ∀ i, M i → R i = R m) (hMP : ∀ i, M i → P i = P m) (hER : ∀ i, E i → R i = R e) (hEP : ∀ i, E i → P i = P e) (hmax : ∀ i, R i ≤ P i) (hR : ¬ M e → R m < R e) (hP : ¬ E m → P e < P m) (same : ∀ i, (M i ∧ E i → (∀ j, M j ↔ E j))) (hOrd : ∀ i, ¬ M i → ¬ E i → P m < R i) (i : α) : ((∀ j, R i ≤ R j) ↔ M i) ∧ ((∀ j, P i ≤ P j) ↔ E i) := by sorry
end Penney.Opening
end

section
namespace Penney.Propagation
abbrev Word := List Nat
def below (r : Nat) : Word → Nat
  | [] => 0
  | x :: xs => (if x < r then 1 else 0) + below r xs
theorem below_mono (s : Word) {r t : Nat} (h : r ≤ t) : below r s ≤ below t s := by sorry
def bump (r x : Nat) : Nat := if r ≤ x then x + 1 else x
def window (s : Word) (r : Nat) : Word :=
  below r s :: s.map (fun x => below x s + if r ≤ x then 1 else 0)
def next (s : Word) (r : Nat) : Word :=
  r :: s.dropLast.map (bump r)
def Good (n : Nat) (s : Word) : Prop :=
  ∃ x y xs, s = x :: y :: xs ∧ x < n ∧ y < n ∧ x ≠ y
theorem good_next {n r : Nat} {s : Word} (hg : Good n s) (hr : r ≤ n) : Good (n + 1) (next s r) := by sorry
def allowed (a b s : Word) (r : Nat) : Bool :=
  decide (window s r ≠ a ∧ window s r ≠ b)
theorem extension (a b : Word) {n : Nat} {s : Word} (hg : Good n s) : ∃ r, r ≤ n ∧ allowed a b s r = true := by sorry
def paths (a b : Word) : Nat → Nat → Word → Nat
  | 0, _, _ => 1
  | t + 1, n, s =>
      (((List.range (n+1)).filter (allowed a b s)).map
        (fun r => paths a b t (n+1) (next s r))).sum
theorem paths_pos (a b : Word) (t : Nat) {n : Nat} {s : Word} (hg : Good n s) : 0 < paths a b t n s := by sorry
abbrev Vector := List (Word × Int)
def total (a b : Word) (t n : Nat) (v : Vector) : Int :=
  (v.map (fun p => p.2 * (paths a b t n p.1 : Int))).sum
theorem merge (a b : Word) (t n : Nat) (s : Word) (i j : Int) (v : Vector) : total a b t n ((s,i) :: (s,j) :: v) = total a b t n ((s,i+j) :: v) := by sorry
def step (a b : Word) (n : Nat) (v : Vector) : Vector :=
  v.flatMap (fun p => ((List.range (n+1)).filter (allowed a b p.1)).map
    (fun r => (next p.1 r, p.2)))
theorem transfer (a b : Word) (t n : Nat) (v : Vector) : total a b t (n+1) (step a b n v) = total a b (t+1) n v := by sorry
theorem growth (a b : Word) (t n : Nat) (v : Vector) (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2) : (v.map Prod.snd).sum ≤ total a b t n v := by sorry
theorem propagate (a b : Word) (n : Nat) (v : Vector) (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2) (hpos : 0 < (v.map Prod.snd).sum) : ∀ t : Nat, 0 < total a b t n v := by sorry
def layers (a b : Word) : Nat → Nat → Vector → Vector
  | 0, _, v => v
  | t + 1, n, v => layers a b t (n + 1) (step a b n v)
theorem layers_sum (a b : Word) (t n : Nat) (v : Vector) : ((layers a b t n v).map Prod.snd).sum = total a b t n v := by sorry
theorem all_later_layers (a b : Word) (n : Nat) (v : Vector) (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2) (hpos : 0 < (v.map Prod.snd).sum) (t : Nat) : 0 < ((layers a b t n v).map Prod.snd).sum := by sorry
end Penney.Propagation
end

section
namespace Penney.Survival
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem factorial_bound (k : ℕ) (hk : 5 ≤ k) : 24*k ≤ k.factorial := by sorry
theorem power_budget (t : K) (ht : 0 ≤ t) (n : ℕ) : (1+t)^n * (1-n*t) ≤ 1 := by sorry
theorem ratio_power {k : ℕ} (hk : 5 ≤ k) : (1+4/(k.factorial : K))^k ≤ 6/5 := by sorry
theorem prefix_ratios {k : ℕ} (hk : 5 ≤ k) (f : ℕ → K) (h0 : f 0 = 1) (hstep : ∀ j, f j - (2/(k.factorial : K))*f (j+1-k) ≤ f (j+1)) (n : ℕ) : 0 < f n ∧ ∀ i ≤ n, f i ≤ (1+4/(k.factorial : K))^(n-i)*f n := by sorry
end Penney.Survival
end

section
namespace Penney.Blocks
open Penney.Finite Penney.FirstHit
def expand (k : Nat) (r : Nat) := (orders k).map (fun w => prepend w r)
theorem undo (r : Nat) (w : Word) : (w.map (liftRank r)).map (fun x => if x < r then x else x-1) = w := by sorry
theorem all_orders (k : Nat) : (orders (k+1)).Perm ((List.range' 1 (k+1)).flatMap (expand k)) := by sorry
theorem lift_preserves_order (r : Nat) (t : Word) : st (t.map (liftRank r)) = st t := by sorry
def count (k d : Nat) (P Q : Word → Bool) : Nat :=
  (orders (k+d)).countP (fun w => P (w.take d) && Q (st (w.drop d)))
def extendTest (P : Word → Bool) (r : Nat) (t : Word) := P (prepend t r)
theorem count_step (k d : Nat) (P Q : Word → Bool) : count k (d+1) P Q = ((List.range' 1 (k+d+1)).map (fun r => count k d (extendTest P r) Q)).sum := by sorry
theorem mul_sum (l : List Nat) (f g : Nat → Nat) (a b : Nat) (h : ∀ x, f x * a = g x * b) : (l.map f).sum*a = (l.map g).sum*b := by sorry
theorem block_factor (k d : Nat) (P Q : Word → Bool) : count k d P Q * (orders k).length = count k d P (fun _ => true) * (orders k).countP Q := by sorry
theorem st_reverse (w : Word) : st w.reverse = (st w).reverse := by sorry
theorem reverse_orders (k : Nat) : (orders k).Perm ((orders k).map List.reverse) := by sorry
theorem suffix_uniform (k d : Nat) (Q : Word → Bool) : (orders (k+d)).countP (fun w => Q (st (w.drop d))) * (orders k).length = (orders (k+d)).length * (orders k).countP Q := by sorry
theorem prefix_uniform (d k : Nat) (P : Word → Bool) : (orders (k+d)).countP (fun w => P (st (w.take d))) * (orders d).length = (orders (k+d)).length * (orders d).countP P := by sorry
def joint (d k : Nat) (P Q : Word → Bool) : Nat :=
  count k d (fun u => P (st u)) Q
theorem independent (d k : Nat) (P Q : Word → Bool) : joint d k P Q * (orders k).length * (orders d).length = (orders (k+d)).length * (orders d).countP P * (orders k).countP Q := by sorry
theorem const_sum (l : List Nat) (z : Nat) : (l.map (fun _ => z)).sum = l.length * z := by sorry
theorem size_step (k : Nat) : (orders (k+1)).length = (k+1)*(orders k).length := by sorry
theorem st_of_map (w : Word) (f : Nat → Nat) (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) : st (w.map f) = st w := by sorry
theorem window_st (w : Word) (k i : Nat) : window (st w) k i = window w k i := by sorry
def hit (a b w : Word) := w == a || w == b
def safe (k : Nat) (a b w : Word) : Bool :=
  (List.range (w.length+1-k)).all fun i => !hit a b (window w k i)
theorem safe_iff {k : Nat} {a b w : Word} : safe k a b w = true ↔ ∀ i, i+k ≤ w.length → hit a b (window w k i) = false := by sorry
theorem safe_prefix {k n : Nat} {a b w : Word} (h : n ≤ w.length) : safe k a b (st (w.take n)) = true ↔ ∀ i, i+k ≤ n → hit a b (window w k i) = false := by sorry
theorem cover (l : List Word) (P Q R : Word → Bool) (h : ∀ x ∈ l, P x = true → Q x = true ∨ R x = true) : l.countP P ≤ l.countP Q + l.countP R := by sorry
theorem two_hits (k : Nat) (a b : Word) : (orders k).countP (hit a b) ≤ 2 := by sorry
def previous (k j : Nat) (a b : Word) :=
  (orders (j+1)).countP fun w => safe k a b (st (w.take j))
theorem survival_cover (k j d : Nat) (hk : 1 ≤ k) (hd : k+d = j+1) (a b : Word) : previous k j a b ≤ (orders (j+1)).countP (safe k a b) + joint d k (safe k a b) (hit a b) := by sorry
def prior (k d : Nat) (a b w : Word) :=
  (List.range d).all fun i => window w k i != a && window w k i != b
theorem prior_iff {k d : Nat} {a b w : Word} : prior k d a b w = true ↔ ∀ i < d, hit a b (window w k i) = false := by sorry
theorem split_count (l : List Word) (P : Word → Bool) (g : Word → Word) {a b : Word} (hne : a ≠ b) : l.countP P = l.countP (fun w => P w && !hit a b (g w)) + l.countP (fun w => P w && g w == b) + l.countP (fun w => P w && g w == a) := by sorry
theorem account (k j d : Nat) (hd : k+d = j+1) {a b : Word} (hne : a ≠ b) : previous k j a b = (orders (k+d)).countP (safe k a b) + wins k d a b + wins k d b a := by sorry
theorem exact_two {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (orders k).countP (hit a b) = 2 := by sorry
theorem separated_count (l : List Word) (P Q R : Word → Bool) (h : ∀ w ∈ l, P w = true → Q w = true ∧ R w = false) : l.countP P + l.countP (fun w => Q w && R w) ≤ l.countP Q := by sorry
theorem separated (k d : Nat) (a b : Word) : (orders (k+d)).countP (safe k a b) + joint d k (safe k a b) (hit a b) ≤ (orders (k+d)).countP (fun w => safe k a b (st (w.take d))) := by sorry
end Penney.Blocks
end

section
namespace Penney.TimeLaw
open Penney.Finite Penney.Blocks
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem cardinality (n : ℕ) : (orders n).length = n.factorial := by sorry
def prob (n : ℕ) (p : Word → Bool) : K :=
  ((orders n).countP p : K) / (n.factorial : K)
def f (k : ℕ) (a b : Word) (n : ℕ) : K := prob n (safe k a b)
theorem fac (n : ℕ) : 0 < (n.factorial : K) := by sorry
theorem cross {a b c d : K} (hb : 0 < b) (hd : 0 < d) : a / b = c / d ↔ a * d = c * b := by sorry
theorem normalized_previous (k j : ℕ) (a b : Word) : (previous k j a b : K) / ((j+1).factorial : K) = f k a b j := by sorry
theorem normalized_joint (d k : ℕ) (P Q : Word → Bool) : (joint d k P Q : K) / ((k+d).factorial : K) = prob d P * prob k Q := by sorry
theorem early (k n : ℕ) (a b : Word) (hn : n < k) : f (K := K) k a b n = 1 := by sorry
theorem step (k : ℕ) (a b : Word) (hk : 1 ≤ k) (j : ℕ) : f k a b j - (2/(k.factorial : K))*f k a b (j+1-k) ≤ f k a b (j+1) := by sorry
theorem survival (k : ℕ) (a b : Word) (hk : 5 ≤ k) (n : ℕ) : 0 < f (K := K) k a b n ∧ ∀ i ≤ n, f k a b i ≤ (1+4/(k.factorial : K))^(n-i)*f k a b n := by sorry
def mass (k : ℕ) (a b : Word) (d : ℕ) : K :=
  (wins k d a b : K) / ((k+d).factorial : K)
theorem first_loss (k d : ℕ) (hk : 1 ≤ k) {a b : Word} (hne : a ≠ b) : f (K := K) k a b (k-1+d) - f k a b (k+d) = mass k a b d + mass k b a d := by sorry
theorem normalized_prefix (k d : ℕ) (P : Word → Bool) : (((orders (k+d)).countP fun w => P (st (w.take d))) : K) / ((k+d).factorial : K) = prob d P := by sorry
theorem block_loss {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (d : ℕ) : f k a b d * (2 / (k.factorial : K)) ≤ f k a b d - f k a b (k+d) := by sorry
end Penney.TimeLaw
end

section
namespace Penney.Totals
open Penney.Finite Penney.TimeLaw
noncomputable def total (k : ℕ) (a b : Word) : ℝ := ∑' d, mass k a b d
noncomputable def duration (k : ℕ) (a b : Word) : ℝ := ∑' j, f k a b j
noncomputable def weight (k : ℕ) (a b : Word) : ℝ := (k.factorial : ℝ) / duration k a b * total k a b
theorem f_nonneg (k : ℕ) (a b : Word) (n : ℕ) : 0 ≤ f (K := ℝ) k a b n := by sorry
theorem mass_nonneg (k : ℕ) (a b : Word) (n : ℕ) : 0 ≤ mass (K := ℝ) k a b n := by sorry
theorem symmetric (k : ℕ) (a b : Word) : f (K := ℝ) k b a = f k a b := by sorry
theorem finite_duration {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : Summable (f (K := ℝ) k a b) := by sorry
theorem delay {u : ℕ → ℝ} (hu : Summable u) (j : ℕ) : Summable (fun d => u (j+d)) := by sorry
theorem finite_mass {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : Summable (mass (K := ℝ) k a b) := by sorry
theorem exhaustive {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : total k a b + total k b a = 1 := by sorry
theorem total_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : 0 < total k a b := by sorry
theorem duration_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : 0 < duration k a b := by sorry
theorem weight_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : 0 < weight k a b := by sorry
theorem normalized {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : total k a b = weight k a b / (weight k b a + weight k a b) := by sorry
theorem compare_games {k : ℕ} {a b c d : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hab : a ≠ b) (hc : c ∈ orders k) (hd : d ∈ orders k) (hcd : c ≠ d) : total k c d < total k a b ↔ 0 < weight k a b * weight k d c - weight k c d * weight k b a := by sorry
theorem load_to_total {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hload : load k b a < load k a b) (hlate : ∀ d, 2 ≤ d → wins k d b a ≤ wins k d a b) : 1 / 2 < total k a b := by sorry
end Penney.Totals
end

section
namespace Penney.Shift
open Penney.FirstHit Penney.Blocks Penney.Finite
def collapse (l r : Nat) := if r ≤ l then r else r-1
theorem insert_delete (l r x : Nat) : liftRank (liftRank r l) (liftRank (collapse l r) x) = liftRank r (liftRank l x) := by sorry
theorem insert_first (l r : Nat) : liftRank (liftRank r l) (collapse l r) = r := by sorry
theorem multiplicities {l k : Nat} (hl : l ∈ List.range' 1 k) : ((List.range' 1 (k+1)).map (collapse l)).Perm (l :: List.range' 1 k) := by sorry
theorem rotate_last {t : Word} {l k : Nat} (hp : (t ++ [l]).Perm (List.range' 1 k)) : (l :: t).Perm (List.range' 1 k) := by sorry
theorem prefix_step {t : Word} {l k r : Nat} (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) (hr : r ∈ List.range' 1 (k+1+1)) : window (prepend (t ++ [l]) r) (k+1) 0 = prepend (st t) (collapse l r) := by sorry
theorem table {t : Word} {l k : Nat} (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) : ((ending (k+1) 1 (t ++ [l])).map (fun w => window w (k+1) 0)).Perm ((l :: List.range' 1 (k+1)).map (prepend (st t))) := by sorry
theorem base_nodup (t : Word) (k : Nat) : ((List.range' 1 k).map (prepend (st t))).Nodup := by sorry
theorem overlap_formula {t : Word} {l k : Nat} (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) (b : Word) : overlap (k+1) b (t ++ [l]) = (if b ∈ (List.range' 1 (k+1)).map (prepend (st t)) then 1 else 0) + (if b = l :: t then 1 else 0) := by sorry
def reply (a : Word) (r : Nat) := prepend (st a.dropLast) r
theorem decompose {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) : ∃ t l, a = t ++ [l] := by sorry
theorem rotate_eq (t : Word) (l : Nat) : rotate (t ++ [l]) = l :: t := by sorry
theorem rotation_reply {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) : rotate a ∈ orders k ∧ ∃ l ∈ List.range' 1 k, a.getLast? = some l ∧ reply a l = rotate a := by sorry
theorem count_all {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) : overlap k b a = (if b ∈ (List.range' 1 k).map (reply a) then 1 else 0) + (if b = rotate a then 1 else 0) := by sorry
theorem positive_iff {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) : 0 < overlap k b a ↔ ∃ r ∈ List.range' 1 k, reply a r = b := by sorry
theorem double_iff {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) : overlap k b a = 2 ↔ b = rotate a := by sorry
theorem not_rotation {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 2 ≤ k) : a ≠ rotate a := by sorry
theorem single_bound {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) {b : Word} (h : b ≠ rotate a) : overlap k b a ≤ 1 := by sorry
theorem val_at {w : Word} {i : Nat} (hi : i < w.length) : w[i]! = w[i] := by sorry
theorem compatible {a b : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (h : 0 < overlap k b a) {i j : Nat} (hi : i+1 < k) (hj : j+1 < k) : b[i+1]! < b[j+1]! ↔ a[i]! < a[j]! := by sorry
theorem adjacent {a : Word} {k : Nat} (ha : a ∈ orders k) (h : 0 < overlap k a a) (i : Nat) (hi : i+1 < k) : a[i]! < a[i+1]! ↔ a[0]! < a[1]! := by sorry
theorem monotone {a : Word} {k : Nat} (ha : a ∈ orders k) (h : 0 < overlap k a a) (i j : Nat) (hij : i < j) (hj : j < k) : a[i]! < a[j]! ↔ a[0]! < a[1]! := by sorry
theorem split_last {a : Word} (h : 1 ≤ a.length) : ∃ t l, a = t ++ [l] := by sorry
theorem double_rotation {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) : a ≠ rotate (rotate a) := by sorry
theorem exclusive {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) (h : 0 < overlap k (rotate a) (rotate a)) : overlap k a (rotate a) = 0 := by sorry
theorem rotation_advantage {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) : load k (rotate a) a < load k a (rotate a) := by sorry
theorem reply_valid {a : Word} {k r : Nat} (ha : a ∈ orders k) (hr : r ∈ List.range' 1 k) : reply a r ∈ orders k := by sorry
theorem one_or_two {a b : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (hb : 0 < overlap k b a) : overlap k b a = if b.head? = a.getLast? then 2 else 1 := by sorry
theorem rotation_first {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) : wins k 1 (rotate a) a < wins k 1 a (rotate a) ∧ exceptional a (rotate a) = false := by sorry
end Penney.Shift
end

section
namespace Penney.Complement
open Penney.Finite Penney.FirstHit
def flip (n : Nat) (w : Word) := w.map (fun x => n+1-x)
theorem involution {n : Nat} {w : Word} (hw : w ∈ orders n) : flip n (flip n w) = w := by sorry
theorem valid {n : Nat} {w : Word} (hw : w ∈ orders n) : flip n w ∈ orders n := by sorry
theorem sides (w : Word) (x : Nat) : w.countP (fun y => y < x) + w.countP (fun y => x < y) + w.countP (fun y => y == x) = w.length := by sorry
theorem standardize {n : Nat} {w : Word} (hw : w.Nodup) (hb : ∀ z ∈ w, z ≤ n) : st (flip n w) = flip w.length (st w) := by sorry
theorem window_flip {n k i : Nat} {w : Word} (hw : w ∈ orders n) (hi : i+k ≤ n) : window (flip n w) k i = flip k (window w k i) := by sorry
theorem to_winner {k d : Nat} {w a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hw : w ∈ winnerOrders k d a b) : flip (k+d) w ∈ winnerOrders k d (flip k a) (flip k b) := by sorry
theorem winner_table {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (d : Nat) : ((winnerOrders k d a b).map (flip (k+d))).Perm (winnerOrders k d (flip k a) (flip k b)) := by sorry
theorem wins_at_every_time {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (d : Nat) : wins k d (flip k a) (flip k b) = wins k d a b := by sorry
end Penney.Complement
end

section
namespace Penney.Duration
open Penney.Finite Penney.TimeLaw Penney.Totals Penney.Complement
noncomputable def stop (k : ℕ) (a b : Word) (d : ℕ) : ℝ :=
  mass k a b d + mass k b a d
noncomputable def tail (k : ℕ) (a b : Word) (j d : ℕ) : ℝ :=
  if j < k+d then stop k a b d else 0
theorem nonnegative (k : ℕ) (a b : Word) (j d : ℕ) : 0 ≤ tail k a b j d := by sorry
theorem tail_finite {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) : Summable (tail k a b j) := by sorry
theorem tail_identity {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) : f k a b j = ∑' d, tail k a b j d := by sorry
theorem column (k : ℕ) (a b : Word) (d : ℕ) : (∑' j, tail k a b j d) = ((k+d : ℕ) : ℝ) * stop k a b d := by sorry
theorem first_moment {k : ℕ} {a b : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : Summable (fun d => ((k+d : ℕ) : ℝ) * stop k a b d) ∧ duration k a b = ∑' d, ((k+d : ℕ) : ℝ) * stop k a b d := by sorry
theorem total_flip {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) : total k (flip k a) (flip k b) = total k a b := by sorry
end Penney.Duration
end

section
namespace Penney.IID
open MeasureTheory Filter Set
noncomputable def sample (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => μ)
def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | StrictMono (x ∘ σ)}
theorem no_tie (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {n : ℕ} {i j : Fin (n+1)} (hij : i ≠ j) : ∀ᵐ x ∂sample μ (n+1), x i ≠ x j := by sorry
theorem no_ties (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) (n : ℕ) : ∀ᵐ x ∂sample μ n, Function.Injective x := by sorry
theorem measurable {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet (chamber σ) := by sorry
theorem unique {n : ℕ} {x : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (hs : x ∈ chamber σ) (ht : x ∈ chamber τ) : σ = τ := by sorry
theorem exchangeable (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) : sample μ n (chamber σ) = sample μ n (chamber (Equiv.refl _)) := by sorry
theorem uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {n : ℕ} (σ : Equiv.Perm (Fin n)) : (sample μ n (chamber σ)).toReal = 1 / (n.factorial : ℝ) := by sorry
end Penney.IID
end

section
namespace Penney.RankLaw
open MeasureTheory Filter Set Penney.IID Penney.Finite Penney.FirstHit Penney.TimeLaw
def ranks {n : ℕ} (σ : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (σ.symm i).val + 1
theorem ranks_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : ranks σ ∈ orders n := by sorry
theorem ranks_injective (n : ℕ) : Function.Injective (@ranks n) := by sorry
theorem rank_image (n : ℕ) : Finset.univ.image (@ranks n) = (orders n).toFinset := by sorry
theorem selected (n : ℕ) (p : Word → Bool) : Fintype.card {σ : Equiv.Perm (Fin n) // p (ranks σ) = true} = (orders n).countP p := by sorry
noncomputable def order {n : ℕ} (x : Fin n → ℝ) : Word := ranks (Tuple.sort x)
theorem sorted {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) : x ∈ chamber (Tuple.sort x) := by sorry
theorem actual_comparison {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i j : Fin n) : (order x)[i.val]! < (order x)[j.val]! ↔ x i < x j := by sorry
theorem probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) (n : ℕ) (p : Word → Bool) : (sample μ n {x | p (order x) = true}).toReal = prob n p := by sorry
theorem winner_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) (k d : ℕ) (a b : Word) : (sample μ (k+d) {x | order x ∈ winnerOrders k d a b}).toReal = mass k a b d := by sorry
end Penney.RankLaw
end

section
namespace Penney.Race
open MeasureTheory Filter Set Penney.IID Penney.RankLaw Penney.Finite Penney.TimeLaw
def segment (x : ℕ → ℝ) (n : ℕ) (j : Fin n) := x j.val
noncomputable def pattern (x : ℕ → ℝ) (k i : ℕ) : Word :=
  (List.finRange k).map fun j =>
    (List.finRange k).countP (fun t => x (i+t.val) < x (i+j.val)) + 1
def first (x : ℕ → ℝ) (k : ℕ) (a b : Word) (d : ℕ) : Prop :=
  pattern x k d = b ∧ ∀ i < d, pattern x k i ≠ a ∧ pattern x k i ≠ b
theorem raw_window {x : ℕ → ℝ} {n : ℕ} (hx : Function.Injective (segment x n)) {k i : ℕ} (hi : i+k ≤ n) : window (order (segment x n)) k i = pattern x k i := by sorry
theorem first_iff {x : ℕ → ℝ} {k d : ℕ} (hx : Function.Injective (segment x (k+d))) (a b : Word) : order (segment x (k+d)) ∈ winnerOrders k d a b ↔ first x k a b d := by sorry
def winning (k d : ℕ) (a b : Word) : Set (Fin (k+d) → ℝ) :=
  {x | Function.Injective x ∧ order x ∈ winnerOrders k d a b}
theorem win_measurable (k d : ℕ) (a b : Word) : MeasurableSet (winning k d a b) := by sorry
variable {Ω : Type*} [MeasurableSpace Ω]
def iid (P : Measure Ω) (μ : Measure ℝ) (X : Ω → ℕ → ℝ) :=
  ∀ n, MeasurePreserving (fun ω => segment (X ω) n) P (sample μ n)
def at_offset (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) (d : ℕ) : Set Ω :=
  (fun ω => segment (X ω) (k+d)) ⁻¹' winning k d a b
theorem distinct_times (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) : Pairwise (Function.onFun Disjoint (at_offset X k a b)) := by sorry
theorem at_mass {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) (d : ℕ) : (P (at_offset X k a b d)).toReal = mass k a b d := by sorry
theorem offset_ae {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) (d : ℕ) : at_offset X k a b d =ᵐ[P] {ω | first (X ω) k a b d} := by sorry
theorem win_probability {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) : (P {ω | ∃ d, first (X ω) k a b d}).toReal = Totals.total k a b := by sorry
theorem process_injective {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) : ∀ᵐ ω ∂P, Function.Injective (X ω) := by sorry
theorem process_mass {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) (d : ℕ) : (P {ω | first (X ω) k a b d}).toReal = mass k a b d := by sorry
theorem incompatible {x : ℕ → ℝ} {a b : Word} (hne : a ≠ b) {k d e : ℕ} (hd : first x k a b d) (he : first x k b a e) : False := by sorry
theorem terminates {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) {k : ℕ} (hk : 1 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : ∀ᵐ ω ∂P, (∃ d, first (X ω) k a b d) ∨ (∃ d, first (X ω) k b a d) := by sorry
noncomputable def p (P : Measure Ω) (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) : ℝ :=
  (P {ω | ∃ d, first (X ω) k a b d}).toReal
noncomputable def advantage (P : Measure Ω) (X : Ω → ℕ → ℝ)
    (k : ℕ) (a b : Word) (d : ℕ) : ℝ :=
  (P {ω | first (X ω) k a b d}).toReal - (P {ω | first (X ω) k b a d}).toReal
theorem strict_iff {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) (d : ℕ) : 0 < advantage P X k a b d ↔ wins k d b a < wins k d a b := by sorry
theorem necessary {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (h : ∀ d, 0 < d → 0 < advantage P X k a b d) : load k b a < load k a b ∧ exceptional a b = false := by sorry
theorem tie_at_six {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) {a b : Word} (he : exceptional a b = true) : advantage P X 4 a b 2 = 0 := by sorry
theorem first_rotation {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) {k : ℕ} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : 0 < advantage P X k a (rotate a) 1 := by sorry
theorem compare_replies {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) {k : ℕ} {a b c : Word} (hk : 1 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hc : c ∈ orders k) (hab : a ≠ b) (hac : a ≠ c) : p P X k a c < p P X k a b ↔ 0 < Totals.weight k a b * Totals.weight k c a - Totals.weight k a c * Totals.weight k b a := by sorry
end Penney.Race
end

section
namespace Penney.Overlap
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Shift
def rows (k d : ℕ) (u v : Word) : Finset Word :=
  (orders (k+d)).toFinset.filter fun w => window w k 0 = u ∧ window w k d = v
def N (k d : ℕ) (u v : Word) := (rows k d u v).card
def L (d : ℕ) (w : Word) := w.take d
def M (k d : ℕ) (w : Word) := (w.drop d).take (k-d)
def R (k : ℕ) (w : Word) := w.drop k
theorem join_words {k d : ℕ} (hd : d ≤ k) (w : Word) : L d w ++ M k d w ++ R k w = w := by sorry
theorem parts {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) : (L d w).length = d ∧ (M k d w).length = k-d ∧ (R k w).length = d ∧ (L d w ++ M k d w ++ R k w).Perm (List.range' 1 (k+d)) ∧ st (L d w ++ M k d w) = u ∧ st (M k d w ++ R k w) = v := by sorry
theorem std_at {w : Word} {i : ℕ} (hi : i < w.length) : (st w)[i]! = w.countP (fun t => t < w[i]) + 1 := by sorry
theorem glue {l m r : Word} {n i : ℕ} (h : (l ++ m ++ r).Perm (List.range' 1 n)) (hi : i < m.length) : m[i]! + (st m)[i]! = (st (l ++ m))[l.length+i]! + (st (m ++ r))[i]! := by sorry
theorem shared {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) : st (M k d w) = window u (k-d) d ∧ window u (k-d) d = window v (k-d) 0 := by sorry
theorem common_rank {k d i : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) (hi : i < k-d) : (M k d w)[i]! + (window u (k-d) d)[i]! = u[d+i]! + v[i]! := by sorry
theorem fixed_middle {k d : ℕ} {u v w z : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) : M k d w = M k d z := by sorry
theorem recover {s t : Word} (hp : s.Perm t) (hs : st s = st t) : s = t := by sorry
theorem exposed {k d : ℕ} {u v w z : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) : (L d w ++ R k w).Perm (L d z ++ R k z) := by sorry
theorem distinct {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) : (L d w ++ R k w).Nodup := by sorry
theorem same_set {l r : Word} (hl : l.Nodup) (hr : r.Nodup) (he : l.toFinset = r.toFinset) : l.Perm r := by sorry
theorem determined {k d : ℕ} {u v w z : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) (hc : (L d w).toFinset = (L d z).toFinset ∨ (R k w).toFinset = (R k z).toFinset) : w = z := by sorry
theorem coincident {k d : ℕ} {u v w z : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) (hc : (L d w).toFinset = (R k z).toFinset) : ∀ i < k-d, u[d+i]! = v[i]! := by sorry
theorem choices {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) : ∃ B : Finset (Finset Nat), B.card = (2*d).choose d ∧ ∀ z ∈ rows k d u v, (L d z).toFinset ∈ B ∧ (R k z).toFinset ∈ B := by sorry
theorem central {k d : ℕ} (hd : d ≤ k) (u v : Word) : N k d u v ≤ (2*d).choose d := by sorry
theorem half {k d : ℕ} {u v : Word} (hd : d ≤ k) (hdiff : ∃ i < k-d, u[d+i]! ≠ v[i]!) : 2 * N k d u v ≤ (2*d).choose d := by sorry
theorem different_sets {k d : ℕ} {u v : Word} (hd : d ≤ k) (hu : u ∈ orders k) (hv : v ∈ orders k) (hne : (u.take d).toFinset ≠ (v.drop (k-d)).toFinset) : 2 * N k d u v ≤ (2*d).choose d := by sorry
theorem self_half {k d : ℕ} {u : Word} (hu : u ∈ orders k) (hd : 1 ≤ d) (hk : d < k) : 2 * N k d u u ≤ (2*d).choose d := by sorry
theorem rotation_half {k d : ℕ} {u : Word} (hu : u ∈ orders k) (hd : 1 ≤ d) (hk : d+1 < k) : 2 * N k d u (rotate u) ≤ (2*d).choose d := by sorry
theorem incompatible {k d : ℕ} {u v : Word} (hd : d ≤ k) (hne : window u (k-d) d ≠ window v (k-d) 0) : N k d u v = 0 := by sorry
theorem one_step_overlap (k : ℕ) (u v : Word) : N k 1 u v = overlap k u v := by sorry
theorem load_bound {k d : ℕ} {u : Word} (hu : u ∈ orders k) (v : Word) (hd : 1 ≤ d) (hk : d < k) : 2 * (N k d u u + N k d v u) ≤ 3 * (2*d).choose d := by sorry
theorem rotation_bound {k d : ℕ} {a : Word} (ha : a ∈ orders k) (hd : 1 ≤ d) (hk : d+1 < k) : N k d (rotate a) (rotate a) + N k d a (rotate a) ≤ (2*d).choose d := by sorry
end Penney.Overlap
end

section
namespace Penney.Short
open Penney.Finite Penney.Shift Penney.Overlap
def up (w : Word) (i : ℕ) := w[i]! < w[i+1]!
theorem window_up {w : Word} {i m d : ℕ} (h : d+m ≤ w.length) (hi : i+1 < m) : up (window w m d) i ↔ up w (d+i) := by sorry
theorem trail {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (h : 0 < N k d a b) (i : ℕ) (hi : i+1 < k-d) : up a (d+i) ↔ up b i := by sorry
theorem same_direction {k : ℕ} {w : Word} (hw : w ∈ orders k) (sig : Prop) (h : ∀ i, i+1 < k → (up w i ↔ sig)) : w.Pairwise (fun x y => x < y ↔ sig) := by sorry
theorem equal_orders {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (sig : Prop) (h : ∀ i, i+1 < k → (up a i ↔ sig)) (g : ∀ i, i+1 < k → (up b i ↔ sig)) : a = b := by sorry
theorem exclude {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hload : load k b a < load k a b) : N k d a b = 0 ∨ N k d b b = 0 := by sorry
theorem short_rotation {k d : ℕ} {a : Word} (ha : a ∈ orders k) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) : 2 * (N k d a (rotate a) + N k d (rotate a) (rotate a)) ≤ (2*d).choose d := by sorry
theorem short_load {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hload : load k b a < load k a b) : N k d a b + N k d b b ≤ (2*d).choose d := by sorry
theorem lemma_five {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hd : 1 ≤ d) : (load k b a < load k a b → 2*d+1 ≤ k → N k d a b = 0 ∨ N k d b b = 0) ∧ (d < k-1 → N k d a (rotate a) + N k d (rotate a) (rotate a) ≤ (2*d).choose d) ∧ (2*d+1 ≤ k → 2 * (N k d a (rotate a) + N k d (rotate a) (rotate a)) ≤ (2*d).choose d) := by sorry
end Penney.Short
end

section
namespace Penney.Loss
open Penney.Finite Penney.Blocks Penney.TimeLaw Penney.Overlap
def pair (l n : ℕ) (P Q : Word → Bool) : Finset Word :=
  ((orders (n+l)).filter (fun w => P (st (w.take l)) && Q (st (w.drop l)))).toFinset
def pairTest (k s : ℕ) (a b w : Word) :=
  hit a b (window w k 0) && window w k s == b
def q (k s : ℕ) (a b : Word) := N k s a b + N k s b b
def proxy (k d s : ℕ) (a b : Word) :=
  if s ≤ d then pair (d-s) (k+s) (safe k a b) (pairTest k s a b) else ∅
def base (k d : ℕ) (a b : Word) := pair d k (safe k a b) (fun w => w == b)
def relaxed (k j : ℕ) (a b : Word) :=
  pair (j+1) k (fun w => safe k a b (st (w.take j))) (fun w => w == b)
theorem pair_mem {l n : ℕ} {P Q : Word → Bool} {w : Word} : w ∈ pair l n P Q ↔ w ∈ orders (n+l) ∧ P (st (w.take l)) = true ∧ Q (st (w.drop l)) = true := by sorry
theorem pair_prob (l n : ℕ) (P Q : Word → Bool) : ((pair l n P Q).card : ℝ) / ((n+l).factorial : ℝ) = prob l P * prob n Q := by sorry
theorem single {k : ℕ} {b : Word} (hb : b ∈ orders k) : prob (K := ℝ) k (fun w => w == b) = 1 / (k.factorial : ℝ) := by sorry
theorem pair_test_prob (k s : ℕ) {a b : Word} (hne : a ≠ b) : prob (K := ℝ) (k+s) (pairTest k s a b) = (q k s a b : ℝ) / ((k+s).factorial : ℝ) := by sorry
theorem end_window {k d : ℕ} {w : Word} (hw : w ∈ orders (k+d)) : st (w.drop d) = window w k d := by sorry
theorem proxy_mem {k d s : ℕ} {a b w : Word} (hs : s ≤ d) : w ∈ proxy k d s a b ↔ w ∈ orders (k+d) ∧ (∀ i, i+k ≤ d-s → hit a b (window w k i) = false) ∧ hit a b (window w k (d-s)) = true ∧ window w k d = b := by sorry
theorem base_mem {k d : ℕ} {a b w : Word} : w ∈ base k d a b ↔ w ∈ orders (k+d) ∧ (∀ i, i+k ≤ d → hit a b (window w k i) = false) ∧ window w k d = b := by sorry
theorem relaxed_mem {k j : ℕ} {a b w : Word} : w ∈ relaxed k j a b ↔ w ∈ orders (k+(j+1)) ∧ (∀ i, i+k ≤ j → hit a b (window w k i) = false) ∧ window w k (j+1) = b := by sorry
theorem upper_count (k j : ℕ) (a b : Word) : wins k (j+1) a b + (proxy k (j+1) 1 a b).card ≤ (relaxed k j a b).card := by sorry
theorem lower_count (k d : ℕ) (a b : Word) : (base k d a b).card ≤ wins k d a b + ∑ s ∈ Finset.Ico 1 k, (proxy k d s a b).card := by sorry
noncomputable def term (k d s : ℕ) (a b : Word) : ℝ :=
  f k a b (d-s) * ((q k s a b : ℝ) / ((k+s).factorial : ℝ))
theorem proxy_prob {k d s : ℕ} {a b : Word} (hne : a ≠ b) (hs : s ≤ d) : ((proxy k d s a b).card : ℝ) / ((k+d).factorial : ℝ) = term k d s a b := by sorry
theorem upper (k j : ℕ) {a b : Word} (hb : b ∈ orders k) (hne : a ≠ b) : mass k a b (j+1) + term k (j+1) 1 a b ≤ f k a b j / (k.factorial : ℝ) := by sorry
theorem lower (k d : ℕ) {a b : Word} (hb : b ∈ orders k) (hne : a ≠ b) : f k a b d / (k.factorial : ℝ) ≤ mass k a b d + ∑ s ∈ Finset.Ico 1 k, term k d s a b := by sorry
end Penney.Loss
end

section
namespace Penney.Point
open Penney.Finite Penney.TimeLaw Penney.Overlap Penney.Loss
noncomputable def ratio (k : ℕ) : ℝ := 1 + 4 / (k.factorial : ℝ)
noncomputable def charge (k : ℕ) (a b : Word) (s : ℕ) : ℝ :=
  (q k s a b : ℝ) * ((k+1).factorial : ℝ) / ((k+s).factorial : ℝ) * ratio k ^ (s-1)
noncomputable def penalty (k : ℕ) (a b : Word) : ℝ :=
  2 * ((k : ℝ)+1) / (k.factorial : ℝ) * ratio k ^ (k-1) +
    ∑ s ∈ Finset.Ico 2 k, charge k a b s
theorem first_sum {l k : ℕ} (f : ℕ → ℝ) (hl : l < k) : ∑ s ∈ Finset.Ico l k, f s = f l + ∑ s ∈ Finset.Ico (l+1) k, f s := by sorry
theorem past {k : ℕ} (hk : 5 ≤ k) (a b : Word) (j s : ℕ) (hs : 1 ≤ s) : f (K := ℝ) k a b (j+1-s) ≤ ratio k ^ (s-1) * f k a b j := by sorry
theorem term_le {k : ℕ} (hk : 5 ≤ k) (a b : Word) (j s : ℕ) (hs : 1 ≤ s) : ((k+1).factorial : ℝ) * term k (j+1) s a b ≤ f k a b j * charge k a b s := by sorry
theorem at_one (k j : ℕ) (a b : Word) : ((k+1).factorial : ℝ) * term k (j+1) 1 a b = f k a b j * (load k b a : ℝ) := by sorry
theorem rescale (k : ℕ) (y : ℝ) : ((k+1).factorial : ℝ) * (y / (k.factorial : ℝ)) = ((k : ℝ)+1)*y := by sorry
theorem point {k : ℕ} (hk : 5 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) : (load k a b : ℝ) - load k b a - penalty k a b ≤ ((k+1).factorial : ℝ) * (mass k a b (j+1) - mass k b a (j+1)) / f k a b j := by sorry
theorem process_point {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : Race.iid P μ X) {k : ℕ} (hk : 5 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) : (load k a b : ℝ) - load k b a - penalty k a b ≤ ((k+1).factorial : ℝ) * Race.advantage P X k a b (j+1) / f k a b j := by sorry
end Penney.Point
end

section
namespace Penney.Tail
open Penney.Finite Penney.TimeLaw Penney.Overlap Penney.Loss Penney.Point
theorem budgets {k : ℕ} (hk : 8 ≤ k) : 5760 * (k-1) ≤ k.factorial ∧ 4480 * (k+1) ≤ k.factorial := by sorry
theorem growth {k : ℕ} (hk : 8 ≤ k) {s : ℕ} (hs : s ≤ k) : ratio k ^ (s-1) ≤ 40320 / 40292 := by sorry
theorem loss_bound {k : ℕ} (hk : 8 ≤ k) : 2 * ((k : ℝ)+1) / (k.factorial : ℝ) ≤ 18/40320 := by sorry
theorem consecutive (k : ℕ) (hk : 8 ≤ k) : 10 * (k+1).factorial ≤ (k+2).factorial ∧ 110 * (k+1).factorial ≤ (k+3).factorial ∧ 1320 * (k+1).factorial ≤ (k+4).factorial := by sorry
theorem binom_succ (d : ℕ) : (2*(d+1)).choose (d+1) ≤ 4 * (2*d).choose d := by sorry
noncomputable def W (k s : ℕ) : ℝ :=
  (3/2) * ((2*s).choose s : ℝ) * ((k+1).factorial : ℝ) / ((k+s).factorial : ℝ)
theorem W_nonneg (k s : ℕ) : 0 ≤ W k s := by sorry
theorem shrink {k s : ℕ} (hk : 8 ≤ k) (hs : 4 ≤ s) : W k (s+1) ≤ (4/13) * W k s := by sorry
theorem four {k : ℕ} (hk : 8 ≤ k) : W k 4 ≤ 105/1320 := by sorry
theorem geometric {k n : ℕ} (hk : 8 ≤ k) (hn : 4 ≤ n) : (∑ s ∈ Finset.Ico 4 n, W k s) + 13/9 * W k n ≤ 13/9 * W k 4 := by sorry
theorem small_shift {k s m t : ℕ} {a b : Word} (hk : 8 ≤ k) (hs : s ≤ k) (hq : q k s a b ≤ m) (ht : 0 < t) (hf : t * (k+1).factorial ≤ (k+s).factorial) : charge k a b s ≤ ((m : ℝ)/t) * (40320/40292) := by sorry
theorem remainder {k : ℕ} {a b : Word} (hk : 8 ≤ k) (hb : b ∈ orders k) : ∑ s ∈ Finset.Ico 4 k, charge k a b s ≤ (13/9 * (105/1320)) * (40320/40292) := by sorry
theorem penalty_lt {k : ℕ} {a b : Word} (hk : 8 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) : penalty k a b < 1 := by sorry
theorem all_offsets {k : ℕ} {a b : Word} (hk : 8 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by sorry
end Penney.Tail
end

section
namespace Penney.LargeTime
open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Tail Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 8 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by sorry
theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 8 ≤ k) {a : Word} (ha : a ∈ orders k) : ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d := by sorry
theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 8 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (load k b a < load k a b → 1/2 < p P X k a b) ∧ (load k a b < load k b a → p P X k a b < 1/2) := by sorry
end Penney.LargeTime
end

section
namespace Penney.Step
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Complement
def rise (k : Nat) (a b : Word) : Prop :=
  ∀ i, i+1 < k → b[i+1]! = a[i]! + 1
theorem len {k : Nat} {a : Word} (ha : a ∈ orders k) : a.length = k := by sorry
theorem rank {k i : Nat} {a : Word} (ha : a ∈ orders k) (hi : i < k) : 1 ≤ a[i]! ∧ a[i]! ≤ k := by sorry
theorem apart {k i j : Nat} {a : Word} (ha : a ∈ orders k) (h : i < j) (hj : j < k) : a[i]! ≠ a[j]! := by sorry
theorem at_flip {k i : Nat} {a : Word} (ha : a ∈ orders k) (hi : i < k) : (flip k a)[i]! = k+1-a[i]! := by sorry
theorem down {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) : rise k (flip k a) (flip k b) ↔ ∀ i, i+1 < k → a[i]! = b[i+1]! + 1 := by sorry
theorem rot_at {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 1 ≤ k) : (rotate a)[0]! = a[k-1]! ∧ ∀ i, i+1 < k → (rotate a)[i+1]! = a[i]! := by sorry
theorem shift_up (t : Word) : st (t.map Nat.succ) = st t := by sorry
theorem overlap_of_st {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 1 ≤ k) (he : st b.tail = st a.dropLast) : 0 < overlap k b a := by sorry
theorem fixed_free {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 1 ≤ k) (h : ∀ i, i+1 < k → b[i+1]! ≠ a[i]!) : 0 < overlap k b a ↔ rise k a b ∨ rise k (flip k a) (flip k b) := by sorry
end Penney.Step
end

section
namespace Penney.Families
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Complement Penney.Step
def M (k : Nat) : Word := (List.range k).map fun i => if i+1 = k then 1 else i+2
def eRank (k i : Nat) := if i%2 = 0 then i/2+1 else k/2+2+i/2
def E (k : Nat) : Word := (List.range k).map (eRank k)
theorem e_three : E 3 = [1,3,2] := by sorry
theorem form {k : Nat} {a : Word} (ha : a ∈ orders k) (f : Nat → Nat) : a = (List.range k).map f ↔ ∀ i, i < k → a[i]! = f i := by sorry
theorem occurs {k x : Nat} {a : Word} (ha : a ∈ orders k) (hx : 1 ≤ x) (hb : x ≤ k) : ∃ i, i < k ∧ a[i]! = x := by sorry
theorem extremes {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 1 ≤ k) (h : rise k a b) : b[0]! = 1 ∧ a[k-1]! = k := by sorry
theorem mono {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : rise k (rotate a) (rotate a) ↔ a = M k := by sorry
theorem alt_positions {k : Nat} {a : Word} (h : ∀ i, i+2 < k → a[i+2]! = a[i]! + 1) (hz : a[0]! = 1) (i : Nat) (hi : i < k) : a[i]! = if i%2 = 0 then i/2+1 else a[1]! + i/2 := by sorry
theorem alternate {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : rise k (rotate a) a ↔ k%2 = 1 ∧ a = E k := by sorry
theorem rot_flip {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 1 ≤ k) : flip k (rotate a) = rotate (flip k a) := by sorry
theorem flip_form {k : Nat} {a c : Word} (ha : a ∈ orders k) : flip k a = c ↔ a = flip k c := by sorry
theorem self {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : 0 < overlap k (rotate a) (rotate a) ↔ a = M k ∨ a = flip k (M k) := by sorry
theorem cross {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : 0 < overlap k a (rotate a) ↔ k%2 = 1 ∧ (a = E k ∨ a = flip k (E k)) := by sorry
def special (k : Nat) (a : Word) : Prop :=
  a = M k ∨ a = flip k (M k) ∨ k%2 = 1 ∧ (a = E k ∨ a = flip k (E k))
theorem lemma_four {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) : (overlap k a (rotate a) + overlap k (rotate a) (rotate a) = 1 ↔ special k a) ∧ (overlap k a (rotate a) + overlap k (rotate a) (rotate a) = 0 ↔ ¬ special k a) ∧ load k (rotate a) a < load k a (rotate a) := by sorry
end Penney.Families
end

section
namespace Penney.Seven
open Penney.Finite Penney.Overlap Penney.Loss Penney.Point Penney.TimeLaw
theorem two_shifts {k d e : ℕ} {a : Word} (ha : a ∈ orders k) (b : Word) (hde : d < e) (hek : e < k) : 2 * N k d a b ≤ (2*d).choose d ∨ 2 * N k e a b ≤ (2*e).choose e := by sorry
theorem one_short {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hl : load k b a < load k a b) (h : 2 * N k d a b ≤ (2*d).choose d) : 2 * q k d a b ≤ (2*d).choose d := by sorry
theorem two_short {k d e : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hd : 1 ≤ d) (hde : d < e) (hk : 2*e+1 ≤ k) (hl : load k b a < load k a b) : 2 * q k d a b ≤ (2*d).choose d ∨ 2 * q k e a b ≤ (2*e).choose e := by sorry
theorem seven {a b : Word} (ha : a ∈ orders 7) (hb : b ∈ orders 7) (hne : a ≠ b) (hl : load 7 b a < load 7 a b) : penalty 7 a b < 1 := by sorry
theorem all_offsets {k : ℕ} {a b : Word} (hk : 7 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by sorry
open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 7 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by sorry
theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 7 ≤ k) {a : Word} (ha : a ∈ orders k) : ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d := by sorry
theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 7 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (load k b a < load k a b → 1/2 < p P X k a b) ∧ (load k a b < load k b a → p P X k a b < 1/2) := by sorry
end Penney.Seven
end

section
namespace Penney.Pivot
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Overlap
theorem suffix_rank {k d i : ℕ} {u v w : Word} (hw : w ∈ rows k d u v) (hi : i < k) : v[i]! ≤ w[d+i]! ∧ w[d+i]! ≤ v[i]! + d := by sorry
theorem prefix_lt {k d i j : ℕ} {u v w : Word} (hw : w ∈ rows k d u v) (hi : i < k) (hj : j < k) : u[i]! < u[j]! ↔ w[i]! < w[j]! := by sorry
theorem restrict_left {k d : ℕ} {u v : Word} (hd : d ≤ k) (s : Finset ℕ) (h : ∀ w ∈ rows k d u v, ∀ j < d, w[j]! ∈ s) : N k d u v ≤ s.card.choose d := by sorry
theorem side {k d i : ℕ} {u v : Word} (hi : d+i < k) (h : (v[i]! ≤ k-d+1 ∧ ∀ j < d, u[j]! < u[d+i]!) ∨ (d ≤ v[i]! ∧ ∀ j < d, u[d+i]! < u[j]!)) : N k d u v ≤ k.choose d := by sorry
end Penney.Pivot
end

section
namespace Penney.SixShape
open Penney.Finite Penney.Shift Penney.Step Penney.Overlap Penney.Loss
def matchTwo (a b : Word) : Prop := ∀ i, i < 4 → a[2+i]! = b[i]!
theorem tail_vals {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (h : matchTwo a b) {j : ℕ} (hj : 4 ≤ j) (ht : j < 6) : b[j]! = a[0]! ∨ b[j]! = a[1]! := by sorry
theorem no_return {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (h : matchTwo a b) : overlap 6 b a = 0 := by sorry
theorem structure_of_big {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (hne : a ≠ b) (hl : load 6 b a < load 6 a b) (hbig : 3 < q 6 2 a b) : matchTwo a b ∧ ((∀ i, i < 6 → a[i]! = i+1) ∨ (∀ i, i < 6 → a[i]! = 6-i)) := by sorry
theorem estimates {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (hne : a ≠ b) (hl : load 6 b a < load 6 a b) (hbig : 3 < q 6 2 a b) : q 6 3 a b ≤ 10 ∧ q 6 4 a b ≤ 30 := by sorry
end Penney.SixShape
end

section
namespace Penney.Six
open Penney.Finite Penney.Overlap Penney.Loss Penney.Point Penney.TimeLaw
theorem later {k d e : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hd : 1 ≤ d) (hde : d < e) (hk : e < k) (h : (2*d).choose d < 2 * N k d a b) : q k e a b ≤ (2*e).choose e := by sorry
theorem limits {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (hne : a ≠ b) (hl : load 6 b a < load 6 a b) : (q 6 2 a b ≤ 6 ∧ q 6 3 a b ≤ 10 ∧ q 6 4 a b ≤ 30 ∧ q 6 5 a b ≤ 252) ∨ (q 6 2 a b ≤ 3 ∧ q 6 3 a b ≤ 20 ∧ q 6 4 a b ≤ 105 ∧ q 6 5 a b ≤ 378) ∨ (q 6 2 a b ≤ 3 ∧ q 6 3 a b ≤ 30 ∧ q 6 4 a b ≤ 70 ∧ q 6 5 a b ≤ 252) := by sorry
theorem six {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (hne : a ≠ b) (hl : load 6 b a < load 6 a b) : penalty 6 a b < 1 := by sorry
theorem of_penalty {k : ℕ} {a b : Word} (hk : 5 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) (ht : penalty k a b < 1) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by sorry
theorem all_offsets {k : ℕ} {a b : Word} (hk : 6 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by sorry
open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by sorry
theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 6 ≤ k) {a : Word} (ha : a ∈ orders k) : ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d := by sorry
theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (load k b a < load k a b → 1/2 < p P X k a b) ∧ (load k a b < load k b a → p P X k a b < 1/2) := by sorry
end Penney.Six
end

section
namespace Penney.Prefix
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Shift
def down (a : Word) := a.map (fun x => x-1)
def state (k : Nat) (w : Word) := down (w.take (k-1))
theorem up {k : Nat} {a : Word} (ha : a ∈ orders k) : (down a).map Nat.succ = a := by sorry
theorem up_state {n : Nat} {w : Word} (hw : w ∈ orders n) (k : Nat) : (state k w).map Nat.succ = w.take (k-1) := by sorry
theorem below_count (s : Word) (r : Nat) : s.countP (fun x => x < r) = Propagation.below r s := by sorry
theorem new_order (s : Word) (r : Nat) : st (prepend (s.map Nat.succ) (r+1)) = (Propagation.window s r).map Nat.succ := by sorry
theorem allowed_iff {k n : Nat} {a b w : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hw : w ∈ orders n) (hk : 1 ≤ k) (r : Nat) : Propagation.allowed (down a) (down b) (state k w) r = true ↔ window (prepend w (r+1)) k 0 ≠ a ∧ window (prepend w (r+1)) k 0 ≠ b := by sorry
theorem state_next {k n : Nat} {w : Word} (hw : w ∈ orders n) (hk : 2 ≤ k) (hn : k ≤ n) (r : Nat) : state k (prepend w (r+1)) = Propagation.next (state k w) r := by sorry
theorem later (w : Word) (r k i : Nat) : window (prepend w (r+1)) k (i+1) = window w k i := by sorry
end Penney.Prefix
end

section
namespace Penney.Branch
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Prefix
def children (k d : Nat) (a b w : Word) : List Word :=
  (((List.range (k+d+1)).filter (Propagation.allowed (down a) (down b) (state k w))).map
    (fun r => prepend w (r+1)))
theorem unique (k d : Nat) (a b : Word) : ((winnerOrders k d a b).flatMap (children k d a b)).Nodup := by sorry
theorem nonempty_suffix {k d : Nat} {a b w : Word} (hw : w ∈ winnerOrders k d a b) : w ∈ orders (k+d) := by sorry
theorem enumerate {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 1 ≤ k) (d : Nat) : (winnerOrders k (d+1) a b).Perm ((winnerOrders k d a b).flatMap (children k d a b)) := by sorry
theorem sum_children {α : Type} (l : List α) (g : α → List Word) (f : Word → Nat) : ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by sorry
def mass (k d t : Nat) (a b : Word) (w : Word) : Nat :=
  Propagation.paths (down a) (down b) t (k+d) (state k w)
theorem first_hits {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 2 ≤ k) (d t : Nat) : wins k (d+t) a b = ((winnerOrders k d a b).map (mass k d t a b)).sum := by sorry
end Penney.Branch
end

section
namespace Penney.Signed
open Penney.Finite Penney.FirstHit Penney.Prefix Penney.Branch
def start (k : Nat) (a b : Word) : Propagation.Vector :=
  [(state k b,1),(state k a,-1)]
theorem singleton {k : Nat} {b : Word} (hb : b ∈ orders k) (a : Word) : (winnerOrders k 0 a b).Perm [b] := by sorry
theorem from_start {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 2 ≤ k) (d : Nat) : wins k d a b = Propagation.paths (down a) (down b) d k (state k b) := by sorry
theorem symmetry (a b : Word) (t n : Nat) (s : Word) : Propagation.paths a b t n s = Propagation.paths b a t n s := by sorry
theorem difference {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 2 ≤ k) (d : Nat) : (wins k d a b : Int) - wins k d b a = Propagation.total (down a) (down b) d k (start k a b) := by sorry
theorem all_times {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hk : 2 ≤ k) (d : Nat) : (wins k d a b : Int) - wins k d b a = ((Propagation.layers (down a) (down b) d k (start k a b)).map Prod.snd).sum := by sorry
end Penney.Signed
end

section
namespace Penney.Grouped
open Penney.Propagation
def push (p : Word × Int) : Vector → Vector
  | [] => [p]
  | q :: v => if p.1 = q.1 then (p.1,p.2+q.2) :: v else p :: q :: v
def bit (i : Nat) (p : Word × Int) : Bool := (p.1.getD (i/4) 0).testBit (i%4)
def radix : Nat → Vector → Vector
  | 0, v => v
  | _+1, [] => []
  | _+1, [p] => [p]
  | i+1, p::q::v =>
    radix i ((p::q::v).filter (bit i)) ++ radix i ((p::q::v).filter (fun t => !(bit i t)))
theorem radix_perm (i : Nat) (v : Vector) : (radix i v).Perm v := by sorry
def compress (v : Vector) : Vector :=
  (((radix (4*(v.headD ([],0)).1.length) v).foldr push []).filter fun p => p.2 != 0)
def advance (a b : Word) (n : Nat) (v : Vector) : Vector := compress (step a b n v)
theorem reorder {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by sorry
theorem push_preserves (a b : Word) (t n : Nat) (p : Word × Int) (v : Vector) : total a b t n (push p v) = total a b t n (p :: v) := by sorry
theorem pack (a b : Word) (t n : Nat) (v : Vector) : total a b t n (v.foldr push []) = total a b t n v := by sorry
theorem zeros (a b : Word) (t n : Nat) (v : Vector) : total a b t n (v.filter (fun p => p.2 != 0)) = total a b t n v := by sorry
theorem compressed (a b : Word) (t n : Nat) (v : Vector) : total a b t n (compress v) = total a b t n v := by sorry
theorem move (a b : Word) (t n : Nat) (v : Vector) : total a b t (n+1) (advance a b n v) = total a b (t+1) n v := by sorry
def reach (a b : Word) : Nat → Nat → Vector → Vector
  | 0, _, v => v
  | d+1, n, v => reach a b d (n+1) (advance a b n v)
theorem reach_total (a b : Word) (t d n : Nat) (v : Vector) : total a b t (n+d) (reach a b d n v) = total a b (d+t) n v := by sorry
def layer (k d : Nat) (a b : Word) :=
  reach (Prefix.down a) (Prefix.down b) d k (Signed.start k a b)
theorem all_times {k : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k) (hk : 2 ≤ k) (d t : Nat) : (Finite.wins k (d+t) a b : Int) - Finite.wins k (d+t) b a = total (Prefix.down a) (Prefix.down b) t (k+d) (layer k d a b) := by sorry
theorem forever {k d : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k) (hk : 2 ≤ k) (hg : ∀ p ∈ layer k d a b, Good (k+d) p.1 ∧ 0 ≤ p.2) (hp : 0 < ((layer k d a b).map Prod.snd).sum) (j : Nat) (hj : d ≤ j) : Finite.wins k j b a < Finite.wins k j a b := by sorry
end Penney.Grouped
end

section
namespace Penney.Horizon
open Penney.Propagation Penney.Grouped
def sound (n : Nat) (p : Word × Int) : Bool :=
  match p.1 with
  | x :: y :: _ => decide (x < n ∧ y < n ∧ x ≠ y ∧ 0 ≤ p.2)
  | _ => false
def sign (f : Bool) (n : Nat) (m : Int) : Bool :=
  if f && n == 6 then m == 0 else decide (0 < m)
def verify (a b : Word) (f : Bool) : Nat → Nat → Vector → Bool
  | 0, n, v => (!f || decide (6 < n)) && v.all (sound n) && decide (0 < (v.map Prod.snd).sum)
  | t+1, n, v => sign f n (v.map Prod.snd).sum && verify a b f t (n+1) (advance a b n v)
def test (k t : Nat) (a b : Word) : Bool :=
  verify (Prefix.down a) (Prefix.down b) (Finite.exceptional a b) t (k+1)
    (advance (Prefix.down a) (Prefix.down b) k (Signed.start k a b))
theorem safe {n : Nat} {p : Word × Int} (h : sound n p = true) : Good n p.1 ∧ 0 ≤ p.2 := by sorry
theorem future (a b : Word) (f : Bool) (t n : Nat) (v : Vector) (h : verify a b f t n v = true) (j : Nat) : sign f (n+j) (total a b j n v) = true := by sorry
theorem certified {k t : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k) (hk : 2 ≤ k) (ht : test k t a b = true) (d : Nat) (hd : 0 < d) : sign (Finite.exceptional a b) (k+d) ((Finite.wins k d a b : Int) - Finite.wins k d b a) = true := by sorry
end Penney.Horizon
end

section
namespace Penney.Three
open Penney.Finite
theorem first : Horizon.test 3 1 [1,2,3] [2,1,3] = true := by sorry
theorem second : Horizon.test 3 2 [1,2,3] [3,1,2] = true := by sorry
theorem third : Horizon.test 3 6 [1,3,2] [2,1,3] = true := by sorry
theorem fourth : Horizon.test 3 5 [2,1,3] [3,2,1] = true := by sorry
def cases3 : List (Word × Word) :=
  [([1,2,3],[2,1,3]),([1,2,3],[3,1,2]),([1,3,2],[2,1,3]),([2,1,3],[3,2,1])]
theorem classify : (orders 3).all (fun a => (orders 3).all fun b => !(decide (load 3 b a < load 3 a b)) || (cases3.contains (a,b) || cases3.contains (Complement.flip 3 a,Complement.flip 3 b))) = true := by sorry
theorem witness {a b : Word} (hc : (a,b) ∈ cases3) : exceptional a b = false ∧ ∃ t, Horizon.test 3 t a b = true := by sorry
theorem representative {a b : Word} (ha : a ∈ orders 3) (hb : b ∈ orders 3) (hc : (a,b) ∈ cases3) (d : Nat) (hd : 0 < d) : wins 3 d b a < wins 3 d a b := by sorry
theorem all_offsets {a b : Word} (ha : a ∈ orders 3) (hb : b ∈ orders 3) (hl : load 3 b a < load 3 a b) (d : Nat) (hd : 0 < d) : wins 3 d b a < wins 3 d a b := by sorry
theorem early_four_a : Horizon.test 4 1 [1,2,3,4] [1,4,2,3] = true := by sorry
theorem early_four_b : Horizon.test 4 2 [1,2,3,4] [2,1,3,4] = true := by sorry
end Penney.Three
end

section
namespace Penney.Process
open Penney.Finite
theorem all_offsets {k : ℕ} {a b : Word} (hk : k = 3 ∨ 6 ≤ k) (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by sorry
open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}
theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : k = 3 ∨ 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by sorry
theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : k = 3 ∨ 6 ≤ k) {a : Word} (ha : a ∈ orders k) : ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d := by sorry
theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : k = 3 ∨ 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) : (load k b a < load k a b → 1/2 < p P X k a b) ∧ (load k a b < load k b a → p P X k a b < 1/2) := by sorry
end Penney.Process
end

section
namespace Penney
theorem firstDifference (n a b : ℤ) : (n - b) - (n - a) = a - b := by sorry
end Penney
end
