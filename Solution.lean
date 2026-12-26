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

theorem ratio_iff {a b c d : K} (h : 0 < a + b) (h' : 0 < c + d) :
    d / (c + d) < b / (a + b) ↔ 0 < b*c - d*a := by
  rw [div_lt_div_iff₀ h' h]
  constructor <;> intro hineq <;> linarith

/-- Cancel a shared second-shift loss s before estimating other losses. -/
theorem comparison {a b c d s t u v e : K}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (ha' : a ≤ 1 - s - t + e)
    (hb' : 1 - b ≤ u) (hc' : 1 - c ≤ s + v)
    (hgap : u + v + e < t) :
    0 < b*c - d*a := by
  have hprod := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
  have hd' := mul_le_mul_of_nonneg_right hd ha
  linarith

theorem productLower {v w p q r s : K}
    (hw₀ : 0 ≤ w) (hw : w ≤ 1) (hp : p ≤ 1) (hp₀ : 0 ≤ p)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hpr : p - v ≤ r) (hqs : q - w ≤ s) :
    p*q - v*w ≤ r+s := by
  have l := mul_le_mul_of_nonneg_right hpr hw₀
  have l' := mul_le_mul_of_nonneg_right hw hr
  have f := mul_le_mul_of_nonneg_left hqs hp₀
  have f' := mul_le_mul_of_nonneg_right hp hs
  linarith

theorem productUpper {v w p q e : K}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : p ≤ 1) (hq : q ≤ 1)
    (he : 0 ≤ e) (v' : v ≤ p+e) (w' : w ≤ q+e) :
    v*w - p*q ≤ 2*e + e^2 := by
  have h := mul_le_mul v' w' hw (le_trans hv v')
  have l := mul_le_mul_of_nonneg_right hp he
  have r := mul_le_mul_of_nonneg_right hq he
  linarith

theorem endpoints :
    (3/10 + 40/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 1 ∧
    (9/10 + 40/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 2 ∧
    (6/10 + 20/110 + 105/1320 + 756/17160/(1-4/14) + 54/40320 : ℚ) < 1 ∧
    (3/10 + 10/110 + 210/1320/(1-4/13) + 54/40320 : ℚ) < 7/9 ∧
    (6/10+20/110+105/1320/(1-4/13)+18/40320 : ℚ) < 1-28/40320 := by
  norm_num

/-- A joint comparison with different upper and lower truncation errors. -/
theorem truncation_wins {a b c d A B C D r s e : K}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d)
    (hA : A ≤ 1) (hB : 0 ≤ B) (hB' : B ≤ 1) (hD : D ≤ 1)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha' : a ≤ A+e) (hb' : B-b ≤ r) (hc'' : C-c ≤ s) (hd' : d ≤ D+e)
    (hm : r+s+2*e+e^2 < B*C-D*A)
    (p : 0 < a+b) (q : 0 < c+d) : d/(c+d) < b/(a+b) := by
  apply (ratio_iff p q).mpr
  have lower := productLower hc hc' hB' hB hr hs hb' hc''
  have upper := productUpper hd ha hD hA he hd' ha'
  linarith

/-- The third-order tail constants evaluated exactly at the smallest lengths. -/
theorem third_order :
    (2 * 6864 / (12*13*14*15) / (1-4/16) +
        (2*12/40320+(12/40320)^2)*9*10*11 +
        5/12 + 6/(12*13) + 931/(12*13*14) : ℚ) < 203/100 ∧
    (2 * 6864 / (13*14*15*16) / (1-4/17) +
        (2*12/362880+(12/362880)^2)*10*11*12 +
        1/13 + 40/(13*14) + 20/(13*14*15) : ℚ) < 803/1000 := by
  norm_num

end Penney
end

section

/-! Exact finite checks of first hits. All ranks are one-based. -/
namespace Penney.Finite

abbrev Word := List Nat

/-- Choose and remove the first rank, then permute the remainder. -/
def arrange : Nat → Word → List Word
  | 0, _ => [[]]
  | n + 1, xs =>
    xs.flatMap fun a => (arrange n (xs.erase a)).map (a :: ·)

theorem mem_arrange {n : Nat} {xs ys : Word} (h : xs.length = n) :
    ys ∈ arrange n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp h
    simp [this, arrange]
  | succ n ih =>
    cases ys with
    | nil =>
      constructor
      · simp [arrange]
      · intro hp
        have := hp.length_eq
        simp [h] at this
    | cons b ys =>
      rw [List.cons_perm_iff_perm_erase, arrange, List.mem_flatMap]
      constructor
      · rintro ⟨a, ha, hs⟩
        obtain ⟨w, hw, he⟩ := List.mem_map.mp hs
        cases he
        exact ⟨ha, (ih (by rw [List.length_erase_of_mem ha, h]; rfl)).mp hw⟩
      · rintro ⟨hb, hp⟩
        exact ⟨b, hb, List.mem_map.mpr ⟨ys,
          (ih (by rw [List.length_erase_of_mem hb, h]; rfl)).mpr hp, rfl⟩⟩

theorem nodup_arrange (n : Nat) {xs : Word} (h : xs.Nodup) :
    (arrange n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [arrange]
  | succ n ih =>
    rw [arrange]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun hne he => hne (List.cons.inj he).2)
        (ih (h.erase a))
    · apply List.Pairwise.imp _ h
      intro a b hab u hu v hv he
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
      exact hab (List.cons.inj he).1

def orders (n : Nat) : List Word := arrange n (List.range' 1 n)

theorem mem_orders {n : Nat} {w : Word} :
    w ∈ orders n ↔ w.Perm (List.range' 1 n) :=
  mem_arrange (by simp)

theorem nodup_orders (n : Nat) : (orders n).Nodup :=
  nodup_arrange n (List.nodup_range' 1)

def st (w : Word) : Word :=
  w.map fun x => (w.countP fun y => y < x) + 1

private theorem below_mono (w : Word) {x y : Nat} (h : x ≤ y) :
    (w.countP fun u => u < x) ≤ (w.countP fun u => u < y) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

private theorem below_lt (w : Word) {x y : Nat} (hx : x ∈ w) (h : x < y) :
    (w.countP fun u => u < x) < (w.countP fun u => u < y) := by
  have hp := List.perm_cons_erase hx
  rw [hp.countP_eq, hp.countP_eq (fun u => u < y)]
  simp only [List.countP_cons, decide_eq_true_eq, Nat.lt_irrefl, h, ↓reduceIte]
  have hm := below_mono (w.erase x) (Nat.le_of_lt h)
  omega

/-- Standardization preserves and reflects all pairwise comparisons. -/
theorem st_lt_iff (w : Word) {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    (st w)[i]'(by simpa [st] using hi) < (st w)[j]'(by simpa [st] using hj) ↔
      w[i] < w[j] := by
  unfold st
  erw [List.getElem_map, List.getElem_map]
  constructor
  · intro h
    by_cases hg : w[j] ≤ w[i]
    · have := below_mono w hg
      omega
    · omega
  · intro h
    have := below_lt w (List.getElem_mem hi) h
    omega

/-- Standardize the length-k window at zero-based offset i. -/
def window (w : Word) (k i : Nat) : Word := st ((w.drop i).take k)

/-- Full global orders, grouped by the final window to share work across opponents. -/
def ending (k d : Nat) (v : Word) : List Word :=
  (orders (k + d)).filter fun w => window w k d == v

def overlap (k : Nat) (u v : Word) : Nat :=
  (ending k 1 v).countP fun w => window w k 0 == u

/-- The unrestricted two-window count uses every compatible full order exactly once. -/
theorem overlap_eq_count {k : Nat} {u v : Word} {table : List Word}
    (hn : table.Nodup)
    (ht : ∀ w, w ∈ table ↔
      w.Perm (List.range' 1 (k + 1)) ∧ window w k 0 = u ∧ window w k 1 = v) :
    overlap k u v = table.length := by
  rw [overlap, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup _ hn]
  · intro w
    simp [ht, ending, mem_orders]
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist (nodup_orders (k+1)))

def load (k : Nat) (a b : Word) : Nat := overlap k a a + overlap k b a

/-- Count wins of b at time k+d against a. -/
def wins (k d : Nat) (a b : Word) : Nat :=
  (ending k d b).countP fun w => (List.range d).all fun i =>
    let p := window w k i
    p != a && p != b

/-- The order table enumerates the defining event exactly once per permutation. -/
def winnerOrders (k d : Nat) (a b : Word) : List Word :=
  (ending k d b).filter fun w => (List.range d).all fun i =>
    let p := window w k i
    p != a && p != b

theorem mem_winnerOrders {k d : Nat} {w a b : Word} :
    w ∈ winnerOrders k d a b ↔
      w.Perm (List.range' 1 (k + d)) ∧ window w k d = b ∧
        ∀ i < d, window w k i ≠ a ∧ window w k i ≠ b := by
  simp [winnerOrders, ending, List.all_eq_true, mem_orders]
  intro _
  exact and_comm

theorem nodup_winnerOrders (k d : Nat) (a b : Word) :
    (winnerOrders k d a b).Nodup := by
  exact List.Pairwise.sublist List.filter_sublist
    (List.Pairwise.sublist List.filter_sublist (nodup_orders (k+d)))

theorem wins_eq_length (k d : Nat) (a b : Word) :
    wins k d a b = (winnerOrders k d a b).length :=
  List.countP_eq_length_filter

theorem wins_eq_count {k d : Nat} {a b : Word} {table : List Word}
    (hn : table.Nodup)
    (ht : ∀ w, w ∈ table ↔
      w.Perm (List.range' 1 (k + d)) ∧ window w k d = b ∧
        ∀ i < d, window w k i ≠ a ∧ window w k i ≠ b) :
    wins k d a b = table.length := by
  rw [wins_eq_length]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (nodup_winnerOrders ..) hn]
  exact fun w => mem_winnerOrders.trans (ht w).symm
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

set_option maxHeartbeats 35000000
set_option maxRecDepth 10000
theorem check_three : check 3 = true := by decide +kernel
theorem check_four : check 4 = true := by decide +kernel

theorem certified {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4)
    (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) :
    test k a b = true := by
  have hc : check k = true := by
    rcases hk with rfl | rfl
    · exact check_three
    · exact check_four
  exact List.all_eq_true.mp (List.all_eq_true.mp hc a (mem_orders.mpr ha)) b
    (mem_orders.mpr hb)

/-- First-hit count difference at time k+1 equals the signed one-step overlap count. -/
theorem one_step {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4)
    (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) :
    (wins k 1 a b : Int) - wins k 1 b a = (load k a b : Int) - load k b a := by
  have ht := certified hk ha hb
  unfold test at ht
  have e := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ht).1
  omega

/-- Among pairs of positive one-step difference, the four exceptions tie at six.
    Every other such pair has strictly positive difference there. -/
theorem at_six {k : Nat} {a b : Word} (hk : k = 3 ∨ k = 4)
    (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k))
    (h : load k b a < load k a b) :
    (if exceptional a b then wins k (6-k) a b = wins k (6-k) b a
     else wins k (6-k) b a < wins k (6-k) a b) := by
  have ht := certified hk ha hb
  unfold test at ht
  have he := (Bool.and_eq_true _ _ |>.mp ht).2
  rw [ite_eq_left h] at he
  split
  · rename_i hyes
    rw [ite_eq_left hyes] at he
    exact beq_iff_eq.mp he
  · rename_i hno
    rw [ite_eq_right hno] at he
    exact of_decide_eq_true he

theorem four_tie_counts {a b : Word} (he : exceptional a b = true) :
    wins 4 1 a b = 5 ∧ wins 4 1 b a = 4 ∧
    wins 4 2 a b = 24 ∧ wins 4 2 b a = 24 := by
  simp [exceptional] at he
  rcases he with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
    decide +kernel

def rotate (a : Word) : Word := a.drop (a.length - 1) ++ a.take (a.length - 1)

def checkRotation (k : Nat) : Bool :=
  (orders k).all fun a =>
    let b := rotate a
    decide (load k b a < load k a b) && !exceptional a b

theorem rotation_small {k : Nat} {a : Word} (hk : k = 3 ∨ k = 4)
    (ha : a.Perm (List.range' 1 k)) :
    load k (rotate a) a < load k a (rotate a) ∧ exceptional a (rotate a) = false := by
  have hc : checkRotation k = true := by
    rcases hk with rfl | rfl <;> decide +kernel
  have h := List.all_eq_true.mp hc a (mem_orders.mpr ha)
  simpa using h

end Penney.Finite
end

section

/-! The exact one-step identity for arbitrary pattern length. All ranks are one-based. -/
namespace Penney.FirstHit
open Penney.Finite

def liftRank (r x : Nat) := if x < r then x else x+1

def prepend (b : Word) (r : Nat) := r :: b.map (liftRank r)

theorem range_iff {x n : Nat} : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x-1, by omega, by omega⟩

theorem count_smaller {w : Word} {n x : Nat}
    (hp : w.Perm (List.range' 1 n)) (hx : x ∈ w) :
    (w.countP (fun t => t < x)) + 1 = x := by
  have bounds := range_iff.mp (hp.mem_iff.mp hx)
  rw [hp.countP_eq]
  have split : List.range' 1 n = List.range' 1 (x-1) ++ List.range' x (n-(x-1)) := by
    have h := List.range'_append (s:=1) (m:=x-1) (n:=n-(x-1)) (step:=1)
    rw [Nat.one_mul, show 1+(x-1)=x by omega, show x-1+(n-(x-1))=n by omega] at h
    exact h.symm
  rw [split, List.countP_append, List.countP_eq_length.mpr, List.countP_eq_zero.mpr,
      List.length_range']
  · omega
  · intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hz
    simp
  · intro z hz
    have := range_iff.mp hz
    simp; omega

theorem lift_lt (r x y : Nat) : liftRank r x < liftRank r y ↔ x < y := by
  unfold liftRank; split <;> split <;> omega

theorem st_lift {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) (r : Nat) :
    st (b.map (liftRank r)) = b := by
  rw [st, List.map_map]
  conv => rhs; rw [← List.map_id b]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, List.countP_map, id_eq]
  refine Eq.trans ?_ (count_smaller hb hz)
  congr 1
  apply List.countP_congr
  intro t _
  simp [lift_lt]

theorem prepend_perm {b : Word} {k r : Nat} (hb : b.Perm (List.range' 1 k))
    (hr : r ∈ List.range' 1 (k+1)) :
    (prepend b r).Perm (List.range' 1 (k+1)) := by
  have mem : ∀ x, x ∈ b ↔ 1 ≤ x ∧ x ≤ k :=
    fun x => hb.mem_iff.trans range_iff
  have hn := hb.symm.nodup (List.nodup_range' 1)
  have nd : (prepend b r).Nodup := by
    rw [prepend, List.nodup_cons]
    constructor
    · simp only [List.mem_map]
      rintro ⟨x,_,hx⟩
      unfold liftRank at hx; split at hx <;> omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ hn
      intro x y hne he
      unfold liftRank at he; split at he <;> split at he <;> omega
  have lim := range_iff.mp hr
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range' 1)).mpr
  intro x
  simp only [prepend, List.mem_cons, List.mem_map, mem, range_iff]
  constructor
  · rintro (rfl | ⟨z,hz,rfl⟩)
    · exact lim
    · unfold liftRank; split <;> omega
  · intro hx
    by_cases he : x = r
    · exact .inl he
    by_cases hl : x < r
    · exact .inr ⟨x, by omega, by simp [liftRank, hl]⟩
    · exact .inr ⟨x-1, by omega, by unfold liftRank; split <;> omega⟩

theorem reconstruct {r k : Nat} {t : Word}
    (hp : (r :: t).Perm (List.range' 1 (k+1))) : prepend (st t) r = r :: t := by
  rw [prepend, st, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id t]
  apply List.map_congr_left
  intro z hz
  have h := count_smaller hp (List.mem_cons_of_mem _ hz)
  have hne : z ≠ r := by
    have hn := (List.nodup_cons.mp (hp.symm.nodup (List.nodup_range' 1))).1
    exact fun h => hn (h ▸ hz)
  simp only [List.countP_cons, decide_eq_true_eq] at h
  simp only [Function.comp_apply, liftRank, id_eq]
  split at h <;> split <;> omega

theorem ending_prepend {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) :
    (ending k 1 b).Perm ((List.range' 1 (k+1)).map (prepend b)) := by
  have hn : (ending k 1 b).Nodup :=
    List.Pairwise.sublist List.filter_sublist (nodup_orders _)
  have hm : ((List.range' 1 (k+1)).map (prepend b)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range' 1)
    intro x y h he
    exact h (List.cons.inj he).1
  apply (List.perm_ext_iff_of_nodup hn hm).mpr
  intro w
  simp only [ending, List.mem_filter, mem_orders, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨hp,hb'⟩
    have hl := hp.length_eq
    cases w with
    | nil => simp at hl
    | cons r t =>
      have ht : t.length = k := by simpa using hl
      have hs : st t = b := by simpa [window, ← ht] using hb'
      exact ⟨r, hp.mem_iff.mp (by simp), hs ▸ reconstruct hp⟩
  · rintro ⟨r,hr,rfl⟩
    have hl : b.length = k := by simpa using hb.length_eq
    refine ⟨prepend_perm hb hr, ?_⟩
    have ht : (b.map (liftRank r)).length = k := by simp [hl]
    change st ((b.map (liftRank r)).take k) = b
    rw [← ht, List.take_length]
    exact st_lift hb r

theorem ending_size {k : Nat} {b : Word} (hb : b.Perm (List.range' 1 k)) :
    (ending k 1 b).length = k+1 := by
  simpa using (ending_prepend hb).length_eq

theorem partition (k : Nat) {a b : Word} (hne : a ≠ b) (u : List Word) :
    u.countP (fun w => window w k 0 != a && window w k 0 != b) +
      u.countP (fun w => window w k 0 == b) +
      u.countP (fun w => window w k 0 == a) = u.length := by
  induction u with
  | nil => simp
  | cons w u ih =>
    simp only [List.countP_cons, List.length_cons, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    by_cases h : window w k 0 = a
    · simp only [h, hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      omega
    · by_cases g : window w k 0 = b <;>
        simp only [h, g, Ne.symm hne, ne_eq, not_false_eq_true, not_true_eq_false,
          true_and, ↓reduceIte] <;> omega

theorem one_step_mass {a b : Word} {k : Nat}
    (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b) :
    wins k 1 a b + load k b a = k + 1 := by
  rw [← ending_size hb]
  simpa [wins, load, overlap, List.range_succ, Nat.add_assoc] using
    partition k hne (ending k 1 b)

theorem one_step_all {a b : Word} {k : Nat}
    (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b) :
    (wins k 1 a b : Int) - wins k 1 b a = (load k a b : Int) - load k b a := by
  have := one_step_mass hb hne
  have := one_step_mass ha hne.symm
  omega

theorem st_order {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) : st b = b := by
  rw [st]
  conv => rhs; rw [← List.map_id b]
  exact List.map_congr_left (fun _ h => count_smaller hb h)

theorem initial_mass {b : Word} {k : Nat} (hb : b.Perm (List.range' 1 k)) (a : Word) :
    wins k 0 a b = 1 := by
  have h : ending k 0 b = [b] := by
    have hd : (ending k 0 b).Nodup :=
      List.Pairwise.sublist List.filter_sublist (nodup_orders _)
    have hperm : (ending k 0 b).Perm [b] := by
      apply (List.perm_ext_iff_of_nodup hd (by simp)).mpr
      intro w
      simp only [ending, List.mem_filter, mem_orders, beq_iff_eq, List.mem_singleton]
      have ident : ∀ z : Word, z.Perm (List.range' 1 k) → window z k 0 = z := by
        intro z hz
        have he : z.length = k := by simpa using hz.length_eq
        rw [window, List.drop_zero, ← he, List.take_length]
        exact st_order hz
      constructor
      · rintro ⟨hp,hw⟩; exact (ident w hp).symm.trans hw
      · rintro rfl; exact ⟨hb, ident _ hb⟩
    simpa using hperm
  simp [wins, h]

/-- The positive sign criterion at the first nontrivial end time is necessary
at every length. All four exceptional pairs are ruled out by the exact ties. -/
theorem necessary {a b : Word} {k : Nat}
    (ha : a.Perm (List.range' 1 k)) (hb : b.Perm (List.range' 1 k)) (hne : a ≠ b)
    (h : ∀ d, 0 < d → wins k d b a < wins k d a b) :
    load k b a < load k a b ∧ exceptional a b = false := by
  have step := one_step_all ha hb hne
  have h₁ := h 1 (by decide)
  constructor
  · omega
  · by_cases he : exceptional a b = true
    · have hl : a.length = 4 := by
        simp [exceptional] at he
        rcases he with (((⟨rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩) | ⟨rfl,_⟩) <;> rfl
      have hk : k = 4 := by simpa [hl] using ha.length_eq.symm
      subst k
      have eq := (four_tie_counts he).2.2.2.trans (four_tie_counts he).2.2.1.symm
      exact False.elim ((Nat.ne_of_lt (h 2 (by decide))) eq)
    · simpa using he

end Penney.FirstHit
end

section

/-! The opening comparison uses different stopping laws. These statements
start at the bounds on the label weights, before taking their ratios. -/
namespace Penney.Opening
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The five losses and the error for the comparison of an ordinary
rotation with the best reply to M, in units of w₁. -/
theorem ordinary_budget :
    (7/10 + 19/110 + 86/1320 + 277/17160 +
      2772/240240/(1-4/15) + 18/40320 : ℚ) = 62155/64064 ∧
    (62155/64064 : ℚ) < 1 := by norm_num

theorem ordinary_beats_M {a b c d x w₂ w₃ w₄ w₅ t e : K}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (p : 0 < a+b) (q : 0 < c+d) (hx : 0 < x)
    (ha' : a ≤ 1-2*x+e)
    (hbc : (1-b)+(1-c) ≤ x + 7*w₂ + 19*w₃ + 86*w₄ + 277*w₅ + t)
    (h₂ : 10*w₂ ≤ x) (h₃ : 110*w₃ ≤ x)
    (h₄ : 1320*w₄ ≤ x) (h₅ : 17160*w₅ ≤ x)
    (ht : 240240*11*t ≤ 2772*15*x) (he : 40320*e ≤ 18*x) :
    d/(c+d) < b/(a+b) := by
  apply (Penney.ratio_iff p q).mpr
  have hprod := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
  have hd' := mul_le_mul_of_nonneg_right hd ha
  linarith

/-- Express the residual as a loss in the positive product and a
possible increase in the negative product. -/
theorem reversed_order {a b c d x w₂ w₃ l u : K}
    (p : 0 < a+b) (q : 0 < c+d) (h₂ : 0 ≤ w₂) (h₃ : 0 < w₃)
    (hp : 1-x-2*w₂-3*w₃ - b*c ≤ l)
    (hn : d*a - (1-x-4*w₂-9*w₃) ≤ u)
    (herr : 1000*(l+u) ≤ 803*w₃) :
    d/(c+d) < b/(a+b) := by
  apply (Penney.ratio_iff p q).mpr
  linarith

theorem rotation_order {a b c d x w₃ l u : K}
    (p : 0 < a+b) (q : 0 < c+d) (hx : 10*x ≤ 1) (h₃ : 0 < w₃)
    (hp : (1-x)*(1-2*x) - b*c ≤ l)
    (hn : d*a - (1-x)*(1-2*x-w₃) ≤ u)
    (herr : 1000*(l+u) ≤ 803*w₃) :
    d/(c+d) < b/(a+b) := by
  apply (Penney.ratio_iff p q).mpr
  have := mul_le_mul_of_nonneg_right hx h₃.le
  linarith

/-- Numerator of the difference of the two truncated guarantees. -/
theorem cost_numerator (x c w : K) :
    (2-3*x) - (1-x)*(2-x-c*w) = c*(1-x)*w - x^2 := by
  linarith

variable {α : Type*}

/-- The two prescribed minimizer classes are M and (for odd lengths) E.
For even lengths the two classes coincide, so allow equality there. -/
theorem two_minima (R P : α → K) (M E : α → Prop) (m e : α)
    (hM : M m) (hE : E e)
    (hMR : ∀ i, M i → R i = R m) (hMP : ∀ i, M i → P i = P m)
    (hER : ∀ i, E i → R i = R e) (hEP : ∀ i, E i → P i = P e)
    (hmax : ∀ i, R i ≤ P i)
    (hR : ¬ M e → R m < R e) (hP : ¬ E m → P e < P m)
    (same : ∀ i, (M i ∧ E i → (∀ j, M j ↔ E j)))
    (hOrd : ∀ i, ¬ M i → ¬ E i → P m < R i) (i : α) :
    ((∀ j, R i ≤ R j) ↔ M i) ∧ ((∀ j, P i ≤ P j) ↔ E i) := by
  have rmin : ∀ j, ¬ M j → R m < R j := by
    intro j hj
    by_cases he : E j
    · rw [hER j he]
      exact hR (fun h => hj ((same e ⟨h,hE⟩ j).mpr he))
    · exact lt_of_le_of_lt (hmax m) (hOrd j hj he)
  have pmin : ∀ j, ¬ E j → P e < P j := by
    intro j hj
    have hm : P e ≤ P m := by
      by_cases h : E m
      · exact (hEP m h).symm.le
      · exact (hP h).le
    by_cases hm' : M j
    · rw [hMP j hm']
      exact hP (fun h => hj ((same m ⟨hM,h⟩ j).mp hm'))
    · exact lt_of_le_of_lt hm (lt_of_lt_of_le (hOrd j hm' hj) (hmax j))
  constructor
  · constructor
    · exact fun h => Classical.byContradiction (fun hn => (rmin i hn).not_ge (h m))
    · intro hi j
      rw [hMR i hi]
      by_cases hj : M j
      · exact (hMR j hj).symm.le
      · exact (rmin j hj).le
  · constructor
    · exact fun h => Classical.byContradiction (fun hn => (pmin i hn).not_ge (h e))
    · intro hi j
      rw [hEP i hi]
      by_cases hj : E j
      · exact (hEP j hj).symm.le
      · exact (pmin j hj).le

end Penney.Opening
end

section

/-!
All ranks here start at 0. Each coefficient in the input vector is the
signed weight of one prefix of global ranks. We expand paths without merging
equal prefixes. This preserves the total because the continuation count is
the same for all paths that have reached a given prefix at a given time.
-/
namespace Penney.Propagation

abbrev Word := List Nat

/-- The number of old entries strictly below the inserted global rank. -/
def below (r : Nat) : Word → Nat
  | [] => 0
  | x :: xs => (if x < r then 1 else 0) + below r xs

theorem below_mono (s : Word) {r t : Nat} (h : r ≤ t) :
    below r s ≤ below t s := by
  induction s with
  | nil => simp [below]
  | cons x xs ih => simp only [below]; split <;> split <;> omega

def bump (r x : Nat) : Nat := if r ≤ x then x + 1 else x

/-- The relative order of the newly created first window. -/
def window (s : Word) (r : Nat) : Word :=
  below r s :: s.map (fun x => below x s + if r ≤ x then 1 else 0)

/-- Retain all but the last global rank of that window. -/
def next (s : Word) (r : Nat) : Word :=
  r :: s.dropLast.map (bump r)

/-- A deliberately weak invariant: only two distinct old ranks are needed. -/
def Good (n : Nat) (s : Word) : Prop :=
  ∃ x y xs, s = x :: y :: xs ∧ x < n ∧ y < n ∧ x ≠ y

theorem good_next {n r : Nat} {s : Word} (hg : Good n s) (hr : r ≤ n) :
    Good (n + 1) (next s r) := by
  obtain ⟨x, y, xs, rfl, hx, _, _⟩ := hg
  refine ⟨r, bump r x, (y :: xs).dropLast.map (bump r), ?_, ?_, ?_, ?_⟩
  · simp [next]
  · omega
  · unfold bump; split <;> omega
  · unfold bump; split <;> omega

def allowed (a b s : Word) (r : Nat) : Bool :=
  decide (window s r ≠ a ∧ window s r ≠ b)

private theorem head_forbidden {a b s : Word} {r : Nat}
    (h : allowed a b s r ≠ true) :
    below r s = a.headD 0 ∨ below r s = b.headD 0 := by
  by_cases ha : window s r = a
  · rw [← ha]; exact Or.inl rfl
  · by_cases hb : window s r = b
    · rw [← hb]; exact Or.inr rfl
    · exact False.elim (h (by simp [allowed, ha, hb]))

/-- Insertion at 0, just after x, and just after y gives three different
first ranks. At most two of those can be forbidden. -/
theorem extension (a b : Word) {n : Nat} {s : Word} (hg : Good n s) :
    ∃ r, r ≤ n ∧ allowed a b s r = true := by
  obtain ⟨x, y, xs, rfl, hx, hy, hxy⟩ := hg
  by_cases h₀ : allowed a b (x :: y :: xs) 0 = true
  · exact ⟨0, Nat.zero_le n, h₀⟩
  by_cases h₁ : allowed a b (x :: y :: xs) (x+1) = true
  · exact ⟨x+1, hx, h₁⟩
  refine ⟨y+1, hy, ?_⟩
  by_cases h₂ : allowed a b (x :: y :: xs) (y+1) = true
  · exact h₂
  exfalso
  have hz := head_forbidden h₀
  have hu := head_forbidden h₁
  have hv := head_forbidden h₂
  have mx := below_mono xs (Nat.zero_le (x+1))
  have my := below_mono xs (Nat.zero_le (y+1))
  simp [below] at hz hu hv
  by_cases h : x < y
  · have m : below (x+1) xs ≤ below (y+1) xs := below_mono xs (by omega)
    simp [show ¬y ≤ x by omega, show x ≤ y by omega] at hu hv
    cases hz <;> cases hu <;> cases hv <;> omega
  · have m : below (y+1) xs ≤ below (x+1) xs := below_mono xs (by omega)
    simp [show ¬x ≤ y by omega, show y ≤ x by omega] at hu hv
    cases hz <;> cases hu <;> cases hv <;> omega

/-- Number of legal paths of length t from one prefix at time n. -/
def paths (a b : Word) : Nat → Nat → Word → Nat
  | 0, _, _ => 1
  | t + 1, n, s =>
      (((List.range (n+1)).filter (allowed a b s)).map
        (fun r => paths a b t (n+1) (next s r))).sum

private theorem nat_sum_pos {l : List Nat} {x : Nat} (h : x ∈ l) (hx : 0 < x) :
    0 < l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with ha | ht
    · omega
    · have := ih ht; omega

theorem paths_pos (a b : Word) (t : Nat) {n : Nat} {s : Word} (hg : Good n s) :
    0 < paths a b t n s := by
  induction t generalizing n s with
  | zero => simp [paths]
  | succ t ih =>
    obtain ⟨r, hr, h⟩ := extension a b hg
    rw [paths]
    apply nat_sum_pos _ (ih (good_next hg hr))
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_succ_of_le hr), h⟩, rfl⟩

abbrev Vector := List (Word × Int)

def total (a b : Word) (t n : Nat) (v : Vector) : Int :=
  (v.map (fun p => p.2 * (paths a b t n p.1 : Int))).sum

/-- Coalescing two contributions, even of opposite signs, to one global
prefix preserves the total at every later layer. -/
theorem merge (a b : Word) (t n : Nat) (s : Word) (i j : Int) (v : Vector) :
    total a b t n ((s,i) :: (s,j) :: v) =
    total a b t n ((s,i+j) :: v) := by
  simp [total, Int.add_mul, Int.add_assoc]

/-- The actual one-step transfer before grouping equal prefixes. -/
def step (a b : Word) (n : Nat) (v : Vector) : Vector :=
  v.flatMap (fun p => ((List.range (n+1)).filter (allowed a b p.1)).map
    (fun r => (next p.1 r, p.2)))

private theorem weighted_sum (u : List Nat) (f : Nat → Nat) (i : Int) :
    (u.map (fun r => i * (f r : Int))).sum = i * ((u.map f).sum : Int) := by
  induction u with
  | nil => simp
  | cons r u ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add,
      Int.mul_add]

theorem transfer (a b : Word) (t n : Nat) (v : Vector) :
    total a b t (n+1) (step a b n v) = total a b (t+1) n v := by
  induction v with
  | nil => simp [step, total]
  | cons p v ih =>
    unfold total step at *
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons, ih, Function.comp_def, paths]
    rw [weighted_sum]

/-- For a nonnegative vector the total after t steps dominates its current
total. The assumption refers to global ranks at the initial layer only. -/
theorem growth (a b : Word) (t n : Nat) (v : Vector)
    (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2) :
    (v.map Prod.snd).sum ≤ total a b t n v := by
  induction v with
  | nil => simp [total]
  | cons p v ih =>
    obtain ⟨hg, hp⟩ := h p (by simp)
    have htail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hpaths := paths_pos a b t hg
    have hmul := Int.mul_nonneg hp (show 0 ≤ (paths a b t n p.1 : Int) - 1 by omega)
    rw [Int.mul_sub, Int.mul_one] at hmul
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem propagate (a b : Word) (n : Nat) (v : Vector)
    (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2)
    (hpos : 0 < (v.map Prod.snd).sum) :
    ∀ t : Nat, 0 < total a b t n v :=
  fun t => Int.lt_of_lt_of_le hpos (growth a b t n v h)

/-- Expand t complete layers, keeping the multiplicities of all global ranks. -/
def layers (a b : Word) : Nat → Nat → Vector → Vector
  | 0, _, v => v
  | t + 1, n, v => layers a b t (n + 1) (step a b n v)

theorem layers_sum (a b : Word) (t n : Nat) (v : Vector) :
    ((layers a b t n v).map Prod.snd).sum = total a b t n v := by
  induction t generalizing n v with
  | zero => simp [layers, total, paths]
  | succ t ih => rw [layers, ih, transfer]

theorem all_later_layers (a b : Word) (n : Nat) (v : Vector)
    (h : ∀ p ∈ v, Good n p.1 ∧ 0 ≤ p.2)
    (hpos : 0 < (v.map Prod.snd).sum) (t : Nat) :
    0 < ((layers a b t n v).map Prod.snd).sum := by
  rw [layers_sum]
  exact propagate a b n v h hpos t

end Penney.Propagation
end

section

/-! Uniform survival and its use in the pointwise comparison in Section 5. -/
namespace Penney.Survival
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem factorial_bound (k : ℕ) (hk : 5 ≤ k) : 24*k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.mul_comm 24]
    exact Nat.mul_le_mul_left _ (by omega)

theorem power_budget (t : K) (ht : 0 ≤ t) (n : ℕ) :
    (1+t)^n * (1-n*t) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    have h : 0 ≤ ((n : K)+1)*t^2 := by positivity
    linarith

theorem ratio_power {k : ℕ} (hk : 5 ≤ k) :
    (1+4/(k.factorial : K))^k ≤ 6/5 := by
  have hf : 0 < (k.factorial : K) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h : (24 : K)*k ≤ k.factorial := by exact_mod_cast factorial_bound k hk
  have ht : (k : K)*(4/(k.factorial : K)) ≤ 1/6 := by
    rw [← mul_div_assoc, div_le_iff₀ hf]
    linarith
  have hp := power_budget (4/(k.factorial : K)) (by positivity) k
  have h0 : 0 ≤ (1+4/(k.factorial : K))^k := by positivity
  have h1 := mul_le_mul_of_nonneg_left ht h0
  linarith

/-- Use the disjoint-window first-hit bound. The index j+1-k saturates at
zero, where f equals one. This is also the convention for negative times. -/
theorem prefix_ratios {k : ℕ} (hk : 5 ≤ k) (f : ℕ → K)
    (h0 : f 0 = 1)
    (hstep : ∀ j, f j - (2/(k.factorial : K))*f (j+1-k) ≤ f (j+1))
    (n : ℕ) :
    0 < f n ∧ ∀ i ≤ n, f i ≤ (1+4/(k.factorial : K))^(n-i)*f n := by
  let r : K := 1+4/(k.factorial : K)
  let t : K := 2/(k.factorial : K)
  have hf : 0 < (k.factorial : K) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have he : r = 1+2*t := by unfold r t; ring
  change 0 < f n ∧ ∀ i ≤ n, f i ≤ r^(n-i)*f n
  induction n with
  | zero => simp [h0]
  | succ j ih =>
    obtain ⟨hj, hall⟩ := ih
    have hearly : f (j+1-k)*r ≤ 2*f j := by
      calc
        _ ≤ (r^(j-(j+1-k))*f j)*r :=
          mul_le_mul_of_nonneg_right (hall _ (by omega)) hr0.le
        _ = r^(j-(j+1-k)+1)*f j := by rw [pow_succ]; ring
        _ ≤ r^k*f j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by omega)) hj.le
        _ ≤ 2*f j := by
          have h : r^k ≤ 6/5 := ratio_power hk
          exact mul_le_mul_of_nonneg_right (by linarith) hj.le
    have hsurv : f j - t * f (j+1-k) ≤ f (j+1) := hstep j
    have hprev : f j ≤ r*f (j+1) := by
      have h1 := mul_le_mul_of_nonneg_right hsurv hr0.le
      have h2 := mul_le_mul_of_nonneg_left hearly ht
      have h3 := congrArg (fun a : K => a*f j) he
      linarith
    constructor
    · by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hr0.le h
      linarith
    · intro i hi
      by_cases h : i = j+1
      · simp [h]
      rw [show j+1-i = j-i+1 by omega, pow_succ, mul_assoc]
      exact le_trans (hall i (by omega)) (mul_le_mul_of_nonneg_left hprev (pow_nonneg hr0.le _))

end Penney.Survival
end

section

/-! Exact independence for consecutive disjoint blocks in uniform random orders. -/
namespace Penney.Blocks
open Penney.Finite Penney.FirstHit

def expand (k : Nat) (r : Nat) := (orders k).map (fun w => prepend w r)

theorem undo (r : Nat) (w : Word) :
    (w.map (liftRank r)).map (fun x => if x < r then x else x-1) = w := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, liftRank, id_eq]
  repeat' first | split | omega

theorem all_orders (k : Nat) :
    (orders (k+1)).Perm ((List.range' 1 (k+1)).flatMap (expand k)) := by
  have hn : ((List.range' 1 (k+1)).flatMap (expand k)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (nodup_orders k)
      intro x y h he
      apply h
      have e := List.cons.inj he
      rw [← undo r x, e.2, undo]
    · apply List.Pairwise.imp _ (List.nodup_range' 1)
      intro i j hij u hu v hv he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact hij (List.cons.inj he).1
  apply (List.perm_ext_iff_of_nodup (nodup_orders _) hn).mpr
  intro w
  simp only [mem_orders, List.mem_flatMap, expand, List.mem_map]
  constructor
  · intro hp
    have hl := hp.length_eq
    cases w with
    | nil => simp at hl
    | cons r t =>
      have hr : r ∈ List.range' 1 (k+1) := hp.mem_iff.mp (by simp)
      have hh := prepend_perm (List.Perm.refl (List.range' 1 k)) hr
      have ht : t.Perm ((List.range' 1 k).map (liftRank r)) :=
        (hp.trans hh.symm).cons_inv
      have h := ht.map (fun x => if x < r then x else x-1)
      rw [undo] at h
      refine ⟨r, hr, _, h, ?_⟩
      rw [prepend, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id t]
      apply List.map_congr_left
      intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (ht.mem_iff.mp hz)
      simp only [Function.comp_apply, liftRank, id_eq]
      repeat' first | split | omega
  · rintro ⟨r,hr,t,ht,rfl⟩
    exact prepend_perm ht hr

theorem lift_preserves_order (r : Nat) (t : Word) : st (t.map (liftRank r)) = st t := by
  simp only [st, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, List.countP_map]
  congr 1
  apply List.countP_congr
  intro u _
  simp [lift_lt]

def count (k d : Nat) (P Q : Word → Bool) : Nat :=
  (orders (k+d)).countP (fun w => P (w.take d) && Q (st (w.drop d)))

def extendTest (P : Word → Bool) (r : Nat) (t : Word) := P (prepend t r)

theorem count_step (k d : Nat) (P Q : Word → Bool) :
    count k (d+1) P Q =
    ((List.range' 1 (k+d+1)).map (fun r => count k d (extendTest P r) Q)).sum := by
  unfold count
  rw [← Nat.add_assoc, (all_orders (k+d)).countP_eq, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, expand, List.countP_map]
  apply List.countP_congr
  intro t _
  simp only [Function.comp_apply, prepend, List.take_succ_cons, List.drop_succ_cons,
    ← List.map_drop, ← List.map_take, lift_preserves_order, extendTest]

theorem mul_sum (l : List Nat) (f g : Nat → Nat) (a b : Nat)
    (h : ∀ x, f x * a = g x * b) : (l.map f).sum*a = (l.map g).sum*b := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, h, ih]

/-- The event on the left can see the actual global ranks of its entries.
Even with that information, the suffix order is uniform. -/
theorem block_factor (k d : Nat) (P Q : Word → Bool) :
    count k d P Q * (orders k).length =
    count k d P (fun _ => true) * (orders k).countP Q := by
  induction d generalizing P with
  | zero =>
    by_cases hp : P [] = true
    · have h : count k 0 P Q = (orders k).countP Q := by
        unfold count
        apply List.countP_congr
        intro x hx
        simp [hp, st_order (mem_orders.mp hx)]
      rw [h, Nat.mul_comm]
      have h' : count k 0 P (fun _ => true) = (orders k).length := by
        apply List.countP_eq_length.mpr
        simp [hp]
      rw [h']
    · simp [count, hp]
  | succ d ih =>
    rw [count_step, count_step]
    exact mul_sum _ _ _ _ _ (fun x => ih (extendTest P x))

theorem st_reverse (w : Word) : st w.reverse = (st w).reverse := by
  simp only [st, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [(List.reverse_perm w).countP_eq]

theorem reverse_orders (k : Nat) :
    (orders k).Perm ((orders k).map List.reverse) := by
  have hn : ((orders k).map List.reverse).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (nodup_orders k)
    intro x y h e
    exact h (List.reverse_inj.mp e)
  apply (List.perm_ext_iff_of_nodup (nodup_orders k) hn).mpr
  intro w
  simp only [List.mem_map, mem_orders]
  constructor
  · intro h
    exact ⟨w.reverse, (List.reverse_perm w).trans h, List.reverse_reverse _⟩
  · rintro ⟨v,h,rfl⟩
    exact (List.reverse_perm v).trans h

theorem suffix_uniform (k d : Nat) (Q : Word → Bool) :
    (orders (k+d)).countP (fun w => Q (st (w.drop d))) * (orders k).length =
    (orders (k+d)).length * (orders k).countP Q := by
  simpa [count] using block_factor k d (fun _ => true) Q

theorem prefix_uniform (d k : Nat) (P : Word → Bool) :
    (orders (k+d)).countP (fun w => P (st (w.take d))) * (orders d).length =
    (orders (k+d)).length * (orders d).countP P := by
  have h := suffix_uniform d k (fun w => P w.reverse)
  rw [Nat.add_comm d k] at h
  have h₁ : (orders (k+d)).countP (fun w => P (st (w.take d))) =
      (orders (k+d)).countP (fun w => P (st (w.drop k)).reverse) := by
    rw [(reverse_orders (k+d)).countP_eq (fun w => P (st (w.take d))), List.countP_map]
    apply List.countP_congr
    intro t ht
    have hl : t.length = k+d := by simpa using (mem_orders.mp ht).length_eq
    simp [List.take_reverse, hl, st_reverse]
  have h₂ : (orders d).countP P = (orders d).countP (fun w => P w.reverse) := by
    rw [(reverse_orders d).countP_eq P, List.countP_map]
    rfl
  rw [h₁, h₂]
  exact h

def joint (d k : Nat) (P Q : Word → Bool) : Nat :=
  count k d (fun u => P (st u)) Q

/-- Independence in a uniform order, with denominators cleared. P and Q
are arbitrary predicates on the two standardized suborders. -/
theorem independent (d k : Nat) (P Q : Word → Bool) :
    joint d k P Q * (orders k).length * (orders d).length =
      (orders (k+d)).length * (orders d).countP P * (orders k).countP Q := by
  rw [joint, block_factor, Nat.mul_right_comm, ← prefix_uniform d k P]
  simp [count]

theorem const_sum (l : List Nat) (z : Nat) :
    (l.map (fun _ => z)).sum = l.length * z := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem size_step (k : Nat) : (orders (k+1)).length = (k+1)*(orders k).length := by
  rw [(all_orders k).length_eq, List.length_flatMap]
  simp only [expand, List.length_map, const_sum, List.length_range']

theorem st_of_map (w : Word) (f : Nat → Nat)
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x < y) :
    st (w.map f) = st w := by
  simp only [st, List.map_map]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, List.countP_map]
  congr 1
  apply List.countP_congr
  intro t ht
  simp [hf t ht z hz]

theorem window_st (w : Word) (k i : Nat) : window (st w) k i = window w k i := by
  let f := fun x => w.countP (fun y => y < x) + 1
  change st (((w.map f).drop i).take k) = st _
  rw [← List.map_drop, ← List.map_take]
  apply st_of_map
  intro x hx y hy
  have h₁ := List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have h₂ := List.mem_of_mem_drop (List.mem_of_mem_take hy)
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem h₂
  simpa only [st, List.getElem_map, f] using st_lt_iff w hu hv

def hit (a b w : Word) := w == a || w == b
def safe (k : Nat) (a b w : Word) : Bool :=
  (List.range (w.length+1-k)).all fun i => !hit a b (window w k i)

theorem safe_iff {k : Nat} {a b w : Word} :
    safe k a b w = true ↔ ∀ i, i+k ≤ w.length → hit a b (window w k i) = false := by
  simp only [safe, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩

theorem safe_prefix {k n : Nat} {a b w : Word} (h : n ≤ w.length) :
    safe k a b (st (w.take n)) = true ↔
      ∀ i, i+k ≤ n → hit a b (window w k i) = false := by
  rw [safe_iff, show (st (w.take n)).length = n by simp [st,Nat.min_eq_left h]]
  have hw : ∀ i, i+k ≤ n → window (st (w.take n)) k i = window w k i := by
    intro i hi
    rw [window_st, window, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rfl
  exact ⟨fun hp i hi => by rw [← hw i hi]; exact hp i hi,
         fun hp i hi => by rw [hw i hi]; exact hp i hi⟩

theorem cover (l : List Word) (P Q R : Word → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true ∨ R x = true) :
    l.countP P ≤ l.countP Q + l.countP R := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hb := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rename_i hp
      rcases hx hp with hq | hr
      · rw [ite_eq_left hq]; omega
      · rw [ite_eq_left hr]; omega
    · omega

theorem two_hits (k : Nat) (a b : Word) : (orders k).countP (hit a b) ≤ 2 := by
  have h := cover (orders k) (hit a b) (fun w => w == a) (fun w => w == b)
    (by simp [hit])
  rw [← List.count_eq_countP, ← List.count_eq_countP,
      (nodup_orders _).count, (nodup_orders _).count] at h
  split at h <;> split at h <;> omega

def previous (k j : Nat) (a b : Word) :=
  (orders (j+1)).countP fun w => safe k a b (st (w.take j))

theorem survival_cover (k j d : Nat) (hk : 1 ≤ k) (hd : k+d = j+1) (a b : Word) :
    previous k j a b ≤ (orders (j+1)).countP (safe k a b) +
      joint d k (safe k a b) (hit a b) := by
  unfold previous joint count
  rw [hd]
  apply cover
  intro w hw h
  have hl : w.length = j+1 := by simpa using (mem_orders.mp hw).length_eq
  have hp := (safe_prefix (by omega : j ≤ w.length)).mp h
  by_cases hh : hit a b (window w k d) = false
  · left
    apply safe_iff.mpr
    intro i hi
    by_cases h' : i = d
    · rw [h']; exact hh
    · exact hp i (by omega)
  · right
    apply Bool.and_eq_true _ _ |>.mpr
    constructor
    · apply (safe_prefix (by omega : d ≤ w.length)).mpr
      exact fun i hi => hp i (by omega)
    · have he : window w k d = st (w.drop d) := by
        rw [window, List.take_of_length_le (by rw [List.length_drop]; omega)]
      rw [← he]; simpa using hh

def prior (k d : Nat) (a b w : Word) :=
  (List.range d).all fun i => window w k i != a && window w k i != b

theorem prior_iff {k d : Nat} {a b w : Word} :
    prior k d a b w = true ↔ ∀ i < d, hit a b (window w k i) = false := by
  simp [prior,hit,List.all_eq_true]

theorem split_count (l : List Word) (P : Word → Bool) (g : Word → Word)
    {a b : Word} (hne : a ≠ b) :
    l.countP P = l.countP (fun w => P w && !hit a b (g w)) +
      l.countP (fun w => P w && g w == b) + l.countP (fun w => P w && g w == a) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.countP_cons]
    simp [hit] at ih
    by_cases h : g w = a
    · cases hw : P w <;> simp [h,hit,hne] <;> omega
    · by_cases h' : g w = b <;> cases hw : P w <;>
        simp [h,h',hit,hne.symm] <;> omega

theorem account (k j d : Nat) (hd : k+d = j+1) {a b : Word} (hne : a ≠ b) :
    previous k j a b = (orders (k+d)).countP (safe k a b) + wins k d a b +
      wins k d b a := by
  have hprev : previous k j a b = (orders (k+d)).countP (prior k d a b) := by
    unfold previous
    rw [← hd]
    apply List.countP_congr
    intro w hw
    have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
    rw [safe_prefix (by omega : j ≤ w.length), prior_iff]
    exact ⟨fun h i hi => h i (by omega),fun h i hi => h i (by omega)⟩
  rw [hprev, split_count _ _ (fun w => window w k d) hne, wins, wins,
    ending, ending, List.countP_filter, List.countP_filter]
  congr 1
  · congr 1
    apply List.countP_congr
    intro w hw
    have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
    rw [Bool.and_eq_true, Bool.not_eq_true', prior_iff, safe_iff]
    constructor
    · rintro ⟨hp,he⟩ i hi
      by_cases ht : i = d
      · rw [ht]; exact he
      exact hp i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h d (by omega)⟩
  · apply List.countP_congr
    intro w _
    simp [prior, List.all_eq_true, and_comm]

theorem exact_two {k : Nat} {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    (orders k).countP (hit a b) = 2 := by
  have h : ∀ l : List Word, l.countP (hit a b) =
      l.countP (fun w => w == a) + l.countP (fun w => w == b) := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.countP_cons]
      by_cases h : w = a
      · simp [hit,h,hne]; omega
      · by_cases h' : w = b <;> simp [hit,h,h',hne.symm] <;> omega
  rw [h, ← List.count_eq_countP, ← List.count_eq_countP, (nodup_orders _).count,
    (nodup_orders _).count, ite_eq_left ha, ite_eq_left hb]

theorem separated_count (l : List Word) (P Q R : Word → Bool)
    (h : ∀ w ∈ l, P w = true → Q w = true ∧ R w = false) :
    l.countP P + l.countP (fun w => Q w && R w) ≤ l.countP Q := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hc := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hw := h w (by simp)
    simp only [List.countP_cons]
    cases hp : P w <;> cases hq : Q w <;> cases hr : R w <;>
      simp [hp,hq,hr] at hw ⊢ <;> omega

theorem separated (k d : Nat) (a b : Word) :
    (orders (k+d)).countP (safe k a b) + joint d k (safe k a b) (hit a b) ≤
      (orders (k+d)).countP (fun w => safe k a b (st (w.take d))) := by
  apply separated_count
  intro w hw h
  have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
  have hs := safe_iff.mp h
  constructor
  · apply (safe_prefix (by omega : d ≤ w.length)).mpr
    exact fun i hi => hs i (by omega)
  · have he := hs d (by omega)
    rw [window, List.take_of_length_le (by rw [List.length_drop]; omega)] at he
    exact he

end Penney.Blocks
end

section

/-! Finite order probabilities and the survival estimates, with no independence hypothesis. -/
namespace Penney.TimeLaw
open Penney.Finite Penney.Blocks
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem cardinality (n : ℕ) : (orders n).length = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size_step, ih, Nat.factorial_succ]

def prob (n : ℕ) (p : Word → Bool) : K :=
  ((orders n).countP p : K) / (n.factorial : K)

def f (k : ℕ) (a b : Word) (n : ℕ) : K := prob n (safe k a b)

theorem fac (n : ℕ) : 0 < (n.factorial : K) := Nat.cast_pos.mpr (Nat.factorial_pos n)

theorem cross {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b = c / d ↔ a * d = c * b := by
  rw [le_antisymm_iff, div_le_div_iff₀ hb hd, div_le_div_iff₀ hd hb, le_antisymm_iff]

theorem normalized_previous (k j : ℕ) (a b : Word) :
    (previous k j a b : K) / ((j+1).factorial : K) = f k a b j := by
  have hh := prefix_uniform j 1 (safe k a b)
  rw [Nat.add_comm 1 j, cardinality, cardinality] at hh
  rw [f, prob, cross (fac _) (fac _), mul_comm _ ((j+1).factorial : K)]
  unfold previous
  exact_mod_cast hh

theorem normalized_joint (d k : ℕ) (P Q : Word → Bool) :
    (joint d k P Q : K) / ((k+d).factorial : K) = prob d P * prob k Q := by
  have hh := independent d k P Q
  simp only [cardinality] at hh
  rw [prob, prob, div_mul_div_comm, cross (fac _) (mul_pos (fac _) (fac _))]
  rw [mul_comm (d.factorial : K), ← mul_assoc, mul_comm _ ((k+d).factorial : K),
      ← mul_assoc]
  exact_mod_cast hh

theorem early (k n : ℕ) (a b : Word) (hn : n < k) : f (K := K) k a b n = 1 := by
  have h : (orders n).countP (safe k a b) = (orders n).length := by
    apply List.countP_eq_length.mpr
    intro w hw
    have hl : w.length = n := by simpa using (mem_orders.mp hw).length_eq
    exact safe_iff.mpr (fun i hi => by omega)
  rw [f, prob, h, cardinality, div_self (fac n).ne']

theorem step (k : ℕ) (a b : Word) (hk : 1 ≤ k) (j : ℕ) :
    f k a b j - (2/(k.factorial : K))*f k a b (j+1-k) ≤ f k a b (j+1) := by
  have hf : 0 ≤ f (K := K) k a b (j+1-k) :=
    div_nonneg (Nat.cast_nonneg _) (fac _).le
  by_cases h : j+1 < k
  · rw [early k j a b (by omega), early k (j+1) a b h]
    exact sub_le_self _ (mul_nonneg (div_nonneg (by norm_num) (fac _).le) hf)
  let d := j+1-k
  have hd : k+d = j+1 := by omega
  have hv : (previous k j a b : K) ≤ ((orders (j+1)).countP (safe k a b) : K) +
      (joint d k (safe k a b) (hit a b) : K) := by
    exact_mod_cast survival_cover k j d hk hd a b
  have hc := div_le_div_of_nonneg_right hv (fac (K := K) (j+1)).le
  have hj := normalized_joint (K := K) d k (safe k a b) (hit a b)
  rw [hd] at hj
  rw [normalized_previous, add_div, hj] at hc
  have ht : prob (K := K) k (hit a b) ≤ 2/(k.factorial : K) :=
    div_le_div_of_nonneg_right (by exact_mod_cast two_hits k a b) (fac _).le
  rw [sub_le_iff_le_add, mul_comm]
  exact le_trans hc (add_le_add_right (mul_le_mul_of_nonneg_left ht hf) _)

theorem survival (k : ℕ) (a b : Word) (hk : 5 ≤ k) (n : ℕ) :
    0 < f (K := K) k a b n ∧
      ∀ i ≤ n, f k a b i ≤ (1+4/(k.factorial : K))^(n-i)*f k a b n :=
  Penney.Survival.prefix_ratios hk (f k a b) (early k 0 a b (by omega))
    (step k a b (by omega)) n

def mass (k : ℕ) (a b : Word) (d : ℕ) : K :=
  (wins k d a b : K) / ((k+d).factorial : K)

theorem first_loss (k d : ℕ) (hk : 1 ≤ k) {a b : Word} (hne : a ≠ b) :
    f (K := K) k a b (k-1+d) - f k a b (k+d) =
      mass k a b d + mass k b a d := by
  have he : k+d = k-1+d+1 := by omega
  rw [← normalized_previous, account k _ d he hne]
  conv => lhs; lhs; rhs; rw [← he]
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div, f, prob, mass, mass]
  ring

theorem normalized_prefix (k d : ℕ) (P : Word → Bool) :
    (((orders (k+d)).countP fun w => P (st (w.take d))) : K) /
      ((k+d).factorial : K) = prob d P := by
  have hh := prefix_uniform d k P
  simp only [cardinality] at hh
  rw [prob, cross (fac _) (fac _), mul_comm _ ((k+d).factorial : K)]
  exact_mod_cast hh

theorem block_loss {k : ℕ} {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (d : ℕ) :
    f k a b d * (2 / (k.factorial : K)) ≤ f k a b d - f k a b (k+d) := by
  have h : ((orders (k+d)).countP (safe k a b) : K) +
      (joint d k (safe k a b) (hit a b) : K) ≤
      ((orders (k+d)).countP (fun w => safe k a b (st (w.take d))) : K) := by
    exact_mod_cast separated k d a b
  have hc := div_le_div_of_nonneg_right h (fac (K := K) (k+d)).le
  have ht : prob (K := K) k (hit a b) = 2/(k.factorial : K) := by
    rw [prob,exact_two ha hb hne,Nat.cast_ofNat]
  rw [add_div, normalized_joint, normalized_prefix, ht] at hc
  rw [le_sub_iff_add_le, add_comm]
  exact hc

end Penney.TimeLaw
end

section

/-! Infinite race totals obtained from finite standardized orders. -/
namespace Penney.Totals
open Penney.Finite Penney.TimeLaw

noncomputable def total (k : ℕ) (a b : Word) : ℝ := ∑' d, mass k a b d
noncomputable def duration (k : ℕ) (a b : Word) : ℝ := ∑' j, f k a b j
noncomputable def weight (k : ℕ) (a b : Word) : ℝ := (k.factorial : ℝ) / duration k a b * total k a b

theorem f_nonneg (k : ℕ) (a b : Word) (n : ℕ) : 0 ≤ f (K := ℝ) k a b n :=
  div_nonneg (Nat.cast_nonneg _) (fac _).le

theorem mass_nonneg (k : ℕ) (a b : Word) (n : ℕ) : 0 ≤ mass (K := ℝ) k a b n :=
  div_nonneg (Nat.cast_nonneg _) (fac _).le

theorem symmetric (k : ℕ) (a b : Word) : f (K := ℝ) k b a = f k a b := by
  funext n
  unfold f prob
  congr 2
  apply List.countP_congr
  intro w _
  simp [Blocks.safe_iff, Blocks.hit, and_comm]

theorem finite_duration {k : ℕ} {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    Summable (f (K := ℝ) k a b) := by
  let u := f (K := ℝ) k a b
  let t := 2 / (k.factorial : ℝ)
  have ht : 0 < t := div_pos (by norm_num) (fac _)
  apply summable_of_sum_range_le (f_nonneg k a b) (c := (∑ i ∈ Finset.range k, u i) / t)
  intro n
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun i _ => block_loss ha hb hne i)) ?_
  rw [Finset.sum_sub_distrib]
  have he := Finset.sum_range_add u k n
  rw [Nat.add_comm k n, Finset.sum_range_add] at he
  have hp : 0 ≤ ∑ i ∈ Finset.range k, u (n+i) :=
    Finset.sum_nonneg fun i _ => f_nonneg k a b _
  change (∑ i ∈ Finset.range n, u i) - (∑ i ∈ Finset.range n, u (k+i)) ≤ _
  linarith

theorem delay {u : ℕ → ℝ} (hu : Summable u) (j : ℕ) :
    Summable (fun d => u (j+d)) := by
  simpa only [Nat.add_comm j] using (summable_nat_add_iff j).mpr hu

theorem finite_mass {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    Summable (mass (K := ℝ) k a b) := by
  apply Summable.of_nonneg_of_le (mass_nonneg k a b) _ (delay (finite_duration ha hb hne) (k-1))
  intro d
  have h := first_loss (K := ℝ) k d hk hne
  have h₁ := f_nonneg k a b (k+d)
  have h₂ := mass_nonneg k b a d
  linarith

theorem exhaustive {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    total k a b + total k b a = 1 := by
  let g := fun d => f (K := ℝ) k a b (k-1+d)
  have hg : Summable g := delay (finite_duration ha hb hne) _
  have hgs := (summable_nat_add_iff 1).mpr hg
  have he : ∀ i, mass (K := ℝ) k a b i + mass k b a i = g i - g (i+1) := by
    intro i
    unfold g
    rw [← first_loss k i hk hne, show k-1+(i+1) = k+i by omega]
  have h0 : g 0 = 1 := early k _ a b (by omega)
  rw [total, total, ← (finite_mass hk ha hb hne).tsum_add (finite_mass hk hb ha hne.symm),
      tsum_congr he, hg.tsum_sub hgs]
  linarith [hg.tsum_eq_zero_add]

theorem total_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    0 < total k a b := by
  apply (finite_mass hk ha hb hne).tsum_pos (mass_nonneg k a b) 0
  rw [mass, FirstHit.initial_mass (mem_orders.mp hb)]
  exact div_pos (by simp) (fac _)

theorem duration_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    0 < duration k a b := by
  apply (finite_duration ha hb hne).tsum_pos (f_nonneg k a b) 0
  rw [early k 0 a b hk]
  exact zero_lt_one

theorem weight_pos {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    0 < weight k a b :=
  mul_pos (div_pos (fac _) (duration_pos hk ha hb hne)) (total_pos hk ha hb hne)

theorem normalized {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    total k a b = weight k a b / (weight k b a + weight k a b) := by
  have hd : duration k b a = duration k a b := by rw [duration,duration,symmetric k a b]
  have hp := div_pos (fac k) (duration_pos hk ha hb hne)
  rw [weight, weight, hd, ← mul_add, exhaustive hk hb ha hne.symm, mul_one,
    mul_div_cancel_left₀ _ hp.ne']

theorem compare_games {k : ℕ} {a b c d : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hab : a ≠ b)
    (hc : c ∈ orders k) (hd : d ∈ orders k) (hcd : c ≠ d) :
    total k c d < total k a b ↔
      0 < weight k a b * weight k d c - weight k c d * weight k b a := by
  rw [normalized hk ha hb hab, normalized hk hc hd hcd]
  exact ratio_iff (add_pos (weight_pos hk hb ha hab.symm) (weight_pos hk ha hb hab))
    (add_pos (weight_pos hk hd hc hcd.symm) (weight_pos hk hc hd hcd))

theorem load_to_total {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b)
    (hload : load k b a < load k a b)
    (hlate : ∀ d, 2 ≤ d → wins k d b a ≤ wins k d a b) :
    1 / 2 < total k a b := by
  have ho : wins k 1 b a < wins k 1 a b := by
    have := FirstHit.one_step_all (mem_orders.mp ha) (mem_orders.mp hb) hne
    omega
  have h : ∀ d, mass (K := ℝ) k b a d ≤ mass k a b d := by
    intro d
    apply div_le_div_of_nonneg_right _ (fac _).le
    apply Nat.cast_le.mpr
    match d with
    | 0 => rw [FirstHit.initial_mass (mem_orders.mp ha), FirstHit.initial_mass (mem_orders.mp hb)]
    | 1 => exact ho.le
    | d+2 => exact hlate _ (by omega)
  have hs : mass (K := ℝ) k b a 1 < mass k a b 1 :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr ho) (fac _)
  have ht : total k b a < total k a b :=
    (finite_mass hk hb ha hne.symm).tsum_lt_tsum h hs (finite_mass hk ha hb hne)
  linarith [exhaustive hk ha hb hne]

end Penney.Totals
end

section

/-! A direct count of one-step overlaps by deleting the final observation. -/
namespace Penney.Shift
open Penney.FirstHit Penney.Blocks Penney.Finite

def collapse (l r : Nat) := if r ≤ l then r else r-1

theorem insert_delete (l r x : Nat) :
    liftRank (liftRank r l) (liftRank (collapse l r) x) = liftRank r (liftRank l x) := by
  unfold liftRank collapse
  repeat' first | split | omega

theorem insert_first (l r : Nat) :
    liftRank (liftRank r l) (collapse l r) = r := by
  unfold liftRank collapse
  repeat' first | split | omega

theorem multiplicities {l k : Nat} (hl : l ∈ List.range' 1 k) :
    ((List.range' 1 (k+1)).map (collapse l)).Perm (l :: List.range' 1 k) := by
  have hp := prepend_perm (List.Perm.refl (List.range' 1 k))
    (show l ∈ List.range' 1 (k+1) from range_iff.mpr (by have := range_iff.mp hl; omega))
  have h := hp.symm.map (collapse l)
  have hi : collapse l ∘ liftRank l = id := by
    funext x
    simp only [Function.comp_apply, id_eq, collapse, liftRank]
    repeat' first | split | omega
  simpa only [prepend,List.map_cons,List.map_map,hi,List.map_id,
    show collapse l l = l by simp [collapse]] using h

theorem rotate_last {t : Word} {l k : Nat}
    (hp : (t ++ [l]).Perm (List.range' 1 k)) : (l :: t).Perm (List.range' 1 k) := by
  exact (List.perm_append_comm (l₁ := [l])).trans hp

theorem prefix_step {t : Word} {l k r : Nat}
    (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) (hr : r ∈ List.range' 1 (k+1+1)) :
    window (prepend (t ++ [l]) r) (k+1) 0 = prepend (st t) (collapse l r) := by
  have ht : t.length = k := by simpa using hp.length_eq
  have hm := (List.cons.inj (reconstruct (rotate_last hp))).2
  have hq : (r :: t.map (liftRank r) ++ [liftRank r l]).Perm (List.range' 1 (k+1+1)) := by
    simpa [prepend] using prepend_perm hp hr
  have he := (List.cons.inj (reconstruct (rotate_last hq))).2
  have hlen : (r :: t.map (liftRank r)).length = k+1 := by simp [ht]
  rw [window, prepend, List.drop_zero, List.map_append, List.map_singleton,
      ← List.cons_append, ← hlen, List.take_left]
  have ht' : (prepend (st t) (collapse l r)).map (liftRank (liftRank r l)) =
      r :: t.map (liftRank r) := by
    rw [prepend, List.map_cons, insert_first, List.map_map]
    congr 1
    conv => rhs; rw [← hm, List.map_map]
    exact List.map_congr_left (fun x _ => insert_delete l r x)
  exact (undo (liftRank r l) _).symm.trans (by rw [he, ← ht', undo])

theorem table {t : Word} {l k : Nat}
    (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) :
    ((ending (k+1) 1 (t ++ [l])).map (fun w => window w (k+1) 0)).Perm
      ((l :: List.range' 1 (k+1)).map (prepend (st t))) := by
  have h := (ending_prepend hp).map (fun w => window w (k+1) 0)
  have hl := hp.mem_iff.mp (show l ∈ t ++ [l] by simp)
  apply h.trans
  apply List.Perm.trans _ ((multiplicities hl).map (prepend (st t)))
  rw [List.map_map, List.map_map]
  exact List.Perm.of_eq (List.map_congr_left (fun r hr => prefix_step hp hr))

theorem base_nodup (t : Word) (k : Nat) :
    ((List.range' 1 k).map (prepend (st t))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_range' 1)
  exact fun h he => h (List.cons.inj he).1

theorem overlap_formula {t : Word} {l k : Nat}
    (hp : (t ++ [l]).Perm (List.range' 1 (k+1))) (b : Word) :
    overlap (k+1) b (t ++ [l]) =
      (if b ∈ (List.range' 1 (k+1)).map (prepend (st t)) then 1 else 0) +
      (if b = l :: t then 1 else 0) := by
  have h := (table hp).countP_eq (fun s => s == b)
  rw [List.countP_map, List.map_cons, reconstruct (rotate_last hp),
      List.countP_cons, ← List.count_eq_countP, (base_nodup _ _).count] at h
  simp only [beq_iff_eq, eq_comm (a := l :: t)] at h
  exact h

def reply (a : Word) (r : Nat) := prepend (st a.dropLast) r

theorem decompose {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) :
    ∃ t l, a = t ++ [l] := by
  have hl : a.length = k := by simpa using (mem_orders.mp ha).length_eq
  cases h : a.reverse with
  | nil => simp at h; simp [h] at hl; omega
  | cons l t => exact ⟨t.reverse,l,by simpa using congrArg List.reverse h⟩

theorem rotate_eq (t : Word) (l : Nat) : rotate (t ++ [l]) = l :: t := by
  rw [rotate, List.length_append, List.length_singleton,Nat.add_sub_cancel,List.drop_left,
      List.take_left]
  rfl

theorem rotation_reply {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) :
    rotate a ∈ orders k ∧ ∃ l ∈ List.range' 1 k, a.getLast? = some l ∧ reply a l = rotate a := by
  obtain ⟨t,l,rfl⟩ := decompose ha hk
  cases k with
  | zero => omega
  | succ k =>
    have hp := mem_orders.mp ha
    rw [rotate_eq]
    exact ⟨mem_orders.mpr (rotate_last hp),l,hp.mem_iff.mp (by simp),
      List.getLast?_concat,by rw [reply,List.dropLast_concat,reconstruct (rotate_last hp)]⟩

theorem count_all {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) :
    overlap k b a = (if b ∈ (List.range' 1 k).map (reply a) then 1 else 0) +
      (if b = rotate a then 1 else 0) := by
  obtain ⟨t,l,rfl⟩ := decompose ha hk
  cases k with
  | zero => omega
  | succ k =>
    rw [overlap_formula (mem_orders.mp ha), rotate_eq, show reply (t ++ [l]) =
      prepend (st t) by funext r; rw [reply, List.dropLast_concat]]

theorem positive_iff {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) :
    0 < overlap k b a ↔ ∃ r ∈ List.range' 1 k, reply a r = b := by
  rw [count_all ha hk, ← List.mem_map]
  have hr : rotate a ∈ (List.range' 1 k).map (reply a) := by
    obtain ⟨l,hl,_,hr⟩ := (rotation_reply ha hk).2
    exact List.mem_map.mpr ⟨l,hl,hr⟩
  by_cases he : b = rotate a
  · simp [he,hr]
  · split <;> simp_all

theorem double_iff {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k) (b : Word) :
    overlap k b a = 2 ↔ b = rotate a := by
  rw [count_all ha hk]
  have hr : rotate a ∈ (List.range' 1 k).map (reply a) := by
    obtain ⟨l,hl,_,hr⟩ := (rotation_reply ha hk).2
    exact List.mem_map.mpr ⟨l,hl,hr⟩
  by_cases he : b = rotate a
  · simp [he, hr]
  · rw [ite_eq_right he]; split <;> simp [he]

theorem not_rotation {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 2 ≤ k) :
    a ≠ rotate a := by
  obtain ⟨t,l,rfl⟩ := decompose ha (by omega)
  have hp := mem_orders.mp ha
  have hn := (List.nodup_cons.mp ((rotate_last hp).symm.nodup (List.nodup_range' 1))).1
  rw [rotate_eq]
  cases t with
  | nil => have h : 1 = k := by simpa using hp.length_eq
           omega
  | cons y t =>
    intro h
    have he : y = l := (List.cons.inj h).1
    exact hn (by simp [he])

theorem single_bound {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k)
    {b : Word} (h : b ≠ rotate a) : overlap k b a ≤ 1 := by
  rw [count_all ha hk, ite_eq_right h]
  split <;> decide

theorem val_at {w : Word} {i : Nat} (hi : i < w.length) : w[i]! = w[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem compatible {a b : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k)
    (h : 0 < overlap k b a) {i j : Nat} (hi : i+1 < k) (hj : j+1 < k) :
    b[i+1]! < b[j+1]! ↔ a[i]! < a[j]! := by
  obtain ⟨r,_,rfl⟩ := (positive_iff ha hk b).mp h
  have hl : a.length = k := by simpa using (mem_orders.mp ha).length_eq
  have hi' : i < a.dropLast.length := by rw [List.length_dropLast]; omega
  have hj' : j < a.dropLast.length := by rw [List.length_dropLast]; omega
  rw [reply, prepend, List.getElem!_cons_succ,List.getElem!_cons_succ,
      val_at (by simp [st]; omega),val_at (by simp [st]; omega),
      List.getElem_map,List.getElem_map, lift_lt, st_lt_iff a.dropLast hi' hj',
      List.getElem_dropLast, List.getElem_dropLast, val_at (by omega),val_at (by omega)]

theorem adjacent {a : Word} {k : Nat} (ha : a ∈ orders k) (h : 0 < overlap k a a)
    (i : Nat) (hi : i+1 < k) :
    a[i]! < a[i+1]! ↔ a[0]! < a[1]! := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (compatible ha (by omega) h (by omega : i+1 < k) hi).trans (ih (by omega))

theorem monotone {a : Word} {k : Nat} (ha : a ∈ orders k) (h : 0 < overlap k a a)
    (i j : Nat) (hij : i < j) (hj : j < k) :
    a[i]! < a[j]! ↔ a[0]! < a[1]! := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact adjacent ha h i hj
    have hp := ih (by omega) (by omega)
    have hq := adjacent ha h j hj
    omega

theorem split_last {a : Word} (h : 1 ≤ a.length) : ∃ t l, a = t ++ [l] := by
  cases he : a.reverse with
  | nil => simp at he; simp [he] at h
  | cons l t => exact ⟨t.reverse,l,by simpa using congrArg List.reverse he⟩

theorem double_rotation {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    a ≠ rotate (rotate a) := by
  obtain ⟨t,l,rfl⟩ := decompose ha (by omega)
  have ht : t.length + 1 = k := by simpa using (mem_orders.mp ha).length_eq
  obtain ⟨u,x,rfl⟩ := split_last (a := t) (by omega)
  have hn := (mem_orders.mp ha).symm.nodup (List.nodup_range' 1)
  rw [rotate_eq, ← List.cons_append, rotate_eq]
  cases u with
  | nil => simp at ht; omega
  | cons y u =>
    intro he
    have hy : y = x := (List.cons.inj he).1
    simp [hy] at hn

theorem exclusive {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k)
    (h : 0 < overlap k (rotate a) (rotate a)) : overlap k a (rotate a) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hr := (rotation_reply ha (by omega)).1
  have hc := compatible hr (by omega) (Nat.pos_of_ne_zero hn)
    (i := k-3) (j := k-2) (by omega) (by omega)
  have hm := monotone hr h (k-3) (k-2) (by omega) (by omega)
  have hm' := monotone hr h 0 (k-1) (by omega) (by omega)
  obtain ⟨t,l,rfl⟩ := decompose ha (by omega)
  have ht : t.length+1 = k := by simpa using (mem_orders.mp ha).length_eq
  obtain ⟨u,x,rfl⟩ := split_last (a := t) (by omega)
  have hu : u.length = k-2 := by simp at ht; omega
  have hne : l ≠ x := by
    rw [rotate_eq] at hr
    have hd := (mem_orders.mp hr).symm.nodup (List.nodup_range' 1)
    simpa using (show l ≠ x from fun he => (List.nodup_cons.mp hd).1 (by simp [he]))
  have last : ∀ (v : Word) (z : Nat), (v ++ [z])[v.length]! = z := by
    intro v z
    rw [val_at (by simp),List.getElem_append_right (by omega)]
    simp
  rw [rotate_eq] at hm hm' hc
  rw [List.getElem!_cons_zero] at hm
  rw [List.getElem!_cons_zero,show k-1 = u.length+1 by omega,
      List.getElem!_cons_succ,last] at hm'
  rw [show k-2+1 = (u ++ [x]).length by simp;omega, last,
    show k-3+1 = u.length by omega, val_at (by simp), List.getElem_append_left (by simp),
    ← val_at, last] at hc
  omega

theorem rotation_advantage {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    load k (rotate a) a < load k a (rotate a) := by
  have hr := (rotation_reply ha (by omega)).1
  have hd := (double_iff ha (by omega) (rotate a)).mpr rfl
  have hm := single_bound hr (by omega) (not_rotation hr (by omega))
  have hc := single_bound hr (by omega) (double_rotation ha hk)
  unfold load
  by_cases h : 0 < overlap k (rotate a) (rotate a)
  · have := exclusive ha hk h
    omega
  · omega

theorem reply_valid {a : Word} {k r : Nat} (ha : a ∈ orders k)
    (hr : r ∈ List.range' 1 k) : reply a r ∈ orders k := by
  have hk : 1 ≤ k := by have := range_iff.mp hr; omega
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨t,l,rfl⟩ := decompose ha hk
    have hp := rotate_last (mem_orders.mp ha)
    have hm := (all_orders k).mem_iff.mp (mem_orders.mpr hp)
    obtain ⟨s,_,hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hw
    have ht := congrArg st (List.cons.inj he).2
    rw [st_lift (mem_orders.mp hv)] at ht
    rw [reply,List.dropLast_concat,← ht]
    exact mem_orders.mpr (prepend_perm (mem_orders.mp hv) hr)

theorem one_or_two {a b : Word} {k : Nat} (ha : a ∈ orders k) (hk : 1 ≤ k)
    (hb : 0 < overlap k b a) :
    overlap k b a = if b.head? = a.getLast? then 2 else 1 := by
  obtain ⟨l,_,hl,hr⟩ := (rotation_reply ha hk).2
  obtain ⟨r,_,rfl⟩ := (positive_iff ha hk b).mp hb
  have he : (reply a r).head? = some r := rfl
  rw [he,hl]
  by_cases h : r = l
  · rw [h, ite_eq_left rfl]
    exact (double_iff ha hk _).mpr hr
  · have hn : reply a r ≠ rotate a := by
      rw [← hr]
      exact fun e => h (List.cons.inj e).1
    rw [ite_eq_right (by simpa using h : some r ≠ some l)]
    have := single_bound ha hk hn
    omega

theorem rotation_first {a : Word} {k : Nat} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    wins k 1 (rotate a) a < wins k 1 a (rotate a) ∧ exceptional a (rotate a) = false := by
  have hp := (rotation_reply ha (by omega)).1
  have hc := one_step_all (mem_orders.mp ha) (mem_orders.mp hp) (not_rotation ha (by omega))
  have hd := rotation_advantage ha hk
  constructor
  · omega
  · cases he : exceptional a (rotate a) with
    | false => rfl
    | true =>
      simp [exceptional] at he
      rcases he with (((⟨rfl,h⟩ | ⟨rfl,h⟩) | ⟨rfl,h⟩) | ⟨rfl,h⟩) <;>
        exact False.elim ((by decide : ¬_) h)

end Penney.Shift
end

section

/-! Complementation of each global rank and each standardized window. -/
namespace Penney.Complement
open Penney.Finite Penney.FirstHit

def flip (n : Nat) (w : Word) := w.map (fun x => n+1-x)

theorem involution {n : Nat} {w : Word} (hw : w ∈ orders n) : flip n (flip n w) = w := by
  rw [flip,flip,List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro x hx
  have := range_iff.mp ((mem_orders.mp hw).mem_iff.mp hx)
  simp only [Function.comp_apply,id_eq]
  omega

theorem valid {n : Nat} {w : Word} (hw : w ∈ orders n) : flip n w ∈ orders n := by
  have hp := mem_orders.mp hw
  have hm : ∀ x, x ∈ w ↔ 1 ≤ x ∧ x ≤ n := fun x => hp.mem_iff.trans range_iff
  have hn : (flip n w).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (hp.symm.nodup (List.nodup_range' 1))
    intro x y hx hy hne he
    have := (hm x).mp hx
    have := (hm y).mp hy
    omega
  apply mem_orders.mpr
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_range' 1)).mpr
  intro x
  rw [flip, List.mem_map,range_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have := (hm y).mp hy
    omega
  · intro h
    exact ⟨n+1-x,(hm _).mpr (by omega),by omega⟩

theorem sides (w : Word) (x : Nat) :
    w.countP (fun y => y < x) + w.countP (fun y => x < y) +
      w.countP (fun y => y == x) = w.length := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [List.countP_cons,decide_eq_true_eq,beq_iff_eq,List.length_cons]
    split <;> split <;> split <;> omega

theorem standardize {n : Nat} {w : Word} (hw : w.Nodup) (hb : ∀ z ∈ w, z ≤ n) :
    st (flip n w) = flip w.length (st w) := by
  simp only [st,flip,List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,List.countP_map]
  have h : ((fun z => decide (z < n+1-x)) ∘ (fun y => n+1-y)) =
      (fun y => decide (n+1-y < n+1-x)) := rfl
  rw [h]
  have he : w.countP (fun y => n+1-y < n+1-x) = w.countP (fun y => x < y) := by
    apply List.countP_congr
    intro y hy
    have := hb x hx
    have := hb y hy
    simp only [decide_eq_true_eq]
    omega
  have hc := sides w x
  rw [← List.count_eq_countP, hw.count, ite_eq_left hx] at hc
  omega

theorem window_flip {n k i : Nat} {w : Word} (hw : w ∈ orders n) (hi : i+k ≤ n) :
    window (flip n w) k i = flip k (window w k i) := by
  have hp := mem_orders.mp hw
  have hl : w.length = n := by simpa using hp.length_eq
  have hd := (hp.symm.nodup (List.nodup_range' 1)).sublist (List.drop_sublist i w)
  have ht := hd.sublist (List.take_sublist k _)
  have he := standardize (n := n) ht (fun z hz =>
    (range_iff.mp (hp.mem_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz)))).2)
  rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)] at he
  simpa only [flip,window,List.map_drop,List.map_take] using he

theorem to_winner {k d : Nat} {w a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hw : w ∈ winnerOrders k d a b) :
    flip (k+d) w ∈ winnerOrders k d (flip k a) (flip k b) := by
  obtain ⟨hp,he,hs⟩ := mem_winnerOrders.mp hw
  have hm := mem_orders.mpr hp
  refine mem_winnerOrders.mpr ⟨mem_orders.mp (valid hm),?_,?_⟩
  · rw [window_flip hm (by omega), he]
  · intro i hi
    have h := window_flip (valid hm) (show i+k ≤ k+d by omega)
    rw [involution hm] at h
    constructor
    · intro ht
      rw [ht,involution ha] at h
      exact (hs i hi).1 h
    · intro ht
      rw [ht,involution hb] at h
      exact (hs i hi).2 h

theorem winner_table {k : Nat} {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (d : Nat) :
    ((winnerOrders k d a b).map (flip (k+d))).Perm
      (winnerOrders k d (flip k a) (flip k b)) := by
  have hm : ∀ w ∈ winnerOrders k d a b, flip (k+d) (flip (k+d) w) = w :=
    fun _ hw => involution (mem_orders.mpr (mem_winnerOrders.mp hw).1)
  have hn : ((winnerOrders k d a b).map (flip (k+d))).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nodup_winnerOrders _ _ _ _)
    intro x y hx hy hne he
    exact hne ((hm x hx).symm.trans (by rw [he,hm y hy]))
  apply (List.perm_ext_iff_of_nodup hn (nodup_winnerOrders _ _ _ _)).mpr
  intro w
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact to_winner ha hb hu
  · intro hw
    have h := to_winner (valid ha) (valid hb) hw
    rw [involution ha, involution hb] at h
    exact ⟨_,h,involution (mem_orders.mpr (mem_winnerOrders.mp hw).1)⟩

theorem wins_at_every_time {k : Nat} {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (d : Nat) :
    wins k d (flip k a) (flip k b) = wins k d a b := by
  rw [wins_eq_length, wins_eq_length, ← (winner_table ha hb d).length_eq,List.length_map]

end Penney.Complement
end

section

/-! The survival sum is the first moment of the finite-order stopping law. -/
namespace Penney.Duration
open Penney.Finite Penney.TimeLaw Penney.Totals Penney.Complement

noncomputable def stop (k : ℕ) (a b : Word) (d : ℕ) : ℝ :=
  mass k a b d + mass k b a d

noncomputable def tail (k : ℕ) (a b : Word) (j d : ℕ) : ℝ :=
  if j < k+d then stop k a b d else 0

theorem nonnegative (k : ℕ) (a b : Word) (j d : ℕ) : 0 ≤ tail k a b j d := by
  unfold tail
  split
  · exact add_nonneg (mass_nonneg ..) (mass_nonneg ..)
  · exact le_rfl

theorem tail_finite {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) :
    Summable (tail k a b j) := by
  apply Summable.of_nonneg_of_le (nonnegative k a b j) _
    ((finite_mass hk ha hb hne).add (finite_mass hk hb ha hne.symm))
  intro d
  unfold tail
  split
  · exact le_rfl
  · exact add_nonneg (mass_nonneg ..) (mass_nonneg ..)

theorem tail_identity {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) :
    f k a b j = ∑' d, tail k a b j d := by
  induction j with
  | zero =>
    have ht : ∀ d, tail k a b 0 d = mass k a b d + mass k b a d :=
      fun d => ite_eq_left (by omega : 0 < k+d)
    rw [early k 0 a b hk,tsum_congr ht,
      (finite_mass hk ha hb hne).tsum_add (finite_mass hk hb ha hne.symm)]
    exact (exhaustive hk ha hb hne).symm
  | succ j ih =>
    by_cases hl : j+1 < k
    · have he : ∀ d, tail k a b (j+1) d = tail k a b j d := by
        intro d
        rw [tail,tail,ite_eq_left (by omega),ite_eq_left (by omega)]
      rw [tsum_congr he, ← ih, early k (j+1) a b hl, early k j a b (by omega)]
    let m := j+1-k
    have hm : k+m = j+1 := by omega
    have h := first_loss (K := ℝ) k m hk hne
    rw [show k-1+m = j by omega,hm] at h
    have hs := (tail_finite hk ha hb hne j).tsum_eq_add_tsum_ite m
    have he : ∀ d, (if d = m then 0 else tail k a b j d) = tail k a b (j+1) d := by
      intro d
      unfold tail
      split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
    have ht : tail k a b j m = mass k a b m + mass k b a m := by
      rw [tail,ite_eq_left (by omega)]; rfl
    rw [tsum_congr he,ht,← ih] at hs
    linarith

theorem column (k : ℕ) (a b : Word) (d : ℕ) :
    (∑' j, tail k a b j d) = ((k+d : ℕ) : ℝ) * stop k a b d := by
  rw [tsum_eq_sum (s := Finset.range (k+d))]
  · have h : ∀ j ∈ Finset.range (k+d), tail k a b j d = stop k a b d := by
      intro j hj
      exact ite_eq_left (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl h, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · intro j hj
    exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h))

theorem first_moment {k : ℕ} {a b : Word} (hk : 1 ≤ k)
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    Summable (fun d => ((k+d : ℕ) : ℝ) * stop k a b d) ∧
    duration k a b = ∑' d, ((k+d : ℕ) : ℝ) * stop k a b d := by
  have hs : Summable (Function.uncurry (tail k a b)) := by
    apply (summable_prod_of_nonneg (fun p => nonnegative k a b p.1 p.2)).mpr
    exact ⟨tail_finite hk ha hb hne, (finite_duration ha hb hne).congr (tail_identity hk ha hb hne)⟩
  constructor
  · exact hs.prod_symm.prod.congr (column k a b)
  · rw [duration,tsum_congr (tail_identity hk ha hb hne),← hs.tsum_comm,tsum_congr (column k a b)]

theorem total_flip {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) :
    total k (flip k a) (flip k b) = total k a b := by
  exact tsum_congr (fun d => by rw [mass,mass,wins_at_every_time ha hb])

end Penney.Duration
end

section

/-! Strict order chambers for a finite iid sample with any atomless real law. -/
namespace Penney.IID
open MeasureTheory Filter Set

noncomputable def sample (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => μ)

def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | StrictMono (x ∘ σ)}

theorem no_tie (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    {n : ℕ} {i j : Fin (n+1)} (hij : i ≠ j) :
    ∀ᵐ x ∂sample μ (n+1), x i ≠ x j := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have he : ∀ᵐ z ∂μ.prod (sample μ n), z.1 ≠ z.2 t := by
    unfold sample
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · have ht : Measurable (fun y : Fin n → ℝ => y t) := measurable_pi_apply t
      exact (measurableSet_eq_fun measurable_fst (ht.comp measurable_snd)).compl
    · apply Eventually.of_forall
      intro x
      have hx : ∀ᵐ y ∂μ, x ≠ y := by
        rw [ae_iff]
        simpa [eq_comm (a := x)] using hn x
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := t)).eventually hx
  exact (measurePreserving_piFinSuccAbove (fun _ => μ) i).quasiMeasurePreserving.ae he

theorem no_ties (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) (n : ℕ) :
    ∀ᵐ x ∂sample μ n, Function.Injective x := by
  cases n with
  | zero => exact Eventually.of_forall fun _ i _ _ => Fin.elim0 i
  | succ n =>
    have h : ∀ᵐ x ∂sample μ (n+1), ∀ i j, x i = x j → i = j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases he : i = j
      · exact Eventually.of_forall fun _ _ => he
      · exact (no_tie μ hn he).mono fun _ hn he => False.elim (hn he)
    exact h.mono fun _ hx _ _ he => hx _ _ he

theorem measurable {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet (chamber σ) := by
  have he : chamber σ = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      {x : Fin n → ℝ | x (σ i) < x (σ j)} := by
    ext x
    simp only [chamber,mem_ofPred_eq,mem_iInter]
    exact ⟨fun hx i j h => hx h, fun hx _ _ h => hx _ _ h⟩
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem unique {n : ℕ} {x : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}
    (hs : x ∈ chamber σ) (ht : x ∈ chamber τ) : σ = τ := by
  change StrictMono (x ∘ σ) at hs
  change StrictMono (x ∘ τ) at ht
  have hi : Function.Injective x := by
    intro a b he
    apply σ.symm.injective
    apply hs.injective
    simpa using he
  apply Equiv.ext
  intro i
  exact hi (congrFun (Tuple.unique_monotone hs.monotone ht.monotone) i)

theorem exchangeable (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    sample μ n (chamber σ) = sample μ n (chamber (Equiv.refl _)) := by
  have h := (measurePreserving_piCongrLeft (fun _ => μ) σ.symm).measure_preimage
    (measurable (Equiv.refl _)).nullMeasurableSet
  have e : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) ⁻¹'
      (chamber (Equiv.refl _)) = chamber σ := by
    ext x
    have he : MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm x = x ∘ σ := by
      funext i
      rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
      rfl
    rw [mem_preimage,he]
    rfl
  rw [e] at h
  exact h

theorem uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (sample μ n (chamber σ)).toReal = 1 / (n.factorial : ℝ) := by
  have hu : (⋃ τ : Equiv.Perm (Fin n), chamber τ) =ᵐ[sample μ n] (Set.univ : Set (Fin n → ℝ)) := by
    apply (no_ties μ hn n).mono
    intro x hx
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨Tuple.sort x,
      (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)⟩⟩
  have hd : Pairwise (Function.onFun Disjoint (@chamber n)) :=
    fun _ _ hn => Set.disjoint_left.mpr fun _ hs ht => hn (unique hs ht)
  have hp : IsProbabilityMeasure (sample μ n) := by unfold sample; infer_instance
  have h := measure_congr hu
  rw [measure_iUnion hd measurable,measure_univ,tsum_fintype] at h
  rw [Finset.sum_congr rfl (fun τ _ => exchangeable μ τ)] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,nsmul_eq_mul] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hr
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [exchangeable μ, eq_div_iff hn.ne', mul_comm]
  exact hr

end Penney.IID
end

section

/-! From geometric order chambers to the very same one-based lists as the counters. -/
namespace Penney.RankLaw
open MeasureTheory Filter Set Penney.IID Penney.Finite Penney.FirstHit Penney.TimeLaw

def ranks {n : ℕ} (σ : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (σ.symm i).val + 1

theorem ranks_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : ranks σ ∈ orders n := by
  apply mem_orders.mpr
  have hn : (ranks σ).Nodup := by
    apply List.nodup_ofFn.mpr
    exact fun _ _ he => σ.symm.injective (Fin.ext (Nat.add_right_cancel he))
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_range' 1)).mpr
  intro x
  rw [ranks,List.mem_ofFn,range_iff]
  constructor
  · rintro ⟨i,rfl⟩
    have := (σ.symm i).isLt
    omega
  · intro hx
    refine ⟨σ ⟨x-1,by omega⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    simp only
    omega

theorem ranks_injective (n : ℕ) : Function.Injective (@ranks n) := by
  intro σ τ he
  have hf := List.ofFn_injective he
  have h : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    exact Fin.ext (Nat.add_right_cancel (congrFun hf i))
  exact congrArg Equiv.symm h

theorem rank_image (n : ℕ) :
    Finset.univ.image (@ranks n) = (orders n).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_toFinset.mpr (ranks_mem σ)
  · rw [List.toFinset_card_of_nodup (nodup_orders _), cardinality,
        Finset.card_image_of_injective _ (ranks_injective n),
        Finset.card_univ,Fintype.card_perm,Fintype.card_fin]

theorem selected (n : ℕ) (p : Word → Bool) :
    Fintype.card {σ : Equiv.Perm (Fin n) // p (ranks σ) = true} = (orders n).countP p := by
  rw [Fintype.card_subtype, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_orders n).filter p),
    List.toFinset_filter,← rank_image,Finset.filter_image,
    Finset.card_image_of_injective _ (ranks_injective n)]

noncomputable def order {n : ℕ} (x : Fin n → ℝ) : Word := ranks (Tuple.sort x)

theorem sorted {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    x ∈ chamber (Tuple.sort x) :=
  (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

theorem actual_comparison {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (i j : Fin n) : (order x)[i.val]! < (order x)[j.val]! ↔ x i < x j := by
  have hp : StrictMono (x ∘ Tuple.sort x) := sorted hx
  have he := hp.lt_iff_lt (a := (Tuple.sort x).symm i) (b := (Tuple.sort x).symm j)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at he
  simpa [order,ranks,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem,i.isLt,j.isLt]
    using he.symm

theorem probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    (n : ℕ) (p : Word → Bool) :
    (sample μ n {x | p (order x) = true}).toReal = prob n p := by
  let S := {σ : Equiv.Perm (Fin n) // p (ranks σ) = true}
  have hu : {x : Fin n → ℝ | p (order x) = true} =ᵐ[sample μ n] ⋃ s : S, chamber s.val := by
    apply (no_ties μ hn n).mono
    intro x hx
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨Tuple.sort x,h⟩, sorted hx⟩
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      have he := IID.unique (sorted hx) hs
      change p (ranks (Tuple.sort x)) = true
      rw [he]
      exact s.property
  have hd : Pairwise (Function.onFun Disjoint (fun s : S => chamber s.val)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (Subtype.ext (IID.unique h₁ h₂))
  have hp : IsProbabilityMeasure (sample μ n) := by unfold sample; infer_instance
  rw [measure_congr hu,measure_iUnion hd (fun _ => IID.measurable _),tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [Finset.sum_congr rfl (fun s _ => IID.uniform μ hn s.val),Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
  change (Fintype.card {σ : Equiv.Perm (Fin n) // p (ranks σ) = true} : ℝ) *
    (1 / (n.factorial : ℝ)) = _
  rw [selected, ← mul_div_assoc, mul_one, prob]

theorem winner_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    (k d : ℕ) (a b : Word) :
    (sample μ (k+d) {x | order x ∈ winnerOrders k d a b}).toReal = mass k a b d := by
  let p := fun w => decide (w ∈ winnerOrders k d a b)
  have e : {x : Fin (k+d) → ℝ | order x ∈ winnerOrders k d a b} =
      {x | p (order x) = true} := by ext; simp [p]
  have he : wins k d a b = ((orders (k+d)).filter p).length := by
    apply wins_eq_count ((nodup_orders _).filter _)
    intro w
    simp [p,mem_winnerOrders,mem_orders]
  rw [e, probability μ hn, prob, mass,he,List.countP_eq_length_filter]

end Penney.RankLaw
end

section

/-! First winners on a single process. The iid law is expressed by its product marginals. -/
namespace Penney.Race
open MeasureTheory Filter Set Penney.IID Penney.RankLaw Penney.Finite Penney.TimeLaw

def segment (x : ℕ → ℝ) (n : ℕ) (j : Fin n) := x j.val

noncomputable def pattern (x : ℕ → ℝ) (k i : ℕ) : Word :=
  (List.finRange k).map fun j =>
    (List.finRange k).countP (fun t => x (i+t.val) < x (i+j.val)) + 1

def first (x : ℕ → ℝ) (k : ℕ) (a b : Word) (d : ℕ) : Prop :=
  pattern x k d = b ∧ ∀ i < d, pattern x k i ≠ a ∧ pattern x k i ≠ b

theorem raw_window {x : ℕ → ℝ} {n : ℕ} (hx : Function.Injective (segment x n))
    {k i : ℕ} (hi : i+k ≤ n) :
    window (order (segment x n)) k i = pattern x k i := by
  let w := order (segment x n)
  have hw : w.length = n := by simp [w,order,ranks]
  have he : (w.drop i).take k = (List.finRange k).map (fun j => w[i+j.val]!) := by
    apply List.ext_getElem
    · simp [hw,Nat.min_eq_left (by omega : k ≤ n-i)]
    · intro j h₁ h₂
      rw [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_finRange]
      exact (Shift.val_at (by simp at h₂; omega : i+j < w.length)).symm
  change st ((w.drop i).take k) = _
  rw [he,st,List.map_map,pattern]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,List.countP_map]
  congr 1
  apply List.countP_congr
  intro t _
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact actual_comparison hx ⟨i+t.val,by omega⟩ ⟨i+j.val,by omega⟩

theorem first_iff {x : ℕ → ℝ} {k d : ℕ} (hx : Function.Injective (segment x (k+d)))
    (a b : Word) :
    order (segment x (k+d)) ∈ winnerOrders k d a b ↔ first x k a b d := by
  have hm : (order (segment x (k+d))).Perm (List.range' 1 (k+d)) :=
    mem_orders.mp (ranks_mem (Tuple.sort (segment x (k+d))))
  rw [mem_winnerOrders, and_iff_right hm,raw_window hx (by omega),first]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => by rw [raw_window hx (by omega)]

def winning (k d : ℕ) (a b : Word) : Set (Fin (k+d) → ℝ) :=
  {x | Function.Injective x ∧ order x ∈ winnerOrders k d a b}

theorem win_measurable (k d : ℕ) (a b : Word) : MeasurableSet (winning k d a b) := by
  let S := {σ : Equiv.Perm (Fin (k+d)) // ranks σ ∈ winnerOrders k d a b}
  have hu : winning k d a b = ⋃ s : S, chamber s.val := by
    ext x
    constructor
    · rintro ⟨hx,hw⟩
      exact mem_iUnion.mpr ⟨⟨Tuple.sort x,hw⟩,sorted hx⟩
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      have hs' : StrictMono (x ∘ s.val) := hs
      have hi : Function.Injective x := by
        intro u v he
        apply s.val.symm.injective
        apply hs'.injective
        simpa using he
      refine ⟨hi,?_⟩
      rw [order, IID.unique (sorted hi) hs]
      exact s.property
  rw [hu]
  exact MeasurableSet.iUnion fun _ => IID.measurable _

variable {Ω : Type*} [MeasurableSpace Ω]

def iid (P : Measure Ω) (μ : Measure ℝ) (X : Ω → ℕ → ℝ) :=
  ∀ n, MeasurePreserving (fun ω => segment (X ω) n) P (sample μ n)

def at_offset (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) (d : ℕ) : Set Ω :=
  (fun ω => segment (X ω) (k+d)) ⁻¹' winning k d a b

theorem distinct_times (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) :
    Pairwise (Function.onFun Disjoint (at_offset X k a b)) := by
  intro d e hne
  apply Set.disjoint_left.mpr
  intro ω hd he
  change Function.Injective _ ∧ _ at hd he
  have h₁ := (first_iff hd.1 a b).mp hd.2
  have h₂ := (first_iff he.1 a b).mp he.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact (h₂.2 d h).2 h₁.1
  · exact (h₁.2 e h).2 h₂.1

theorem at_mass {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    (k : ℕ) (a b : Word) (d : ℕ) :
    (P (at_offset X k a b d)).toReal = mass k a b d := by
  have he : winning k d a b =ᵐ[sample μ (k+d)] {x | order x ∈ winnerOrders k d a b} := by
    apply (no_ties μ hn _).mono
    exact fun _ hx => and_iff_right hx
  rw [at_offset, (hi _).measure_preimage (win_measurable _ _ _ _).nullMeasurableSet,
      measure_congr he, winner_mass μ hn]

theorem offset_ae {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    (k : ℕ) (a b : Word) (d : ℕ) :
    at_offset X k a b d =ᵐ[P] {ω | first (X ω) k a b d} := by
  apply ((hi (k+d)).quasiMeasurePreserving.ae (no_ties μ hn _)).mono
  intro ω hx
  exact (and_iff_right hx).trans (first_iff hx a b)

theorem win_probability {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    {X : Ω → ℕ → ℝ} (hi : iid P μ X) (k : ℕ) (a b : Word) :
    (P {ω | ∃ d, first (X ω) k a b d}).toReal = Totals.total k a b := by
  have he : {ω | ∃ d, first (X ω) k a b d} =ᵐ[P] ⋃ d, at_offset X k a b d := by
    have h : ∀ᵐ ω ∂P, ∀ d, ω ∈ at_offset X k a b d ↔ first (X ω) k a b d :=
      ae_all_iff.mpr fun d => offset_ae hn hi k a b d
    apply h.mono
    intro ω hw
    simp only [mem_ofPred_eq, mem_iUnion, hw]
  have hm : ∀ d, MeasurableSet (at_offset X k a b d) :=
    fun _ => (win_measurable ..).preimage (hi _).measurable
  rw [measure_congr he, measure_iUnion (distinct_times X k a b) hm,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact tsum_congr (at_mass hn hi k a b)

theorem process_injective {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X) :
    ∀ᵐ ω ∂P, Function.Injective (X ω) := by
  have h : ∀ᵐ ω ∂P, ∀ n, Function.Injective (segment (X ω) n) :=
    ae_all_iff.mpr fun n => (hi n).quasiMeasurePreserving.ae (no_ties μ hn n)
  apply h.mono
  intro ω hω i j he
  exact congrArg Fin.val (hω (i+j+1) (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) he)

theorem process_mass {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    (k : ℕ) (a b : Word) (d : ℕ) :
    (P {ω | first (X ω) k a b d}).toReal = mass k a b d := by
  rw [← measure_congr (offset_ae hn hi k a b d),at_mass hn hi]

theorem incompatible {x : ℕ → ℝ} {a b : Word} (hne : a ≠ b) {k d e : ℕ}
    (hd : first x k a b d) (he : first x k b a e) : False := by
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2 d h).1 hd.1
  · subst e
    exact hne (he.1.symm.trans hd.1)
  · exact (hd.2 e h).1 he.1

theorem terminates {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    {X : Ω → ℕ → ℝ} (hi : iid P μ X) {k : ℕ} (hk : 1 ≤ k)
    {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    ∀ᵐ ω ∂P, (∃ d, first (X ω) k a b d) ∨ (∃ d, first (X ω) k b a d) := by
  let W := fun u v => ⋃ d, at_offset X k u v d
  have hm : ∀ u v, MeasurableSet (W u v) := fun u v =>
    MeasurableSet.iUnion fun _ => (win_measurable ..).preimage (hi _).measurable
  have hd : Disjoint (W a b) (W b a) := by
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    obtain ⟨d,hd⟩ := mem_iUnion.mp h₁
    obtain ⟨e,he⟩ := mem_iUnion.mp h₂
    change Function.Injective _ ∧ _ at hd he
    exact incompatible hne ((first_iff hd.1 a b).mp hd.2) ((first_iff he.1 b a).mp he.2)
  have ht : ∀ u v, (P (W u v)).toReal = Totals.total k u v := by
    intro u v
    have hs : ∀ d, MeasurableSet (at_offset X k u v d) :=
      fun _ => (win_measurable ..).preimage (hi _).measurable
    rw [show W u v = ⋃ d, at_offset X k u v d from rfl,
        measure_iUnion (distinct_times X k u v) hs,
        ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact tsum_congr (at_mass hn hi k u v)
  have h1 : P (W a b ∪ W b a) = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [measure_union hd (hm b a), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ht, ht, Totals.exhaustive hk ha hb hne]
  have h : ∀ᵐ ω ∂P, ω ∈ W a b ∪ W b a := by
    rw [ae_iff]
    exact (prob_compl_eq_one_sub ((hm a b).union (hm b a))).trans (by rw [h1,tsub_self])
  apply h.mono
  intro ω hw
  rcases hw with h₁ | h₂
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h₁
    change Function.Injective _ ∧ _ at hd
    exact .inl ⟨d,(first_iff hd.1 a b).mp hd.2⟩
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h₂
    change Function.Injective _ ∧ _ at hd
    exact .inr ⟨d,(first_iff hd.1 b a).mp hd.2⟩

noncomputable def p (P : Measure Ω) (X : Ω → ℕ → ℝ) (k : ℕ) (a b : Word) : ℝ :=
  (P {ω | ∃ d, first (X ω) k a b d}).toReal

noncomputable def advantage (P : Measure Ω) (X : Ω → ℕ → ℝ)
    (k : ℕ) (a b : Word) (d : ℕ) : ℝ :=
  (P {ω | first (X ω) k a b d}).toReal - (P {ω | first (X ω) k b a d}).toReal

theorem strict_iff {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    (k : ℕ) (a b : Word) (d : ℕ) :
    0 < advantage P X k a b d ↔ wins k d b a < wins k d a b := by
  rw [advantage,process_mass hn hi, process_mass hn hi, sub_pos, mass,mass,
      div_lt_div_iff_of_pos_right (fac _),Nat.cast_lt]

theorem necessary {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b)
    (h : ∀ d, 0 < d → 0 < advantage P X k a b d) :
    load k b a < load k a b ∧ exceptional a b = false := by
  exact FirstHit.necessary (mem_orders.mp ha) (mem_orders.mp hb) hne
    (fun d hd => (strict_iff hn hi k a b d).mp (h d hd))

theorem tie_at_six {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    {a b : Word} (he : exceptional a b = true) : advantage P X 4 a b 2 = 0 := by
  obtain ⟨_,_,h₁,h₂⟩ := four_tie_counts he
  rw [advantage,process_mass hn hi, process_mass hn hi, mass,mass,h₁,h₂,sub_self]

theorem first_rotation {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    {k : ℕ} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    0 < advantage P X k a (rotate a) 1 := by
  exact (strict_iff hn hi _ _ _ _).mpr (Shift.rotation_first ha hk).1

theorem compare_replies {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : ∀ x, μ {x} = 0)
    {X : Ω → ℕ → ℝ} (hi : iid P μ X)
    {k : ℕ} {a b c : Word} (hk : 1 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hc : c ∈ orders k) (hab : a ≠ b) (hac : a ≠ c) :
    p P X k a c < p P X k a b ↔
      0 < Totals.weight k a b * Totals.weight k c a -
        Totals.weight k a c * Totals.weight k b a := by
  rw [p,p,win_probability hn hi,win_probability hn hi]
  exact Totals.compare_games hk ha hb hab ha hc hac

end Penney.Race
end

section

/-! At any shift, the shared global ranks are forced. The exclusive ranks
can therefore be counted in a fixed set of size twice the shift. -/
namespace Penney.Overlap
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Shift

def rows (k d : ℕ) (u v : Word) : Finset Word :=
  (orders (k+d)).toFinset.filter fun w => window w k 0 = u ∧ window w k d = v

def N (k d : ℕ) (u v : Word) := (rows k d u v).card
def L (d : ℕ) (w : Word) := w.take d
def M (k d : ℕ) (w : Word) := (w.drop d).take (k-d)
def R (k : ℕ) (w : Word) := w.drop k

theorem join_words {k d : ℕ} (hd : d ≤ k) (w : Word) :
    L d w ++ M k d w ++ R k w = w := by
  have he := List.take_append_drop d (w.take k)
  rw [List.take_take,Nat.min_eq_left hd] at he
  rw [L,M,R,← List.drop_take,he,List.take_append_drop]

theorem parts {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) :
    (L d w).length = d ∧ (M k d w).length = k-d ∧ (R k w).length = d ∧
    (L d w ++ M k d w ++ R k w).Perm (List.range' 1 (k+d)) ∧
    st (L d w ++ M k d w) = u ∧ st (M k d w ++ R k w) = v := by
  obtain ⟨hp,h₁,h₂⟩ := Finset.mem_filter.mp hw
  have h := mem_orders.mp (List.mem_toFinset.mp hp)
  have hl : w.length = k+d := by simpa using h.length_eq
  rw [join_words hd]
  refine ⟨?_,?_,?_,h,?_,?_⟩
  · simp [L,hl]
  · simp [M,hl]
  · simp [R,hl]
  · rw [L,M,← List.drop_take]
    have he := List.take_append_drop d (w.take k)
    rw [List.take_take,Nat.min_eq_left hd] at he
    rw [he]
    exact h₁
  · have he := List.take_append_drop (k-d) (w.drop d)
    rw [List.drop_drop, Nat.add_sub_of_le hd] at he
    rw [M,R,he]
    rw [window,List.take_of_length_le (by rw [List.length_drop,hl];omega)] at h₂
    exact h₂

theorem std_at {w : Word} {i : ℕ} (hi : i < w.length) :
    (st w)[i]! = w.countP (fun t => t < w[i]) + 1 := by
  rw [val_at (by simpa [st] using hi : i < (st w).length)]
  unfold st
  erw [List.getElem_map]

theorem glue {l m r : Word} {n i : ℕ} (h : (l ++ m ++ r).Perm (List.range' 1 n))
    (hi : i < m.length) :
    m[i]! + (st m)[i]! = (st (l ++ m))[l.length+i]! + (st (m ++ r))[i]! := by
  have he := count_smaller h (show m[i] ∈ l ++ m ++ r from
    List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi)))
  rw [val_at hi, std_at hi, std_at (by simp; omega), std_at (by simp; omega),
      List.getElem_append_left hi, List.getElem_append_right (by omega : l.length ≤ l.length+i)]
  simp only [List.countP_append, Nat.add_sub_cancel_left] at he ⊢
  omega

theorem shared {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) :
    st (M k d w) = window u (k-d) d ∧ window u (k-d) d = window v (k-d) 0 := by
  obtain ⟨hl,hm,_,_,hu,hv⟩ := parts hd hw
  have he : (L d w ++ M k d w).drop d = M k d w := by
    simpa only [hl] using (List.drop_left (l₁ := L d w) (l₂ := M k d w))
  have ht : (M k d w ++ R k w).take (k-d) = M k d w := by
    simpa only [hm] using (List.take_left (l₁ := M k d w) (l₂ := R k w))
  rw [← hu,← hv,window_st,window_st,window,window,he, List.drop_zero,ht,
    List.take_of_length_le hm.le]
  exact ⟨rfl,rfl⟩

theorem common_rank {k d i : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v)
    (hi : i < k-d) :
    (M k d w)[i]! + (window u (k-d) d)[i]! = u[d+i]! + v[i]! := by
  obtain ⟨hl,hm,_,hp,hu,hv⟩ := parts hd hw
  have he := glue hp (by omega : i < (M k d w).length)
  rw [hl,hu,hv,(shared hd hw).1] at he
  exact he

theorem fixed_middle {k d : ℕ} {u v w z : Word} (hd : d ≤ k)
    (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) : M k d w = M k d z := by
  have h := (parts hd hw).2.1
  apply List.ext_getElem (h.trans (parts hd hz).2.1.symm)
  intro i hi hj
  rw [← val_at hi,← val_at hj]
  have hw' := common_rank hd hw (by omega : i < k-d)
  have hz' := common_rank hd hz (by omega : i < k-d)
  omega

theorem recover {s t : Word} (hp : s.Perm t) (hs : st s = st t) : s = t := by
  apply List.ext_getElem hp.length_eq
  intro i hi hj
  obtain ⟨j,hj',he⟩ := List.getElem_of_mem (hp.mem_iff.mpr (List.getElem_mem hj))
  have h : (st s)[i]! = (st s)[j]! := by
    conv => lhs; rw [hs,std_at hj]
    rw [std_at hj', he, hp.countP_eq]
  rw [val_at (by simpa [st] using hi : i < (st s).length),
      val_at (by simpa [st] using hj' : j < (st s).length)] at h
  have h₁ := st_lt_iff s hi hj'
  have h₂ := st_lt_iff s hj' hi
  omega

theorem exposed {k d : ℕ} {u v w z : Word} (hd : d ≤ k)
    (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v) :
    (L d w ++ R k w).Perm (L d z ++ R k z) := by
  obtain ⟨_,_,_,h₁,_⟩ := parts hd hw
  obtain ⟨_,_,_,h₂,_⟩ := parts hd hz
  have he := fixed_middle hd hw hz
  rw [List.perm_iff_count]
  intro x
  have hh := List.perm_iff_count.mp (h₁.trans h₂.symm) x
  rw [he] at hh
  simp only [List.count_append] at hh ⊢
  omega

theorem distinct {k d : ℕ} {u v w : Word} (hd : d ≤ k)
    (hw : w ∈ rows k d u v) : (L d w ++ R k w).Nodup := by
  obtain ⟨_,_,_,hp,_⟩ := parts hd hw
  obtain ⟨hlm,hr,h⟩ := List.nodup_append.mp (hp.symm.nodup (List.nodup_range' 1))
  exact List.nodup_append.mpr ⟨(List.nodup_append.mp hlm).1,hr,
    fun x hx => h x (List.mem_append_left _ hx)⟩

theorem same_set {l r : Word} (hl : l.Nodup) (hr : r.Nodup) (he : l.toFinset = r.toFinset) :
    l.Perm r := by
  apply (List.perm_ext_iff_of_nodup hl hr).mpr
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset (l := r), he]

theorem determined {k d : ℕ} {u v w z : Word} (hd : d ≤ k)
    (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v)
    (hc : (L d w).toFinset = (L d z).toFinset ∨ (R k w).toFinset = (R k z).toFinset) :
    w = z := by
  obtain ⟨_,_,_,_,hu,hv⟩ := parts hd hw
  obtain ⟨_,_,_,_,hu',hv'⟩ := parts hd hz
  obtain ⟨hl,hr,_⟩ := List.nodup_append.mp (distinct hd hw)
  obtain ⟨hl',hr',_⟩ := List.nodup_append.mp (distinct hd hz)
  have h₀ : (L d w).Perm (L d z) ∨ (R k w).Perm (R k z) :=
    hc.imp (same_set hl hl') (same_set hr hr')
  have hs := exposed hd hw hz
  have he : (L d w).Perm (L d z) ∧ (R k w).Perm (R k z) := by
    simp only [List.perm_iff_count, List.count_append] at hs h₀ ⊢
    constructor <;> intro x <;> specialize hs x <;> rcases h₀ with h|h <;>
      specialize h x <;> omega
  have hm := fixed_middle hd hw hz
  have ha := recover (he.1.append (List.Perm.of_eq hm)) (hu.trans hu'.symm)
  have hb := recover ((List.Perm.of_eq hm).append he.2) (hv.trans hv'.symm)
  rw [hm] at hb
  have he' := List.append_cancel_left hb
  exact (join_words hd w).symm.trans (by rw [ha,he',join_words hd])

theorem coincident {k d : ℕ} {u v w z : Word} (hd : d ≤ k)
    (hw : w ∈ rows k d u v) (hz : z ∈ rows k d u v)
    (hc : (L d w).toFinset = (R k z).toFinset) :
    ∀ i < k-d, u[d+i]! = v[i]! := by
  obtain ⟨hl,hm,_,_,hu,_⟩ := parts hd hw
  obtain ⟨_,_,_,_,_,hv⟩ := parts hd hz
  have hp := same_set (List.nodup_append.mp (distinct hd hw)).1
    (List.nodup_append.mp (distinct hd hz)).2.1 hc
  rw [← fixed_middle hd hw hz] at hv
  intro i hi
  have hi' : i < (M k d w).length := by omega
  have he : (st (L d w ++ M k d w))[(L d w).length+i]! =
      (st (M k d w ++ R k z))[i]! := by
    rw [std_at (by simp;omega),std_at (by simp;omega),
        List.getElem_append_left hi',List.getElem_append_right (by omega)]
    simp only [List.countP_append,Nat.add_sub_cancel_left,hp.countP_eq]
    omega
  rw [hu,hv,hl] at he
  exact he

theorem choices {k d : ℕ} {u v w : Word} (hd : d ≤ k) (hw : w ∈ rows k d u v) :
    ∃ B : Finset (Finset Nat), B.card = (2*d).choose d ∧
      ∀ z ∈ rows k d u v, (L d z).toFinset ∈ B ∧ (R k z).toFinset ∈ B := by
  refine ⟨(L d w ++ R k w).toFinset.powersetCard d,?_,?_⟩
  · obtain ⟨hl,_,hr,_⟩ := parts hd hw
    rw [Finset.card_powersetCard,List.toFinset_card_of_nodup (distinct hd hw),
      List.length_append,hl,hr,Nat.two_mul]
  · intro z hz
    obtain ⟨hl,_,hr,_⟩ := parts hd hz
    obtain ⟨hn,hp,_⟩ := List.nodup_append.mp (distinct hd hz)
    have he := exposed hd hz hw
    rw [Finset.mem_powersetCard,Finset.mem_powersetCard,
        List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup hp]
    exact ⟨⟨fun _ h => List.mem_toFinset.mpr (he.mem_iff.mp
        (List.mem_append_left _ (List.mem_toFinset.mp h))),hl⟩,
      ⟨fun _ h => List.mem_toFinset.mpr (he.mem_iff.mp
        (List.mem_append_right _ (List.mem_toFinset.mp h))),hr⟩⟩

theorem central {k d : ℕ} (hd : d ≤ k) (u v : Word) : N k d u v ≤ (2*d).choose d := by
  by_cases h : (rows k d u v).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨B,hc,hb⟩ := choices hd hw
    rw [N,← hc]
    exact Finset.card_le_card_of_injOn (fun z => (L d z).toFinset)
      (fun z hz => (hb z hz).1) (fun _ hx _ hy he => determined hd hx hy (.inl he))
  · simp [N,Finset.not_nonempty_iff_eq_empty.mp h]

theorem half {k d : ℕ} {u v : Word} (hd : d ≤ k)
    (hdiff : ∃ i < k-d, u[d+i]! ≠ v[i]!) :
    2 * N k d u v ≤ (2*d).choose d := by
  by_cases h : (rows k d u v).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨B,hc,hb⟩ := choices hd hw
    let s := rows k d u v
    let l := fun z => (L d z).toFinset
    let r := fun z => (R k z).toFinset
    have hl : (s.image l).card = s.card :=
      Finset.card_image_iff.mpr fun _ hx _ hy he => determined hd hx hy (.inl he)
    have hr : (s.image r).card = s.card :=
      Finset.card_image_iff.mpr fun _ hx _ hy he => determined hd hx hy (.inr he)
    have hj : Disjoint (s.image l) (s.image r) := by
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp ha'
      obtain ⟨i,hi,hn⟩ := hdiff
      exact hn (coincident hd hx hy he.symm i hi)
    have hs : s.image l ∪ s.image r ⊆ B := by
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        exact (hb x hx).1
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        exact (hb x hx).2
    have ht := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hj,hl,hr,hc,← Nat.two_mul] at ht
    exact ht
  · simp [N,Finset.not_nonempty_iff_eq_empty.mp h]

theorem different_sets {k d : ℕ} {u v : Word} (hd : d ≤ k)
    (hu : u ∈ orders k) (hv : v ∈ orders k)
    (hne : (u.take d).toFinset ≠ (v.drop (k-d)).toFinset) :
    2 * N k d u v ≤ (2*d).choose d := by
  apply half hd
  by_contra! he
  have hp := (mem_orders.mp hu).trans (mem_orders.mp hv).symm
  have hl : u.length = k := by simpa using (mem_orders.mp hu).length_eq
  have hr : v.length = k := by simpa using (mem_orders.mp hv).length_eq
  have hm : u.drop d = v.take (k-d) := by
    apply List.ext_getElem
    · simp [hl,hr]
    · intro i hi hj
      have hit : i < k-d := by simpa [hl] using hi
      have h := he i hit
      rw [val_at (by omega : d+i < u.length),val_at (by omega : i < v.length)] at h
      rw [List.getElem_drop,List.getElem_take]
      exact h
  have ht : (u.take d).Perm (v.drop (k-d)) := by
    rw [← List.take_append_drop d u,← List.take_append_drop (k-d) v,hm] at hp
    rw [List.perm_iff_count]
    intro x
    have h := List.perm_iff_count.mp hp x
    simp only [List.count_append] at h
    omega
  apply hne
  ext x
  simpa only [List.mem_toFinset] using (ht.mem_iff (a := x))

theorem self_half {k d : ℕ} {u : Word} (hu : u ∈ orders k) (hd : 1 ≤ d) (hk : d < k) :
    2 * N k d u u ≤ (2*d).choose d := by
  have hl : u.length = k := by simpa using (mem_orders.mp hu).length_eq
  have hn := (mem_orders.mp hu).symm.nodup (List.nodup_range' 1)
  apply half hk.le
  refine ⟨0,by omega,?_⟩
  rw [val_at (by omega),val_at (by omega),Ne,hn.getElem_inj_iff]
  omega

theorem rotation_half {k d : ℕ} {u : Word} (hu : u ∈ orders k) (hd : 1 ≤ d) (hk : d+1 < k) :
    2 * N k d u (rotate u) ≤ (2*d).choose d := by
  have hl : u.length = k := by simpa using (mem_orders.mp hu).length_eq
  have hn := (mem_orders.mp hu).symm.nodup (List.nodup_range' 1)
  apply half (by omega)
  refine ⟨1,by omega,?_⟩
  have hr : (rotate u)[1]! = u[0]! := by
    rw [rotate,List.getElem!_eq_getElem?_getD,List.getElem?_append_right (by simp;omega),
      List.length_drop,show 1-(u.length-(u.length-1)) = 0 by omega, List.getElem?_take,
      ite_eq_left (by omega),List.getElem!_eq_getElem?_getD]
  rw [hr,val_at (by omega),val_at (by omega),Ne,hn.getElem_inj_iff]
  omega

theorem incompatible {k d : ℕ} {u v : Word} (hd : d ≤ k)
    (hne : window u (k-d) d ≠ window v (k-d) 0) : N k d u v = 0 := by
  by_contra h
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact hne (shared hd hw).2

theorem one_step_overlap (k : ℕ) (u v : Word) : N k 1 u v = overlap k u v := by
  have hn : (ending k 1 v).Nodup := (nodup_orders _).filter _
  rw [N,overlap,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hn.filter _),
      List.toFinset_filter,ending,List.toFinset_filter,Finset.filter_filter,rows]
  simp only [beq_iff_eq,and_comm]

theorem load_bound {k d : ℕ} {u : Word} (hu : u ∈ orders k) (v : Word)
    (hd : 1 ≤ d) (hk : d < k) :
    2 * (N k d u u + N k d v u) ≤ 3 * (2*d).choose d := by
  have := central hk.le v u
  have := self_half hu hd hk
  omega

theorem rotation_bound {k d : ℕ} {a : Word} (ha : a ∈ orders k)
    (hd : 1 ≤ d) (hk : d+1 < k) :
    N k d (rotate a) (rotate a) + N k d a (rotate a) ≤ (2*d).choose d := by
  have := self_half (rotation_reply ha (by omega)).1 hd (by omega)
  have := rotation_half ha hd hk
  omega

end Penney.Overlap
end

section

/-! Two simultaneous predecessors at a short shift force equal labels. -/
namespace Penney.Short
open Penney.Finite Penney.Shift Penney.Overlap

def up (w : Word) (i : ℕ) := w[i]! < w[i+1]!

theorem window_up {w : Word} {i m d : ℕ} (h : d+m ≤ w.length) (hi : i+1 < m) :
    up (window w m d) i ↔ up w (d+i) := by
  let t := (w.drop d).take m
  have hl : t.length = m := by simp [t,Nat.min_eq_left (by omega : m ≤ w.length - d)]
  have hi' : i < t.length := by omega
  have hj' : i+1 < t.length := by omega
  change (st t)[i]! < (st t)[i+1]! ↔ _
  rw [val_at (by simpa [st] using hi' : i < (st t).length),
      val_at (by simpa [st] using hj' : i+1 < (st t).length), st_lt_iff t hi' hj']
  unfold t
  rw [List.getElem_take,List.getElem_take,List.getElem_drop,List.getElem_drop,up,Nat.add_assoc d i 1,
      val_at (by omega),val_at (by omega)]

theorem trail {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (h : 0 < N k d a b) (i : ℕ) (hi : i+1 < k-d) : up a (d+i) ↔ up b i := by
  have hl : a.length = k := by simpa using (mem_orders.mp ha).length_eq
  have hr : b.length = k := by simpa using (mem_orders.mp hb).length_eq
  obtain ⟨w,hw⟩ := Finset.card_pos.mp h
  have he := (shared (by omega : d ≤ k) hw).2
  have hp := window_up (w := b) (d := 0) (by omega) hi
  rw [Nat.zero_add] at hp
  rw [← window_up (w := a) (d := d) (by omega) hi, he, hp]

theorem same_direction {k : ℕ} {w : Word} (hw : w ∈ orders k) (sig : Prop)
    (h : ∀ i, i+1 < k → (up w i ↔ sig)) : w.Pairwise (fun x y => x < y ↔ sig) := by
  have hl : w.length = k := by simpa using (mem_orders.mp hw).length_eq
  have hp : ∀ i j, j < k → i < j → (w[i]! < w[j]! ↔ sig) := by
    intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj hij
      have hq := h j hj
      unfold up at hq
      by_cases he : i = j
      · subst i; exact hq
      have hr := ih (by omega) (by omega)
      by_cases hs : sig <;> simp [hs] at hq hr ⊢ <;> omega
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [← val_at hi,← val_at hj]
  exact hp i j (by omega) hij

theorem equal_orders {k : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (sig : Prop) (h : ∀ i, i+1 < k → (up a i ↔ sig))
    (g : ∀ i, i+1 < k → (up b i ↔ sig)) : a = b := by
  apply List.Perm.eq_of_pairwise _ (same_direction ha sig h) (same_direction hb sig g)
    ((mem_orders.mp ha).trans (mem_orders.mp hb).symm)
  intro x y _ _ h₁ h₂
  by_cases hs : sig <;> simp [hs] at h₁ h₂ <;> omega

theorem exclude {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hload : load k b a < load k a b) :
    N k d a b = 0 ∨ N k d b b = 0 := by
  by_contra! h
  have hab := trail ha hb (Nat.pos_of_ne_zero h.1)
  have hbb := trail hb hb (Nat.pos_of_ne_zero h.2)
  have hone : 0 < overlap k a a ∨ 0 < overlap k b a := by
    unfold load at hload; omega
  have htail : ∀ j, d ≤ j → j+1 < k → (up a j ↔ up a d) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ j hj ih =>
      intro hj'
      rcases hone with hs | hc
      · exact (adjacent ha hs _ hj').trans (adjacent ha hs d (by omega)).symm
      have he : up a (j+1) ↔ up b (j+1) := by
        have hs := (hab (j+1-d) (by omega)).trans (hbb (j+1-d) (by omega)).symm
        rwa [show d+(j+1-d) = j+1 by omega] at hs
      have hp : up b (j+1) ↔ up a j := compatible ha (by omega) hc (by omega) hj'
      exact he.trans (hp.trans (ih (by omega)))
  have hall : ∀ i, i+1 < k → (up b i ↔ up a d) := by
    intro i hi
    by_cases hf : i+1 < k-d
    · exact (hab i hf).symm.trans (htail (d+i) (by omega) (by omega))
    have hs := (hbb (i-d) (by omega)).trans (hab (i-d) (by omega)).symm
    rw [show d+(i-d)=i by omega] at hs
    exact hs.trans (htail i (by omega) hi)
  apply hne
  apply equal_orders ha hb (up a d) _ hall
  intro i hi
  by_cases ht : d ≤ i
  · exact htail i ht hi
  rcases hone with hs | hc
  · exact (adjacent ha hs i hi).trans (adjacent ha hs d (by omega)).symm
  have hp : up b (i+1) ↔ up a i := compatible ha (by omega) hc (by omega) (by omega)
  exact hp.symm.trans (hall _ (by omega))

theorem short_rotation {k d : ℕ} {a : Word} (ha : a ∈ orders k)
    (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) :
    2 * (N k d a (rotate a) + N k d (rotate a) (rotate a)) ≤ (2*d).choose d := by
  have hr := (rotation_reply ha (by omega)).1
  have he := exclude ha hr (not_rotation ha (by omega)) hd hk (rotation_advantage ha (by omega))
  have := rotation_half ha hd (by omega)
  have := self_half hr hd (by omega)
  omega

theorem short_load {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hload : load k b a < load k a b) :
    N k d a b + N k d b b ≤ (2*d).choose d := by
  have := exclude ha hb hne hd hk hload
  have := central (by omega : d ≤ k) a b
  have := central (by omega : d ≤ k) b b
  omega

theorem lemma_five {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) (hd : 1 ≤ d) :
    (load k b a < load k a b → 2*d+1 ≤ k → N k d a b = 0 ∨ N k d b b = 0) ∧
    (d < k-1 → N k d a (rotate a) + N k d (rotate a) (rotate a) ≤ (2*d).choose d) ∧
    (2*d+1 ≤ k → 2 * (N k d a (rotate a) + N k d (rotate a) (rotate a)) ≤ (2*d).choose d) := by
  refine ⟨fun hload hk => exclude ha hb hne hd hk hload,?_,short_rotation ha hd⟩
  intro hk
  rw [Nat.add_comm (N k d a (rotate a))]
  exact rotation_bound ha hd (by omega)

end Penney.Short
end

section

/-! The two one-sided first-hit estimates at arbitrary offsets. -/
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

theorem pair_mem {l n : ℕ} {P Q : Word → Bool} {w : Word} :
    w ∈ pair l n P Q ↔ w ∈ orders (n+l) ∧ P (st (w.take l)) = true ∧
      Q (st (w.drop l)) = true := by
  simp [pair]

theorem pair_prob (l n : ℕ) (P Q : Word → Bool) :
    ((pair l n P Q).card : ℝ) / ((n+l).factorial : ℝ) = prob l P * prob n Q := by
  rw [pair,List.toFinset_card_of_nodup ((nodup_orders _).filter _),
      ← List.countP_eq_length_filter]
  exact normalized_joint l n P Q

theorem single {k : ℕ} {b : Word} (hb : b ∈ orders k) :
    prob (K := ℝ) k (fun w => w == b) = 1 / (k.factorial : ℝ) := by
  rw [prob,← List.count_eq_countP,(nodup_orders k).count,ite_eq_left hb,Nat.cast_one]

theorem pair_test_prob (k s : ℕ) {a b : Word} (hne : a ≠ b) :
    prob (K := ℝ) (k+s) (pairTest k s a b) = (q k s a b : ℝ) / ((k+s).factorial : ℝ) := by
  have he : ((orders (k+s)).filter (pairTest k s a b)).toFinset =
      rows k s a b ∪ rows k s b b := by
    ext w
    simp only [List.mem_toFinset,List.mem_filter,pairTest,hit,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,rows,Finset.mem_union,Finset.mem_filter]
    tauto
  have hd : Disjoint (rows k s a b) (rows k s b b) := by
    apply Finset.disjoint_left.mpr
    intro w hw hz
    exact hne ((Finset.mem_filter.mp hw).2.1.symm.trans (Finset.mem_filter.mp hz).2.1)
  rw [prob,List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((nodup_orders _).filter _),
    he,Finset.card_union_of_disjoint hd]
  rfl

theorem end_window {k d : ℕ} {w : Word} (hw : w ∈ orders (k+d)) :
    st (w.drop d) = window w k d := by
  have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
  rw [window,List.take_of_length_le (by rw [List.length_drop,hl];omega)]

theorem proxy_mem {k d s : ℕ} {a b w : Word} (hs : s ≤ d) :
    w ∈ proxy k d s a b ↔ w ∈ orders (k+d) ∧
      (∀ i, i+k ≤ d-s → hit a b (window w k i) = false) ∧
      hit a b (window w k (d-s)) = true ∧ window w k d = b := by
  rw [proxy,ite_eq_left hs,pair_mem,show k+s+(d-s) = k+d by omega]
  apply and_congr_right
  intro hw
  have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
  rw [safe_prefix (by omega : d-s ≤ w.length),pairTest, Bool.and_eq_true,beq_iff_eq,
    window_st,window_st,window, List.drop_zero,window, List.drop_drop,
    show d-s+s = d by omega]
  rfl

theorem base_mem {k d : ℕ} {a b w : Word} :
    w ∈ base k d a b ↔ w ∈ orders (k+d) ∧
      (∀ i, i+k ≤ d → hit a b (window w k i) = false) ∧ window w k d = b := by
  rw [base,pair_mem]
  apply and_congr_right
  intro hw
  have hl : w.length = k+d := by simpa using (mem_orders.mp hw).length_eq
  rw [safe_prefix (by omega : d ≤ w.length),beq_iff_eq,end_window hw]

theorem relaxed_mem {k j : ℕ} {a b w : Word} :
    w ∈ relaxed k j a b ↔ w ∈ orders (k+(j+1)) ∧
      (∀ i, i+k ≤ j → hit a b (window w k i) = false) ∧ window w k (j+1) = b := by
  rw [relaxed,pair_mem]
  apply and_congr_right
  intro hw
  have hl : w.length = k+(j+1) := by simpa using (mem_orders.mp hw).length_eq
  rw [safe_prefix (by simp [st,hl] : j ≤ (st (w.take (j+1))).length),
    beq_iff_eq,end_window hw]
  have h : ∀ i, i+k ≤ j → window (st (w.take (j+1))) k i = window w k i := by
    intro i hi
    rw [window_st,window,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
    rfl
  exact and_congr_left' ⟨fun hp i hi => by rw [← h i hi];exact hp i hi,
    fun hp i hi => by rw [h i hi];exact hp i hi⟩

theorem upper_count (k j : ℕ) (a b : Word) :
    wins k (j+1) a b + (proxy k (j+1) 1 a b).card ≤ (relaxed k j a b).card := by
  let W := (winnerOrders k (j+1) a b).toFinset
  let Q := proxy k (j+1) 1 a b
  have hd : Disjoint W Q := by
    apply Finset.disjoint_left.mpr
    intro w hw hq
    have h := (mem_winnerOrders.mp (List.mem_toFinset.mp hw)).2.2 j (by omega)
    have he := ((proxy_mem (by omega : 1 ≤ j+1)).mp hq).2.2.1
    simp [hit,h] at he
  have hu : W ∪ Q ⊆ relaxed k j a b := by
    intro w hw
    apply relaxed_mem.mpr
    rcases Finset.mem_union.mp hw with h|h
    · obtain ⟨hp,he,hs⟩ := mem_winnerOrders.mp (List.mem_toFinset.mp h)
      refine ⟨mem_orders.mpr hp,fun i hi => ?_,he⟩
      have hne := hs i (by omega)
      simp [hit,hne]
    · obtain ⟨hp,hs,_,he⟩ := (proxy_mem (by omega : 1 ≤ j+1)).mp h
      exact ⟨hp,hs,he⟩
  have hc := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd] at hc
  rw [wins_eq_length,← List.toFinset_card_of_nodup (nodup_winnerOrders ..)]
  exact hc

theorem lower_count (k d : ℕ) (a b : Word) :
    (base k d a b).card ≤ wins k d a b +
      ∑ s ∈ Finset.Ico 1 k, (proxy k d s a b).card := by
  let W := (winnerOrders k d a b).toFinset
  let Q := fun s => proxy k d s a b
  have hu : base k d a b ⊆ W ∪ (Finset.Ico 1 k).biUnion Q := by
    intro w hw
    obtain ⟨hp,hs,he⟩ := base_mem.mp hw
    apply Finset.mem_union.mpr
    by_cases ht : ∀ i < d, hit a b (window w k i) = false
    · left
      apply List.mem_toFinset.mpr
      refine mem_winnerOrders.mpr ⟨mem_orders.mp hp,he,?_⟩
      simpa [hit] using ht
    · push Not at ht
      obtain ⟨i,hi,hh⟩ := ht
      have hl : d < i+k := Nat.lt_of_not_ge (fun h => hh (hs i h))
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨d-i,Finset.mem_Ico.mpr (by omega),(proxy_mem (by omega : d-i ≤ d)).mpr ?_⟩
      rw [show d-(d-i)=i by omega]
      exact ⟨hp,fun t h => hs t (by omega), by simpa using hh,he⟩
  rw [wins_eq_length,← List.toFinset_card_of_nodup (nodup_winnerOrders ..)]
  exact le_trans (Finset.card_le_card hu) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_left Finset.card_biUnion_le _))

noncomputable def term (k d s : ℕ) (a b : Word) : ℝ :=
  f k a b (d-s) * ((q k s a b : ℝ) / ((k+s).factorial : ℝ))

theorem proxy_prob {k d s : ℕ} {a b : Word} (hne : a ≠ b) (hs : s ≤ d) :
    ((proxy k d s a b).card : ℝ) / ((k+d).factorial : ℝ) = term k d s a b := by
  have he := pair_prob (d-s) (k+s) (safe k a b) (pairTest k s a b)
  rw [show k+s+(d-s)=k+d by omega,pair_test_prob k s hne] at he
  rw [proxy,ite_eq_left hs]
  exact he

theorem upper (k j : ℕ) {a b : Word} (hb : b ∈ orders k) (hne : a ≠ b) :
    mass k a b (j+1) + term k (j+1) 1 a b ≤ f k a b j / (k.factorial : ℝ) := by
  have h := upper_count k j a b
  have hc : (wins k (j+1) a b : ℝ) + ((proxy k (j+1) 1 a b).card : ℝ) ≤
      ((relaxed k j a b).card : ℝ) := by exact_mod_cast h
  have he := div_le_div_of_nonneg_right hc (fac (k+(j+1))).le
  rw [add_div,proxy_prob hne (by omega),relaxed,pair_prob,single hb] at he
  have hp : prob (K := ℝ) (j+1) (fun w => safe k a b (st (w.take j))) = f k a b j :=
    normalized_previous k j a b
  rw [hp,← mul_div_assoc,mul_one] at he
  exact he

theorem lower (k d : ℕ) {a b : Word} (hb : b ∈ orders k) (hne : a ≠ b) :
    f k a b d / (k.factorial : ℝ) ≤ mass k a b d +
      ∑ s ∈ Finset.Ico 1 k, term k d s a b := by
  have h : ((base k d a b).card : ℝ) ≤ (wins k d a b : ℝ) +
      ∑ s ∈ Finset.Ico 1 k, ((proxy k d s a b).card : ℝ) := by
    exact_mod_cast lower_count k d a b
  have he := div_le_div_of_nonneg_right h (fac (k+d)).le
  rw [base,pair_prob,single hb,← mul_div_assoc,mul_one,add_div,
      div_eq_mul_inv (∑ s ∈ Finset.Ico 1 k, ((proxy k d s a b).card : ℝ)),Finset.sum_mul] at he
  simp only [← div_eq_mul_inv] at he
  apply le_trans he
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s ≤ d
  · exact le_of_eq (proxy_prob hne hs)
  · rw [proxy,ite_eq_right hs,Finset.card_empty,Nat.cast_zero,zero_div,term]
    exact mul_nonneg (Totals.f_nonneg ..) (div_nonneg (Nat.cast_nonneg _) (fac _).le)

end Penney.Loss
end

section

/-! The normalized pointwise lower bound in Section 5. -/
namespace Penney.Point
open Penney.Finite Penney.TimeLaw Penney.Overlap Penney.Loss

noncomputable def ratio (k : ℕ) : ℝ := 1 + 4 / (k.factorial : ℝ)

noncomputable def charge (k : ℕ) (a b : Word) (s : ℕ) : ℝ :=
  (q k s a b : ℝ) * ((k+1).factorial : ℝ) / ((k+s).factorial : ℝ) * ratio k ^ (s-1)

noncomputable def penalty (k : ℕ) (a b : Word) : ℝ :=
  2 * ((k : ℝ)+1) / (k.factorial : ℝ) * ratio k ^ (k-1) +
    ∑ s ∈ Finset.Ico 2 k, charge k a b s

theorem first_sum {l k : ℕ} (f : ℕ → ℝ) (hl : l < k) :
    ∑ s ∈ Finset.Ico l k, f s = f l + ∑ s ∈ Finset.Ico (l+1) k, f s := by
  have he : (Finset.Ico l k).erase l = Finset.Ico (l+1) k := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_Ico]
    omega
  rw [← Finset.add_sum_erase _ f (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩),he]

theorem past {k : ℕ} (hk : 5 ≤ k) (a b : Word) (j s : ℕ) (hs : 1 ≤ s) :
    f (K := ℝ) k a b (j+1-s) ≤ ratio k ^ (s-1) * f k a b j := by
  have hf := survival (K := ℝ) k a b hk j
  have hr : 1 ≤ ratio k := le_add_of_nonneg_right (div_nonneg (by norm_num) (fac _).le)
  exact le_trans (hf.2 _ (by omega)) (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (by omega)) hf.1.le)

theorem term_le {k : ℕ} (hk : 5 ≤ k) (a b : Word) (j s : ℕ) (hs : 1 ≤ s) :
    ((k+1).factorial : ℝ) * term k (j+1) s a b ≤ f k a b j * charge k a b s := by
  have hp : 0 ≤ (q k s a b : ℝ) / ((k+s).factorial : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (fac _).le
  unfold term charge
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (past hk a b j s hs) hp) (fac _).le) ?_
  exact le_of_eq (by ring)

theorem at_one (k j : ℕ) (a b : Word) :
    ((k+1).factorial : ℝ) * term k (j+1) 1 a b = f k a b j * (load k b a : ℝ) := by
  have he : q k 1 a b = load k b a := by
    rw [q,load,one_step_overlap,one_step_overlap,Nat.add_comm]
  rw [term,he,Nat.add_sub_cancel, mul_left_comm,mul_div_cancel₀ _ (fac _).ne']

theorem rescale (k : ℕ) (y : ℝ) :
    ((k+1).factorial : ℝ) * (y / (k.factorial : ℝ)) = ((k : ℝ)+1)*y := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,mul_div_cancel₀ _ (fac _).ne']

theorem point {k : ℕ} (hk : 5 ≤ k) {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) :
    (load k a b : ℝ) - load k b a - penalty k a b ≤
      ((k+1).factorial : ℝ) * (mass k a b (j+1) - mass k b a (j+1)) / f k a b j := by
  have hf := (survival (K := ℝ) k a b hk j).1
  have hu := mul_le_mul_of_nonneg_left (upper k j ha hne.symm) (fac (k+1)).le
  rw [mul_add,at_one,rescale,Totals.symmetric k a b] at hu
  have hl := mul_le_mul_of_nonneg_left (lower k (j+1) hb hne) (fac (k+1)).le
  rw [first_sum _ (by omega : 1 < k),mul_add,mul_add,at_one,rescale,Finset.mul_sum] at hl
  have ht : (∑ s ∈ Finset.Ico 2 k, ((k+1).factorial : ℝ) * term k (j+1) s a b) ≤
      f k a b j * ∑ s ∈ Finset.Ico 2 k, charge k a b s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => term_le hk a b j s
      (by have := Finset.mem_Ico.mp hs; omega)
  have hs := step (K := ℝ) k a b (by omega) j
  have hp := past hk a b j k (by omega)
  have hv := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 2/(k.factorial : ℝ) from div_nonneg (by norm_num) (fac _).le)
  have hx : f k a b j - f k a b (j+1) ≤
      (2/(k.factorial : ℝ))*(ratio k ^ (k-1)* f k a b j) := by linarith
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ (k : ℝ)+1 by positivity)
  rw [le_div_iff₀ hf,penalty]
  rw [show (1:ℕ)+1=2 by rfl] at hl
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hu,hl,ht,hm]

theorem process_point {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hn : ∀ x, μ {x} = 0) {X : Ω → ℕ → ℝ} (hi : Race.iid P μ X)
    {k : ℕ} (hk : 5 ≤ k) {a b : Word}
    (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) (j : ℕ) :
    (load k a b : ℝ) - load k b a - penalty k a b ≤
      ((k+1).factorial : ℝ) * Race.advantage P X k a b (j+1) / f k a b j := by
  rw [Race.advantage,Race.process_mass hn hi,Race.process_mass hn hi]
  exact point hk ha hb hne j

end Penney.Point
end

section

/-! Uniform error bounds for the time comparison, including k = 8. -/
namespace Penney.Tail
open Penney.Finite Penney.TimeLaw Penney.Overlap Penney.Loss Penney.Point

theorem budgets {k : ℕ} (hk : 8 ≤ k) :
    5760 * (k-1) ≤ k.factorial ∧ 4480 * (k+1) ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h := Nat.mul_le_mul_right k.factorial (by omega : 2 ≤ k+1)
    omega

theorem growth {k : ℕ} (hk : 8 ≤ k) {s : ℕ} (hs : s ≤ k) :
    ratio k ^ (s-1) ≤ 40320 / 40292 := by
  have hf := fac (K := ℝ) k
  have he : 5760 * ((s-1 : ℕ) : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.le_trans (Nat.mul_le_mul_left 5760 (Nat.sub_le_sub_right hs 1)) (budgets hk).1
  have hp : ((s-1 : ℕ) : ℝ) * (4/(k.factorial : ℝ)) ≤ 28/40320 := by
    rw [← mul_div_assoc, div_le_iff₀ hf]
    linarith
  have hx := Survival.power_budget (4/(k.factorial : ℝ)) (by positivity) (s-1)
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ ratio k ^ (s-1) by unfold ratio; positivity)
  unfold ratio at hm ⊢
  linarith

theorem loss_bound {k : ℕ} (hk : 8 ≤ k) :
    2 * ((k : ℝ)+1) / (k.factorial : ℝ) ≤ 18/40320 := by
  have he : 4480 * ((k : ℝ)+1) ≤ k.factorial := by exact_mod_cast (budgets hk).2
  rw [div_le_iff₀ (fac _)]
  linarith

theorem consecutive (k : ℕ) (hk : 8 ≤ k) :
    10 * (k+1).factorial ≤ (k+2).factorial ∧
    110 * (k+1).factorial ≤ (k+3).factorial ∧
    1320 * (k+1).factorial ≤ (k+4).factorial := by
  have h (s : ℕ) : (8+(s+1)) * (k+s).factorial ≤ (k+s+1).factorial := by
    rw [Nat.factorial_succ (k+s)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : 10 * (k+1).factorial ≤ (k+2).factorial := h 1
  have h₂ : 11 * (k+2).factorial ≤ (k+3).factorial := h 2
  have h₃ : 12 * (k+3).factorial ≤ (k+4).factorial := h 3
  omega

theorem binom_succ (d : ℕ) :
    (2*(d+1)).choose (d+1) ≤ 4 * (2*d).choose d := by
  change (d+1).centralBinom ≤ 4*d.centralBinom
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  rw [Nat.succ_mul_centralBinom_succ,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

noncomputable def W (k s : ℕ) : ℝ :=
  (3/2) * ((2*s).choose s : ℝ) * ((k+1).factorial : ℝ) / ((k+s).factorial : ℝ)

theorem W_nonneg (k s : ℕ) : 0 ≤ W k s := by
  unfold W
  positivity

theorem shrink {k s : ℕ} (hk : 8 ≤ k) (hs : 4 ≤ s) :
    W k (s+1) ≤ (4/13) * W k s := by
  have h₁ : ((2*(s+1)).choose (s+1) : ℝ) ≤ 4 * ((2*s).choose s : ℝ) := by
    exact_mod_cast binom_succ s
  have h₂ : 13 * ((k+s).factorial : ℝ) ≤ ((k+(s+1)).factorial : ℝ) := by
    have hh : 13 * (k+s).factorial ≤ (k+(s+1)).factorial := by
      rw [← Nat.add_assoc,Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hh
  have h₃ := mul_le_mul_of_nonneg_right h₁ (fac (K := ℝ) (k+s)).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg ((2*s).choose s) : (0:ℝ) ≤ _)
  unfold W
  rw [← mul_div_assoc, div_le_div_iff₀ (fac _) (fac _)]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (fac (K := ℝ) (k+1)).le
  have h₆ := mul_le_mul_of_nonneg_right h₄ (fac (K := ℝ) (k+1)).le
  linarith only [h₅,h₆]

theorem four {k : ℕ} (hk : 8 ≤ k) : W k 4 ≤ 105/1320 := by
  have he : 1320 * ((k+1).factorial : ℝ) ≤ ((k+4).factorial : ℝ) := by
    exact_mod_cast (consecutive k hk).2.2
  rw [W,show Nat.choose (2*4) 4 = 70 by decide,div_le_iff₀ (fac _)]
  norm_num
  linarith

theorem geometric {k n : ℕ} (hk : 8 ≤ k) (hn : 4 ≤ n) :
    (∑ s ∈ Finset.Ico 4 n, W k s) + 13/9 * W k n ≤ 13/9 * W k 4 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    linarith only [ih,shrink hk hn]

theorem small_shift {k s m t : ℕ} {a b : Word} (hk : 8 ≤ k) (hs : s ≤ k)
    (hq : q k s a b ≤ m) (ht : 0 < t) (hf : t * (k+1).factorial ≤ (k+s).factorial) :
    charge k a b s ≤ ((m : ℝ)/t) * (40320/40292) := by
  apply mul_le_mul _ (growth hk hs) (by unfold ratio; positivity) (by positivity)
  have h₁ : (q k s a b : ℝ) ≤ m := by exact_mod_cast hq
  have h₂ : (t : ℝ) * ((k+1).factorial : ℝ) ≤ ((k+s).factorial : ℝ) := by exact_mod_cast hf
  rw [div_le_div_iff₀ (fac _) (Nat.cast_pos.mpr ht)]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (fac (K := ℝ) (k+1)).le
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg t)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)
  linarith only [h₄,h₅]

theorem remainder {k : ℕ} {a b : Word} (hk : 8 ≤ k) (hb : b ∈ orders k) :
    ∑ s ∈ Finset.Ico 4 k, charge k a b s ≤ (13/9 * (105/1320)) * (40320/40292) := by
  have ht : (∑ s ∈ Finset.Ico 4 k, W k s) ≤ 13/9 * (105/1320) := by
    linarith only [geometric hk (by omega : 4 ≤ k),W_nonneg k k,four hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 40320/40292))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hs
  unfold charge
  apply mul_le_mul _ (growth hk h₂.le) (by unfold ratio;positivity) (W_nonneg k s)
  have h₃ : 2*q k s a b ≤ 3*(2*s).choose s := by
    rw [q,Nat.add_comm (N k s a b)]
    exact load_bound hb a (by omega) h₂
  have h₄ : 2 * (q k s a b : ℝ) ≤ 3 * ((2*s).choose s : ℝ) := by exact_mod_cast h₃
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (fac _).le)
    (fac _).le

theorem penalty_lt {k : ℕ} {a b : Word} (hk : 8 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b) :
    penalty k a b < 1 := by
  have h₂ : q k 2 a b ≤ 6 := by
    have h := Short.short_load (d := 2) ha hb hne (by decide) (by omega) hl
    exact h
  have h₃ : q k 3 a b ≤ 20 := by
    have h := Short.short_load (d := 3) ha hb hne (by decide) (by omega) hl
    exact h
  have e₂ := small_shift hk (by omega) h₂ (by decide : 0 < 10) (consecutive k hk).1
  have e₃ := small_shift hk (by omega) h₃ (by decide : 0 < 110) (consecutive k hk).2.1
  have e₀ := mul_le_mul (loss_bound hk) (growth hk (le_refl k))
    (by unfold ratio; positivity) (by norm_num)
  have e₄ := remainder (a := a) hk hb
  rw [penalty,first_sum _ (by omega : 2 < k), show (2:ℕ)+1 = 3 by rfl,
    first_sum _ (by omega : 3 < k), show (3:ℕ)+1 = 4 by rfl]
  norm_num at e₂ e₃
  linarith only [e₀,e₂,e₃,e₄]

theorem all_offsets {k : ℕ} {a b : Word} (hk : 8 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b)
    (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by
  cases d with
  | zero => omega
  | succ j =>
    have he : (load k b a : ℝ) + 1 ≤ load k a b := by exact_mod_cast hl
    have ht := penalty_lt hk ha hb hne hl
    have hp := point (by omega : 5 ≤ k) ha hb hne j
    have h₀ := lt_of_lt_of_le (by linarith : 0 < (load k a b : ℝ) - load k b a - penalty k a b) hp
    have hf := (survival (K := ℝ) k a b (by omega) j).1
    rw [lt_div_iff₀ hf,zero_mul,mul_pos_iff_of_pos_left (fac _),sub_pos,
      mass,mass,div_lt_div_iff_of_pos_right (fac _),Nat.cast_lt] at h₀
    exact h₀

end Penney.Tail
end

section

/-! Theorem 3 for all k at least eight, directly on the iid process. -/
namespace Penney.LargeTime
open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Tail Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}

theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 8 ≤ k)
    {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by
  constructor
  · exact fun h => (Race.necessary hn hi ha hb hne h).1
  · exact fun hl d hd => (strict_iff hn hi _ _ _ _).mpr (all_offsets hk ha hb hne hl d hd)

theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 8 ≤ k)
    {a : Word} (ha : a ∈ orders k) :
    ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d :=
  (criterion hn hi hk ha (rotation_reply ha (by omega)).1 (not_rotation ha (by omega))).mpr
    (rotation_advantage ha (by omega))

theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X)
    {k : ℕ} (hk : 8 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) :
    (load k b a < load k a b → 1/2 < p P X k a b) ∧
    (load k a b < load k b a → p P X k a b < 1/2) := by
  rw [p,win_probability hn hi]
  constructor
  · exact fun hl => load_to_total (by omega) ha hb hne hl
      (fun d hd => (all_offsets hk ha hb hne hl d (by omega)).le)
  · intro hl
    have h := load_to_total (by omega) hb ha hne.symm hl
      (fun d hd => (all_offsets hk hb ha hne.symm hl d (by omega)).le)
    linarith [exhaustive (by omega) ha hb hne]

end Penney.LargeTime
end

section

/-! A one-step overlap without a fixed rank is a unit shift in one direction. -/
namespace Penney.Step
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Complement

def rise (k : Nat) (a b : Word) : Prop :=
  ∀ i, i+1 < k → b[i+1]! = a[i]! + 1

theorem len {k : Nat} {a : Word} (ha : a ∈ orders k) : a.length = k := by
  simpa using (mem_orders.mp ha).length_eq

theorem rank {k i : Nat} {a : Word} (ha : a ∈ orders k) (hi : i < k) :
    1 ≤ a[i]! ∧ a[i]! ≤ k := by
  have := len ha
  rw [val_at (by omega)]
  exact range_iff.mp ((mem_orders.mp ha).mem_iff.mp (List.getElem_mem _))

theorem apart {k i j : Nat} {a : Word} (ha : a ∈ orders k) (h : i < j) (hj : j < k) :
    a[i]! ≠ a[j]! := by
  have := len ha
  rw [val_at (by omega),val_at (by omega)]
  have hn := (mem_orders.mp ha).symm.nodup (List.nodup_range' 1)
  exact List.pairwise_iff_getElem.mp hn _ _ _ _ h

theorem at_flip {k i : Nat} {a : Word} (ha : a ∈ orders k) (hi : i < k) :
    (flip k a)[i]! = k+1-a[i]! := by
  have := len ha
  rw [Complement.flip,val_at (by simp; omega),List.getElem_map,val_at (by omega)]

theorem down {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) :
    rise k (flip k a) (flip k b) ↔ ∀ i, i+1 < k → a[i]! = b[i+1]! + 1 := by
  unfold rise
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [at_flip hb hi,at_flip ha (by omega)]
  have := rank ha (by omega : i < k)
  have := rank hb hi
  omega

theorem rot_at {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 1 ≤ k) :
    (rotate a)[0]! = a[k-1]! ∧ ∀ i, i+1 < k → (rotate a)[i+1]! = a[i]! := by
  obtain ⟨t,l,rfl⟩ := decompose ha hk
  have ht : t.length+1 = k := by simpa using len ha
  rw [rotate_eq,List.getElem!_cons_zero]
  constructor
  · rw [val_at (by simp; omega),List.getElem_append_right (by omega)]
    simp [show k-1-t.length = 0 by omega]
  · intro i hi
    rw [List.getElem!_cons_succ,val_at (by omega),val_at (by simp; omega),
        List.getElem_append_left (by omega)]

theorem shift_up (t : Word) : st (t.map Nat.succ) = st t := by
  simp [st,List.map_map,List.countP_map,Function.comp_def]

theorem overlap_of_st {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 1 ≤ k) (he : st b.tail = st a.dropLast) : 0 < overlap k b a := by
  rw [positive_iff ha hk]
  cases k with
  | zero => omega
  | succ k =>
    cases b with
    | nil => have := len hb; simp at this
    | cons r t =>
      exact ⟨r,(mem_orders.mp hb).mem_iff.mp (by simp),by
        rw [reply,← he,List.tail_cons,reconstruct (mem_orders.mp hb)]⟩

theorem fixed_free {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 1 ≤ k) (h : ∀ i, i+1 < k → b[i+1]! ≠ a[i]!) :
    0 < overlap k b a ↔ rise k a b ∨ rise k (flip k a) (flip k b) := by
  rw [down ha hb]
  have la := len ha
  have lb := len hb
  constructor
  · intro hp
    obtain ⟨r,_,hr⟩ := (positive_iff ha hk b).mp hp
    obtain ⟨l,_,_,hl⟩ := (rotation_reply ha hk).2
    have common : ∀ i, i+1 < k → ∃ z, b[i+1]! = liftRank r z ∧ a[i]! = liftRank l z := by
      intro i hi
      refine ⟨(st a.dropLast)[i]!, ?_⟩
      rw [← hr,← (rot_at ha hk).2 i hi,← hl,reply,reply,prepend,prepend,
          List.getElem!_cons_succ,List.getElem!_cons_succ]
      have ht : i < (st a.dropLast).length := by simp [st]; omega
      rw [val_at (by simpa using ht),List.getElem_map,val_at ht,
          val_at (by simpa using ht),List.getElem_map]
      exact ⟨rfl,rfl⟩
    by_cases hrl : r ≤ l
    · left
      intro i hi
      obtain ⟨z,hz,hz'⟩ := common i hi
      have := h i hi
      unfold liftRank at hz hz'
      split at hz <;> split at hz' <;> omega
    · right
      intro i hi
      obtain ⟨z,hz,hz'⟩ := common i hi
      have := h i hi
      unfold liftRank at hz hz'
      split at hz <;> split at hz' <;> omega
  · intro hd
    apply overlap_of_st ha hb hk
    rcases hd with hu | hd
    · have he : b.tail = a.dropLast.map Nat.succ := by
        apply List.ext_getElem (by simp [la,lb])
        intro i hi hj
        have h₁ : i+1 < k := by simp at hi; omega
        have eq := hu i h₁
        rw [val_at (by omega),val_at (by omega)] at eq
        rw [List.getElem_tail,List.getElem_map,List.getElem_dropLast]
        exact eq
      rw [he,shift_up]
    · have he : a.dropLast = b.tail.map Nat.succ := by
        apply List.ext_getElem (by simp [la,lb])
        intro i hi hj
        have h₁ : i+1 < k := by simp at hi; omega
        have eq := hd i h₁
        rw [val_at (by omega),val_at (by omega)] at eq
        rw [List.getElem_dropLast,List.getElem_map,List.getElem_tail]
        exact eq
      rw [he,shift_up]

end Penney.Step
end

section

/-! The two exceptional families. Positions use zero-based indices, values start at one. -/
namespace Penney.Families
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Complement Penney.Step

def M (k : Nat) : Word := (List.range k).map fun i => if i+1 = k then 1 else i+2

def eRank (k i : Nat) := if i%2 = 0 then i/2+1 else k/2+2+i/2

def E (k : Nat) : Word := (List.range k).map (eRank k)

theorem e_three : E 3 = [1,3,2] := by decide

theorem form {k : Nat} {a : Word} (ha : a ∈ orders k) (f : Nat → Nat) :
    a = (List.range k).map f ↔ ∀ i, i < k → a[i]! = f i := by
  have la := len ha
  constructor
  · intro he i hi
    rw [he,val_at (by simp; omega),List.getElem_map,List.getElem_range]
  · intro he
    apply List.ext_getElem (by simp [la])
    intro i hi _
    rw [List.getElem_map,List.getElem_range,← val_at,he i (by omega)]

theorem occurs {k x : Nat} {a : Word} (ha : a ∈ orders k) (hx : 1 ≤ x) (hb : x ≤ k) :
    ∃ i, i < k ∧ a[i]! = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_orders.mp ha).mem_iff.mpr
    (range_iff.mpr ⟨hx,hb⟩))
  exact ⟨i,by rwa [← len ha],(val_at hi).trans he⟩

theorem extremes {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 1 ≤ k) (h : rise k a b) : b[0]! = 1 ∧ a[k-1]! = k := by
  constructor
  · obtain ⟨i,hi,he⟩ := occurs hb (by decide : 1 ≤ 1) hk
    cases i with
    | zero => exact he
    | succ i =>
      have := rank ha (by omega : i < k)
      have := h i hi
      omega
  · obtain ⟨i,hi,he⟩ := occurs ha hk (Nat.le_refl _)
    by_cases hz : i+1 < k
    · have := rank hb hz
      have := h i hz
      omega
    · rwa [show k-1 = i by omega]

theorem mono {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    rise k (rotate a) (rotate a) ↔ a = M k := by
  have hr := (rotation_reply ha (by omega)).1
  obtain ⟨hz,hs⟩ := rot_at ha (by omega)
  rw [M,form ha]
  constructor
  · intro h
    have head := (extremes hr hr (by omega) h).1
    have e : ∀ i, i < k → (rotate a)[i]! = i+1 := by
      intro i hi
      induction i with
      | zero => exact head
      | succ i ih => rw [h i hi,ih (by omega)]
    intro i hi
    split
    · next he => rw [show i = k-1 by omega,← hz,head]
    · rw [← hs i (by omega),e _ (by omega)]
  · intro he
    have e : ∀ i, i < k → (rotate a)[i]! = i+1 := by
      intro i hi
      cases i with
      | zero => rw [hz,he _ (by omega),ite_eq_left (by omega)]
      | succ i => rw [hs _ hi,he _ (by omega),ite_eq_right (by omega)]
    intro i hi
    rw [e _ hi,e _ (by omega)]

theorem alt_positions {k : Nat} {a : Word} (h : ∀ i, i+2 < k → a[i+2]! = a[i]! + 1)
    (hz : a[0]! = 1) (i : Nat) (hi : i < k) :
    a[i]! = if i%2 = 0 then i/2+1 else a[1]! + i/2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact hz
    | 1 => simp
    | j+2 =>
      rw [h j hi,ih j (by omega) (by omega)]
      split <;> split <;> omega

theorem alternate {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    rise k (rotate a) a ↔ k%2 = 1 ∧ a = E k := by
  have hr := (rotation_reply ha (by omega)).1
  obtain ⟨hz,hs⟩ := rot_at ha (by omega)
  rw [E,form ha]
  constructor
  · intro h
    obtain ⟨h0,ht⟩ := extremes hr ha (by omega) h
    rw [show k-1 = k-2+1 by omega,hs _ (by omega)] at ht
    have hp : ∀ i, i+2 < k → a[i+2]! = a[i]! + 1 := by
      intro i hi
      rw [h (i+1) hi,hs i (by omega)]
    have he := alt_positions hp h0
    have hk2 := he (k-2) (by omega)
    have ho : k%2 = 1 := by split at hk2 <;> omega
    have hone : a[1]! = k/2+2 := by split at hk2 <;> omega
    refine ⟨ho,fun i hi => ?_⟩
    rw [he i hi,hone,eRank]
  · rintro ⟨ho,he⟩ i hi
    cases i with
    | zero =>
      rw [hz,he _ (by omega),he _ (by omega)]
      unfold eRank
      split <;> split <;> omega
    | succ i =>
      rw [hs i (by omega),he _ (by omega),he _ (by omega)]
      unfold eRank
      split <;> split <;> omega

theorem rot_flip {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 1 ≤ k) :
    flip k (rotate a) = rotate (flip k a) := by
  obtain ⟨t,l,rfl⟩ := decompose ha hk
  rw [rotate_eq,Complement.flip,Complement.flip,List.map_cons,List.map_append,
      List.map_singleton,rotate_eq]

theorem flip_form {k : Nat} {a c : Word} (ha : a ∈ orders k) :
    flip k a = c ↔ a = flip k c := by
  constructor
  · intro h
    rw [← h,involution ha]
  · intro h
    have hc : c ∈ orders k := by
      have lc := len ha
      rw [h,Complement.flip,List.length_map] at lc
      have inv : flip k (flip k c) = c := by
        have all : ∀ x ∈ c, x ≤ k := by
          intro x hx
          have hm : k+1-x ∈ a := by rw [h]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
          have := range_iff.mp ((mem_orders.mp ha).mem_iff.mp hm)
          omega
        rw [Complement.flip,Complement.flip,List.map_map]
        exact List.map_congr_left (fun x hx => by simp; have := all x hx; omega) |>.trans
          (List.map_id c)
      rw [← inv,← h]
      exact valid ha
    rw [h,involution hc]

theorem self {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    0 < overlap k (rotate a) (rotate a) ↔ a = M k ∨ a = flip k (M k) := by
  have hr := (rotation_reply ha (by omega)).1
  have hh : ∀ i, i+1 < k → (rotate a)[i+1]! ≠ (rotate a)[i]! :=
    fun i hi => Ne.symm (apart hr (by omega) hi)
  rw [fixed_free hr hr (by omega) hh,rot_flip ha (by omega),mono ha hk,
      mono (valid ha) hk,flip_form ha]

theorem cross {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    0 < overlap k a (rotate a) ↔ k%2 = 1 ∧ (a = E k ∨ a = flip k (E k)) := by
  have hr := (rotation_reply ha (by omega)).1
  obtain ⟨hz,hs⟩ := rot_at ha (by omega)
  have hh : ∀ i, i+1 < k → a[i+1]! ≠ (rotate a)[i]! := by
    intro i hi
    cases i with
    | zero =>
      rw [hz]
      exact apart ha (by omega) (by omega)
    | succ i =>
      rw [hs i (by omega)]
      exact Ne.symm (apart ha (by omega) hi)
  rw [fixed_free hr ha (by omega) hh,rot_flip ha (by omega),alternate ha hk,
      alternate (valid ha) hk,flip_form ha,and_or_left]

def special (k : Nat) (a : Word) : Prop :=
  a = M k ∨ a = flip k (M k) ∨ k%2 = 1 ∧ (a = E k ∨ a = flip k (E k))

theorem lemma_four {k : Nat} {a : Word} (ha : a ∈ orders k) (hk : 3 ≤ k) :
    (overlap k a (rotate a) + overlap k (rotate a) (rotate a) = 1 ↔ special k a) ∧
    (overlap k a (rotate a) + overlap k (rotate a) (rotate a) = 0 ↔ ¬ special k a) ∧
    load k (rotate a) a < load k a (rotate a) := by
  have hr := (rotation_reply ha (by omega)).1
  have hm := single_bound hr (by omega) (not_rotation hr (by omega))
  have hc := single_bound hr (by omega) (double_rotation ha hk)
  have hs : special k a ↔ 0 < overlap k (rotate a) (rotate a) ∨ 0 < overlap k a (rotate a) := by
    rw [self ha hk,cross ha hk,special,or_assoc]
  have hx := exclusive ha hk
  refine ⟨?_,?_,rotation_advantage ha hk⟩
  · rw [hs]
    by_cases h : 0 < overlap k (rotate a) (rotate a)
    · have := hx h
      omega
    · omega
  · rw [hs]
    omega

end Penney.Families
end

section

/-! Two different shifts cannot both exceed the half bound. -/
namespace Penney.Seven
open Penney.Finite Penney.Overlap Penney.Loss Penney.Point Penney.TimeLaw

theorem two_shifts {k d e : ℕ} {a : Word} (ha : a ∈ orders k) (b : Word)
    (hde : d < e) (hek : e < k) :
    2 * N k d a b ≤ (2*d).choose d ∨ 2 * N k e a b ≤ (2*e).choose e := by
  by_cases he : a[d]! = b[0]!
  · right
    apply half hek.le
    exact ⟨0,by omega,by simpa [← he] using (Step.apart ha hde hek).symm⟩
  · left
    exact half (by omega) ⟨0,by omega,by simpa using he⟩

theorem one_short {k d : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) (hd : 1 ≤ d) (hk : 2*d+1 ≤ k) (hl : load k b a < load k a b)
    (h : 2 * N k d a b ≤ (2*d).choose d) :
    2 * q k d a b ≤ (2*d).choose d := by
  have ht := Short.exclude ha hb hne hd hk hl
  have hs := self_half hb hd (by omega)
  unfold q
  omega

theorem two_short {k d e : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) (hd : 1 ≤ d) (hde : d < e) (hk : 2*e+1 ≤ k)
    (hl : load k b a < load k a b) :
    2 * q k d a b ≤ (2*d).choose d ∨ 2 * q k e a b ≤ (2*e).choose e :=
  (two_shifts ha b hde (by omega)).imp
    (one_short ha hb hne hd (by omega) hl) (one_short ha hb hne (by omega) hk hl)

theorem seven {a b : Word} (ha : a ∈ orders 7) (hb : b ∈ orders 7) (hne : a ≠ b)
    (hl : load 7 b a < load 7 a b) : penalty 7 a b < 1 := by
  have h₂ : q 7 2 a b ≤ 6 := Short.short_load ha hb hne (by decide) (by decide) hl
  have h₃ : q 7 3 a b ≤ 20 := Short.short_load ha hb hne (by decide) (by decide) hl
  have hor : 2 * q 7 2 a b ≤ 6 ∨ 2 * q 7 3 a b ≤ 20 :=
    two_short ha hb hne (by decide) (by decide) (by decide) hl
  have hp : ∀ s, 1 ≤ s → s < 7 → 2 * q 7 s a b ≤ 3 * (2*s).choose s := by
    intro s hs ht
    rw [q,Nat.add_comm (N 7 s a b)]
    exact load_bound hb a hs ht
  have h₄ : 2 * q 7 4 a b ≤ 210 := hp 4 (by decide) (by decide)
  have h₅ : 2 * q 7 5 a b ≤ 756 := hp 5 (by decide) (by decide)
  have h₆ : 2 * q 7 6 a b ≤ 2772 := hp 6 (by decide) (by decide)
  have e₂ : (q 7 2 a b : ℝ) ≤ 6 := by exact_mod_cast h₂
  have e₃ : (q 7 3 a b : ℝ) ≤ 20 := by exact_mod_cast h₃
  have e₄ : 2 * (q 7 4 a b : ℝ) ≤ 210 := by exact_mod_cast h₄
  have e₅ : 2 * (q 7 5 a b : ℝ) ≤ 756 := by exact_mod_cast h₅
  have e₆ : 2 * (q 7 6 a b : ℝ) ≤ 2772 := by exact_mod_cast h₆
  have either : 2 * (q 7 2 a b : ℝ) ≤ 6 ∨ 2 * (q 7 3 a b : ℝ) ≤ 20 := by
    exact_mod_cast hor
  unfold penalty
  rw [first_sum _ (by decide : 2 < 7),first_sum _ (by decide : 2+1 < 7),
      first_sum _ (by decide : 2+1+1 < 7),first_sum _ (by decide : 2+1+1+1 < 7),
      first_sum _ (by decide : 2+1+1+1+1 < 7)]
  norm_num only [charge,ratio,Finset.Ico_self,Finset.sum_empty,add_zero,Nat.reduceAdd,Nat.reduceSub,
    show Nat.factorial 7 = 5040 by decide,show Nat.factorial 8 = 40320 by decide,
    show Nat.factorial 9 = 362880 by decide,show Nat.factorial 10 = 3628800 by decide,
    show Nat.factorial 11 = 39916800 by decide,show Nat.factorial 12 = 479001600 by decide,
    show Nat.factorial 13 = 6227020800 by decide]
  rcases either with h|h <;> linarith only [h,e₂,e₃,e₄,e₅,e₆]

theorem all_offsets {k : ℕ} {a b : Word} (hk : 7 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b)
    (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by
  cases d with
  | zero => omega
  | succ j =>
    have he : (load k b a : ℝ) + 1 ≤ load k a b := by exact_mod_cast hl
    have ht : penalty k a b < 1 := by
      by_cases he : k = 7
      · subst k
        exact seven ha hb hne hl
      · exact Tail.penalty_lt (by omega) ha hb hne hl
    have hp := point (by omega : 5 ≤ k) ha hb hne j
    have h₀ := lt_of_lt_of_le (by linarith : 0 < (load k a b : ℝ) - load k b a - penalty k a b) hp
    have hf := (survival (K := ℝ) k a b (by omega) j).1
    rw [lt_div_iff₀ hf,zero_mul,mul_pos_iff_of_pos_left (fac _),sub_pos,
      mass,mass,div_lt_div_iff_of_pos_right (fac _),Nat.cast_lt] at h₀
    exact h₀

open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}

theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 7 ≤ k)
    {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by
  constructor
  · exact fun h => (Race.necessary hn hi ha hb hne h).1
  · exact fun hl d hd => (strict_iff hn hi _ _ _ _).mpr (all_offsets hk ha hb hne hl d hd)

theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 7 ≤ k)
    {a : Word} (ha : a ∈ orders k) :
    ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d :=
  (criterion hn hi hk ha (rotation_reply ha (by omega)).1 (not_rotation ha (by omega))).mpr
    (rotation_advantage ha (by omega))

theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X)
    {k : ℕ} (hk : 7 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) :
    (load k b a < load k a b → 1/2 < p P X k a b) ∧
    (load k a b < load k b a → p P X k a b < 1/2) := by
  rw [p,win_probability hn hi]
  constructor
  · exact fun hl => load_to_total (by omega) ha hb hne hl
      (fun d hd => (all_offsets hk ha hb hne hl d (by omega)).le)
  · intro hl
    have h := load_to_total (by omega) hb ha hne.symm hl
      (fun d hd => (all_offsets hk hb ha hne.symm hl d (by omega)).le)
    linarith [exhaustive (by omega) ha hb hne]

end Penney.Seven
end

section

/-! A sharper overlap bound when all left-only values lie on one side of a shared entry. -/
namespace Penney.Pivot
open Penney.Finite Penney.FirstHit Penney.Shift Penney.Overlap

theorem suffix_rank {k d i : ℕ} {u v w : Word} (hw : w ∈ rows k d u v) (hi : i < k) :
    v[i]! ≤ w[d+i]! ∧ w[d+i]! ≤ v[i]! + d := by
  obtain ⟨hp,_,hv⟩ := Finset.mem_filter.mp hw
  have ha := List.mem_toFinset.mp hp
  have hl := Step.len ha
  have hi' : i < (w.drop d).length := by simp; omega
  have he := std_at (w := w) (i := d+i) (by omega)
  rw [st_order (mem_orders.mp ha)] at he
  rw [window,List.take_of_length_le (by simp; omega)] at hv
  have hf := std_at hi'
  rw [hv,List.getElem_drop] at hf
  let p := fun t => decide (t < w[d+i])
  have ht : (w.take d ++ w.drop d).countP p = _ := List.countP_append
  rw [List.take_append_drop] at ht
  have hd : (w.take d).countP p ≤ d :=
    List.countP_le_length.trans (by simp)
  change w[d+i]! = w.countP p + 1 at he
  change v[i]! = (w.drop d).countP p + 1 at hf
  omega

theorem prefix_lt {k d i j : ℕ} {u v w : Word} (hw : w ∈ rows k d u v)
    (hi : i < k) (hj : j < k) : u[i]! < u[j]! ↔ w[i]! < w[j]! := by
  obtain ⟨hp,hu,_⟩ := Finset.mem_filter.mp hw
  have hl := Step.len (List.mem_toFinset.mp hp)
  rw [window,List.drop_zero] at hu
  have li : i < (w.take k).length := by simp; omega
  have lj : j < (w.take k).length := by simp; omega
  rw [← hu,val_at (by simpa [st] using li : i < (st (w.take k)).length),
      val_at (by simpa [st] using lj : j < (st (w.take k)).length),
      st_lt_iff _ li lj,List.getElem_take,List.getElem_take,val_at (by omega),val_at (by omega)]

theorem restrict_left {k d : ℕ} {u v : Word} (hd : d ≤ k) (s : Finset ℕ)
    (h : ∀ w ∈ rows k d u v, ∀ j < d, w[j]! ∈ s) :
    N k d u v ≤ s.card.choose d := by
  rw [N,← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun z => (L d z).toFinset) ?_
    (fun _ hx _ hy he => determined hd hx hy (.inl he))
  intro w hw
  have hz : w ∈ rows k d u v := hw
  change (L d w).toFinset ∈ s.powersetCard d
  rw [Finset.mem_powersetCard,List.toFinset_card_of_nodup
    (List.nodup_append.mp (distinct hd hz)).1]
  refine ⟨?_,(parts hd hz).1⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  have hj' : j < d := by rw [← (parts hd hz).1];exact hj
  change (w.take d)[j] ∈ s
  erw [List.getElem_take,← val_at]
  exact h w hz j hj'

theorem side {k d i : ℕ} {u v : Word} (hi : d+i < k)
    (h : (v[i]! ≤ k-d+1 ∧ ∀ j < d, u[j]! < u[d+i]!) ∨
         (d ≤ v[i]! ∧ ∀ j < d, u[d+i]! < u[j]!)) :
    N k d u v ≤ k.choose d := by
  rcases h with ⟨hm,h⟩|⟨hm,h⟩
  · have eq : (List.range' 1 k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup (List.nodup_range' 1),List.length_range']
    refine (restrict_left (by omega) (List.range' 1 k).toFinset ?_).trans (by rw [eq])
    intro w hw j hj
    have hr := Step.rank (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1) (by omega : j < k+d)
    have ht := (prefix_lt hw (by omega) hi).mp (h j hj)
    have hx := suffix_rank hw (by omega : i < k)
    exact List.mem_toFinset.mpr (range_iff.mpr (by omega))
  · have eq : (List.range' (d+1) k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup (List.nodup_range' 1),List.length_range']
    refine (restrict_left (by omega) (List.range' (d+1) k).toFinset ?_).trans (by rw [eq])
    intro w hw j hj
    have hr := Step.rank (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1) (by omega : j < k+d)
    have ht := (prefix_lt hw hi (by omega)).mp (h j hj)
    have hx := suffix_rank hw (by omega : i < k)
    exact List.mem_toFinset.mpr (List.mem_range'.mpr ⟨w[j]!-(d+1),by omega,by omega⟩)

end Penney.Pivot
end

section

/-! Structure of the only difficult length-six case. -/
namespace Penney.SixShape
open Penney.Finite Penney.Shift Penney.Step Penney.Overlap Penney.Loss

def matchTwo (a b : Word) : Prop := ∀ i, i < 4 → a[2+i]! = b[i]!

theorem tail_vals {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6)
    (h : matchTwo a b) {j : ℕ} (hj : 4 ≤ j) (ht : j < 6) :
    b[j]! = a[0]! ∨ b[j]! = a[1]! := by
  obtain ⟨hl,hu⟩ := rank hb ht
  obtain ⟨i,hi,he⟩ := Families.occurs ha hl hu
  by_cases hy : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact .inl he.symm
    · exact .inr he.symm
  have hn := apart hb (by omega : i-2 < j) ht
  rw [← h (i-2) (by omega),show 2+(i-2)=i by omega,he] at hn
  contradiction

theorem no_return {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6)
    (h : matchTwo a b) : overlap 6 b a = 0 := by
  by_contra! hne
  have hh := Nat.pos_of_ne_zero hne
  have hp := compatible ha (by decide) hh (i := 0) (j := 3) (by decide) (by decide)
  have hq := compatible ha (by decide) hh (i := 3) (j := 4) (by decide) (by decide)
  have hr := compatible ha (by decide) hh (i := 0) (j := 1) (by decide) (by decide)
  have h₄ := tail_vals ha hb h (j := 4) (by decide) (by decide)
  have h₅ := tail_vals ha hb h (j := 5) (by decide) (by decide)
  have hn := apart ha (i := 0) (j := 3) (by decide) (by decide)
  have he := apart ha (i := 0) (j := 1) (by decide) (by decide)
  have hm := apart hb (i := 4) (j := 5) (by decide) (by decide)
  have e₁ := h 1 (by decide)
  have e₂ := h 2 (by decide)
  norm_num only [Nat.reduceAdd] at hp hq hr e₁ e₂
  omega

theorem structure_of_big {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6)
    (hne : a ≠ b) (hl : load 6 b a < load 6 a b) (hbig : 3 < q 6 2 a b) :
    matchTwo a b ∧ ((∀ i, i < 6 → a[i]! = i+1) ∨ (∀ i, i < 6 → a[i]! = 6-i)) := by
  have he := Short.exclude (d := 2) ha hb hne (by decide) (by decide) hl
  have hs : 2 * N 6 2 b b ≤ 6 := self_half hb (by decide) (by decide)
  have h : matchTwo a b := by
    intro i hi
    by_contra hh
    have hu : 2 * N 6 2 a b ≤ 6 :=
      half (by decide : 2 ≤ 6) ⟨i,hi,hh⟩
    unfold q at hbig
    omega
  have hm : 0 < overlap 6 a a := by
    have hn := no_return ha hb h
    unfold load at hl
    omega
  have hd := (fixed_free ha ha (by decide)
    (fun _ hi => Ne.symm (apart ha (by omega) hi))).mp hm
  refine ⟨h,?_⟩
  rcases hd with hu | hd
  · left
    have h₀ := (Families.extremes ha ha (by decide) hu).1
    intro i hi
    induction i with
    | zero => exact h₀
    | succ i ih => rw [hu i hi,ih (by omega)]
  · right
    have hd' := (down ha ha).mp hd
    have h₀ := (Families.extremes (Complement.valid ha) (Complement.valid ha)
      (by decide) hd).1
    rw [at_flip ha (by decide)] at h₀
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have := hd' i hi
      have := ih (by omega)
      omega

theorem estimates {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6)
    (hne : a ≠ b) (hl : load 6 b a < load 6 a b) (hbig : 3 < q 6 2 a b) :
    q 6 3 a b ≤ 10 ∧ q 6 4 a b ≤ 30 := by
  obtain ⟨h,hd⟩ := structure_of_big ha hb hne hl hbig
  have b₀ := h 0 (by decide)
  have b₁ := h 1 (by decide)
  have b₃ := h 3 (by decide)
  have b₄ := tail_vals ha hb h (j := 4) (by decide) (by decide)
  have b₅ := tail_vals ha hb h (j := 5) (by decide) (by decide)
  norm_num only [Nat.reduceAdd] at b₀ b₁ b₃
  have hn : N 6 3 b b = 0 := by
    by_contra he
    have ht := Short.trail hb hb (Nat.pos_of_ne_zero he) 0 (by decide)
    unfold Short.up at ht
    norm_num only [Nat.reduceAdd] at ht
    rcases hd with t|t <;> (
      have := t 0 (by decide)
      have := t 1 (by decide)
      have := t 2 (by decide)
      have := t 3 (by decide)
      have := t 5 (by decide)
      omega)
  have e₃ : 2 * N 6 3 a b ≤ 20 := by
    apply half (by decide : 3 ≤ 6)
    refine ⟨0,by decide,?_⟩
    rw [← b₀]
    exact Ne.symm (apart ha (by decide) (by decide))
  have e₄ : N 6 4 a b ≤ 15 ∧ N 6 4 b b ≤ 15 := by
    rcases hd with t|t
    · constructor
      · apply Pivot.side (i := 0) (by decide)
        left
        refine ⟨by have := t 2 (by decide);omega, ?_⟩
        intro j hj
        rw [t j (by omega),t _ (by decide)]
        omega
      · apply Pivot.side (i := 1) (by decide)
        right
        refine ⟨by have := t 3 (by decide);omega,?_⟩
        intro j hj
        rw [← h j hj,t _ (by omega),show 4+1 = 5 by rfl]
        have := t 0 (by decide)
        have := t 1 (by decide)
        omega
    · constructor
      · apply Pivot.side (i := 0) (by decide)
        right
        refine ⟨by have := t 2 (by decide);omega, ?_⟩
        intro j hj
        rw [t j (by omega),t _ (by decide)]
        omega
      · apply Pivot.side (i := 1) (by decide)
        left
        refine ⟨by have := t 3 (by decide);omega,?_⟩
        intro j hj
        rw [← h j hj,t _ (by omega),show 4+1 = 5 by rfl]
        have := t 0 (by decide)
        have := t 1 (by decide)
        omega
  unfold q
  omega

end Penney.SixShape
end

section

/-! No finite search is needed for length six. -/
namespace Penney.Six
open Penney.Finite Penney.Overlap Penney.Loss Penney.Point Penney.TimeLaw

theorem later {k d e : ℕ} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hd : 1 ≤ d) (hde : d < e) (hk : e < k)
    (h : (2*d).choose d < 2 * N k d a b) :
    q k e a b ≤ (2*e).choose e := by
  have hh := Seven.two_shifts ha b hde hk
  have hs := self_half hb (by omega : 1 ≤ e) hk
  unfold q
  omega

theorem limits {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6)
    (hne : a ≠ b) (hl : load 6 b a < load 6 a b) :
    (q 6 2 a b ≤ 6 ∧ q 6 3 a b ≤ 10 ∧ q 6 4 a b ≤ 30 ∧ q 6 5 a b ≤ 252) ∨
    (q 6 2 a b ≤ 3 ∧ q 6 3 a b ≤ 20 ∧ q 6 4 a b ≤ 105 ∧ q 6 5 a b ≤ 378) ∨
    (q 6 2 a b ≤ 3 ∧ q 6 3 a b ≤ 30 ∧ q 6 4 a b ≤ 70 ∧ q 6 5 a b ≤ 252) := by
  have hp : ∀ s, 1 ≤ s → s < 6 → 2 * q 6 s a b ≤ 3 * (2*s).choose s := by
    intro s hs ht
    rw [q,Nat.add_comm (N 6 s a b)]
    exact load_bound hb a hs ht
  by_cases h : 3 < q 6 2 a b
  · have hh := SixShape.estimates ha hb hne hl h
    have hc : 6 < 2 * N 6 2 a b := by
      by_contra! hle
      have ht : 2 * q 6 2 a b ≤ 6 := Seven.one_short ha hb hne (by decide) (by decide) hl hle
      omega
    exact .inl ⟨Short.short_load ha hb hne (by decide) (by decide) hl,hh.1,hh.2,
      later (d := 2) ha hb (by decide) (by decide) (by decide) hc⟩
  right
  by_cases ht : q 6 3 a b ≤ 20
  · have h₄ : 2 * q 6 4 a b ≤ 210 := hp 4 (by decide) (by decide)
    have h₅ : 2 * q 6 5 a b ≤ 756 := hp 5 (by decide) (by decide)
    left
    omega
  · have h₃ : 2 * q 6 3 a b ≤ 60 := hp 3 (by decide) (by decide)
    have hs : 2 * N 6 3 b b ≤ 20 := self_half hb (by decide) (by decide)
    have hc : 20 < 2 * N 6 3 a b := by unfold q at ht; omega
    exact .inr ⟨by omega,by omega,later (d := 3) ha hb (by decide) (by decide) (by decide) hc,
      later (d := 3) ha hb (by decide) (by decide) (by decide) hc⟩

theorem six {a b : Word} (ha : a ∈ orders 6) (hb : b ∈ orders 6) (hne : a ≠ b)
    (hl : load 6 b a < load 6 a b) : penalty 6 a b < 1 := by
  have hh : ((q 6 2 a b : ℝ) ≤ 6 ∧ (q 6 3 a b : ℝ) ≤ 10 ∧ (q 6 4 a b : ℝ) ≤ 30 ∧ (q 6 5 a b : ℝ) ≤ 252) ∨
    ((q 6 2 a b : ℝ) ≤ 3 ∧ (q 6 3 a b : ℝ) ≤ 20 ∧ (q 6 4 a b : ℝ) ≤ 105 ∧ (q 6 5 a b : ℝ) ≤ 378) ∨
    ((q 6 2 a b : ℝ) ≤ 3 ∧ (q 6 3 a b : ℝ) ≤ 30 ∧ (q 6 4 a b : ℝ) ≤ 70 ∧ (q 6 5 a b : ℝ) ≤ 252) := by
    exact_mod_cast limits ha hb hne hl
  unfold penalty
  rw [first_sum _ (by decide : 2 < 6),first_sum _ (by decide : 2+1 < 6),
      first_sum _ (by decide : 2+1+1 < 6),first_sum _ (by decide : 2+1+1+1 < 6)]
  norm_num only [charge,ratio,Finset.Ico_self,Finset.sum_empty,add_zero,Nat.reduceAdd,Nat.reduceSub,
    show Nat.factorial 6 = 720 by decide,show Nat.factorial 7 = 5040 by decide,
    show Nat.factorial 8 = 40320 by decide,show Nat.factorial 9 = 362880 by decide,
    show Nat.factorial 10 = 3628800 by decide,show Nat.factorial 11 = 39916800 by decide]
  rcases hh with ⟨h,i,j,l⟩|⟨h,i,j,l⟩|⟨h,i,j,l⟩ <;> linarith only [h,i,j,l]

theorem of_penalty {k : ℕ} {a b : Word} (hk : 5 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b)
    (ht : penalty k a b < 1) (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by
  cases d with
  | zero => omega
  | succ j =>
    have he : (load k b a : ℝ) + 1 ≤ load k a b := by exact_mod_cast hl
    have hp := point (by omega : 5 ≤ k) ha hb hne j
    have h₀ := lt_of_lt_of_le (by linarith : 0 < (load k a b : ℝ) - load k b a - penalty k a b) hp
    have hf := (survival (K := ℝ) k a b (by omega) j).1
    rw [lt_div_iff₀ hf,zero_mul,mul_pos_iff_of_pos_left (fac _),sub_pos,
      mass,mass,div_lt_div_iff_of_pos_right (fac _),Nat.cast_lt] at h₀
    exact h₀

theorem all_offsets {k : ℕ} {a b : Word} (hk : 6 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b)
    (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by
  by_cases he : k = 6
  · subst k
    exact of_penalty (by decide) ha hb hne hl (six ha hb hne hl) d hd
  · exact Seven.all_offsets (by omega) ha hb hne hl d hd

open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}

theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 6 ≤ k)
    {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by
  constructor
  · exact fun h => (Race.necessary hn hi ha hb hne h).1
  · exact fun hl d hd => (strict_iff hn hi _ _ _ _).mpr (all_offsets hk ha hb hne hl d hd)

theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : 6 ≤ k)
    {a : Word} (ha : a ∈ orders k) :
    ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d :=
  (criterion hn hi hk ha (rotation_reply ha (by omega)).1 (not_rotation ha (by omega))).mpr
    (rotation_advantage ha (by omega))

theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X)
    {k : ℕ} (hk : 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) :
    (load k b a < load k a b → 1/2 < p P X k a b) ∧
    (load k a b < load k b a → p P X k a b < 1/2) := by
  rw [p,win_probability hn hi]
  constructor
  · exact fun hl => load_to_total (by omega) ha hb hne hl
      (fun d hd => (all_offsets hk ha hb hne hl d (by omega)).le)
  · intro hl
    have h := load_to_total (by omega) hb ha hne.symm hl
      (fun d hd => (all_offsets hk hb ha hne.symm hl d (by omega)).le)
    linarith [exhaustive (by omega) ha hb hne]

end Penney.Six
end

section

/-! Relate zero-based propagation states to one-based complete sample orders. -/
namespace Penney.Prefix
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Shift

def down (a : Word) := a.map (fun x => x-1)
def state (k : Nat) (w : Word) := down (w.take (k-1))

theorem up {k : Nat} {a : Word} (ha : a ∈ orders k) :
    (down a).map Nat.succ = a := by
  rw [down,List.map_map]
  conv => rhs; rw [← List.map_id a]
  apply List.map_congr_left
  intro t ht
  have := range_iff.mp ((mem_orders.mp ha).mem_iff.mp ht)
  simp
  omega

theorem up_state {n : Nat} {w : Word} (hw : w ∈ orders n) (k : Nat) :
    (state k w).map Nat.succ = w.take (k-1) := by
  rw [state,down,List.map_take,List.map_take,← down,up hw]

theorem below_count (s : Word) (r : Nat) :
    s.countP (fun x => x < r) = Propagation.below r s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.countP_cons,ih,Propagation.below]
    simp [Nat.add_comm]

theorem new_order (s : Word) (r : Nat) :
    st (prepend (s.map Nat.succ) (r+1)) = (Propagation.window s r).map Nat.succ := by
  rw [st,prepend,List.map_cons,Propagation.window,List.map_cons]
  congr 1
  · rw [List.countP_cons,List.countP_map,List.countP_map,← below_count]
    simp only [decide_eq_true_eq,Nat.lt_irrefl,ite_false,Nat.add_zero]
    refine congrArg Nat.succ ?_
    apply List.countP_congr
    intro x hx
    simp only [Function.comp_apply,decide_eq_true_eq,liftRank]
    split <;> simp <;> omega
  · simp only [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_def,List.countP_cons,List.countP_map]
    have he : s.countP (fun t => decide (liftRank (r+1) t.succ < liftRank (r+1) x.succ)) =
        Propagation.below x s := by
      simp only [lift_lt,Nat.succ_lt_succ_iff,below_count]
    rw [he]
    have hv : r+1 < liftRank (r+1) x.succ ↔ r ≤ x := by
      unfold liftRank
      split <;> omega
    simp [hv]

theorem allowed_iff {k n : Nat} {a b w : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hw : w ∈ orders n) (hk : 1 ≤ k) (r : Nat) :
    Propagation.allowed (down a) (down b) (state k w) r = true ↔
      window (prepend w (r+1)) k 0 ≠ a ∧ window (prepend w (r+1)) k 0 ≠ b := by
  have he : window (prepend w (r+1)) k 0 =
      (Propagation.window (state k w) r).map Nat.succ := by
    rw [← new_order,up_state hw,window,List.drop_zero]
    cases k with
    | zero => omega
    | succ k => rw [prepend,List.take_succ_cons,← List.map_take];rfl
  have hm (c : Word) (hc : c ∈ orders k) (z : Word) :
      z.map Nat.succ = c ↔ z = down c := by
    conv => lhs; rhs; rw [← up hc]
    exact List.map_inj_right (by intros; omega)
  rw [Propagation.allowed,decide_eq_true_eq,he]
  simp only [ne_eq,hm a ha,hm b hb]

theorem state_next {k n : Nat} {w : Word} (hw : w ∈ orders n) (hk : 2 ≤ k) (hn : k ≤ n)
    (r : Nat) :
    state k (prepend w (r+1)) = Propagation.next (state k w) r := by
  have hl := Step.len hw
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  change down ((prepend w (r+1)).take (j+1)) =
    Propagation.next (down (w.take (j+1))) r
  rw [prepend,List.take_succ_cons,← List.map_take,Propagation.next,down,List.map_cons,
    down,← List.map_dropLast,List.dropLast_eq_take,List.length_take,List.take_take,
    Nat.min_eq_left (by omega : j+1 ≤ w.length),Nat.min_eq_left (by omega : j+1-1 ≤ j+1)]
  congr 1
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t ht
  have hx := range_iff.mp ((mem_orders.mp hw).mem_iff.mp (List.mem_of_mem_take ht))
  simp only [Function.comp_apply,liftRank,Propagation.bump]
  split <;> split <;> omega

theorem later (w : Word) (r k i : Nat) :
    window (prepend w (r+1)) k (i+1) = window w k i := by
  rw [window,prepend,List.drop_succ_cons,← List.map_drop,← List.map_take,
      lift_preserves_order,window]

end Penney.Prefix
end

section

/-! A bijective first-hit recurrence by adjoining one rank on the left. -/
namespace Penney.Branch
open Penney.Finite Penney.FirstHit Penney.Blocks Penney.Prefix

def children (k d : Nat) (a b w : Word) : List Word :=
  (((List.range (k+d+1)).filter (Propagation.allowed (down a) (down b) (state k w))).map
    (fun r => prepend w (r+1)))

theorem unique (k d : Nat) (a b : Word) :
    ((winnerOrders k d a b).flatMap (children k d a b)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_range.filter _)
    intro x y h he
    exact h (Nat.succ.inj (List.cons.inj he).1)
  · apply List.Pairwise.imp _ (nodup_winnerOrders k d a b)
    intro x y h u hu v hv he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    have eq := Nat.succ.inj (List.cons.inj he).1
    subst s
    apply h
    rw [← undo (r+1) x,(List.cons.inj he).2,undo]

theorem nonempty_suffix {k d : Nat} {a b w : Word} (hw : w ∈ winnerOrders k d a b) :
    w ∈ orders (k+d) := mem_orders.mpr (mem_winnerOrders.mp hw).1

theorem enumerate {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 1 ≤ k) (d : Nat) :
    (winnerOrders k (d+1) a b).Perm ((winnerOrders k d a b).flatMap (children k d a b)) := by
  apply (List.perm_ext_iff_of_nodup (nodup_winnerOrders ..) (unique ..)).mpr
  intro z
  rw [List.mem_flatMap]
  constructor
  · intro hz
    have hp : z ∈ orders (k+d+1) := nonempty_suffix (k := k) (d := d+1) hz
    obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp ((all_orders (k+d)).mem_iff.mp hp)
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    cases j with
    | zero => have := range_iff.mp hj;omega
    | succ r =>
      obtain ⟨_,h₁,h₂⟩ := mem_winnerOrders.mp hz
      rw [later] at h₁
      refine ⟨w,mem_winnerOrders.mpr ⟨mem_orders.mp hw,h₁,?_⟩,?_⟩
      · intro i hi
        have hi' := h₂ (i+1) (by omega)
        rwa [later] at hi'
      · apply List.mem_map.mpr
        exact ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (by have := range_iff.mp hj;omega),
          (allowed_iff ha hb hw hk r).mpr (h₂ 0 (by omega))⟩,rfl⟩
  · rintro ⟨w,hw,hz⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hr,ht⟩ := List.mem_filter.mp hr
    obtain ⟨hp,h₁,h₂⟩ := mem_winnerOrders.mp hw
    have hu := (allowed_iff ha hb (nonempty_suffix hw) hk r).mp ht
    have hv := List.mem_range.mp hr
    apply mem_winnerOrders.mpr
    have hv' : r+1 ∈ List.range' 1 (k+d+1) := range_iff.mpr (by omega)
    refine ⟨prepend_perm hp hv',by rw [later,h₁],?_⟩
    intro i hi
    cases i with
    | zero => exact hu
    | succ i =>
      rw [later]
      exact h₂ i (by omega)

theorem sum_children {α : Type} (l : List α) (g : α → List Word) (f : Word → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

def mass (k d t : Nat) (a b : Word) (w : Word) : Nat :=
  Propagation.paths (down a) (down b) t (k+d) (state k w)

theorem first_hits {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 2 ≤ k) (d t : Nat) :
    wins k (d+t) a b = ((winnerOrders k d a b).map (mass k d t a b)).sum := by
  induction t generalizing d with
  | zero =>
    rw [Nat.add_zero,wins_eq_length]
    generalize winnerOrders k d a b = l
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,← ih]
      simp [mass,Propagation.paths,Nat.add_comm]
  | succ t ih =>
    rw [show d+(t+1)=d+1+t by omega,ih (d+1),
      ((enumerate ha hb (by omega) d).map (mass k (d+1) t a b)).sum_nat,sum_children]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    rw [children,List.map_map,mass,Propagation.paths]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mass,state_next (nonempty_suffix hw) hk
      (by omega : k ≤ k+d) r,Nat.add_assoc]

end Penney.Branch
end

section

/-! The signed prefix vector measures the difference between the two first-hit counts. -/
namespace Penney.Signed
open Penney.Finite Penney.FirstHit Penney.Prefix Penney.Branch

def start (k : Nat) (a b : Word) : Propagation.Vector :=
  [(state k b,1),(state k a,-1)]

theorem singleton {k : Nat} {b : Word} (hb : b ∈ orders k) (a : Word) :
    (winnerOrders k 0 a b).Perm [b] := by
  apply (List.perm_ext_iff_of_nodup (nodup_winnerOrders ..) (by simp)).mpr
  intro w
  rw [mem_winnerOrders,List.mem_singleton]
  have he : ∀ z ∈ orders k, window z k 0 = z := by
    intro z hz
    rw [window,List.drop_zero,List.take_of_length_le (Nat.le_of_eq (Step.len hz)),st_order (mem_orders.mp hz)]
  constructor
  · rintro ⟨hw,h,_⟩
    rwa [he w (mem_orders.mpr hw)] at h
  · rintro rfl
    exact ⟨mem_orders.mp hb,he w hb,by intros;omega⟩

theorem from_start {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 2 ≤ k) (d : Nat) :
    wins k d a b = Propagation.paths (down a) (down b) d k (state k b) := by
  have h := first_hits ha hb hk 0 d
  rw [Nat.zero_add,((singleton hb a).map _).sum_nat,List.map_singleton,List.sum_singleton] at h
  exact h

theorem symmetry (a b : Word) (t n : Nat) (s : Word) :
    Propagation.paths a b t n s = Propagation.paths b a t n s := by
  induction t generalizing n s with
  | zero => rfl
  | succ t ih =>
    have ha : Propagation.allowed a b s = Propagation.allowed b a s := by
      funext r
      simp [Propagation.allowed,and_comm]
    rw [Propagation.paths,Propagation.paths,ha]
    apply congrArg List.sum
    exact List.map_congr_left fun r _ => ih _ _

theorem difference {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 2 ≤ k) (d : Nat) :
    (wins k d a b : Int) - wins k d b a =
    Propagation.total (down a) (down b) d k (start k a b) := by
  rw [from_start ha hb hk,from_start hb ha hk,symmetry (down b)]
  simp [Propagation.total,start,Int.sub_eq_add_neg]

theorem all_times {k : Nat} {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hk : 2 ≤ k) (d : Nat) :
    (wins k d a b : Int) - wins k d b a =
      ((Propagation.layers (down a) (down b) d k (start k a b)).map Prod.snd).sum := by
  rw [Propagation.layers_sum,difference ha hb hk]

end Penney.Signed
end

section

/-! Compress equal prefixes, preserving the signed mass at every future time. -/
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

theorem radix_perm (i : Nat) (v : Vector) : (radix i v).Perm v := by
  induction i generalizing v with
  | zero => exact List.Perm.refl _
  | succ i ih =>
    match v with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | p::q::v =>
      rw [radix]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm (bit i) _)

def compress (v : Vector) : Vector :=
  (((radix (4*(v.headD ([],0)).1.length) v).foldr push []).filter fun p => p.2 != 0)

def advance (a b : Word) (n : Nat) (v : Vector) : Vector := compress (step a b n v)

theorem reorder {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons,Int.add_left_comm]
  | trans _ _ ha hb => exact ha.trans hb

theorem push_preserves (a b : Word) (t n : Nat) (p : Word × Int) (v : Vector) :
    total a b t n (push p v) = total a b t n (p :: v) := by
  rcases p with ⟨s,i⟩
  cases v with
  | nil => rfl
  | cons q v =>
    rcases q with ⟨z,j⟩
    simp only [push]
    split
    · next h => subst z; exact (merge ..).symm
    · rfl

theorem pack (a b : Word) (t n : Nat) (v : Vector) :
    total a b t n (v.foldr push []) = total a b t n v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [List.foldr_cons,push_preserves]
    unfold total at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]

theorem zeros (a b : Word) (t n : Nat) (v : Vector) :
    total a b t n (v.filter (fun p => p.2 != 0)) = total a b t n v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    unfold total at ih ⊢
    rw [List.filter_cons]
    split
    · simp only [List.map_cons,List.sum_cons,ih]
    · next h =>
      simp at h
      simp [ih,h]

theorem compressed (a b : Word) (t n : Nat) (v : Vector) :
    total a b t n (compress v) = total a b t n v := by
  rw [compress,zeros,pack,total,total]
  exact reorder ((radix_perm _ _).map _)

theorem move (a b : Word) (t n : Nat) (v : Vector) :
    total a b t (n+1) (advance a b n v) = total a b (t+1) n v := by
  rw [advance,compressed,transfer]

def reach (a b : Word) : Nat → Nat → Vector → Vector
  | 0, _, v => v
  | d+1, n, v => reach a b d (n+1) (advance a b n v)

theorem reach_total (a b : Word) (t d n : Nat) (v : Vector) :
    total a b t (n+d) (reach a b d n v) = total a b (d+t) n v := by
  induction d generalizing n v with
  | zero => rw [reach,Nat.add_zero,Nat.zero_add]
  | succ d ih =>
    rw [reach,show n+(d+1) = n+1+d by omega,ih,move,show d+t+1 = d+1+t by omega]

def layer (k d : Nat) (a b : Word) :=
  reach (Prefix.down a) (Prefix.down b) d k (Signed.start k a b)

theorem all_times {k : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k)
    (hk : 2 ≤ k) (d t : Nat) :
    (Finite.wins k (d+t) a b : Int) - Finite.wins k (d+t) b a =
      total (Prefix.down a) (Prefix.down b) t (k+d) (layer k d a b) := by
  rw [layer,reach_total,Signed.difference ha hb hk]

theorem forever {k d : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k)
    (hk : 2 ≤ k) (hg : ∀ p ∈ layer k d a b, Good (k+d) p.1 ∧ 0 ≤ p.2)
    (hp : 0 < ((layer k d a b).map Prod.snd).sum) (j : Nat) (hj : d ≤ j) :
    Finite.wins k j b a < Finite.wins k j a b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ht := propagate (Prefix.down a) (Prefix.down b) (k+d) _ hg hp t
  rw [← all_times ha hb hk d t] at ht
  omega

end Penney.Grouped
end

section

/-! A checkable finite stopping test with a possible tie at time six. -/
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

theorem safe {n : Nat} {p : Word × Int} (h : sound n p = true) :
    Good n p.1 ∧ 0 ≤ p.2 := by
  unfold sound at h
  split at h
  · next x y l he =>
      rw [decide_eq_true_eq] at h
      exact ⟨⟨x,y,l,he,h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩
  · contradiction

theorem future (a b : Word) (f : Bool) (t n : Nat) (v : Vector)
    (h : verify a b f t n v = true) (j : Nat) :
    sign f (n+j) (total a b j n v) = true := by
  induction t generalizing j n v with
  | zero =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      List.all_eq_true,decide_eq_true_eq] at h
    have hp := propagate a b n v (fun p hp => safe (h.1.2 p hp)) h.2 j
    have he : (f && n+j == 6) = false := by
      rcases h.1.1 with hf|ht
      · simp [hf]
      · simp [show n+j ≠ 6 by omega]
    simp [sign,he,hp]
  | succ t ih =>
    rw [verify,Bool.and_eq_true] at h
    cases j with
    | zero => simpa [total,paths] using h.1
    | succ j =>
      have ht := ih _ _ h.2 j
      rwa [move,show n+1+j = n+(j+1) by omega] at ht

theorem certified {k t : Nat} {a b : Word} (ha : a ∈ Finite.orders k) (hb : b ∈ Finite.orders k)
    (hk : 2 ≤ k) (ht : test k t a b = true) (d : Nat) (hd : 0 < d) :
    sign (Finite.exceptional a b) (k+d)
      ((Finite.wins k d a b : Int) - Finite.wins k d b a) = true := by
  cases d with
  | zero => omega
  | succ d =>
    unfold test at ht
    have he := future _ _ _ _ _ _ ht d
    rwa [move,← Signed.difference ha hb hk,show k+1+d = k+(d+1) by omega] at he

end Penney.Horizon
end

section

/-! The four positive cases at length three, up to complementation. -/
namespace Penney.Three
open Penney.Finite

set_option maxHeartbeats 35000000
set_option maxRecDepth 10000

theorem first : Horizon.test 3 1 [1,2,3] [2,1,3] = true := by decide +kernel
theorem second : Horizon.test 3 2 [1,2,3] [3,1,2] = true := by decide +kernel
theorem third : Horizon.test 3 6 [1,3,2] [2,1,3] = true := by decide +kernel
theorem fourth : Horizon.test 3 5 [2,1,3] [3,2,1] = true := by decide +kernel

def cases3 : List (Word × Word) :=
  [([1,2,3],[2,1,3]),([1,2,3],[3,1,2]),([1,3,2],[2,1,3]),([2,1,3],[3,2,1])]

theorem classify : (orders 3).all (fun a => (orders 3).all fun b =>
    !(decide (load 3 b a < load 3 a b)) ||
      (cases3.contains (a,b) || cases3.contains (Complement.flip 3 a,Complement.flip 3 b))) = true := by
  decide +kernel

theorem witness {a b : Word} (hc : (a,b) ∈ cases3) :
    exceptional a b = false ∧ ∃ t, Horizon.test 3 t a b = true := by
  simp [cases3] at hc
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by decide,1,first⟩
  · exact ⟨by decide,2,second⟩
  · exact ⟨by decide,6,third⟩
  · exact ⟨by decide,5,fourth⟩

theorem representative {a b : Word} (ha : a ∈ orders 3) (hb : b ∈ orders 3)
    (hc : (a,b) ∈ cases3) (d : Nat) (hd : 0 < d) :
    wins 3 d b a < wins 3 d a b := by
  obtain ⟨he,t,ht⟩ := witness hc
  have h := Horizon.certified ha hb (by decide) ht d hd
  simp [Horizon.sign,he] at h
  omega

theorem all_offsets {a b : Word} (ha : a ∈ orders 3) (hb : b ∈ orders 3)
    (hl : load 3 b a < load 3 a b) (d : Nat) (hd : 0 < d) :
    wins 3 d b a < wins 3 d a b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp classify a ha) b hb
  simp [hl] at h
  rcases h with he|he
  · exact representative ha hb he d hd
  · have hf := representative (Complement.valid ha) (Complement.valid hb) he d hd
    rwa [Complement.wins_at_every_time hb ha,Complement.wins_at_every_time ha hb] at hf

theorem early_four_a : Horizon.test 4 1 [1,2,3,4] [1,4,2,3] = true := by decide +kernel
theorem early_four_b : Horizon.test 4 2 [1,2,3,4] [2,1,3,4] = true := by decide +kernel

end Penney.Three
end

section

/-! The full statement at three and at all lengths above five. -/
namespace Penney.Process
open Penney.Finite

theorem all_offsets {k : ℕ} {a b : Word} (hk : k = 3 ∨ 6 ≤ k) (ha : a ∈ orders k)
    (hb : b ∈ orders k) (hne : a ≠ b) (hl : load k b a < load k a b)
    (d : ℕ) (hd : 0 < d) : wins k d b a < wins k d a b := by
  rcases hk with rfl|hk
  · exact Three.all_offsets ha hb hl d hd
  · exact Six.all_offsets hk ha hb hne hl d hd

open MeasureTheory Penney.Finite Penney.Race Penney.Totals Penney.Shift
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ}

theorem criterion (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : k = 3 ∨ 6 ≤ k)
    {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k) (hne : a ≠ b) :
    (∀ d, 0 < d → 0 < advantage P X k a b d) ↔ load k b a < load k a b := by
  constructor
  · exact fun h => (Race.necessary hn hi ha hb hne h).1
  · exact fun hl d hd => (strict_iff hn hi _ _ _ _).mpr (all_offsets hk ha hb hne hl d hd)

theorem rotation (hn : ∀ x, μ {x} = 0) (hi : iid P μ X) {k : ℕ} (hk : k = 3 ∨ 6 ≤ k)
    {a : Word} (ha : a ∈ orders k) :
    ∀ d, 0 < d → 0 < advantage P X k a (rotate a) d :=
  (criterion hn hi hk ha (rotation_reply ha (by omega)).1 (not_rotation ha (by omega))).mpr
    (rotation_advantage ha (by omega))

theorem total_sign [IsProbabilityMeasure P] (hn : ∀ x, μ {x} = 0) (hi : iid P μ X)
    {k : ℕ} (hk : k = 3 ∨ 6 ≤ k) {a b : Word} (ha : a ∈ orders k) (hb : b ∈ orders k)
    (hne : a ≠ b) :
    (load k b a < load k a b → 1/2 < p P X k a b) ∧
    (load k a b < load k b a → p P X k a b < 1/2) := by
  rw [p,win_probability hn hi]
  constructor
  · exact fun hl => load_to_total (by omega) ha hb hne hl
      (fun d hd => (all_offsets hk ha hb hne hl d (by omega)).le)
  · intro hl
    have h := load_to_total (by omega) hb ha hne.symm hl
      (fun d hd => (all_offsets hk hb ha hne.symm hl d (by omega)).le)
    linarith [exhaustive (by omega) ha hb hne]

end Penney.Process
end

section

namespace Penney

theorem firstDifference (n a b : ℤ) : (n - b) - (n - a) = a - b := by omega

end Penney
end
