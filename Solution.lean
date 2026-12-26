module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Std
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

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
    simp [show ¬y < x + 1 by omega, show x < y + 1 by omega] at hu hv
    cases hz <;> cases hu <;> cases hv <;> omega
  · have m : below (y+1) xs ≤ below (x+1) xs := below_mono xs (by omega)
    simp [show ¬x < y + 1 by omega, show y < x + 1 by omega] at hu hv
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

namespace Penney

theorem firstDifference (n a b : ℤ) : (n - b) - (n - a) = a - b := by omega

end Penney
end
