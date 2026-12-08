import Std

namespace A211

-- Integer-scaled budgets: choose a common positive denominator for rational data.
def pref (b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => pref b n + b n

theorem zero_budget_wrap (b : Nat → Int) (n : Nat) (hz : pref b (n+1) = 0) :
    pref b 0 - pref b n = b n := by
  simp only [pref] at *
  omega

theorem off_step (b : Nat → Int) (n : Nat) : pref b (n+1)-pref b n=b n := by
  simp only [pref]
  omega

theorem cyclic_off (b : Nat → Int) (n k : Nat) (hk : k≤n)
    (hz : pref b (n+1)=0) :
    pref b (if k<n then k+1 else 0)-pref b k=b k := by
  by_cases h : k<n
  · rw [ite_eq_left h]
    exact off_step b k
  · have he : k=n := by omega
    subst k
    rw [ite_eq_right h]
    exact zero_budget_wrap b n hz

theorem off_unique (b x : Nat → Int)
    (h : ∀ k, x (k+1)-x k=b k) (n : Nat) : x n = pref b n+x 0 := by
  induction n with
  | zero => simp [pref]
  | succ n ih => have := h n; simp only [pref]; omega

theorem arc_budget (dt : Nat → Int) (off : Nat → Int) (q beta : Int)
    (h : ∀ k, off (k+1)-off k=q-beta*dt k) (n : Nat) :
    off n-off 0 = q*(n : Int)-beta*pref dt n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have := h n
    simp only [pref, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    omega

theorem weight_identity (a z oa oz m beta t q : Int)
    (h : oz-oa=m-beta*t) :
    4*q*(z-a)-(m-beta*t) = (oa-4*q*a)-(oz-4*q*z) := by
  simp only [Int.mul_sub]
  omega

theorem monotone_of_steps (h : Nat → Int) (n : Nat)
    (hs : ∀ k, k<n → h k ≤ h (k+1)) :
    ∀ i j, i ≤ j → j ≤ n → h i ≤ h j := by
  intro i j hij hj
  induction j with
  | zero =>
    have he : i=0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases he : i=j+1
    · subst i; omega
    · have := ih (by omega) (by omega)
      have := hs j (by omega)
      omega

theorem drop_iff_consecutive (h : Nat → Int) (n : Nat) :
    (∃ i j, i<j ∧ j≤n ∧ h j<h i) ↔ (∃ k, k<n ∧ h (k+1)<h k) := by
  constructor
  · rintro ⟨i,j,hij,hjn,hd⟩
    apply Classical.byContradiction
    intro hn
    have hs : ∀ k, k<n → h k ≤ h (k+1) := by
      intro k hk
      apply Classical.byContradiction
      intro hh
      exact hn ⟨k,hk,by omega⟩
    have := monotone_of_steps h n hs i j (by omega) hjn
    omega
  · rintro ⟨k,hk,hd⟩
    exact ⟨k,k+1,by omega,by omega,hd⟩

def pairSum (f : Int → Int) : List (Int × Int) → Int
  | [] => 0
  | (x,y)::es => f y-f x+pairSum f es

theorem pair_sum_marginals (f : Int → Int) (es : List (Int × Int)) :
    pairSum f es = (es.map (fun e => f e.2)).sum-(es.map (fun e => f e.1)).sum := by
  induction es with
  | nil => simp [pairSum]
  | cons e es ih => simp only [pairSum,List.map_cons,List.sum_cons]; omega

theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => omega

theorem repair_preserves (f : Int → Int) (es fs : List (Int × Int))
    (hl : (es.map Prod.fst).Perm (fs.map Prod.fst))
    (hr : (es.map Prod.snd).Perm (fs.map Prod.snd)) : pairSum f es=pairSum f fs := by
  have h1 := perm_sum (hl.map f)
  have h2 := perm_sum (hr.map f)
  simp only [List.map_map, Function.comp_def] at h1 h2
  rw [pair_sum_marginals,pair_sum_marginals,h1,h2]

inductive QWalk {O : Type} (z : O → Int) : O → O → Int → Prop where
  | nil (a : O) : QWalk z a a 0
  | cons {a b c : O} {w s : Int} (edge : w ≤ z b-z a)
      (rest : QWalk z b c s) : QWalk z a c (w+s)

theorem walk_bound {O : Type} {z : O → Int} {a b : O} {s : Int}
    (h : QWalk z a b s) : s ≤ z b-z a := by
  induction h with
  | nil => omega
  | cons edge _ ih => omega

theorem cycle_nonpositive {O : Type} {z : O → Int} {a : O} {s : Int}
    (h : QWalk z a a s) : s ≤ 0 := by have := walk_bound h; omega

theorem positive_cycle_impossible {O : Type} {z : O → Int} {a : O} {s : Int}
    (h : QWalk z a a s) (hp : 0<s) : False := by
  have := cycle_nonpositive h
  omega

theorem owner_edge {V O : Type} (off : V → Int) (owner : V → O) (z : O → Int)
    (u v : V) (q : Int) :
    4*q ≤ (off v+z (owner v))-(off u+z (owner u)) ↔
      4*q+off u-off v ≤ z (owner v)-z (owner u) := by omega

def below (t : Int) (xs : List Int) : Nat := xs.countP (fun x => decide (x ≤ t))

theorem below_zero (xs : List Int) (t : Int) (h : ∀ x ∈ xs, t<x) : below t xs=0 := by
  apply List.countP_eq_zero.mpr
  intro x hx
  have := h x hx
  simp [show ¬ x ≤ t by omega]

theorem below_perm {xs ys : List Int} (h : xs.Perm ys) (t : Int) :
    below t xs=below t ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [below,List.countP_cons] at *; omega
  | swap => simp only [below,List.countP_cons]; omega
  | trans _ _ ih1 ih2 => omega

inductive Matching : List Int → List Int → Prop where
  | nil : Matching [] []
  | cons {x y : Int} {xs ys : List Int} : x≤y → Matching xs ys → Matching (x::xs) (y::ys)

theorem matching_prefix {xs ys : List Int} (h : Matching xs ys) :
    xs.length=ys.length ∧ ∀ t, below t ys ≤ below t xs := by
  induction h with
  | nil => simp [below]
  | @cons x y xs ys hxy _ ih =>
    constructor
    · simp only [List.length_cons]; omega
    · intro t
      have := ih.2 t
      simp only [below,List.countP_cons] at *
      by_cases hx : x≤t <;> by_cases hy : y≤t <;> simp [hx,hy] <;> omega

theorem sorted_of_prefix (xs ys : List Int)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (hlen : xs.length=ys.length) (hp : ∀ t, below t ys ≤ below t xs) :
    Matching xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Matching.nil
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨hxm,hxt⟩ := List.pairwise_cons.mp hx
      obtain ⟨hym,hyt⟩ := List.pairwise_cons.mp hy
      have hxy : x≤y := by
        apply Classical.byContradiction
        intro hn
        have hz : below y (x::xs)=0 := below_zero _ _ (by
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · omega
          · have := hxm a ha; omega)
        have hh := hp y
        rw [hz] at hh
        simp [below] at hh
      apply Matching.cons hxy
      apply ih ys hxt hyt (by simpa using hlen)
      · intro t
        by_cases ht : y≤t
        · have hxt' : x≤t := by omega
          have hh := hp t
          simp only [below,List.countP_cons,ht,hxt',decide_true,ite_true] at hh
          unfold below
          omega
        · have hz : below t ys=0 := below_zero _ _ (by
            intro a ha
            have := hym a ha
            omega)
          rw [hz]
          omega

theorem ordered_repair_iff (xs ys : List Int)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (∃ zs, zs.Perm ys ∧ Matching xs zs) ↔
      (xs.length=ys.length ∧ Matching xs ys) := by
  constructor
  · rintro ⟨zs,hperm,hmatch⟩
    have hm := matching_prefix hmatch
    have hl := hperm.length_eq
    have hp : ∀ t, below t ys ≤ below t xs := by
      intro t
      rw [← below_perm hperm t]
      exact hm.2 t
    exact ⟨by omega,sorted_of_prefix xs ys hx hy (by omega) hp⟩
  · rintro ⟨_,hm⟩
    exact ⟨ys,List.Perm.refl _,hm⟩

end A211

#print axioms A211.zero_budget_wrap
#print axioms A211.cyclic_off
#print axioms A211.off_step
#print axioms A211.off_unique
#print axioms A211.arc_budget
#print axioms A211.weight_identity
#print axioms A211.drop_iff_consecutive
#print axioms A211.repair_preserves
#print axioms A211.cycle_nonpositive
#print axioms A211.positive_cycle_impossible
#print axioms A211.owner_edge
#print axioms A211.ordered_repair_iff
#print axioms A211.sorted_of_prefix
