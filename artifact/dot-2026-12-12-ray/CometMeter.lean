import CometGraph

/-!
# The two-strand linear checker

A slot has horizontal coordinate modulo the winding k, and a score
k·i − P·x, whose order on a translation class is the stable-rank order.
For a two-step move, the score changes by 2k − P·dx. On either
crossing strand, summing these local changes leaves only the starting
coordinate and starting score. The checker uses a single ordered pair
or two ordered pairs in opposite strands, cancelling both unknown starts.
-/
namespace LangtonsAnt.OddTransit.Comet
open Node
open Spark (Delta origin feasible forced adjust compatible)

structure Meter where
  k : Int
  P : Int
  lanes : 2 ≤ k
  speed : 4*k ≤ P
  z : Mode
  x : Node → Int
  score : Node → Int

namespace Meter
variable (M : Meter) {l r : List Node} {i j : Node}

def before (i j : Node) : Prop := M.k ∣ M.x j - M.x i ∧ M.score i < M.score j

def step (i j : Node) : Prop :=
  M.k ∣ M.x j - M.x i - dx M.z j ∧ M.score j = M.score i + 2*M.k - dx M.z j*M.P

def agrees (i : Node) (d : Delta) : Prop :=
  M.k ∣ M.x i - M.x U - d.strand*(M.x D - M.x U) - d.x ∧
  M.score i = M.score U + d.strand*(M.score D - M.score U) + d.t*(2*M.k) - d.x*M.P

def paid (d : Delta) : Prop :=
  M.k ∣ d.strand*(M.x D - M.x U) + d.x ∧
  0 < d.strand*(M.score D - M.score U) + d.t*(2*M.k) - d.x*M.P

theorem step_agrees {q : Int} {n t : Int}
    (h : M.agrees i ⟨q,n,t⟩) (hs : M.step i j) : M.agrees j ⟨q,n+dx M.z j,t+1⟩ := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := hs
  constructor
  · have h := Int.dvd_add h₁ h₃
    exact (show M.x i - M.x U - q*(M.x D - M.x U) - n + (M.x j - M.x i - dx M.z j) =
      M.x j - M.x U - q*(M.x D - M.x U) - (n + dx M.z j) by omega) ▸ h
  · simp only [Int.add_mul,Int.one_mul] at h₂ ⊢
    omega

theorem locate_agrees {s : Bool} {n t : Int} {ys : List Node}
    (h₀ : M.agrees i ⟨if s then 1 else 0,n,t⟩)
    (ha : ∀ e ∈ arcs (i::ys), M.step e.1 e.2) (hj : j ∈ i::ys) :
    M.agrees j (locate M.z s j n t (i::ys)) := by
  induction ys generalizing i n t with
  | nil =>
    have : j = i := by simpa using hj
    subst j
    exact h₀
  | cons y ys ih =>
    rw [locate]
    split
    · rename_i he
      subst j
      exact h₀
    · rename_i he
      exact ih (M.step_agrees h₀ (ha (i,y) (by simp [arcs])))
        (fun e he => ha e (by rw [arcs]; exact List.mem_cons_of_mem _ he))
        ((List.mem_cons.mp hj).resolve_left he)

theorem root_agrees (s : Bool) : M.agrees (start s) ⟨if s then 1 else 0,0,0⟩ := by
  cases s <;> simp [agrees,start] <;> omega

def node (l r : List Node) (i : Node) : Prop := i ∈ path false l ∨ i ∈ path true r

theorem project (ha : ∀ e ∈ edges l r, M.step e.1 e.2) (hi : node l r i) :
    M.agrees i (point M.z l r i) := by
  unfold point
  split
  · rename_i h
    exact M.locate_agrees (M.root_agrees false)
      (fun e he => ha e (List.mem_append.mpr (.inl he))) h
  · rename_i h
    exact M.locate_agrees (M.root_agrees true)
      (fun e he => ha e (List.mem_append.mpr (.inr he))) (hi.resolve_left h)

theorem paid_of_before {a b : Delta} (hi : M.agrees i a) (hj : M.agrees j b)
    (hp : M.before i j) : M.paid (b.sub a) := by
  obtain ⟨hi,h₁⟩ := hi
  obtain ⟨hj,h₂⟩ := hj
  obtain ⟨hx,ht⟩ := hp
  simp only [paid,Delta.sub,Int.sub_mul]
  constructor
  · have h := Int.dvd_sub hx (Int.dvd_sub hj hi)
    rw [show b.strand*(M.x D - M.x U) - a.strand*(M.x D - M.x U) + (b.x-a.x) =
          M.x j - M.x i -
            (M.x j - M.x U - b.strand*(M.x D - M.x U) - b.x -
            (M.x i - M.x U - a.strand*(M.x D - M.x U) - a.x)) by omega]
    exact h
  · omega

theorem paid_add {d e : Delta} (hd : M.paid d) (he : M.paid e) : M.paid (d.add e) := by
  obtain ⟨hd,h₁⟩ := hd
  obtain ⟨he,h₂⟩ := he
  simp only [paid,Delta.add,Int.add_mul]
  constructor
  · rw [show d.strand*(M.x D-M.x U) + e.strand*(M.x D-M.x U) + (d.x+e.x) =
        (d.strand*(M.x D-M.x U)+d.x) + (e.strand*(M.x D-M.x U)+e.x) by omega]
    exact Int.dvd_add hd he
  · omega

theorem allow_paid {d : Delta} (h : M.paid d) : d.allow = true := by
  unfold Delta.allow
  by_cases hs : d.strand = 0
  · simp only [paid, hs, Int.zero_mul, Int.zero_add] at h
    have hk := M.lanes
    have hp := M.speed
    have hne : ¬ M.k ∣ 1 := fun he => by have := Int.eq_one_of_dvd_one (by omega) he;omega
    have hn : d.x ≠ 1 := fun he => hne (he ▸ h.1)
    have hm : d.x ≠ -1 := fun he => hne (Int.dvd_neg.mp (he ▸ h.1))
    have hor : 2*d.x < d.t ∨ d.x < 0 := by
      by_cases ht : 2*d.x < d.t
      · exact .inl ht
      by_cases hx : d.x < 0
      · exact .inr hx
      have ht' := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt ht) (by omega : 0 ≤ 2*M.k)
      have hx' := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_not_gt hx)
      rw [Int.mul_comm 2 d.x, Int.mul_assoc, ← Int.mul_assoc 2 2 M.k] at ht'
      exact (Int.not_lt_of_ge (Int.le_trans ht' hx')
        (by have := h.2;omega)).elim
    simp [hs,hn,hm,hor]
  · simp [hs]

theorem feasible_of_paid {ds : List Delta} (h : ∀ d ∈ ds, M.paid d) :
    feasible ds = true := by
  refine List.all_eq_true.mpr fun d hd => Bool.and_eq_true_iff.mpr ⟨M.allow_paid (h d hd),?_⟩
  exact List.all_eq_true.mpr fun e he => M.allow_paid (M.paid_add (h d hd) (h e he))

theorem node_of_white (hi : i ∈ l++r) : node l r i := by
  rcases List.mem_append.mp hi with h|h
  · exact .inl (by simp [path,h])
  · exact .inr (by simp [path,h])

theorem node_mate (h : i ∈ whites) (hn : i ≠ zeta ∧ i ≠ eta) (l r : List Node) : node l r (mate i) := by
  simp [whites] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [node,path,start,finish,mate] at hn ⊢

theorem arc_mem {e : Node × Node} {p : List Node} (he : e ∈ arcs p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  induction p with
  | nil => simp [arcs] at he
  | cons i p ih =>
    cases p with
    | nil => simp [arcs] at he
    | cons j p =>
      rw [arcs] at he
      rcases List.mem_cons.mp he with rfl|h
      · simp
      · exact ⟨List.mem_cons_of_mem i (ih h).1,List.mem_cons_of_mem i (ih h).2⟩

theorem node_of_edge {e : Node × Node} (he : e ∈ edges l r) : node l r e.1 := by
  rcases List.mem_append.mp he with h|h
  · exact .inl (arc_mem h).1
  · exact .inr (arc_mem h).1

/-- A horizontal displacement known to vanish modulo the drift. -/
def due (d : Delta) := M.k ∣ d.strand*(M.x D - M.x U) + d.x

theorem origin_due {d : Delta} (h : origin d = true) : M.due d := by
  simp [origin] at h
  simp [due,h.1,h.2]

private theorem dvd_of_eq {k x y : Int} (h : k ∣ x) (e : x=y) : k ∣ y := e ▸ h

theorem forced_due {ds : List Delta} {d : Delta}
    (hd : ∀ q∈ds, M.paid q) (hf : forced ds d = true) : M.due d := by
  rcases Bool.or_eq_true_iff.mp hf with h|h
  · exact M.origin_due h
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
  have p := (hd q hq).1
  rcases Bool.or_eq_true_iff.mp h with ha|ha
  · have v := M.origin_due ha
    simp only [due,Delta.add,Int.add_mul] at v
    have m := Int.dvd_sub v p
    unfold due
    exact dvd_of_eq m (by omega)
  · have v := M.origin_due ha
    simp only [due,Delta.sub,Int.sub_mul] at v
    have m := Int.dvd_add v p
    unfold due
    exact dvd_of_eq m (by omega)

theorem due_iff {a b : Delta} (hi : M.agrees i a) (hj : M.agrees j b) (s : Int) :
    M.due (adjust (b.sub a) s) ↔ M.k ∣ M.x j + s - M.x i := by
  have h := Int.dvd_sub hj.1 hi.1
  simp only [due,adjust,Delta.sub,Int.sub_mul]
  constructor
  · intro hq
    have m := Int.dvd_add h hq
    exact dvd_of_eq m (by omega)
  · intro hq
    have m := Int.dvd_sub hq h
    exact dvd_of_eq m (by omega)

theorem due_zero {a b : Delta} (hi : M.agrees i a) (hj : M.agrees j b) :
    M.due (b.sub a) ↔ M.k ∣ M.x j - M.x i := by
  simpa [adjust,Delta.sub] using M.due_iff hi hj 0

theorem compatible_of_due {ds : List Delta} {off : Delta} {al : Bool}
    (hd : ∀ q∈ds, M.paid q) (ha : M.due off ↔ al=true) : compatible off al ds=true := by
  refine Bool.and_eq_true_iff.mpr ⟨M.feasible_of_paid hd,?_⟩
  cases al
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.not_eq_true']
    cases hf : forced ds off
    · rfl
    · exact (Bool.false_ne_true (ha.mp (M.forced_due hd hf))).elim
  · have ho := ha.mpr rfl
    have hk := M.lanes
    have hn : ¬M.k ∣ 1 := fun hi => by have := Int.eq_one_of_dvd_one (by omega) hi;omega
    have ne (i : Int) (h : forced ds (adjust off i)=true) : M.k ∣ i := by
      have hw := M.forced_due hd h
      simp only [due,adjust] at hw ho
      have m := Int.dvd_sub hw ho
      exact dvd_of_eq m (by omega)
    have hx : forced ds (adjust off (-1)) ≠ true := fun e => hn (Int.dvd_neg.mp (ne _ e))
    have hy : forced ds (adjust off 1) ≠ true := fun e => hn (ne _ e)
    simp [hx,hy]

end Meter
end LangtonsAnt.OddTransit.Comet
