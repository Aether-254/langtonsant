import LightGraph

/-!
# The two-strand linear checker

A slot has horizontal coordinate modulo the winding k, and a score
k·i − P·x, whose order on a translation class is the stable-rank order.
For a two-step move, the score changes by 2k − P·dx. On either
crossing strand, summing these local changes leaves only the starting
coordinate and starting score. The checker uses a single ordered pair
or two ordered pairs in opposite strands, cancelling both unknown starts.
-/
namespace LangtonsAnt.OddTransit.Light
open Node

structure Meter where
  k : Int
  P : Int
  lanes : 2 ≤ k
  pos : 0 < P
  x : Node → Int
  score : Node → Int

namespace Meter
variable (M : Meter) {l r : List Node} {i j : Node}

def before (i j : Node) : Prop := M.k ∣ M.x j - M.x i ∧ M.score i < M.score j

def step (i j : Node) : Prop :=
  M.k ∣ M.x j - M.x i - dx j ∧ M.score j = M.score i + 2*M.k - dx j*M.P

def agrees (i : Node) (d : Delta) : Prop :=
  M.k ∣ M.x i - M.x U - d.strand*(M.x D - M.x U) - d.x ∧
  M.score i = M.score U + d.strand*(M.score D - M.score U) + d.t*(2*M.k) - d.x*M.P

def paid (d : Delta) : Prop :=
  M.k ∣ d.strand*(M.x D - M.x U) + d.x ∧
  0 < d.strand*(M.score D - M.score U) + d.t*(2*M.k) - d.x*M.P

theorem step_agrees {q : Int} {n t : Int}
    (h : M.agrees i ⟨q,n,t⟩) (hs : M.step i j) : M.agrees j ⟨q,n+dx j,t+1⟩ := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := hs
  constructor
  · have h := Int.dvd_add h₁ h₃
    exact (show M.x i - M.x U - q*(M.x D - M.x U) - n + (M.x j - M.x i - dx j) =
      M.x j - M.x U - q*(M.x D - M.x U) - (n + dx j) by omega) ▸ h
  · simp only [Int.add_mul,Int.one_mul] at h₂ ⊢
    omega

theorem locate_agrees {s : Bool} {n t : Int} {ys : List Node}
    (h₀ : M.agrees i ⟨if s then 1 else 0,n,t⟩)
    (ha : ∀ e ∈ arcs (i::ys), M.step e.1 e.2) (hj : j ∈ i::ys) :
    M.agrees j (locate s j n t (i::ys)) := by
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
    M.agrees i (point l r i) := by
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
    have hp := M.pos
    have hne : ¬ M.k ∣ 1 := fun he => by have := Int.eq_one_of_dvd_one (by omega) he;omega
    have hn : d.x ≠ 1 := fun he => hne (he ▸ h.1)
    have hm : d.x ≠ -1 := fun he => hne (Int.dvd_neg.mp (he ▸ h.1))
    have hor : 0 < d.t ∨ d.x < 0 := by
      by_cases ht : 0 < d.t
      · exact .inl ht
      by_cases hx : d.x < 0
      · exact .inr hx
      have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt ht) (by omega : 0 ≤ 2*M.k)
      have := Int.mul_nonneg (Int.le_of_not_gt hx) (by omega : 0 ≤ M.P)
      omega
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

theorem node_mate (h : i ∈ whites) (l r : List Node) : node l r (mate i) := by
  simp [whites] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [node,path,start,finish,mate]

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

theorem accept (hw : l++r ⊆ whites)
    (ha : ∀ e ∈ edges l r, M.step e.1 e.2) (hp : ∀ n ∈ l++r, M.before n (mate n))
    (he : ∀ e ∈ edges l r, lit e = false →
      ∃ w ∈ edges l r, lit w = true ∧ M.before w.1 e.1)
    (hq : (∀ e ∈ edges l r, lit e = true) → l.length ≤ 1 ∧ r.length ≤ 1) :
    admit l r = true := by
  have hd : ∀ d ∈ fees l r, M.paid d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact M.paid_of_before (M.project ha (node_of_white hi))
      (M.project ha (node_mate (hw hi) _ _)) (hp i hi)
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨M.feasible_of_paid hd,List.all_eq_true.mpr ?_⟩,?_⟩
  · intro e h
    cases h₁ : lit e with
    | true => simp
    | false =>
      obtain ⟨w,wh,cl,pr⟩ := he e h h₁
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨w,wh,Bool.and_eq_true_iff.mpr ⟨cl,?_⟩⟩))
      apply M.feasible_of_paid
      intro d hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact M.paid_of_before (M.project ha (node_of_edge wh)) (M.project ha (node_of_edge h)) pr
      · exact hd _ hm
  · by_cases h : (edges l r).all lit = true
    · obtain ⟨hl,hr⟩ := hq (List.all_eq_true.mp h)
      simp [hl,hr]
    · simp [h]

end Meter
end LangtonsAnt.OddTransit.Light
