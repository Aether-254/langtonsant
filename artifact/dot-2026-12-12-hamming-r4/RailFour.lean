import RailOrder
import RailThin

/-!
# Uniform finite occupation at Hamming radius four

The grid costs at most 9² smaller fixed-pose balls. Off it, charge
one of four agreeing quadrants or one of eight oriented domino labels.
-/
namespace LangtonsAnt.Hamming.Rails
open BoardTrace Ridge

def Bucket (t x : Int) (k r : Nat) :=
  x=t-(k: Int)-1+(r:Int) ∨ x=t+1+(r:Int)

theorem bucket_mem {t x : Int} {k : Nat} (h : (x-t).natAbs≤k+1) :
    ∃ r∈List.range (k+2), Bucket t x k r := by
  by_cases he : x≤t
  · exact ⟨(x + (k:Int)+1-t).toNat,List.mem_range.mpr (by omega),Or.inl (by omega)⟩
  · exact ⟨(x-t-1).toNat,List.mem_range.mpr (by omega),Or.inr (by omega)⟩

theorem bucket_eq {t x y : Int} {k r : Nat} (h : (y-x).natAbs≤k+1)
    (hx : Bucket t x k r) (hy : Bucket t y k r) : x=y := by
  unfold Bucket at hx hy
  omega

def Code (t : Point) (k : Nat) (c : Board) (a b : Nat) (v : Bool) (u : State) :=
  Ball c k u ∧ Bucket t.1 u.pos.1 k a ∧ Bucket t.2 u.pos.2 k b ∧ positive u.dir=v

theorem code_pose {p k c a b v s} {i j : Nat} (h : Code p k c a b v (run s i))
    (g : Code p k c a b v (run s j)) :
    (run s i).pos=(run s j).pos ∧ (run s i).dir=(run s j).dir := by
  obtain ⟨hx,hy⟩ := heads h.1 g.1
  have hp : (run s i).pos=(run s j).pos :=
    Prod.ext (bucket_eq hx h.2.1 g.2.1) (bucket_eq hy h.2.2.1 g.2.2.1)
  have he := same_cell_same_axis s hp
  have hv := h.2.2.2.trans g.2.2.2.symm
  refine ⟨hp,?_⟩
  generalize (run s i).dir=x at he hv ⊢
  generalize (run s j).dir=y at he hv ⊢
  cases x <;> cases y <;> simp [positive,Direction.horizontal] at he hv ⊢

/-- Two possible headings per position, at most k+2 distinct values
of each coordinate across all hits, not just for a single time window. -/
theorem compress {k C : Nat} (h : Uniform k C) (c : Board) (s : State) (n : Nat) :
    count (Ball c k) s n ≤ (k+2)*((k+2)*(2*C)) := by
  by_cases hw : ∃ i, Ball c k (run s i)
  · obtain ⟨i,hi⟩ := hw
    let t := (run s i).pos
    let rs := List.range (k+2)
    let vs := [false,true]
    have single (a b : Nat) (v : Bool) : count (Code t k c a b v) s n ≤ C := by
      by_cases he : ∃ j, Code t k c a b v (run s j)
      · obtain ⟨j,hj⟩ := he
        apply Nat.le_trans _ (h (run s j).pos (run s j).dir c s n)
        apply count_le
        intro l _ hl
        obtain ⟨hp,hd⟩ := code_pose hl hj
        exact ⟨hp,hd,hl.1⟩
      · rw [count_none (fun j _ h => he ⟨j,h⟩)]
        exact Nat.zero_le _
    have hr : rs.length=k+2 := List.length_range
    have bound (a b : Nat) :
        count (fun u => ∃ v∈vs, Code t k c a b v u) s n ≤ 2*C :=
      count_union vs (Code t k c a b) (fun v _ => single a b v)
    have row (a : Nat) :
        count (fun u => ∃ b∈rs, ∃ v∈vs, Code t k c a b v u) s n ≤ rs.length*(2*C) :=
      count_union rs (fun b u => ∃ v∈vs, Code t k c a b v u) (fun b _ => bound a b)
    rw [← hr]
    apply Nat.le_trans _ (count_union rs (fun a u => ∃ b∈rs, ∃ v∈vs, Code t k c a b v u) (fun a _ => row a))
    apply count_le
    intro j _ hj
    obtain ⟨hx,hy⟩ := heads hi hj
    obtain ⟨a,ha,ha'⟩ := bucket_mem hx
    obtain ⟨b,hb,hb'⟩ := bucket_mem hy
    have hv : positive (run s j).dir ∈ vs := by cases positive (run s j).dir <;> simp [vs]
    exact ⟨a,ha,b,hb,_,hv,hj,ha',hb',rfl⟩
  · rw [count_none (fun i _ h => hw ⟨i,h⟩)]
    exact Nat.zero_le _

theorem radius_two (c : Board) (s : State) (n : Nat) :
    count (Ball c 2) s n ≤ 416 := compress two c s n

theorem radius_three (c : Board) (s : State) (n : Nat) :
    count (Ball c 3) s n ≤ 10600 := compress three c s n

def tags : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem mem_tags (t : Bool × Bool) : t ∈ tags := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;> simp [tags]

def Duplex (p : Point) (d : Direction) (c : Board) (b : Bool) (t : Bool × Bool)
    (u : State) :=
  ∃ A : Rack (rotatePoint (rot b) p),
    A.Fit (ref b c) (rotateDir (rot b) d) (rotateState (rot b) u) ∧ A.Thin ∧ A.label=t

def Signal (p : Point) (d : Direction) (c : Board) (b : Bool) (u : State) :=
  ∃ t ∈ tags, Duplex p d c b t u

theorem signal_cost (p d c b s n) : count (Signal p d c b) s n ≤ 4 := by
  change _ ≤ tags.length*1
  unfold Signal
  apply count_union tags
  intro t _
  apply count_unique
  rintro i j ⟨A,ha,ht,hl⟩ ⟨B,hb,ht',hr⟩
  rw [← rotate_run] at ha hb
  exact Rack.unique ha hb ht ht' (hl.trans hr.symm)

theorem tuned {p : Point} {d : Direction} {s : State} {c : Board}
    (a : Anchor s c 4) (hp : (run s a.time).pos=p) (b : Bool) :
    ∃ X : List Int, X.length≤9 ∧ coord b p ∈ X ∧
      ∀ i, Hit p d c 4 (run s i) → Crowded p c (run s i) →
        Wide (rotatePoint (rot b) p) (ref b c) X (rotateState (rot b) (run s i)) →
        Signal p d c b (run s i) := by
  obtain ⟨Z,hz,hZ⟩ := Rack.trim (rotatePoint (rot b) p) (ref b c)
    (rotateDir (rot b) d) (rotateState (rot b) s)
  have hx : line a b ⊆ line a b ++ Z := fun _ h => List.mem_append.mpr (Or.inl h)
  refine ⟨line a b ++ Z,?_,hx (List.mem_cons.mpr (Or.inl (by rw [hp]))),?_⟩
  · rw [List.length_append]
    have := line_length a b
    omega
  intro i hi hc hw
  obtain ⟨A,ha,hl,hr⟩ := shape (spins hi.2.2 b)
    (congrArg (rotatePoint (rot b)) hi.1) (congrArg (rotateDir (rot b)) hi.2.1) hw
    (paired_line a b (hi.1.trans hp.symm) hx) (spin_crowded hc b)
  have hf : A.Found (ref b c) (rotateDir (rot b) d) (rotateState (rot b) s) :=
    ⟨i,by rw [rotate_run];exact ha⟩
  have ht := hZ A hf (fun h => hl (List.mem_append.mpr (Or.inr h)))
    (fun h => hr (List.mem_append.mpr (Or.inr h)))
  exact ⟨A.label,mem_tags _,A,ha,ht,rfl⟩

theorem four_cost : Costs 4 9 8 := by
  intro p d c s a hp _
  obtain ⟨X,hx,hp₁,hX⟩ := tuned (d:=d) a hp false
  obtain ⟨Y,hy,hp₂,hY⟩ := tuned (d:=d) a hp true
  refine ⟨X,Y,hx,hy,fun u => Signal p d c false u ∨ Signal p d c true u,
    fun n => union_le (signal_cost _ _ _ _ _ _) (signal_cost _ _ _ _ _ _),?_⟩
  intro i hi hc hg
  exact (split_axis hc hp₁ hp₂ hg).imp (hX i hi hc) (hY i hi hc)

theorem four : Uniform 4 17184 := relax three four_cost

end LangtonsAnt.Hamming.Rails

namespace LangtonsAnt.Hamming

theorem four_bound (c : Board) (s : State) (n : Nat) :
    count (Ball c 4) s n ≤ 1237248 := Rails.compress Rails.four c s n

theorem four_finite (c : Board) (s : State) : ∃ T, ∀ n ≥ T, ¬ Ball c 4 (run s n) :=
  eventual_avoid (four_bound c s)
end LangtonsAnt.Hamming
