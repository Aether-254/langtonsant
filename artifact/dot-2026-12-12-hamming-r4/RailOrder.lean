import RailClassify

/-!
# Fixed-pose Hamming counts

An anchor at the very same pose allows shorter lines than a global
anchor. The smaller-radius charge keeps the prescribed pose.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge BoardTrace

def Hit (p : Point) (d : Direction) (c : Board) (k : Nat) (u : State) :=
  u.pos=p ∧ u.dir=d ∧ Ball c k u

def Uniform (k C : Nat) :=
  ∀ p d c s n, count (Hit p d c k) s n ≤ C

def Charge (p : Point) (d : Direction) (c : Board) (k : Nat) (xs : List Point) (u : State) :=
  ∃ q ∈ xs, Hit p d (flip c q) k u

def Vacant (p : Point) (d : Direction) (c : Board) (u : State) :=
  ∃ r ∈ dirs, u.pos=p ∧ u.dir=d ∧ Clear c r u

def Clean (c : Board) (xs : List Point) (u : State) :=
  ∀ q ∈ xs, u.board q=c q

def Costs (k M J : Nat) :=
  ∀ p d c s, ∀ a : Anchor s c k, (run s a.time).pos=p → (run s a.time).dir=d →
    ∃ X Y : List Int, X.length≤M ∧ Y.length≤M ∧
    ∃ E : State → Prop, (∀ n, count E s n ≤ J) ∧
    ∀ i, Hit p d c k (run s i) → Crowded p c (run s i) →
      Clean c (Anchor.grid X Y) (run s i) → E (run s i)

theorem count_le {P Q : State → Prop} {s : State} {n : Nat}
    (h : ∀ i < n, P (run s i) → Q (run s i)) : count P s n ≤ count Q s n := by
  apply (show (slots P s n).Nodup from List.nodup_range.filter _).length_le_of_subset
  intro i hi
  obtain ⟨hl,hp⟩ := mem_slots.mp hi
  exact mem_slots.mpr ⟨hl,h i hl hp⟩

theorem union_le {P Q : State → Prop} {s : State} {n A B : Nat}
    (h : count P s n ≤ A) (g : count Q s n ≤ B) :
    count (fun u => P u ∨ Q u) s n ≤ A+B :=
  Nat.le_trans (count_cases (Q:=P) (R:=Q) (fun _ _ h => h)) (Nat.add_le_add h g)

theorem charge {k C : Nat} (h : Uniform k C) (p d c xs s n) :
    count (Charge p d c k xs) s n ≤ xs.length*C :=
  count_union xs (fun q => Hit p d (flip c q) k) (fun _ _ => h _ _ _ _ _)

theorem vac (p d c s n) : count (Vacant p d c) s n ≤ 4 := by
  change _ ≤ dirs.length*1
  unfold Vacant
  apply count_union dirs
  intro r _
  apply count_unique
  rintro i j ⟨hi,hd,hc⟩ ⟨hj,he,hf⟩
  exact clear_unique s hc hf (hi.trans hj.symm) (hd.trans he.symm)

theorem lower {k : Nat} {p d c u xs} (h : Hit p d c (k+1) u) (he : ¬ Clean c xs u) :
    Charge p d c k xs u := by
  simp only [Clean,Classical.not_forall] at he
  obtain ⟨q,hq,hm⟩ := he
  exact ⟨q,hq,h.1,h.2.1,shrink h.2.2 hm⟩

theorem relax {k C M J : Nat} (h : Uniform k C) (hr : Costs (k+1) M J) :
    Uniform (k+1) (M*M*C+(4+J)) := by
  intro p d c s n
  by_cases hw : ∃ i, Hit p d c (k+1) (run s i)
  · obtain ⟨i,hp,hd,xs,hl,hc⟩ := hw
    let a : Anchor s c (k+1) := ⟨i,xs,hl,hc⟩
    obtain ⟨X,Y,hx,hy,E,hE,he⟩ := hr p d c s a hp hd
    have hg := charge h p d c (Anchor.grid X Y) s n
    rw [Anchor.grid_length] at hg
    have hh := Nat.le_trans hg (Nat.mul_le_mul_right C (Nat.mul_le_mul hx hy))
    apply Nat.le_trans _ (union_le hh (union_le (vac p d c s n) (hE n)))
    apply count_le
    intro j _ hj
    by_cases hcl : Clean c (Anchor.grid X Y) (run s j)
    · right
      by_cases hcr : Crowded p c (run s j)
      · exact Or.inr (he j hj hcr hcl)
      · unfold Crowded at hcr
        obtain ⟨r,hn⟩ := Classical.not_forall.mp hcr
        refine Or.inl ⟨r,mem_dirs r,hj.1,hj.2.1,?_⟩
        intro q hq
        rw [hj.1] at hq
        exact Classical.byContradiction fun hne => hn ⟨q,hq,hne⟩
    · exact Or.inl (lower hj hcl)
  · rw [count_none (fun i _ h => hw ⟨i,h⟩)]
    exact Nat.zero_le _

private theorem apart_two {p d c s} {i j : Nat} (ha : Hit p d c 1 (run s i))
    (hb : Hit p d c 1 (run s j)) (h : i<j) : False := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [run_add] at hb
  obtain ⟨hp,hd,xs,hx,hs⟩ := ha
  obtain ⟨hp',hd',ys,hy,ht⟩ := hb
  let R : Return := ⟨run s i,n,by omega,hp'.trans hp.symm,hd'.trans hd.symm⟩
  have cover (q : Point) (hc : R.Changed q) : q∈xs++ys := by
    apply List.mem_append.mpr
    by_cases hh : (run s i).board q=c q
    · exact Or.inr (ht q (fun he => hc (hh.trans he.symm)))
    · exact Or.inl (hs q hh)
  obtain ⟨a,b,y,z,hab,hyz,hf⟩ := R.corners cover (by rw [List.length_append];omega)
  have hu : [(a,y),(b,y),(a,z)].Nodup := by
    simp
    omega
  have hv : [(a,y),(b,y),(a,z)] ⊆ xs++ys := by
    intro q hq
    apply cover q
    rw [hf]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> simp
  have : 3≤(xs++ys).length := hu.length_le_of_subset hv
  rw [List.length_append] at this
  omega

theorem one : Uniform 1 1 := by
  intro p d c s n
  apply count_unique
  intro i j hi hj
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (apart_two hi hj h).elim
  · exact h
  · exact (apart_two hj hi h).elim

theorem under_four {k : Nat} (hk : k<4) : Costs k (k+1) 0 := by
  intro p d c s a hp _
  refine ⟨line a false,line a true,line_length a _,line_length a _,fun _ => False,?_,?_⟩
  · intro n
    exact Nat.le_of_eq (count_none (fun _ _ h => h))
  intro i hi hc hg
  have hq := hi.1.trans hp.symm
  have head (b : Bool) : coord b p∈line a b := List.mem_cons.mpr (Or.inl (by rw [hp]))
  rcases split_axis hc (head false) (head true) hg with h|h
  · exact Nat.not_le_of_gt hk (spend hi.2.2 h (paired_line a false hq (fun _ hh => hh)))
  · exact Nat.not_le_of_gt hk
      (spend (spins hi.2.2 true) h (paired_line a true hq (fun _ hh => hh)))

theorem two : Uniform 2 13 := relax one (under_four (by decide))
theorem three : Uniform 3 212 := relax two (under_four (by decide))

theorem globalize {k C : Nat} (h : Uniform k C) (c : Board) (s : State) (n : Nat) :
    count (Ball c k) s n ≤ (2*k+3)^2*(4*C) := by
  by_cases hw : ∃ i, Ball c k (run s i)
  · obtain ⟨i,xs,hl,hc⟩ := hw
    let a : Anchor s c k := ⟨i,xs,hl,hc⟩
    let P := fun p u => ∃ d ∈ dirs, Hit p d c k u
    have hd (p : Point) : count (P p) s n ≤ 4*C :=
      count_union dirs (fun d => Hit p d c k) (fun _ _ => h _ _ _ _ _)
    rw [← a.poses_length]
    apply Nat.le_trans _ (count_union a.poses P (fun p _ => hd p))
    exact count_le fun j _ hj => ⟨_,a.on_grid hj,_,mem_dirs _,rfl,rfl,hj⟩
  · rw [count_none (fun i _ h => hw ⟨i,h⟩)]
    exact Nat.zero_le _

end LangtonsAnt.Hamming.Rails
