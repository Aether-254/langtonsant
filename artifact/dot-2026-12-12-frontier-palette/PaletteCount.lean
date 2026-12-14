import PaletteSeparation

/-!
# Counting exposed singleton marks behind a record

For span 14+d every completed block of length 18+d forces a
mark on the lowest d+1 levels and another on the highest d+1.
There can be only one exception in total: the final head. The blocks
on the upper side are offset by 6+d columns from the lower blocks.
If 0≤d<14 the two families are disjoint.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0
variable {s : State} {B X : Int} {n N M d : Nat}

def Stack (s : State) (N M : Nat) (x y u v : Int) : Prop :=
  ∃ ps : List Point, ps.Nodup ∧ ps.length=M ∧ ∀ p∈ps,
    x≤p.1 ∧ p.1<y ∧ u≤weight p ∧ weight p≤v ∧ Owed s N p

private theorem push {x y z u v : Int} {p : Point}
    (prev : Stack s N M x y u v) (h : x≤y) (a : y≤p.1) (b : p.1<z)
    (w : u≤weight p ∧ weight p≤v) (ink : Owed s N p) :
    Stack s N (M+1) x z u v := by
  obtain ⟨l,nd,len,ok⟩ := prev
  refine ⟨p::l,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [len],?_⟩
  · intro hit
    have t := (ok p hit).2.1
    omega
  intro t ht
  rcases List.mem_cons.mp ht with eq|old
  · subst t;exact ⟨by omega,b,w.1,w.2,ink⟩
  obtain ⟨l,r,m⟩ := ok t old
  exact ⟨l,by omega,m⟩

def Road (s : State) (n : Nat) (X : Int) : Prop :=
  ∀ Y : Int, X≤Y → Y+17≤(run s n).pos.1 → Separated s n Y

theorem stacks (h : Road s n X) (hn : n≤N)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+d)
    (start : s.pos.1<X-6-d)
    (fresh : ∀ p : Point, X-6-d≤p.1 → s.board p=false)
    (far : X+(M*(d+18) : Nat)-d-1≤(run s n).pos.1) :
    Stack s N M (X-6-d) (X+(M*(d+18) : Nat)-6-d) B (B+d) ∧
    Stack s N M X (X+(M*(d+18) : Nat)) (B+14) (B+14+d) := by
  induction M with
  | zero => constructor <;> exact ⟨[],by simp,by simp,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at far ⊢
    obtain ⟨p,q⟩ := ih (by omega)
    let Y := X+(m*(d+18) : Nat)
    obtain ⟨l,r,payL,payR,hl,hr,wl,wr,_,_⟩ :=
      billed (h Y (by unfold Y;omega) (by unfold Y;omega)) hn band
        (by unfold Y;omega) (fun p hp _ => fresh p (by unfold Y at hp;omega))
    unfold Y at hl hr
    exact ⟨push p (by omega) hl.1 (by omega) wl payL,
      push q (by omega) hr.1 (by omega) wr payR⟩

theorem count {L R : Int} {ps : List Point} (hd : d<14)
    (l : Stack s N M (L-6-d) (R-6-d) B (B+d))
    (r : Stack s N M L R (B+14) (B+14+d))
    (cover : ∀ p : Point, L-6-d≤p.1 → p.1<R →
       (B≤weight p ∧ weight p≤B+d ∨ B+14≤weight p ∧ weight p≤B+14+d) →
       Owed s N p → p∈ps) : 2*M≤ps.length := by
  obtain ⟨a,an,al,am⟩ := l
  obtain ⟨b,bn,bl,bm⟩ := r
  have diff : (a++b).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨an,bn,?_⟩
    intro p hp u hu eq
    have low := (am p hp).2.2.2.1
    have high := (bm u hu).2.2.1
    rw [eq] at low
    omega
  have sub : a++b ⊆ ps := by
    intro p hp
    rcases List.mem_append.mp hp with ha|hb
    · obtain ⟨x,y,m,n,z⟩ := am p ha
      exact cover p x (by omega) (Or.inl ⟨m,n⟩) z
    · obtain ⟨x,y,m,n,z⟩ := bm p hb
      exact cover p (by omega) y (Or.inr ⟨m,n⟩) z
  have c := diff.length_le_of_subset sub
  rw [List.length_append,al,bl] at c
  omega

/-- The supplied list need only cover actual singleton marks. No
hypothesis on the current head is necessary for this one-cell-loss
version, even after a long retreat. -/
theorem record_cost (hd : d<14) (h : Road s n X) (hn : n≤N)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+d)
    (start : s.pos.1<X-6-d)
    (fresh : ∀ p : Point, X-6-d≤p.1 → s.board p=false)
    (far : X+(M*(d+18) : Nat)-d-1≤(run s n).pos.1)
    {ps : List Point}
    (cover : ∀ p : Point, X-6-d≤p.1 → p.1<X+(M*(d+18) : Nat) →
       (B≤weight p ∧ weight p≤B+d ∨ B+14≤weight p ∧ weight p≤B+14+d) →
       Single s N p → p∈ps) :
    2*M≤ps.length+1 := by
  obtain ⟨l,r⟩ := stacks h hn band start fresh far
  change 2*M≤((run s N).pos::ps).length
  apply count hd l r
  intro p a b e occ
  rcases occ with eq|single
  · exact List.mem_cons.mpr (Or.inl eq)
  exact List.mem_cons_of_mem _ (cover p a b e single)

#print axioms stacks
#print axioms count
#print axioms record_cost
end LangtonsAnt.Palette
