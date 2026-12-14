import FourteenWindowInk

/-!
# Counting black rim cells in disjoint advancing windows

The detector is a hypothesis. A block has q+4 even lambda levels
and is observed using q+5 odd levels, sharing one odd level with the
next block. Every prefix containing M whole blocks in an aligned
nonstandard passage has M distinct black cells on each rim at its end.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B X : Int} {q N M : Nat}

/-- M distinct current black cells of the indicated weight between
half-open lambda endpoints. -/
def Marks (a : Board) (M : Nat) (l r v : Int) : Prop :=
  ∃ ps : List Point, ps.Nodup ∧ ps.length=M ∧
    ∀ p∈ps, l≤lambda p ∧ lambda p<r ∧ weight p=v ∧ a p=true

private theorem append_mark {a : Board} {l u r v : Int} {p : Point}
    (h : Marks a M l u v) (hu : l≤u) (hp : u≤lambda p) (hr : lambda p<r)
    (hv : weight p=v) (hc : a p=true) :
    Marks a (M+1) l r v := by
  obtain ⟨ps,hd,hl,hm⟩ := h
  refine ⟨p::ps,List.nodup_cons.mpr ⟨?_,hd⟩,by simp [hl],?_⟩
  · intro he
    have h := (hm p he).2.1
    omega
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · subst x;exact ⟨by omega,hr,hv,hc⟩
  obtain ⟨a,b,c,d⟩ := hm x e
  exact ⟨a,by omega,c,d⟩

def Blocks (q M : Nat) (X B : Int) (s : State) (N : Nat) : Prop :=
  ∀ i≤N, ∀ j : Nat, j≤M*(q+4) → lambda (run s i).pos=2*X-B-9+2*(j:Int) →
    B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16

private theorem Prior.grow {n : Nat} {c v : Int} (h : Prior s n c v) (hn : n≤N) :
    Prior s N c v := by
  obtain ⟨i,hi,hp⟩ := h
  exact ⟨i,by omega,hp⟩

/-- Both output lists consist of actual black cells at the *same*
observation time. The lower and upper rims need not be inked in the
same even lambda column. It suffices to reach the final beam at any
time up to and including that observation. -/
theorem many_rims {n : Nat} (data : Control q) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-8)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s) (G : Blocks q M X B s N)
    (hn : n≤N) (far : Beam X B (M*(q+4)) ≤ lambda (run s n).pos) :
    Marks (run s N).board M (Beam X B 0) (Beam X B (M*(q+4))) B ∧
    Marks (run s N).board M (Beam X B 0) (Beam X B (M*(q+4))) (B+16) := by
  induction M with
  | zero => constructor <;> exact ⟨[],by simp,by simp,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at far ⊢
    unfold Blocks at G
    rw [Nat.succ_mul] at G
    have hi : Blocks q m X B s N := fun i h j e => G i h j (by omega)
    have hfar : Beam X B (m*(q+4))≤lambda (run s n).pos := by
      unfold Beam at far ⊢
      omega
    obtain ⟨lo,top⟩ := ih hi hfar
    let Y := X+(m*(q+4) : Nat)
    have g : OuterGuard q Y B s N := by
      intro i h j e co
      apply G i h (m*(q+4)+j) (by omega)
      unfold Y at co
      omega
    have hw' : lambda s.pos<2*Y-B-8 := by unfold Y;omega
    obtain ⟨⟨j,hj,jl,_⟩,⟨k,hk,_,ku⟩⟩ :=
      paired_rims data ns (X:=Y) (B:=B) (N:=n) (by omega)
        (fun p hp => fresh p (by unfold Y at hp;omega)) ha
        (fun i hi => g.shrink i (by omega)) (by unfold Y;unfold Beam at far;omega)
    obtain ⟨p,pc,pv,pb,_⟩ := mark g ha hw' hj (Or.inl rfl) (jl.grow hn)
    obtain ⟨u,uc,uv,ub,_⟩ := mark g ha hw' hk (Or.inr rfl) (ku.grow hn)
    unfold Beam at pc uc
    unfold Y at pc uc
    constructor
    · exact append_mark lo (by unfold Beam;omega) (by unfold Beam;omega)
        (by unfold Beam;omega) pv pb
    · exact append_mark top (by unfold Beam;omega) (by unfold Beam;omega)
        (by unfold Beam;omega) uv ub

theorem combined {a : Board} {l r : Int}
    (h : Marks a M l r B ∧ Marks a M l r (B+16))
    {ps : List Point}
    (cover : ∀ p, l≤lambda p → lambda p<r → (weight p=B ∨ weight p=B+16) →
      a p=true → p ∈ ps) :
    2*M ≤ ps.length := by
  obtain ⟨⟨lo,ld,ll,lm⟩,⟨hi,hd,hl,hm⟩⟩ := h
  have diff : (lo++hi).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ld,hd,?_⟩
    intro p hp u hu he
    have h1 := (lm p hp).2.2.1
    have h2 := (hm u hu).2.2.1
    rw [he] at h1
    omega
  have le : lo++hi ⊆ ps := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨l,r,w,e⟩ := lm p h
      exact cover p l r (Or.inl w) e
    · obtain ⟨l,r,w,e⟩ := hm p h
      exact cover p l r (Or.inr w) e
  have h := diff.length_le_of_subset le
  rw [List.length_append,ll,hl] at h
  omega

#print axioms many_rims
#print axioms combined

end LangtonsAnt.Fourteen.Window
