module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

section
namespace ATGL76
structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def mul (X Y : M2) : M2 :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d,
   X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def det (X : M2) : ℤ := X.a*X.d-X.b*X.c

def A : M2 := ⟨3,10,1,3⟩
def B : M2 := ⟨3,5,2,3⟩
def I : M2 := ⟨1,0,0,1⟩
theorem intertwinedShape (D : M2) (h : mul B D = mul D A) :
    D.b = 5*D.c ∧ D.d = 2*D.a := by
  have hb := congrArg M2.a h
  have hd := congrArg M2.c h
  change 3*D.a+5*D.c = D.a*3+D.b*1 at hb
  change 2*D.a+3*D.c = D.c*3+D.d*1 at hd
  omega

theorem residueObstruction : ∀ a c : ZMod 5,
    2*a^2-5*c^2 ≠ 1 ∧ 2*a^2-5*c^2 ≠ -1 := by decide

theorem detObstruction (D : M2) (h : mul B D = mul D A) :
    det D ≠ 1 ∧ det D ≠ -1 := by
  obtain ⟨hb,hd⟩ := intertwinedShape D h
  have he : det D = 2*D.a^2 - 5*D.c^2 := by
    unfold det
    rw [hb,hd]
    ring
  rw [he]
  constructor
  · intro e
    have e' := congrArg (fun z : ℤ => (z : ZMod 5)) e
    push_cast at e'
    exact (residueObstruction (D.a : ZMod 5) (D.c : ZMod 5)).1 e'
  · intro e
    have e' := congrArg (fun z : ℤ => (z : ZMod 5)) e
    push_cast at e'
    exact (residueObstruction (D.a : ZMod 5) (D.c : ZMod 5)).2 e'

theorem detMul (X Y : M2) : det (mul X Y) = det X * det Y := by
  simp [det,mul]
  ring

theorem noSingleFactor (C D : M2) (h : mul B D = mul D A) :
    mul C D ≠ I := by
  intro e
  have hdet : det C * det D = 1 := by
    rw [← detMul, e]
    decide
  have hab := congrArg Int.natAbs hdet
  rw [Int.natAbs_mul] at hab
  change (det C).natAbs * (det D).natAbs = 1 at hab
  have hp : 1 ≤ (det C).natAbs := by
    by_contra hh
    have hz : (det C).natAbs = 0 := by omega
    simp [hz] at hab
  have hq : 1 ≤ (det D).natAbs := by
    by_contra hh
    have hz : (det D).natAbs = 0 := by omega
    simp [hz] at hab
  have hl := Nat.mul_le_mul_right (det D).natAbs hp
  rw [Nat.one_mul, hab] at hl
  have hd : (det D).natAbs = 1 := by omega
  have hcases : det D = 1 ∨ det D = -1 := by omega
  exact hcases.elim (detObstruction D h).1 (detObstruction D h).2

end ATGL76
end

section
/-! Chronological semantics over an arbitrary ring. A transfer is a sum
of two-leg products only when each leg satisfies its own intertwining law. -/
namespace ReturnDepth
variable {R : Type*} [Ring R] {A B : R}

inductive Factor (A B : R) : ℕ → R → Prop
  | zero : Factor A B 0 0
  | add {n : ℕ} {t c d : R} : Factor A B n t → A*c = c*B → B*d = d*A →
      Factor A B (n+1) (t+c*d)

inductive Word (A B : R) : ℕ → ℕ → R → R → R → Prop
  | nil : Word A B 0 0 0 0 0
  | write {w r : ℕ} {p s t d : R} : Word A B w r p s t → B*d = d*A →
      Word A B (w+1) r (p+d) s t
  | read {w r : ℕ} {p s t c : R} : Word A B w r p s t → A*c = c*B →
      Word A B w (r+1) p (s+c) (t+c*p)

variable {w r n : ℕ} {p s t : R}

def act (p s t x h y : R) := (h+p*x, y+s*h+t*x)

theorem write_step (p s t x h y d : R) :
    act (p+d) s t x h y = ((act p s t x h y).1 + d*x, (act p s t x h y).2) := by
  simp [act,add_mul,add_assoc]

theorem read_step (p s t x h y c : R) :
    act p (s+c) (t+c*p) x h y = ((act p s t x h y).1,
      (act p s t x h y).2+c*(act p s t x h y).1) := by
  simp only [act,add_mul,mul_add,mul_assoc]
  congr 1
  abel

theorem all_inputs (p s t T : R) :
    (∀ x h y, act p s t x h y = (h,y+T*x)) ↔ p=0 ∧ s=0 ∧ t=T := by
  constructor
  · intro h
    have h1 := h 1 0 0
    have h2 := h 0 1 0
    simp [act] at h1 h2
    exact ⟨h1.1,h2,h1.2⟩
  · rintro ⟨rfl,rfl,rfl⟩ x h y
    simp [act]

theorem admissible (h : Word A B w r p s t) :
    B*p=p*A ∧ A*s=s*B ∧ (w=0 → p=0) ∧ (r=0 → s=0) := by
  induction h with
  | nil => simp
  | write _ hd ih => simp [mul_add,add_mul,hd,ih.1,ih.2.1]; exact ih.2.2.2
  | read _ hc ih => simp [mul_add,add_mul,hc,ih.1,ih.2.1]; exact ih.2.2.1

theorem write_budget (h : Word A B w r p s t) :
    ∃ c, A*c=c*B ∧ Factor A B (w-1) (t-c*p) := by
  induction h with
  | nil => exact ⟨0,by simp,by simpa using (Factor.zero (A:=A) (B:=B))⟩
  | @write w r p s t d h hd ih =>
    obtain ⟨c,hc,hf⟩ := ih
    refine ⟨0,by simp,?_⟩
    simp only [zero_mul,sub_zero,Nat.add_sub_cancel]
    by_cases hw : w=0
    · simpa [hw,(admissible h).2.2.1 hw] using hf
    have hh := hf.add hc (admissible h).1
    rwa [sub_add_cancel, Nat.sub_add_cancel (by omega : 1 ≤ w)] at hh
  | @read w r p s t c h hc ih =>
    obtain ⟨a,ha,hf⟩ := ih
    refine ⟨a+c,by rw [mul_add,add_mul,ha,hc],?_⟩
    rw [add_mul,show t+c*p-(a*p+c*p) = t-a*p by abel]
    exact hf

theorem read_budget (h : Word A B w r p s t) :
    ∃ d, B*d=d*A ∧ Factor A B (r-1) (t-s*d) := by
  induction h with
  | nil => exact ⟨0,by simp,by simpa using (Factor.zero (A:=A) (B:=B))⟩
  | write _ _ ih => exact ih
  | @read w r p s t c h hc ih =>
    obtain ⟨d,hd,hf⟩ := ih
    refine ⟨p,(admissible h).1,?_⟩
    rw [add_mul,show t+c*p-(s*p+c*p) = t-s*p by abel,Nat.add_sub_cancel]
    by_cases hr : r=0
    · have hz := (admissible h).2.2.2 hr
      simpa [hr,hz] using hf
    have hp := (admissible h).1
    have hh := hf.add (admissible h).2.1
      (show B*(d-p)=(d-p)*A by rw [mul_sub,sub_mul,hd,hp])
    rwa [mul_sub s,show t-s*d+(s*d-s*p)=t-s*p by abel,
      Nat.sub_add_cancel (by omega : 1 ≤ r)] at hh

theorem lower (h : Word A B w r 0 0 t) (hn : 0 < n)
    (hm : ∀ k, Factor A B k t → n ≤ k) : 2*n+2 ≤ w+r := by
  obtain ⟨c,_,hc⟩ := write_budget h
  obtain ⟨d,_,hd⟩ := read_budget h
  simp only [mul_zero,zero_mul,sub_zero] at hc hd
  have := hm _ hc
  have := hm _ hd
  omega

theorem compile (h : Factor A B n t) : ∃ p s, Word A B n n p s t := by
  induction h with
  | zero => exact ⟨0,0,.nil⟩
  | @add n t c d _ hc hd ih =>
    obtain ⟨p,s,h⟩ := ih
    have hp := (admissible h).1
    have a := h.write (show B*(d-p)=(d-p)*A by rw [mul_sub,sub_mul,hd,hp])
    rw [show p+(d-p)=d by abel] at a
    exact ⟨_,_,a.read hc⟩

theorem upper (h : Factor A B n t) : Word A B (n+1) (n+1) 0 0 t := by
  obtain ⟨p,s,hp⟩ := compile h
  obtain ⟨a,b,_⟩ := admissible hp
  have hq := hp.write (show B*(-p)=(-p)*A by rw [mul_neg,neg_mul,a])
  rw [add_neg_cancel] at hq
  simpa using hq.read (show A*(-s)=(-s)*B by rw [mul_neg,neg_mul,b])

theorem exact_depth (h : Factor A B n t) (ht : t ≠ 0)
    (hm : ∀ k, Factor A B k t → n ≤ k) :
    IsLeast {l : ℕ | ∃ w r, l=w+r ∧ Word A B w r 0 0 t} (2*n+2) := by
  have hn : 0 < n := by cases h with
    | zero => contradiction
    | add => omega
  refine ⟨⟨_,_,by show 2*n+2 = (n+1)+(n+1);omega,upper h⟩,?_⟩
  rintro l ⟨w,r,rfl,hwr⟩
  exact lower hwr hn hm

theorem no_empty (ht : t ≠ 0) (h : Factor A B n t) : 1 ≤ n := by
  cases h with
  | zero => contradiction
  | add => omega

theorem one_leg (h : Factor A B 1 t) : ∃ c d, A*c=c*B ∧ B*d=d*A ∧ c*d=t := by
  cases h with
  | add h hc hd =>
    cases h
    exact ⟨_,_,hc,hd,(zero_add _).symm⟩
end ReturnDepth
end

section
namespace ReturnDepth
abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R
def src (R : Type) [CommRing R] : M R := !![3,10;1,3]
def aux (R : Type) [CommRing R] : M R := !![3,5;2,3]

def depths (R : Type) [CommRing R] :=
  {l : ℕ | ∃ w r, l=w+r ∧ Word (src R) (aux R) w r 0 0 1}

def unpack (D : M ℤ) : ATGL76.M2 := ⟨D 0 0,D 0 1,D 1 0,D 1 1⟩

lemma unpack_mul (C D : M ℤ) :
    unpack (C*D) = ATGL76.mul (unpack C) (unpack D) := by
  simp [unpack,ATGL76.mul,Matrix.mul_apply,Fin.sum_univ_two]

theorem integer_minimum : IsLeast (depths ℤ) 6 := by
  let d : M ℤ := !![1,0;0,2]
  let c : M ℤ := !![-4,0;0,-2]
  let b : M ℤ := !![0,5;1,0]
  have h : Factor (src ℤ) (aux ℤ) 2 1 := by
    have hw : aux ℤ*d=d*src ℤ := by decide
    have hr : src ℤ*c=c*aux ℤ := by decide
    have hv : aux ℤ*b=b*src ℤ := by decide
    have hs : src ℤ*b=b*aux ℤ := by decide
    have hsum : (0+c*d)+b*b=1 := by decide
    exact hsum ▸ (((Factor.zero (A:=src ℤ) (B:=aux ℤ)).add hr hw).add hs hv)
  refine exact_depth h one_ne_zero ?_
  intro k hf
  have hk := no_empty one_ne_zero hf
  by_contra! hl
  have he : k=1 := by omega
  subst k
  obtain ⟨C,D,_,hd,hcd⟩ := one_leg hf
  have hu := congrArg unpack hd
  have hv := congrArg unpack hcd
  rw [unpack_mul,unpack_mul] at hu
  rw [unpack_mul] at hv
  apply ATGL76.noSingleFactor (unpack C) (unpack D) hu
  exact hv.trans (by decide)

lemma odd_unit {n : ℕ} (hn : n ≠ 0) :
    ∃ u v : ZMod n, v*(2-5*u^2) = 1 := by
  obtain ⟨k,t,⟨l,hl⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ht : (t:ℤ) = 2*l+1 := by exact_mod_cast hl
  let a : ℤ := 2-5*(t:ℤ)^2
  have ha : IsCoprime a 2 := by
    refine ⟨-1,-1-10*(l:ℤ)*(l+1),?_⟩
    unfold a
    rw [ht]
    ring
  have hb : IsCoprime a (t:ℤ) := by
    refine ⟨-(l:ℤ),1-5*(l:ℤ)*t,?_⟩
    unfold a
    rw [ht]
    ring
  have hp (i : ℕ) : IsCoprime a ((2:ℤ)^i) := by
    induction i with
    | zero => exact ⟨0,1,by simp⟩
    | succ i ih => rw [pow_succ];exact ih.mul_right ha
  have h : IsCoprime a (n:ℤ) := by rw [he];push_cast;exact (hp k).mul_right hb
  obtain ⟨x,y,hxy⟩ := h
  have hh := congrArg (fun z : ℤ => (z : ZMod n)) hxy
  unfold a at hh
  push_cast at hh
  rw [ZMod.natCast_self,mul_zero,add_zero] at hh
  exact ⟨_,_,hh⟩

theorem four {R : Type} [CommRing R] [Nontrivial R] (u v : R) (h : v*(2-5*u^2)=1) :
    IsLeast (depths R) 4 := by
  let d : M R := !![1,5*u;u,2]
  let c : M R := !![2*v,-5*u*v;-u*v,v]
  have hd : aux R*d=d*src R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [src,aux,d,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hc : src R*c=c*aux R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [src,aux,c,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have he : 0+c*d=1 := by
    rw [zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c,d,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals first | ring1 | rw [← h];ring
  have hf : Factor (src R) (aux R) 1 1 := by
    have h' := (Factor.zero (A:=src R) (B:=aux R)).add hc hd
    rwa [he] at h'
  exact exact_depth hf one_ne_zero (fun _ => no_empty one_ne_zero)

theorem every_modulus (n : ℕ) (hn : 1 < n) : IsLeast (depths (ZMod n)) 4 := by
  let : Fact (1 < n) := ⟨hn⟩
  obtain ⟨u,v,h⟩ := odd_unit (show n ≠ 0 by omega)
  exact four u v h

theorem rational_minimum : IsLeast (depths ℚ) 4 := four 0 (1/2) (by norm_num)
end ReturnDepth
end

section
namespace ReturnDepth
open Matrix
variable {R : Type} [CommRing R]
abbrev Vec (R : Type) := Fin 2 → R

def vectorAct (p s t : M R) (x h y : Vec R) :=
  (h + p.mulVec x, y + s.mulVec h + t.mulVec x)

theorem vector_write (p s t d : M R) (x h y : Vec R) :
    vectorAct (p+d) s t x h y =
      ((vectorAct p s t x h y).1 + d.mulVec x, (vectorAct p s t x h y).2) := by
  simp [vectorAct,add_mulVec,add_assoc]

theorem vector_read (p s t c : M R) (x h y : Vec R) :
    vectorAct p (s+c) (t+c*p) x h y =
      ((vectorAct p s t x h y).1, (vectorAct p s t x h y).2 +
        c.mulVec (vectorAct p s t x h y).1) := by
  simp only [vectorAct,add_mulVec,mulVec_add,mulVec_mulVec]
  congr 1
  abel

theorem vector_target (p s t : M R) :
    (∀ x h y, vectorAct p s t x h y = (h,y+x)) ↔ p=0 ∧ s=0 ∧ t=1 := by
  constructor
  · intro he
    have a (x : Vec R) := he x 0 0
    have b (x : Vec R) := he 0 x 0
    simp [vectorAct] at a b
    refine ⟨?_,?_,?_⟩
    · apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec]
      exact (a _).1
    · apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec]
      exact b _
    · apply Matrix.ext_of_mulVec_single
      intro i
      rw [one_mulVec]
      exact (a _).2
  · rintro ⟨rfl,rfl,rfl⟩ x h y
    simp [vectorAct]

def physicalDepths (R : Type) [CommRing R] :=
  {l : ℕ | ∃ w r p s t, l=w+r ∧ Word (src R) (aux R) w r p s t ∧
     ∀ x h y, vectorAct p s t x h y = (h,y+x)}

theorem depth_equiv (R : Type) [CommRing R] : physicalDepths R = depths R := by
  ext l
  constructor
  · rintro ⟨w,r,p,s,t,he,hw,hh⟩
    obtain ⟨rfl,rfl,rfl⟩ := (vector_target p s t).mp hh
    exact ⟨w,r,he,hw⟩
  · rintro ⟨w,r,he,h⟩
    exact ⟨w,r,0,0,1,he,h,(vector_target _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem six_vs_four : IsLeast (physicalDepths ℤ) 6 ∧
    (∀ n : ℕ, 1 < n → IsLeast (physicalDepths (ZMod n)) 4) ∧
    IsLeast (physicalDepths ℚ) 4 := by
  simp only [depth_equiv]
  exact ⟨integer_minimum,every_modulus,rational_minimum⟩
end ReturnDepth
end
