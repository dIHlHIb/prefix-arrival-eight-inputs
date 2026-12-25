import Std
namespace Prefix

-- [i,r] joins [i,k-1] and [k,r]. All indices start at zero.
abbrev Gate := Nat × Nat × Nat
abbrev Depths := List Nat
structure Plan where
  h : Depths
  gates : List Gate
  deriving DecidableEq

-- A row stores each active start and the paths from its own inputs.
abbrev Row := List (Nat × Depths)
structure Matrix where
  rows : List Row
  out : Plan

-- Earlier rows are in reverse order. To extend the current right
-- child [k,r], choose ANY cell in the row ending at k-1.
def extend (r : Nat) (m : Matrix) (k : Nat) (d : Depths)
    (tail : Row) (g : List Gate) : List Matrix :=
  let row := (k,d)::tail
  match k with
  | 0 => [⟨row::m.rows, ⟨List.zipWith max (m.out.h ++ [0]) d, g⟩⟩]
  | j+1 =>
    (m.rows[r-1-j]?.getD []).flatMap fun (i,l) =>
      if hi : i < j+1 then
        extend r m i ((l++d).map Nat.succ) row ((i,j+1,r)::g)
      else []
termination_by k

def matrices : Nat → List Matrix
  | 0 => [⟨[],⟨[],[]⟩⟩]
  | r+1 => (matrices r).flatMap fun m => extend r m r [0] [] m.out.gates
def networks (n : Nat) := (matrices n).map Matrix.out

-- For each old block store its starting position and slack D-p.
abbrev Context := List (Nat × Nat)
def choices (c : Context) : List Context :=
  c :: ((List.range (c.length - 1)).filterMap fun k =>
    let b := c[k]?.getD (0,0)
    let prev := (( (0,0)::c )[k]?.getD (0,0)).2
    if b.2 > prev + 1 then some (c.take k ++ [(b.1,b.2-1)]) else none)

-- Joins needed for the full product through the cut, newest gate first.
def joins (r : Nat) : Context → List Gate
  | (i,_)::(k,b)::cs => (i,k,r)::joins r ((k,b)::cs)
  | _ => []

-- n counts cuts, so there are n+1 fresh inputs. d is D minus
-- the deadline of their fresh product. Leaf tests are deferred.
def traces (l n d : Nat) (c : Context) : List Plan :=
  match n with
  | 0 => [⟨[d],[]⟩]
  | m+1 => (List.range (m+1)).flatMap fun i =>
    if _hi : i < m+1 then
      let k := l+i+1
      (traces l i (d+1) c).flatMap fun a =>
        (choices c).flatMap fun old =>
          let ctx := old ++ [(l,d+1)]
          (traces k (m-i) (d+1) ctx).map fun b =>
            ⟨a.h ++ b.h, (l,k,l+m+1)::(b.gates ++ joins (k-1) ctx ++ a.gates)⟩
    else []
termination_by n
decreasing_by all_goals omega

def lin (n : Nat) := traces 0 (n-1) 0 []

def leDepth : Depths → Depths → Bool
  | [], [] => true
  | a::s,b::t => decide (a ≤ b) && leDepth s t
  | _,_ => false

def fits : Depths → List Int → Bool
  | [], [] => true
  | d::s,w::t => decide ((d : Int) ≤ w) && fits s t
  | _,_ => false

def allowances (a : List Int) (D : Int) := a.map (D - ·)

def attainable (space : List Plan) (a : List Int) (D : Int) (cost : Nat) : Prop :=
  ∃ p ∈ space, p.gates.length ≤ cost ∧ fits p.h (allowances a D) = true

theorem transfer {x y w} (e : leDepth x y = true) (h : fits y w = true) :
    fits x w = true := by
  induction x generalizing y w with
  | nil => cases y <;> cases w <;> simp_all [leDepth,fits]
  | cons d x ih =>
    cases y <;> cases w <;> simp only [leDepth, fits, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at *
    all_goals first | contradiction | exact ⟨by omega, ih e.2 h.2⟩

def covered (ms ts : List Plan) : Bool :=
  (ts.all fun t => ms.any fun m => decide (m = t)) &&
  (ms.all fun m => ts.any fun t => decide (t.gates.length ≤ m.gates.length) && leDepth t.h m.h)

theorem exactOf {ms ts} (hc : covered ms ts = true) (a : List Int) (D : Int) (b : Nat) :
    attainable ms a D b ↔ attainable ts a D b := by
  obtain ⟨sound,complete⟩ := Bool.and_eq_true_iff.mp hc
  constructor
  · rintro ⟨m,hm,c,h⟩
    obtain ⟨t,ht,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete m hm)
    obtain ⟨e,d⟩ := Bool.and_eq_true_iff.mp g
    exact ⟨t,ht,Nat.le_trans (of_decide_eq_true e) c,transfer d h⟩
  rintro ⟨t,ht,c,h⟩
  obtain ⟨m,hm,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp sound t ht)
  exact ⟨t,of_decide_eq_true g ▸ hm,c,h⟩
end Prefix

-- Reports for the remaining results.
#print axioms Prefix.transfer
#print axioms Prefix.exactOf
