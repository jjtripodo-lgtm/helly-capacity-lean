module
public import HellyShrikhandeRookFinite
public import Mathlib.Algebra.Field.MinimalAxioms
public import Lean.Elab.Tactic.Omega
@[expose] public section


/- SOURCE_ONLY light route. The coefficient type is a new four-constructor
type, never Fin 4 with its default arithmetic. Field structure is built
from the checked encoding operations by kernel-decidable cases. -/
namespace HellyF4Minimal
open HellyShrikhandeRook

inductive K where
  | z
  | o
  | two
  | three
  deriving DecidableEq, Repr

def encode : K → ℕ
  | .z => 0
  | .o => 1
  | .two => 2
  | .three => 3

def decode : ℕ → K
  | 0 => .z
  | 1 => .o
  | 2 => .two
  | 3 => .three
  | _ => .z

instance : Zero K := ⟨.z⟩
instance : One K := ⟨.o⟩
instance : Add K := ⟨fun a b => decode (plus (encode a) (encode b))⟩
instance : Mul K := ⟨fun a b => decode (times (encode a) (encode b))⟩
instance : Neg K := ⟨id⟩
instance : Inv K := ⟨fun
  | .z => .z
  | .o => .o
  | .two => .three
  | .three => .two⟩

instance coefficientField : Field K :=
  Field.ofMinimalAxioms K
    (by intro a b c; cases a <;> cases b <;> cases c <;> decide)
    (by intro a; cases a <;> decide)
    (by intro a; cases a <;> decide)
    (by intro a b c; cases a <;> cases b <;> cases c <;> decide)
    (by intro a b; cases a <;> cases b <;> decide)
    (by intro a; cases a <;> decide)
    (by intro a; cases a <;> decide)
    (by decide)
    (by intro a b c; cases a <;> cases b <;> cases c <;> decide)
    ⟨.z,.o,by decide⟩

theorem smallCode {n : ℕ} (hn : n<4) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega

theorem encode_decode {n : ℕ} (hn : n<4) : encode (decode n)=n := by
  rcases smallCode hn with rfl | rfl | rfl | rfl <;> rfl

theorem decode_encode (w : K) : decode (encode w)=w := by
  cases w <;> rfl

theorem decode_nonzero {n : ℕ} (hn : n<4) : decode n ≠ 0 ↔ n≠0 := by
  rcases smallCode hn with rfl | rfl | rfl | rfl <;> decide

theorem plus_lt {a b : ℕ} (ha : a<4) (hb : b<4) : plus a b < 4 := by
  rcases smallCode ha with rfl | rfl | rfl | rfl <;>
    rcases smallCode hb with rfl | rfl | rfl | rfl <;> decide

theorem times_lt {a b : ℕ} (ha : a<4) (hb : b<4) : times a b < 4 := by
  rcases smallCode ha with rfl | rfl | rfl | rfl <;>
    rcases smallCode hb with rfl | rfl | rfl | rfl <;> decide

theorem decode_plus {a b : ℕ} (ha : a<4) (hb : b<4) :
    decode (plus a b) = decode a + decode b := by
  change decode (plus a b)=decode (plus (encode (decode a)) (encode (decode b)))
  rw [encode_decode ha,encode_decode hb]

theorem decode_times {a b : ℕ} (ha : a<4) (hb : b<4) :
    decode (times a b) = decode a * decode b := by
  change decode (times a b)=decode (times (encode (decode a)) (encode (decode b)))
  rw [encode_decode ha,encode_decode hb]

theorem decode_dot_fold
    (U V : ℕ → ℕ) (l : List ℕ)
    (hU : ∀ j ∈ l, U j < 4) (hV : ∀ j ∈ l, V j < 4)
    (a : ℕ) (ha : a<4) :
    decode (l.foldl (fun s j => plus s (times (U j) (V j))) a) =
      decode a + (l.map fun j => decode (U j) * decode (V j)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    have hUj := hU j (by simp)
    have hVj := hV j (by simp)
    have ht := times_lt hUj hVj
    have hp := plus_lt ha ht
    have hUl : ∀ i ∈ l, U i<4 := fun i hi => hU i (by simp [hi])
    have hVl : ∀ i ∈ l, V i<4 := fun i hi => hV i (by simp [hi])
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih hUl hVl _ hp,decode_plus ha ht,decode_times hUj hVj,add_assoc]

end HellyF4Minimal
#print axioms HellyF4Minimal.coefficientField
#print axioms HellyF4Minimal.encode_decode
#print axioms HellyF4Minimal.decode_plus
#print axioms HellyF4Minimal.decode_times
#print axioms HellyF4Minimal.decode_dot_fold
