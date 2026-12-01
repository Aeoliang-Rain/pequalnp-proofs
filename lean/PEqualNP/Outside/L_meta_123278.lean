import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123278.CertificateKernel

abbrev Forest := Nat → Nat × Nat

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem buildsWeaken {mask : Nat} {small big values : List Word}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : RowState} {bound : Bound}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List Bound} {state : RowState}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let y : Fin n → Bool := fun k => j.testBit k.val
    have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
      beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hfg : goal.getLsbD j = f y :=
      beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn y)).getD C.output false = f y at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega
end PEqualNP.Outside.L_meta_123278.CertificateKernel

namespace PEqualNP.Outside.L_meta_123278.Certificates
open PEqualNP.Outside.L_meta_123278.CertificateKernel


structure Cert where
  mask : Nat
  goal : Nat
  stock : List Nat
  fuel : Nat
  witnesses : List Witness
  count : Nat
  forest : Forest
  links : DagLinks
  sample : DagSample
  pos : Nat
  neg : Nat

def Cert.fact (c : Cert) : Bound := (c.mask, c.stock, c.fuel + 1, c.goal)
def Cert.states (c : Cert) := dagTrace c.mask c.stock c.fuel c.forest
def Cert.tags (c : Cert) := dagTraceTags c.mask c.sample.2
  (dagTagBases c.stock c.pos c.neg c.sample.2) c.fuel c.forest
def noMoves := dagMoves ([] : List (DagMoveRecord 64))
def Cert.root (c : Cert) (cuts : List Bound) :=
  dagCheckRoots c.mask c.goal none (dagKnownCloses c.goal cuts) c.witnesses
    (dagRef c.count c.states noMoves c.links 0) c.stock c.fuel
def Cert.check (c : Cert) (cuts : List Bound) :=
  dagCheckNode c.mask c.goal none (dagKnownCloses c.goal cuts) c.count
    c.states noMoves c.links c.sample c.tags

def Cert.basic (c : Cert) (cuts : List Bound) : Bool :=
  (c.mask &&& fullMask 64 == c.mask) && (c.goal &&& c.mask == c.goal) &&
  (c.goal != 0 && c.goal != c.mask) && c.stock.all (fun w => w &&& c.mask == w) &&
  decide c.stock.Nodup && c.witnesses.all (essentialB c.mask c.goal c.stock) &&
  cuts.all (fun b => c.mask &&& b.1 == b.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified (c : Cert) (cuts : List Bound) (known : Known cuts)
    (h : c.basic cuts = true) (root : c.root cuts = true)
    (checked : treeBlock 0 c.count (c.check cuts) = true) :
    Lower c.mask c.stock c.goal (c.fuel+1) := by
  simp only [Cert.basic, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨m, g⟩, pr⟩, st⟩, nd⟩, essentials⟩, subs⟩ := h
  have autos : DagMovesOK c.mask c.goal 64 noMoves := dagMovesOfCheck (by rfl)
  exact lowerDag (width := 64) m g pr (by simp) autos st nd
    (List.all_eq_true.mpr essentials) known subs root checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noKnown : Known [] := fun _ h => False.elim (List.not_mem_nil h)

def linkRows (rows : Array (List (Nat × Nat))) : DagLinks := fun p t =>
  let entries := rows[p]?.getD []
  (entries.find? (fun x => x.1 == t)).map (fun x => (x.2, 0))

namespace pffffk2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff, goal := 0xa080, stock := [0xaaaa,0xcccc,0xf0f0,0xff00], fuel := 2
  witnesses := [(0xaaaa,7,6),(0xcccc,7,5),(0xf0f0,7,3),(0xff00,13,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x603c140f0483c0c0f0283c060f07034160d04034080d008341c070581c08070101c02070703c160f06034120d028340c070281c0607,24), pos := 0xffe0f8fffffffc1fc7ffffff, neg := 0xe398f09a54ae571ac52d295b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffffk2

namespace pff00ffk2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff, goal := 0xa00080, stock := [0xaa00aa,0xcc00cc,0xf000f0,0xff0000], fuel := 2
  witnesses := [(0xaa00aa,7,6),(0xcc00cc,7,5),(0xf000f0,7,3),(0xff0000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xa05c24170885c0c170285c06170b0542615080540815008542c070981c08070101c02070b05c26170a0542215028540c070281c0607,24), pos := 0xffe0f8fffffffc1fc7ffffff, neg := 0xe398f09a54ae571ac52d295b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ffk2

namespace pf0f0f0fk1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f, goal := 0xc000000, stock := [0xa0a0a0a,0xc0c0c0c,0xf000f00,0xf0f0000], fuel := 1
  witnesses := [(0xc0c0c0c,26,24),(0xf000f00,26,18),(0xf0f0000,26,10)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x106c021b08868121a01868001a0c06c241b0886c141b0486c061b0c868261a08068161a04068041a0c86c261b0586c301a09068141a,24), pos := 0xffffffffffffffffffc3f038, neg := 0x238e361269ad89555b78bd38 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f0f0fk1

namespace p33333333k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x33333333, goal := 0x20202000, stock := [0x22222222,0x30303030,0x33003300,0x33330000], fuel := 2
  witnesses := [(0x22222222,13,12),(0x30303030,13,9),(0x33003300,13,5),(0x33330000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc074281d08874181d048740a1d0e054321508054081500854380d0c834100d02034020d0e074321d0a054221502854180d048340a0d,24), pos := 0xffe0f8fc1fc7ffffffffffff, neg := 0xe398f09b1cc65652ad2d295b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p33333333k2

namespace p55555555k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x55555555, goal := 0x44000000, stock := [0x44444444,0x50505050,0x55005500,0x55550000], fuel := 1
  witnesses := [(0x44444444,26,24),(0x55005500,26,18),(0x55550000,26,10)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x2078041e0a068181a03068001a0c078281e09078181e050780c1e0e0682c1a080681c1a04068041a0e0782c1e07078301a09068141a,24), pos := 0xffffffffffffc3f038ffffff, neg := 0x238e361269adb95d3848b55b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p55555555k1

namespace paaaaaaaak5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaaaaaaaa, goal := 0xa8a0a080, stock := [0x88888888,0xa0a0a0a0,0xaa00aa00,0xaaaa0000], fuel := 5
  witnesses := [(0x88888888,7,5),(0xa0a0a0a0,7,3),(0xaa00aa00,13,5),(0xaaaa0000,21,5)], count := 37
  forest := fun i => decodeNode 6 18 0x24d126303c0c0f32838040e93034090d33430040c33420ca06630158905034100a040080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080403c0 i
  links := linkRows #[[(15,0)],
    [(8,1),(9,2),(15,3),(19,4),(27,5),(31,6),(39,7),(43,8),(788,9),(789,10),(795,11),(799,12),(807,13),(811,14),(1568,15),(1569,16),(1575,17),(1579,18),(2348,19),(2349,20)],
    [(8,21)],
    [],
    [(40,22),(52,23)],
    [(1572,24),(1584,25)],
    [(808,26)],
    [(24,26)],
    [(820,27)],
    [(36,27)],
    [(8,21)],
    [],
    [(16,28),(820,29)],
    [(36,30),(2352,31)],
    [(16,32),(808,33)],
    [(48,34),(1584,35)],
    [(8,21)],
    [],
    [(2356,36)],
    [(1572,36)],
    [(8,21)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0xc854261500854120f0283c060f0c834160d0083426070581c02070c874321b0986c161b0985c221502854160f048340a0d0281c0607,24), pos := 0xe00fe01f8f1cfff8ff1c7793, neg := 0xc24ec0932d18080026456391 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36))))
end paaaaaaaak5

namespace pcccccccck2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcccccccc, goal := 0xcc808080, stock := [0x88888888,0xc0c0c0c0,0xcc00cc00,0xcccc0000], fuel := 2
  witnesses := [(0x88888888,7,6),(0xc0c0c0c0,7,3),(0xcc00cc00,26,18),(0xcccc0000,26,10)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x106824170305c06170503c0c0f0183c2c070981c1c070581c04070b0781c1e0986c161b09068141a0b05c26170703c160f0301c0607,24), pos := 0xf00ff08e0fcc7ffc3f7ff33f, neg := 0x418ab008654c254c2a12a315 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pcccccccck2

namespace pf0f0f0f0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f0, goal := 0xe0a0a080, stock := [0xa0a0a0a0,0xc0c0c0c0,0xf000f000,0xf0f00000], fuel := 5
  witnesses := [(0xa0a0a0a0,7,6),(0xc0c0c0c0,7,5),(0xf000f000,13,5),(0xf0f00000,21,5)], count := 37
  forest := fun i => decodeNode 6 18 0x24d12634398a0c63024cc090282007089301cc907034180706630158905034100a040080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080403c0 i
  links := linkRows #[[(15,0)],
    [(8,1),(9,2),(15,3),(19,4),(27,5),(31,6),(39,7),(43,8),(788,9),(789,10),(795,11),(799,12),(807,13),(811,14),(1568,15),(1569,16),(1575,17),(1579,18),(2348,19),(2349,20)],
    [(8,21)],
    [],
    [(40,22),(52,23)],
    [(1572,24),(1584,25)],
    [(28,26),(52,27)],
    [(804,28),(2352,29)],
    [(28,30),(40,31)],
    [(816,32),(1584,33)],
    [(8,21)],
    [],
    [(1576,34)],
    [(792,34)],
    [(1588,35)],
    [(804,35)],
    [(8,21)],
    [],
    [(2356,36)],
    [(1572,36)],
    [(8,21)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0xe0542c1502054180f0303c0a0f0e0341c0d020342c070701c08070e0782c1e07078381d0b05c2815028541c0f060340a0d0301c0a07,24), pos := 0xe00fe01f8f1c1c7e93fff1ff, neg := 0xc24dc0932b18496692040025 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36))))
end pf0f0f0f0k5

namespace pff00ff00k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff00, goal := 0xec00a000, stock := [0xaa00aa00,0xcc00cc00,0xf000f000,0xff000000], fuel := 2
  witnesses := [(0xaa00aa00,13,12),(0xcc00cc00,26,24),(0xf000f000,13,9),(0xff000000,26,10)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc8681c1a05868101a0603c140f0483c380d0c8341c0d05834100d0e0781c1e0e074321d0c86c161b0c068141a0703c160f06034120d,24), pos := 0xf00ff00fff0ffe0cfc0ff3cf, neg := 0x818ba0494e0a64645ca2a1c5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ff00k2

namespace pffff0000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff0000, goal := 0xeca00000, stock := [0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], fuel := 2
  witnesses := [(0xaaaa0000,21,20),(0xcccc0000,26,24),(0xf0f00000,21,17),(0xff000000,26,18)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc8682c1a09868201a0a05c24170885c38150c8542c150985420150e0782c1e0e074321d0c86c261b0c068241a0b05c26170a0542215,24), pos := 0xf00ff00fff0ffe0cfc0ff3cf, neg := 0x818ba0494e0a64645ca2a1c5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffff0000k2

namespace pff000000ffk2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff000000ff, goal := 0xc000000080, stock := [0xaa000000aa,0xcc000000cc,0xf0000000f0,0xff00000000], fuel := 2
  witnesses := [(0xaa000000aa,7,6),(0xcc000000cc,7,5),(0xf0000000f0,7,3),(0xff00000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1209c44271089c0c270289c0627128984626100980826010984a071181c08070101c02071289c4627120984426030980c070281c0607,24), pos := 0xffe0f8fffffffffffffc1fc7, neg := 0xe398f09a54ae552a5d2f19c3 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff000000ffk2

namespace pf0f00000f0fk1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f00000f0f, goal := 0xa0000000000, stock := [0xa0a00000a0a,0xc0c00000c0c,0xf0000000f00,0xf0f00000000], fuel := 1
  witnesses := [(0xa0a00000a0a,41,40),(0xf0000000f00,41,33),(0xf0f00000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x10ac022b110a41429018a40029140ac442b108ac142b048ac062b150a44629100a41629040a40229150ac462b058ac5029108a41229,24), pos := 0xffffffffffffc3f038ffffff, neg := 0x238e361269adb95d3848b55b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f00000f0fk1

namespace p333300003333k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x333300003333, goal := 0x220000002000, stock := [0x222200002222,0x303000003030,0x330000003300,0x333300000000], fuel := 2
  witnesses := [(0x222200002222,13,12),(0x303000003030,13,9),(0x330000003300,13,5),(0x333300000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x140b4482d108b4182d048b40a2d160a44a29100a41029008a4580d12834100d02034020d160b44a2d140a44229048a4180d048340a0d,24), pos := 0xffe0f8fffffffc1fc7ffffff, neg := 0xe398f09a54ae571ac52d295b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p333300003333k2

namespace p555500005555k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x555500005555, goal := 0x404000000000, stock := [0x444400004444,0x505000005050,0x550000005500,0x555500000000], fuel := 1
  witnesses := [(0x444400004444,38,36),(0x505000005050,38,34),(0x555500000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x20b8042e140981826050980026140b8482e110b8182e050b80c2e160985426100981c26020980426160b8542e070b84826110980c26,24), pos := 0xffffffc3f038ffffffffffff, neg := 0x238e363a6d389159ad48b55b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p555500005555k1

namespace paaaa0000aaaak3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaaaa0000aaaa, goal := 0xaa800000a080, stock := [0x888800008888,0xa0a00000a0a0,0xaa000000aa00,0xaaaa00000000], fuel := 3
  witnesses := [(0x888800008888,7,5),(0xa0a00000a0a0,7,3),(0xaa000000aa00,13,5),(0xaaaa00000000,41,9)], count := 1
  forest := fun i => decodeNode 1 5 0x1e i
  links := linkRows #[[(15,0)],
    []]
  sample := (0x289c06270483c0a0f0183c4a0d05834020d1281c46070581c0207128b4462b058ac4229048a44a271189c160f048340a0d0281c0607,24), pos := 0xc00fe03f0f9cfff87ff8f673, neg := 0x4cd602222989488464a6631 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end paaaa0000aaaak3

namespace pcccc0000cccck4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcccc0000cccc, goal := 0xc8c000008080, stock := [0x888800008888,0xc0c00000c0c0,0xcc000000cc00,0xcccc00000000], fuel := 4
  witnesses := [(0x888800008888,7,6),(0xc0c00000c0c0,7,3),(0xcc000000cc00,43,35),(0xcccc00000000,38,6)], count := 6
  forest := fun i => decodeNode 3 14 0xc48c0c3c4c58e90324078 i
  links := linkRows #[[(15,0)],
    [(25,1),(797,2),(1574,3)],
    [],
    [(24,4),(1572,5)],
    [],
    [],
    []]
  sample := (0x189c5426118981c2601098140f0303c060f1181c1c070581c0407150b81c2e150ac462b058ac4627110980c260703c160f0301c0607,24), pos := 0xf80ff0070f8cfffc7f87f3cf, neg := 0x608b60546e8c12441aa1a1c5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end pcccc0000cccck4

namespace pf0f00000f0f0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f00000f0f0, goal := 0xe0c00000a080, stock := [0xa0a00000a0a0,0xc0c00000c0c0,0xf0000000f000,0xf0f000000000], fuel := 3
  witnesses := [(0xa0a00000a0a0,7,6),(0xc0c00000c0c0,7,5),(0xf0000000f000,13,5),(0xf0f000000000,38,6)], count := 1
  forest := fun i => decodeNode 1 5 0x1e i
  links := linkRows #[[(15,0)],
    []]
  sample := (0x709808260603c0c0f0283c580d128341c0d020344a070701c0807160b81c2e160b44a2d1289c4826030981c0f060340a0d0301c0a07,24), pos := 0xc00fe03f8f1cf87cf33ff39f, neg := 0x64bc0a52e189124320a4185 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pf0f00000f0f0k3

namespace pff000000ff00k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff000000ff00, goal := 0xea000000a000, stock := [0xaa000000aa00,0xcc000000cc00,0xf0000000f000,0xff0000000000], fuel := 4
  witnesses := [(0xaa000000aa00,13,12),(0xcc000000cc00,46,44),(0xf0000000f000,13,9),(0xff0000000000,41,9)], count := 6
  forest := fun i => decodeNode 3 13 0x32458c2c98e344112078 i
  links := linkRows #[[(15,0)],
    [(17,1),(794,2),(806,3)],
    [(792,4),(804,5)],
    [],
    [],
    [],
    []]
  sample := (0x48ac5829150a41629040a4180f0503c120f160341c0d05834100d160b8542e070b8582d150ac162b140a412290703c160f06034120d,24), pos := 0xf80ff007ff0f870eccfff1ff, neg := 0x608da044cb0a3266cc912055 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end pff000000ff00k4

namespace pffff00000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff00000000, goal := 0xeac000000000, stock := [0xaaaa00000000,0xcccc00000000,0xf0f000000000,0xff0000000000], fuel := 2
  witnesses := [(0xaaaa00000000,41,40),(0xcccc00000000,38,36),(0xf0f000000000,38,34),(0xff0000000000,41,33)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150a44a29118a440291209c44271089c5826150984a26118984026160b8542e160b44a2d150ac462b140a442291289c4627120984426,24), pos := 0xf00ff00fff0f0ffccffe03fc, neg := 0x818ea0494b0aa4a4c562615c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffff00000000k2

namespace p33003300330033k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x33003300330033, goal := 0x20000000200000, stock := [0x22002200220022,0x30003000300030,0x33000000330000,0x33003300000000], fuel := 1
  witnesses := [(0x22002200220022,21,20),(0x30003000300030,21,17),(0x33000000330000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x20d40235180544815108540015180d44835108d42835088d40a351a05462151285420150205402151a0d46235128d42815088540a15,24), pos := 0xc3f038ffffffffffffffffff, neg := 0x3b8e38226d36915aad48b65b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p33003300330033k1

namespace p55005500550055k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x55005500550055, goal := 0x40004000000000, stock := [0x44004400440044,0x50005000500050,0x55000000550000,0x55005500000000], fuel := 1
  witnesses := [(0x44004400440044,38,36),(0x50005000500050,38,34),(0x55005500000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x20d80436180982826090980026180d84836110d82836090d80c361a0986426100982c260209804261a0d864360b0d84826110980c26,24), pos := 0xffffffc3f038ffffffffffff, neg := 0x238e363a6d389159ad48b55b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p55005500550055k1

namespace paa00aa00aa00aak1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaa00aa00aa00aa, goal := 0xa0008000a00080, stock := [0x88008800880088,0xa000a000a000a0,0xaa000000aa0000,0xaa00aa00000000], fuel := 1
  witnesses := [(0x88008800880088,7,5),(0xa000a000a000a0,7,3),(0xaa000000aa0000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x289c06271985c22170285c0617188544a150985402151281c46070981c0207198dc6235128d44a271189c2617088540a150281c0607,24), pos := 0xc003e03fc39cfffffffc3e73, neg := 0x2333e0328b188920c6649a31 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end paa00aa00aa00aak1

namespace pcc00cc00cc00cck1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcc00cc00cc00cc, goal := 0xc000c000800080, stock := [0x88008800880088,0xc000c000c000c0,0xcc000000cc0000,0xcc00cc00000000], fuel := 1
  witnesses := [(0x88008800880088,7,6),(0xc000c000c000c0,7,3),(0xcc00cc00000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x309c06271909846260b09804261985c24170305c06171181c2c070981c0407198dc64360b0d84627110980c260b05c26170301c0607,24), pos := 0xfc03f003c38cffffffc3fe4f, neg := 0x3223602b1b8c88909a526a45 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pcc00cc00cc00cck1

namespace pf000f000f000f0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf000f000f000f0, goal := 0xe000c000a00080, stock := [0xa000a000a000a0,0xc000c000c000c0,0xf0000000f00000,0xf000f000000000], fuel := 3
  witnesses := [(0xa000a000a000a0,7,6),(0xc000c000c000c0,7,5),(0xf0000000f00000,21,5),(0xf000f000000000,38,6)], count := 1
  forest := fun i => decodeNode 1 5 0x1e i
  links := linkRows #[[(15,0)],
    []]
  sample := (0xb09808260a05c0c170285c6815128542c15020544a070b01c08071a0d82c361a0d44a351289c4826030982c170a0540a150301c0a07,24), pos := 0xc00fe03f8f1cf87cf33ff39f, neg := 0x64bc0a52e189124320a4185 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pf000f000f000f0k3

namespace pff000000ff0000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff000000ff0000, goal := 0xe0000000a00000, stock := [0xaa000000aa0000,0xcc000000cc0000,0xf0000000f00000,0xff000000000000], fuel := 2
  witnesses := [(0xaa000000aa0000,21,20),(0xcc000000cc0000,54,52),(0xf0000000f00000,21,17),(0xff000000000000,54,22)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x90d86635180d42835088d466170a05c24170885c6815188542c15098542015198dc6836190d82c361a0d462350b05c26170a0542215,24), pos := 0xf803f0ffffff8783cc7ffe3f, neg := 0x6463b012516ac51acc4caa15 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff000000ff0000k2

namespace pff00ff00000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff00000000, goal := 0xe000c000000000, stock := [0xaa00aa00000000,0xcc00cc00000000,0xf000f000000000,0xff000000000000], fuel := 2
  witnesses := [(0xaa00aa00000000,53,52),(0xcc00cc00000000,38,36),(0xf000f000000000,38,34),(0xff000000000000,53,37)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x110d86635180d44835108d466271209c44271089c6826190984a26118984026198dc6836190d86835188d44a351289c4627120984426,24), pos := 0xf803f0ffffff87ff8f7f827c, neg := 0x6463e012515ac52a854c9a3c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ff00000000k2

namespace p303030303030303k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x303030303030303, goal := 0x200020000000000, stock := [0x202020202020202,0x300030003000300,0x303000003030000,0x303030300000000], fuel := 1
  witnesses := [(0x202020202020202,41,40),(0x300030003000300,41,33),(0x303030300000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x40e40239180a43029088a40029180e45039108e43039088e412391c0a46229100a43229040a402291c0e462390c8e45029108a41229,24), pos := 0xffffffc3f038ffffffffffff, neg := 0x238e363a6d389159ad48b55b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p303030303030303k1

namespace p505050505050505k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x505050505050505, goal := 0x400000004000000, stock := [0x404040404040404,0x500050005000500,0x505000005050000,0x505050500000000], fuel := 1
  witnesses := [(0x404040404040404,26,24),(0x500050005000500,26,18),(0x505000005050000,26,10)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x40e8043a18068501a11068001a180e8503a110e8303a090e8143a1c068641a15068201a04068041a1c0e8643a150e8301a09068141a,24), pos := 0xc3f038ffffffffffffffffff, neg := 0x3b8e38226d36915aad48b65b }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p505050505050505k1

namespace pa0a0a0a0a0a0a0ak2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0a0a0a0a0a0a0a, goal := 0xa000a0008000000, stock := [0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000,0xa0a0a0a00000000], fuel := 2
  witnesses := [(0x808080808080808,27,25),(0xa000a000a000a00,27,19),(0xa0a00000a0a0000,27,11),(0xa0a0a0a00000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x48e4662b108ac122b018ac6229118a43229058a402291986c221b0486c061b198ec62390c8e4462b058ac4229048a4321b0986c161b,24), pos := 0xffc3f8803f87ffffff783e67, neg := 0x6623504533869188ad4aa663 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pa0a0a0a0a0a0a0ak2

namespace pc0c0c0c0c0c0c0ck2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc0c0c0c0c0c0c0c, goal := 0xc0008000c000000, stock := [0x808080808080808,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000], fuel := 2
  witnesses := [(0x808080808080808,43,42),(0xc000c000c000c00,26,18),(0xc0c00000c0c0000,26,10),(0xc0c0c0c00000000,43,11)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x50e8662b110ac142b018ac661b0906c141b0186c641a15068261a05868041a198ec643a150e8542b118ac162b0986c161b09068141a,24), pos := 0xf803f087ff8fffffff7f827c, neg := 0x6463e046530a9128d54c9a3c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pc0c0c0c0c0c0c0ck2

namespace pf000f000f000f00k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf000f000f000f00, goal := 0xe000a000c000000, stock := [0xa000a000a000a00,0xc000c000c000c00,0xf0000000f000000,0xf000f0000000000], fuel := 2
  witnesses := [(0xa000a000a000a00,41,40),(0xc000c000c000c00,26,24),(0xf0000000f000000,26,10),(0xf000f0000000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150a43229058a410290c06c141b0486c701a15068321a05868101a1c0e8543a1c0e43239150ac162b140a412290c86c161b0c068141a,24), pos := 0xf00ff00fff0f0ffccffe03fc, neg := 0x818ea0494b0aa4a4c562615c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf000f000f000f00k2

namespace pf0f00000f0f0000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f00000f0f0000, goal := 0xe0000000c000000, stock := [0xa0a00000a0a0000,0xc0c00000c0c0000,0xf0000000f000000,0xf0f000000000000], fuel := 2
  witnesses := [(0xa0a00000a0a0000,57,56),(0xc0c00000c0c0000,26,24),(0xf0000000f000000,26,18),(0xf0f000000000000,57,25)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x90e86639180e43039088e4661b0c06c241b0886c701a19068321a09868201a198ec703a190e87039188e432390c86c261b0c068241a,24), pos := 0xf803f0ffffff87ff8f7f827c, neg := 0x6463e012515ac52a854c9a3c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f00000f0f0000k2

namespace pf0f0f0f00000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f00000000, goal := 0xe000a0000000000, stock := [0xa0a0a0a00000000,0xc0c0c0c00000000,0xf000f0000000000,0xf0f000000000000], fuel := 2
  witnesses := [(0xa0a0a0a00000000,41,40),(0xc0c0c0c00000000,58,56),(0xf000f0000000000,41,33),(0xf0f000000000000,58,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x110e86639180e45039108e4662b140ac442b108ac7029188a45429118a44029198ec703a190e8543a1c0e46239150ac462b140a44229,24), pos := 0xf803f0ffffff8783cc7ffe3f, neg := 0x6463b012516ac51acc4caa15 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f0f0f00000000k2

namespace p2222222222222222k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x2222222222222222, goal := 0x2220220020202000, stock := [0x2020202020202020,0x2200220022002200,0x2222000022220000,0x2222222200000000], fuel := 3
  witnesses := [(0x2020202020202020,13,9),(0x2200220022002200,13,5),(0x2222000022220000,21,5),(0x2222222200000000,41,9)], count := 1
  forest := fun i => decodeNode 1 5 0x1e i
  links := linkRows #[[(15,0)],
    []]
  sample := (0xc8a4022908874121d028746215128543215008544a0d0c834020d188e43239188d44a35128b44229048a4321d088540a15048340a0d,24), pos := 0xc00fe03f8f1cf87cf33ff39f, neg := 0x64bc0a52e189124320a4185 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p2222222222222222k3

namespace p3030303030303030k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3030303030303030, goal := 0x2020200020202000, stock := [0x2020202020202020,0x3000300030003000,0x3030000030300000,0x3030303000000000], fuel := 1
  witnesses := [(0x2020202020202020,13,12),(0x3000300030003000,13,5),(0x3030000030300000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x60b40a2d1e074281d060740a1d1a0544a150e0540815160344a0d0e034080d1e0f46835128d4582d128b4381d0a0540a15060340a0d,24), pos := 0xc003e03fc39cfc3e73ffffff, neg := 0x2333e0328b18a8aa524510a5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3030303030303030k1

namespace p3300330033003300k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3300330033003300, goal := 0x2200220020002000, stock := [0x2200220022002200,0x3000300030003000,0x3300000033000000,0x3300330000000000], fuel := 1
  witnesses := [(0x2200220022002200,13,12),(0x3000300030003000,13,9),(0x3300330000000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x60b4122d1c0a458290c8a410291e074301d06074121d16034380d0c834100d1e0f470390c8e4582d140a412290e074321d06034120d,24), pos := 0xfc03f003c38cc3fe4fffffff, neg := 0x3223602b1b8c92b24a484895 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3300330033003300k1

namespace p3333000033330000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3333000033330000, goal := 0x2220000020200000, stock := [0x2222000022220000,0x3030000030300000,0x3300000033000000,0x3333000000000000], fuel := 2
  witnesses := [(0x2222000022220000,21,20),(0x3030000030300000,21,17),(0x3300000033000000,57,49),(0x3333000000000000,57,25)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x88e47835180d42835088d4781d0c074281d0887468151885438150c85420151e0f47039188e432391a0d462350e074321d0a0542215,24), pos := 0xf803f08783cc7ffe3fffffff, neg := 0x6463b0461b4c55522a88a8d5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3333000033330000k2

namespace p3333333300000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3333333300000000, goal := 0x2220220000000000, stock := [0x2222222200000000,0x3030303000000000,0x3300330000000000,0x3333000000000000], fuel := 2
  witnesses := [(0x2222222200000000,41,40),(0x3030303000000000,53,49),(0x3300330000000000,41,33),(0x3333000000000000,53,37)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x108e47835180d44835108d4782d140b4482d108b47029188a45829128a440291e0f47039188e46835188d44a35160b44a2d140a44229,24), pos := 0xf803f087ff8f7f827cffffff, neg := 0x6463e046530a551a5c88a8b5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3333333300000000k2

namespace p4444444444444444k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x4444444444444444, goal := 0x4440404044000000, stock := [0x4040404040404040,0x4400440044004400,0x4444000044440000,0x4444444400000000], fuel := 2
  witnesses := [(0x4040404040404040,38,34),(0x4400440044004400,26,18),(0x4444000044440000,26,10),(0x4444444400000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150982c2607098042609078141e03078641a150682c1a07068041a190e8543a190d82c36150b81c2e110980c260b0781c1e09068141a,24), pos := 0xf00ff00fff0f0ffccffe03fc, neg := 0x818ea0494b0aa4a4c562615c }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p4444444444444444k2

namespace p5050505050505050k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5050505050505050, goal := 0x4040404040000000, stock := [0x4040404040404040,0x5000500050005000,0x5050000050500000,0x5050505000000000], fuel := 2
  witnesses := [(0x4040404040404040,30,28),(0x5000500050005000,30,22),(0x5050000050500000,30,14),(0x5050505000000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x30d8782e120b8182e030b86826160982c260709808261e078281e060780c1e1e0f868360b0d8582e070b8482603098381e0b0781c1e,24), pos := 0xffc3f8803f87783e67ffffff, neg := 0x66235045338652aa658984ab }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5050505050505050k2

namespace p5500550055005500k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5500550055005500, goal := 0x4400400044000000, stock := [0x4400440044004400,0x5000500050005000,0x5500000055000000,0x5500550000000000], fuel := 2
  witnesses := [(0x4400440044004400,26,24),(0x5000500050005000,46,42),(0x5500000055000000,26,10),(0x5500550000000000,46,14)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x50e8782e140b8182e050b8781e0c078181e05078701a15068381a07068101a1e0f8703a150e8582e150b81c2e0e0781c1e0c068141a,24), pos := 0xf803f087ff8f7f827cffffff, neg := 0x6463e046530a551a5c88a8b5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5500550055005500k2

namespace p5555000055550000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5555000055550000, goal := 0x4440000044000000, stock := [0x4444000044440000,0x5050000050500000,0x5500000055000000,0x5555000000000000], fuel := 2
  witnesses := [(0x4444000044440000,26,24),(0x5050000050500000,54,50),(0x5500000055000000,26,18),(0x5555000000000000,54,22)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x90e87836180d82836090d8781e0c078281e09078701a19068381a0b068201a1e0f8703a190e86836190d82c360e0782c1e0c068241a,24), pos := 0xf803f087ff8f7f827cffffff, neg := 0x6463e046530a551a5c88a8b5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5555000055550000k2

namespace p5555555500000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5555555500000000, goal := 0x4440404000000000, stock := [0x4444444400000000,0x5050505000000000,0x5500550000000000,0x5555000000000000], fuel := 2
  witnesses := [(0x4444444400000000,38,36),(0x5050505000000000,38,34),(0x5500550000000000,58,50),(0x5555000000000000,58,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x110e87836180d84836110d8782e140b8482e110b868261909858261509840261e0f8703a190e8543a1a0d86436160b8542e120984426,24), pos := 0xf803f08783cc7ffe3fffffff, neg := 0x6463b0461b4c55522a88a8d5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5555555500000000k2

namespace p8888888888888888k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x8888888888888888, goal := 0x8880888088808080, stock := [0x8080808080808080,0x8800880088008800,0x8888000088880000,0x8888888800000000], fuel := 2
  witnesses := [(0x8080808080808080,7,3),(0x8800880088008800,27,19),(0x8888000088880000,27,11),(0x8888888800000000,43,11)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x198ac062b1989c06270987c161f1986c061b1985c06170183c46070981c1607198ec6637118ac162b1189c261b0586c26170583c0607,24), pos := 0xf003e00fc31ccf22da3cfd27, neg := 0xa293a0aa8b1404044a000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p8888888888888888k2

namespace pa0a0a0a0a0a0a0a0k1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0a0a0a0a0a0a0a0, goal := 0xa0a0a080a0a0a080, stock := [0x8080808080808080,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a000000000], fuel := 1
  witnesses := [(0x8080808080808080,7,5),(0xa000a000a000a000,13,5),(0xa0a00000a0a00000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x28dc0a2f0287c4a1d1285c4a0f128f44a37028d44a2f028b40a27028740a17128540a0f128344a07128d44a2d1289c0a15028340a07,24), pos := 0xc3f038bb8e24766992ed5549, neg := 0x1f42f8000000000000000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pa0a0a0a0a0a0a0a0k1

namespace paa00aa00aa00aa00k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaa00aa00aa00aa00, goal := 0xaa00aa00a800a000, stock := [0x8800880088008800,0xa000a000a000a000,0xaa000000aa000000,0xaa00aa0000000000], fuel := 2
  witnesses := [(0x8800880088008800,27,25),(0xa000a000a000a000,13,9),(0xaa000000aa000000,27,11),(0xaa00aa0000000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc8f4323b058ec1239058bc122d048ac3229058a4321f0587c121d0486c120f0c834160d0c8e4162b048a4321d0c86c161b0583c120d,24), pos := 0xff80e0f0789c8c77136a6c4e, neg := 0xc1429800000028a146 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end paa00aa00aa00aa00k2

namespace paaaa0000aaaa0000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaaaa0000aaaa0000, goal := 0xaaa00000a8a00000, stock := [0x8888000088880000,0xa0a00000a0a00000,0xaa000000aa000000,0xaaaa000000000000], fuel := 2
  witnesses := [(0x8888000088880000,27,25),(0xa0a00000a0a00000,21,17),(0xaa000000aa000000,27,19),(0xaaaa000000000000,57,25)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x188dc2637198d422350c87c261f08874661b0886c66170885c62150c8542615198ec62390c8e46637188d4321d0c86c261b0985c2215,24), pos := 0xf003e00f839cfe7c73cde24e, neg := 0xa15360080898000000654646 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end paaaa0000aaaa0000k2

namespace paaaaaaaa00000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaaaaaaaa00000000, goal := 0xaaa0aa8000000000, stock := [0x8888888800000000,0xa0a0a0a000000000,0xaa00aa0000000000,0xaaaa000000000000], fuel := 2
  witnesses := [(0x8888888800000000,39,37),(0xa0a0a0a000000000,39,35),(0xaa00aa0000000000,41,33),(0xaaaa000000000000,53,37)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x128dc4637198d44235128bc462f108b4662b108ac6229128a446291989c4227198ec6239198dc6235128d44a2d118ac42291289c4627,24), pos := 0xf003e00ff31cfe0cf3cd8e8b, neg := 0x214bc0000000882032651a89 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end paaaaaaaa00000000k2

namespace pc0c0c0c0c0c0c0c0k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc0c0c0c0c0c0c0c0, goal := 0xc0c0c0c0c0808080, stock := [0x8080808080808080,0xc000c000c000c000,0xc0c00000c0c00000,0xc0c0c0c000000000], fuel := 2
  witnesses := [(0x8080808080808080,7,6),(0xc000c000c000c000,30,22),(0xc0c00000c0c00000,30,14),(0xc0c0c0c000000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xb0f81c3e0b0dc0c36070bc0c2e0309c2c26070982c1f0707c0c1e0305c0c0f0b01c1c070b0d81c2e030982c1e070782c170703c0c07,24), pos := 0xff80e0f0789ccc745a2a6f07, neg := 0xa1429448a14a000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pc0c0c0c0c0c0c0c0k2

namespace pcc00cc00cc00cc00k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcc00cc00cc00cc00, goal := 0xcc00c800cc008000, stock := [0x8800880088008800,0xc000c000c000c000,0xcc000000cc000000,0xcc00cc0000000000], fuel := 4
  witnesses := [(0x8800880088008800,15,14),(0xc000c000c000c000,15,11),(0xcc000000cc000000,26,10),(0xcc00cc0000000000,43,11)], count := 7
  forest := fun i => decodeNode 3 14 0x19436508082c5258f103c4078 i
  links := linkRows #[[(15,0)],
    [(30,1),(798,2),(1577,3)],
    [(16,4),(808,5)],
    [(16,4),(808,6)],
    [(28,5),(796,6)],
    [],
    [],
    []]
  sample := (0x50e8542f070bc162f050b8142b0707c161f05078141b150681c1a05868140f150e8542e070b8542b058ac1c1e0586c141a0703c160f,24), pos := 0xfc03e083fa1c7b859377446b, neg := 0x402340000000221092110829 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end pcc00cc00cc00cc00k4

namespace pcccc0000cccc0000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcccc0000cccc0000, goal := 0xccc00000cc800000, stock := [0x8888000088880000,0xc0c00000c0c00000,0xcc000000cc000000,0xcccc000000000000], fuel := 2
  witnesses := [(0x8888000088880000,23,22),(0xc0c00000c0c00000,23,19),(0xcc000000cc000000,26,18),(0xcccc000000000000,54,22)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xb0dc2637198d824360b07c261f09078661b0906c641a0b068261a1985c2417198ec643a198dc64360b0d82c1e0986c241a0b05c2617,24), pos := 0xf003e00ff31cfe0cf3cd8e8b, neg := 0x214bc0000000882032651a89 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pcccc0000cccc0000k2

namespace pcccccccc00000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcccccccc00000000, goal := 0xccc0c8c000000000, stock := [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], fuel := 2
  witnesses := [(0x8888888800000000,43,42),(0xc0c0c0c000000000,38,34),(0xcc00cc0000000000,43,35),(0xcccc000000000000,58,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x190dc4637198d84436150bc462f110b8662b110ac66271109c6426150984626198ec643a150e86637190d8542e150ac462b1189c4426,24), pos := 0xf003e00f839cfe7c73cde24e, neg := 0xa15360080898000000654646 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pcccccccc00000000k2

namespace pf000f000f000f000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf000f000f000f000, goal := 0xe000e000e000a000, stock := [0xa000a000a000a000,0xc000c000c000c000,0xf0000000f0000000,0xf000f00000000000], fuel := 2
  witnesses := [(0xa000a000a000a000,13,12),(0xc000c000c000c000,30,28),(0xf0000000f0000000,30,14),(0xf000f00000000000,46,14)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0b8182e1e0b4182d0e07c1c1f1e078181e1e074181d0603c580d0e0341c0d1e0f8783d160b81c2e160b4381e07078381d0703c180d,24), pos := 0xf003e00fc31ccf22da3cfd27, neg := 0xa293a0aa8b1404044a000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf000f000f000f000k2

namespace pf0f00000f0f00000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f00000f0f00000, goal := 0xe0e00000e0a00000, stock := [0xa0a00000a0a00000,0xc0c00000c0c00000,0xf0000000f0000000,0xf0f0000000000000], fuel := 2
  witnesses := [(0xa0a00000a0a00000,21,20),(0xc0c00000c0c00000,30,28),(0xf0000000f0000000,30,22),(0xf0f0000000000000,54,22)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0d828361e0d428350e07c2c1f1e078281e1e074281d0a05c68150e0542c151e0f8783d1a0d82c361a0d4381e0b078381d0b05c2815,24), pos := 0xf003e00fc31ccf22da3cfd27, neg := 0xa293a0aa8b1404044a000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f00000f0f00000k2

namespace pf0f0f0f000000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f000000000, goal := 0xe0e0e0c000000000, stock := [0xa0a0a0a000000000,0xc0c0c0c000000000,0xf000f00000000000,0xf0f0000000000000], fuel := 2
  witnesses := [(0xa0a0a0a000000000,45,44),(0xc0c0c0c000000000,38,36),(0xf000f00000000000,45,37),(0xf0f0000000000000,53,37)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0d848361e0d44835160bc4a2f1e0b8482e1e0b4482d1209c6826160984a261e0f8783d1a0d86835128d4582e160b44a2d1289c4826,24), pos := 0xf003e00fc31ccf3e933ce16e, neg := 0xa293c0aa8b18000000040426 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f0f0f000000000k2

namespace pff000000ff000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff000000ff000000, goal := 0xee000000ec000000, stock := [0xaa000000aa000000,0xcc000000cc000000,0xf0000000f0000000,0xff00000000000000], fuel := 2
  witnesses := [(0xaa000000aa000000,29,28),(0xcc000000cc000000,26,24),(0xf0000000f0000000,29,25),(0xff00000000000000,57,25)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0e8303a1e0e430390e07c321f1e078301e1e074301d0c06c701a0e068321a1e0f8783d1c0e870390c8e4381e0e074321d0c86c301a,24), pos := 0xf003e00fc31ccf3e933ce16e, neg := 0xa293c0aa8b18000000040426 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff000000ff000000k2

namespace pff00ff0000000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff0000000000, goal := 0xee00ea0000000000, stock := [0xaa00aa0000000000,0xcc00cc0000000000,0xf000f00000000000,0xff00000000000000], fuel := 2
  witnesses := [(0xaa00aa0000000000,41,40),(0xcc00cc0000000000,46,44),(0xf000f00000000000,46,42),(0xff00000000000000,58,42)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0e8503a1e0e45039160bc542f1e0b8502e1e0b4502d140ac7029160a454291e0f8783d1c0e8543a1c0e4582e150b8582d150ac5029,24), pos := 0xf003e00fc31ccf22da3cfd27, neg := 0xa293a0aa8b1404044a000000 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ff0000000000k2

namespace pffff000000000000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff000000000000, goal := 0xeee0000000000000, stock := [0xaaaa000000000000,0xcccc000000000000,0xf0f0000000000000,0xff00000000000000], fuel := 2
  witnesses := [(0xaaaa000000000000,53,52),(0xcccc000000000000,54,52),(0xf0f0000000000000,53,49),(0xff00000000000000,57,49)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0e46639180e46837190dc62371e0d86636180d87835198d460351e0f8783d198ec703a190e87039188e466371a0d864361a0d46235,24), pos := 0xe00fe01ffc1f1f8b9cfc7673, neg := 0x824d40924c0a492294452231 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffff000000000000k2

namespace pffffffffk6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffffffff, goal := 0xeca0a080, stock := [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000], fuel := 6
  witnesses := [(0xaaaaaaaa,7,6),(0xcccccccc,7,5),(0xf0f0f0f0,7,3),(0xff00ff00,13,5),(0xffff0000,21,5)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xe0782c1e07078381d0c874321b0986c161b0c068241a050682c170985c2815088540a150703c160f06034120d028340c070281c0607,24), pos := 0xffff00ffe0f8f81fffe7f8c71f1fff, neg := 0xdede00bda0f0f015ae6378c50f0b5b }
def cuts : List Bound := [paaaaaaaak5.c.fact,pf0f0f0f0k5.c.fact,p33333333k2.c.fact,pcccccccck2.c.fact,pff00ffk2.c.fact,pff00ff00k2.c.fact,pffffk2.c.fact,pffff0000k2.c.fact,p55555555k1.c.fact,pf0f0f0fk1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pf0f0f0fk1.claim) p55555555k1.claim) pffff0000k2.claim) pffffk2.claim) pff00ff00k2.claim) pff00ffk2.claim) pcccccccck2.claim) p33333333k2.claim) pf0f0f0f0k5.claim) paaaaaaaak5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffffffffk6

namespace pffff0000ffffk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff0000ffff, goal := 0xeac00000a080, stock := [0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000], fuel := 5
  witnesses := [(0xaaaa0000aaaa,7,6),(0xcccc0000cccc,7,5),(0xf0f00000f0f0,7,3),(0xff000000ff00,13,5),(0xffff00000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x160b8542e070b8582d128b4542b118ac162b140a44229048a44a271189c4826110980c260703c160f06034120d028340c070281c0607,24), pos := 0xffff00ffe0f8f81fffe71fc71ff8ff, neg := 0xdede00f5a0f0b815ae670bc50b785b }
def cuts : List Bound := [pcccc0000cccck4.c.fact,pff000000ff00k4.c.fact,paaaa0000aaaak3.c.fact,pf0f00000f0f0k3.c.fact,p333300003333k2.c.fact,pff000000ffk2.c.fact,pffffk2.c.fact,pffff00000000k2.c.fact,p555500005555k1.c.fact,pf0f00000f0fk1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pf0f00000f0fk1.claim) p555500005555k1.claim) pffff00000000k2.claim) pffffk2.claim) pff000000ffk2.claim) p333300003333k2.claim) pf0f00000f0f0k3.claim) paaaa0000aaaak3.claim) pff000000ff00k4.claim) pcccc0000cccck4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pffff0000ffffk5

namespace pff00ff00ff00ffk4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff00ff00ff, goal := 0xe000c000a00080, stock := [0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000], fuel := 4
  witnesses := [(0xaa00aa00aa00aa,7,6),(0xcc00cc00cc00cc,7,5),(0xf000f000f000f0,7,3),(0xff000000ff0000,21,5),(0xff00ff00000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x981c08070101c0207198dc6836190d82c361a0d46235128d44a271189c4826110980c260b05c26170a0542215028540c070281c0607,24), pos := 0xfff000fe0f8ffffffff1fc7f8f8ff, neg := 0xefe008fc0f045b5aeab0bc598785b }
def cuts : List Bound := [pf000f000f000f0k3.c.fact,pff000000ffk2.c.fact,pff000000ff0000k2.c.fact,pff00ffk2.c.fact,pff00ff00000000k2.c.fact,p55005500550055k1.c.fact,paa00aa00aa00aak1.c.fact,p33003300330033k1.c.fact,pcc00cc00cc00cck1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pcc00cc00cc00cck1.claim) p33003300330033k1.claim) paa00aa00aa00aak1.claim) p55005500550055k1.claim) pff00ff00000000k2.claim) pff00ffk2.claim) pff000000ff0000k2.claim) pff000000ffk2.claim) pf000f000f000f0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ff00ff00ffk4

namespace pf0f0f0f0f0f0f0fk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f0f0f0f0f, goal := 0xe000a000c000000, stock := [0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000], fuel := 3
  witnesses := [(0xa0a0a0a0a0a0a0a,41,40),(0xc0c0c0c0c0c0c0c,26,24),(0xf000f000f000f00,26,18),(0xf0f00000f0f0000,26,10),(0xf0f0f0f00000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x9868201a05868101a01068663b1c0e8643a150e87039188e43239150ac462b058ac5029108a412290c86c261b0586c301a09068141a,24), pos := 0x7ffc0fff03fffffffff8e3f047ff8, neg := 0x7ed80c7703632db6dad8e1ba436f8 }
def cuts : List Bound := [pa0a0a0a0a0a0a0ak2.c.fact,pc0c0c0c0c0c0c0ck2.c.fact,pf000f000f000f00k2.c.fact,pf0f00000f0f0000k2.c.fact,pf0f0f0f00000000k2.c.fact,p505050505050505k1.c.fact,p303030303030303k1.c.fact,pf0f00000f0fk1.c.fact,pf0f0f0fk1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pf0f0f0fk1.claim) pf0f00000f0fk1.claim) p303030303030303k1.claim) p505050505050505k1.claim) pf0f0f0f00000000k2.claim) pf0f00000f0f0000k2.claim) pf000f000f000f00k2.claim) pc0c0c0c0c0c0c0ck2.claim) pa0a0a0a0a0a0a0ak2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f0f0f0f0f0f0fk3

namespace p3333333333333333k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x3333333333333333, goal := 0x2220220020202000, stock := [0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000], fuel := 4
  witnesses := [(0x2222222222222222,13,12),(0x3030303030303030,13,9),(0x3300330033003300,13,5),(0x3333000033330000,21,5),(0x3333333300000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xc834100d02034020d1e0f47039188e432391a0d46235128d4582d128b45029108a412290e074321d0a054221502854180d048340a0d,24), pos := 0xfff000fe0f8ff1fc7f8f8ffffffff, neg := 0xefe008fc0f0cd15c628b8ad936b5b }
def cuts : List Bound := [p2222222222222222k3.c.fact,p333300003333k2.c.fact,p3333000033330000k2.c.fact,p33333333k2.c.fact,p3333333300000000k2.c.fact,p303030303030303k1.c.fact,p3030303030303030k1.c.fact,p33003300330033k1.c.fact,p3300330033003300k1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p3300330033003300k1.claim) p33003300330033k1.claim) p3030303030303030k1.claim) p303030303030303k1.claim) p3333333300000000k2.claim) p33333333k2.claim) p3333000033330000k2.claim) p333300003333k2.claim) p2222222222222222k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p3333333333333333k4

namespace p5555555555555555k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5555555555555555, goal := 0x4440404044000000, stock := [0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000], fuel := 3
  witnesses := [(0x4444444444444444,26,24),(0x5050505050505050,38,34),(0x5500550055005500,26,18),(0x5555000055550000,26,10),(0x5555555500000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0xb068201a07068101a01068783e1c0e8643a150e86836190d82c36160b8542e070b84826110980c260e0782c1e07078301a09068141a,24), pos := 0x7ffc0fff03fff8e3f047ff8ffffff, neg := 0x7ed80c77036368e2da45b78a9b6db }
def cuts : List Bound := [p4444444444444444k2.c.fact,p5050505050505050k2.c.fact,p5500550055005500k2.c.fact,p5555000055550000k2.c.fact,p5555555500000000k2.c.fact,p505050505050505k1.c.fact,p55005500550055k1.c.fact,p555500005555k1.c.fact,p55555555k1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p55555555k1.claim) p555500005555k1.claim) p55005500550055k1.claim) p505050505050505k1.claim) p5555555500000000k2.claim) p5555000055550000k2.claim) p5500550055005500k2.claim) p5050505050505050k2.claim) p4444444444444444k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5555555555555555k3

namespace paaaaaaaaaaaaaaaak6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xaaaaaaaaaaaaaaaa, goal := 0xaaa0aa80a8a0a080, stock := [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], fuel := 6
  witnesses := [(0x8888888888888888,7,5),(0xa0a0a0a0a0a0a0a0,7,3),(0xaa00aa00aa00aa00,13,5),(0xaaaa0000aaaa0000,21,5),(0xaaaaaaaa00000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x188e43239198dc6235128d44a2d118ac162b108a412291289c46270c874321b0986c161b0985c221502854160f048340a0d0281c0607,24), pos := 0xfff000f80fe0c7cf1c3c38ff233793, neg := 0xbeb000f00ec0414d180c2026231391 }
def cuts : List Bound := [paaaaaaaak5.c.fact,p2222222222222222k3.c.fact,paaaa0000aaaak3.c.fact,p8888888888888888k2.c.fact,pa0a0a0a0a0a0a0ak2.c.fact,paa00aa00aa00aa00k2.c.fact,paaaa0000aaaa0000k2.c.fact,paaaaaaaa00000000k2.c.fact,pa0a0a0a0a0a0a0a0k1.c.fact,paa00aa00aa00aak1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown paa00aa00aa00aak1.claim) pa0a0a0a0a0a0a0a0k1.claim) paaaaaaaa00000000k2.claim) paaaa0000aaaa0000k2.claim) paa00aa00aa00aa00k2.claim) pa0a0a0a0a0a0a0ak2.claim) p8888888888888888k2.claim) paaaa0000aaaak3.claim) p2222222222222222k3.claim) paaaaaaaak5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end paaaaaaaaaaaaaaaak6

namespace pcccccccccccccccck5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xcccccccccccccccc, goal := 0xccc0c8c0cc808080, stock := [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], fuel := 5
  witnesses := [(0x8888888888888888,7,6),(0xc0c0c0c0c0c0c0c0,7,3),(0xcc00cc00cc00cc00,26,18),(0xcccc0000cccc0000,26,10),(0xcccccccc00000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x150e86637190d82c36150b81c2e150ac462b058ac4627110980c260b0781c1e0986c161b09068141a0b05c26170703c160f0301c0607,24), pos := 0xfff000f00ff08f8fcc7c7c3f43c33f, neg := 0xeb6000700ab08e854c141c2a41c315 }
def cuts : List Bound := [pcc00cc00cc00cc00k4.c.fact,pcccc0000cccck4.c.fact,p4444444444444444k2.c.fact,p8888888888888888k2.c.fact,pc0c0c0c0c0c0c0ck2.c.fact,pc0c0c0c0c0c0c0c0k2.c.fact,pcccc0000cccc0000k2.c.fact,pcccccccck2.c.fact,pcccccccc00000000k2.c.fact,pcc00cc00cc00cck1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pcc00cc00cc00cck1.claim) pcccccccc00000000k2.claim) pcccccccck2.claim) pcccc0000cccc0000k2.claim) pc0c0c0c0c0c0c0c0k2.claim) pc0c0c0c0c0c0c0ck2.claim) p8888888888888888k2.claim) p4444444444444444k2.claim) pcccc0000cccck4.claim) pcc00cc00cc00cc00k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pcccccccccccccccck5

namespace pf0f0f0f0f0f0f0f0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0f0f0f0f0f0f0f0, goal := 0xe0e0e0c0e0a0a080, stock := [0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000], fuel := 6
  witnesses := [(0xa0a0a0a0a0a0a0a0,7,6),(0xc0c0c0c0c0c0c0c0,7,5),(0xf000f000f000f000,13,5),(0xf0f00000f0f00000,21,5),(0xf0f0f0f000000000,38,6)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e0f468360b0d86835128d4582e070b8582d128b44a27120980c260e0782c1e07078381d0b05c2815028541c0f060340a0d0301c0a07,24), pos := 0xfff000f80fe0878f1c667e9399c1ff, neg := 0xdde000f00dc0870b1822169208c025 }
def cuts : List Bound := [pf0f0f0f0k5.c.fact,pf000f000f000f0k3.c.fact,pf0f00000f0f0k3.c.fact,p5050505050505050k2.c.fact,pc0c0c0c0c0c0c0c0k2.c.fact,pf000f000f000f000k2.c.fact,pf0f00000f0f00000k2.c.fact,pf0f0f0f000000000k2.c.fact,pa0a0a0a0a0a0a0a0k1.c.fact,p3030303030303030k1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p3030303030303030k1.claim) pa0a0a0a0a0a0a0a0k1.claim) pf0f0f0f000000000k2.claim) pf0f00000f0f00000k2.claim) pf000f000f000f000k2.claim) pc0c0c0c0c0c0c0c0k2.claim) p5050505050505050k2.claim) pf0f00000f0f0k3.claim) pf000f000f000f0k3.claim) pf0f0f0f0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0f0f0f0f0f0f0f0k6

namespace pff00ff00ff00ff00k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xff00ff00ff00ff00, goal := 0xee00ea00ec00a000, stock := [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], fuel := 5
  witnesses := [(0xaa00aa00aa00aa00,13,12),(0xcc00cc00cc00cc00,26,24),(0xf000f000f000f000,13,9),(0xff000000ff000000,26,10),(0xff00ff0000000000,41,9)], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1c0e8543a1c0e43239160b8542e070b8582d150ac162b140a412290e0781c1e0e074321d0c86c161b0c068141a0703c160f06034120d,24), pos := 0xfff000f00ff00f0f0fceccfc31f3cf, neg := 0xeda000b00ba00b0e0a46c45c1051c5 }
def cuts : List Bound := [pcc00cc00cc00cc00k4.c.fact,pff000000ff00k4.c.fact,p5500550055005500k2.c.fact,paa00aa00aa00aa00k2.c.fact,pf000f000f000f00k2.c.fact,pf000f000f000f000k2.c.fact,pff000000ff000000k2.c.fact,pff00ff00k2.c.fact,pff00ff0000000000k2.c.fact,p3300330033003300k1.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p3300330033003300k1.claim) pff00ff0000000000k2.claim) pff00ff00k2.claim) pff000000ff000000k2.claim) pf000f000f000f000k2.claim) pf000f000f000f00k2.claim) paa00aa00aa00aa00k2.claim) p5500550055005500k2.claim) pff000000ff00k4.claim) pcc00cc00cc00cc00k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pff00ff00ff00ff00k5

namespace pffff0000ffff0000k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffff0000ffff0000, goal := 0xeee00000eca00000, stock := [0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000], fuel := 6
  witnesses := [(0xaaaa0000aaaa0000,21,20),(0xcccc0000cccc0000,26,24),(0xf0f00000f0f00000,21,17),(0xff000000ff000000,26,18),(0xffff000000000000,54,22)], count := 56
  forest := fun i => decodeNode 6 18 0x33c758a1c03c658d18c3c5ccc170305d901693c4c0412c3c44d01032840041063c2c070a93c1c100603418070663c158c056241410040080b0e41c38064dc1933064b4192c058dc1633058ac162705884162004cdc133304cac132704c7c131b04c541314040dc1033040ac10270407c101b0404c100f0402410080407c0 i
  links := linkRows #[[(31,0)],
    [(8,1),(9,2),(15,3),(19,4),(27,5),(31,6),(39,7),(43,8),(51,9),(55,10),(788,11),(789,12),(795,13),(799,14),(807,15),(811,16),(819,17),(823,18),(1568,19),(1569,20),(1575,21),(1579,22),(1587,23),(1591,24),(2348,25),(2349,26),(2355,27),(2359,28),(3128,29),(3129,30)],
    [(8,31)],
    [],
    [(64,32)],
    [(1572,33),(1584,34),(1596,35)],
    [(28,36),(52,37),(64,38)],
    [(2364,39)],
    [],
    [],
    [(28,40)],
    [(1596,41)],
    [(8,31)],
    [],
    [],
    [],
    [(16,42),(808,43),(832,44)],
    [(3132,45)],
    [(16,46)],
    [(2364,47)],
    [(8,31)],
    [],
    [(1600,48)],
    [(48,49),(816,50),(3132,51)],
    [(1588,52)],
    [(60,53)],
    [(8,31)],
    [],
    [(1576,54)],
    [(828,55)],
    [(8,31)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x198ec703a190e87039188e43239198dc6836190d82c361a0d462350e0782c1e0e074321d0c86c261b0c068241a0b05c26170a0542215,24), pos := 0xfff000fc0ff003ff0fe3ccfc9e33cf, neg := 0xfbb000540ba0016e0aa2c45c8e11c5 }
def cuts : List Bound := [p5555000055550000k2.c.fact,paaaa0000aaaa0000k2.c.fact,p3333000033330000k2.c.fact,pcccc0000cccc0000k2.c.fact,pf0f00000f0f0000k2.c.fact,pf0f00000f0f00000k2.c.fact,pff000000ff0000k2.c.fact,pff000000ff000000k2.c.fact,pffff0000k2.c.fact,pffff000000000000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pffff000000000000k2.claim) pffff0000k2.claim) pff000000ff000000k2.claim) pff000000ff0000k2.claim) pf0f00000f0f00000k2.claim) pf0f00000f0f0000k2.claim) pcccc0000cccc0000k2.claim) p3333000033330000k2.claim) paaaa0000aaaa0000k2.claim) p5555000055550000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pffff0000ffff0000k6

namespace pffffffff00000000k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffffffff00000000, goal := 0xeee0eac000000000, stock := [0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], fuel := 6
  witnesses := [(0xaaaaaaaa00000000,41,40),(0xcccccccc00000000,38,36),(0xf0f0f0f000000000,38,34),(0xff00ff0000000000,41,33),(0xffff000000000000,53,37)], count := 56
  forest := fun i => decodeNode 6 18 0x3c758a1c33c658d18c3c5ccc170305d901663c4c041293c3cd00e33438040e93c2c070ac3c24100802820070863c158c056241410040080b0e41c38064dc1933064b4192c058dc1633058ac162705884162004cdc133304cac132704c7c131b04c541314040dc1033040ac10270407c101b0404c100f0402410080407c0 i
  links := linkRows #[[(31,0)],
    [(8,1),(9,2),(15,3),(19,4),(27,5),(31,6),(39,7),(43,8),(51,9),(55,10),(788,11),(789,12),(795,13),(799,14),(807,15),(811,16),(819,17),(823,18),(1568,19),(1569,20),(1575,21),(1579,22),(1587,23),(1591,24),(2348,25),(2349,26),(2355,27),(2359,28),(3128,29),(3129,30)],
    [(8,31)],
    [],
    [(64,32)],
    [(1572,33),(1584,34),(1596,35)],
    [],
    [],
    [(28,36),(40,37),(64,38)],
    [(3132,39)],
    [(28,40)],
    [(2364,41)],
    [(8,31)],
    [],
    [(16,42),(820,43),(832,44)],
    [(2364,45)],
    [],
    [],
    [(16,46)],
    [(1596,47)],
    [(8,31)],
    [],
    [(1600,48)],
    [(48,49),(816,50),(3132,51)],
    [(1588,52)],
    [(828,53)],
    [(8,31)],
    [],
    [(1576,54)],
    [(60,55)],
    [(8,31)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x198ec703a190e8543a1c0e46239198dc6836190d86835188d44a35160b8542e160b44a2d150ac462b140a442291289c4627120984426,24), pos := 0xfff000fc0ff003ff0ff38ccf8e73fc, neg := 0xefe000580ea0015b0ab284c586315c }
def cuts : List Bound := [p5555555500000000k2.c.fact,paaaaaaaa00000000k2.c.fact,p3333333300000000k2.c.fact,pcccccccc00000000k2.c.fact,pf0f0f0f00000000k2.c.fact,pf0f0f0f000000000k2.c.fact,pff00ff00000000k2.c.fact,pff00ff0000000000k2.c.fact,pffff00000000k2.c.fact,pffff000000000000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pffff000000000000k2.claim) pffff00000000k2.claim) pff00ff0000000000k2.claim) pff00ff00000000k2.claim) pf0f0f0f000000000k2.claim) pf0f0f0f00000000k2.claim) pcccccccc00000000k2.claim) p3333333300000000k2.claim) paaaaaaaa00000000k2.claim) p5555555500000000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pffffffff00000000k6

namespace pffffffffffffffffk9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xffffffffffffffff, goal := 0xeee0eac0eca0a080, stock := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000], fuel := 9
  witnesses := [(0xaaaaaaaaaaaaaaaa,7,6),(0xcccccccccccccccc,7,5),(0xf0f0f0f0f0f0f0f0,7,3),(0xff00ff00ff00ff00,13,5),(0xffff0000ffff0000,21,5),(0xffffffff00000000,38,6)], count := 244
  forest := fun i => decodeNode 8 21 0x192788cc32d2617e31cbf0265d8132e987970c3cb70265aa4f2ccc796404cb07a24ca4f26001d22f448e7a245b0e22c6510e93e8231041002200650f80267a0073d0cd1dc01ce0f44637a23030e181e88bac385d4962eb0f170050b033c5600e2a8071500509a01c4b49e2480712404c8a0344200e1fa4f0f86787c03c3e00e1ea4f8f126478c3e393189c9894e4c4a70332381ac1b8100dc0506ef48361981b0160d86b06a028354a41998c0cc0b06635832020190d60c4092600342d0141500a0a404c46f44217a20f30e079e8836c381b4960dbd10558702a92c153100abd104e4a025250117a208b0f845e8820c381000f8849403d8721ec380f928073d10398701c6200e18f873d10358701a9330d49686a4b0364a018c390c61c0624cc31258192500b7a20598fc2cc62166200b01885c94029e8814c380a49f8524b02862815250097a204b0fc2587212c380931f0498c82466e123320918a04c94021e8810c3f0861c8430e02127e10933084960418f820c6410626087a203b0e01d2660e92d074960398cc1cc4e0e6200701583c940198720cc38064998324b018c6e0c6330631383188418c400d250057a202b0f8158700a93f054960298fc14c620a627053108298801403e0a00805928023d101187e08c390461c0218fc10c6e086330431282188410c4008332040268200fc1006e080330401902007c1003608009040040249400de8806c3f0361c81b0e00d27e06933034960198800c06e06032030130180200de8804c38024998124b4092580463302313811880086660432b02193810c6c0862a04314027a200b0e0052660292d014960098cc04c4e0262001199808cac0464e0231b0118a808c5004066020270100d80803c040100203f00 i
  links := linkRows #[[(63,0)],
    [(8,1),(15,2),(27,3),(39,4),(51,5),(788,6),(789,7),(795,8),(807,9),(811,10),(819,11),(1568,12),(1575,13),(1587,14),(2348,15),(2349,16),(2355,17),(3128,18),(3908,19)],
    [(788,20),(789,21),(795,22),(807,23),(811,24),(819,25),(1568,26),(1575,27),(1587,28),(2348,29),(2349,30),(2355,31),(3128,32),(3908,33)],
    [(8,34),(38,35),(50,36),(55,37),(1568,38),(2348,39),(2355,40),(2367,41),(3128,42),(3129,43),(3135,44),(3908,45),(4688,46)],
    [(8,47),(9,48),(26,35),(27,49),(31,50),(50,51),(51,52),(55,53),(63,54),(77,55),(818,56),(1568,57),(1569,58),(1573,59),(1587,60),(1591,61),(1599,62),(3128,63),(3129,64),(3135,65),(3908,66),(4688,67)],
    [(8,68),(26,36),(31,69),(38,51),(806,56),(1568,70),(1569,71),(1575,72),(1585,73),(1599,74),(2348,75),(2367,76),(3128,77),(3134,78),(3908,79),(4688,80)],
    [(1568,81),(1569,82),(1575,83),(1587,84),(1591,85),(2348,86),(2355,87),(3128,88),(3129,89),(4688,90)],
    [(43,91),(788,20),(795,57),(807,70),(819,81),(1568,92),(1575,93),(1587,94),(2348,95),(2349,96),(2355,97),(3128,98),(3908,99)],
    [(788,21),(793,38),(807,58),(819,71),(831,82),(1574,100),(1586,101),(1598,102),(2348,103),(2355,104),(2367,105),(3128,106),(3129,107),(3135,108),(3908,109),(4688,110)],
    [(8,22),(13,35),(37,59),(51,72),(63,83),(788,111),(818,112),(823,113),(1568,100),(1586,114),(1598,115),(3128,116),(3129,117),(3135,118),(3908,119),(4688,120)],
    [(8,23),(13,36),(39,60),(49,73),(63,84),(788,121),(806,112),(1568,101),(1574,114),(2348,122),(2367,123),(3128,124),(3908,125),(4688,126)],
    [(8,24),(27,61),(49,127),(63,85),(1568,128),(1585,129),(1599,130),(3908,131),(4688,132)],
    [(8,25),(39,62),(51,74),(1568,102),(1574,115),(2348,133),(2355,134),(3128,135),(3129,136),(4688,137)],
    [(788,26),(795,39),(807,75),(819,86),(1568,92),(1569,103),(1575,122),(1579,128),(1587,133),(2348,138),(2349,139),(2355,140),(3128,141),(3908,142)],
    [(8,27),(15,40),(25,51),(63,87),(788,93),(789,104),(793,112),(799,143),(831,134),(1568,144),(3128,145),(3908,146),(4688,147)],
    [(8,28),(15,41),(51,76),(788,94),(789,105),(819,123),(823,130),(3128,148),(3129,149),(4688,150)],
    [(31,151),(788,29),(795,42),(807,63),(819,88),(1568,95),(1569,106),(1575,116),(1587,135),(2348,138),(2355,148),(3128,152),(3908,153)],
    [(788,30),(795,43),(807,64),(817,77),(831,89),(1568,96),(1569,107),(1575,117),(1585,124),(1599,136),(2348,139),(2353,145),(2367,149),(3134,154),(3908,155),(4688,156)],
    [(8,31),(15,44),(27,65),(49,78),(788,97),(789,108),(795,118),(1568,140),(3128,154),(4688,157)],
    [(788,32),(795,45),(807,66),(819,79),(1568,98),(1569,109),(1575,119),(1587,125),(1591,131),(2348,141),(2355,146),(3128,152),(3129,155),(3908,158)],
    [(788,33),(795,46),(807,67),(819,80),(831,90),(1568,99),(1569,110),(1575,120),(1587,126),(1591,132),(1599,137),(2348,142),(2355,147),(2367,150),(3128,153),(3129,156),(3135,157),(3908,158)],
    [(1568,159),(2348,160),(3128,161),(3908,162)],
    [],
    [],
    [],
    [],
    [],
    [(1568,159),(2348,163),(3128,164),(3908,165)],
    [],
    [],
    [(1568,160),(2348,163),(3128,166),(3908,167)],
    [],
    [],
    [(1568,161),(2348,164),(3128,166),(3908,168)],
    [(1568,162),(2348,165),(3128,167),(3908,168)],
    [(38,169)],
    [],
    [],
    [],
    [],
    [],
    [(40,170)],
    [(40,171)],
    [],
    [],
    [(52,172)],
    [],
    [],
    [(73,173)],
    [(856,174)],
    [(64,175),(856,176)],
    [(88,177),(1584,178),(2376,179)],
    [],
    [(40,180),(856,181)],
    [(88,182),(816,183),(3912,184)],
    [(40,185),(64,186),(856,187)],
    [(8,174),(26,176),(30,177),(50,181),(54,182),(62,187),(818,188),(1573,189)],
    [(53,183),(77,188),(1573,190),(1585,191),(3134,192)],
    [],
    [],
    [(41,178),(77,189),(818,190),(2354,193),(2366,194)],
    [(28,195),(828,191),(2352,193)],
    [(60,196),(828,197),(2364,198)],
    [(28,199),(2352,194)],
    [],
    [],
    [(52,200),(828,192)],
    [],
    [],
    [(38,201)],
    [],
    [],
    [],
    [(28,202),(816,190),(2364,203)],
    [(818,191),(2354,203)],
    [(28,204)],
    [],
    [(40,205)],
    [],
    [(806,192)],
    [],
    [],
    [],
    [],
    [(28,206)],
    [(28,207)],
    [(828,208)],
    [],
    [(40,209)],
    [],
    [],
    [],
    [(3132,210)],
    [(1568,159),(2348,211),(3128,212),(3908,213)],
    [],
    [],
    [(1568,160),(2348,211),(3128,214),(3908,215)],
    [],
    [],
    [(1568,161),(2348,212),(3128,214),(3908,216)],
    [(1568,162),(2348,213),(3128,215),(3908,216)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(14,217)],
    [],
    [],
    [(37,193),(49,203)],
    [(37,194)],
    [],
    [],
    [(820,218)],
    [],
    [],
    [(14,219),(38,220)],
    [],
    [(808,221)],
    [],
    [],
    [],
    [(8,222),(38,196),(806,197),(830,208)],
    [],
    [(25,196),(37,198),(1568,223),(2366,224)],
    [(2364,224)],
    [],
    [],
    [],
    [(808,225)],
    [],
    [],
    [],
    [(1568,163),(2348,211),(3128,226),(3908,227)],
    [],
    [],
    [(1568,164),(2348,212),(3128,226),(3908,228)],
    [(1568,165),(2348,213),(3128,227),(3908,228)],
    [],
    [(14,229)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(2364,230)],
    [(1568,166),(2348,214),(3128,226),(3908,231)],
    [(1568,167),(2348,215),(3128,227),(3908,231)],
    [],
    [],
    [],
    [],
    [(1568,168),(2348,216),(3128,228),(3908,231)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(76,232)],
    [(52,232)],
    [(1596,233)],
    [(2364,234)],
    [(76,233),(1584,234)],
    [(76,235)],
    [(28,235)],
    [(3132,236)],
    [(3132,237)],
    [(76,236),(816,237)],
    [(76,238)],
    [(76,239)],
    [(28,238),(52,239)],
    [],
    [],
    [(796,240),(2352,241)],
    [(2352,241)],
    [],
    [(816,241)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(36,240),(816,242)],
    [(28,242),(816,241)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(804,243)],
    [(796,243)],
    [(36,243)],
    []]
  sample := (0xe0782c1e07078381d0c874321b0986c161b0c068241a050682c170985c2815088540a150703c160f06034120d028340c070281c0607,24), pos := 0xffff00ffe0f8f81fffe7f8c71f1fff, neg := 0xdede00bda0f0f015ae6378c50f0b5b }
def cuts : List Bound := [paaaaaaaaaaaaaaaak6.c.fact,pf0f0f0f0f0f0f0f0k6.c.fact,pffff0000ffff0000k6.c.fact,pffffffffk6.c.fact,pffffffff00000000k6.c.fact,pcccccccccccccccck5.c.fact,pff00ff00ff00ff00k5.c.fact,pffff0000ffffk5.c.fact,p3333333333333333k4.c.fact,pff00ff00ff00ffk4.c.fact,p5555555555555555k3.c.fact,pf0f0f0f0f0f0f0fk3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pf0f0f0f0f0f0f0fk3.claim) p5555555555555555k3.claim) pff00ff00ff00ffk4.claim) p3333333333333333k4.claim) pffff0000ffffk5.claim) pff00ff00ff00ff00k5.claim) pcccccccccccccccck5.claim) pffffffff00000000k6.claim) pffffffffk6.claim) pffff0000ffff0000k6.claim) pf0f0f0f0f0f0f0f0k6.claim) paaaaaaaaaaaaaaaak6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block216 : treeBlock 216 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block220 : treeBlock 220 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block224 : treeBlock 224 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228 : treeBlock 228 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block232 : treeBlock 232 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block236 : treeBlock 236 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block240 : treeBlock 240 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge (treeBlock_merge block72 block76) (treeBlock_merge block80 block84))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block88 block92) (treeBlock_merge block96 block100)) (treeBlock_merge (treeBlock_merge block104 block108) (treeBlock_merge block112 block116))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block120 (treeBlock_merge block124 block128)) (treeBlock_merge (treeBlock_merge block132 block136) (treeBlock_merge block140 block144))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block148 block152) (treeBlock_merge block156 block160)) (treeBlock_merge (treeBlock_merge block164 block168) (treeBlock_merge block172 block176)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block180 block184) (treeBlock_merge block188 block192)) (treeBlock_merge (treeBlock_merge block196 block200) (treeBlock_merge block204 block208))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block212 block216) (treeBlock_merge block220 block224)) (treeBlock_merge (treeBlock_merge block228 block232) (treeBlock_merge block236 block240))))))
end pffffffffffffffffk9

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit 0xeee0eac0eca0a080 (∑ i : Fin 6, if x i then 2^(i : Nat) else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target s) : 10 ≤ s := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec 64 := 0xeee0eac0eca0a080
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) pffffffffffffffffk9.claim
  exact hcsLower (n := 6) raw goal 10 target (by decide +kernel) (by decide +kernel) root s h

end PEqualNP.Outside.L_meta_123278.Certificates

namespace PEqualNP.Outside.L_meta_123278.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def circuit : Circuit where
  gates := [⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [11, 14]⟩]
  output := 15

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
theorem realizes : ∀ x : Fin 6 → Bool, circuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper (s : ℕ) (hs : 10 ≤ s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = target x :=
  ⟨circuit, monotone, (by decide : circuit.size ≤ 10).trans hs, realizes⟩

end PEqualNP.Outside.L_meta_123278.Upper


theorem PEqualNP.Outside.L_meta_123278 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  exact PEqualNP.Outside.L_meta_123278.Upper.upper s (PEqualNP.Outside.L_meta_123278.Certificates.lower s h)
